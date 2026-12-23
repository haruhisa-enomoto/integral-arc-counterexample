"""Run the local comparison and the two independent checkers on a single export.

This is a local reproduction for a trusted checkout. It does not simulate the
hosted sandbox, capacity limits, intake or editorial checks. See docs/VERIFICATION.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import filecmp
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "comparator.json"


def export_targets(prefix, config):
    """Read the primitive list from the pinned toolchain's Lake.CLI.Check."""
    source = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text(encoding="utf-8")
    section = source.split("def primitiveTargets ", 1)[1].split("\ndef ", 1)[0]
    body = re.sub(r"--[^\n]*", "", section).split("return #[", 1)[1].split("]", 1)[0]
    names = []
    for entry in body.rstrip().rstrip(",").split(","):
        match = re.fullmatch(
            r"(?:set_option linter\.\w+ (?:true|false) in )?``([\w.?!]+)", entry.strip()
        )
        if not match:
            raise ValueError(f"unrecognised Lake primitive entry {entry!r}")
        names.append(match[1])
    axioms = config["permitted_axioms"]
    quot = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in axioms else []
    return quot + config["theorem_names"] + axioms + names + config.get("definition_names", [])


def direct_challenge(work, prefix, targets, reference):
    """Build the standalone statement without any project artifacts on LEAN_PATH."""
    packages = ROOT / ".lake/packages"
    manifest = json.loads((packages / "mathlib/lake-manifest.json").read_text(encoding="utf-8"))
    names = ["mathlib", *(p["name"].strip("«»") for p in manifest["packages"])]
    paths = [prefix / "lib/lean", *(packages / name / ".lake/build/lib/lean" for name in names)]
    scratch = work / "statement"
    alias = "Independent" + secrets.token_hex(12) + ".Challenge"
    obj = scratch / (alias.replace(".", "/") + ".olean")
    obj.parent.mkdir(parents=True)
    env = {"PATH": str(prefix / "bin") + os.pathsep + os.defpath,
           "HOME": str(scratch), "TMPDIR": str(scratch), "LEAN_PATH": os.pathsep.join(map(str, paths))}
    run("direct challenge build", [prefix / "bin/lean", "-o", obj, ROOT / "Challenge.lean"], env=env)
    env["LEAN_PATH"] = str(scratch) + os.pathsep + env["LEAN_PATH"]
    direct = scratch / "direct.export"
    with direct.open("xb") as stream:
        run("direct challenge export", [prefix / "bin/leanexport", alias, "--", *targets],
            cwd=scratch, env=env, stdout=stream)
    if not filecmp.cmp(reference, direct, shallow=False):
        raise SystemExit("The direct and Lake challenge exports differ.")
    print("Challenge exports are byte-identical.", flush=True)


def checker_command(binary, inputs, *args):
    """Give an independent kernel read-only access to its inputs and system libraries."""
    command = ["bwrap", "--unshare-all", "--die-with-parent", "--clearenv",
               "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--chdir", "/tmp"]
    for root in ("/usr", "/lib", "/lib64", "/nix/store"):
        command.extend(["--ro-bind-try", root, root])
    for path in inputs:
        command.extend(["--ro-bind", path, path])
    return [*command, "--ro-bind", binary, "/checker", "--", "/checker", *args]


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            digest.update(chunk)
    return digest.hexdigest()


def selected_con_ron(binary):
    """PalomarSubmission's checker-revisions.json overrides only con-ron for Lean 4.37.0-rc1."""
    release = "leanprover/lean4:v4.37.0-rc2"
    expected = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
    if binary is None:
        try:
            location = subprocess.check_output(
                ["elan", "which", "con-ron"], cwd=ROOT, text=True,
                env={**os.environ, "ELAN_TOOLCHAIN": release},
            )
        except (OSError, subprocess.CalledProcessError):
            raise SystemExit(f"Run `elan toolchain install {release}` or supply --con-ron PATH.") from None
        binary = Path(location.strip())
    binary = binary.resolve()
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise SystemExit(f"Missing con-ron executable at {binary}")
    if sha256(binary) != expected:
        raise SystemExit(f"Unexpected con-ron digest. Expected {expected} from {release}.")
    print(f"con-ron {release} SHA-256 {expected}", flush=True)
    return binary


def run(label, argv, *, cwd=ROOT, **kwargs):
    print(f"Starting {label}", flush=True)
    start = time.monotonic()
    try:
        return subprocess.run(argv, cwd=cwd, check=True, **kwargs)
    finally:
        print(f"{label} elapsed {time.monotonic() - start:.1f}s", flush=True)


def build_exports(work, prefix, config, exports):
    tools = prefix / "bin"
    lake = tools / "lake"
    targets = export_targets(prefix, config)
    print(f"Exporting {len(targets)} targets.", flush=True)
    run("Lake build", [lake, "build", "IntegralARC", "Challenge", "Solution"])
    for role, path in exports.items():
        with path.open("xb") as stream:
            run(f"{role} export", [lake, "env", tools / "leanexport",
                                  config[f"{role}_module"], "--", *targets], stdout=stream)
    direct_challenge(work, prefix, targets, exports["challenge"])


def check(work, args):
    config = json.loads(CONFIG.read_text(encoding="utf-8"))
    if "external_kernels" in config or "enable_nanoda" in config:
        raise SystemExit("The submitted config must leave checker selection to Palomar.")
    if not shutil.which("bwrap"):
        raise SystemExit("Install bubblewrap before running the comparison.")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    tools = prefix / "bin"
    lake = tools / "lake"
    for name in ("lake", "leanexport", "leanchecker", "nanoda_bin"):
        if not (tools / name).is_file():
            raise SystemExit(f"Missing toolchain executable {name}")
    checker = selected_con_ron(args.con_ron)
    directory = args.from_exports.resolve() if args.from_exports else work
    exports = {role: directory / f"{role}.export" for role in ("challenge", "solution")}
    if args.from_exports:
        print("Saved exports only. Skipping the build and direct challenge check.", flush=True)
    else:
        if args.keep:
            try:
                work.mkdir(parents=True)
            except FileExistsError:
                raise SystemExit(f"Choose a new export directory. {work} already exists.") from None
        build_exports(work, prefix, config, exports)
    for role, path in exports.items():
        if not path.is_file():
            raise SystemExit(f"Missing {role} export at {path}")
        print(f"{role} SHA-256 {sha256(path)}", flush=True)

    solution = exports["solution"]
    settings = work / "nanoda.json"
    settings.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(solution),
        "permitted_axioms": config["permitted_axioms"], "unpermitted_axiom_hard_error": False,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")

    def compare():
        run("Lake comparator", [lake, "comparator", "--config", CONFIG,
                                "--challenge-from-export", exports["challenge"],
                                "--solution-from-export", solution])

    def con_ron():
        argv = checker_command(checker, [solution], "--jobs=2", "--verified", solution)
        result = run("con-ron", argv, capture_output=True, text=True)
        log = result.stdout + "\n" + result.stderr
        print(log.strip(), flush=True)
        if not re.search(r"^con-ron: accepted \d+ declarations \(--verified\)(?: t=[\d.]+s)?$",
                         log, re.MULTILINE):
            raise SystemExit("No verified acceptance from con-ron.")

    def nanoda():
        argv = checker_command(tools / "nanoda_bin", [solution, settings], settings)
        try:
            run("NanoDa", argv, timeout=args.nanoda_seconds)
        except subprocess.TimeoutExpired:
            print(f"Advisory NanoDa check timed out after {args.nanoda_seconds}s.")
        else:
            print("NanoDa accepted the solution export.")

    # The default stops at the first error and keeps only one large checker in memory.
    if args.jobs == 1:
        compare()
        con_ron()
        print("Required local checks passed.", flush=True)
        nanoda()
        return
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        lean = pool.submit(compare)
        verified = pool.submit(con_ron)
        advisory = pool.submit(nanoda)
        lean.result()
        verified.result()
        print("Required local checks passed.", flush=True)
        advisory.result()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--keep", type=Path, help="save the exports in a new directory")
    source.add_argument("--from-exports", type=Path, metavar="DIR",
                        help="replay a saved export pair without building or checking the source")
    parser.add_argument("--con-ron", type=Path, metavar="PATH",
                        help="path to the pinned checker if it is not installed through elan")
    parser.add_argument("--nanoda-seconds", type=int, default=1800,
                        help="advisory runtime allowance in seconds (default 1800)")
    parser.add_argument("--jobs", type=int, choices=[1, 2, 3], default=1,
                        help="number of independent checks to run at once (default 1)")
    args = parser.parse_args()
    if args.nanoda_seconds <= 0:
        parser.error("--nanoda-seconds must be positive")
    try:
        if args.keep:
            check(args.keep.resolve(), args)
        else:
            with tempfile.TemporaryDirectory(prefix="integral-arc-") as tmp:
                check(Path(tmp), args)
    except subprocess.CalledProcessError as exc:
        if exc.stdout or exc.stderr:
            print(exc.stdout or "", exc.stderr or "", flush=True)
        raise SystemExit(f"Command failed with exit {exc.returncode}: {exc.cmd[0]}") from exc


if __name__ == "__main__":
    main()

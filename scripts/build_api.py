#!/usr/bin/env python3
"""Build a source-linked API for IntegralARC with the separate doc-gen4 project."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docbuild"
BUILD = DOC / ".lake/build"
EXE = DOC / ".lake/packages/doc-gen4/.lake/build/bin/doc-gen4"
STATE = BUILD / "api-build.json"
DB = "api-docs.db"


def sources():
    return [ROOT / "IntegralARC.lean", *sorted((ROOT / "IntegralARC").rglob("*.lean"))]


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def run_api(jobs, collect_only):
    if not EXE.is_file():
        raise SystemExit("Build doc-gen4 first as described in docbuild/README.md")
    if not collect_only:
        subprocess.run(["lake", "build", "IntegralARC"], cwd=ROOT, check=True)
    BUILD.mkdir(parents=True, exist_ok=True)
    # One Lake environment for all workers. Each invocation reads the same project pins.
    env = json.loads(subprocess.check_output(
        ["lake", "env", "python3", "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=DOC, text=True))
    env.update(DISABLE_EQUATIONS="1", LEAN_NUM_THREADS="1")

    def run(*args):
        subprocess.run([EXE, *args], cwd=DOC, env=env, check=True)

    run("bibPrepass", "--build", BUILD, "--none")
    records = {}
    if STATE.exists() and (BUILD / DB).is_file():
        records = json.loads(STATE.read_text())["modules"]
    paths = {p.relative_to(ROOT).as_posix(): p for p in sources()}
    if set(records) - paths.keys():
        raise SystemExit("The module set shrank. Start with a fresh docbuild/.lake/build directory.")
    work = []
    for relative, path in paths.items():
        obj = (ROOT / ".lake/build/lib/lean" / relative).with_suffix(".olean")
        if not obj.is_file():
            if collect_only:
                continue
            raise SystemExit(f"Missing artifact for {relative}")
        stamp = {"source": fingerprint(path), "olean_mtime_ns": obj.stat().st_mtime_ns}
        if records.get(relative) != stamp:
            work.append((relative, stamp))

    def save(complete=False):
        tmp = STATE.with_suffix(".tmp")
        tmp.write_text(json.dumps({"complete": complete, "modules": records},
                                   sort_keys=True, indent=2) + "\n")
        tmp.replace(STATE)

    def document(relative, stamp):
        module = relative.removesuffix(".lean").replace("/", ".")
        # This URI format asks doc-gen4 for exact line numbers. The site builder
        # resolves it to a page containing this checkout's own source.
        run("single", "--build", BUILD, module, DB, "vscode://file/" + relative)
        return relative, stamp

    save()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {pool.submit(document, *item): item[0] for item in work}
        failures = []
        for n, task in enumerate(as_completed(tasks), 1):
            try:
                relative, records_stamp = task.result()
            except subprocess.CalledProcessError:
                failures.append(tasks[task])
                continue
            records[relative] = records_stamp
            save()
            print(f"[{n}/{len(work)}] {relative}", flush=True)
    if failures:
        raise SystemExit("Documentation failed for " + ", ".join(sorted(failures)))
    if collect_only:
        print(f"Collected {len(records)} of {len(paths)} modules. Rendering deferred.")
        return
    run("fromDb", "--build", BUILD, "--manifest", BUILD / "api-manifest.json", BUILD / DB)
    for relative in paths:
        if not (BUILD / "doc" / relative).with_suffix(".html").is_file():
            raise SystemExit(f"No API page for {relative}")
    save(complete=True)
    print(f"Rendered {len(paths)} API pages in {BUILD / 'doc'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="concurrent doc-gen4 processes")
    parser.add_argument("--collect-built", action="store_true",
                        help="collect available modules during a build, omitting final rendering")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    run_api(args.jobs, args.collect_built)

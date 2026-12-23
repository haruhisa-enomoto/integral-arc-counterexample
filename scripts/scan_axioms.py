#!/usr/bin/env python3
"""Check every declaration of the library and Solution for axioms beyond the standard three.

A `module` file sees theorems without their proofs, so the scan runs in a generated
non-module file, which loads every proof body.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """import IntegralARC
import Solution

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let inLibrary := fun (mod : Name) => (`IntegralARC).isPrefixOf mod || mod == `Solution
  let inVendor := fun (mod : Name) => (`TauCeti).isPrefixOf mod
  for mod in env.header.moduleNames do
    if inLibrary mod || inVendor mod then
      IO.println s!"loaded {mod}"
    if mod == `Challenge then
      throwError "Challenge must be independent of the solution environment"
  let mut count := 0
  let mut vendorCount := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if inLibrary mod then count := count + 1
    else if inVendor mod then vendorCount := vendorCount + 1
    else continue
    for ax in ← collectAxioms name do
      seen := seen.insert ax
  if count == 0 then throwError "No project declarations found"
  let axioms := seen.toArray
  let extra := axioms.filter (fun a => !allowed.contains a)
  IO.println s!"scanned {count} project and {vendorCount} Tau Ceti declarations; axioms {axioms}; other {extra}"
"""


def main():
    output = ROOT / ".build-audit/axioms"
    output.mkdir(parents=True, exist_ok=True)
    source = output / "ScanAxioms.lean"
    source.write_text(SOURCE)
    result = subprocess.run(["lake", "env", "lean", "-j1", "-M30000", str(source.relative_to(ROOT))],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "scan.log").write_text(result.stdout)
    line = next((entry for entry in result.stdout.splitlines() if entry.startswith("scanned ")), None)
    if result.returncode or line is None or not line.endswith("other #[]"):
        raise SystemExit(result.stdout[-2000:])
    expected = {"IntegralARC", "Solution"} | {
        ".".join(p.relative_to(ROOT).with_suffix("").parts)
        for p in (ROOT / "IntegralARC").rglob("*.lean")
    }
    vendor = ROOT / "vendor/TauCeti"
    expected.update(".".join(p.relative_to(vendor).with_suffix("").parts)
                    for p in (vendor / "TauCeti").rglob("*.lean"))
    loaded = {s.removeprefix("loaded ") for s in result.stdout.splitlines() if s.startswith("loaded ")}
    if expected != loaded:
        raise SystemExit(f"Missing modules {sorted(expected - loaded)}, "
                         f"unexpected modules {sorted(loaded - expected)}")
    print(f"Covered {len(loaded)} modules")
    print(line)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Prepare the checked static site and optionally publish it from a temporary clone."""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from build_api import ROOT
from build_website import SITE


def git(*args, cwd=ROOT):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def source_commit():
    if Path(git("rev-parse", "--show-toplevel")).resolve() != ROOT:
        raise SystemExit("Use the standalone Integral ARC repository.")
    if git("status", "--porcelain", "--untracked-files=normal"):
        raise SystemExit("The source checkout must be clean.")
    return git("rev-parse", "HEAD")


def prepare(destination, commit):
    if SITE.is_symlink() or any(p.is_symlink() for p in SITE.rglob("*")):
        raise SystemExit("Refusing to publish a site with symbolic links.")
    if (SITE / "revision.txt").read_text().strip() != commit:
        raise SystemExit("The site was built at a different revision.")
    shutil.copytree(SITE, destination / "public")
    workflow = Path(".github/workflows/pages.yml")
    (destination / workflow).parent.mkdir(parents=True)
    shutil.copyfile(ROOT / workflow, destination / workflow)


def publish(commit):
    remote = git("remote", "get-url", "--push", "origin")
    refs = git("ls-remote", "--heads", remote, "refs/heads/main", "refs/heads/gh-pages")
    heads = {name: sha for sha, name in (line.split() for line in refs.splitlines())}
    if heads.get("refs/heads/main") != commit:
        raise SystemExit("Publish from the exact revision on origin/main.")
    parent = heads.get("refs/heads/gh-pages")
    with tempfile.TemporaryDirectory(prefix="integral-arc-site-") as tmp:
        clone = Path(tmp) / "pages"
        git("clone", "--quiet", "--no-checkout", "--single-branch", "--no-tags",
            "--depth=1", "--branch", "gh-pages" if parent else "main", remote, str(clone))
        if parent:
            if git("rev-parse", "HEAD", cwd=clone) != parent:
                raise SystemExit("The publication branch changed during preparation.")
            if not git("ls-tree", "--name-only", parent, "public/.integral-arc-site", cwd=clone):
                raise SystemExit("Existing gh-pages branch is managed elsewhere.")
        prepare(clone, commit)
        git("add", "--force", "--", "public", ".github/workflows/pages.yml", cwd=clone)
        tree = git("write-tree", cwd=clone)
        if parent and git("rev-parse", "HEAD^{tree}", cwd=clone) == tree:
            print("This site is already published.")
            return
        ancestry = ["-p", parent] if parent else []
        new = git("commit-tree", tree, *ancestry, "-m", f"Publish documentation for {commit}", cwd=clone)
        git("push", "origin", new + ":refs/heads/gh-pages", cwd=clone)
        print(f"Published {new} to gh-pages.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare", type=Path, help="copy the branch contents to a new local directory")
    mode.add_argument("--push", action="store_true", help="push gh-pages to origin")
    args = parser.parse_args()
    commit = source_commit()
    for file in ("build_website.py", "check_website.py"):
        subprocess.run([sys.executable, ROOT / "scripts" / file], cwd=ROOT, check=True)
    if source_commit() != commit:
        raise SystemExit("Source revision changed during the build.")
    if args.push:
        publish(commit)
    elif args.prepare:
        args.prepare.mkdir(parents=True)
        prepare(args.prepare, commit)
        print(f"Prepared the local publication tree in {args.prepare}.")
    else:
        print("Checked the local site. No remote action requested.")


if __name__ == "__main__":
    main()

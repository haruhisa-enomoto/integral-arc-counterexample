#!/usr/bin/env python3
"""Render the local reading guide, Lean sources and the generated API."""

import argparse
from collections import defaultdict
from html import escape, unescape
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
from urllib.parse import unquote, urlsplit

from build_api import BUILD, ROOT, STATE, fingerprint, sources

WEB = ROOT / "website"
SITE = ROOT / "_site"
NAV = {"index": "Overview", "statements": "Statements", "proof": "Proof",
       "library": "Library", "api": "API", "verification": "Verification"}
DOCS = {"docs/proofs/proof-route.md": "proof", "docs/VERIFICATION.md": "verification",
        "docs/MANUSCRIPT.md": "manuscript", "docs/PAPER-CORRESPONDENCE.md": "correspondence",
        "PROVENANCE.md": "provenance", "VENDORED.md": "origins",
        "scripts/lean-export/README.md": "calculation",
        "docbuild/README.md": "building", "verification/README.md": "records"}


def source_pages(modules):
    return [*modules, ROOT / "Challenge.lean", ROOT / "Solution.lean",
            ROOT / "scripts/RegeneratePieces.lean"]


def revision():
    if (ROOT / ".git").exists():
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()
        if not git("status", "--porcelain", "--untracked-files=normal"):
            return git("rev-parse", "HEAD")
    return "local preview"


def html_source(path):
    name = path.relative_to(ROOT).as_posix()
    page = SITE / "sources" / (name + ".html")
    page.parent.mkdir(parents=True, exist_ok=True)
    up = os.path.relpath(SITE, page.parent)
    body = "\n".join(
        f'<span id="L{i}"><a href="#L{i}">{i}</a>{escape(line, quote=False)}</span>'
        for i, line in enumerate(path.read_text().splitlines(), 1))
    title = escape(name)
    page.write_text(f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>{title} · Integral ARC</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="stylesheet" href="{up}/assets/site.css"></head>
<body class="source"><main><a href="{up}/api.html">← Lean library</a>
<h1>{title}</h1><pre>{body}</pre></main></body></html>
""")


def page_links(markdown, source_files):
    text = subprocess.check_output(
        ["pandoc", "--from=gfm", "--to=html5", "--wrap=none", ROOT / markdown], text=True)

    def transform(match):
        link = urlsplit(unescape(match[1]))
        if link.scheme or link.netloc or not link.path:
            return match[0]
        target = posixpath.normpath(posixpath.join(posixpath.dirname(markdown), link.path))
        if target in DOCS:
            href = DOCS[target] + ".html"
        elif target in source_files:
            href = "sources/" + target + ".html"
        elif target == "LICENSE":
            href = "license.txt"
        elif target.startswith("IntegralARC/") and (ROOT / target).is_dir():
            href = "api.html#" + target.split("/")[1].lower()
        elif (target == "vendor/TauCeti/upstream.json" or
              target.startswith("verification/") and Path(target).suffix in {".json", ".log"}):
            out = SITE / target
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / target, out)
            href = target
        else:
            raise ValueError(f"Unmapped link in {markdown}: {target}")
        return f'href="{escape(href)}"'

    return re.sub(r'href="([^"]+)"', transform, text)


def source_path(module):
    return module.replace(".", "/") + ".lean"


def declaration(module, name, api):
    path = source_path("IntegralARC." + module)
    text = escape(name)
    if api:
        href = "api/" + path.removesuffix(".lean") + ".html#IntegralARC." + name
    else:
        href = "sources/" + path + ".html"
    return f'<a class="declaration" href="{href}">{text}</a>'


def theorem_links(name):
    def point(path, label):
        lines = (ROOT / path).read_text().splitlines()
        line = next(i for i, text in enumerate(lines, 1)
                    if text.startswith(f"theorem IntegralARC.Challenge.{name} "))
        return f'<a href="sources/{path}.html#L{line}">{label}</a>'
    return f'{point("Challenge.lean", "Statement")} · {point("Solution.lean", "Proof")}'


def correspondence(html, api):
    """Resolve the names in the Lean column against this build of the library."""
    declarations = {}
    if api:
        index = SITE / "api/declarations/declaration-data.bmp"
        declarations = json.loads(index.read_text())["declarations"]

    def resolve(match):
        name = unescape(match[1])
        if name.startswith("Challenge."):
            return match[0] + " · " + theorem_links(name.removeprefix("Challenge."))
        if not api:
            return match[0]
        key = "IntegralARC." + name
        if key not in declarations:
            raise ValueError(f"Unknown declaration in the correspondence table: {key}")
        path = declarations[key]["docLink"].removeprefix("./")
        return f'<a href="api/{escape(path)}">{match[0]}</a>'

    before, start, rest = html.partition("<tbody>")
    table, end, after = rest.partition("</tbody>")
    if not end:
        raise ValueError("Missing correspondence table")
    return before + start + re.sub(r"<code>([^<]+)</code>", resolve, table) + end + after


def module_list(modules, api):
    groups = defaultdict(list)
    for path in modules:
        rel = path.relative_to(ROOT)
        group = rel.parts[1] if len(rel.parts) > 2 else "Overview"
        title = rel.stem
        if api:
            title = f'<a href="api/{rel.with_suffix(".html")}">{title}</a>'
        groups[group].append(f'<li data-module="{str(rel.with_suffix("")).replace("/", ".").lower()}">'
                             f'{title}<a href="sources/{rel}.html">Source</a></li>')
    blocks = []
    for name, items in sorted(groups.items()):
        blocks.append(f'<section id="{name.lower()}"><h2>{name}</h2>'
                      f'<ul class="module-list">{"".join(items)}</ul></section>')
    return "\n".join(blocks)


def dependencies():
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    for package in packages:
        if package["type"] == "path":
            local = ROOT / package["dir"]
            source = json.loads((local / "upstream.json").read_text())
        else:
            local = ROOT / ".lake/packages" / package["name"].strip("«»")
            source = package
        remote = source["url"].removesuffix(".git") + "/blob/" + source["rev"]
        yield local, remote, source.get("adapted", {})
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    rev = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]
    for nested in ("", "/lake"):
        yield lean / "src/lean" / nested.lstrip("/"), f"https://github.com/leanprover/lean4/blob/{rev}/src{nested}", {}


def copy_api(modules):
    state = json.loads(STATE.read_text())
    if not state["complete"]:
        raise SystemExit("Run scripts/build_api.py to finish rendering the API.")
    for path in modules:
        key = path.relative_to(ROOT).as_posix()
        if state["modules"].get(key, {}).get("source") != fingerprint(path):
            raise SystemExit(f"Out-of-date API for {key}")
    dest = SITE / "api"
    shutil.copytree(BUILD / "doc", dest)
    # All the notation in this API is Unicode. Use local fonts and keep
    # the declaration search usable without reaching any external hosts.
    style = dest / "style.css"
    css = re.sub(r"^@import url\('https://cdnjs\.cloudflare\.com/[^']+'\);\n", "",
                 style.read_text(), flags=re.MULTILINE)
    css = css.replace("'Lato Medium'", '"Lato", system-ui, sans-serif')
    css = css.replace("'JuliaMono', monospace", '"JuliaMono", ui-monospace, monospace')
    style.write_text(css + "\n" + (WEB / "assets/api.css").read_text())
    roots = list(dependencies())
    redirects = {}
    for page in dest.rglob("*.html"):
        relative = page.relative_to(dest).as_posix()

        def fix(match):
            url = unescape(match[1])
            if url.startswith("vscode://file/"):
                path, _, position = url.removeprefix("vscode://file/").partition(":")
                target = SITE / "sources" / (path + ".html")
                anchor = "#L" + position.split(":")[0] if position else ""
                return f'href="{os.path.relpath(target, page.parent)}{anchor}"'
            link = urlsplit(url)
            if link.scheme or link.netloc or not link.path:
                return match[0]
            target = posixpath.normpath(posixpath.join(posixpath.dirname(relative), unquote(link.path)))
            # Links inferred by doc-gen4 from comments like `Kernel/WordExpr.lean`
            # may omit the library namespace. Resolve only existing modules.
            if (not (dest / target).exists() and target.endswith(".html") and
                    (dest / "IntegralARC" / target).is_file()):
                href = os.path.relpath(dest / "IntegralARC" / target, page.parent)
                if link.fragment:
                    href += "#" + link.fragment
                return f'href="{escape(href)}"'
            if target not in redirects:
                redirects[target] = None
                if not (dest / target).exists() and target.endswith(".html"):
                    src = target.removesuffix(".html") + ".lean"
                    for local, remote, adapted in roots:
                        if (local / src).is_file() or src in adapted:
                            redirects[target] = remote + "/" + src
                            break
            return f'href="{escape(redirects[target])}"' if redirects[target] else match[0]

        html = page.read_text()
        if "$" not in html:
            html = re.sub(r'<script [^>]*src="(?:[^"]*/mathjax-config\.js|'
                          r'https://cdnjs\.cloudflare\.com/polyfill/[^"]+|'
                          r'https://cdn\.jsdelivr\.net/npm/mathjax@[^"]+)"[^>]*></script>', "", html)
        # A historical comment names a file in the earlier development.
        # Keep the text without the automatic link to an absent library.
        if relative == "IntegralARC/Lift/QuiverDiagonalSplit.html":
            old = "QuiverResolution/DiagonalContraction"
            html = html.replace(f'<a href="../.././{old}.html">{old}.lean</a>', old + ".lean")
        if 'href="#top"' in html and 'id="top"' not in html:
            html = html.replace("<body>", '<body id="top">', 1)
        page.write_text(re.sub(r'href="([^"]+)"', fix, html))


def build(api):
    if not shutil.which("pandoc"):
        raise SystemExit("Install pandoc to render the Markdown guides.")
    modules = sources()
    if api and not STATE.is_file():
        raise SystemExit("Run scripts/build_api.py first or use --sources-only for a preview.")
    for path in sorted((ROOT / "verification").glob("*/README.md")):
        DOCS[path.relative_to(ROOT).as_posix()] = "checks-" + path.parent.name
    paths = source_pages(modules)
    known = {p.relative_to(ROOT).as_posix() for p in paths}
    if SITE.is_symlink():
        raise SystemExit("_site must be a local build directory.")
    if SITE.exists():
        if not (SITE / ".integral-arc-site").exists():
            raise SystemExit("Existing _site directory does not belong to this builder.")
        shutil.rmtree(SITE)
    SITE.mkdir()
    (SITE / ".integral-arc-site").touch()
    (SITE / ".nojekyll").touch()
    (SITE / "revision.txt").write_text(revision() + "\n")
    shutil.copytree(WEB / "assets", SITE / "assets")
    shutil.copyfile(ROOT / "LICENSE", SITE / "license.txt")
    for path in paths:
        html_source(path)
    if api:
        copy_api(modules)
    docs = {name: page_links(src, known) for src, name in DOCS.items()}
    docs["correspondence"] = correspondence(docs["correspondence"], api)
    layout = (WEB / "layout.html").read_text()
    api_link = ('<p><a href="api/index.html">Open the full declaration index →</a></p>'
                if api else '<p>Source preview. The full API is built separately.</p>')
    for slug in dict.fromkeys([*NAV, *docs]):
        current = ' aria-current="page"'
        nav = "".join(f'<a href="{key}.html"{current if key == slug else ""}>{text}</a>'
                      for key, text in NAV.items())
        if slug in NAV:
            body = (WEB / "pages" / (slug + ".html")).read_text()
            if slug in docs:
                body = body.replace("{{" + slug + "}}", docs[slug])
            if slug == "proof":
                sections = re.findall(r'<h([23]) id="([^"]+)">([^<]+)</h\1>', docs[slug])
                if not sections:
                    raise ValueError("No sections in the proof guide")
                items = "".join(f'<li class="level-{level}"><a href="#{key}">{heading}</a></li>'
                                for level, key, heading in sections)
                body = body.replace("{{sections}}", items)
            if slug == "api":
                body = body.replace("{{modules}}", module_list(modules, api)).replace("{{api-index}}", api_link)
            body = re.sub(r"{{theorem:(\w+)}}",
                          lambda m: f"<p><code>{m[1]}</code> · {theorem_links(m[1])}</p>", body)
            body = re.sub(r"{{decl:([^|]+)\|([^}]+)}}", lambda m: declaration(m[1], m[2], api), body)
            title = NAV[slug]
        else:
            body = '<div class="wide">' + docs[slug] + '</div>'
            title = slug.replace("-", " ").capitalize()
        html = layout.replace("{{title}}", title).replace("{{nav}}", nav).replace("{{content}}", body)
        (SITE / (slug + ".html")).write_text(html)
    print(f"Rendered {len(paths)} Lean sources and {len(set(NAV) | set(docs))} reading pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="preview without the generated API")
    build(not parser.parse_args().sources_only)

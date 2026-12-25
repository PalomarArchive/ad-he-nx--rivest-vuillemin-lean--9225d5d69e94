"""Verify the submitted sources, comparison targets and pinned dependencies offline."""
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PAPER = "13daf72930f75991cfbf869d4a38b8594d56d0fd72b393087dcf11f8b1204556"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def lean_files():
    for path, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
        for name in files:
            if name.endswith(".lean"):
                f = Path(path) / name
                require(not f.is_symlink(), f"Symlinked source {f}")
                yield f.relative_to(ROOT).as_posix()


def main():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.35.0", "Unexpected toolchain")
    lake = tomllib.loads(read("lakefile.toml"))
    lock = json.loads(read("lake-manifest.json"))
    pins = {
        "plausible": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
        "LeanSearchClient": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
        "importGraph": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
        "proofwidgets": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
        "aesop": "4a174c490d8707121c4a9290800489f105d85e07",
        "Qq": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
        "batteries": "66e469188fe07963e5cf666c7d4433f45b8131c5",
        "Cli": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
        "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679"
    }
    require(len(pins) == len(lock["packages"]), "Changed dependency count")
    for d in lock["packages"] + lake.get("require", []):
        name = d["name"].strip("«»")
        require(re.fullmatch(r"[a-f0-9]{40}", d["rev"]) and pins.get(name) == d["rev"],
                f"Unexpected pin for {name}")
    require(sha256((ROOT / "paper.pdf").read_bytes()).hexdigest() == PAPER, "Preprint changed")
    cfg = json.loads(read("comparator.json"))
    require(set(cfg["permitted_axioms"]) == ALLOWED, "Unexpected axiom policy")
    expected = cfg["theorem_names"]
    require(expected and len(set(expected)) == len(expected), "Missing or duplicate targets")
    challenge = read(cfg["challenge_module"] + ".lean")
    solution = read(cfg["solution_module"] + ".lean")
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024,
            "Challenge exceeds the size limit")
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports), "Check Challenge imports")
    require(len(re.findall(r"^\s*sorry\s*$", challenge, re.M)) == len(expected),
            "Check Challenge placeholders")
    require(re.findall(r"^#print axioms (\S+)", solution, re.M) == expected, "Audit out of sync")
    for name in expected:
        tail = re.escape(name.rsplit(".", 1)[-1])
        require(re.search(r"^theorem " + tail + r"\b", challenge, re.M), f"Missing {name}")
    with (ROOT / "provenance/sources.tsv").open(encoding="utf-8") as file:
        inventory = {row["path"]: row["sha256"] for row in csv.DictReader(file, delimiter="\t")}
    sources = set(lean_files())
    require(sources == set(inventory), f"Inventory differs at {sorted(sources ^ set(inventory))}")
    for path in sorted(sources):
        raw = (ROOT / path).read_bytes()
        require(sha256(raw).hexdigest() == inventory[path], f"Source changed at {path}")
        require(len(raw.splitlines()) <= 10000, f"Long source file {path}")
        require(raw.splitlines()[0].strip() == b"module", f"Missing module header in {path}")
        if path != "Challenge.lean":
            require(not re.search(rb"(?m)^(?:public )?import Challenge\b", raw),
                    f"Proof imports the Challenge in {path}")
            require(not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b", raw),
                    f"Check proof at {path}")
    print(f"Checked {len(sources)} Lean files and {len(expected)} comparison targets.")


if __name__ == "__main__":
    main()

import pathlib
import sys


source = pathlib.Path(sys.argv[1])
lines = source.read_text().splitlines(keepends=True)
stages = (
    ("open CategoryTheory Limits", "imports finished"),
    ("lemma HV.map_comp ", "map composition"),
    ("lemma baseChangeOf.ext ", "base change extensionality"),
    ("def pullbackOver ", "pullback functor"),
    ("instance : (pullbackOver s)", "pullback adjoint"),
    ("def IsCohomContinuous ", "continuity definition"),
    ("lemma IsCohomContinuous.of_isRelAffine ", "affine continuity"),
    ("noncomputable abbrev HV.antitoneFamily ", "antitone family"),
    ("lemma IsCohomContinuous.isFilteredColimit_antitoneFamily ", "antitone colimit"),
    ("def baseChangeFunctor ", "base change functor"),
    ("abbrev baseChangeTransition ", "base change transition"),
    ("lemma IsCohomContinuous.isFilteredColimit_adjoin ", "adjoin colimit"),
    ("lemma IsCohomContinuous.of_atlas ", "atlas continuity"),
)
for start, stage in reversed(stages):
    hits = [index for index, line in enumerate(lines) if line.startswith(start)]
    if len(hits) != 1:
        raise ValueError(f"Expected exactly one declaration for {stage}")
    index = hits[0]
    if lines[index - 1].rstrip().endswith("-/"):
        index = next(i for i in range(index - 1, -1, -1) if lines[i].startswith("/--"))
    lines[index:index] = [f'run_cmd IO.eprintln "ATLAS_TRACE {stage}"\n', "\n"]
lines.append('\nrun_cmd IO.eprintln "ATLAS_TRACE file finished"\n')
source.write_text("".join(lines))

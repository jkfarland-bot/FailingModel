import json
import pathlib
import sys


source = pathlib.Path(sys.argv[1])
lines = source.read_text().splitlines(keepends=True)
output = json.dumps(sys.argv[2])


def marker(stage):
    return (f'run_cmd IO.FS.withFile {output} IO.FS.Mode.append '
            f'(fun out => out.putStrLn "ATLAS_TRACE {stage}")\n')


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
    ("private noncomputable abbrev finiteAdjoinStages ", "finite adjoin stages"),
    ("private theorem nonempty_isColimit_adjoinUnderlying ", "underlying colimit"),
    ("private theorem nonempty_isColimit_finiteAdjoinCone ", "reflected colimit"),
    ("private theorem nonempty_isLimit_finiteAdjoinBaseChange ", "preserved limit"),
    ("private theorem finiteAdjoinBaseChange_isRelAffine ", "affine base change"),
    ("private theorem filteredColimit_of_cohomContinuous ", "generic continuity bridge"),
    ("lemma IsCohomContinuous.isFilteredColimit_adjoin ", "adjoin colimit"),
    ("lemma IsCohomContinuous.of_atlas ", "atlas continuity"),
)
for start, stage in reversed(stages):
    hits = [index for index, line in enumerate(lines) if line.startswith(start)]
    if not hits and start.startswith("private "):
        continue
    if len(hits) != 1:
        raise ValueError(f"Expected exactly one declaration for {stage}")
    index = hits[0]
    if lines[index - 1].rstrip().endswith("-/"):
        index = next(i for i in range(index - 1, -1, -1) if lines[i].startswith("/--"))
    lines[index:index] = [marker(stage), "\n"]
lines.append("\n" + marker("file finished"))
source.write_text("".join(lines))

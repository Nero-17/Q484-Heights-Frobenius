# Q484 snapshot · December 29, 2026

Read the [manuscript](Paper/Q484_Heights_Frobenius.pdf) or download its [LaTeX source](Paper/Q484_Heights_Frobenius.tex). The [history directory](Paper/History/) contains earlier drafts and supporting material.

The [Lean project](Lean/) includes the source files, the Lean 4.36.0 toolchain specification and the Lake dependency manifest. See the [source checksums](Lean.sha256) for the files in this snapshot.

The [drafts](Drafts/) include candidate proofs, working files and historical revisions. Some failed checks or await review. The [draft manifest](Drafts.sha256) and [supplementary manifest](Extra.sha256) identify the two sets of files. Two older auxiliary files, `JC_K2144.lean` and `JointCandidatesFusionTemp.lean`, refer to a total of 12 modules missing at their original import paths.

The [partial verification record](Verification/) lists individual module checks. Some proofs still depend on explicit hypotheses. The record tracks review and integration separately.

The [research notes in Chinese](Notes/) connect manuscript sections to Lean modules and list external results and open proof obligations.

Use the [source index](Verification/SourcePaths.tsv) to locate individual modules. The [missing import list](Verification/MissingImports.tsv) records historical candidates by name only. See also the [archived notes](Notes/Archive/) and [checksums for two additional drafts](Archive.sha256).

The [local source inventory](Local.tsv) maps 51,082 original paths to their SHA-256 digests and the files that preserve their contents. Read `restore_from` relative to this directory. Of these paths, 48,603 point into [Lean](Lean/) and 2,479 point to 2,427 distinct files in [Local](Local/). The [selection notes](Local-exclusions.md) explain which inspection files were omitted.

The Lean formalization of the full paper remains incomplete.

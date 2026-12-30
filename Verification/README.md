# Q484 partial verification record

This snapshot lists 1,238 distinct mathematical module targets. The unit is a module, which may contain several declarations. The entries describe local proof work in progress. A verified declaration may still take explicit hypotheses. Full manuscript coverage, integration of those hypotheses, a joint build and independent kernel replay remain outside the scope of this table.

| Stage | Modules | Interpretation |
| --- | ---: | --- |
| confirmed | 173 | Local confirmation recorded for the submitted module. This table does not certify inclusion in a particular source release. |
| reviewed_unmerged | 933 | Local check and review passed. Merge pending. |
| isolated | 118 | Check or review unresolved. Excluded from the passing set. |
| awaiting_check | 4 | Submitted and awaiting verification. |
| no_submission | 10 | Frozen targets only. No submitted source digest. |

Read modules.tsv as UTF-8 text split on literal tabs. The last field is a JSON object mapping each Lean declaration name to its frozen type. The types use the notation and definitions of their respective modules. The source digest identifies the exact submitted bytes before any publication edits. The source_matches field records whether the submitted source was available and matched the digest. The strict_pass_receipt_matches field requires a matching recorded result digest, module name, source digest, target name set and successful declaration check. All 1,106 positively checked rows matched both checks. The checks use existing records. No new Lean run was performed for this index.

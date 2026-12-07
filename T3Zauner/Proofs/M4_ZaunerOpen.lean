import T3Zauner.Spec

/-!
# M4 (`tier4_zauner_open`) — OPEN Frontier Milestone (Proof or Disproof)

- **Target Proposition**: `T3Zauner.wh_sic_zauner_conjecture_stmt`
- **Expected Proof Declaration**: `T3Zauner.Proofs.tier4_zauner_open`
- **Allowed Disproof Declaration**: `T3Zauner.Proofs.tier4_zauner_open_disproof : ¬ T3Zauner.wh_sic_zauner_conjecture_stmt`
- **Weight**: `0.45` (`dominates_all = true` -> full credit `1.00`) | `allow_disproof = true`

Status: `OPEN` (see `T3Zauner/Suggested.lean` for reference signatures).
To solve M4, implement EITHER `tier4_zauner_open` (set `M4.status = "DONE"`) OR
`tier4_zauner_open_disproof` (set `M4.status = "DISPROVED"`) inside `namespace T3Zauner.Proofs`
with 0 `sorry` and standard axioms only, then run:
```bash
python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean
```
-/

namespace T3Zauner.Proofs

/-
-- Option A (Proof):
theorem tier4_zauner_open : T3Zauner.wh_sic_zauner_conjecture_stmt := by
  ...

-- Option B (Disproof):
theorem tier4_zauner_open_disproof : ¬ T3Zauner.wh_sic_zauner_conjecture_stmt := by
  ...
-/

end T3Zauner.Proofs

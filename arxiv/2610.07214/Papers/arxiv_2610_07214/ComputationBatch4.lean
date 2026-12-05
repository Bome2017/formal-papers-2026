module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.ComputationFailForms

/-!
# Segment Verification Batch 4 (`16..19`)

Verifies `checkSeg` on segments `16` through `19` (`arXiv:2610.07214`).
-/

public section

namespace Papers.arxiv_2610_07214.ComputationSieve

/-- Computational verification of segments `16` through `19`. -/
theorem checkSeg_batch4 :
    (List.range 4).all (fun k ↦ checkSeg (4 * 4 + k)) = true := by
  decide

end Papers.arxiv_2610_07214.ComputationSieve

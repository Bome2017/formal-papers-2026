module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2608_19872.CoveringBounds
public import Papers.arxiv_2608_19872.CoveringCode684BranchesA
public import Papers.arxiv_2608_19872.CoveringCode684BranchesB
public import Papers.arxiv_2608_19872.CoveringCode684BranchesC
public import Papers.arxiv_2608_19872.CoveringCode684Table

/-!
# Explicit Covering Code Establishing $K_6(8, 4) \le 166$

Combines the 166-word code `code684 ⊆ Fin 8 → Fin 6` and the kernel-verified covering witness
branches across all six initial coordinates to prove `coveringRadius code684 ≤ 4` and the new
upper bound $K_6(8, 4) \le 166$ from Appendix `app:code` of Márk Marosi,
*New upper and lower bounds on covering codes $K_q(n,R)$ for alphabets of size $5 \le q \le 21$*
(`arXiv:2608.19872v3`).

## Main declarations
- `code684_covers_all`: every word in `Fin 8 → Fin 6` lies within Hamming distance `4` of
  `code684`.
- `coveringRadius_code684_le`: `TauCeti.coveringRadius code684 ≤ 4`.
- `minCoveringCard_six_eight_four_le`: $K_6(8, 4) \le 166$ (`TauCeti.minCoveringCard 6 8 4 ≤ 166`).
- `sphere_covering_six_eight_four`: $33 \le K_6(8, 4)$ (`33 ≤ TauCeti.minCoveringCard 6 8 4`).

## Source correspondence
- `main.tex` (`\label{sec:results}`, `\label{sec:verify}`,
  `\label{app:code}`), `tables_generated.tex`,
  `appendix_code.tex`.
-/

public section

namespace Papers.arxiv_2608_19872

open TauCeti

/-- Every word `y : Fin 8 → Fin 6` lies within Hamming distance `4` of some codeword in
`code684`. -/
theorem code684_covers_all (y : Fin 8 → Fin 6) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 := by
  have h0 : (y 0).1 = 0 ∨ (y 0).1 = 1 ∨ (y 0).1 = 2 ∨
      (y 0).1 = 3 ∨ (y 0).1 = 4 ∨ (y 0).1 = 5 := by
    have := (y 0).isLt; omega
  rcases h0 with h0 | h0 | h0 | h0 | h0 | h0
  · exact code684_covers_of_head_eq_zero y (Fin.ext h0)
  · exact code684_covers_of_head_eq_one y (Fin.ext h0)
  · exact code684_covers_of_head_eq_two y (Fin.ext h0)
  · exact code684_covers_of_head_eq_three y (Fin.ext h0)
  · exact code684_covers_of_head_eq_four y (Fin.ext h0)
  · exact code684_covers_of_head_eq_five y (Fin.ext h0)

/-- The covering radius of `code684` in $\mathbb{Z}_6^8$ is at most `4`. -/
theorem coveringRadius_code684_le : coveringRadius code684 ≤ 4 := by
  rw [coveringRadius_le_iff code684_nonempty]
  intro y
  obtain ⟨c, hc, hdist⟩ := code684_covers_all y
  exact ⟨c, hc, mem_hammingBall.mpr hdist⟩

/-- Upper bound $K_6(8, 4) \le 166$ established by the explicit 166-word code `code684`. -/
theorem minCoveringCard_six_eight_four_le : minCoveringCard 6 8 4 ≤ 166 :=
  (minCoveringCard_le_natCard code684_nonempty coveringRadius_code684_le).trans natCard_code684_le

/-- Sphere-covering lower bound $33 \le K_6(8, 4)$ (`⌈6^8 / |B_4|⌉ = ⌈1679616 / 51491⌉ = 33`). -/
theorem sphere_covering_six_eight_four : 33 ≤ minCoveringCard 6 8 4 := by
  have h := nat_ceil_pow_div_hammingBallVolume_le_minCoveringCard (q := 6) (by decide) 8 4
  have hV : hammingBallVolume 6 8 4 = 51491 := by
    simp only [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]
    decide
  rw [hV] at h
  exact (by decide : 33 ≤ (6 ^ 8 + 51491 - 1) / 51491).trans h

end Papers.arxiv_2608_19872

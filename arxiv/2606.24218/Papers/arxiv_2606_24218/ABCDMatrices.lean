module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ABCDRayTransfer
public import Papers.arxiv_2606_24218.Defs
import Mathlib.Tactic.NormNum

/-!
# ABCD Ray Transfer Matrix Synthesis (Section 6.1, Section 6.2, and Appendix A)

This module faithfully recalls and instantiates every theorem and proposition on paraxial ABCD
thin-lens synthesis from Adejoh, Jakoby, Mohanty, and Schindelhauer (`arXiv:2606.24218`,
`061-ABCDmodel.tex`, `062-LensScape.tex`, and `Appendix-lenses.tex`), delegating the general
`SL(2)` shear-factorization theory to `PaperLib.LinearAlgebra.Matrix.ABCDRayTransfer`.

It also records concrete counterexamples for two minor Case-1 source discrepancies in
`Appendix-lenses.tex`:
- In Theorem `\ref{twolenses}` (`Appendix-lenses.tex:83-91`), `S_1 = [[1, 1], [0, 1]]` satisfies
  literal Case 2 (`C = 0, B > 0`) yet admits no separated (`d₂ > 0`) two-lens realization (the
  sharp repair adds `A ≠ 1` in Case 2 and drops the stray `$C, D ≠ 0$` header typo).
- In the proof of Theorem `\ref{anylength}` (`Appendix-lenses.tex:490-491`), the five-factor
  product evaluates to `[[0, -1/x], [x, 0]]` rather than `[[0, x], [-1/x, 0]]`, though its
  fourth power is still `I` and the theorem itself holds unchanged.
-/

namespace Papers.arxiv_2606_24218

open PaperLib.ABCDRayTransfer

public section

/-- Free-space propagation ABCD matrix `S_d = [[1, d], [0, 1]] ∈ SL(2, K)`
(`061-ABCDmodel.tex:15-20`). -/
abbrev spaceABCD {K : Type*} [Field K] (d : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  spaceMatrix d

/-- Thin-lens refraction ABCD matrix `T_f = [[1, 0], [-1/f, 1]] ∈ SL(2, K)`
(`061-ABCDmodel.tex:89-91`). -/
abbrev thinLensABCD {K : Type*} [Field K] (f : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  thinLensMatrix f

/-- Principal-plane reduction (`061-ABCDmodel.tex:150-156`): for any `M ∈ SL(2, ℚ)` with
`C = M 1 0 ≠ 0`, setting `p₁ = (1 - D)/C`, `p₂ = (1 - A)/C`, and `f = -1/C` satisfies
`S_{p₂} · M · S_{p₁} = T_f`. -/
theorem principal_planes_reduction (M : Matrix.SpecialLinearGroup (Fin 2) ℚ)
    (hC : M.1 1 0 ≠ 0) :
    spaceABCD ((1 - M.1 0 0) / M.1 1 0) * M * spaceABCD ((1 - M.1 1 1) / M.1 1 0) =
      thinLensABCD (-(M.1 1 0)⁻¹) :=
  principalPlanes_eq_thinLens M hC

/-- Proposition `\ref{proponelense}` (`Appendix-lenses.tex:7-13`): a rational-valued matrix
`M ∈ SL(2, ℚ)` can be realized with a single thin lens `S_{d₂} · T_f · S_{d₁}` (`d₁, d₂ ≥ 0`,
`f ≠ 0`) if and only if `(C > 0 ∧ A ≥ 1 ∧ D ≥ 1)` or `(C < 0 ∧ A ≤ 1 ∧ D ≤ 1)`. -/
theorem proposition_one_lens (M : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    (∃ d₁ d₂ f : ℚ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ f ≠ 0 ∧
      M = spaceABCD d₂ * thinLensABCD f * spaceABCD d₁) ↔
      (0 < M.1 1 0 ∧ 1 ≤ M.1 0 0 ∧ 1 ≤ M.1 1 1) ∨
      (M.1 1 0 < 0 ∧ M.1 0 0 ≤ 1 ∧ M.1 1 1 ≤ 1) :=
  exists_oneLens_iff M

/-- Free-space remark for `C = 0` (`Appendix-lenses.tex:48-52`): with `C = 0`, a zero-lens
nonnegative free-space matrix `S_B` (`B ≥ 0`) exists if and only if `A = D = 1` and `B ≥ 0`. -/
theorem remark_zero_lens_c_zero (M : Matrix.SpecialLinearGroup (Fin 2) ℚ) (hC : M.1 1 0 = 0) :
    (∃ d : ℚ, 0 ≤ d ∧ M = spaceABCD d) ↔ M.1 0 0 = 1 ∧ M.1 1 1 = 1 ∧ 0 ≤ M.1 0 1 :=
  zeroLens_of_entry_one_zero_eq_zero M hC

/-- Case-1 counterexample to the literal statement of Theorem `\ref{twolenses}`
(`Appendix-lenses.tex:83-91`): the unit free-space matrix `S_1 = [[1, 1], [0, 1]] ∈ SL(2, ℚ)`
satisfies literal Case 2 (`C = 0, B = 1 ≠ 0, B > 0`) yet admits no separated two-lens
realization `S_{d₃} · T_{f₂} · S_{d₂} · T_{f₁} · S_{d₁}` with `d₁, d₃ ≥ 0, d₂ > 0, f₁, f₂ ≠ 0`. -/
theorem counterexample_two_lenses_spaceMatrix :
    let M : Matrix.SpecialLinearGroup (Fin 2) ℚ := spaceABCD 1
    M.1 1 0 = 0 ∧ M.1 0 1 ≠ 0 ∧ (M.1 0 0 < 0 ∨ 0 < M.1 0 1) ∧
    ¬ ∃ d₁ d₂ d₃ f₁ f₂ : ℚ, 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceABCD d₃ * thinLensABCD f₂ * spaceABCD d₂ * thinLensABCD f₁ * spaceABCD d₁ := by
  refine ⟨by simp [spaceABCD], by simp [spaceABCD], Or.inr (by simp [spaceABCD]), ?_⟩
  exact not_twoLens_separated_spaceMatrix (by norm_num : (0 : ℚ) < 1)

/-- Sharp repaired Theorem `\ref{twolenses}` (`Appendix-lenses.tex:83-91`): exact
characterization of rational matrices `M ∈ SL(2, ℚ)` realizable by two separated thin lenses
(`d₁, d₃ ≥ 0, d₂ > 0, f₁, f₂ ≠ 0`), removing the stray header restriction `$C, D ≠ 0$` and
adding the sharp condition `A ≠ 1` in Case 2. -/
theorem theorem_two_lenses_repaired (M : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    (∃ d₁ d₂ d₃ f₁ f₂ : ℚ, 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceABCD d₃ * thinLensABCD f₂ * spaceABCD d₂ * thinLensABCD f₁ * spaceABCD d₁) ↔
      (M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 0 0 < 0) ∨
      (M.1 1 0 = 0 ∧ M.1 0 1 ≠ 0 ∧ M.1 0 0 ≠ 1 ∧ (M.1 0 0 < 0 ∨ 0 < M.1 0 1)) ∨
      (M.1 0 1 = 0 ∧ M.1 1 0 ≠ 0 ∧ (M.1 0 0 < 0 ∨ 0 < M.1 1 0)) ∨
      (M.1 0 1 ≠ 0 ∧ M.1 1 0 ≠ 0 ∧
        (M.1 0 0 < 0 ∨ 0 < M.1 0 1 ∨ 0 < M.1 1 0 ∨ M.1 1 1 < 0)) :=
  exists_twoLens_separated_iff M

/-- Theorem `\ref{3universalABCD}` (`061-ABCDmodel.tex:196-198`, `Appendix-lenses.tex:288-290`):
every `M ∈ SL(2, ℚ)` is realized by three thin lenses with strictly positive rational spacings,
and there exist matrices in `SL(2, ℚ)` (e.g., `M_mult = diag(2, 1/2)`) that cannot be realized
by fewer than three thin lenses (even allowing zero internal separation `d₂ = 0`). -/
theorem theorem_three_universal_abcd :
    (∀ M : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      ∃ d₁ d₂ d₃ d₄ f₁ f₂ f₃ : ℚ,
        0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < d₄ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₃ ≠ 0 ∧
        M = spaceABCD d₄ * thinLensABCD f₃ * spaceABCD d₃ * thinLensABCD f₂ *
            spaceABCD d₂ * thinLensABCD f₁ * spaceABCD d₁) ∧
    (∃ M : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      (¬ ∃ d : ℚ, 0 ≤ d ∧ M = spaceABCD d) ∧
      (¬ ∃ d₁ d₂ f : ℚ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ f ≠ 0 ∧
        M = spaceABCD d₂ * thinLensABCD f * spaceABCD d₁) ∧
      (¬ ∃ d₁ d₂ d₃ f₁ f₂ : ℚ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
        M = spaceABCD d₃ * thinLensABCD f₂ * spaceABCD d₂ * thinLensABCD f₁ * spaceABCD d₁)) := by
  refine ⟨fun M => exists_threeLens M, multMatrix (K := ℚ), ?_, ?_, ?_⟩
  · rintro ⟨d, _, hd⟩
    have h00 : (multMatrix (K := ℚ)).1 0 0 = (spaceABCD d).1 0 0 := congrArg (fun X => X.1 0 0) hd
    simp [spaceABCD] at h00
  · rw [proposition_one_lens]
    simp
  · exact not_twoLens_diag_pos (multMatrix (K := ℚ)) (by simp) (by simp) (by simp) (by simp)

/-- Concave-lens impossibility (`061-ABCDmodel.tex:212`): lenses of negative focal length `f < 0`
cannot generate all of `SL(2, ℚ)`, since every separated train of concave lenses has nonnegative
entries and thus cannot produce `T_1`. -/
theorem concave_lens_not_universal :
    ¬ ∃ L : LensTrain ℚ, L.IsSeparated ∧ (∀ p ∈ L.stages, p.1 < 0) ∧ L.eval = thinLensABCD 1 :=
  not_realizable_neg_focal

/-- Theorem `\ref{universallense}` (`061-ABCDmodel.tex:215-217`, `Appendix-lenses.tex:422-424`):
for any fixed rational focal length `f > 0`, every `M ∈ SL(2, ℚ)` can be realized using at most
18 thin lenses all of focal length `f` and strictly positive rational spacings. -/
theorem theorem_universal_lens {f : ℚ} (hf : 0 < f)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    ∃ L : LensTrain ℚ,
      L.IsStrictlyPositive ∧ L.HasUniformFocalLength f ∧ L.lensCount ≤ 18 ∧ L.eval = M :=
  exists_uniformFocal_train hf M

/-- Case-1 formula discrepancy in the proof of Theorem `\ref{anylength}`
(`Appendix-lenses.tex:490-491`): at `f = 1, x = 2`, the five-factor matrix
`S_{1/x + f} · T_f · S_{f(2 + fx)} · T_f · S_{1/x + f}` evaluates to `[[0, -1/2], [2, 0]]`
rather than `[[0, 2], [-1/2, 0]]` (its fourth power is still `1`). -/
theorem counterexample_anylength_quarter_turn_formula :
    (varQuarterTurn 1 2).1 0 1 = -(2 : ℝ)⁻¹ ∧ (varQuarterTurn 1 2).1 1 0 = 2 ∧
    (varQuarterTurn 1 2).1 0 1 ≠ 2 ∧ varQuarterTurn 1 2 ^ 4 = 1 := by
  refine ⟨varQuarterTurn_apply_01 one_ne_zero (by norm_num),
    varQuarterTurn_apply_10 one_ne_zero (by norm_num), ?_,
    varQuarterTurn_pow_four one_ne_zero (by norm_num)⟩
  rw [varQuarterTurn_apply_01 one_ne_zero (by norm_num)]
  norm_num

/-- Theorem `\ref{anylength}` (`061-ABCDmodel.tex:234-236`, `Appendix-lenses.tex:483-485`):
given a single thin lens focal length `f > 0` and any `M ∈ SL(2, ℝ)`, there exists `d₀ ∈ ℝ` such
that for every `d ≥ d₀`, `M` is realized by a strictly positive train of at most 26 lenses of
focal length `f` with exact total length `d`. -/
theorem theorem_any_length {f : ℝ} (hf : 0 < f) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀, ∃ L : LensTrain ℝ,
      L.IsStrictlyPositive ∧ L.HasUniformFocalLength f ∧ L.lensCount ≤ 26 ∧
      L.eval = M ∧ L.totalLength = d :=
  exists_uniformFocal_exactLength hf M

/-- Equation `(\ref{mult})` (`062-LensScape.tex:55`): explicit 3-lens realization of `M_mult`
with focal length `f = 1` and total optical length `9`. -/
theorem eq_mult_three_lens :
    multMatrix (K := ℚ) =
      spaceABCD 1 * thinLensABCD 1 * spaceABCD (5 / 2) * thinLensABCD 1 *
      spaceABCD 4 * thinLensABCD 1 * spaceABCD (3 / 2) :=
  multMatrix_threeLens

/-- Equation (13) (`062-LensScape.tex:56`): explicit 3-lens realization of `M_switch` with
focal length `f = 1` and total optical length `12`. -/
theorem eq_switch_three_lens :
    switchMatrix (K := ℚ) =
      spaceABCD 3 * thinLensABCD 1 * spaceABCD 3 * thinLensABCD 1 *
      spaceABCD 4 * thinLensABCD 1 * spaceABCD 2 :=
  switchMatrix_threeLens

/-- Equation `(\ref{wire})` (`062-LensScape.tex:57`): explicit 3-lens realization of `M_wire = I`
with focal length `f = 1` and total optical length `9`. -/
theorem eq_wire_three_lens :
    wireMatrix (K := ℚ) =
      spaceABCD 1 * thinLensABCD 1 * spaceABCD 3 * thinLensABCD 1 *
      spaceABCD 3 * thinLensABCD 1 * spaceABCD 2 :=
  wireMatrix_threeLens

/-- Unconditional non-degenerate witness verifying `theorem_universal_lens` and
`eq_mult_three_lens` on `M_mult` (`det = 1`, nontrivial diagonal scaling) with `f = 1`. -/
theorem abcd_nonvacuity_witness :
    ∃ L : LensTrain ℚ,
      L.IsStrictlyPositive ∧ L.HasUniformFocalLength 1 ∧
      L.lensCount = 3 ∧ L.totalLength = 9 ∧ L.eval = multMatrix (K := ℚ) := by
  refine ⟨⟨3 / 2, [(1, 4), (1, 5 / 2), (1, 1)]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine LensTrain.isStrictlyPositive_mk (by norm_num) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · refine LensTrain.hasUniformFocalLength_mk ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  · simp [LensTrain.lensCount_mk]
  · simp [LensTrain.totalLength_mk]
    norm_num
  · simp only [LensTrain.eval_cons, LensTrain.eval_nil]
    rw [eq_mult_three_lens]

end

end Papers.arxiv_2606_24218

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13846.LowerBound
public import Papers.arxiv_2610_13846.UpperBoundFunctions

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Diagonal Upper Bound for Copulas in the Range of $\Psi$ (Part 1)

This module formalizes the first part of Section 6 (`\label{sec:upper}`,
`Diagonal_sections_of_Markov_products.tex:930-1021`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar):

1. The constrained diagonal upper bound `upperDiagBound u w a` together with its evaluation
   lemmas on the four regions `[0, u^*]`, `[u^*, u]`, `[u, u^{**}]`, and `[u^{**}, 1]`.
2. Proposition `\ref{prop:zgornja1}` (`diagSection_le_upperF`), proving `C(a, a) ≤ f_{u,w}(a)`
   for `a ∈ [0, u]` by reducing the case `a u < C(a, a)` to Proposition `\ref{prop:spodnja1}`
   with the roles of `a` and `u` interchanged.
3. Proposition `\ref{prop:zgornja2}` (`diagSection_le_upperG`), proving `C(a, a) ≤ g_{u,w}(a)`
   for `a ∈ [u, 1]` via survival duality (`psi_survival`).
4. Proposition `\ref{prop:real_zgornja1}` (`exists_checkerboard_psi_upperF_three` and
   `exists_checkerboard_psi_upperF`), constructing a checkerboard copula `A = Ψ(A₁)` attaining
   `f_{u,w}(a)` at any `a ∈ [u^*, u)`.
5. Proposition `\ref{prop:real_zgornja2}` (`exists_checkerboard_psi_upperG_three` and
   `exists_checkerboard_psi_upperG`), constructing a checkerboard copula `A = Ψ(A₁)` attaining
   `g_{u,w}(a)` at any `a ∈ (u, u^{**}]` via survival duality.

## Main declarations

* `Papers.arxiv_2610_13846.upperDiagBound`, `Papers.arxiv_2610_13846.upperDiagBound_def`,
  `Papers.arxiv_2610_13846.upperDiagBound_apply`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_lt_left`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_le_left`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_mem_left`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_mem_right`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_gt_right`,
  `Papers.arxiv_2610_13846.upperDiagBound_of_ge_right`,
  `Papers.arxiv_2610_13846.upperDiagBound_self`,
  `Papers.arxiv_2610_13846.upperDiagBound_at_upperStar`,
  `Papers.arxiv_2610_13846.upperDiagBound_at_upperStarStar`: constrained diagonal upper bound
  and branch evaluation API.
* `Papers.arxiv_2610_13846.diagSection_le_upperF`: Proposition `\ref{prop:zgornja1}`.
* `Papers.arxiv_2610_13846.diagSection_le_upperG`: Proposition `\ref{prop:zgornja2}`.
* `Papers.arxiv_2610_13846.exists_checkerboard_psi_upperF_three`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_upperF`:
  Proposition `\ref{prop:real_zgornja1}`.
* `Papers.arxiv_2610_13846.exists_checkerboard_psi_upperG_three`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_upperG`:
  Proposition `\ref{prop:real_zgornja2}`.

## Source correspondence

* Upper bound function (`Diagonal_sections_of_Markov_products.tex:1076-1085`): `upperDiagBound`
  and branch evaluation lemmas.
* Proposition `\ref{prop:zgornja1}` (`Diagonal_sections_of_Markov_products.tex:932-956`):
  `diagSection_le_upperF`.
* Proposition `\ref{prop:zgornja2}` (`Diagonal_sections_of_Markov_products.tex:958-973`):
  `diagSection_le_upperG`.
* Proposition `\ref{prop:real_zgornja1}` (`Diagonal_sections_of_Markov_products.tex:978-1007`):
  `exists_checkerboard_psi_upperF_three`, `exists_checkerboard_psi_upperF`.
* Proposition `\ref{prop:real_zgornja2}` (`Diagonal_sections_of_Markov_products.tex:1011-1021`):
  `exists_checkerboard_psi_upperG_three`, `exists_checkerboard_psi_upperG`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

/-! ### 1. The Constrained Upper Bound Function `upperDiagBound` -/

section UpperDiagBound

/-- The constrained diagonal upper bound function on `[0, 1]` for a copula `C = Ψ(C₁)`
satisfying `C(u, u) = w`, with transition points `u^* = (w - u²) / (w + 1 - 2u)` and
`u^{**} = u² / w`. -/
def upperDiagBound (u w a : ℝ) : ℝ :=
  if upperStar u w ≤ a ∧ a ≤ u then upperF u w a
  else if u ≤ a ∧ a ≤ upperStarStar u w then upperG u w a
  else a

/-- Unapplied definitional unfolding of `upperDiagBound`. -/
theorem upperDiagBound_def :
    upperDiagBound = fun u w a ↦
      if upperStar u w ≤ a ∧ a ≤ u then upperF u w a
      else if u ≤ a ∧ a ≤ upperStarStar u w then upperG u w a
      else a :=
  (rfl)

/-- Pointwise definitional unfolding of `upperDiagBound`. -/
theorem upperDiagBound_apply (u w a : ℝ) :
    upperDiagBound u w a =
      if upperStar u w ≤ a ∧ a ≤ u then upperF u w a
      else if u ≤ a ∧ a ≤ upperStarStar u w then upperG u w a
      else a :=
  (rfl)

/-- Evaluation of `upperDiagBound` strictly to the left of `u^*`. -/
theorem upperDiagBound_of_lt_left {u w a : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u)
    (ha : a < upperStar u w) : upperDiagBound u w a = a := by
  have hlt : a < u := ha.trans_le (upperStar_mem_Icc hu1 hw1 hw2).2
  rw [upperDiagBound_apply]
  split_ifs with hleft hright
  · exact absurd hleft.1 ha.not_ge
  · exact absurd hright.1 hlt.not_ge
  · rfl

/-- Evaluation of `upperDiagBound` on `[0, u^*]`. -/
theorem upperDiagBound_of_le_left {u w a : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u)
    (ha : a ≤ upperStar u w) : upperDiagBound u w a = a := by
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact upperDiagBound_of_lt_left hu1 hw1 hw2 hlt
  · have hus : upperStar u w ≤ u := (upperStar_mem_Icc hu1 hw1 hw2).2
    rw [upperDiagBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hus⟩ h,
      upperF_upperStar hu1 hw1 hw2]

/-- Evaluation of `upperDiagBound` on the lower nonlinear branch `[u^*, u]`. -/
theorem upperDiagBound_of_mem_left {u w a : ℝ} (h1 : upperStar u w ≤ a) (h2 : a ≤ u) :
    upperDiagBound u w a = upperF u w a := by
  rw [upperDiagBound_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

/-- Evaluation of `upperDiagBound` on the upper nonlinear branch `[u, u^{**}]`. -/
theorem upperDiagBound_of_mem_right {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (h1 : u ≤ a)
    (h2 : a ≤ upperStarStar u w) : upperDiagBound u w a = upperG u w a := by
  rw [upperDiagBound_apply]
  split_ifs with hleft hright
  · have hau : a = u := le_antisymm hleft.2 h1
    subst hau
    rw [upperF_self hw1, upperG_self hw1]
  · rfl
  · exact absurd ⟨h1, h2⟩ hright

/-- Evaluation of `upperDiagBound` strictly to the right of `u^{**}`. -/
theorem upperDiagBound_of_gt_right {u w a : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u)
    (ha : upperStarStar u w < a) : upperDiagBound u w a = a := by
  have hgt : u < a := (upperStarStar_mem_Icc hu0 hw1 hw2).1.trans_lt ha
  rw [upperDiagBound_apply]
  split_ifs with hleft hright
  · exact absurd hleft.2 hgt.not_ge
  · exact absurd hright.2 ha.not_ge
  · rfl

/-- Evaluation of `upperDiagBound` on `[u^{**}, 1]`. -/
theorem upperDiagBound_of_ge_right {u w a : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u)
    (ha : upperStarStar u w ≤ a) : upperDiagBound u w a = a := by
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact upperDiagBound_of_gt_right hu0 hw1 hw2 hlt
  · rw [upperDiagBound_of_mem_right hw1 (upperStarStar_mem_Icc hu0 hw1 hw2).1 le_rfl,
      upperG_upperStarStar hu0 hw1 hw2]

/-- Evaluation of `upperDiagBound` at the pinned diagonal point `a = u`. -/
theorem upperDiagBound_self {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperDiagBound u w u = w := by
  rw [upperDiagBound_of_mem_left (upperStar_mem_Icc hu1 hw1 hw2).2 le_rfl, upperF_self hw1]

/-- Continuity value of `upperDiagBound` at the lower transition point `u^*`. -/
theorem upperDiagBound_at_upperStar {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperDiagBound u w (upperStar u w) = upperStar u w :=
  upperDiagBound_of_le_left hu1 hw1 hw2 le_rfl

/-- Continuity value of `upperDiagBound` at the upper transition point `u^{**}`. -/
theorem upperDiagBound_at_upperStarStar {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperDiagBound u w (upperStarStar u w) = upperStarStar u w :=
  upperDiagBound_of_ge_right hu0 hw1 hw2 le_rfl

end UpperDiagBound

/-! ### 2. Upper Bounds on `[0, u]` and `[u, 1]` (`\ref{prop:zgornja1}`, `\ref{prop:zgornja2}`) -/

section UpperBoundInequalities

/-- **Proposition `\ref{prop:zgornja1}`**: if `C = Ψ(C₁)` for some copula `C₁` and `u ∈ (0, 1)`
with `w = C(u, u)`, then for every `a ∈ [0, u]` we have `C(a, a) ≤ f_{u,w}(a)`. -/
theorem diagSection_le_upperF {C C₁ : Copula} (hC : C = C₁.psi) {u : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) {a : unitInterval} (hau : (a : ℝ) ≤ u) :
    C a a ≤ upperF u (C u u) a := by
  have hw1 : (u : ℝ) ^ 2 ≤ C u u := by
    simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  by_cases ha0 : (a : ℝ) = 0
  · have ha_zero : a = 0 := Subtype.ext ha0
    subst ha_zero
    rw [C.zero_left 0, Icc.coe_zero, upperF_zero hw1]
    exact sub_nonneg.mpr hw1
  · have ha0_pos : 0 < (a : ℝ) := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ha0)
    by_cases hau_eq : (a : ℝ) = u
    · have ha_u : a = u := Subtype.ext hau_eq
      subst ha_u
      exact le_of_eq (upperF_self hw1).symm
    · have hau_lt : (a : ℝ) < u := lt_of_le_of_ne hau hau_eq
      have ha1 : (a : ℝ) < 1 := hau_lt.trans hu1
      have ha_mem : (a : ℝ) ∈ Icc 0 (u : ℝ) := ⟨ha0_pos.le, hau⟩
      by_cases hmul : C a a ≤ (a : ℝ) * u
      · exact hmul.trans (mul_le_upperF hw1 ha_mem)
      · push Not at hmul
        have hd : (a : ℝ) ^ 2 < C a a := by nlinarith
        have hu_star : (u : ℝ) ≤ C a a / (a : ℝ) := (le_div_iff₀ ha0_pos).mpr (by linarith)
        have hspod := diagSection_ge_of_mem_right hC ha0_pos ha1 hd hau hu_star
        set d : ℝ := C a a
        set f : ℝ := upperF (u : ℝ) (C u u) (a : ℝ)
        set B : ℝ := 2 * (a : ℝ) * u + C u u - (u : ℝ) ^ 2
        have hda_pos : 0 < d - (a : ℝ) ^ 2 := sub_pos.mpr hd
        have hdiv : d * ((u : ℝ) - a) ^ 2 / (d - (a : ℝ) ^ 2) ≤ C u u - d := by
          linarith [show d / (d - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 =
            d * ((u : ℝ) - a) ^ 2 / (d - (a : ℝ) ^ 2) by ring]
        have hmul_le : d * ((u : ℝ) - a) ^ 2 ≤ (C u u - d) * (d - (a : ℝ) ^ 2) :=
          (div_le_iff₀ hda_pos).mp hdiv
        have hid_quad :
            d * ((u : ℝ) - a) ^ 2 - (C u u - d) * (d - (a : ℝ) ^ 2) =
              d ^ 2 - B * d + (a : ℝ) ^ 2 * C u u := by
          dsimp only [B]
          ring
        have hd_quad : d ^ 2 - B * d + (a : ℝ) ^ 2 * C u u ≤ 0 := by linarith
        have hf_sq : f ^ 2 - B * f + (a : ℝ) ^ 2 * C u u = 0 := upperF_sq_eq hw1 ha_mem
        have hf_half : B ≤ 2 * f := by
          have hf2 := upperF_eq_form2 hw1 ha_mem
          have hsq_nn :
              0 ≤ Real.sqrt
                ((C u u - (u : ℝ) ^ 2) * ((a : ℝ) * (u - a) + (1 / 4 : ℝ) * (C u u - u ^ 2))) :=
            Real.sqrt_nonneg _
          dsimp only [f, B]
          linarith
        by_contra hlt
        push Not at hlt
        have hfac :
            (d - f) * (d + f - B) =
              (d ^ 2 - B * d + (a : ℝ) ^ 2 * C u u) -
                (f ^ 2 - B * f + (a : ℝ) ^ 2 * C u u) := by
          ring
        nlinarith

/-- **Proposition `\ref{prop:zgornja2}`**: if `C = Ψ(C₁)` for some copula `C₁` and `u ∈ (0, 1)`
with `w = C(u, u)`, then for every `a ∈ [u, 1]` we have `C(a, a) ≤ g_{u,w}(a)`. -/
theorem diagSection_le_upperG {C C₁ : Copula} (hC : C = C₁.psi) {u : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) {a : unitInterval} (hua : (u : ℝ) ≤ a) :
    C a a ≤ upperG u (C u u) a := by
  have hw1 : (u : ℝ) ^ 2 ≤ C u u := by
    simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  have hC_surv : C.survival = C₁.survival.psi := by
    rw [hC, psi_survival]
  let uHat : unitInterval := unitInterval.symm u
  let aHat : unitInterval := unitInterval.symm a
  have huHat0 : 0 < (uHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr hu1
  have huHat1 : (uHat : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have haHat_le : (aHat : ℝ) ≤ uHat := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith
  have hbound := diagSection_le_upperF hC_surv huHat0 huHat1 haHat_le
  have h_surv_uu : C.survival uHat uHat = C u u + 1 - 2 * (u : ℝ) := by
    simp only [uHat, Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
    ring
  have h_surv_aa : C.survival aHat aHat = 1 - 2 * (a : ℝ) + C a a := by
    simp only [aHat, Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
    ring
  have hg := upperG_eq_survival_upperF hw1 ⟨hua, unitInterval.le_one a⟩
  rw [h_surv_uu, h_surv_aa, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at hbound
  linarith

end UpperBoundInequalities

/-! ### 3. Pointwise Sharpness on `[u^*, u)` and `(u, u^{**}]`
    (`\ref{prop:real_zgornja1}`, `\ref{prop:real_zgornja2}`) -/

section Realizability

private lemma posSemidef_transpose_mul_mul_same {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

private lemma upperF_valMatrix_posSemidef {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    (!![upperF u w a, upperF u w a, a;
        upperF u w a, w, u;
        a, u, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    !![upperF u w a, upperF u w a, a;
       upperF u w a, w, u;
       a, u, 1]
  have hsym : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  simp only [star_trivial]
  have hquad_exp :
      x ⬝ᵥ (S *ᵥ x) =
        x 0 * (upperF u w a * x 0 + upperF u w a * x 1 + a * x 2) +
          x 1 * (upperF u w a * x 0 + w * x 1 + u * x 2) +
          x 2 * (a * x 0 + u * x 1 + x 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, S]
  rw [hquad_exp]
  rcases eq_or_lt_of_le hw1 with h | h
  · have hf : upperF u w a = u * a := upperF_eq_mul_of_eq_sq h.symm ha
    have hid :
        x 0 * (upperF u w a * x 0 + upperF u w a * x 1 + a * x 2) +
            x 1 * (upperF u w a * x 0 + w * x 1 + u * x 2) +
            x 2 * (a * x 0 + u * x 1 + x 2) =
          (x 2 + a * x 0 + u * x 1) ^ 2 + a * (u - a) * x 0 ^ 2 := by
      rw [hf, ← h]
      ring
    rw [hid]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg _))
  · have hsq : upperF u w a ^ 2 - (2 * a * u + w - u ^ 2) * upperF u w a + a ^ 2 * w = 0 :=
      upperF_sq_eq hw1 ha
    have hdiff :
        (w - u ^ 2) *
              (x 0 * (upperF u w a * x 0 + upperF u w a * x 1 + a * x 2) +
                x 1 * (upperF u w a * x 0 + w * x 1 + u * x 2) +
                x 2 * (a * x 0 + u * x 1 + x 2)) -
            ((w - u ^ 2) * (x 2 + a * x 0 + u * x 1) ^ 2 +
              ((upperF u w a - a * u) * x 0 + (w - u ^ 2) * x 1) ^ 2) =
          -(upperF u w a ^ 2 - (2 * a * u + w - u ^ 2) * upperF u w a + a ^ 2 * w) *
            x 0 ^ 2 := by
      ring
    rw [hsq, neg_zero, zero_mul, sub_eq_zero] at hdiff
    have hmul_nn :
        0 ≤ (w - u ^ 2) *
          (x 0 * (upperF u w a * x 0 + upperF u w a * x 1 + a * x 2) +
            x 1 * (upperF u w a * x 0 + w * x 1 + u * x 2) +
            x 2 * (a * x 0 + u * x 1 + x 2)) := by
      rw [hdiff]
      exact add_nonneg (mul_nonneg (sub_pos.mpr h).le (sq_nonneg _)) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hmul_nn (sub_pos.mpr h)

/-- **Proposition `\ref{prop:real_zgornja1}` (`0 < a` case)**: for `u ∈ (0, 1)`, `w ∈ [u², u]`,
and `a ∈ [u^*, u)` with `a > 0`, on `Q = StrictUnitPartition.three a u ha0 hau hu1`
(`{0, a, u, 1}`) there exist a symmetric checkerboard copula `A` on `Q × Q` and a checkerboard
copula `A₁` on `P × Q` such that `A = Ψ(A₁)`, `A(u, u) = w`, and `A(a, a) = f_{u,w}(a)`. -/
theorem exists_checkerboard_psi_upperF_three {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) {a : unitInterval}
    (ha_star : upperStar (u : ℝ) w ≤ a) (ha0 : 0 < (a : ℝ)) (hau : a < u) :
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A (StrictUnitPartition.three a u ha0 hau hu1)
        (StrictUnitPartition.three a u ha0 hau hu1) ∧
        IsCheckerboardOn A₁ P (StrictUnitPartition.three a u ha0 hau hu1) ∧
        A = A₁.psi ∧ A u u = w ∧ A a a = upperF u w a := by
  let Q : StrictUnitPartition 3 := StrictUnitPartition.three a u ha0 hau hu1
  have hpts1 : Q.pts 1 = a := by simp [Q]
  have hpts2 : Q.pts 2 = u := by simp [Q]
  have hpts3 : Q.pts (Fin.last 3) = 1 := Q.pts_last_eq
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    !![upperF u w a, upperF u w a, (a : ℝ);
       upperF u w a, w, (u : ℝ);
       (a : ℝ), (u : ℝ), 1]
  have hau_le : (a : ℝ) ≤ u := (Subtype.coe_lt_coe.mpr hau).le
  have ha_mem_star : (a : ℝ) ∈ Icc (upperStar (u : ℝ) w) u := ⟨ha_star, hau_le⟩
  have ha_mem : (a : ℝ) ∈ Icc 0 (u : ℝ) := ⟨ha0.le, hau_le⟩
  have hM_nn (i j : Fin 3) : 0 ≤ ((JMat 3)ᵀ * S * JMat 3) i j := by
    have h00 : 0 ≤ upperF (u : ℝ) w a := (sq_nonneg _).trans (sq_le_upperF u w a)
    have h02 : 0 ≤ (a : ℝ) - upperF u w a :=
      sub_nonneg.mpr (upperF_le_self_of_mem hu1 hw1 hw2 ha_mem_star)
    have h11 : 0 ≤ w - upperF (u : ℝ) w a := by
      have hle := monotoneOn_upperF hu0 hw1 ha_mem ⟨hu0.le, le_rfl⟩ hau_le
      rw [upperF_self hw1] at hle
      exact sub_nonneg.mpr hle
    have h12 : 0 ≤ (u : ℝ) - a - w + upperF u w a :=
      sub_add_upperF_nonneg hu1 hw1 hw2 ha_mem_star
    have h22 : 0 ≤ w + 1 - 2 * (u : ℝ) := by
      nlinarith [sub_nonneg.mpr hw1, sq_nonneg (1 - (u : ℝ))]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, JMat_apply]
    fin_cases i <;> fin_cases j <;> simp [S] <;> linarith
  have hlast_col (i : Fin 3) : S i ⟨3 - 1, by omega⟩ = (Q.pts i.succ : ℝ) := by
    fin_cases i
    · change (a : ℝ) = (Q.pts 1 : ℝ); rw [hpts1]
    · change (u : ℝ) = (Q.pts 2 : ℝ); rw [hpts2]
    · change (1 : ℝ) = (Q.pts (Fin.last 3) : ℝ); rw [hpts3, Icc.coe_one]
  have hlast_row (j : Fin 3) : S ⟨3 - 1, by omega⟩ j = (Q.pts j.succ : ℝ) := by
    fin_cases j
    · change (a : ℝ) = (Q.pts 1 : ℝ); rw [hpts1]
    · change (u : ℝ) = (Q.pts 2 : ℝ); rw [hpts2]
    · change (1 : ℝ) = (Q.pts (Fin.last 3) : ℝ); rw [hpts3, Icc.coe_one]
  obtain ⟨A, hA, hSA⟩ := (isValMatrix_iff Q Q S).mpr ⟨hM_nn, hlast_col, hlast_row⟩
  have hS_psd : S.PosSemidef := upperF_valMatrix_posSemidef hw1 ha_mem
  have hM_psd : (massMatrix A Q Q).PosSemidef := by
    rw [massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat A Q Q, hSA]
    exact posSemidef_transpose_mul_mul_same hS_psd (JMat 3)
  have hG_psd : (densityMatrix A Q Q).PosSemidef := by
    have hG : densityMatrix A Q Q =
        (diagInvPieceMat Q)ᵀ * massMatrix A Q Q * diagInvPieceMat Q := by
      rw [densityMatrix_eq_diagInvPieceMat_mul_massMatrix hA, diagInvPieceMat_transpose]
    rw [hG]
    exact posSemidef_transpose_mul_mul_same hM_psd (diagInvPieceMat Q)
  have hG_dnn : (densityMatrix A Q Q).IsDoublyNonnegative :=
    ⟨hG_psd.1.isSymm, hG_psd, densityMatrix_nonneg_of_isCheckerboardOn hA⟩
  have hG_cp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix :=
    Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hG_dnn
  obtain ⟨m, P, A₁, hA₁, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hG_cp
  have hAu : A u u = w := by
    have h11 := congrFun₂ hSA 1 1
    rw [valMatrix_apply] at h11
    change A (Q.pts 2) (Q.pts 2) = w at h11
    rwa [hpts2] at h11
  have hAa : A a a = upperF u w a := by
    have h00 := congrFun₂ hSA 0 0
    rw [valMatrix_apply] at h00
    change A (Q.pts 1) (Q.pts 1) = upperF u w a at h00
    rwa [hpts1] at h00
  exact ⟨m, P, A, A₁, hA, hA₁, hA_psi, hAu, hAa⟩

/-- **Proposition `\ref{prop:real_zgornja1}`**: for any `u ∈ (0, 1)`, `w ∈ [u², u]`, and
`a ∈ [u^*, u)`, there exist a symmetric checkerboard copula `A` on `Q × Q` with splitting points
`{0, a, u, 1}` and a checkerboard copula `A₁` on `P × Q` such that `A = Ψ(A₁)`, `A(u, u) = w`,
and `A(a, a) = f_{u,w}(a)`. -/
theorem exists_checkerboard_psi_upperF {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u)
    {a : unitInterval} (ha_star : upperStar (u : ℝ) w ≤ a) (hau : (a : ℝ) < u) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (a : ℝ), (u : ℝ), 1} ∧
        IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        A u u = w ∧ A a a = upperF u w a := by
  by_cases ha0 : (a : ℝ) = 0
  · have hus_nn : 0 ≤ upperStar (u : ℝ) w := (upperStar_mem_Icc hu1 hw1 hw2).1
    have hus_zero : upperStar (u : ℝ) w = 0 := le_antisymm (ha_star.trans_eq ha0) hus_nn
    have hden_pos : 0 < w + 1 - 2 * (u : ℝ) := by
      nlinarith [sub_nonneg.mpr hw1, sq_pos_of_pos (sub_pos.mpr hu1)]
    have hw_eq : w = (u : ℝ) ^ 2 := by
      rw [upperStar_apply, div_eq_zero_iff] at hus_zero
      rcases hus_zero with hnum | hden
      · linarith
      · exact absurd hden hden_pos.ne'
    let Q : StrictUnitPartition 2 := StrictUnitPartition.two u hu0 hu1
    have hrange : Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (a : ℝ), (u : ℝ), 1} := by
      rw [ha0]
      ext x
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · left; simp [Q]
        · right; right; left; simp [Q]
        · right; right; right; exact congrArg Subtype.val Q.pts_last_eq
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp [Q]⟩
        · exact ⟨0, by simp [Q]⟩
        · exact ⟨1, by simp [Q]⟩
        · exact ⟨Fin.last 2, congrArg Subtype.val Q.pts_last_eq⟩
    refine ⟨2, Q, 2, Q, Copula.indep, Copula.indep, hrange, isCheckerboardOn_indep Q Q,
      isCheckerboardOn_indep Q Q, Copula.psi_indep.symm, ?_, ?_⟩
    · rw [Copula.indep_apply, hw_eq, sq]
    · rw [Copula.indep_apply, ha0, zero_mul, upperF_zero hw1, hw_eq, sub_self]
  · have ha0_pos : 0 < (a : ℝ) := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ha0)
    have hau' : a < u := Subtype.coe_lt_coe.mp hau
    let Q : StrictUnitPartition 3 := StrictUnitPartition.three a u ha0_pos hau' hu1
    obtain ⟨m, P, A, A₁, hA, hA₁, hA_psi, hAu, hAa⟩ :=
      exists_checkerboard_psi_upperF_three hu0 hu1 hw1 hw2 ha_star ha0_pos hau'
    have hrange : Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (a : ℝ), (u : ℝ), 1} := by
      ext x
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · left; simp [Q]
        · right; left; simp [Q]
        · right; right; left; simp [Q]
        · right; right; right; exact congrArg Subtype.val Q.pts_last_eq
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp [Q]⟩
        · exact ⟨1, by simp [Q]⟩
        · exact ⟨2, by simp [Q]⟩
        · exact ⟨Fin.last 3, congrArg Subtype.val Q.pts_last_eq⟩
    exact ⟨3, Q, m, P, A, A₁, hrange, hA, hA₁, hA_psi, hAu, hAa⟩

/-- **Proposition `\ref{prop:real_zgornja2}` (`a < 1` case)**: for `u ∈ (0, 1)`, `w ∈ [u², u]`,
and `a ∈ (u, u^{**}]` with `a < 1`, on `Q = StrictUnitPartition.three u a hu0 hua ha1`
(`{0, u, a, 1}`) there exist a symmetric checkerboard copula `A` on `Q × Q` and a checkerboard
copula `A₁` on `P × Q` such that `A = Ψ(A₁)`, `A(u, u) = w`, and `A(a, a) = g_{u,w}(a)`. -/
theorem exists_checkerboard_psi_upperG_three {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) {a : unitInterval}
    (hua : u < a) (ha1 : (a : ℝ) < 1) (ha_ss : (a : ℝ) ≤ upperStarStar u w) :
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A (StrictUnitPartition.three u a hu0 hua ha1)
        (StrictUnitPartition.three u a hu0 hua ha1) ∧
        IsCheckerboardOn A₁ P (StrictUnitPartition.three u a hu0 hua ha1) ∧
        A = A₁.psi ∧ A u u = w ∧ A a a = upperG u w a := by
  let uHat : unitInterval := unitInterval.symm u
  let aHat : unitInterval := unitInterval.symm a
  let wHat : ℝ := w + 1 - 2 * (u : ℝ)
  have huHat0 : 0 < (uHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr hu1
  have huHat1 : (uHat : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have hwHat1 : (uHat : ℝ) ^ 2 ≤ wHat := by
    rw [unitInterval.coe_symm_eq]
    dsimp only [wHat]
    linarith [show w + 1 - 2 * (u : ℝ) - (1 - (u : ℝ)) ^ 2 = w - (u : ℝ) ^ 2 by ring]
  have hwHat2 : wHat ≤ (uHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    dsimp only [wHat]
    linarith
  have haHat_star : upperStar (uHat : ℝ) wHat ≤ aHat := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    dsimp only [wHat]
    linarith [one_sub_upperStar_hat hu0 hw1]
  have haHat0 : 0 < (aHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr ha1
  have haHat_lt : aHat < uHat := unitInterval.symm_lt_symm.mpr hua
  obtain ⟨m, P, B, B₁, hB, hB₁, hB_psi, hBu, hBa⟩ :=
    exists_checkerboard_psi_upperF_three huHat0 huHat1 hwHat1 hwHat2 haHat_star haHat0 haHat_lt
  let Q_hat : StrictUnitPartition 3 := StrictUnitPartition.three aHat uHat haHat0 haHat_lt huHat1
  let Q : StrictUnitPartition 3 := StrictUnitPartition.three u a hu0 hua ha1
  have hQ_rev : Q_hat.rev = Q := by
    ext k
    rw [StrictUnitPartition.pts_rev, unitInterval.coe_symm_eq]
    fin_cases k
    · change 1 - (Q_hat.pts (Fin.last 3) : ℝ) = (Q.pts 0 : ℝ)
      rw [Q_hat.pts_last_eq, Q.pts_zero_eq]
      simp
    · change 1 - (Q_hat.pts 2 : ℝ) = (Q.pts 1 : ℝ)
      simp [Q_hat, Q, uHat]
    · change 1 - (Q_hat.pts 1 : ℝ) = (Q.pts 2 : ℝ)
      simp [Q_hat, Q, aHat]
    · change 1 - (Q_hat.pts 0 : ℝ) = (Q.pts (Fin.last 3) : ℝ)
      rw [Q_hat.pts_zero_eq, Q.pts_last_eq]
      simp
  refine ⟨m, P.rev, B.survival, B₁.survival, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Q_hat, Q, hQ_rev] using hB.survival
  · simpa only [Q_hat, Q, hQ_rev] using hB₁.survival
  · rw [hB_psi, psi_survival]
  · simp only [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B uHat uHat = w
    rw [hBu]
    dsimp only [wHat]
    ring
  · simp only [Copula.survival_apply]
    change (a : ℝ) + a - 1 + B aHat aHat = upperG u w a
    rw [hBa, upperG_eq_survival_upperF hw1 ⟨(Subtype.coe_lt_coe.mpr hua).le, ha1.le⟩]
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    ring

/-- **Proposition `\ref{prop:real_zgornja2}`**: for any `u ∈ (0, 1)`, `w ∈ [u², u]`, and
`a ∈ (u, u^{**}]`, there exist a symmetric checkerboard copula `A` on `Q × Q` with splitting
points `{0, u, a, 1}` and a checkerboard copula `A₁` on `P × Q` such that `A = Ψ(A₁)`,
`A(u, u) = w`, and `A(a, a) = g_{u,w}(a)`. -/
theorem exists_checkerboard_psi_upperG {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u)
    {a : unitInterval} (hua : (u : ℝ) < a) (ha_ss : (a : ℝ) ≤ upperStarStar u w) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (u : ℝ), (a : ℝ), 1} ∧
        IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        A u u = w ∧ A a a = upperG u w a := by
  rcases lt_or_eq_of_le (unitInterval.le_one a) with ha1 | ha1
  · have hua' : u < a := Subtype.coe_lt_coe.mp hua
    let Q : StrictUnitPartition 3 := StrictUnitPartition.three u a hu0 hua' ha1
    obtain ⟨m, P, A, A₁, hA, hA₁, hA_psi, hAu, hAa⟩ :=
      exists_checkerboard_psi_upperG_three hu0 hu1 hw1 hw2 hua' ha1 ha_ss
    have hrange : Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (u : ℝ), (a : ℝ), 1} := by
      ext x
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · left; simp [Q]
        · right; left; simp [Q]
        · right; right; left; simp [Q]
        · right; right; right; exact congrArg Subtype.val Q.pts_last_eq
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp [Q]⟩
        · exact ⟨1, by simp [Q]⟩
        · exact ⟨2, by simp [Q]⟩
        · exact ⟨Fin.last 3, congrArg Subtype.val Q.pts_last_eq⟩
    exact ⟨3, Q, m, P, A, A₁, hrange, hA, hA₁, hA_psi, hAu, hAa⟩
  · have hw_pos : 0 < w := (sq_pos_of_pos hu0).trans_le hw1
    have h1_le : (1 : ℝ) ≤ (u : ℝ) ^ 2 / w := by
      simpa only [ha1, upperStarStar_apply] using ha_ss
    have hw_le_sq : w ≤ (u : ℝ) ^ 2 := by
      simpa only [one_mul] using (le_div_iff₀ hw_pos).mp h1_le
    have hw_eq : w = (u : ℝ) ^ 2 := le_antisymm hw_le_sq hw1
    let Q : StrictUnitPartition 2 := StrictUnitPartition.two u hu0 hu1
    have hrange : Set.range (fun k ↦ (Q.pts k : ℝ)) = {0, (u : ℝ), (a : ℝ), 1} := by
      rw [ha1]
      ext x
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · left; simp [Q]
        · right; left; simp [Q]
        · right; right; right; exact congrArg Subtype.val Q.pts_last_eq
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp [Q]⟩
        · exact ⟨1, by simp [Q]⟩
        · exact ⟨Fin.last 2, congrArg Subtype.val Q.pts_last_eq⟩
        · exact ⟨Fin.last 2, congrArg Subtype.val Q.pts_last_eq⟩
    refine ⟨2, Q, 2, Q, Copula.indep, Copula.indep, hrange, isCheckerboardOn_indep Q Q,
      isCheckerboardOn_indep Q Q, Copula.psi_indep.symm, ?_, ?_⟩
    · rw [Copula.indep_apply, hw_eq, sq]
    · rw [Copula.indep_apply, ha1, mul_one, upperG_one hw1 hu1.le, hw_eq]
      ring

end Realizability

end Papers.arxiv_2610_13846

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.VertexBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2601_20039.AnalyticFkr
import Papers.arxiv_2601_20039.AnalyticOptimization
import Papers.arxiv_2601_20039.MeetingAndEdges

/-!
# Post-Rewiring Worst-Case Confinement Lower Bounds (§5.3 & Theorem 4.3)

Formalization of §5.3 and Theorem 4.3 from Vedat Levi Alev and
Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior* (`arXiv:2601.20039`):

1. Explicit §5.3 and §4.1 constants (`strongDetailedA`, `strongDetailedB`, `strongDetailedN`,
   `smallestNExpA`, `indepOfRExpA`, `indepOfRExpB`, `indepOfRExpU`, `indepOfRExpV`,
   `indepOfRConstC`, `strongSigmaSpecial`) and their sharp numerical bounds (`63194`, `63200`,
   `39 / 500 < strongSigmaSpecial < 1 / 6`, `strongSigmaSpecial⁻¹ = 7 + √33 ≤ 12.75`).
2. Detailed post-rewiring lower bound (`exists_subset_confinementProb_ge_strong_detailed`) via
consecutive edge and vertex flatifications and the
   asymptotically optimal `n ^ (-1 / 6)` specialization
   (`exists_subset_confinementProb_ge_one_sixth`).
3. Elimination of sparsity from the additive error (`exists_subset_confinementProb_ge_indep_of_r`).
4. Exact-cardinality worst-case confinement lower bounds (`#A = ⌊δ |V|⌋`) in both general
   `σ ∈ (0, 1 / 6)` and special `σ = (7 - √33) / 16` regimes, for regular / min-degree-`3`
   hypergraphs (`exists_subset_card_confinementProb_ge_strong_ii_general`,
   `exists_subset_card_confinementProb_ge_strong_ii_special`) and general hypergraphs without
   isolated vertices via 3-fold edge repetition
   (`exists_subset_card_confinementProb_ge_strong_i_general`,
   `exists_subset_card_confinementProb_ge_strong_i_special`).

## Main declarations

- `strongDetailedA`, `strongDetailedB`, `strongDetailedN`, `smallestNExpA`, `indepOfRExpA`,
  `indepOfRExpB`, `indepOfRExpU`, `indepOfRExpV`, `indepOfRConstC`, `strongSigmaSpecial`
- `strongDetailedA_eq`, `strongDetailedB_le`, `preLowerBoundN_le_strongDetailedN_of_mem_Icc`,
  `strongSigmaSpecial_gt`, `strongSigmaSpecial_lt`, `strongSigmaSpecial_inv`,
  `strongSigmaSpecial_inv_le`
- `exists_subset_confinementProb_ge_strong_detailed`,
  `exists_subset_confinementProb_ge_one_sixth`,
  `exists_subset_confinementProb_ge_indep_of_r`
- `exists_subset_card_confinementProb_ge_strong_ii_general`,
  `exists_subset_card_confinementProb_ge_strong_ii_special`,
  `exists_subset_card_confinementProb_ge_strong_i_general`,
  `exists_subset_card_confinementProb_ge_strong_i_special`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{TH:lower-bound-strong-detailed}` (§5.3): `strongDetailedA`, `strongDetailedB`,
  `strongDetailedN`, `strongDetailedA_eq`, `strongDetailedB_le`,
  `preLowerBoundN_le_strongDetailedN_of_mem_Icc`,
  `exists_subset_confinementProb_ge_strong_detailed`.
- `\label{RM:lower-bound-smallest-n-exp}` (§5.3): `smallestNExpA`,
  `exists_subset_confinementProb_ge_one_sixth`.
- `\label{CR:lower_bound_indep_of_r}` (§5.3): `indepOfRExpA`, `indepOfRExpB`, `indepOfRExpU`,
  `indepOfRExpV`, `indepOfRConstC`, `exists_subset_confinementProb_ge_indep_of_r`.
- `\label{TH:lower-bound-strong}` (§4.1 & §5.3): `strongSigmaSpecial`, `strongSigmaSpecial_gt`,
  `strongSigmaSpecial_lt`, `strongSigmaSpecial_inv`, `strongSigmaSpecial_inv_le`,
  `exists_subset_card_confinementProb_ge_strong_ii_general`,
  `exists_subset_card_confinementProb_ge_strong_ii_special`,
  `exists_subset_card_confinementProb_ge_strong_i_general`,
  `exists_subset_card_confinementProb_ge_strong_i_special`.

## Formalization notes

In `\label{TH:lower-bound-strong-detailed}` and `\label{CR:lower_bound_indep_of_r}`, the hypotheses
`1 ≤ avgUniformity H` and `μ ≤ 1 - β - 2 * η` (propagated from `\label{TH:pre-lower-bound-i}`) are
stated explicitly; both hold automatically in `\label{RM:lower-bound-smallest-n-exp}` and
`\label{TH:lower-bound-strong}` (`α = β = η = 1 / 6` and `α = β = σ, η = 2 σ` at
`σ = (7 - √33) / 16`). See `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open scoped Finset

noncomputable section

/-! ### Section 1: Explicit §5.3 and §4.1 constants and numerical bounds -/

section Constants

/-- Error coefficient `A_{TH:lower-bound-strong-detailed}(k, r) = preLowerBoundA k r`. -/
def strongDetailedA (k r : ℝ) : ℝ := preLowerBoundA k r

lemma strongDetailedA_def (k r : ℝ) : strongDetailedA k r = preLowerBoundA k r := by rfl

/-- Explicit polynomial form `strongDetailedA k r = (2 * k ^ 3 + k ^ 2) * r`. -/
theorem strongDetailedA_eq (k r : ℝ) : strongDetailedA k r = (2 * k ^ 3 + k ^ 2) * r := by
  rw [strongDetailedA_def, preLowerBoundA_def]; ring

/-- Error coefficient
`B_{TH:lower-bound-strong-detailed}(k, r, δ) = (2¹² C_{cor:thm0} / e²) k⁴ r⁴ δ⁻³`. -/
def strongDetailedB (k r δ : ℝ) : ℝ :=
  (2 ^ 12 * corThm0Const / Real.exp 1 ^ 2) * k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ)

lemma strongDetailedB_def (k r δ : ℝ) :
    strongDetailedB k r δ =
      (2 ^ 12 * corThm0Const / Real.exp 1 ^ 2) * k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ) := by rfl

private lemma two_pow_twelve_corThm0Const_div_exp_sq_le :
    (2 : ℝ) ^ 12 * corThm0Const / Real.exp 1 ^ 2 ≤ 63194 := by
  have hexp2 : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) two_ne_zero
  have hnum : (2 : ℝ) ^ 12 * 114 ≤ 63194 * (2.7182818283 : ℝ) ^ 2 := by norm_num
  rw [corThm0Const_def, div_le_iff₀ (by positivity)]; linarith

/-- Numerical bound `strongDetailedB k r δ ≤ 63194 * k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ)` (`δ ≥ 0`). -/
theorem strongDetailedB_le {k r δ : ℝ} (hδ : 0 ≤ δ) :
    strongDetailedB k r δ ≤ 63194 * k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ) := by
  rw [strongDetailedB_def]
  have hkr : 0 ≤ k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ) :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (zpow_nonneg hδ _)
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right two_pow_twelve_corThm0Const_div_exp_sq_le hkr

/-- Vertex-count threshold
`N_{TH:lower-bound-strong-detailed}(k, r, δ, α, β, η) =
max_{δ̃ ∈ [δ / 2, δ]} {N_{pre}(k, r, δ̃, α, β, η), (2 δ⁻¹)^(α⁻¹), 2^(β⁻¹)}`. -/
def strongDetailedN (k r δ α β η : ℝ) : ℝ :=
  max (max (preLowerBoundN k r (δ / 2) α β η) (preLowerBoundN k r δ α β η))
    (max ((2 * δ⁻¹) ^ (α⁻¹)) (2 ^ (β⁻¹)))

lemma strongDetailedN_def (k r δ α β η : ℝ) :
    strongDetailedN k r δ α β η =
      max (max (preLowerBoundN k r (δ / 2) α β η) (preLowerBoundN k r δ α β η))
        (max ((2 * δ⁻¹) ^ (α⁻¹)) (2 ^ (β⁻¹))) := by rfl

/-- For every `δt ∈ [δ / 2, δ]`, `preLowerBoundN k r δt α β η ≤ strongDetailedN k r δ α β η`. -/
theorem preLowerBoundN_le_strongDetailedN_of_mem_Icc {k r δ δt α β η : ℝ}
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hα : α < 1 / 2) (hη : 0 < η)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hδt : δt ∈ Set.Icc (δ / 2) δ) :
    preLowerBoundN k r δt α β η ≤ strongDetailedN k r δ α β η := by
  have hδ0 : 0 < δ := hδ.1
  have hp1 : 0 ≤ (1 - 2 * α)⁻¹ := inv_nonneg.mpr (by linarith)
  have hp2 : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hq_half : 0 < (δ / 2) * (1 - δ / 2) := mul_pos (half_pos hδ0) (by linarith [hδ.2])
  have hq_δ : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ.2)
  rw [strongDetailedN_def, preLowerBoundN_def, preLowerBoundN_def, preLowerBoundN_def]
  refine le_trans ?_ (le_max_left _ _)
  have hN4 : (((4 * (r * k) * k + 2 * (r * k)) / δt) ^ (η⁻¹)) ≤
      (((4 * (r * k) * k + 2 * (r * k)) / (δ / 2)) ^ (η⁻¹)) :=
    Real.rpow_le_rpow (div_nonneg (by positivity) ((half_pos hδ0).trans_le hδt.1).le)
      (div_le_div_of_nonneg_left (by positivity) (half_pos hδ0) hδt.1) hp2
  have hL : ∀ {q : ℝ}, 0 < q → q ≤ δt * (1 - δt) →
      max ((16 * (r * k) * k / (δt * (1 - δt))) ^ (1 - 2 * α)⁻¹)
          ((4 * (r * k) / (δt * (1 - δt))) ^ η⁻¹) ≤
        max ((16 * (r * k) * k / q) ^ (1 - 2 * α)⁻¹) ((4 * (r * k) / q) ^ η⁻¹) := fun hq0 hq ↦
    max_le
      ((Real.rpow_le_rpow (div_nonneg (by positivity) (hq0.trans_le hq).le)
        (div_le_div_of_nonneg_left (by positivity) hq0 hq) hp1).trans (le_max_left _ _))
      ((Real.rpow_le_rpow (div_nonneg (by positivity) (hq0.trans_le hq).le)
        (div_le_div_of_nonneg_left (by positivity) hq0 hq) hp2).trans (le_max_right _ _))
  have hR : max (max ((max (16 / (1 - 2 * η) ^ 2) (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^
        (2 * (1 - 2 * η)⁻¹)) (((4 * (r * k) * k + 2 * (r * k)) / δt) ^ η⁻¹))
      (k ^ (2 * (1 - α - β)⁻¹)) ≤
      max (max ((max (16 / (1 - 2 * η) ^ 2) (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^
        (2 * (1 - 2 * η)⁻¹)) (((4 * (r * k) * k + 2 * (r * k)) / (δ / 2)) ^ η⁻¹))
      (k ^ (2 * (1 - α - β)⁻¹)) :=
    max_le (max_le ((le_max_left _ _).trans (le_max_left _ _))
        (hN4.trans ((le_max_right _ _).trans (le_max_left _ _)))) (le_max_right _ _)
  rcases le_total δ (2 / 3) with hδ23 | hδ23
  · exact (max_le ((hL hq_half (by nlinarith [hδt.1, hδt.2, hδ23])).trans (le_max_left _ _))
      (hR.trans (le_max_right _ _))).trans (le_max_left _ _)
  · exact max_le ((hL hq_δ (by nlinarith [hδt.1, hδt.2, hδ23])).trans ((le_max_left _ _).trans
      (le_max_right _ _))) (hR.trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- Error coefficient `A_{RM:lower-bound-smallest-n-exp}(k, r, δ)` at `α = β = η = 1 / 6`. -/
def smallestNExpA (k r δ : ℝ) : ℝ :=
  63194 * r ^ 4 * k ^ 4 * δ ^ (-3 : ℤ) + 2 * r * k ^ 3 + r * k ^ 2 + k + 1

lemma smallestNExpA_def (k r δ : ℝ) :
    smallestNExpA k r δ =
      63194 * r ^ 4 * k ^ 4 * δ ^ (-3 : ℤ) + 2 * r * k ^ 3 + r * k ^ 2 + k + 1 := by rfl

/-- Uniformity exponent `a(α, η)` in `CR:lower_bound_indep_of_r` (note `2 (1 - α - β)⁻¹ < 2 η⁻¹`
whenever `μ > 0`, `α ≥ 0`, `η ∈ (0, 1 / 2)`). -/
def indepOfRExpA (α η : ℝ) : ℝ :=
  max (max (2 * (1 - 2 * α)⁻¹) (2 * (1 - 2 * η)⁻¹)) (2 * η⁻¹)

lemma indepOfRExpA_def (α η : ℝ) :
    indepOfRExpA α η = max (max (2 * (1 - 2 * α)⁻¹) (2 * (1 - 2 * η)⁻¹)) (2 * η⁻¹) := by rfl

/-- Sparsity exponent `b(α, η, μ, σ)` in `CR:lower_bound_indep_of_r`. -/
def indepOfRExpB (α η μ σ : ℝ) : ℝ :=
  max ((1 - 2 * α)⁻¹) (max ((η - σ)⁻¹) (4 * (μ - σ)⁻¹))

lemma indepOfRExpB_def (α η μ σ : ℝ) :
    indepOfRExpB α η μ σ = max ((1 - 2 * α)⁻¹) (max ((η - σ)⁻¹) (4 * (μ - σ)⁻¹)) := by rfl

/-- Exponent `u(α, η)` of `δ⁻¹` in `CR:lower_bound_indep_of_r`. -/
def indepOfRExpU (α η : ℝ) : ℝ := max ((1 - 2 * α)⁻¹) (max (η⁻¹) (α⁻¹))

lemma indepOfRExpU_def (α η : ℝ) :
    indepOfRExpU α η = max ((1 - 2 * α)⁻¹) (max (η⁻¹) (α⁻¹)) := by rfl

/-- Exponent `v(α, η)` of `(1 - δ)⁻¹` in `CR:lower_bound_indep_of_r`. -/
def indepOfRExpV (α η : ℝ) : ℝ := max ((1 - 2 * α)⁻¹) (η⁻¹)

lemma indepOfRExpV_def (α η : ℝ) : indepOfRExpV α η = max ((1 - 2 * α)⁻¹) (η⁻¹) := by rfl

/-- Leading constant `C(α, β, η)` in `CR:lower_bound_indep_of_r`. -/
def indepOfRConstC (α β η : ℝ) : ℝ :=
  max (max ((32 : ℝ) ^ ((1 - 2 * α)⁻¹)) ((4 / (1 - 2 * η)) ^ (4 * (1 - 2 * η)⁻¹)))
    (max ((12 : ℝ) ^ (η⁻¹)) (max ((2 : ℝ) ^ (α⁻¹)) ((2 : ℝ) ^ (β⁻¹))))

lemma indepOfRConstC_def (α β η : ℝ) :
    indepOfRConstC α β η =
      max (max ((32 : ℝ) ^ ((1 - 2 * α)⁻¹)) ((4 / (1 - 2 * η)) ^ (4 * (1 - 2 * η)⁻¹)))
        (max ((12 : ℝ) ^ (η⁻¹)) (max ((2 : ℝ) ^ (α⁻¹)) ((2 : ℝ) ^ (β⁻¹)))) := by rfl

/-- The special exponent `σ = (7 - √33) / 16 ≈ 0.07846` balancing `α = β = σ, η = 2 σ` in
Theorem `TH:lower-bound-strong`. -/
def strongSigmaSpecial : ℝ := (7 - Real.sqrt 33) / 16

lemma strongSigmaSpecial_def : strongSigmaSpecial = (7 - Real.sqrt 33) / 16 := by rfl

private lemma sqrt_33_bounds : (11 / 2 : ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < 23 / 4 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 2)).symm ▸ Real.sqrt_lt_sqrt (by norm_num)
    (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 4)).symm ▸ Real.sqrt_lt_sqrt (by norm_num)
    (by norm_num)⟩

/-- Lower bound `0.078 = 39 / 500 < strongSigmaSpecial`. -/
theorem strongSigmaSpecial_gt : (39 / 500 : ℝ) < strongSigmaSpecial := by
  rw [strongSigmaSpecial_def]; linarith [sqrt_33_bounds.2]

/-- Upper bound `strongSigmaSpecial < 1 / 6`. -/
theorem strongSigmaSpecial_lt : strongSigmaSpecial < 1 / 6 := by
  rw [strongSigmaSpecial_def]; linarith [sqrt_33_bounds.1]

/-- Exact reciprocal `strongSigmaSpecial⁻¹ = 7 + √33`. -/
theorem strongSigmaSpecial_inv : strongSigmaSpecial⁻¹ = 7 + Real.sqrt 33 := by
  rw [strongSigmaSpecial_def, inv_eq_of_mul_eq_one_right]
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num); nlinarith

/-- Numerical upper bound `7 + √33 ≤ 12.75`. -/
theorem strongSigmaSpecial_inv_le : 7 + Real.sqrt 33 ≤ (12.75 : ℝ) := by linarith [sqrt_33_bounds.2]

end Constants

/-! ### Section 2: Double rewiring and `TH:lower-bound-strong-detailed` (§5.3) -/

section DetailedLowerBound

variable {V E : Type*}

private lemma avgDegree_ge_one_of_min_or_reg {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg)) :
    1 ≤ avgDegree H := by
  have hn0 : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hm0 : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  rcases hmin_or_reg with hmin3 | ⟨d_reg, hreg⟩
  · rw [avgDegree_def, le_div_iff₀ hn0, one_mul]
    exact ((Finset.sum_const (1 : ℝ)).trans (by rw [nsmul_eq_mul, mul_one])).symm.trans_le
      (Finset.sum_le_sum fun v hv ↦ by exact_mod_cast le_trans (by norm_num) (hmin3 v hv))
  · have hd_eq := avgDegree_of_isRegular hV hreg
    have hd_pos : 0 < (d_reg : ℝ) :=
      pos_of_mul_pos_right (hd_eq ▸ card_edges_mul_avgUniformity_eq hV hE ▸
        mul_pos hm0 (by linarith)) hn0.le
    rw [hd_eq]; exact_mod_cast (by exact_mod_cast hd_pos : 1 ≤ d_reg)

private lemma zpow_neg_three (x : ℝ) : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]

private lemma exists_double_rewiring [DecidableEq V]
    {H : MultiHypergraph V E} {α β : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hnα : 2 ≤ (#H.verts : ℝ) ^ α) (hnβ : 2 ≤ (#H.verts : ℝ) ^ β) :
    ∃ H'' : MultiHypergraph V E,
      H''.verts = H.verts ∧ H''.edges = H.edges ∧ avgUniformity H'' = avgUniformity H ∧
      sparsity H'' = sparsity H ∧ avgDegree H'' = avgDegree H ∧
      (∀ v ∈ H''.verts, (H''.degree v : ℝ) ≤ avgDegree H * (#H.verts : ℝ) ^ α) ∧
      (∀ e ∈ H''.edges, (#(H''.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) ∧
      ((∀ v ∈ H''.verts, 3 ≤ H''.degree v) ∨ (∃ d_reg : ℕ, H''.IsRegular d_reg)) ∧
      (∀ A_t ⊆ H.verts, ∃ A ⊆ H.verts,
        (#A : ℝ) ≤ (#A_t : ℝ) + (#H.verts : ℝ) ^ (-α) * (#H.verts : ℝ) ∧
        confinementProb H'' A_t - (#H.verts : ℝ) ^ (-β) ≤ confinementProb H A) := by
  classical
  set n : ℝ := (#H.verts : ℝ); set k : ℝ := avgUniformity H; set d : ℝ := avgDegree H
  have hn0 : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hm0 : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hd1 : 1 ≤ d := avgDegree_ge_one_of_min_or_reg hV hE hk1 hmin_or_reg
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  set K : ℕ := Nat.floor (k * n ^ β); set D : ℕ := Nat.floor (d * n ^ α)
  have hceil_k : Nat.ceil k ≤ K :=
    Nat.le_floor ((Nat.ceil_lt_add_one hk0.le).le.trans (by nlinarith))
  obtain ⟨H', hV', hE', hdeg', hinc_le', _, hconf_edge, _, _⟩ := exists_edge_rewiring H hE hceil_k
  have hV'ne : H'.verts.Nonempty := hV' ▸ hV; have hE'ne : H'.edges.Nonempty := hE' ▸ hE
  have hd' : avgDegree H' = d := by
    dsimp only [d]; rw [avgDegree_def, avgDegree_def, hV']
    exact congrArg (· / n) (Finset.sum_congr rfl fun v hv ↦ by rw [hdeg' v hv])
  have hk' : avgUniformity H' = k := by
    have h1 := card_edges_mul_avgUniformity_eq hV'ne hE'ne; rw [hV', hE', hd'] at h1
    exact mul_left_cancel₀ hm0.ne' (h1.trans (card_edges_mul_avgUniformity_eq hV hE).symm)
  have hceil_d : Nat.ceil (avgDegree H') ≤ D :=
    hd' ▸ Nat.le_floor ((Nat.ceil_lt_add_one hd0.le).le.trans (by nlinarith))
  obtain ⟨H'', hV'', hE'', hinc'', hdeg_le'', _, hmin'', hconf_vert, _, _⟩ :=
    exists_vertex_rewiring H' hV'ne hceil_d
  have hV_all : H''.verts = H.verts := hV''.trans hV'
  have hE_all : H''.edges = H.edges := hE''.trans hE'
  have hk'' : avgUniformity H'' = k := by
    rw [avgUniformity_def, hE'', Finset.sum_congr rfl fun e he ↦ by rw [hinc'' e he],
      ← avgUniformity_def, hk']
  have hr'' : sparsity H'' = sparsity H := by rw [sparsity_def, sparsity_def, hV_all, hE_all]
  have hd'' : avgDegree H'' = d := by
    rw [avgDegree_eq_sparsity_mul_avgUniformity (hV_all ▸ hV) (hE_all ▸ hE), hr'', hk'',
      ← avgDegree_eq_sparsity_mul_avgUniformity hV hE]
  have hdeg_bound : ∀ v ∈ H''.verts, (H''.degree v : ℝ) ≤ d * n ^ α := fun v hv ↦
    (Nat.cast_le.mpr (hdeg_le'' v (hV'' ▸ hv))).trans (Nat.floor_le (by positivity))
  have hinc_bound : ∀ e ∈ H''.edges, (#(H''.inc e) : ℝ) ≤ k * n ^ β := fun e he ↦ by
    rw [hinc'' e (hE'' ▸ he)]
    exact (Nat.cast_le.mpr (hinc_le' e (hE' ▸ hE'' ▸ he))).trans (Nat.floor_le (by positivity))
  have hmin_reg'' :
      (∀ v ∈ H''.verts, 3 ≤ H''.degree v) ∨ (∃ d_reg : ℕ, H''.IsRegular d_reg) := by
    rcases hmin_or_reg with hmin3 | ⟨d_reg, hreg⟩
    · left
      have hd3 : 3 ≤ d := by
        dsimp only [d]; rw [avgDegree_def, le_div_iff₀ hn0]
        exact ((Finset.sum_const _).trans (by rw [nsmul_eq_mul, mul_comm])).symm.trans_le
          (Finset.sum_le_sum fun v hv ↦ by exact_mod_cast hmin3 v hv)
      have hD3 : 3 ≤ D := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ d * n ^ α by push_cast; nlinarith)
      intro v hv; have hvH : v ∈ H.verts := hV_all ▸ hv
      have := hmin'' v (hV'.symm ▸ hvH); rw [hdeg' v hvH] at this
      exact le_trans (le_min (hmin3 v hvH) hD3) this
    · right; refine ⟨d_reg, fun v hv ↦ ?_⟩
      have hd_eq : d = (d_reg : ℝ) := avgDegree_of_isRegular hV hreg
      have hD_ge : d_reg ≤ D := Nat.le_floor (by rw [← hd_eq]; nlinarith)
      have hle_all : ∀ w ∈ H''.verts, d_reg ≤ H''.degree w := fun w hw ↦ by
        have hwH : w ∈ H.verts := hV_all ▸ hw
        have := hmin'' w (hV'.symm ▸ hwH); rwa [hdeg' w hwH, hreg w hwH, min_eq_left hD_ge] at this
      have hsum_eq : ∑ w ∈ H''.verts, H''.degree w = ∑ _w ∈ H''.verts, d_reg := by
        have h1 : (∑ w ∈ H''.verts, (H''.degree w : ℝ)) = (#H.verts : ℝ) * (d_reg : ℝ) := by
          rw [← hV_all, ← hd_eq, ← hd'', avgDegree_def, mul_div_cancel₀ _ (hV_all ▸ hn0.ne')]
        have h2 : (∑ _w ∈ H''.verts, (d_reg : ℝ)) = (#H.verts : ℝ) * (d_reg : ℝ) := by
          rw [Finset.sum_const, hV_all, nsmul_eq_mul]
        exact_mod_cast h1.trans h2.symm
      exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq.symm v hv).symm
  refine ⟨H'', hV_all, hE_all, hk'', hr'', hd'', hdeg_bound, hinc_bound, hmin_reg'', ?_⟩
  let V₀ : Finset V := H'.verts.filter (fun v ↦ D < H'.degree v)
  let E₀ : Finset E := H.edges.filter (fun e ↦ K < #(H.inc e))
  have hV₀_card : (#V₀ : ℝ) ≤ n ^ (-α) * n := by
    have hs : (#V₀ : ℝ) * (d * n ^ α) = ∑ _v ∈ V₀, (d * n ^ α) := by simp [nsmul_eq_mul]
    have hmul : (#V₀ : ℝ) * (d * n ^ α) ≤ n * d :=
      hs.trans_le ((Finset.sum_le_sum fun v hv ↦ ((Nat.floor_lt (by positivity)).mp
        (Finset.mem_filter.mp hv).2).le).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
        (by rw [← hd', avgDegree_def, hV', mul_div_cancel₀ _ hn0.ne'])))
    rw [Real.rpow_neg hn0.le, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    exact le_of_mul_le_mul_right (by linarith : (#V₀ : ℝ) * n ^ α * d ≤ n * d) hd0
  have hE₀_card : (#E₀ : ℝ) / (#H.edges : ℝ) ≤ n ^ (-β) := by
    have hs : (#E₀ : ℝ) * (k * n ^ β) = ∑ _e ∈ E₀, (k * n ^ β) := by simp [nsmul_eq_mul]
    have hmul : (#E₀ : ℝ) * (k * n ^ β) ≤ (#H.edges : ℝ) * k :=
      hs.trans_le ((Finset.sum_le_sum fun e he ↦ ((Nat.floor_lt (by positivity)).mp
        (Finset.mem_filter.mp he).2).le).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
        (by dsimp only [k]; rw [avgUniformity_def, mul_div_cancel₀ _ hm0.ne'])))
    rw [Real.rpow_neg hn0.le, div_le_iff₀ hm0, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    exact le_of_mul_le_mul_right (by linarith : (#E₀ : ℝ) * n ^ β * k ≤ (#H.edges : ℝ) * k) hk0
  intro A_t hA_t
  refine ⟨A_t ∪ V₀, Finset.union_subset hA_t ((Finset.filter_subset _ _).trans hV'.le),
    ((Nat.cast_le.mpr (Finset.card_union_le A_t V₀)).trans_eq (Nat.cast_add _ _)).trans
      (by linarith), ?_⟩
  have hc_nat : #(confinedEdges H'' A_t) ≤ #(confinedEdges H (A_t ∪ V₀)) + #E₀ := by
    set S := confinedEdges H' (A_t ∪ V₀)
    exact (Finset.card_le_card (hconf_vert A_t)).trans ((Finset.sdiff_union_inter S E₀ ▸
      Finset.card_union_le (S \ E₀) (S ∩ E₀)).trans (Nat.add_le_add
        (Finset.card_le_card (hconf_edge (A_t ∪ V₀)))
        (Finset.card_le_card Finset.inter_subset_right)))
  have hreal : (#(confinedEdges H'' A_t) : ℝ) - (#E₀ : ℝ) ≤
      (#(confinedEdges H (A_t ∪ V₀)) : ℝ) := by
    have : (#(confinedEdges H'' A_t) : ℝ) ≤ (#(confinedEdges H (A_t ∪ V₀)) : ℝ) + (#E₀ : ℝ) :=
      by exact_mod_cast hc_nat
    linarith
  have hdiv : confinementProb H'' A_t - (#E₀ : ℝ) / (#H.edges : ℝ) ≤
      confinementProb H (A_t ∪ V₀) := by
    rw [confinementProb_def, hE_all, confinementProb_def, ← sub_div]
    exact div_le_div_of_nonneg_right hreal hm0.le
  linarith

/-- **Theorem `TH:lower-bound-strong-detailed`**: after consecutive hyperedge and vertex
flatifications, any multi-hypergraph `H` (`avgUniformity H ≥ 1`, either minimum vertex degree `≥ 3`
or regular) with `strongDetailedN k r δ α β η ≤ |V|` contains `A ⊆ H.verts` of density at most `δ`
satisfying `confinementProb H A ≥ f_kr k r δ - k |V|^(-α) - |V|^(-β) - strongDetailedA k r |V|^(-η)
- strongDetailedB k r δ |V|^(-μ)`. -/
theorem exists_subset_confinementProb_ge_strong_detailed [DecidableEq V]
    {H : MultiHypergraph V E} {α β δ η : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : strongDetailedN (avgUniformity H) (sparsity H) δ α β η ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          avgUniformity H * (#H.verts : ℝ) ^ (-α) -
          (#H.verts : ℝ) ^ (-β) -
          strongDetailedA (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η) -
          strongDetailedB (avgUniformity H) (sparsity H) δ *
            (#H.verts : ℝ) ^ (-((1 - α - β - η) * (1 - 2 * η) - α)) ≤
        confinementProb H A := by
  set n : ℝ := (#H.verts : ℝ); set k : ℝ := avgUniformity H; set r : ℝ := sparsity H
  set d : ℝ := avgDegree H; set μ : ℝ := (1 - α - β - η) * (1 - 2 * η) - α
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hδ0 : 0 < δ := hδ.1; have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hd1 : 1 ≤ d := avgDegree_ge_one_of_min_or_reg hV hE hk1 hmin_or_reg
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hr_ge : 1 / k ≤ r := (div_le_iff₀ hk0).mpr (hdrk ▸ hd1)
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hf1 : f_kr k r δ ≤ 1 := (f_kr_mem_Icc hk0 hr_ge ⟨hδ0.le, hδ.2.le⟩).2
  have hA_nn : 0 ≤ strongDetailedA k r * n ^ (-η) :=
    mul_nonneg (by rw [strongDetailedA_eq]; positivity) (Real.rpow_nonneg hn0.le _)
  have hB_nn : 0 ≤ strongDetailedB k r δ * n ^ (-μ) :=
    mul_nonneg (by rw [strongDetailedB_def, corThm0Const_def]; positivity)
      (Real.rpow_nonneg hn0.le _)
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · refine ⟨∅, Finset.empty_subset _, by simp [mul_nonneg hδ0.le hn0.le], ?_⟩
    simp only [neg_zero, Real.rpow_zero, mul_one]
    linarith [Real.rpow_nonneg hn0.le (-β), confinementProb_nonneg H ∅]
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · refine ⟨∅, Finset.empty_subset _, by simp [mul_nonneg hδ0.le hn0.le], ?_⟩
    simp only [neg_zero, Real.rpow_zero]
    linarith [mul_nonneg hk0.le (Real.rpow_nonneg hn0.le (-α)), confinementProb_nonneg H ∅]
  have hn_α : 2 * δ⁻¹ ≤ n ^ α := by
    have h1 : (2 * δ⁻¹) ^ (α⁻¹) ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hbase : 0 < 2 * δ⁻¹ := mul_pos two_pos (inv_pos.mpr hδ0)
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) h1 hα_pos.le
    rwa [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hp
  have hnα2 : 2 ≤ n ^ α := by linarith [(one_lt_inv₀ hδ0).mpr hδ.2]
  have hnβ2 : 2 ≤ n ^ β := by
    have h1 : (2 : ℝ) ^ (β⁻¹) ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hp := Real.rpow_le_rpow (by positivity) h1 hβ_pos.le
    rwa [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one] at hp
  obtain ⟨H'', hV'', hE'', hk'', hr'', hd'', hdeg'', hinc'', hmin_reg'', hlift⟩ :=
    exists_double_rewiring hV hE hk1 hmin_or_reg hnα2 hnβ2
  have hn_negα : n ^ (-α) ≤ δ / 2 := by
    rw [Real.rpow_neg hn0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hn0 _) (half_pos hδ0)]
    linarith [show 2 * δ⁻¹ = (δ / 2)⁻¹ by field_simp [hδ0.ne']]
  set δt : ℝ := δ - n ^ (-α)
  have hδt_Icc : δt ∈ Set.Icc (δ / 2) δ :=
    ⟨by dsimp only [δt]; linarith, by dsimp only [δt]; linarith [Real.rpow_pos_of_pos hn0 (-α)]⟩
  have hδt_Ioo : δt ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(half_pos hδ0).trans_le hδt_Icc.1, lt_of_le_of_lt hδt_Icc.2 hδ.2⟩
  have hn_pre : preLowerBoundN (avgUniformity H'') (sparsity H'') δt α β η ≤ (#H''.verts : ℝ) := by
    rw [hk'', hr'', hV'']
    exact (preLowerBoundN_le_strongDetailedN_of_mem_Icc
      hk0.le hr_pos.le hα.2 hη.1 hδ hδt_Icc).trans hn
  obtain ⟨A_t, hAt_sub, hAt_card, hAt_conf⟩ := exists_subset_confinementProb_ge_pre_sharp
    (hV'' ▸ hV) (hE'' ▸ hE) (hk'' ▸ hk1) (hd'' ▸ hd1) hα hδt_Ioo hη hμ_pos hμ_le
    (by simpa only [hd'', hV''] using hdeg'') (by simpa only [hk'', hV''] using hinc'')
    hmin_reg'' hn_pre
  rw [hk'', hr'', hV''] at hAt_conf; rw [hV''] at hAt_sub hAt_card
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := hlift A_t hAt_sub
  refine ⟨A, hA_sub, by calc (#A : ℝ) ≤ δt * n + n ^ (-α) * n := by linarith
    _ = δ * n := by dsimp only [δt]; ring, ?_⟩
  have hlip := abs_f_kr_sub_f_kr_le hk1 hr_ge ⟨hδ0.le, hδ.2.le⟩ ⟨hδt_Ioo.1.le, hδt_Ioo.2.le⟩
  rw [show |δ - δt| = n ^ (-α) by
    dsimp only [δt]; rw [sub_sub_cancel, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]] at hlip
  have hB_dom : 512 * corThm0Const * (r * k) ^ 4 / (Real.exp 1 ^ 2 * δt ^ 3) ≤
      strongDetailedB k r δ := by
    have h1 := div_le_div_of_nonneg_left
      (show 0 ≤ 512 * corThm0Const * (r * k) ^ 4 by rw [corThm0Const_def]; positivity)
      (by positivity : 0 < Real.exp 1 ^ 2 * (δ / 2) ^ 3)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hδ0).le hδt_Icc.1 3) (by positivity))
    refine h1.trans_eq ?_
    rw [strongDetailedB_def, zpow_neg_three]; field_simp [(Real.exp_pos 1).ne', hδ0.ne']; ring
  have hB_mul := mul_le_mul_of_nonneg_right hB_dom (Real.rpow_nonneg hn0.le (-μ))
  rw [← strongDetailedA_def] at hAt_conf
  linarith [le_abs_self (f_kr k r δ - f_kr k r δt), hlip, hAt_conf, hA_conf, hB_mul]

/-- **Remark `RM:lower-bound-smallest-n-exp`**: choosing `α = β = η = 1 / 6` in
`TH:lower-bound-strong-detailed` gives `μ = 1 / 6` and error `smallestNExpA k r δ * |V|^(-1 / 6)`
whenever `12 ^ 6 * k ^ 12 * r ^ 6 / (δ ^ 6 * (1 - δ) ^ 6) ≤ |V|`. -/
theorem exists_subset_confinementProb_ge_one_sixth [DecidableEq V]
    {H : MultiHypergraph V E} {δ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : 12 ^ 6 * avgUniformity H ^ 12 * sparsity H ^ 6 / (δ ^ 6 * (1 - δ) ^ 6) ≤
        (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          smallestNExpA (avgUniformity H) (sparsity H) δ * (#H.verts : ℝ) ^ (-(1 / 6 : ℝ)) ≤
        confinementProb H A := by
  set n : ℝ := (#H.verts : ℝ); set k : ℝ := avgUniformity H; set r : ℝ := sparsity H
  have hδ0 : 0 < δ := hδ.1; have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hd1 : 1 ≤ r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE ▸
    avgDegree_ge_one_of_min_or_reg hV hE hk1 hmin_or_reg
  have hδq : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ.2)
  have hδq_le1 : δ * (1 - δ) ≤ 1 := by nlinarith [hδ0, hδ.2]
  set B : ℝ := 12 * k ^ 2 * r / (δ * (1 - δ))
  have hB_ge_12k : 12 * k ≤ B := by
    dsimp only [B]; rw [le_div_iff₀ hδq]
    exact (mul_le_mul_of_nonneg_left hδq_le1 (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hd1 (by positivity)).trans_eq (by ring))
  have hB3 : 3 ≤ B := by linarith
  have hB_pow6 : B ^ 6 = 12 ^ 6 * k ^ 12 * r ^ 6 / (δ ^ 6 * (1 - δ) ^ 6) := by
    simp only [B, div_pow, mul_pow, ← pow_mul]
  have hpre_le : ∀ x : ℝ, δ * (1 - δ) / 2 ≤ x * (1 - x) → δ / 2 ≤ x → x < 1 →
      preLowerBoundN k r x (1 / 6) (1 / 6) (1 / 6) ≤ B ^ 6 := by
    intro x hxq hx_lo _
    have hx0 : 0 < x := (half_pos hδ0).trans_le hx_lo
    rw [preLowerBoundN_def]
    refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
    · rw [show (1 - 2 * (1 / 6 : ℝ))⁻¹ = 3 / 2 by norm_num]
      have h1 : 16 * (r * k) * k / (x * (1 - x)) ≤ (8 / 3 : ℝ) * B :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hδq) hxq).trans_eq
          (by dsimp only [B]; field_simp [hδq.ne']; ring)
      have h2 : (8 / 3 : ℝ) ≤ B ^ 3 :=
        (show (8 / 3 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hB3 3)
      have hbase : 16 * (r * k) * k / (x * (1 - x)) ≤ B ^ 4 :=
        h1.trans ((mul_le_mul_of_nonneg_right h2 (by linarith)).trans_eq (by ring))
      exact (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast B 4, ← Real.rpow_mul (by positivity),
          show (4 : ℕ) * (3 / 2 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast])
    · rw [show (1 / 6 : ℝ)⁻¹ = (6 : ℕ) by norm_num, Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ 6
      have h1 : 4 * (r * k) / (x * (1 - x)) ≤ 8 * (r * k) / (δ * (1 - δ)) :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hδq) hxq).trans_eq
          (by field_simp [hδq.ne']; ring)
      exact h1.trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hk1 hr_pos.le]) hδq.le)
    · rw [show 2 * (1 - 2 * (1 / 6 : ℝ))⁻¹ = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have h3 : max (16 / (1 - 2 * (1 / 6 : ℝ)) ^ 2)
          (((1 - 1 / 6 - 1 / 6 - 1 / 6) * (1 - 2 * (1 / 6)) - 1 / 6) * k) ≤ B ^ 2 :=
        max_le (by norm_num; nlinarith [hB_ge_12k, hk1]) (by nlinarith [hB_ge_12k, hk1])
      exact (pow_le_pow_left₀ (by positivity) h3 3).trans_eq (by ring)
    · rw [show (1 / 6 : ℝ)⁻¹ = (6 : ℕ) by norm_num, Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ 6
      have h1 : (4 * (r * k) * k + 2 * (r * k)) / x ≤ (8 * k ^ 2 * r + 4 * (r * k)) / δ :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hδ0) hx_lo).trans_eq
          (by field_simp [hδ0.ne']; ring)
      exact h1.trans ((div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hk1 hr_pos.le]) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδq (by nlinarith [hδ0, hδ.2])))
    · rw [show 2 * (1 - (1 / 6 : ℝ) - 1 / 6)⁻¹ = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact (pow_le_pow_right₀ hk1 (by omega : 3 ≤ 6)).trans
        (pow_le_pow_left₀ hk0.le (by linarith [hB_ge_12k]) 6)
  have hn_sd : strongDetailedN k r δ (1 / 6) (1 / 6) (1 / 6) ≤ n := by
    rw [strongDetailedN_def]
    refine (max_le (max_le ?_ ?_) (max_le ?_ ?_)).trans (hB_pow6 ▸ hn)
    · exact hpre_le (δ / 2) (by nlinarith [hδ0, hδ.2]) le_rfl (by linarith [hδ.2])
    · exact hpre_le δ (by linarith) (by linarith [hδ0]) hδ.2
    · rw [show (1 / 6 : ℝ)⁻¹ = (6 : ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
      refine pow_le_pow_left₀ (by positivity) ?_ 6
      exact (div_le_div_of_nonneg_right (by nlinarith [hd1, hk1]) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδq (by nlinarith [hδ0, hδ.2]))
    · rw [show (1 / 6 : ℝ)⁻¹ = (6 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ zero_le_two (by linarith [hB_ge_12k]) 6
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := exists_subset_confinementProb_ge_strong_detailed
    hV hE hk1 (by norm_num) (by norm_num) hδ (by norm_num) (by norm_num) (by norm_num)
    hmin_or_reg hn_sd
  refine ⟨A, hA_sub, hA_card, le_trans ?_ hA_conf⟩
  have hnn6 : 0 ≤ (#H.verts : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB_le : strongDetailedB k r δ * n ^ (-(1 / 6 : ℝ)) ≤
      63194 * k ^ 4 * r ^ 4 * δ ^ (-3 : ℤ) * n ^ (-(1 / 6 : ℝ)) :=
    mul_le_mul_of_nonneg_right (strongDetailedB_le hδ0.le (k := k) (r := r)) hnn6
  rw [show -((1 - (1 / 6 : ℝ) - 1 / 6 - 1 / 6) * (1 - 2 * (1 / 6)) - 1 / 6) = -(1 / 6 : ℝ) by
    norm_num] at hA_conf ⊢
  rw [smallestNExpA_def, strongDetailedA_eq]
  dsimp only [k, r, n] at hB_le hnn6 ⊢
  nlinarith [hB_le, hnn6]

end DetailedLowerBound

/-! ### Section 3: Sparsity-independent error bound (`CR:lower_bound_indep_of_r`) -/

section IndepOfR

variable {V E : Type*}

private lemma sum_verts_eq_grouped' {m : ℕ} {H : MultiHypergraph V E} {d_enum : Fin m → ℕ}
    (hd_inj : Function.Injective d_enum) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d_enum i)
    (g : ℕ → ℝ) :
    (1 / (#H.verts : ℝ)) * ∑ v ∈ H.verts, g (H.degree v) =
      ∑ i : Fin m, ((#(H.verts.filter (fun v ↦ H.degree v = d_enum i)) : ℝ) / (#H.verts : ℝ)) *
        g (d_enum i) := by
  classical
  let fib : Fin m → Finset V := fun i ↦ H.verts.filter (H.degree · = d_enum i)
  have hpart : H.verts = Finset.univ.biUnion fib := by
    ext v; simp only [fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hv ↦ let ⟨i, hi⟩ := hd_cover v hv; ⟨i, hv, hi⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fib := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ hvi hvj ↦
      hij (hd_inj ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))
  have hs : ∑ v ∈ H.verts, g (H.degree v) = ∑ i : Fin m, ∑ v ∈ fib i, g (H.degree v) :=
    (congrArg (∑ v ∈ ·, g (H.degree v)) hpart).trans (Finset.sum_biUnion hdisj)
  rw [hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ hv ↦ by rw [(Finset.mem_filter.mp hv).2],
    Finset.sum_const, nsmul_eq_mul]
  dsimp only [fib]; ring

private lemma exists_subset_confinementProb_ge_indep_small_r [DecidableEq V]
    {H : MultiHypergraph V E} {α β δ η σ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : 0 < σ)
    (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hσ_lt : σ < min η ((1 - α - β - η) * (1 - 2 * η) - α))
    (hσ_le : σ ≤ min α β)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hr_lt1 : sparsity H < 1) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-σ) ≤
        confinementProb H A := by
  classical
  set n : ℝ := (#H.verts : ℝ); set k : ℝ := avgUniformity H; set r : ℝ := sparsity H
  set d : ℝ := avgDegree H; set μ : ℝ := (1 - α - β - η) * (1 - 2 * η) - α
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hδ0 : 0 < δ := hδ.1; have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hd1 : 1 ≤ d := avgDegree_ge_one_of_min_or_reg hV hE hk1 hmin_or_reg
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hr_ge : 1 / k ≤ r := (div_le_iff₀ hk0).mpr (hdrk ▸ hd1)
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hd_lt_k : d < k := hdrk ▸ mul_lt_of_lt_one_left hk0 hr_lt1
  by_cases herr_big : 1 ≤ 63200 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ)
  · refine ⟨∅, Finset.empty_subset _, by simp [mul_nonneg hδ0.le hn0.le], ?_⟩
    linarith [(f_kr_mem_Icc hk0 hr_ge ⟨hδ0.le, hδ.2.le⟩).2, confinementProb_nonneg H ∅]
  push Not at herr_big
  have hδz : δ ^ (-3 : ℤ) = (δ ^ 3)⁻¹ := zpow_neg_three δ
  have hδz1 : 1 ≤ δ ^ (-3 : ℤ) :=
    hδz ▸ (one_le_inv₀ (pow_pos hδ0 3)).mpr (pow_le_one₀ hδ0.le hδ.2.le)
  have hk4_ge1 : 1 ≤ k ^ 4 := one_le_pow₀ hk1
  have hk4_δ : 1 ≤ k ^ 4 * δ ^ (-3 : ℤ) := one_le_mul_of_one_le_of_one_le hk4_ge1 hδz1
  have hn_negσ : n ^ (-σ) < δ ^ 3 / (63200 * k ^ 4) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 63200 * k ^ 4 * (δ ^ 3)⁻¹ * n ^ (-σ) < 1 := by rwa [← hδz]
    have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hδ0 3)
    rw [one_mul, mul_right_comm _ (δ ^ 3)⁻¹, inv_mul_cancel_right₀ (pow_ne_zero 3 hδ0.ne')] at h2
    linarith
  have hnσ_gt : 63200 * k ^ 4 / δ ^ 3 < n ^ σ := by
    have h := hn_negσ
    rwa [Real.rpow_neg hn0.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hn0 _) (by positivity),
      inv_div] at h
  have hnσ_63200 : 63200 < n ^ σ := by
    have := mul_le_mul_of_nonneg_left hk4_δ (by norm_num : (0 : ℝ) ≤ 63200)
    rw [mul_one, hδz, ← mul_assoc, ← div_eq_mul_inv] at this; linarith
  have hnα2 : 2 ≤ n ^ α := (by linarith : (2 : ℝ) ≤ n ^ σ).trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (le_min_iff.mp hσ_le).1)
  have hnβ2 : 2 ≤ n ^ β := (by linarith : (2 : ℝ) ≤ n ^ σ).trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (le_min_iff.mp hσ_le).2)
  obtain ⟨H'', hV'', hE'', hk'', hr'', hd'', hdeg'', hinc'', hmin_reg'', hlift⟩ :=
    exists_double_rewiring hV hE hk1 hmin_or_reg hnα2 hnβ2
  have hn_negα_le : n ^ (-α) ≤ n ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [(le_min_iff.mp hσ_le).1])
  have hn_negβ_le : n ^ (-β) ≤ n ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [(le_min_iff.mp hσ_le).2])
  have hn_negη_le : n ^ (-η) ≤ n ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [(lt_min_iff.mp hσ_lt).1])
  have hn_negμ_le : n ^ (-μ) ≤ n ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [(lt_min_iff.mp hσ_lt).2])
  set ε : ℝ := vertexBoundA_flip k r * n ^ (-η)
  have hAf_pos : 0 < vertexBoundA_flip k r := by
    rw [vertexBoundA_flip_def, ← hdrk]; linarith [mul_pos hd0 hk0]
  have hε_pos : 0 < ε := mul_pos hAf_pos (Real.rpow_pos_of_pos hn0 _)
  have hδ3_le : δ ^ 3 ≤ δ := by simpa using pow_le_pow_of_le_one hδ0.le hδ.2.le (by omega : 1 ≤ 3)
  have hnα_small : n ^ (-α) ≤ δ / 8 :=
    hn_negα_le.trans (hn_negσ.le.trans ((div_le_div₀ hδ0.le hδ3_le (by positivity)
      (by nlinarith [hk4_ge1] : (63200 : ℝ) ≤ 63200 * k ^ 4)).trans (by linarith)))
  have hε_small : ε ≤ δ / 8 := by
    have hAf_le : vertexBoundA_flip k r ≤ 3 * k ^ 2 := by
      rw [vertexBoundA_flip_def]
      have h1 : r * k ^ 2 ≤ k ^ 2 := mul_le_of_le_one_left (sq_nonneg k) hr_lt1.le
      have h2 : r * k ≤ k ^ 2 := (mul_le_of_le_one_left hk0.le hr_lt1.le).trans
        (by simpa using pow_le_pow_right₀ hk1 (by omega : 1 ≤ 2))
      linarith
    calc ε ≤ (3 * k ^ 2) * (δ ^ 3 / (63200 * k ^ 4)) :=
          mul_le_mul hAf_le (hn_negη_le.trans hn_negσ.le)
            (Real.rpow_nonneg hn0.le _) (by positivity)
      _ ≤ (3 * k ^ 4) * (δ / (63200 * k ^ 4)) :=
          mul_le_mul (by linarith [pow_le_pow_right₀ hk1 (by omega : 2 ≤ 4)])
            (div_le_div_of_nonneg_right hδ3_le (by positivity)) (by positivity) (by positivity)
      _ = 3 * δ / 63200 := by field_simp [hk0.ne']
      _ ≤ δ / 8 := by linarith
  set δt : ℝ := δ - n ^ (-α); set δt' : ℝ := δt - ε
  have hδt'_half : δ / 2 ≤ δt' := by dsimp only [δt', δt]; linarith
  have hδt'_mem : δt' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(half_pos hδ0).trans_le hδt'_half,
      by dsimp only [δt', δt]; linarith [hδ.2, Real.rpow_pos_of_pos hn0 (-α), hε_pos]⟩
  have hV''ne : H''.verts.Nonempty := hV'' ▸ hV
  have hE''ne : H''.edges.Nonempty := hE'' ▸ hE
  have hdeg_ge1 : ∀ v ∈ H''.verts, 1 ≤ H''.degree v := by
    rcases hmin_reg'' with hmin3 | ⟨d_reg, hreg⟩
    · exact fun v hv ↦ le_trans (by norm_num) (hmin3 v hv)
    · have hd_eq := avgDegree_of_isRegular hV''ne hreg
      have hd_reg1 : 1 ≤ d_reg := by exact_mod_cast (hd_eq ▸ hd'' ▸ hd1 : (1 : ℝ) ≤ d_reg)
      exact fun v hv ↦ hreg v hv ▸ hd_reg1
  have hsum_deg_lt : ∀ e ∈ H''.edges, ∑ v ∈ H''.inc e, (H''.degree v - 1) < #H''.edges := by
    have hσ_lt_1αβ : σ < 1 - α - β := by
      have h1 : 0 < 1 - α - β - η :=
        pos_of_mul_pos_left (by linarith [hμ_pos, hα.1]) (by linarith [hη.2] : 0 ≤ 1 - 2 * η)
      have hμ_ub : μ ≤ 1 - α - β - η := by
        dsimp only [μ]; linarith [mul_le_of_le_one_right h1.le (by linarith [hη.1] : 1 - 2 * η ≤ 1),
          hα.1]
      linarith [(lt_min_iff.mp hσ_lt).2, hη.1]
    have hk2_le : k ^ 2 ≤ n ^ (1 - α - β) := by
      have hk4_mul : k ^ 4 ≤ 63200 * k ^ 4 / δ ^ 3 := by
        have h := mul_le_mul (by linarith [hk4_ge1] : k ^ 4 ≤ 63200 * k ^ 4)
          hδz1 zero_le_one (by positivity)
        rwa [mul_one, hδz, ← div_eq_mul_inv] at h
      have hp := Real.rpow_le_rpow (by positivity) (hk4_mul.trans_lt hnσ_gt).le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast k 4, ← Real.rpow_mul hk0.le,
        show (4 : ℕ) * (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        ← Real.rpow_mul hn0.le] at hp
      exact hp.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have hrk2 : r * k ^ 2 * n ^ (α + β) ≤ (#H''.edges : ℝ) := by
      have hrn : r * n = (#H''.edges : ℝ) := by
        rw [hE'']; dsimp only [r]; rw [sparsity_def, div_mul_cancel₀ _ hn0.ne']
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_le hr_pos.le)
        (Real.rpow_nonneg hn0.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hn0, show 1 - α - β + (α + β) = 1 by ring,
          Real.rpow_one, hrn])
    intro e he
    rcases (H''.inc e).eq_empty_or_nonempty with hemp | hinc_ne
    · rw [hemp, Finset.sum_empty]; exact Finset.card_pos.mpr hE''ne
    · suffices hreal : ((∑ v ∈ H''.inc e, (H''.degree v - 1) : ℕ) : ℝ) < (#H''.edges : ℝ) by
        exact_mod_cast hreal
      rw [Nat.cast_sum]
      have hlt : ∑ v ∈ H''.inc e, ((H''.degree v - 1 : ℕ) : ℝ) <
          ∑ _v ∈ H''.inc e, (d * n ^ α) := by
        refine Finset.sum_lt_sum_of_nonempty hinc_ne fun v hv ↦ ?_
        have hvV := H''.inc_subset_verts he hv
        rw [Nat.cast_sub (hdeg_ge1 v hvV), Nat.cast_one]; linarith [hdeg'' v hvV]
      refine hlt.trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hinc'' e he)
        (mul_nonneg hd0.le (Real.rpow_nonneg hn0.le _))).trans ?_
      rw [hdrk, show (k * n ^ β) * (r * k * n ^ α) = r * k ^ 2 * (n ^ β * n ^ α) by ring,
        ← Real.rpow_add hn0, add_comm]
      exact hrk2
  let Dset : Finset ℕ := H''.verts.image H''.degree
  let m : ℕ := #Dset
  let φ : Fin m ≃ Dset := (Fintype.equivFinOfCardEq (Fintype.card_coe Dset)).symm
  let d_enum : Fin m → ℕ := fun i ↦ (φ i).1
  let x : Fin m → ℝ := fun i ↦ (d_enum i : ℝ)
  let u : Fin m → ℝ := fun i ↦ (#(H''.verts.filter (fun v ↦ H''.degree v = d_enum i)) : ℝ) / n
  have hd_inj : Function.Injective d_enum := Subtype.val_injective.comp φ.injective
  have hd_cover : ∀ v ∈ H''.verts, ∃ i, H''.degree v = d_enum i := fun v hv ↦
    ⟨φ.symm ⟨H''.degree v, Finset.mem_image_of_mem _ hv⟩, by simp [d_enum]⟩
  have hd_mem : ∀ i : Fin m, ∃ v ∈ H''.verts, H''.degree v = d_enum i := fun i ↦
    Finset.mem_image.mp (φ i).2
  have hu_nn : ∀ i, 0 ≤ u i := fun _ ↦ div_nonneg (Nat.cast_nonneg _) hn0.le
  have hu_sum : ∑ i, u i = 1 := by
    have h1 := sum_verts_eq_grouped' hd_inj hd_cover (H := H'') fun _ ↦ 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel (hV''.symm ▸ hn0.ne')] at h1
    dsimp only [u, n]; rw [← hV'']; simpa only [mul_one] using h1.symm
  have hx1 : ∀ i, 1 ≤ x i := fun i ↦ by
    obtain ⟨v, hv, hdv⟩ := hd_mem i; dsimp only [x]; exact_mod_cast hdv ▸ hdeg_ge1 v hv
  have hd_sum : d = ∑ i, x i * u i := by
    dsimp only [d]; rw [← hd'', avgDegree_def, ← one_div_mul_eq_div,
      sum_verts_eq_grouped' hd_inj hd_cover fun j ↦ (j : ℝ)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u, x]; rw [hV'']; ring
  obtain ⟨γ, ⟨hγ_mem, hγ_eq⟩, _⟩ :=
    existsUnique_gamma hu_nn hu_sum (fun i ↦ lt_of_lt_of_le zero_lt_one (hx1 i)) hδt'_mem
  have hγ_verts : (1 / (#H''.verts : ℝ)) * (∑ v ∈ H''.verts, (1 - (1 - γ) ^ (H''.degree v))) =
      δt' := by
    rw [sum_verts_one_sub_pow_degree_eq_grouped hd_inj hd_cover γ]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [u, x]; rw [hV'', Real.rpow_natCast]).trans hγ_eq
  have hgb := gamma_bounds hu_nn hu_sum zero_lt_one hx1 hd_sum hγ_mem hγ_eq
  have hγ_lo : δ / (2 * d) ≤ γ := by
    have hlow1 : δt' / d ≤ 1 - (1 - δt') ^ (1 / d) := by
      rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_gt1
      · simp only [← hd_eq1, div_one, Real.rpow_one, sub_sub_cancel, le_refl]
      · have hlt := mul_lt_one_sub_rpow (one_div_pos.mpr hd0) ((div_lt_one hd0).mpr hd_gt1)
          hδt'_mem.1 hδt'_mem.2
        rw [mul_one_div] at hlt; exact hlt.le
    exact (((le_of_eq (by ring : δ / (2 * d) = (δ / 2) / d)).trans
      (div_le_div_of_nonneg_right hδt'_half hd0.le)).trans hlow1).trans hgb.1
  let γI : unitInterval := ⟨γ, hγ_mem.1.le, hγ_mem.2.le⟩
  have hr_eq : r = d / k := (sparsity_def H).trans (card_edges_div_card_verts_eq hV hE hk0.ne')
  have hexp_ge : f_kr k r δt' ≤
      bernoulliExpectation H''.edges γ (fun B ↦ confinementProb H'' (coveredVerts H'' B)) := by
    simp only [confinementProb_def]; rcases hmin_reg'' with hmin3 | ⟨d_reg, hreg⟩
    · have hdeg2 : ∀ v ∈ H''.verts, 2 ≤ H''.degree v :=
        fun v hv ↦ le_trans (by norm_num) (hmin3 v hv)
      have hx3 : ∀ i, 3 ≤ x i := fun i ↦ by
        obtain ⟨v, hv, hdv⟩ := hd_mem i; dsimp only [x]; exact_mod_cast hdv ▸ hmin3 v hv
      have hgrp := bernoulliExpectation_confinedEdges_div_ge_grouped hV''ne hE''ne hdeg2 hsum_deg_lt
        hd_inj hd_cover (γ := γI) hγ_mem
      have hopt := (hard_optimization hu_nn hu_sum hk0 hx3 hd_sum hr_eq hγ_mem hγ_eq).1
      have hopt_eq : optF u x r γ =
          γ + (1 - γ) * ∏ i : Fin m, (1 - (1 - γ) ^ (d_enum i - 1)) ^ (u i * x i / r) := by
        rw [optF_def]; congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
        obtain ⟨v, hv, hdv⟩ := hd_mem i
        rw [show x i - 1 = ((d_enum i - 1 : ℕ) : ℝ) by
          dsimp only [x]; rw [Nat.cast_sub (hdv ▸ hdeg_ge1 v hv), Nat.cast_one], Real.rpow_natCast]
      refine hopt.trans (hopt_eq.trans_le ?_)
      have hcon : ∀ i : Fin m, u i * x i / r =
          (#(H''.verts.filter (fun v ↦ H''.degree v = d_enum i)) : ℝ) / (#H''.verts : ℝ) *
            (d_enum i : ℝ) / sparsity H'' := fun i ↦ by dsimp only [u, x, r, n]; rw [hV'', hr'']
      simp_rw [hcon]; simpa only [confinementProb_def, γI] using hgrp
    · have hd_eq := hd''.symm.trans (avgDegree_of_isRegular hV''ne hreg)
      have hd_reg1 : 1 ≤ d_reg := by exact_mod_cast (hd_eq ▸ hd1 : (1 : ℝ) ≤ (d_reg : ℝ))
      rcases eq_or_lt_of_le hd_reg1 with hd_eq1 | hd_gt1
      · subst hd_eq1; push_cast at hd_eq
        rw [f_kr_eq_self_of_mul_eq_one hk0.ne' (by linarith [hdrk, hd_eq])]
        have hγ_δt : γ = δt' := by
          have h1 : (1 / n) * (n * (1 - (1 - γ) ^ 1)) = δt' := by
            rw [← hγ_verts, Finset.sum_congr rfl fun v hv ↦ by rw [hreg v hv],
              Finset.sum_const, nsmul_eq_mul, hV'']
          rwa [← mul_assoc, one_div_mul_cancel hn0.ne', one_mul, pow_one, sub_sub_cancel] at h1
        have hber_card : bernoulliExpectation H''.edges γ
            (fun B ↦ (#B : ℝ) / (#H''.edges : ℝ)) = γ := by
          have hEne : (#H''.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE''ne)
          have hsum_eq : bernoulliExpectation H''.edges γ
              (fun B ↦ (#B : ℝ) / (#H''.edges : ℝ)) =
              (#H''.edges : ℝ)⁻¹ * ∑ e ∈ H''.edges, bernoulliExpectation H''.edges γ
                (fun B ↦ if ({e} : Finset E) ⊆ B then (1 : ℝ) else 0) := by
            rw [bernoulliExpectation_def, ← bernoulliExpectation_sum, bernoulliExpectation_def,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun B hB ↦ ?_
            rw [div_eq_inv_mul, mul_left_comm, show (#B : ℝ) = ∑ e ∈ H''.edges,
              if ({e} : Finset E) ⊆ B then (1 : ℝ) else 0 by
              simp only [Finset.singleton_subset_iff, Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hB)]]
          rw [hsum_eq, Finset.sum_congr rfl fun e he ↦ by
              rw [bernoulliExpectation_indicator,
                sum_bernoulliWeight_filter_subset (Finset.singleton_subset_iff.mpr he) γ,
                Finset.card_singleton, pow_one],
            Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hEne]
        conv_lhs => rw [← hγ_δt, ← hber_card]
        exact bernoulliExpectation_mono ⟨hγ_mem.1.le, hγ_mem.2.le⟩ fun B hB ↦
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
            (subset_confinedEdges_coveredVerts (Finset.mem_powerset.mp hB)))) (Nat.cast_nonneg _)
      · have hd_gt1' : 1 < d := by
          have : (2 : ℝ) ≤ (d_reg : ℝ) := by exact_mod_cast hd_gt1
          linarith [hd_eq]
        have hsum_reg : ∀ e ∈ H''.edges, #(H''.inc e) * (d_reg - 1) < #H''.edges := fun e he ↦ by
          have := hsum_deg_lt e he
          rwa [Finset.sum_congr rfl fun v hv ↦ by rw [hreg v (H''.inc_subset_verts he hv)],
            Finset.sum_const, smul_eq_mul] at this
        have hreg_exp := bernoulliExpectation_confinedEdges_div_ge_regular hV''ne hE''ne hreg
          hd_gt1 hsum_reg (γ := γI) hγ_mem
        rw [hr''] at hreg_exp
        have hγ_rpow : γ = 1 - (1 - δt') ^ (1 / d) := by
          have h2 : (1 / n) * (n * (1 - (1 - γ) ^ d_reg)) = δt' := by
            rw [← hγ_verts, Finset.sum_congr rfl fun v hv ↦ by rw [hreg v hv],
              Finset.sum_const, nsmul_eq_mul, hV'']
          rw [← mul_assoc, one_div_mul_cancel hn0.ne', one_mul] at h2
          have hpow : (1 - γ) ^ d = 1 - δt' := by
            rw [show d = (d_reg : ℝ) from hd_eq, Real.rpow_natCast]; linarith
          linarith [show 1 - γ = (1 - δt') ^ (1 / d) by
            rw [← hpow, ← Real.rpow_mul (sub_pos.mpr hγ_mem.2).le,
              mul_one_div_cancel hd0.ne', Real.rpow_one]]
        have hconst := hard_optimization_const_eval (m := 1) (u := fun _ ↦ (1 : ℝ))
          (Fin.sum_univ_one _) hd_gt1' hk0 hr_eq hδt'_mem hγ_rpow
        have hopt1 : optF (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ d) r γ =
            γ + (1 - γ) * (1 - (1 - γ) ^ (d_reg - 1)) ^ ((d_reg : ℝ) / r) := by
          rw [optF_def, Fin.prod_univ_one, one_mul, show d = (d_reg : ℝ) from hd_eq,
            show ((d_reg : ℝ) - 1) = ((d_reg - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub hd_reg1, Nat.cast_one], Real.rpow_natCast]
        rw [← hconst, hopt1]; exact hreg_exp
  have hBflip_le : 2 * vertexBoundB_flip k r γ ≤ 15000 * k ^ 4 * δ ^ (-3 : ℤ) := by
    have hlog : (1 / 2 : ℝ) * γ ≤ -Real.log (1 - (1 / 2 : ℝ) * γ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [hγ_mem.2] : 0 < 1 - (1 / 2 : ℝ) * γ)]
    have hlog_sq : ((1 / 2 : ℝ) * γ) ^ 2 ≤ Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 := by
      simpa using pow_le_pow_left₀ (mul_nonneg (by norm_num) hγ_mem.1.le) hlog 2
    have hγ3 : (1 / 4 : ℝ) * (δ / (2 * d)) ^ 3 ≤ (1 / 4 : ℝ) * γ ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ_lo 3) (by norm_num)
    have hγ_cub : δ ^ 3 / (32 * d ^ 3) ≤ γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 :=
      ((le_of_eq (by ring)).trans hγ3).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlog_sq hγ_mem.1.le))
    have hexp2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by
      have := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) two_ne_zero; linarith
    have hden_lo : 4 * (δ ^ 3 / (32 * d ^ 3)) ≤
        Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 := by
      simpa [mul_assoc] using mul_le_mul hexp2 hγ_cub
        (div_nonneg (pow_nonneg hδ0.le 3) (by positivity)) (by positivity)
    rw [vertexBoundB_flip_def, corThm0Const_def, ← hdrk, hδz]
    have hdiv : 8 * 114 * d / (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) ≤
        7296 * k ^ 4 * (δ ^ 3)⁻¹ :=
      (div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (div_pos (pow_pos hδ0 3) (mul_pos (by norm_num) (pow_pos hd0 3))))
        hden_lo).trans ((le_of_eq (by field_simp [hδ0.ne', hd0.ne']; ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hd0.le hd_lt_k.le 4) (by norm_num))
          (inv_nonneg.mpr (pow_nonneg hδ0.le 3))))
    linarith [hdiv, (hδz ▸ hk4_δ : 1 ≤ k ^ 4 * (δ ^ 3)⁻¹)]
  set b : ℝ := vertexBoundB_flip k r γ * n ^ (-μ)
  have hb0 : 0 ≤ b := by
    refine mul_nonneg ?_ (Real.rpow_nonneg hn0.le _)
    rw [vertexBoundB_flip_def, corThm0Const_def, ← hdrk]
    exact add_nonneg (div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hγ_mem.1.le) (sq_nonneg _))) zero_le_two
  have h2b_le : 2 * b ≤ 15000 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    ((mul_le_mul hBflip_le hn_negμ_le (Real.rpow_nonneg hn0.le _)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk0.le 4))
        (zpow_nonneg hδ0.le (-3)))).trans_eq' (by dsimp only [b]; ring)).trans_eq (by ring)
  have hterm_nn : 0 ≤ k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hk0.le 4) (zpow_nonneg hδ0.le (-3)))
      (Real.rpow_nonneg hn0.le (-σ))
  have hb1 : b < 1 := by linarith
  have hP_ge : 1 - b ≤ ∑ B ∈ H''.edges.powerset.filter
      (fun B ↦ (#(coveredVerts H'' B) : ℝ) / n ≤ δt), bernoulliWeight H''.edges γ B := by
    have hw := sum_bernoulliWeight_coveredVerts_le hV''ne hE''ne (hd'' ▸ hd1) hγ_mem hμ_le
      (by simpa only [hk'', hV''] using hinc'') (η := η)
    have hsum_eq : (1 / (#H''.verts : ℝ)) * ∑ v ∈ H''.verts, (1 - (1 - γ) ^ H''.degree v) +
        vertexBoundA_flip (avgUniformity H'') (sparsity H'') * (#H''.verts : ℝ) ^ (-η) = δt := by
      rw [hk'', hr'', hγ_verts, hV'']; dsimp only [δt', δt, ε, k, r, n]; ring
    rwa [hsum_eq, hk'', hr'', hV''] at hw
  obtain ⟨B, _, hBP, hBX⟩ := exists_bernoulli_ge_expectation_sub_two_mul
    (U := H''.edges) (γ := γI) (X := fun B ↦ confinementProb H'' (coveredVerts H'' B))
    (P := fun B ↦ (#(coveredVerts H'' B) : ℝ) / n ≤ δt)
    (fun _ _ ↦ ⟨confinementProb_nonneg H'' _, confinementProb_le_one H'' _⟩) hb0 hb1 hP_ge
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := hlift (coveredVerts H'' B)
    (hV'' ▸ coveredVerts_subset_verts H'' B)
  refine ⟨A, hA_sub, by have := (div_le_iff₀ hn0).mp hBP; dsimp only [δt] at this ⊢; linarith, ?_⟩
  have hlip := abs_f_kr_sub_f_kr_le hk1 hr_ge ⟨hδ0.le, hδ.2.le⟩ ⟨hδt'_mem.1.le, hδt'_mem.2.le⟩
  rw [show |δ - δt'| = n ^ (-α) + ε by
    dsimp only [δt', δt]
    rw [show δ - (δ - n ^ (-α) - ε) = n ^ (-α) + ε by ring,
      abs_of_pos (add_pos (Real.rpow_pos_of_pos hn0 _) hε_pos)]] at hlip
  have hk_pow : k ≤ k ^ 4 ∧ k ^ 2 ≤ k ^ 4 ∧ k ^ 3 ≤ k ^ 4 :=
    ⟨by simpa using pow_le_pow_right₀ hk1 (by omega : 1 ≤ 4),
     pow_le_pow_right₀ hk1 (by omega : 2 ≤ 4), pow_le_pow_right₀ hk1 (by omega : 3 ≤ 4)⟩
  have hbase_ge1 : ∀ j : ℝ, 0 ≤ j → j * k ^ 4 ≤ j * k ^ 4 * δ ^ (-3 : ℤ) := fun j hj ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδz1 (mul_nonneg hj (by positivity))
  have ht1 : k * n ^ (-α) ≤ 1 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    (mul_le_mul hk_pow.1 hn_negα_le (Real.rpow_nonneg hn0.le _) (by positivity)).trans
      (by simpa [one_mul] using
        mul_le_mul_of_nonneg_right (hbase_ge1 1 zero_le_one) (Real.rpow_nonneg hn0.le (-σ)))
  have ht2 : k * ε ≤ 3 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) := by
    have hkAf : k * vertexBoundA_flip k r ≤ 3 * k ^ 4 := by
      rw [vertexBoundA_flip_def]
      have h1 : r * k ^ 3 ≤ k ^ 4 := (mul_le_of_le_one_left (by positivity) hr_lt1.le).trans
        hk_pow.2.2
      have h2 : r * k ^ 2 ≤ k ^ 4 := (mul_le_of_le_one_left (by positivity) hr_lt1.le).trans
        hk_pow.2.1
      linarith
    exact ((mul_le_mul hkAf hn_negη_le (Real.rpow_nonneg hn0.le _) (by positivity)).trans_eq'
      (by dsimp only [ε]; ring)).trans (mul_le_mul_of_nonneg_right (hbase_ge1 3 (by norm_num))
        (Real.rpow_nonneg hn0.le _))
  have ht3 : n ^ (-β) ≤ 1 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    hn_negβ_le.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hk4_δ (Real.rpow_nonneg hn0.le (-σ)))
  have hlip' : f_kr k r δ - f_kr k r δt' ≤ k * n ^ (-α) + k * ε :=
    ((le_abs_self (f_kr k r δ - f_kr k r δt')).trans hlip).trans_eq (by ring)
  linarith [ht1, ht2, ht3, h2b_le, hterm_nn, hlip', hexp_ge, hBX, hA_conf,
    mul_nonneg hk0.le (Real.rpow_nonneg hn0.le (-α)), mul_nonneg hk0.le hε_pos.le]

private lemma prod5_le {c C k r d1 d2 a₀ a b₀ b u₀ u v₀ v : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C) (hk1 : 1 ≤ k) (ha : a₀ ≤ a)
    (hr1 : 1 ≤ r) (hb : b₀ ≤ b) (hd1 : 1 ≤ d1) (hu : u₀ ≤ u)
    (hd2 : 1 ≤ d2) (hv : v₀ ≤ v) :
    c * k ^ a₀ * r ^ b₀ * d1 ^ u₀ * d2 ^ v₀ ≤ C * k ^ a * r ^ b * d1 ^ u * d2 ^ v :=
  have h1 : 0 ≤ C * k ^ a := mul_nonneg (hc0.trans hc) (Real.rpow_nonneg (zero_le_one.trans hk1) a)
  have h2 : 0 ≤ C * k ^ a * r ^ b := mul_nonneg h1 (Real.rpow_nonneg (zero_le_one.trans hr1) b)
  have h3 : 0 ≤ C * k ^ a * r ^ b * d1 ^ u :=
    mul_nonneg h2 (Real.rpow_nonneg (zero_le_one.trans hd1) u)
  mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hk1 ha)
    (Real.rpow_nonneg (zero_le_one.trans hk1) _) (hc0.trans hc))
    (Real.rpow_le_rpow_of_exponent_le hr1 hb) (Real.rpow_nonneg (zero_le_one.trans hr1) _) h1)
    (Real.rpow_le_rpow_of_exponent_le hd1 hu) (Real.rpow_nonneg (zero_le_one.trans hd1) _) h2)
    (Real.rpow_le_rpow_of_exponent_le hd2 hv) (Real.rpow_nonneg (zero_le_one.trans hd2) _) h3

private lemma strongDetailedN_le_of_indep_of_r {k r α β δ η σ n : ℝ}
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hσ_lt : σ < min η ((1 - α - β - η) * (1 - 2 * η) - α))
    (hσ_le : σ ≤ min α β) (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hn : indepOfRConstC α β η * k ^ (indepOfRExpA α η) *
        r ^ (indepOfRExpB α η ((1 - α - β - η) * (1 - 2 * η) - α) σ) *
        δ ^ (-indepOfRExpU α η) * (1 - δ) ^ (-indepOfRExpV α η) ≤ n) :
    strongDetailedN k r δ α β η ≤ n ∧
      r ^ ((η - σ)⁻¹) ≤ n ∧ r ^ (4 * ((1 - α - β - η) * (1 - 2 * η) - α - σ)⁻¹) ≤ n := by
  let μ : ℝ := (1 - α - β - η) * (1 - 2 * η) - α
  have hδ0 : 0 < δ := hδ.1; have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hα_pos : 0 < α := hσ.1.trans_le (le_min_iff.mp hσ_le).1
  have hβ_pos : 0 < β := hσ.1.trans_le (le_min_iff.mp hσ_le).2
  have hp1_pos : 0 < (1 - 2 * α)⁻¹ := inv_pos.mpr (by linarith only [hα.2])
  have hp2_pos : 0 < η⁻¹ := inv_pos.mpr hη.1
  have hη_sub : 0 < η - σ := sub_pos.mpr (lt_min_iff.mp hσ_lt).1
  have ha1 : 2 * (1 - 2 * α)⁻¹ ≤ indepOfRExpA α η := (le_max_left _ _).trans (le_max_left _ _)
  have ha2 : 2 * (1 - 2 * η)⁻¹ ≤ indepOfRExpA α η := (le_max_right _ _).trans (le_max_left _ _)
  have ha3 : 2 * η⁻¹ ≤ indepOfRExpA α η := le_max_right _ _
  have ha5 : 2 * (1 - α - β)⁻¹ ≤ indepOfRExpA α η := by
    have h1 : 0 < 1 - α - β - η := pos_of_mul_pos_left (by linarith only [hμ_pos, hα.1])
      (by linarith only [hη.2] : 0 ≤ 1 - 2 * η)
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hη.1 (by linarith only [h1])) zero_le_two).trans ha3
  have hb1 : (1 - 2 * α)⁻¹ ≤ indepOfRExpB α η μ σ := le_max_left _ _
  have hb2 : (η - σ)⁻¹ ≤ indepOfRExpB α η μ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hb3 : 4 * (μ - σ)⁻¹ ≤ indepOfRExpB α η μ σ := (le_max_right _ _).trans (le_max_right _ _)
  have hb_η : η⁻¹ ≤ indepOfRExpB α η μ σ := (inv_anti₀ hη_sub (by linarith only [hσ.1])).trans hb2
  have hC_2b : (2 : ℝ) ^ (β⁻¹) ≤ indepOfRConstC α β η :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC1 : 1 ≤ indepOfRConstC α β η :=
    (Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hβ_pos.le)).trans hC_2b
  have hd1_ge1 : 1 ≤ δ⁻¹ := ((one_lt_inv₀ hδ0).mpr hδ.2).le
  have hd2_ge1 : 1 ≤ (1 - δ)⁻¹ := ((one_lt_inv₀ (sub_pos.mpr hδ.2)).mpr (by linarith only [hδ0])).le
  have hd1_nn : 0 ≤ δ⁻¹ := zero_le_one.trans hd1_ge1
  have hd2_nn : 0 ≤ (1 - δ)⁻¹ := zero_le_one.trans hd2_ge1
  have ha0 : 0 ≤ indepOfRExpA α η := (mul_nonneg zero_le_two hp1_pos.le).trans ha1
  have hb0 : 0 ≤ indepOfRExpB α η μ σ := hp1_pos.le.trans hb1
  have hu0 : 0 ≤ indepOfRExpU α η := hp1_pos.le.trans (le_max_left _ _)
  have hv0 : 0 ≤ indepOfRExpV α η := hp1_pos.le.trans (le_max_left _ _)
  have hM : indepOfRConstC α β η * k ^ (indepOfRExpA α η) * r ^ (indepOfRExpB α η μ σ) *
      (δ⁻¹) ^ (indepOfRExpU α η) * ((1 - δ)⁻¹) ^ (indepOfRExpV α η) ≤ n := by
    dsimp only [μ]
    rwa [Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le,
      Real.inv_rpow (sub_pos.mpr hδ.2).le, ← Real.rpow_neg (sub_pos.mpr hδ.2).le]
  have dom : ∀ (c a₀ b₀ u₀ v₀ : ℝ), 0 ≤ c → c ≤ indepOfRConstC α β η →
      a₀ ≤ indepOfRExpA α η → b₀ ≤ indepOfRExpB α η μ σ → u₀ ≤ indepOfRExpU α η →
      v₀ ≤ indepOfRExpV α η →
      c * k ^ a₀ * r ^ b₀ * (δ⁻¹) ^ u₀ * ((1 - δ)⁻¹) ^ v₀ ≤ n :=
    fun c a₀ b₀ u₀ v₀ hc0 hc ha' hb' hu' hv' ↦
      (prod5_le hc0 hc hk1 ha' hr1 hb' hd1_ge1 hu' hd2_ge1 hv').trans hM
  have hexpand : ∀ (c₀ : ℝ), 0 ≤ c₀ → ∀ (p : ℝ),
      (c₀ * k ^ 2 * r * δ⁻¹ * (1 - δ)⁻¹) ^ p =
        c₀ ^ p * k ^ (2 * p) * r ^ p * (δ⁻¹) ^ p * ((1 - δ)⁻¹) ^ p := fun c₀ hc₀ p ↦ by
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg hc₀ (sq_nonneg k)) hr0.le) hd1_nn)
        hd2_nn,
      Real.mul_rpow (mul_nonneg (mul_nonneg hc₀ (sq_nonneg k)) hr0.le) hd1_nn,
      Real.mul_rpow (mul_nonneg hc₀ (sq_nonneg k)) hr0.le, Real.mul_rpow hc₀ (sq_nonneg k),
      ← Real.rpow_natCast k 2, ← Real.rpow_mul hk0.le, Nat.cast_two]
  have h12_bound : (12 * k ^ 2 * r * δ⁻¹ * (1 - δ)⁻¹) ^ (η⁻¹) ≤ n := by
    rw [hexpand 12 (by norm_num) (η⁻¹)]
    exact dom _ _ _ _ _ (Real.rpow_nonneg (by norm_num) _)
      ((le_max_left _ _).trans (le_max_right _ _)) ha3 hb_η
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hpre_dom : ∀ x : ℝ, δ * (1 - δ) / 2 ≤ x * (1 - x) → δ / 2 ≤ x → x < 1 →
      preLowerBoundN k r x α β η ≤ n := by
    intro x hxq hx_lo _
    have hδq : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ.2)
    have hqx : 0 < x * (1 - x) := (half_pos hδq).trans_le hxq
    have hx0 : 0 < x := (half_pos hδ0).trans_le hx_lo
    rw [preLowerBoundN_def]
    refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
    · have hbase : 16 * (r * k) * k / (x * (1 - x)) ≤ 32 * k ^ 2 * r * δ⁻¹ * (1 - δ)⁻¹ :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hδq) hxq).trans_eq
          (by field_simp [hδ0.ne', (sub_pos.mpr hδ.2).ne']; ring)
      refine (Real.rpow_le_rpow (div_nonneg (by positivity) hqx.le) hbase hp1_pos.le).trans ?_
      rw [hexpand 32 (by norm_num) ((1 - 2 * α)⁻¹)]
      exact dom _ _ _ _ _ (Real.rpow_nonneg (by norm_num) _)
        ((le_max_left _ _).trans (le_max_left _ _)) ha1 hb1 (le_max_left _ _) (le_max_left _ _)
    · have h1 : 4 * (r * k) / (x * (1 - x)) ≤ 8 * k * r * δ⁻¹ * (1 - δ)⁻¹ :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hδq) hxq).trans_eq
          (by field_simp [hδ0.ne', (sub_pos.mpr hδ.2).ne']; ring)
      have h2 : 8 * k ≤ 12 * k ^ 2 := by nlinarith only [hk1]
      exact (Real.rpow_le_rpow (div_nonneg (by positivity) hqx.le)
        (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 hr0.le) hd1_nn) hd2_nn)) hp2_pos.le).trans h12_bound
    · rcases le_total (16 / (1 - 2 * η) ^ 2) (μ * k) with hm | hm
      · rw [max_eq_right hm]
        have hμ1 : μ ≤ 1 := by
          have : 0 ≤ (1 - α - β - η) * (1 - 2 * η) :=
            mul_nonneg (by nlinarith only [hμ_pos, hα.1, hη.2]) (by linarith only [hη.2])
          dsimp only [μ]; nlinarith only [hμ_le, hβ.1, hη.1]
        have hpow := Real.rpow_le_rpow (mul_nonneg hμ_pos.le hk0.le)
          (mul_le_of_le_one_left hk0.le hμ1)
          (mul_nonneg zero_le_two (inv_nonneg.mpr (by linarith only [hη.2] : 0 ≤ 1 - 2 * η)))
        have hd := dom 1 (2 * (1 - 2 * η)⁻¹) 0 0 0 zero_le_one hC1 ha2 hb0 hu0 hv0
        simpa [one_mul, Real.rpow_zero] using hpow.trans (by simpa using hd)
      · rw [max_eq_left hm]
        have h40 : 0 ≤ 4 / (1 - 2 * η) := div_nonneg (by norm_num) (by linarith only [hη.2])
        rw [show (16 / (1 - 2 * η) ^ 2) ^ (2 * (1 - 2 * η)⁻¹) =
            (4 / (1 - 2 * η)) ^ (4 * (1 - 2 * η)⁻¹) by
          rw [show 16 / (1 - 2 * η) ^ 2 = (4 / (1 - 2 * η)) ^ (2 : ℕ) by rw [div_pow]; norm_num,
            ← Real.rpow_natCast (4 / (1 - 2 * η)) 2, ← Real.rpow_mul h40]
          congr 1; push_cast; ring]
        simpa using dom ((4 / (1 - 2 * η)) ^ (4 * (1 - 2 * η)⁻¹)) 0 0 0 0
          (Real.rpow_nonneg h40 _) ((le_max_right _ _).trans (le_max_left _ _)) ha0 hb0 hu0 hv0
    · have hk_lin : 8 * k ^ 2 + 4 * k ≤ 12 * k ^ 2 := by nlinarith only [hk1]
      have hnum_nn : 0 ≤ 4 * (r * k) * k + 2 * (r * k) :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr0.le hk0.le)) hk0.le)
          (mul_nonneg zero_le_two (mul_nonneg hr0.le hk0.le))
      have h1 : (4 * (r * k) * k + 2 * (r * k)) / x ≤ (8 * k ^ 2 + 4 * k) * r * δ⁻¹ :=
        (div_le_div_of_nonneg_left hnum_nn (half_pos hδ0) hx_lo).trans_eq
          (by field_simp [hδ0.ne']; ring)
      have h2 : (8 * k ^ 2 + 4 * k) * r * δ⁻¹ ≤ 12 * k ^ 2 * r * δ⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_lin hr0.le) hd1_nn
      have h3 : 12 * k ^ 2 * r * δ⁻¹ ≤ 12 * k ^ 2 * r * δ⁻¹ * (1 - δ)⁻¹ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd2_ge1
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg k)) hr0.le) hd1_nn)
      exact (Real.rpow_le_rpow (div_nonneg hnum_nn hx0.le) (h1.trans (h2.trans h3))
        hp2_pos.le).trans h12_bound
    · simpa using dom 1 (2 * (1 - α - β)⁻¹) 0 0 0 zero_le_one hC1 ha5 hb0 hu0 hv0
  refine ⟨?_, ?_, ?_⟩
  · rw [strongDetailedN_def]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact hpre_dom (δ / 2) (by linarith only [sq_nonneg δ]) le_rfl (by linarith only [hδ.2])
    · exact hpre_dom δ (by linarith only [mul_pos hδ0 (sub_pos.mpr hδ.2)])
        (by linarith only [hδ0]) hδ.2
    · rw [Real.mul_rpow zero_le_two hd1_nn]
      simpa using dom ((2 : ℝ) ^ (α⁻¹)) 0 0 (α⁻¹) 0 (Real.rpow_nonneg zero_le_two _)
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        ha0 hb0 ((le_max_right _ _).trans (le_max_right _ _)) hv0
    · simpa using dom ((2 : ℝ) ^ (β⁻¹)) 0 0 0 0 (Real.rpow_nonneg zero_le_two _)
        hC_2b ha0 hb0 hu0 hv0
  · simpa using dom 1 0 ((η - σ)⁻¹) 0 0 zero_le_one hC1 ha0 hb2 hu0 hv0
  · simpa using dom 1 0 (4 * (μ - σ)⁻¹) 0 0 zero_le_one hC1 ha0 hb3 hu0 hv0

/-- **Corollary `CR:lower_bound_indep_of_r`**: eliminating the sparsity `r` from the additive error
yields `confinementProb H A ≥ f_kr k r δ - 63200 k⁴ δ⁻³ |V|^(-σ)` whenever
`indepOfRConstC α β η * k ^ a * r ^ b * δ ^ (-u) * (1 - δ) ^ (-v) ≤ |V|`. -/
theorem exists_subset_confinementProb_ge_indep_of_r [DecidableEq V]
    {H : MultiHypergraph V E} {α β δ η σ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hσ_lt : σ < min η ((1 - α - β - η) * (1 - 2 * η) - α))
    (hσ_le : σ ≤ min α β)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : indepOfRConstC α β η *
        avgUniformity H ^ (indepOfRExpA α η) *
        sparsity H ^ (indepOfRExpB α η ((1 - α - β - η) * (1 - 2 * η) - α) σ) *
        δ ^ (-indepOfRExpU α η) *
        (1 - δ) ^ (-indepOfRExpV α η) ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-σ) ≤
        confinementProb H A := by
  rcases lt_or_ge (sparsity H) 1 with hr_lt1 | hr1
  · exact exists_subset_confinementProb_ge_indep_small_r hV hE hk1 hα hδ hη hσ.1 hμ_pos hμ_le
      hσ_lt hσ_le hmin_or_reg hr_lt1
  set n : ℝ := (#H.verts : ℝ); set k : ℝ := avgUniformity H; set r : ℝ := sparsity H
  set μ : ℝ := (1 - α - β - η) * (1 - 2 * η) - α
  have hδ0 : 0 < δ := hδ.1; have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hη_sub_pos : 0 < η - σ := sub_pos.mpr (lt_min_iff.mp hσ_lt).1
  have hμ_sub_pos : 0 < μ - σ := sub_pos.mpr (lt_min_iff.mp hσ_lt).2
  obtain ⟨hn_sd, hr_exp1, hr_exp2⟩ := strongDetailedN_le_of_indep_of_r
    hk1 hr1 hα hβ hδ hη hσ hσ_lt hσ_le hμ_pos hμ_le hn
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := exists_subset_confinementProb_ge_strong_detailed
    hV hE hk1 hα hβ hδ hη hμ_pos hμ_le hmin_or_reg hn_sd
  refine ⟨A, hA_sub, hA_card, le_trans ?_ hA_conf⟩
  have hδz1 : 1 ≤ δ ^ (-3 : ℤ) :=
    zpow_neg_three δ ▸ (one_le_inv₀ (pow_pos hδ0 3)).mpr (pow_le_one₀ hδ0.le hδ.2.le)
  have hk_pow : 1 ≤ k ^ 4 ∧ k ≤ k ^ 4 ∧ k ^ 2 ≤ k ^ 4 ∧ k ^ 3 ≤ k ^ 4 :=
    ⟨one_le_pow₀ hk1, by simpa using pow_le_pow_right₀ hk1 (by omega : 1 ≤ 4),
     pow_le_pow_right₀ hk1 (by omega : 2 ≤ 4), pow_le_pow_right₀ hk1 (by omega : 3 ≤ 4)⟩
  have hbase_ge : ∀ j : ℝ, 0 ≤ j → j * k ^ 4 ≤ j * k ^ 4 * δ ^ (-3 : ℤ) := fun j hj ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδz1 (mul_nonneg hj (by positivity))
  have hr_η : r * n ^ (-η) ≤ n ^ (-σ) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) hr_exp1 hη_sub_pos.le
    rw [← Real.rpow_mul hr0.le, inv_mul_cancel₀ hη_sub_pos.ne', Real.rpow_one] at hp
    have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn0.le (-η))
    rwa [← Real.rpow_add hn0, show η - σ + -η = -σ by ring] at hm
  have hr_μ : r ^ 4 * n ^ (-μ) ≤ n ^ (-σ) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) hr_exp2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hμ_sub_pos.le)
    rw [← Real.rpow_mul hr0.le, show 4 * (μ - σ)⁻¹ * ((1 / 4 : ℝ) * (μ - σ)) = 1 by
      field_simp [hμ_sub_pos.ne'], Real.rpow_one] at hp
    have hp4 := pow_le_pow_left₀ hr0.le hp 4
    rw [← Real.rpow_natCast (n ^ _) 4, ← Real.rpow_mul hn0.le,
      show (1 / 4 : ℝ) * (μ - σ) * (4 : ℕ) = μ - σ by push_cast; ring] at hp4
    have hm := mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg hn0.le (-μ))
    rwa [← Real.rpow_add hn0, show μ - σ + -μ = -σ by ring] at hm
  have ht1 : k * n ^ (-α) ≤ 1 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) := by
    refine (mul_le_mul hk_pow.2.1 (Real.rpow_le_rpow_of_exponent_le hn1
      (show -α ≤ -σ by linarith [(le_min_iff.mp hσ_le).1]))
      (Real.rpow_nonneg hn0.le _) (by positivity)).trans ?_
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hbase_ge 1 zero_le_one)
      (Real.rpow_nonneg hn0.le (-σ))
  have ht2 : n ^ (-β) ≤ 1 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1
      (show -β ≤ -σ by linarith [(le_min_iff.mp hσ_le).2])).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [hbase_ge 1 zero_le_one, hk_pow.1] : (1 : ℝ) ≤ 1 * k ^ 4 * δ ^ (-3 : ℤ))
      (Real.rpow_nonneg hn0.le (-σ))
  have ht3 : strongDetailedA k r * n ^ (-η) ≤ 3 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) := by
    rw [strongDetailedA_eq, mul_assoc]
    exact (mul_le_mul (by linarith [hk_pow.2.2.1, hk_pow.2.2.2] : 2 * k ^ 3 + k ^ 2 ≤ 3 * k ^ 4)
      hr_η (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hbase_ge 3 (by norm_num)) (Real.rpow_nonneg hn0.le (-σ)))
  have ht4 : strongDetailedB k r δ * n ^ (-μ) ≤ 63194 * k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    ((mul_le_mul_of_nonneg_right (strongDetailedB_le hδ0.le)
      (Real.rpow_nonneg hn0.le _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hr_μ (mul_nonneg (by positivity) (zpow_nonneg hδ0.le _)))
  have hterm_nn : 0 ≤ k ^ 4 * δ ^ (-3 : ℤ) * n ^ (-σ) :=
    mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hδ0.le (-3))) (Real.rpow_nonneg hn0.le (-σ))
  dsimp only [k, r, n, μ] at ht1 ht2 ht3 ht4 hterm_nn ⊢
  linarith [ht1, ht2, ht3, ht4, hterm_nn]

end IndepOfR

/-! ### Section 4: Theorem `TH:lower-bound-strong` (parts (ii) and (i), general and special `σ`) -/

section StrongTheorem

variable {V E : Type*}

private lemma pad_subset_to_card_floor [DecidableEq V] {H : MultiHypergraph V E}
    {A₀ : Finset V} {δ Bnd : ℝ}
    (hA₀_sub : A₀ ⊆ H.verts) (hA₀_card : (#A₀ : ℝ) ≤ δ * (#H.verts : ℝ))
    (hδ1 : δ ≤ 1) (hBnd : Bnd ≤ confinementProb H A₀) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧ Bnd ≤ confinementProb H A := by
  set m : ℕ := Nat.floor (δ * (#H.verts : ℝ))
  have hm_ge : #A₀ ≤ m := Nat.le_floor hA₀_card
  have hm_le : m ≤ #H.verts := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
    (show m - #A₀ ≤ #(H.verts \ A₀) by rw [Finset.card_sdiff_of_subset hA₀_sub]; omega)
  refine ⟨A₀ ∪ S, Finset.union_subset hA₀_sub (hS_sub.trans Finset.sdiff_subset), ?_,
    hBnd.trans (confinementProb_mono H Finset.subset_union_left)⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hS_sub Finset.disjoint_sdiff),
    hS_card]; omega

/-- **Theorem `TH:lower-bound-strong` (part (ii), general `σ ∈ (0, 1 / 6)`)**: if `H` has minimum
vertex degree `≥ 3` or is regular, `1 ≤ avgUniformity H`, and
`3 * 10 ^ 6 * k ^ 12 * r ^ (24 / (1 - 6 σ)) * δ ^ (-6) * (1 - δ) ^ (-6) ≤ |V|`, there exists
`A ⊆ H.verts` with `#A = ⌊δ |V|⌋` and
`confinementProb H A ≥ f_kr k r δ - 63200 k⁴ δ⁻³ |V|^(-σ)`. -/
theorem exists_subset_card_confinementProb_ge_strong_ii_general [DecidableEq V]
    {H : MultiHypergraph V E} {δ σ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 6))
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : (3 * 10 ^ 6 : ℝ) * avgUniformity H ^ (12 : ℝ) *
        sparsity H ^ (24 / (1 - 6 * σ)) * δ ^ (-6 : ℝ) * (1 - δ) ^ (-6 : ℝ) ≤
      (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-σ) ≤
        confinementProb H A := by
  have ha : indepOfRExpA (1 / 6) (1 / 6) = 12 := by rw [indepOfRExpA_def]; norm_num
  have hu : indepOfRExpU (1 / 6) (1 / 6) = 6 := by rw [indepOfRExpU_def]; norm_num
  have hv : indepOfRExpV (1 / 6) (1 / 6) = 6 := by rw [indepOfRExpV_def]; norm_num
  have hμ : (1 - (1 / 6 : ℝ) - 1 / 6 - 1 / 6) * (1 - 2 * (1 / 6)) - 1 / 6 = 1 / 6 := by norm_num
  have hb : indepOfRExpB (1 / 6) (1 / 6) (1 / 6) σ = 24 / (1 - 6 * σ) := by
    rw [indepOfRExpB_def]
    have hsub : 0 < (1 / 6 : ℝ) - σ := by linarith [hσ.2]
    have hinv_gt : (6 : ℝ) < (1 / 6 - σ)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hsub]; linarith [hσ.1]
    rw [max_eq_right (by linarith : (1 / 6 - σ)⁻¹ ≤ 4 * (1 / 6 - σ)⁻¹),
      max_eq_right (by norm_num at *; linarith : (1 - 2 * (1 / 6 : ℝ))⁻¹ ≤ 4 * (1 / 6 - σ)⁻¹)]
    field_simp [hsub.ne', (show 1 - 6 * σ ≠ 0 by linarith).symm]; ring
  have hC : indepOfRConstC (1 / 6) (1 / 6) (1 / 6) ≤ 3 * 10 ^ 6 := by
    rw [indepOfRConstC_def]
    have h6 : (1 / 6 : ℝ)⁻¹ = (6 : ℕ) := by norm_num
    refine max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_))
    · rw [show (1 - 2 * (1 / 6 : ℝ))⁻¹ = 3 / 2 by norm_num]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [← Real.rpow_natCast ((32 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    · rw [show (4 / (1 - 2 * (1 / 6 : ℝ))) = 6 by norm_num,
        show 4 * (1 - 2 * (1 / 6 : ℝ))⁻¹ = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    all_goals rw [h6, Real.rpow_natCast]; norm_num
  have hn_indep : indepOfRConstC (1 / 6) (1 / 6) (1 / 6) *
      avgUniformity H ^ (indepOfRExpA (1 / 6) (1 / 6)) *
      sparsity H ^ (indepOfRExpB (1 / 6) (1 / 6)
        ((1 - (1 / 6 : ℝ) - 1 / 6 - 1 / 6) * (1 - 2 * (1 / 6)) - 1 / 6) σ) *
      δ ^ (-indepOfRExpU (1 / 6) (1 / 6)) *
      (1 - δ) ^ (-indepOfRExpV (1 / 6) (1 / 6)) ≤ (#H.verts : ℝ) := by
    rw [ha, hμ, hb, hu, hv, show -(6 : ℝ) = (-6 : ℝ) by norm_num]
    have hrest : 0 ≤ avgUniformity H ^ (12 : ℝ) * sparsity H ^ (24 / (1 - 6 * σ)) *
        δ ^ (-6 : ℝ) * (1 - δ) ^ (-6 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (avgUniformity_nonneg H) _)
        (Real.rpow_nonneg (sparsity_nonneg H) _)) (Real.rpow_nonneg hδ.1.le _))
        (Real.rpow_nonneg (sub_pos.mpr hδ.2).le _)
    exact (((mul_le_mul_of_nonneg_right hC hrest).trans_eq' (by ring)).trans_eq (by ring)).trans hn
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_conf⟩ := exists_subset_confinementProb_ge_indep_of_r
    hV hE hk1 (by norm_num) (by norm_num) hδ (by norm_num) ⟨hσ.1, by linarith [hσ.2]⟩
    (by norm_num) (by norm_num) (by rw [hμ]; exact lt_min hσ.2 hσ.2) (le_min hσ.2.le hσ.2.le)
    hmin_or_reg hn_indep
  exact pad_subset_to_card_floor hA₀_sub hA₀_card hδ.2.le hA₀_conf

/-- **Theorem `TH:lower-bound-strong` (part (ii), special `σ = (7 - √33) / 16`)**: if `H` has
minimum vertex degree `≥ 3` or is regular, `1 ≤ avgUniformity H`, and
`7.6 * 10 ^ 6 * k ^ t * r ^ t * δ ^ (-t) * (1 - δ) ^ (-t / 2) ≤ |V|` (`t = strongSigmaSpecial⁻¹ =
7 + √33`), there exists `A ⊆ H.verts` with `#A = ⌊δ |V|⌋` and
`confinementProb H A ≥ f_kr k r δ - 63200 k⁴ δ⁻³ |V|^(-strongSigmaSpecial)`. -/
theorem exists_subset_card_confinementProb_ge_strong_ii_special [DecidableEq V]
    {H : MultiHypergraph V E} {δ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : (7.6 * 10 ^ 6 : ℝ) * avgUniformity H ^ (strongSigmaSpecial⁻¹) *
        sparsity H ^ (strongSigmaSpecial⁻¹) * δ ^ (-strongSigmaSpecial⁻¹) *
        (1 - δ) ^ (-(strongSigmaSpecial⁻¹ / 2)) ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) *
            (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤
        confinementProb H A := by
  set σ : ℝ := strongSigmaSpecial
  have hσ_lo : (5 / 64 : ℝ) < σ := by
    dsimp only [σ]; rw [strongSigmaSpecial_def]; linarith [sqrt_33_bounds.2]
  have hσ_hi : σ < 3 / 32 := by
    dsimp only [σ]; rw [strongSigmaSpecial_def]; linarith [sqrt_33_bounds.1]
  have hσ0 : 0 < σ := by linarith
  have ht_hi : σ⁻¹ ≤ 51 / 4 := by
    dsimp only [σ]; rw [strongSigmaSpecial_inv]; linarith [strongSigmaSpecial_inv_le]
  have hμ : (1 - σ - σ - 2 * σ) * (1 - 2 * (2 * σ)) - σ = 5 * σ := by
    dsimp only [σ]; rw [strongSigmaSpecial_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  have ha : indepOfRExpA σ (2 * σ) = σ⁻¹ := by
    rw [indepOfRExpA_def, max_eq_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by linarith) (by linarith)) zero_le_two),
      max_eq_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by linarith) (by linarith : 2 * σ ≤ 1 - 2 * (2 * σ))) zero_le_two)]
    field_simp [hσ0.ne']
  have hb : indepOfRExpB σ (2 * σ) (5 * σ) σ = σ⁻¹ := by
    rw [indepOfRExpB_def, show 2 * σ - σ = σ by ring,
      show 4 * (5 * σ - σ)⁻¹ = σ⁻¹ by field_simp [hσ0.ne']; ring, max_self]
    exact max_eq_right (inv_anti₀ hσ0 (by linarith))
  have hu : indepOfRExpU σ (2 * σ) = σ⁻¹ := by
    rw [indepOfRExpU_def, max_eq_right (inv_anti₀ hσ0 (by linarith) : (2 * σ)⁻¹ ≤ σ⁻¹)]
    exact max_eq_right (inv_anti₀ hσ0 (by linarith))
  have hv : indepOfRExpV σ (2 * σ) = σ⁻¹ / 2 := by
    rw [indepOfRExpV_def, max_eq_right (inv_anti₀ (by linarith) (by linarith))]
    field_simp [hσ0.ne']
  have hC : indepOfRConstC σ σ (2 * σ) ≤ 7.6 * 10 ^ 6 := by
    rw [indepOfRConstC_def]
    have hp1 : (1 - 2 * σ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h2pow : (2 : ℝ) ^ (σ⁻¹) ≤ 7.6 * 10 ^ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (ht_hi.trans (by norm_num : (51 / 4 : ℝ) ≤ (13 : ℕ)))).trans
        (by rw [Real.rpow_natCast]; norm_num)
    refine max_le (max_le ?_ ?_) (max_le ?_ (max_le h2pow h2pow))
    · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1).trans (by norm_num)
    · have hb_le : 4 / (1 - 2 * (2 * σ)) ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hp4 : 4 * (1 - 2 * (2 * σ))⁻¹ ≤ (7 : ℕ) := by
        have hinv : (1 - 2 * (2 * σ))⁻¹ ≤ 7 / 4 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        push_cast; linarith
      exact ((Real.rpow_le_rpow (div_nonneg (by norm_num) (by linarith)) hb_le
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith)))).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp4)).trans
        (by rw [Real.rpow_natCast]; norm_num)
    · have hexp_le : (2 * σ)⁻¹ ≤ 51 / 8 := by
        rw [show (2 * σ)⁻¹ = σ⁻¹ / 2 by field_simp [hσ0.ne']]; linarith
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
        (le_of_pow_le_pow_left₀ (by omega : 8 ≠ 0) (by norm_num) ?_)
      rw [← Real.rpow_natCast ((12 : ℝ) ^ _) 8, ← Real.rpow_mul (by norm_num),
        show (51 / 8 : ℝ) * (8 : ℕ) = (51 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hn_indep : indepOfRConstC σ σ (2 * σ) *
      avgUniformity H ^ (indepOfRExpA σ (2 * σ)) *
      sparsity H ^ (indepOfRExpB σ (2 * σ)
        ((1 - σ - σ - 2 * σ) * (1 - 2 * (2 * σ)) - σ) σ) *
      δ ^ (-indepOfRExpU σ (2 * σ)) *
      (1 - δ) ^ (-indepOfRExpV σ (2 * σ)) ≤ (#H.verts : ℝ) := by
    rw [ha, hμ, hb, hu, hv, show -(σ⁻¹ / 2) = -indepOfRExpV σ (2 * σ) from congrArg Neg.neg hv.symm,
      hv]
    have hrest : 0 ≤ avgUniformity H ^ (σ⁻¹) * sparsity H ^ (σ⁻¹) *
        δ ^ (-σ⁻¹) * (1 - δ) ^ (-(σ⁻¹ / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (avgUniformity_nonneg H) _)
        (Real.rpow_nonneg (sparsity_nonneg H) _)) (Real.rpow_nonneg hδ.1.le _))
        (Real.rpow_nonneg (sub_pos.mpr hδ.2).le _)
    have hmul : indepOfRConstC σ σ (2 * σ) * avgUniformity H ^ (σ⁻¹) * sparsity H ^ (σ⁻¹) *
        δ ^ (-σ⁻¹) * (1 - δ) ^ (-(σ⁻¹ / 2)) ≤
        (7.6 * 10 ^ 6 : ℝ) * avgUniformity H ^ (σ⁻¹) * sparsity H ^ (σ⁻¹) *
        δ ^ (-σ⁻¹) * (1 - δ) ^ (-(σ⁻¹ / 2)) :=
      ((mul_le_mul_of_nonneg_right hC hrest).trans_eq' (by ring)).trans_eq (by ring)
    exact hmul.trans (by dsimp only [σ]; exact hn)
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_conf⟩ := exists_subset_confinementProb_ge_indep_of_r
    hV hE hk1 ⟨hσ0.le, by linarith⟩ ⟨hσ0.le, by linarith⟩ hδ ⟨by linarith, by linarith⟩
    ⟨hσ0, by linarith⟩ (by linarith) (by linarith)
    (by rw [hμ]; exact lt_min (by linarith) (by linarith)) (le_min le_rfl le_rfl)
    hmin_or_reg hn_indep
  exact pad_subset_to_card_floor hA₀_sub hA₀_card hδ.2.le hA₀_conf

private def tripleEdges (H : MultiHypergraph V E) : MultiHypergraph V (E × Fin 3) where
  verts := H.verts
  edges := H.edges ×ˢ Finset.univ
  inc p := H.inc p.1
  inc_subset_verts _ hp := H.inc_subset_verts (Finset.mem_product.mp hp).1
  inc_eq_empty_of_notMem _ hp :=
    H.inc_eq_empty_of_notMem fun he ↦ hp (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)

private lemma tripleEdges_props [DecidableEq V] {H : MultiHypergraph V E} (hE : H.edges.Nonempty) :
    (tripleEdges H).verts = H.verts ∧ (tripleEdges H).edges.Nonempty ∧
    avgUniformity (tripleEdges H) = avgUniformity H ∧ sparsity (tripleEdges H) = 3 * sparsity H ∧
    (∀ v ∈ H.verts, (tripleEdges H).degree v = 3 * H.degree v) ∧
    (∀ A : Finset V, confinementProb (tripleEdges H) A = confinementProb H A) := by
  classical
  have hcard : (#(tripleEdges H).edges : ℝ) = 3 * (#H.edges : ℝ) := by
    simp only [tripleEdges, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat]; ring
  refine ⟨rfl, hE.product ⟨0, Finset.mem_univ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [avgUniformity_def, hcard]; dsimp only [tripleEdges]; rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0), ← avgUniformity_def]
  · rw [sparsity_def, hcard, show (tripleEdges H).verts = H.verts from rfl, mul_div_assoc,
      ← sparsity_def]
  · intro v _
    have hincE : (tripleEdges H).incEdges v = H.incEdges v ×ˢ Finset.univ := by
      ext p; simp [MultiHypergraph.mem_incEdges_iff, tripleEdges]
    rw [MultiHypergraph.degree_def, hincE, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      mul_comm, ← MultiHypergraph.degree_def]
  · intro A
    have hconfE : confinedEdges (tripleEdges H) A = confinedEdges H A ×ˢ Finset.univ := by
      ext p; simp [mem_confinedEdges, tripleEdges]
    rw [confinementProb_def, hconfE, hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm _ 3, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0),
      ← confinementProb_def]

private lemma exists_subset_confinementProb_ge_strong_i_of_ii [DecidableEq V]
    {H : MultiHypergraph V E} {δ σ : ℝ} (hE : H.edges.Nonempty)
    (hres : ∃ A ⊆ (tripleEdges H).verts, #A = Nat.floor (δ * (#(tripleEdges H).verts : ℝ)) ∧
      f_kr (avgUniformity (tripleEdges H)) (sparsity (tripleEdges H)) δ -
          63200 * avgUniformity (tripleEdges H) ^ 4 * δ ^ (-3 : ℤ) *
            (#(tripleEdges H).verts : ℝ) ^ (-σ) ≤
        confinementProb (tripleEdges H) A) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      f_kr (avgUniformity H) (3 * sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-σ) ≤
        confinementProb H A := by
  obtain ⟨hV3, _, hk3, hr3, _, hconf3⟩ := tripleEdges_props hE
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := hres
  rw [hV3] at hA_sub hA_card; rw [hV3, hk3, hr3, hconf3] at hA_conf
  exact ⟨A, hA_sub, hA_card, hA_conf⟩

/-- **Theorem `TH:lower-bound-strong` (part (i), general `σ ∈ (0, 1 / 6)`)**: if every vertex of
`H` belongs to at least one hyperedge, `1 ≤ avgUniformity H`, and
`(3 ^ (24 / (1 - 6 σ)) * 3 * 10 ^ 6) * k ^ 12 * r ^ (24 / (1 - 6 σ)) * δ ^ (-6) *
(1 - δ) ^ (-6) ≤ |V|`, there exists `A ⊆ H.verts` with `#A = ⌊δ |V|⌋` and
`confinementProb H A ≥ f_kr k (3 * r) δ - 63200 k⁴ δ⁻³ |V|^(-σ)`. -/
theorem exists_subset_card_confinementProb_ge_strong_i_general [DecidableEq V]
    {H : MultiHypergraph V E} {δ σ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hdeg1 : ∀ v ∈ H.verts, 1 ≤ H.degree v)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 6))
    (hn : ((3 : ℝ) ^ (24 / (1 - 6 * σ)) * (3 * 10 ^ 6)) * avgUniformity H ^ (12 : ℝ) *
        sparsity H ^ (24 / (1 - 6 * σ)) * δ ^ (-6 : ℝ) * (1 - δ) ^ (-6 : ℝ) ≤
      (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      f_kr (avgUniformity H) (3 * sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) * (#H.verts : ℝ) ^ (-σ) ≤
        confinementProb H A := by
  obtain ⟨hV3, hE3, hk3, hr3, hdeg3, _⟩ := tripleEdges_props hE
  have hn3 : (3 * 10 ^ 6 : ℝ) * avgUniformity (tripleEdges H) ^ (12 : ℝ) *
      sparsity (tripleEdges H) ^ (24 / (1 - 6 * σ)) * δ ^ (-6 : ℝ) * (1 - δ) ^ (-6 : ℝ) ≤
      (#(tripleEdges H).verts : ℝ) := by
    rw [hV3, hk3, hr3, Real.mul_rpow (by norm_num) (sparsity_nonneg H)]
    exact (le_of_eq (by ring)).trans hn
  exact exists_subset_confinementProb_ge_strong_i_of_ii hE
    (exists_subset_card_confinementProb_ge_strong_ii_general (hV3 ▸ hV) hE3 (hk3 ▸ hk1) hδ hσ
      (Or.inl fun v hv ↦ by rw [hdeg3 v (hV3 ▸ hv)]; have := hdeg1 v (hV3 ▸ hv); omega) hn3)

/-- **Theorem `TH:lower-bound-strong` (part (i), special `σ = (7 - √33) / 16`)**: if every vertex
of `H` belongs to at least one hyperedge, `1 ≤ avgUniformity H`, and
`(3 ^ t * 7.6 * 10 ^ 6) * k ^ t * r ^ t * δ ^ (-t) * (1 - δ) ^ (-t / 2) ≤ |V|`
(`t = strongSigmaSpecial⁻¹ = 7 + √33`), there exists `A ⊆ H.verts` with `#A = ⌊δ |V|⌋` and
`confinementProb H A ≥ f_kr k (3 * r) δ - 63200 k⁴ δ⁻³ |V|^(-strongSigmaSpecial)`. -/
theorem exists_subset_card_confinementProb_ge_strong_i_special [DecidableEq V]
    {H : MultiHypergraph V E} {δ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 ≤ avgUniformity H)
    (hdeg1 : ∀ v ∈ H.verts, 1 ≤ H.degree v)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hn : ((3 : ℝ) ^ (strongSigmaSpecial⁻¹) * (7.6 * 10 ^ 6)) *
        avgUniformity H ^ (strongSigmaSpecial⁻¹) *
        sparsity H ^ (strongSigmaSpecial⁻¹) * δ ^ (-strongSigmaSpecial⁻¹) *
        (1 - δ) ^ (-(strongSigmaSpecial⁻¹ / 2)) ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (δ * (#H.verts : ℝ)) ∧
      f_kr (avgUniformity H) (3 * sparsity H) δ -
          63200 * avgUniformity H ^ 4 * δ ^ (-3 : ℤ) *
            (#H.verts : ℝ) ^ (-strongSigmaSpecial) ≤
        confinementProb H A := by
  obtain ⟨hV3, hE3, hk3, hr3, hdeg3, _⟩ := tripleEdges_props hE
  have hn3 : (7.6 * 10 ^ 6 : ℝ) * avgUniformity (tripleEdges H) ^ (strongSigmaSpecial⁻¹) *
      sparsity (tripleEdges H) ^ (strongSigmaSpecial⁻¹) * δ ^ (-strongSigmaSpecial⁻¹) *
      (1 - δ) ^ (-(strongSigmaSpecial⁻¹ / 2)) ≤ (#(tripleEdges H).verts : ℝ) := by
    rw [hV3, hk3, hr3, Real.mul_rpow (by norm_num) (sparsity_nonneg H)]
    exact (le_of_eq (by ring)).trans hn
  exact exists_subset_confinementProb_ge_strong_i_of_ii hE
    (exists_subset_card_confinementProb_ge_strong_ii_special (hV3 ▸ hV) hE3 (hk3 ▸ hk1) hδ
      (Or.inl fun v hv ↦ by rw [hdeg3 v (hV3 ▸ hv)]; have := hdeg1 v (hV3 ▸ hv); omega) hn3)

end StrongTheorem

end

end Papers.arxiv_2601_20039

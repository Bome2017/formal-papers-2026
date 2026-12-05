module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2609_11749.SpectralAndAssumptions

/-!
# Support-Restricted Subproblems and Local Minimizers of `(𝒫¹)`

This module formalizes Sections 3.1 and 3.2 (`\label{theory1}`, lines 259–381) of *Sparsity
Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty*
(`arXiv:2609.11749`).

## Main declarations

* `Papers.arxiv_2609_11749.xiSubproblem`, `Papers.arxiv_2609_11749.xiPadded`: closed-form
  minimizer `ξ(ω) ∈ ℝ^{|ω|}` of the support-restricted subproblem `(𝒵𝒫¹_ω)` and its zero-padded
  counterpart `Ξ(ω) = Z_ω(ξ(ω)) ∈ ℝ^N`.
* `Papers.arxiv_2609_11749.xiSubproblem_mem_reducedFeasibleSetP1`,
  `Papers.arxiv_2609_11749.xiSubproblem_isUniqueMin`: Proposition 1,
  establishing feasibility and unique optimality of `ξ(ω)` over `𝒳_ω`.
* `Papers.arxiv_2609_11749.xiSubproblem_constraint_active`,
  `Papers.arxiv_2609_11749.lagrangeMultiplierSubproblem`,
  `xiSubproblem_lagrange_multiplier`: Proposition 2, establishing constraint activity, KKT
  stationarity, and the
  closed-form Lagrange multiplier `μ* = 2 𝔯̄ / (H_ω - γ)² > 0`.
* `Papers.arxiv_2609_11749.subproblemP1_equiv`, `Papers.arxiv_2609_11749.xiPadded_isUniqueMin`:
  Lemma 2 and Remark 5, identifying `(𝒵𝒫¹_ω)` with
  `(𝒫¹_ω)` via `Z_ω` and proving `Ξ(ω)` uniquely minimizes `x ↦ xᵀ D x` over `𝒳 ∩ K_ω`.
* `Papers.arxiv_2609_11749.rhoP1`, `Papers.arxiv_2609_11749.local_support_indicator_P1`,
  `Papers.arxiv_2609_11749.local_off_support_obj_ge_P1`: Proposition 3,
  characterizing the local neighborhood radius `ρ > 0` where off-support perturbations cannot
  decrease `ℱ_β`.
* `Papers.arxiv_2609_11749.xiPadded_isLocalMinOn`,
  `Papers.arxiv_2609_11749.localMin_eq_xiPadded_support`: Proposition 4
  and Lemma 3, characterizing the local minimizers of `(𝒫¹)` as `{Ξ(ω) : ω ≠ ∅}`.

## Source correspondence

* Section 3.1 (lines 259–352) and Section 3.2 (lines 353–381) of
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset Filter
open scoped Topology

section SubproblemMinimizer

variable {N : ℕ}

private lemma l1Norm_eq (x : Fin N → ℝ) : l1Norm x = ∑ i : Fin N, |x i| := rfl

private lemma objP1_eq (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) :
    objP1 D β x = dotProduct x (D *ᵥ x) + β * l0Norm x := rfl

private lemma subproblemSharpeRatio_eq (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (ω : Finset (Fin N)) :
    subproblemSharpeRatio D rC rHat ω =
      matNorm (submat ω D)⁻¹ (subvec ω (excessReturn rHat rC)) := rfl

/-- Closed-form optimal portfolio `ξ(ω) ∈ ℝ^{|ω|}` for the support-restricted risk-minimization
subproblem `(𝒵𝒫¹_ω)` defined by `(𝔯̄ / (H_ω (H_ω - γ))) D_ω⁻¹ 𝔯_ω`. -/
noncomputable def xiSubproblem (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) : Fin ω.card → ℝ :=
  (excessTarget rBar rC /
      (subproblemSharpeRatio D rC rHat ω * (subproblemSharpeRatio D rC rHat ω - γ))) •
    ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC))

lemma xiSubproblem_def (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    xiSubproblem D rBar rC rHat γ ω =
      (excessTarget rBar rC /
          (subproblemSharpeRatio D rC rHat ω * (subproblemSharpeRatio D rC rHat ω - γ))) •
        ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)) := by
  simp [xiSubproblem]

@[simp]
lemma xiSubproblem_apply (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) (k : Fin ω.card) :
    xiSubproblem D rBar rC rHat γ ω k =
      (excessTarget rBar rC /
          (subproblemSharpeRatio D rC rHat ω * (subproblemSharpeRatio D rC rHat ω - γ))) *
        ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)) k := by
  simp [xiSubproblem]

/-- Zero-padded risk-minimization subproblem minimizer `Ξ(ω) = Z_ω(ξ(ω)) ∈ ℝ^N`. -/
noncomputable def xiPadded (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) : Fin N → ℝ :=
  zeroPad ω (xiSubproblem D rBar rC rHat γ ω)

lemma xiPadded_def (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    xiPadded D rBar rC rHat γ ω = zeroPad ω (xiSubproblem D rBar rC rHat γ ω) := by
  simp [xiPadded]

@[simp]
lemma xiPadded_apply_emb (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) (k : Fin ω.card) :
    xiPadded D rBar rC rHat γ ω (supportEmb ω k) = xiSubproblem D rBar rC rHat γ ω k := by
  simp [xiPadded]

@[simp]
lemma xiPadded_apply_of_notMem (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) {ω : Finset (Fin N)} {i : Fin N} (hi : i ∉ ω) :
    xiPadded D rBar rC rHat γ ω i = 0 := by
  simp [xiPadded, hi]

private lemma subproblemSharpeRatio_sq {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (ω : Finset (Fin N)) :
    subproblemSharpeRatio D rC rHat ω ^ 2 =
      dotProduct (subvec ω (excessReturn rHat rC))
        ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)) := by
  rw [subproblemSharpeRatio_eq, matNorm_sq (posDef_inv (posDef_submat hD ω))]

private lemma submat_mulVec_xiSubproblem {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω =
      (excessTarget rBar rC /
          (subproblemSharpeRatio D rC rHat ω * (subproblemSharpeRatio D rC rHat ω - γ))) •
        subvec ω (excessReturn rHat rC) := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have : Invertible (submat ω D) := hDω.isUnit.invertible
  rw [xiSubproblem_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_inv_of_invertible,
    one_mulVec]

private lemma dotProduct_subvec_xiSubproblem {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    dotProduct (subvec ω (excessReturn rHat rC)) (xiSubproblem D rBar rC rHat γ ω) =
      excessTarget rBar rC * subproblemSharpeRatio D rC rHat ω /
        (subproblemSharpeRatio D rC rHat ω - γ) := by
  have hH_gt : γ < subproblemSharpeRatio D rC rHat ω :=
    subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hH_pos : 0 < subproblemSharpeRatio D rC rHat ω := lt_trans hfeas.gamma_pos hH_gt
  have hH_sub : 0 < subproblemSharpeRatio D rC rHat ω - γ := sub_pos.mpr hH_gt
  rw [xiSubproblem_def, dotProduct_smul, smul_eq_mul, ← subproblemSharpeRatio_sq hD]
  field_simp [hH_pos.ne', hH_sub.ne']

private lemma quadForm_xiSubproblem {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    dotProduct (xiSubproblem D rBar rC rHat γ ω)
        (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) =
      (excessTarget rBar rC / (subproblemSharpeRatio D rC rHat ω - γ)) ^ 2 := by
  have hH_gt : γ < subproblemSharpeRatio D rC rHat ω :=
    subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hH_pos : 0 < subproblemSharpeRatio D rC rHat ω := lt_trans hfeas.gamma_pos hH_gt
  have hH_sub : 0 < subproblemSharpeRatio D rC rHat ω - γ := sub_pos.mpr hH_gt
  rw [submat_mulVec_xiSubproblem hD, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    dotProduct_subvec_xiSubproblem hD rBar rC rHat hfeas hω]
  field_simp [hH_pos.ne', hH_sub.ne']

private lemma matNorm_xiSubproblem {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) (rHat : Fin N → ℝ) {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    matNorm (submat ω D) (xiSubproblem D rBar rC rHat γ ω) =
      excessTarget rBar rC / (subproblemSharpeRatio D rC rHat ω - γ) := by
  have hH_sub : 0 < subproblemSharpeRatio D rC rHat ω - γ :=
    sub_pos.mpr (subproblemSharpeRatio_gt_gamma hD hfeas hω)
  have hnonneg : 0 ≤ excessTarget rBar rC / (subproblemSharpeRatio D rC rHat ω - γ) :=
    div_nonneg htw.excessTarget_pos.le hH_sub.le
  rw [matNorm_def, quadForm_xiSubproblem hD rBar rC rHat hfeas hω, Real.sqrt_sq hnonneg]

private lemma dotProduct_subvec_le_sharpe_mul_matNorm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    dotProduct (subvec ω (excessReturn rHat rC)) u ≤
      subproblemSharpeRatio D rC rHat ω * matNorm (submat ω D) u := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have : Invertible (submat ω D) := hDω.isUnit.invertible
  let rω := subvec ω (excessReturn rHat rC)
  have hsymm : (submat ω D)ᵀ = submat ω D := hDω.isHermitian
  have hrel : dotProduct rω u = dotProduct ((submat ω D)⁻¹ *ᵥ rω) (submat ω D *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, Matrix.mulVec_mulVec,
      mul_inv_of_invertible, one_mulVec]
  have hnorm : matNorm (submat ω D) ((submat ω D)⁻¹ *ᵥ rω) =
      subproblemSharpeRatio D rC rHat ω := by
    rw [subproblemSharpeRatio_eq, matNorm_def, matNorm_def, Matrix.mulVec_mulVec,
      mul_inv_of_invertible, one_mulVec, dotProduct_comm ((submat ω D)⁻¹ *ᵥ rω) rω]
  have hcs := abs_dotProduct_mulVec_le_matNorm hDω ((submat ω D)⁻¹ *ᵥ rω) u
  rw [hnorm] at hcs
  calc
    dotProduct rω u = dotProduct ((submat ω D)⁻¹ *ᵥ rω) (submat ω D *ᵥ u) := hrel
    _ ≤ |dotProduct ((submat ω D)⁻¹ *ᵥ rω) (submat ω D *ᵥ u)| := le_abs_self _
    _ ≤ subproblemSharpeRatio D rC rHat ω * matNorm (submat ω D) u := hcs

/-- Equality in the robust excess-return constraint of `reducedFeasibleSetP1` at `xiSubproblem`:
`𝔯_ωᵀ ξ(ω) - γ ‖ξ(ω)‖_{D_ω} = 𝔯̄`. -/
theorem xiSubproblem_constraint_active {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    dotProduct (subvec ω (excessReturn rHat rC)) (xiSubproblem D rBar rC rHat γ ω) -
        γ * matNorm (submat ω D) (xiSubproblem D rBar rC rHat γ ω) =
      excessTarget rBar rC := by
  have hH_sub : 0 < subproblemSharpeRatio D rC rHat ω - γ :=
    sub_pos.mpr (subproblemSharpeRatio_gt_gamma hD hfeas hω)
  rw [dotProduct_subvec_xiSubproblem hD rBar rC rHat hfeas hω,
    matNorm_xiSubproblem hD htw rHat hfeas hω]
  field_simp [hH_sub.ne']

/-- Membership of `ξ(ω)` in the reduced feasible set `𝒳_ω` for every nonempty support `ω`. -/
theorem xiSubproblem_mem_reducedFeasibleSetP1 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    xiSubproblem D rBar rC rHat γ ω ∈ reducedFeasibleSetP1 D rBar rC rHat γ ω := by
  rw [mem_reducedFeasibleSetP1_iff, xiSubproblem_constraint_active hD htw hfeas hω]

/-- Unique global optimality of `ξ(ω)` for the quadratic objective `u ↦ uᵀ D_ω u` over the
reduced feasible set `𝒳_ω`. -/
theorem xiSubproblem_isUniqueMin {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty)
    {u : Fin ω.card → ℝ} (hu : u ∈ reducedFeasibleSetP1 D rBar rC rHat γ ω) :
    dotProduct (xiSubproblem D rBar rC rHat γ ω)
        (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) ≤
      dotProduct u (submat ω D *ᵥ u) ∧
    (dotProduct (xiSubproblem D rBar rC rHat γ ω)
        (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) =
      dotProduct u (submat ω D *ᵥ u) ↔ u = xiSubproblem D rBar rC rHat γ ω) := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  let ξ := xiSubproblem D rBar rC rHat γ ω
  let rω := subvec ω (excessReturn rHat rC)
  let Hω := subproblemSharpeRatio D rC rHat ω
  let rBarEx := excessTarget rBar rC
  have hH_gt : γ < Hω := subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hH_pos : 0 < Hω := lt_trans hfeas.gamma_pos hH_gt
  have hH_sub : 0 < Hω - γ := sub_pos.mpr hH_gt
  rw [mem_reducedFeasibleSetP1_iff] at hu
  have hcs := dotProduct_subvec_le_sharpe_mul_matNorm hD rC rHat ω u
  have hnorm_le : matNorm (submat ω D) ξ ≤ matNorm (submat ω D) u := by
    rw [matNorm_xiSubproblem hD htw rHat hfeas hω, div_le_iff₀ hH_sub]
    nlinarith
  have hquad_le : dotProduct ξ (submat ω D *ᵥ ξ) ≤ dotProduct u (submat ω D *ᵥ u) := by
    rw [← matNorm_sq hDω ξ, ← matNorm_sq hDω u]
    nlinarith [matNorm_nonneg (submat ω D) ξ, matNorm_nonneg (submat ω D) u]
  refine ⟨hquad_le, ⟨fun heq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩⟩
  have hnorm_eq : matNorm (submat ω D) u = matNorm (submat ω D) ξ := by
    have hsq : matNorm (submat ω D) u ^ 2 = matNorm (submat ω D) ξ ^ 2 := by
      rw [matNorm_sq hDω u, matNorm_sq hDω ξ, heq]
    nlinarith [matNorm_nonneg (submat ω D) u, matNorm_nonneg (submat ω D) ξ]
  have hnorm_val : matNorm (submat ω D) u = rBarEx / (Hω - γ) :=
    hnorm_eq.trans (matNorm_xiSubproblem hD htw rHat hfeas hω)
  have hdot_ru : dotProduct rω u = Hω * (rBarEx / (Hω - γ)) := by
    have h1 : dotProduct rω u ≤ Hω * (rBarEx / (Hω - γ)) := by rwa [hnorm_val] at hcs
    have h2 : rBarEx ≤ dotProduct rω u - γ * (rBarEx / (Hω - γ)) := by rwa [hnorm_val] at hu
    have h3 : Hω * (rBarEx / (Hω - γ)) - γ * (rBarEx / (Hω - γ)) = rBarEx := by
      field_simp [hH_sub.ne']
    linarith
  have hcross : dotProduct ξ (submat ω D *ᵥ u) = dotProduct ξ (submat ω D *ᵥ ξ) := by
    rw [dotProduct_mulVec_comm_of_posDef hDω ξ u, dotProduct_mulVec_comm_of_posDef hDω ξ ξ,
      submat_mulVec_xiSubproblem hD, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm u, dotProduct_comm ξ, hdot_ru,
      dotProduct_subvec_xiSubproblem hD rBar rC rHat hfeas hω]
    dsimp only [Hω, rBarEx]
    field_simp [hH_pos.ne', hH_sub.ne']
  have hdiff_quad : dotProduct (u - ξ) (submat ω D *ᵥ (u - ξ)) = 0 := by
    rw [sub_eq_add_neg, dotProduct_mulVec_expand hDω, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_mulVec_comm_of_posDef hDω u ξ]
    linarith
  by_contra hne
  have hpos := hDω.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hpos
  linarith

/-- Closed-form optimal Lagrange multiplier `μ* = 2 𝔯̄ / (H_ω - γ)²` for the reduced
risk-minimization subproblem on support `ω`. -/
noncomputable def lagrangeMultiplierSubproblem (D : Matrix (Fin N) (Fin N) ℝ)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) : ℝ :=
  2 * excessTarget rBar rC / (subproblemSharpeRatio D rC rHat ω - γ) ^ 2

lemma lagrangeMultiplierSubproblem_def (D : Matrix (Fin N) (Fin N) ℝ)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    lagrangeMultiplierSubproblem D rBar rC rHat γ ω =
      2 * excessTarget rBar rC / (subproblemSharpeRatio D rC rHat ω - γ) ^ 2 := by
  simp [lagrangeMultiplierSubproblem]

/-- Strict positivity, KKT stationarity at `ξ(ω)`, and unconstrained Lagrangian saddle-point
optimality for `μ* = 2 𝔯̄ / (H_ω - γ)²`. -/
theorem xiSubproblem_lagrange_multiplier {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    0 < lagrangeMultiplierSubproblem D rBar rC rHat γ ω ∧
    (2 : ℝ) • (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) =
      lagrangeMultiplierSubproblem D rBar rC rHat γ ω •
        (subvec ω (excessReturn rHat rC) -
          (γ / matNorm (submat ω D) (xiSubproblem D rBar rC rHat γ ω)) •
            (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω)) ∧
    ∀ u : Fin ω.card → ℝ,
      dotProduct (xiSubproblem D rBar rC rHat γ ω)
          (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) ≤
        dotProduct u (submat ω D *ᵥ u) -
          lagrangeMultiplierSubproblem D rBar rC rHat γ ω *
            (dotProduct (subvec ω (excessReturn rHat rC)) u -
              γ * matNorm (submat ω D) u - excessTarget rBar rC) := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  let rω := subvec ω (excessReturn rHat rC)
  let Hω := subproblemSharpeRatio D rC rHat ω
  let rBarEx := excessTarget rBar rC
  have hH_gt : γ < Hω := subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hH_pos : 0 < Hω := lt_trans hfeas.gamma_pos hH_gt
  have hH_sub : 0 < Hω - γ := sub_pos.mpr hH_gt
  have hr_pos : 0 < rBarEx := htw.excessTarget_pos
  have hμ_pos : 0 < lagrangeMultiplierSubproblem D rBar rC rHat γ ω := by
    rw [lagrangeMultiplierSubproblem_def]
    exact div_pos (mul_pos zero_lt_two hr_pos) (sq_pos_of_pos hH_sub)
  refine ⟨hμ_pos, ?_, fun u ↦ ?_⟩
  · have hscal :
        2 * (rBarEx / (Hω * (Hω - γ))) =
          (2 * rBarEx / (Hω - γ) ^ 2) *
            (1 - (γ / (rBarEx / (Hω - γ))) * (rBarEx / (Hω * (Hω - γ)))) := by
      field_simp [hH_pos.ne', hH_sub.ne', hr_pos.ne']
    ext k
    rw [lagrangeMultiplierSubproblem_def, submat_mulVec_xiSubproblem hD,
      matNorm_xiSubproblem hD htw rHat hfeas hω]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      2 * ((rBarEx / (Hω * (Hω - γ))) * rω k) =
          (2 * (rBarEx / (Hω * (Hω - γ)))) * rω k := by ring
      _ = ((2 * rBarEx / (Hω - γ) ^ 2) *
            (1 - (γ / (rBarEx / (Hω - γ))) * (rBarEx / (Hω * (Hω - γ))))) * rω k := by
          rw [hscal]
      _ = (2 * rBarEx / (Hω - γ) ^ 2) *
            (rω k - (γ / (rBarEx / (Hω - γ))) * ((rBarEx / (Hω * (Hω - γ))) * rω k)) := by
          ring
  · have hcs := dotProduct_subvec_le_sharpe_mul_matNorm hD rC rHat ω u
    rw [quadForm_xiSubproblem hD rBar rC rHat hfeas hω, lagrangeMultiplierSubproblem_def,
      ← matNorm_sq hDω u]
    have hstep : 0 ≤ (matNorm (submat ω D) u - rBarEx / (Hω - γ)) ^ 2 := sq_nonneg _
    have hident :
        matNorm (submat ω D) u ^ 2 -
            (2 * rBarEx / (Hω - γ) ^ 2) *
              ((Hω - γ) * matNorm (submat ω D) u - rBarEx) =
          (matNorm (submat ω D) u - rBarEx / (Hω - γ)) ^ 2 + (rBarEx / (Hω - γ)) ^ 2 := by
      field_simp [hH_sub.ne']
      ring
    have hmono :
        (2 * rBarEx / (Hω - γ) ^ 2) *
            (dotProduct rω u - γ * matNorm (submat ω D) u - rBarEx) ≤
          (2 * rBarEx / (Hω - γ) ^ 2) *
            ((Hω - γ) * matNorm (submat ω D) u - rBarEx) := by
      refine mul_le_mul_of_nonneg_left ?_ hμ_pos.le
      linarith
    linarith

lemma zeroPad_mem_feasibleSetP1_iff (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    zeroPad ω u ∈ feasibleSetP1 D rBar rC rHat γ ↔
      u ∈ reducedFeasibleSetP1 D rBar rC rHat γ ω := by
  rw [mem_feasibleSetP1_iff, mem_reducedFeasibleSetP1_iff,
    ← dotProduct_subvec_zeroPad, matNorm_zeroPad]

/-- Bijection induced by `zeroPad ω` between the reduced feasible set `𝒳_ω` and `𝒳 ∩ K_ω`. -/
noncomputable def subproblemP1_equiv (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    reducedFeasibleSetP1 D rBar rC rHat γ ω ≃
      (feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace ω : Set (Fin N → ℝ)) where
  toFun u := ⟨zeroPad ω u.1,
    ⟨(zeroPad_mem_feasibleSetP1_iff D rBar rC rHat γ ω u.1).mpr u.2,
     zeroPad_mem_supportSubspace ω u.1⟩⟩
  invFun x := ⟨subvec ω x.1, by
    rw [← zeroPad_mem_feasibleSetP1_iff, zeroPad_subvec_eq_of_mem_supportSubspace x.2.2]
    exact x.2.1⟩
  left_inv u := Subtype.ext (subvec_zeroPad ω u.1)
  right_inv x := Subtype.ext (zeroPad_subvec_eq_of_mem_supportSubspace x.2.2)

@[simp]
lemma subproblemP1_equiv_apply (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N))
    (u : reducedFeasibleSetP1 D rBar rC rHat γ ω) :
    (subproblemP1_equiv D rBar rC rHat γ ω u : Fin N → ℝ) = zeroPad ω u.1 := by
  simp [subproblemP1_equiv]

@[simp]
lemma subproblemP1_equiv_symm_apply (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N))
    (x : (feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace ω : Set (Fin N → ℝ))) :
    ((subproblemP1_equiv D rBar rC rHat γ ω).symm x : Fin ω.card → ℝ) = subvec ω x.1 := by
  simp [subproblemP1_equiv]

/-- Preservation of the quadratic variance objective `(Z_ω u)ᵀ D (Z_ω u) = uᵀ D_ω u` under
`subproblemP1_equiv`. -/
theorem subproblemP1_equiv_obj (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N))
    (u : reducedFeasibleSetP1 D rBar rC rHat γ ω) :
    dotProduct (subproblemP1_equiv D rBar rC rHat γ ω u : Fin N → ℝ)
        (D *ᵥ (subproblemP1_equiv D rBar rC rHat γ ω u : Fin N → ℝ)) =
      dotProduct u.1 (submat ω D *ᵥ u.1) :=
  (dotProduct_submat_zeroPad ω D u.1 u.1).symm

/-- Membership of `Ξ(ω) = Z_ω(ξ(ω))` in `𝒳 ∩ K_ω` for every nonempty support `ω`. -/
theorem xiPadded_mem_feasibleSetP1_inter_supportSubspace {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.PosDef) {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC)
    {rHat : Fin N → ℝ} {γ : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    xiPadded D rBar rC rHat γ ω ∈
      feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace ω :=
  ⟨(zeroPad_mem_feasibleSetP1_iff D rBar rC rHat γ ω _).mpr
    (xiSubproblem_mem_reducedFeasibleSetP1 hD htw hfeas hω),
   zeroPad_mem_supportSubspace ω _⟩

/-- Unique optimality of `Ξ(ω)` for `x ↦ xᵀ D x` over `𝒳 ∩ K_ω` for every nonempty support `ω`. -/
theorem xiPadded_isUniqueMin {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty)
    {x : Fin N → ℝ} (hx : x ∈ feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace ω) :
    dotProduct (xiPadded D rBar rC rHat γ ω) (D *ᵥ xiPadded D rBar rC rHat γ ω) ≤
      dotProduct x (D *ᵥ x) ∧
    (dotProduct (xiPadded D rBar rC rHat γ ω) (D *ᵥ xiPadded D rBar rC rHat γ ω) =
      dotProduct x (D *ᵥ x) ↔ x = xiPadded D rBar rC rHat γ ω) := by
  have hu : subvec ω x ∈ reducedFeasibleSetP1 D rBar rC rHat γ ω := by
    rw [← zeroPad_mem_feasibleSetP1_iff, zeroPad_subvec_eq_of_mem_supportSubspace hx.2]
    exact hx.1
  have hmin := xiSubproblem_isUniqueMin hD htw hfeas hω hu
  have hqξ : dotProduct (xiPadded D rBar rC rHat γ ω) (D *ᵥ xiPadded D rBar rC rHat γ ω) =
      dotProduct (xiSubproblem D rBar rC rHat γ ω)
        (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω) :=
    (dotProduct_submat_zeroPad ω D _ _).symm
  have hqx : dotProduct x (D *ᵥ x) = dotProduct (subvec ω x) (submat ω D *ᵥ subvec ω x) := by
    conv_lhs => rw [← zeroPad_subvec_eq_of_mem_supportSubspace hx.2]
    exact (dotProduct_submat_zeroPad ω D _ _).symm
  rw [hqξ, hqx]
  refine ⟨hmin.1, hmin.2.trans ?_⟩
  constructor
  · intro h
    rw [← zeroPad_subvec_eq_of_mem_supportSubspace hx.2, h, xiPadded_def]
  · rintro rfl
    exact subvec_zeroPad ω _

end SubproblemMinimizer

section LocalMinimizers

variable {N : ℕ}

lemma ne_zero_of_mem_feasibleSetP1 (D : Matrix (Fin N) (Fin N) ℝ)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) (rHat : Fin N → ℝ) (γ : ℝ)
    {x : Fin N → ℝ} (hx : x ∈ feasibleSetP1 D rBar rC rHat γ) : x ≠ 0 := by
  rintro rfl
  rw [mem_feasibleSetP1_iff, dotProduct_zero, matNorm_zero, mul_zero, sub_zero] at hx
  linarith [htw.excessTarget_pos]

/-- Neighborhood radius `ρ > 0` around `x̂` where off-support perturbations cannot decrease `ℱ_β`
relative to `x̂`. -/
noncomputable def rhoP1 (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (xHat : Fin N → ℝ) : ℝ :=
  if hne : (support xHat).Nonempty then
    min ((support xHat).inf' hne (fun i ↦ |xHat i|)) (β / (2 * (l1Norm (D *ᵥ xHat) + 1)))
  else
    β / (2 * (l1Norm (D *ᵥ xHat) + 1))

lemma rhoP1_eq_of_support_nonempty (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    {xHat : Fin N → ℝ} (hne : (support xHat).Nonempty) :
    rhoP1 D β xHat =
      min ((support xHat).inf' hne (fun i ↦ |xHat i|)) (β / (2 * (l1Norm (D *ᵥ xHat) + 1))) := by
  simp [rhoP1, hne]

/-- Positivity of the local neighborhood radius `rhoP1 D β xHat` whenever `β > 0`. -/
theorem rhoP1_pos (D : Matrix (Fin N) (Fin N) ℝ) {β : ℝ} (hβ : 0 < β) (xHat : Fin N → ℝ) :
    0 < rhoP1 D β xHat := by
  have hden : 0 < 2 * (l1Norm (D *ᵥ xHat) + 1) := by linarith [l1Norm_nonneg (D *ᵥ xHat)]
  have h2 : 0 < β / (2 * (l1Norm (D *ᵥ xHat) + 1)) := div_pos hβ hden
  by_cases hne : (support xHat).Nonempty
  · rw [rhoP1_eq_of_support_nonempty D β hne, lt_min_iff]
    refine ⟨?_, h2⟩
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact abs_pos.mpr (mem_support_iff.mp hi)
  · simp [rhoP1, hne, h2]

private lemma rhoP1_le_abs_of_mem_support (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    {xHat : Fin N → ℝ} {i : Fin N} (hi : i ∈ support xHat) :
    rhoP1 D β xHat ≤ |xHat i| := by
  have hne : (support xHat).Nonempty := ⟨i, hi⟩
  rw [rhoP1_eq_of_support_nonempty D β hne]
  exact le_trans (min_le_left _ _) (Finset.inf'_le _ hi)

private lemma rhoP1_le_ratio (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (xHat : Fin N → ℝ) :
    rhoP1 D β xHat ≤ β / (2 * (l1Norm (D *ᵥ xHat) + 1)) := by
  by_cases hne : (support xHat).Nonempty
  · rw [rhoP1_eq_of_support_nonempty D β hne]
    exact min_le_right _ _
  · simp [rhoP1, hne]

/-- Support additivity within `‖y‖ < rhoP1 D β xHat`:
`‖x̂ + y‖₀ = ‖x̂‖₀ + ∑_{i ∉ σ(x̂)} φ(y[i])`. -/
theorem local_support_indicator_P1 (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (xHat y : Fin N → ℝ)
    (hy : ‖y‖ < rhoP1 D β xHat) :
    l0Norm (xHat + y) = l0Norm xHat + ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by
  classical
  have hsplit1 : ∑ i : Fin N, indicator ((xHat + y) i) =
      (∑ i ∈ support xHat, indicator ((xHat + y) i)) +
        ∑ i ∈ (support xHat)ᶜ, indicator ((xHat + y) i) :=
    (Finset.sum_add_sum_compl (support xHat) (fun i ↦ indicator ((xHat + y) i))).symm
  have hsplit2 : ∑ i : Fin N, indicator (xHat i) =
      (∑ i ∈ support xHat, indicator (xHat i)) +
        ∑ i ∈ (support xHat)ᶜ, indicator (xHat i) :=
    (Finset.sum_add_sum_compl (support xHat) (fun i ↦ indicator (xHat i))).symm
  have hzero : ∑ i ∈ (support xHat)ᶜ, indicator (xHat i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hxi : xHat i = 0 := not_not.mp (mt mem_support_iff.mpr (Finset.mem_compl.mp hi))
    simp [hxi]
  rw [l0Norm_eq_sum_indicator (xHat + y), l0Norm_eq_sum_indicator xHat, hsplit1, hsplit2,
    hzero, add_zero]
  refine congrArg₂ (· + · : ℝ → ℝ → ℝ) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xHat i ≠ 0 := mem_support_iff.mp hi
    have hyi : |y i| < |xHat i| := lt_of_le_of_lt (norm_le_pi_norm y i)
      (lt_of_lt_of_le hy (rhoP1_le_abs_of_mem_support D β hi))
    have hsum_ne : (xHat + y) i ≠ 0 := by
      intro h0
      have hy_eq : y i = -xHat i := eq_neg_of_add_eq_zero_right h0
      rw [hy_eq, abs_neg] at hyi
      exact lt_irrefl _ hyi
    rw [indicator_of_ne_zero hsum_ne, indicator_of_ne_zero hxi]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xHat i = 0 := not_not.mp (mt mem_support_iff.mpr (Finset.mem_compl.mp hi))
    simp [Pi.add_apply, hxi]

/-- Off-support penalty domination for `objP1`: for any `y ∉ K_{σ(x̂)}` with
`‖y‖ < rhoP1 D β xHat`, `ℱ_β(x̂) ≤ ℱ_β(x̂ + y)`, with strict inequality whenever `σ(x̂)^c ≠ ∅`. -/
theorem local_off_support_obj_ge_P1 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {β : ℝ} (hβ : 0 < β) (xHat y : Fin N → ℝ)
    (hy : ‖y‖ < rhoP1 D β xHat) (hy_off : y ∉ supportSubspace (support xHat)) :
    objP1 D β xHat ≤ objP1 D β (xHat + y) ∧
      ((support xHat)ᶜ.Nonempty → objP1 D β xHat < objP1 D β (xHat + y)) := by
  classical
  have hy_off' : ∃ i ∈ (support xHat)ᶜ, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hy_off
    intro i hi
    exact hall i (Finset.mem_compl.mpr hi)
  obtain ⟨i₀, hi₀_compl, hyi₀⟩ := hy_off'
  have hsum_ge_one : 1 ≤ ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by
    calc
      (1 : ℝ) = indicator (y i₀) := (indicator_of_ne_zero hyi₀).symm
      _ ≤ ∑ i ∈ (support xHat)ᶜ, indicator (y i) :=
          Finset.single_le_sum (fun i _ ↦ indicator_nonneg (y i)) hi₀_compl
  have hquad_y : 0 ≤ dotProduct y (D *ᵥ y) := by
    have := hD.posSemidef.dotProduct_mulVec_nonneg y
    rwa [star_trivial] at this
  have hcs : |dotProduct (D *ᵥ xHat) y| ≤ ‖y‖ * l1Norm (D *ᵥ xHat) := by
    rw [dotProduct_comm]
    exact abs_dotProduct_le_norm_mul_l1Norm y (D *ᵥ xHat)
  have hdot_low : -(‖y‖ * l1Norm (D *ᵥ xHat)) ≤ dotProduct xHat (D *ᵥ y) := by
    rw [dotProduct_mulVec_comm_of_posDef hD xHat y, dotProduct_comm]
    exact (abs_le.mp hcs).1
  have hlin_lt_beta : 2 * (‖y‖ * l1Norm (D *ᵥ xHat)) < β := by
    have hden : 0 < 2 * (l1Norm (D *ᵥ xHat) + 1) := by linarith [l1Norm_nonneg (D *ᵥ xHat)]
    have hratio : ‖y‖ < β / (2 * (l1Norm (D *ᵥ xHat) + 1)) :=
      lt_of_lt_of_le hy (rhoP1_le_ratio D β xHat)
    have hmul : ‖y‖ * (2 * (l1Norm (D *ᵥ xHat) + 1)) < β := (lt_div_iff₀ hden).mp hratio
    have hnn : 0 ≤ ‖y‖ := norm_nonneg y
    linarith
  have hstrict : objP1 D β xHat < objP1 D β (xHat + y) := by
    rw [objP1_eq, objP1_eq, dotProduct_mulVec_expand hD xHat y,
      local_support_indicator_P1 D β xHat y hy]
    have hβ_sum : β ≤ β * ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by
      simpa using mul_le_mul_of_nonneg_left hsum_ge_one hβ.le
    linarith
  exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- Local optimality of `Ξ(ω)`: for every nonempty support `ω` and `β > 0`, `Ξ(ω)` is a local
minimizer of `ℱ_β` over `𝒳` with `1 ≤ |σ(Ξ(ω))|` and `σ(Ξ(ω)) ⊆ ω`. -/
theorem xiPadded_isLocalMinOn {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty)
    {β : ℝ} (hβ : 0 < β) :
    IsLocalMinOn (objP1 D β) (feasibleSetP1 D rBar rC rHat γ)
        (xiPadded D rBar rC rHat γ ω) ∧
      1 ≤ (support (xiPadded D rBar rC rHat γ ω)).card ∧
      support (xiPadded D rBar rC rHat γ ω) ⊆ ω := by
  let Ξ := xiPadded D rBar rC rHat γ ω
  have hΞ_mem := xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas hω
  have hΞ_sub : support Ξ ⊆ ω := support_zeroPad_subset ω _
  have hΞ_ne : Ξ ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hΞ_mem.1
  have hΞ_card : 1 ≤ (support Ξ).card := Finset.one_le_card.mpr (support_nonempty_iff.mpr hΞ_ne)
  refine ⟨?_, hΞ_card, hΞ_sub⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds Ξ (rhoP1_pos D hβ Ξ)) fun x hx_ball hx_mem ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  let y := x - Ξ
  have hx_eq : x = Ξ + y := (add_sub_cancel Ξ x).symm
  have hy_norm : ‖y‖ < rhoP1 D β Ξ := hx_ball
  by_cases hy_sub : y ∈ supportSubspace (support Ξ)
  · have hy_ω : y ∈ supportSubspace ω :=
      mem_supportSubspace_iff_support_subset.mpr
        ((mem_supportSubspace_iff_support_subset.mp hy_sub).trans hΞ_sub)
    have hx_ω : x ∈ feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace ω := by
      refine ⟨hx_mem, fun i hi ↦ ?_⟩
      rw [hx_eq]
      change Ξ i + y i = 0
      dsimp only [Ξ]
      rw [hΞ_mem.2 i hi, hy_ω i hi, add_zero]
    have hquad_le := (xiPadded_isUniqueMin hD htw hfeas hω hx_ω).1
    have hl0_eq : l0Norm x = l0Norm Ξ := by
      rw [hx_eq, local_support_indicator_P1 D β Ξ y hy_norm]
      have hzero : ∑ i ∈ (support Ξ)ᶜ, indicator (y i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hyi : y i = 0 := hy_sub i (Finset.mem_compl.mp hi)
        simp [hyi]
      rw [hzero, add_zero]
    rw [objP1_eq, objP1_eq, hl0_eq]
    linarith
  · rw [hx_eq]
    exact (local_off_support_obj_ge_P1 hD hβ Ξ y hy_norm hy_sub).1

/-- Convexity of the deterministic feasible set `𝒳 = {x ∈ ℝ^N : 𝔯ᵀ x - γ ‖x‖_D ≥ 𝔯̄}` whenever
`D` is positive definite and `γ ≥ 0`. -/
theorem convex_feasibleSetP1 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Convex ℝ (feasibleSetP1 D rBar rC rHat γ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSetP1_iff] at hx hy ⊢
  have hlin : dotProduct (excessReturn rHat rC) (a • x + b • y) =
      a * dotProduct (excessReturn rHat rC) x + b * dotProduct (excessReturn rHat rC) y := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnorm : matNorm D (a • x + b • y) ≤ a * matNorm D x + b * matNorm D y := by
    calc
      matNorm D (a • x + b • y) ≤ matNorm D (a • x) + matNorm D (b • y) :=
          matNorm_add_le hD _ _
      _ = |a| * matNorm D x + |b| * matNorm D y := by rw [matNorm_smul, matNorm_smul]
      _ = a * matNorm D x + b * matNorm D y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hcomb : a * excessTarget rBar rC + b * excessTarget rBar rC = excessTarget rBar rC := by
    calc
      a * excessTarget rBar rC + b * excessTarget rBar rC =
          (a + b) * excessTarget rBar rC := by ring
      _ = excessTarget rBar rC := by rw [hab, one_mul]
  have ha_mul := mul_le_mul_of_nonneg_left hx ha
  have hb_mul := mul_le_mul_of_nonneg_left hy hb
  have hγ_mul := mul_le_mul_of_nonneg_left hnorm hγ
  linarith

/-- Support characterization of local minimizers: every feasible local minimizer `x̂ ∈ 𝒳` of `ℱ_β`
satisfies `x̂ = Ξ(σ(x̂))`. -/
theorem localMin_eq_xiPadded_support {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {β : ℝ} (hβ : 0 < β)
    {xHat : Fin N → ℝ} (hx : xHat ∈ feasibleSetP1 D rBar rC rHat γ)
    (hloc : IsLocalMinOn (objP1 D β) (feasibleSetP1 D rBar rC rHat γ) xHat) :
    xHat = xiPadded D rBar rC rHat γ (support xHat) := by
  by_contra hne
  have hx_ne : xHat ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx
  have hσ : (support xHat).Nonempty := support_nonempty_iff.mpr hx_ne
  let Ξ := xiPadded D rBar rC rHat γ (support xHat)
  have hΞ_mem := xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas hσ
  have hx_sub : xHat ∈ feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace (support xHat) :=
    ⟨hx, mem_supportSubspace_iff_support_subset.mpr (Finset.Subset.refl _)⟩
  have hmin := xiPadded_isUniqueMin hD htw hfeas hσ hx_sub
  have hquad_lt : dotProduct Ξ (D *ᵥ Ξ) < dotProduct xHat (D *ᵥ xHat) :=
    lt_of_le_of_ne hmin.1 (fun heq ↦ hne (hmin.2.mp heq))
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ, hδ_pos, hball⟩ := hloc
  let t : ℝ := min (1 / 2) (δ / (2 * (‖Ξ - xHat‖ + 1)))
  have ht_pos : 0 < t := by
    refine lt_min (by norm_num) ?_
    exact div_pos hδ_pos (by linarith [norm_nonneg (Ξ - xHat)])
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let xt : Fin N → ℝ := (1 - t) • xHat + t • Ξ
  have hxt_feas : xt ∈ feasibleSetP1 D rBar rC rHat γ :=
    convex_feasibleSetP1 hD rBar rC rHat hfeas.gamma_pos.le hx hΞ_mem.1
      (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  have hxt_dist : dist xt xHat < δ := by
    have hdiff : xt - xHat = t • (Ξ - xHat) := by
      ext i
      simp [xt]
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hle : t ≤ δ / (2 * (‖Ξ - xHat‖ + 1)) := min_le_right _ _
    have hden : 0 < 2 * (‖Ξ - xHat‖ + 1) := by linarith [norm_nonneg (Ξ - xHat)]
    have hmul : t * (2 * (‖Ξ - xHat‖ + 1)) ≤ δ := (le_div_iff₀ hden).mp hle
    have hnn : 0 ≤ ‖Ξ - xHat‖ := norm_nonneg _
    nlinarith
  have hxt_supp : support xt ⊆ support xHat := by
    rw [← mem_supportSubspace_iff_support_subset]
    intro i hi
    have hxi : xHat i = 0 := by simpa [mem_support_iff] using hi
    have hΞi : Ξ i = 0 := hΞ_mem.2 i hi
    simp [xt, hxi, hΞi]
  have hl0_le : l0Norm xt ≤ l0Norm xHat := by
    rw [l0Norm_def, l0Norm_def]
    exact Nat.cast_le.mpr (Finset.card_le_card hxt_supp)
  have hquad_xt : dotProduct xt (D *ᵥ xt) < dotProduct xHat (D *ᵥ xHat) := by
    have hexp : dotProduct xt (D *ᵥ xt) =
        (1 - t) ^ 2 * dotProduct xHat (D *ᵥ xHat) +
          2 * (1 - t) * t * dotProduct xHat (D *ᵥ Ξ) +
          t ^ 2 * dotProduct Ξ (D *ᵥ Ξ) := by
      simp only [xt, dotProduct_mulVec_expand hD, smul_dotProduct, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul]
      ring
    have hcs : dotProduct xHat (D *ᵥ Ξ) ≤ matNorm D xHat * matNorm D Ξ :=
      (abs_le.mp (abs_dotProduct_mulVec_le_matNorm hD xHat Ξ)).2
    have hamgm : 2 * (matNorm D xHat * matNorm D Ξ) ≤
        dotProduct xHat (D *ᵥ xHat) + dotProduct Ξ (D *ᵥ Ξ) := by
      have hsq : 0 ≤ (matNorm D xHat - matNorm D Ξ) ^ 2 := sq_nonneg _
      rw [← matNorm_sq hD xHat, ← matNorm_sq hD Ξ]
      nlinarith
    have hprod_pos : 0 < (1 - t) * t := mul_pos (sub_pos.mpr ht_lt_one) ht_pos
    have hcross : 2 * (1 - t) * t * dotProduct xHat (D *ᵥ Ξ) ≤
        (1 - t) * t * (dotProduct xHat (D *ᵥ xHat) + dotProduct Ξ (D *ᵥ Ξ)) := by
      nlinarith
    have hconv_comb :
        (1 - t) ^ 2 * dotProduct xHat (D *ᵥ xHat) +
          (1 - t) * t * (dotProduct xHat (D *ᵥ xHat) + dotProduct Ξ (D *ᵥ Ξ)) +
          t ^ 2 * dotProduct Ξ (D *ᵥ Ξ) =
        (1 - t) * dotProduct xHat (D *ᵥ xHat) + t * dotProduct Ξ (D *ᵥ Ξ) := by ring
    nlinarith
  have hobj_lt : objP1 D β xt < objP1 D β xHat := by
    rw [objP1_eq, objP1_eq]
    nlinarith
  have hobj_ge : objP1 D β xHat ≤ objP1 D β xt := hball hxt_dist hxt_feas
  linarith

end LocalMinimizers

end Papers.arxiv_2609_11749

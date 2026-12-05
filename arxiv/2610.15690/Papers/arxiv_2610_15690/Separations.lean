module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15690.BoltzmannLipschitz

/-!
# Sharpness and Constant Separations for Softmax and Boltzmann Policies

This module formalizes the Lipschitz constant sharpness and separation results from Sections 4 and 5
of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and Lipschitz Continuity for Truncated
Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"* (`arXiv:2610.15690v1`).

## Main declarations

- **Softmax two-free-logits sharpness and binary-logit constant separation**
  (Section 5, lines 587–588, 603–604):
  - `not_hasScoreLipschitz_softmax_two_free_logits_of_lt`: for two free logits (`α = Fin 2`), the
    global nuclear-to-operator score Lipschitz constant `softmaxLipschitzConst B τ = B^2 / (2 τ^2)`
    cannot be reduced to any `L < B^2 / (2 τ^2)`.
  - `not_hasScoreLipschitz_softmax_two_free_logits_binaryConst`: in particular, the single free
    binary logit constant `B^2 / (4 τ^2)` does not hold for the two-row matrix parameterization.
- **Boltzmann Frobenius-norm rank-factor regularity and rank-2 separation**
  (Section 4, lines 508–512):
  - `matrixFrobeniusNorm` (`_def`, `_one_fin_two`): matrix Frobenius norm wrapper avoiding norm
    instance ambiguity with `Matrix.Norms.L2Operator`.
  - `satisfiesScoreRegularity_boltzmann_of_frobenius_rank`: score regularity constants
    `R_\pi = 2 \sqrt{r} B_F / \tau` and `L_\pi = r B_F^2 / \tau^2` obtained when converting a
    rank-`r` Frobenius feature bound `‖F(s, a)‖_F ≤ B_F` via
    `‖F‖_* ≤ \sqrt{\mathrm{rank}(F)} ‖F‖_F`.
  - `boltzmannRankTwoFrobFeature`, `matrixFrobeniusNorm_boltzmannRankTwoFrobFeature`: two-action
    rank-2 matrix feature family of constant Frobenius norm `B_F`.
  - `not_hasScoreLipschitz_boltzmann_frobenius_rank_two_of_lt`,
    `not_hasScoreLipschitz_boltzmann_frobenius_rank_two_naive`: strict sharpness of the rank-2
    constant `2 B_F^2 / \tau^2` and separation from the naive nuclear-norm constant
    `B_F^2 / \tau^2`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15690

/-! ### 1. Matrix Frobenius Norm Wrapper and Rank-Factor Bound -/

section FrobeniusNormWrapper

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm `‖M‖_F` of a real matrix `M : Matrix ι κ ℝ`. -/
noncomputable def matrixFrobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ℝ := ‖M‖

/-- Definitional expansion of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    matrixFrobeniusNorm M = ‖M‖ := rfl

private lemma matrixFrobeniusNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : 0 ≤ matrixFrobeniusNorm M :=
  norm_nonneg M

private lemma matrixFrobeniusNorm_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : matrixFrobeniusNorm (-M) = matrixFrobeniusNorm M := by
  simp only [matrixFrobeniusNorm_def, norm_neg]

private lemma matrixFrobeniusNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (M : Matrix ι κ ℝ) :
    matrixFrobeniusNorm (c • M) = |c| * matrixFrobeniusNorm M := by
  simp only [matrixFrobeniusNorm_def, norm_smul, Real.norm_eq_abs]

/-- The Frobenius norm of the `2 × 2` identity matrix equals `√2`. -/
@[simp, grind =] theorem matrixFrobeniusNorm_one_fin_two :
    matrixFrobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.sqrt 2 := by
  rw [matrixFrobeniusNorm_def, Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Real.sqrt_eq_rpow]
  norm_num

private lemma nuclearNorm_le_sqrt_rank_mul_matrixFrobeniusNorm
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) :
    M.nuclearNorm ≤ Real.sqrt (M.rank : ℝ) * matrixFrobeniusNorm M := by
  rw [matrixFrobeniusNorm_def]
  exact boltzmann_nuclearNorm_le_sqrt_rank_mul_frobenius M

end FrobeniusNormWrapper

open scoped Matrix.Norms.L2Operator

/-! ### 2. Shared Derivative Lower-Bound Engine for Score Lipschitz Failure -/

section DerivativeLowerBound

private lemma l2_opNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [Matrix.l2_opNorm_def]
  have hid : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hid, ContinuousLinearMap.norm_id]

private lemma not_hasScoreLipschitz_of_hasFDerivAt_frobeniusInner
    {S_state A ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Score : Matrix ι κ ℝ → S_state → A → Matrix ι κ ℝ}
    {supp : Set A} {s : S_state} {a : A} (ha : a ∈ supp)
    {D : Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ} {U V : Matrix ι κ ℝ} {c L : ℝ}
    (hderiv : HasFDerivAt (fun W ↦ Score W s a) D 0)
    (hU : ‖U‖ = 1) (hV : ‖V‖ ≤ 1)
    (hc : frobeniusInner V (D U) = c) (hL : L < |c|) :
    ¬ HasScoreLipschitz Score supp L := by
  intro hLip
  have h_ray : HasDerivAt (fun t : ℝ ↦ t • U) U 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const U
  have hderiv0 : HasFDerivAt (fun W ↦ Score W s a) D ((0 : ℝ) • U) := by
    simpa only [zero_smul] using hderiv
  have hline : HasDerivAt (fun t : ℝ ↦ Score (t • U) s a) (D U) 0 := by
    simpa only [Function.comp_def] using hderiv0.comp_hasDerivAt (0 : ℝ) h_ray
  have hg : HasDerivAt (fun t : ℝ ↦ frobeniusInner V (Score (t • U) s a)) c 0 := by
    have hcomp := (frobeniusInnerCLM V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, frobeniusInnerCLM_apply, hc] using hcomp
  let q : ℝ → ℝ := fun t ↦
    |t⁻¹ * (frobeniusInner V (Score (t • U) s a) - frobeniusInner V (Score 0 s a))|
  have htend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 |c|) := by
    have hnorm := (continuous_abs.tendsto c).comp hg.tendsto_slope_zero_right
    refine hnorm.congr fun t ↦ ?_
    simp [q, smul_eq_mul]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), q t ≤ L := by
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    have hstep := hLip (t • U) 0 s a ha
    have hnorm_U : ‖t • U - 0‖ = t := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le, hU, mul_one]
    rw [hnorm_U] at hstep
    dsimp [q]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), ← frobeniusInner_sub_right]
    have hdual : |frobeniusInner V (Score (t • U) s a - Score 0 s a)| ≤ L * t := by
      calc
        |frobeniusInner V (Score (t • U) s a - Score 0 s a)|
            ≤ ‖V‖ * (Score (t • U) s a - Score 0 s a).nuclearNorm :=
              abs_frobeniusInner_le_opNorm_mul_nuclearNorm V _
        _ ≤ 1 * (Score (t • U) s a - Score 0 s a).nuclearNorm :=
              mul_le_mul_of_nonneg_right hV (Matrix.nuclearNorm_nonneg _)
        _ = (Score (t • U) s a - Score 0 s a).nuclearNorm := one_mul _
        _ ≤ L * t := hstep
    calc
      t⁻¹ * |frobeniusInner V (Score (t • U) s a - Score 0 s a)| ≤ t⁻¹ * (L * t) :=
        mul_le_mul_of_nonneg_left hdual (inv_pos.mpr ht).le
      _ = L := by field_simp [ht.ne']
  exact not_le_of_gt hL (le_of_tendsto htend hev)

end DerivativeLowerBound

/-! ### 3. Softmax Two-Free-Logits Sharpness and Binary-Logit Constant Separation -/

section SoftmaxSeparation

private lemma softmaxProb_zero_fin_two {S_state κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) :
    softmaxProb (α := Fin 2) τ φ 0 s = uniformBinaryProb := by
  ext i
  fin_cases i <;> simp [softmaxProb_def, softmaxNormalizer_def, uniformBinaryProb_apply]

private lemma rankOneMatrix_toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : EuclideanSpace ℝ ι) (v w : EuclideanSpace ℝ κ) :
    (rankOneMatrix u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneMatrix_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Sharpness of the softmax Lipschitz constant for two free logits**:
if `0 < B`, `0 < τ`, and `‖φ s₀‖ = B` at some state `s₀`, then `policyScore (softmaxProb τ φ)`
over `Fin 2` fails `HasScoreLipschitz` on `Set.univ` for every `L < B^2 / (2 τ^2)`. -/
theorem not_hasScoreLipschitz_softmax_two_free_logits_of_lt
    {S_state κ : Type*} [Fintype κ] [DecidableEq κ] {B τ L : ℝ}
    (hB : 0 < B) (hτ : 0 < τ) (hL : L < softmaxLipschitzConst B τ)
    (φ : S_state → EuclideanSpace ℝ κ) (s₀ : S_state) (hφ : ‖φ s₀‖ = B) :
    ¬ HasScoreLipschitz (policyScore (softmaxProb (α := Fin 2) τ φ))
      (Set.univ : Set (Fin 2)) L := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv₀_sq : ‖v₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v₀]
    norm_num
  have hv₀_norm : ‖v₀‖ = Real.sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg v₀) (Real.sqrt_nonneg 2)).mp (by rw [hv₀_sq, Real.sq_sqrt zero_le_two])
  let u : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)),
      hv₀_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  let U : Matrix (Fin 2) κ ℝ := B⁻¹ • rankOneMatrix u (φ s₀)
  let V : Matrix (Fin 2) κ ℝ := -rankOneMatrix u (B⁻¹ • φ s₀)
  have hU_nuc : U.nuclearNorm = 1 := by
    rw [Matrix.nuclearNorm_smul, abs_of_pos (inv_pos.mpr hB), nuclearNorm_rankOneMatrix,
      hu_norm, one_mul, hφ, inv_mul_cancel₀ hB.ne']
  have hUφ : U.toEuclideanLin (φ s₀) = B • u := by
    dsimp [U]
    rw [map_smul, LinearMap.smul_apply, rankOneMatrix_toEuclideanLin_apply,
      real_inner_self_eq_norm_sq, hφ, smul_smul, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hB.ne']
  have hU_norm : ‖U‖ = 1 := by
    refine le_antisymm ((Matrix.l2_opNorm_le_nuclearNorm U).trans_eq hU_nuc) ?_
    have hle : ‖U.toEuclideanLin (φ s₀)‖ ≤ ‖U‖ * ‖φ s₀‖ :=
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U).le_opNorm (φ s₀)
    rw [hUφ, norm_smul, Real.norm_eq_abs, abs_of_pos hB, hu_norm, mul_one, hφ] at hle
    exact (le_mul_iff_one_le_left hB).mp hle
  have hV_eq : V = -U := by
    dsimp [V, U]
    rw [rankOneMatrix_smul_right]
  have hV_norm : ‖V‖ ≤ 1 := by
    rw [hV_eq, norm_neg, hU_norm]
  have heq : (fun W' : Matrix (Fin 2) κ ℝ ↦ policyScore (softmaxProb (α := Fin 2) τ φ) W' s₀ 0) =
      fun W' ↦ softmaxScoreFormula τ φ W' s₀ 0 :=
    funext fun W' ↦ policyScore_softmaxProb τ φ W' s₀ 0
  have hderiv : HasFDerivAt
      (fun W' : Matrix (Fin 2) κ ℝ ↦ policyScore (softmaxProb (α := Fin 2) τ φ) W' s₀ 0)
      (softmaxScoreFDerivCLM τ φ 0 s₀) 0 := by
    rw [heq]
    exact hasFDerivAt_softmaxScoreFormula τ φ 0 s₀ 0
  have hjac_u : (softmaxJacobian uniformBinaryProb).toEuclideanLin u = (1 / 2 : ℝ) • u := by
    dsimp [u]
    rw [map_smul, softmaxJacobian_two_free_logits_eigenvector, smul_comm]
  have hDU : softmaxScoreFDerivCLM τ φ 0 s₀ U =
      -(B / (2 * τ ^ 2)) • rankOneMatrix u (φ s₀) := by
    calc
      softmaxScoreFDerivCLM τ φ 0 s₀ U
          = -(τ ^ 2)⁻¹ • rankOneMatrix
              ((softmaxJacobian uniformBinaryProb).toEuclideanLin (B • u)) (φ s₀) := by
            rw [softmaxScoreFDerivCLM_apply, softmaxProb_zero_fin_two, hUφ]
      _ = -(τ ^ 2)⁻¹ • rankOneMatrix ((B * (1 / 2 : ℝ)) • u) (φ s₀) := by
            rw [map_smul, hjac_u, smul_smul]
      _ = (-(τ ^ 2)⁻¹ * (B * (1 / 2 : ℝ))) • rankOneMatrix u (φ s₀) := by
            rw [rankOneMatrix_smul_left, smul_smul]
      _ = -(B / (2 * τ ^ 2)) • rankOneMatrix u (φ s₀) := by
            congr 1
            ring
  have hinner_self :
      frobeniusInner (rankOneMatrix u (φ s₀)) (rankOneMatrix u (φ s₀)) = B ^ 2 := by
    rw [frobeniusInner_rankOneMatrix_left, rankOneMatrix_toEuclideanLin_apply,
      real_inner_self_eq_norm_sq, hφ, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    ring
  have hc : frobeniusInner V (softmaxScoreFDerivCLM τ φ 0 s₀ U) = B ^ 2 / (2 * τ ^ 2) := by
    rw [hDU, hV_eq, show U = B⁻¹ • rankOneMatrix u (φ s₀) from rfl, frobeniusInner_neg_left,
      frobeniusInner_smul_left, frobeniusInner_smul_right, hinner_self]
    field_simp [hB.ne']
  have hL' : L < |B ^ 2 / (2 * τ ^ 2)| := by
    rwa [abs_of_nonneg (div_nonneg (sq_nonneg B) (mul_nonneg zero_le_two (sq_nonneg τ))),
      ← softmaxLipschitzConst_def]
  exact not_hasScoreLipschitz_of_hasFDerivAt_frobeniusInner (Set.mem_univ (0 : Fin 2))
    hderiv hU_norm hV_norm hc hL'

/-- **Separation between two free logits and a single free binary logit**:
for two free logits (`α = Fin 2`), `policyScore (softmaxProb τ φ)` fails `HasScoreLipschitz`
with the single free binary logit constant `B^2 / (4 τ^2)` whenever `0 < B`, `0 < τ`, and
`‖φ s₀‖ = B` at some state `s₀`. -/
theorem not_hasScoreLipschitz_softmax_two_free_logits_binaryConst
    {S_state κ : Type*} [Fintype κ] [DecidableEq κ] {B τ : ℝ}
    (hB : 0 < B) (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (s₀ : S_state) (hφ : ‖φ s₀‖ = B) :
    ¬ HasScoreLipschitz (policyScore (softmaxProb (α := Fin 2) τ φ))
      (Set.univ : Set (Fin 2)) (B ^ 2 / (4 * τ ^ 2)) := by
  refine not_hasScoreLipschitz_softmax_two_free_logits_of_lt hB hτ ?_ φ s₀ hφ
  rw [softmaxLipschitzConst_def]
  have hpos : 0 < B ^ 2 / τ ^ 2 := div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hτ)
  linarith [show B ^ 2 / (4 * τ ^ 2) = (1 / 4 : ℝ) * (B ^ 2 / τ ^ 2) by ring,
    show B ^ 2 / (2 * τ ^ 2) = (1 / 2 : ℝ) * (B ^ 2 / τ ^ 2) by ring]

end SoftmaxSeparation

/-! ### 4. Boltzmann Frobenius-Norm Rank-Factor Regularity and Rank-2 Separation -/

section BoltzmannFrobeniusSeparation

/-- **Boltzmann score regularity under a rank-`r` Frobenius feature bound**:
if `F(s, a)` has rank at most `r` and Frobenius norm `matrixFrobeniusNorm (F s a) ≤ B_F`, then
converting via `‖F‖_* ≤ √(rank F) ‖F‖_F` yields `SatisfiesScoreRegularity` with constants
`R_\pi = 2 √r B_F / τ` and `L_\pi = r B_F^2 / τ^2`. -/
theorem satisfiesScoreRegularity_boltzmann_of_frobenius_rank
    {S_state A ι κ : Type*} [MeasurableSpace A] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B_F : ℝ} (r : ℕ)
    {F : S_state → A → Matrix ι κ ℝ} [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ) (hB : 0 ≤ B_F)
    (hF_meas : ∀ s, Measurable (F s))
    (hF_rank : ∀ s a, (F s a).rank ≤ r)
    (hF_frob : ∀ s a, matrixFrobeniusNorm (F s a) ≤ B_F) :
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
      (2 * (Real.sqrt (r : ℝ) * B_F) / τ) ((r : ℝ) * B_F ^ 2 / τ ^ 2) := by
  have hF_nuc : ∀ s a, (F s a).nuclearNorm ≤ Real.sqrt ((r : ℝ) * B_F ^ 2) := by
    intro s a
    calc
      (F s a).nuclearNorm ≤ Real.sqrt ((F s a).rank : ℝ) * matrixFrobeniusNorm (F s a) :=
        nuclearNorm_le_sqrt_rank_mul_matrixFrobeniusNorm (F s a)
      _ ≤ Real.sqrt (r : ℝ) * B_F :=
        mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hF_rank s a)) (hF_frob s a)
          (matrixFrobeniusNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((r : ℝ) * B_F ^ 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hB]
  have hreg := satisfiesScoreRegularity_boltzmann ν hν_pos hτ hF_meas hF_nuc
  have hR : boltzmannRadius (Real.sqrt ((r : ℝ) * B_F ^ 2)) τ =
      2 * (Real.sqrt (r : ℝ) * B_F) / τ := by
    rw [boltzmannRadius_def, Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hB]
  have hL : boltzmannLipschitzConst (Real.sqrt ((r : ℝ) * B_F ^ 2)) τ =
      (r : ℝ) * B_F ^ 2 / τ ^ 2 := by
    rw [boltzmannLipschitzConst_def,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg B_F))]
  rwa [hR, hL] at hreg

/-- Two-action `2 × 2` rank-2 feature map `F(s, 0) = (B_F / √2) I_2`,
`F(s, 1) = -(B_F / √2) I_2` on `Fin 2`, attaining Frobenius norm `B_F` and nuclear norm `√2 B_F`. -/
noncomputable def boltzmannRankTwoFrobFeature {S_state : Type*} (B_F : ℝ) (_ : S_state)
    (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if a = 0 then (B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  else -(B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `boltzmannRankTwoFrobFeature`. -/
theorem boltzmannRankTwoFrobFeature_def {S_state : Type*} (B_F : ℝ) (s : S_state) (a : Fin 2) :
    boltzmannRankTwoFrobFeature B_F s a =
      if a = 0 then (B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else -(B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Evaluation of `boltzmannRankTwoFrobFeature` at `a = 0`. -/
@[simp, grind =] theorem boltzmannRankTwoFrobFeature_zero {S_state : Type*}
    (B_F : ℝ) (s : S_state) :
    boltzmannRankTwoFrobFeature B_F s 0 =
      (B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Evaluation of `boltzmannRankTwoFrobFeature` at `a = 1`. -/
@[simp, grind =] theorem boltzmannRankTwoFrobFeature_one {S_state : Type*}
    (B_F : ℝ) (s : S_state) :
    boltzmannRankTwoFrobFeature B_F s 1 =
      -(B_F / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- For `0 ≤ B_F`, `boltzmannRankTwoFrobFeature B_F s a` has exact Frobenius norm `B_F`. -/
theorem matrixFrobeniusNorm_boltzmannRankTwoFrobFeature {S_state : Type*}
    {B_F : ℝ} (hB : 0 ≤ B_F) (s : S_state) (a : Fin 2) :
    matrixFrobeniusNorm (boltzmannRankTwoFrobFeature B_F s a) = B_F := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv_nn : 0 ≤ B_F / Real.sqrt 2 := div_nonneg hB hsqrt_pos.le
  fin_cases a
  · simp [matrixFrobeniusNorm_smul, abs_of_nonneg hdiv_nn, div_mul_cancel₀ _ hsqrt_pos.ne']
  · simp [matrixFrobeniusNorm_neg, matrixFrobeniusNorm_smul, abs_of_nonneg hdiv_nn,
      div_mul_cancel₀ _ hsqrt_pos.ne']

private lemma measurable_boltzmannRankTwoFrobFeature {S_state : Type*} (B_F : ℝ) (s : S_state) :
    Measurable (boltzmannRankTwoFrobFeature B_F s) :=
  measurable_of_finite _

private lemma nuclearNorm_boltzmannRankTwoFrobFeature_le {S_state : Type*}
    {B_F : ℝ} (hB : 0 ≤ B_F) (s : S_state) (a : Fin 2) :
    (boltzmannRankTwoFrobFeature B_F s a).nuclearNorm ≤ Real.sqrt 2 * B_F := by
  have hone_nuc : (1 : Matrix (Fin 2) (Fin 2) ℝ).nuclearNorm = 2 := by
    rw [← Matrix.diagonal_one, Matrix.nuclearNorm_diagonal]
    simp
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv_nn : 0 ≤ B_F / Real.sqrt 2 := div_nonneg hB hsqrt_pos.le
  have hval : (B_F / Real.sqrt 2) * 2 = Real.sqrt 2 * B_F := by
    calc
      (B_F / Real.sqrt 2) * 2 = (B_F / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) := by
        rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 * B_F := by field_simp [hsqrt_pos.ne']
  fin_cases a
  · simp [Matrix.nuclearNorm_smul, hone_nuc, abs_of_nonneg hdiv_nn, hval]
  · simp [Matrix.nuclearNorm_neg, Matrix.nuclearNorm_smul, hone_nuc,
      abs_of_nonneg hdiv_nn, hval]

private lemma boltzmannExpectFeature_rankTwoFrob_zero {S_state : Type*}
    (B_F τ : ℝ) (s : S_state) :
    boltzmannExpectFeature (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannRankTwoFrobFeature B_F) 0 s = 0 := by
  ext i j
  rw [boltzmannExpectFeature_apply, Matrix.zero_apply,
    integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [boltzmannDensity_zero_left, boltzmannRankTwoFrobFeature_zero,
    boltzmannRankTwoFrobFeature_one, measureReal_def]

private lemma frobeniusInner_one_one_fin_two :
    frobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  rw [frobeniusInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  norm_num

private lemma boltzmannFeatureCovDir_rankTwoFrob_zero {S_state : Type*}
    (B_F τ : ℝ) (s : S_state) :
    boltzmannFeatureCovDir (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannRankTwoFrobFeature B_F) 0 s (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      B_F ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hcount0 : (Measure.count : Measure (Fin 2)).real {0} = 1 := by
    simp [measureReal_def]
  have hcount1 : (Measure.count : Measure (Fin 2)).real {1} = 1 := by
    simp [measureReal_def]
  ext i j
  rw [boltzmannFeatureCovDir_apply, boltzmannExpectFeature_rankTwoFrob_zero,
    integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [sub_zero, boltzmannDensity_zero_left, measureReal_count_fin_two_univ,
    boltzmannRankTwoFrobFeature_zero, boltzmannRankTwoFrobFeature_one,
    frobeniusInner_smul_right, frobeniusInner_one_one_fin_two, Matrix.smul_apply, smul_eq_mul,
    hcount0, hcount1]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hne2]
  rw [hsq2]
  ring

/-- **Sharpness of the rank-2 Boltzmann Frobenius Lipschitz constant**:
if `0 < B_F` and `0 < τ`, then the rank-2 feature policy `boltzmannRankTwoFrobFeature B_F` under
counting measure on `Fin 2` fails `HasScoreLipschitz` on `Set.univ` for every
`L < 2 * B_F ^ 2 / τ ^ 2`. -/
theorem not_hasScoreLipschitz_boltzmann_frobenius_rank_two_of_lt
    {S_state : Type*} [Nonempty S_state] {B_F τ L : ℝ}
    (hB : 0 < B_F) (hτ : 0 < τ) (hL : L < 2 * B_F ^ 2 / τ ^ 2) :
    ¬ HasScoreLipschitz
      (policyScore (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
        (boltzmannRankTwoFrobFeature B_F)))
      Set.univ L := by
  obtain ⟨s⟩ := ‹Nonempty S_state›
  let ν : S_state → Measure (Fin 2) := fun _ ↦ Measure.count
  let F : S_state → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := boltzmannRankTwoFrobFeature B_F
  let hmeas := measurable_boltzmannRankTwoFrobFeature B_F s
  let hnuc := nuclearNorm_boltzmannRankTwoFrobFeature_le hB.le s
  have heq :
      (fun W' : Matrix (Fin 2) (Fin 2) ℝ ↦ policyScore (boltzmannDensity ν τ F) W' s 0) =
        fun W' ↦ boltzmannScoreFormula ν τ F W' s 0 :=
    funext fun W' ↦ policyScore_boltzmannDensity ν W' s 0
      measureReal_count_fin_two_univ_pos hτ hmeas hnuc
  have hderiv : HasFDerivAt
      (fun W' : Matrix (Fin 2) (Fin 2) ℝ ↦ policyScore (boltzmannDensity ν τ F) W' s 0)
      (-(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν 0 s hτ hmeas hnuc) 0 := by
    rw [heq]
    exact hasFDerivAt_boltzmannScoreFormula ν 0 s 0
      measureReal_count_fin_two_univ_pos hτ hmeas hnuc
  have hc :
      frobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((-(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν 0 s hτ hmeas hnuc)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) = -(2 * B_F ^ 2 / τ ^ 2) := by
    rw [smul_apply, boltzmannFeatureCovCLM_apply,
      boltzmannFeatureCovDir_rankTwoFrob_zero, frobeniusInner_smul_right,
      frobeniusInner_smul_right, frobeniusInner_one_one_fin_two]
    ring
  have hL' : L < |-(2 * B_F ^ 2 / τ ^ 2)| := by
    rwa [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg B_F)) (sq_nonneg τ))]
  exact not_hasScoreLipschitz_of_hasFDerivAt_frobeniusInner (Set.mem_univ (0 : Fin 2))
    hderiv l2_opNorm_one_fin_two l2_opNorm_one_fin_two.le hc hL'

/-- **Rank-factor separation for Frobenius-bounded Boltzmann features**:
when only the Frobenius norm bound `‖F(s, a)‖_F ≤ B_F` holds (realized here with rank `2`), the
naive nuclear-norm Lipschitz constant `B_F ^ 2 / τ ^ 2` fails `HasScoreLipschitz` on `Set.univ`.
-/
theorem not_hasScoreLipschitz_boltzmann_frobenius_rank_two_naive
    {S_state : Type*} [Nonempty S_state] {B_F τ : ℝ}
    (hB : 0 < B_F) (hτ : 0 < τ) :
    ¬ HasScoreLipschitz
      (policyScore (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
        (boltzmannRankTwoFrobFeature B_F)))
      Set.univ (B_F ^ 2 / τ ^ 2) := by
  refine not_hasScoreLipschitz_boltzmann_frobenius_rank_two_of_lt hB hτ ?_
  have hpos : 0 < B_F ^ 2 / τ ^ 2 := div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hτ)
  linarith [show 2 * B_F ^ 2 / τ ^ 2 = 2 * (B_F ^ 2 / τ ^ 2) by ring]

end BoltzmannFrobeniusSeparation

end Papers.arxiv_2610_15690

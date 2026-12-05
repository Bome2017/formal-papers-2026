module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.OfflineEstimation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2605_05967.MatrixBernsteinBridge

/-!
# Misspecified KRR: Refined Effective-Dimension Guarantees and Counterexamples

Formalizes Theorem B.1, the small-regularization bound
`\eqref{eq:refinederr}`, and genuine-carrier counterexamples and joint non-vacuity
witnesses for `arXiv:2605.05967v1`.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_05967
open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### 4. Refined Effective-Dimension Guarantees (Theorem B.1) -/
section RefinedEffectiveDim

private lemma whitened_coord {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) (z : X) (i : ℕ) :
    whitenedVecLp M tau z i = Real.sqrt (M.eigenval i / (tau + M.eigenval i)) * M.eigenfun i z :=
  whitenedLpVec_apply M.eigenval_nonneg M.summable_eigenval htau (fun j ↦ hφ j z) i
private lemma norm_whitened_le {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) (z : X) :
    ‖whitenedVecLp M tau z‖ ≤ Real.sqrt (effectiveDim M tau) := by
  simpa [effectiveDim_def] using
    norm_whitenedLpVec_le M.eigenval_nonneg M.summable_eigenval htau (fun i ↦ hφ i z)
private lemma k_diag_le_tsum_of_eigenfun_bdd {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    {D : Measure X} (M : MercerDecomposition k D) (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) (z : X) :
    k z z ≤ ∑' i, M.eigenval i := by
  rw [← (M.hasSum_kernel z z).tsum_eq]
  refine (M.hasSum_kernel z z).summable.tsum_le_tsum (fun i ↦ ?_) M.summable_eigenval
  rw [mul_assoc, ← sq]; exact mul_le_of_le_one_right (M.eigenval_nonneg i)
    (by rw [← sq_abs]; nlinarith [abs_nonneg (M.eigenfun i z), hφ i z])
private def whitenedBadSet {Ω X : Type*} {n : ℕ} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ)
    (xs : Fin n → Ω → X) (N : ℕ) : Set Ω :=
  {ω | ¬ (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
    (1 - whitenedDiag μ tau N) + whitenedEmpCov μ tau φ N xs ω}
private lemma measureReal_iUnion_whitenedBadSet_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {k : X → X → ℝ} (M : MercerDecomposition k D)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} (hxs_ind : iIndepFun xs P)
    (hxs_meas : ∀ t, Measurable (xs t)) (hxs_law : ∀ t, Measure.map (xs t) P = D)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) {tau delta : ℝ} (htau : 0 < tau)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta)) :
    P.real (⋃ N : ℕ, whitenedBadSet M.eigenval tau M.eigenfun xs N) ≤ delta / 3 := by
  have hmono : Monotone (whitenedBadSet M.eigenval tau M.eigenfun xs) :=
    monotone_nat_of_le_succ fun N ω hω hle ↦ hω <| by
      rw [Matrix.le_iff] at hle ⊢; have hsub := hle.submatrix Fin.castSucc
      rwa [show (((1 - whitenedDiag M.eigenval tau (N + 1)) + whitenedEmpCov M.eigenval tau
            M.eigenfun (N + 1) xs ω) - (1 / 2 : ℝ) • 1).submatrix Fin.castSucc Fin.castSucc =
          ((1 - whitenedDiag M.eigenval tau N) + whitenedEmpCov M.eigenval tau M.eigenfun N xs ω)
            - (1 / 2 : ℝ) • 1 by
        ext i j; simp [Matrix.one_apply, whitenedDiag_apply, whitenedEmpCov_apply,
          whitenedVec_apply, Fin.castSucc_inj]] at hsub
  rw [Measure.real, hmono.measure_iUnion]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hdelta.1.le (by norm_num)) (iSup_le fun N ↦ ?_)
  have hN := measureReal_whitened_resolvent_norm_gt_le hxs_ind hxs_meas hxs_law
    M.measurable_eigenfun M.orthonormal_eigenfun hφ M.eigenval_nonneg M.summable_eigenval htau
    hdelta hn (by simpa [effectiveDim_def] using hn_sample) N
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal hN
private lemma half_mul_norm_sq_le_whitened_quad {Ω X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} {D : Measure X} (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) {n : ℕ} (xs : Fin n → Ω → X) {ω : Ω}
    (hω : ω ∉ ⋃ N : ℕ, whitenedBadSet M.eigenval tau M.eigenfun xs N) (v : ℓ2) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (∑' i : ℕ, (tau / (tau + M.eigenval i)) * (v i) ^ 2) +
        (n : ℝ)⁻¹ * ∑ t : Fin n, ⟪whitenedVecLp M tau (xs t ω), v⟫_ℝ ^ 2 := by
  set w := whitenedVecLp M tau
  have hall (N : ℕ) : (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      (1 - whitenedDiag M.eigenval tau N) + whitenedEmpCov M.eigenval tau M.eigenfun N xs ω := by
    by_contra hbad; exact hω (Set.mem_iUnion.mpr ⟨N, hbad⟩)
  have hN_le (N : ℕ) : (1 / 2 : ℝ) * ∑ i ∈ Finset.range N, (v i) ^ 2 ≤
      (∑ i ∈ Finset.range N, (tau / (tau + M.eigenval i)) * (v i) ^ 2) +
        (n : ℝ)⁻¹ * ∑ t : Fin n, (∑ i ∈ Finset.range N, w (xs t ω) i * v i) ^ 2 := by
    let u : Fin N → ℝ := fun i ↦ v i
    have hq := (Matrix.le_iff.mp (hall N)).dotProduct_mulVec_nonneg u
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hq
    have h_lhs : u ⬝ᵥ u = ∑ i ∈ Finset.range N, (v i) ^ 2 := by
      simp only [u, dotProduct, ← sq]; exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (v i) ^ 2) N
    have h_diag : u ⬝ᵥ ((1 - whitenedDiag M.eigenval tau N) *ᵥ u) =
        ∑ i ∈ Finset.range N, (tau / (tau + M.eigenval i)) * (v i) ^ 2 := by
      have h1 : (1 - whitenedDiag M.eigenval tau N) *ᵥ u =
          fun i : Fin N ↦ (tau / (tau + M.eigenval i)) * v i := by
        ext i; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, whitenedDiag_def,
          Matrix.mulVec_diagonal, Pi.sub_apply, u]
        have hden : tau + M.eigenval i ≠ 0 := by linarith [M.eigenval_nonneg i]
        field_simp [hden]; ring
      rw [h1]; simp only [dotProduct, u, show ∑ i : Fin N, v i * ((tau / (tau + M.eigenval i)) *
        v i) = ∑ i : Fin N, (tau / (tau + M.eigenval i)) * (v i) ^ 2 from Finset.sum_congr rfl
        fun _ _ ↦ by ring]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (tau / (tau + M.eigenval i)) * (v i) ^ 2) N
    have h_cov : u ⬝ᵥ (whitenedEmpCov M.eigenval tau M.eigenfun N xs ω *ᵥ u) =
        (n : ℝ)⁻¹ * ∑ t : Fin n, (∑ i ∈ Finset.range N, w (xs t ω) i * v i) ^ 2 := by
      rw [whitenedEmpCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
        dotProduct_sum]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hvec (i : Fin N) : whitenedVec M.eigenval tau M.eigenfun N (xs t ω) i = w (xs t ω) i :=
        by rw [whitenedVec_apply, whitened_coord M htau hφ]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hvec, u]
      rw [show ∑ i : Fin N, v i * ∑ j : Fin N, w (xs t ω) i * w (xs t ω) j * v j =
        (∑ i : Fin N, w (xs t ω) i * v i) ^ 2 from by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ w (xs t ω) i * v i) N]
    linarith
  obtain ⟨hv_sum, hv_eq⟩ := summable_lp_sq v
  have h_d_sum : Summable (fun i : ℕ ↦ (tau / (tau + M.eigenval i)) * (v i) ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (div_nonneg htau.le
      (by linarith [M.eigenval_nonneg i])) (sq_nonneg _)) (fun i ↦ mul_le_of_le_one_left
      (sq_nonneg _) (div_le_one_of_le₀ (by linarith [M.eigenval_nonneg i])
      (by linarith [M.eigenval_nonneg i]))) hv_sum
  have h_cov_sum : Tendsto (fun N ↦ ∑ t : Fin n, (∑ i ∈ Finset.range N, w (xs t ω) i * v i) ^ 2)
      atTop (𝓝 (∑ t : Fin n, ⟪w (xs t ω), v⟫_ℝ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ (tendsto_sum_range_mul_lp (w (xs t ω)) v).pow 2
  exact le_of_tendsto_of_tendsto (hv_eq ▸ hv_sum.hasSum.tendsto_sum_nat.const_mul _)
    (h_d_sum.hasSum.tendsto_sum_nat.add (h_cov_sum.const_mul _)) (Eventually.of_forall hN_le)
private def scaleLpVec (a : ℕ → ℝ) (u : ℓ2) : ℓ2 := by
  classical exact if h : Memℓp (fun i ↦ a i * u i) 2 then ⟨fun i ↦ a i * u i, h⟩ else 0
private lemma scaleLpVec_apply {a : ℕ → ℝ} {C : ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_bdd : ∀ i, a i ≤ C) (u : ℓ2) (i : ℕ) : scaleLpVec a u i = a i * u i := by
  classical
  have hmem : Memℓp (fun j ↦ a j * u j) 2 := by
    rw [memℓp_gen_iff (by norm_num)]; refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ ?_) ((summable_lp_sq u).1.mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha_nn j) (ha_bdd j) 2) (sq_nonneg _)
  unfold scaleLpVec; rw [dite_eq_left hmem]
private lemma whitened_scale_quad {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) (hφ : ∀ i z, |M.eigenfun i z| ≤ 1)
    {s : ℝ} (hs : 0 < s) (u : ℓ2) :
    let v := scaleLpVec (fun i ↦ Real.sqrt ((tau + M.eigenval i) / s)) u
    (∀ i : ℕ, v i = Real.sqrt ((tau + M.eigenval i) / s) * u i) ∧
      (∀ z : X, ⟪whitenedVecLp M tau z, v⟫_ℝ = (Real.sqrt s)⁻¹ * ⟪rkhsVec M z, u⟫_ℝ) ∧
      (∑' i : ℕ, (tau / (tau + M.eigenval i)) * (v i) ^ 2) = (tau / s) * ‖u‖ ^ 2 := by
  intro v; have hv_i (i : ℕ) : v i = Real.sqrt ((tau + M.eigenval i) / s) * u i :=
    scaleLpVec_apply (fun _ ↦ Real.sqrt_nonneg _) (fun i ↦ Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (add_le_add_right
        (M.summable_eigenval.le_tsum i fun j _ ↦ M.eigenval_nonneg j) tau) hs.le)) u i
  refine ⟨hv_i, fun z ↦ ?_, ?_⟩
  · rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun i ↦ ?_
    rw [whitened_coord M htau hφ, rkhsLpVec_apply_of_hasSum M.eigenval_nonneg
      (M.hasSum_kernel z z) i, hv_i i]; simp only [RCLike.inner_apply, conj_trivial]
    have hden : 0 < tau + M.eigenval i := by linarith [M.eigenval_nonneg i]
    rw [Real.sqrt_div (M.eigenval_nonneg i), Real.sqrt_div hden.le]
    field_simp [Real.sqrt_ne_zero'.mpr hden, Real.sqrt_ne_zero'.mpr hs]
  · rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hden : 0 < tau + M.eigenval i := by linarith [M.eigenval_nonneg i]
    rw [hv_i i, mul_pow, Real.sq_sqrt (div_nonneg hden.le hs.le)]
    simp only [RCLike.inner_apply, conj_trivial]; field_simp [hs.ne', hden.ne']
private lemma posteriorVar_le_two_mul_tau_mul_effectiveDim_of_notMem {Ω X : Type*}
    [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X} (M : MercerDecomposition k D)
    {n : ℕ} (hn : 1 ≤ n) (xs : Fin n → Ω → X) {tau : ℝ} (htau : 0 < tau)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) {ω : Ω}
    (hω : ω ∉ ⋃ N : ℕ, whitenedBadSet M.eigenval tau M.eigenfun xs N) (x : X) :
    posteriorVar k (fun t ↦ xs t ω) tau x ≤ 2 * tau * effectiveDim M tau := by
  set zs : Fin n → X := fun t ↦ xs t ω; set lam := (n : ℝ) * tau
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hlam : 0 < lam := mul_pos hn_pos htau
  set ψ := rkhsVec M; set w := whitenedVecLp M tau; set K := kernelGramMatrix k zs
  set c := (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ kernelEvalVec k zs x
  have hAc := add_smul_mulVec_inv_mulVec k zs
    ((TauCeti.posSemidef_of_inner_eq (inner_rkhsVec_eq_kernel M)).submatrix zs) hlam
    (kernelEvalVec k zs x)
  set gx : ℓ2 := ψ x - ∑ t : Fin n, c t • ψ (zs t); have hψ_in := inner_rkhsVec_eq_kernel M
  have h_in_zs (s : Fin n) : ⟪ψ (zs s), gx⟫_ℝ = lam * c s := by
    have hs_eq : (K *ᵥ c) s + lam * c s = k (zs s) x := by
      have h := hAc; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      exact congrFun h s
    have hK_in : ⟪ψ (zs s), ∑ t : Fin n, c t • ψ (zs t)⟫_ℝ = (K *ᵥ c) s := by
      rw [real_inner_comm, inner_sum_rkhsVec]; simp only [K, Matrix.mulVec, dotProduct,
        kernelGramMatrix_apply]; exact Finset.sum_congr rfl fun t _ ↦ by
          rw [← hψ_in, ← hψ_in (zs s), real_inner_comm]; ring
    rw [inner_sub_right, hψ_in, hK_in]; linarith
  have h_in_x : ⟪ψ x, gx⟫_ℝ = posteriorVar k zs tau x := by
    rw [inner_sub_right, hψ_in, posteriorVar_apply]; congr 1
    rw [real_inner_comm, inner_sum_rkhsVec]; simp only [dotProduct, kernelEvalVec_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [c, K, lam]; ring
  have h_var_eq : posteriorVar k zs tau x = ‖gx‖ ^ 2 + lam * ∑ t : Fin n, (c t) ^ 2 := by
    have hnorm : ‖gx‖ ^ 2 = ⟪ψ x, gx⟫_ℝ - ∑ t : Fin n, c t * ⟪ψ (zs t), gx⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [gx, inner_sub_left, sum_inner, real_inner_smul_left]
    have hsum_c : ∑ t : Fin n, c t * ⟪ψ (zs t), gx⟫_ℝ = lam * ∑ t : Fin n, (c t) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [h_in_zs t]; ring
    linarith
  set v := scaleLpVec (fun i ↦ Real.sqrt ((tau + M.eigenval i) / tau)) gx
  obtain ⟨_, h_wv, h_rhs1⟩ := whitened_scale_quad M htau hφ htau gx
  rw [div_self htau.ne', one_mul] at h_rhs1
  have h_quad := half_mul_norm_sq_le_whitened_quad M htau hφ xs hω v
  have h_rhs2 : (n : ℝ)⁻¹ * ∑ t : Fin n, ⟪w (zs t), v⟫_ℝ ^ 2 = lam * ∑ t : Fin n, (c t) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [h_wv (zs t), h_in_zs t, mul_pow, inv_pow, Real.sq_sqrt htau.le]
    dsimp [lam]; field_simp [hn_pos.ne', htau.ne']
  have hv_sq : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ posteriorVar k zs tau x := by linarith
  have hvar_nn := posteriorVar_nonneg k zs x
    ((TauCeti.posSemidef_of_inner_eq (inner_rkhsVec_eq_kernel M)).submatrix _) htau
  have hvar_le :
      posteriorVar k zs tau x ≤ Real.sqrt tau * (Real.sqrt (effectiveDim M tau) * ‖v‖) := by
    rw [show posteriorVar k zs tau x = Real.sqrt tau * ⟪w x, v⟫_ℝ by
      rw [h_wv x, h_in_x, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr htau), one_mul]]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_whitened_le M htau hφ x) (norm_nonneg v))))
      (Real.sqrt_nonneg _)
  have hd_nn := effectiveDim_nonneg M htau.le
  have hsq_ineq : (posteriorVar k zs tau x) ^ 2 ≤
      (2 * tau * effectiveDim M tau) * posteriorVar k zs tau x :=
    ((pow_le_pow_left₀ hvar_nn hvar_le 2).trans_eq (by
      rw [mul_pow, mul_pow, Real.sq_sqrt htau.le, Real.sq_sqrt hd_nn]; ring)).trans
      ((mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ^ 2 ≤ 2 * posteriorVar k zs tau x)
        (mul_nonneg htau.le hd_nn)).trans_eq (by ring))
  rcases eq_or_lt_of_le hvar_nn with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) hd_nn
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_ineq) hpos
/-- **High-Probability Posterior Variance Bound**: under bounded eigenfunctions and
`n ≥ 64 * d_eff * log(576 * d_eff / delta)`, `posteriorVar ≤ 2 * tau * d_eff` with failure
`≤ delta / 3`. -/
theorem measureReal_posteriorVar_gt_two_mul_tau_mul_effectiveDim_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {k : X → X → ℝ} (M : MercerDecomposition k D)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} (hxs_ind : iIndepFun xs P)
    (hxs_meas : ∀ t, Measurable (xs t)) (hxs_law : ∀ t, Measure.map (xs t) P = D)
    (hφ_bdd : ∀ i z, |M.eigenfun i z| ≤ 1) {tau delta : ℝ} (htau : 0 < tau)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta)) (x : X) :
    P.real {ω | 2 * tau * effectiveDim M tau < posteriorVar k (fun t ↦ xs t ω) tau x} ≤
      delta / 3 := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (measureReal_iUnion_whitenedBadSet_le M hn hxs_ind hxs_meas hxs_law hφ_bdd htau hdelta
      hn_sample)
  by_contra hnot; exact (not_le_of_gt hω)
    (posteriorVar_le_two_mul_tau_mul_effectiveDim_of_notMem M hn xs htau hφ_bdd hnot x)
private lemma measureReal_whitenedBadSet_or_empSubPop_gt_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {k : X → X → ℝ} (M : MercerDecomposition k D)
    {tau delta eps : ℝ} (htau : 0 < tau) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} (hxs_ind : iIndepFun xs P)
    (hxs_meas : ∀ t, Measurable (xs t)) (hxs_law : ∀ t, Measure.map (xs t) P = D)
    (hφ : ∀ i z, |M.eigenfun i z| ≤ 1) (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun z ↦ |g z|))
    (heps : 0 ≤ eps) (hg_eps : supNorm g ≤ eps) :
    P.real ((⋃ N : ℕ, whitenedBadSet M.eigenval tau M.eigenfun xs N) ∪
      {ω | ∃ x : X, 2 * effectiveDim M tau * (1 + lebesgueConst M tau) *
          (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
            (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n) * eps <
        |empiricalKRR k (fun t ↦ xs t ω) (fun t ↦ g (xs t ω)) tau x - popKRR M tau g x|}) ≤
      2 * delta / 3 := by
  set κ_M : ℝ := ∑' i, M.eigenval i; have hκ_M : 0 ≤ κ_M := tsum_nonneg M.eigenval_nonneg
  have hk_M := k_diag_le_tsum_of_eigenfun_bdd M hφ
  set r : X → ℝ := fun z ↦ g z - popKRR M tau g z; set M_r : ℝ := (1 + lebesgueConst M tau) * eps
  have hM_r : 0 ≤ M_r := mul_nonneg (by linarith [lebesgueConst_nonneg M tau]) heps
  obtain ⟨hr_m, hr_bdd⟩ := popResidual_spec M hκ_M hk_M htau hg_meas hg_bdd hg_eps
  have hg_all (z : X) : |g z| ≤ eps := (abs_le_supNorm hg_bdd z).trans hg_eps
  have h_bad := measureReal_iUnion_whitenedBadSet_le M hn hxs_ind hxs_meas hxs_law hφ htau hdelta
    hn_sample
  have h_bern := measureReal_whitened_vector_bernstein hxs_ind hxs_meas hxs_law
    M.measurable_eigenfun hφ M.eigenval_nonneg M.summable_eigenval htau hr_m hM_r hr_bdd hdelta hn
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h_bad h_bern).trans_eq (by ring)))
  rcases hω with hω_bad | ⟨x, hx⟩; · exact Or.inl hω_bad
  by_cases hω_bad : ω ∈ ⋃ N : ℕ, whitenedBadSet M.eigenval tau M.eigenfun xs N
  · exact Or.inl hω_bad
  refine Or.inr ?_; by_contra hle_bern; simp only [Set.mem_ofPred_eq, not_lt] at hle_bern
  rw [← effectiveDim_def] at hle_bern
  set zs : Fin n → X := fun t ↦ xs t ω; set ψ := rkhsVec M; set w := whitenedVecLp M tau
  set Δ := empSubPopLp M zs tau g
  set δ_rkhs := ((n : ℝ)⁻¹ • ∑ t : Fin n, r (zs t) • ψ (zs t)) - ∫ z, r z • ψ z ∂D
  set δ_w := ((n : ℝ)⁻¹ • ∑ t : Fin n, r (zs t) • w (zs t)) - ∫ z, r z • w z ∂D
  obtain ⟨h_pt, h_norm_eq⟩ := empSubPop_eq M hκ_M hk_M htau hn zs hg_meas heps hg_all
  set v := scaleLpVec (fun i ↦ Real.sqrt ((tau + M.eigenval i) / 1)) Δ
  obtain ⟨hv_i', h_wv', h_rhs1⟩ := whitened_scale_quad M htau hφ zero_lt_one Δ
  have hv_i (i : ℕ) : v i = Real.sqrt (tau + M.eigenval i) * Δ i := by
    dsimp [v]; simpa [div_one] using hv_i' i
  have h_wv (z : X) : ⟪w z, v⟫_ℝ = ⟪Δ, ψ z⟫_ℝ := by
    have h := h_wv' z; simp only [Real.sqrt_one, inv_one, one_mul] at h
    exact h.trans (real_inner_comm _ _)
  have hrel (z : X) (i : ℕ) : ψ z i = Real.sqrt (tau + M.eigenval i) * w z i := by
    have hden : 0 < tau + M.eigenval i := by linarith [M.eigenval_nonneg i]
    rw [whitened_coord M htau hφ, rkhsLpVec_apply_of_hasSum M.eigenval_nonneg
      (M.hasSum_kernel z z) i, Real.sqrt_div (M.eigenval_nonneg i)]
    field_simp [Real.sqrt_ne_zero'.mpr hden]
  have hδ_coord (i : ℕ) : δ_rkhs i = Real.sqrt (tau + M.eigenval i) * δ_w i := by
    have hint_ψ := intSmulLp (D := D) (r := r) hr_m hM_r hr_bdd (fun j ↦ by
        rw [show (fun z ↦ ψ z j) = fun z ↦ Real.sqrt (M.eigenval j) * M.eigenfun j z from
          funext fun z ↦ rkhsLpVec_apply_of_hasSum M.eigenval_nonneg (M.hasSum_kernel z z) j]
        exact (M.measurable_eigenfun j).const_mul _)
      (fun z ↦ norm_rkhsLpVec_le_of_hasSum M.eigenval_nonneg (M.hasSum_kernel z z) (hk_M z)) i
    have hint_w := intSmulLp (D := D) (r := r) hr_m hM_r hr_bdd (fun j ↦ by
        rw [show (fun z ↦ w z j) = fun z ↦
          Real.sqrt (M.eigenval j / (tau + M.eigenval j)) * M.eigenfun j z from
          funext fun z ↦ whitened_coord M htau hφ z j]
        exact (M.measurable_eigenfun j).const_mul _) (fun z ↦ norm_whitened_le M htau hφ z) i
    change (∫ z, r z • ψ z ∂D) i = ∫ z, r z * ψ z i ∂D at hint_ψ
    change (∫ z, r z • w z ∂D) i = ∫ z, r z * w z i ∂D at hint_w
    simp only [δ_rkhs, δ_w, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hint_ψ, hint_w, show ∑ t : Fin n, r (zs t) * ψ (zs t) i =
        Real.sqrt (tau + M.eigenval i) * ∑ t : Fin n, r (zs t) * w (zs t) i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hrel (zs t) i]; ring,
      show ∫ z, r z * ψ z i ∂D = Real.sqrt (tau + M.eigenval i) * ∫ z, r z * w z i ∂D from by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp; rw [hrel z i]; ring)]; ring
  have h_in_δ : ⟪δ_rkhs, Δ⟫_ℝ = ⟪δ_w, v⟫_ℝ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun i ↦ ?_
    rw [hδ_coord i, hv_i i]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have h_quad := half_mul_norm_sq_le_whitened_quad M htau hφ xs hω_bad v
  have h_rhs_eq : (∑' i : ℕ, (tau / (tau + M.eigenval i)) * (v i) ^ 2) +
      (n : ℝ)⁻¹ * ∑ t : Fin n, ⟪w (zs t), v⟫_ℝ ^ 2 = ⟪δ_w, v⟫_ℝ := by
    have h_eq := congrArg (fun u ↦ ⟪u, Δ⟫_ℝ) h_norm_eq
    simp only [inner_add_left, real_inner_smul_left, sum_inner] at h_eq
    change tau * ⟪Δ, Δ⟫_ℝ + (n : ℝ)⁻¹ * ∑ t : Fin n, ⟪Δ, ψ (zs t)⟫_ℝ * ⟪ψ (zs t), Δ⟫_ℝ =
      ⟪δ_rkhs, Δ⟫_ℝ at h_eq
    have hsum_eq : ∑ t : Fin n, ⟪w (zs t), v⟫_ℝ ^ 2 =
        ∑ t : Fin n, ⟪Δ, ψ (zs t)⟫_ℝ * ⟪ψ (zs t), Δ⟫_ℝ :=
      Finset.sum_congr rfl fun t _ ↦ by rw [h_wv (zs t), real_inner_comm (ψ (zs t)) Δ, sq]
    rw [div_one] at h_rhs1
    change (∑' i : ℕ, (tau / (tau + M.eigenval i)) * (v i) ^ 2) = tau * ‖Δ‖ ^ 2 at h_rhs1
    rw [← h_in_δ, ← h_eq, real_inner_self_eq_norm_sq Δ, h_rhs1, hsum_eq]
  have hv_le : ‖v‖ ≤ 2 * ‖δ_w‖ := by
    have h1 : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖δ_w‖ * ‖v‖ := by linarith [real_inner_le_norm δ_w v]
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos; · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith : ‖v‖ * ‖v‖ ≤ (2 * ‖δ_w‖) * ‖v‖) hpos
  have h_pt_bd : |empiricalKRR k zs (fun t ↦ g (zs t)) tau x - popKRR M tau g x| ≤
      2 * Real.sqrt (effectiveDim M tau) * ‖δ_w‖ := by
    rw [h_pt x, ← h_wv x]; exact (abs_real_inner_le_norm (w x) v).trans ((mul_le_mul
      (norm_whitened_le M htau hφ x) hv_le (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring))
  have h_prod : 2 * Real.sqrt (effectiveDim M tau) * ‖δ_w‖ ≤
      2 * effectiveDim M tau * (1 + lebesgueConst M tau) *
        (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
          (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n) * eps := by
    refine (mul_le_mul_of_nonneg_left hle_bern (by positivity)).trans_eq ?_
    have hsq := Real.mul_self_sqrt (effectiveDim_nonneg M htau.le)
    dsimp [M_r]; linear_combination (2 * (1 + lebesgueConst M tau) * (4 / (3 * (n : ℝ)) *
      Real.log (3 / delta) + (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n) * eps) * hsq
  linarith
/-- **Whitened Empirical-to-Population Misspecification Concentration**: uniform-in-`x` drift
bound scaling with `effectiveDim M tau` under `n ≥ 64 * d_eff * log(576 * d_eff / delta)`. -/
theorem measureReal_whitened_empiricalKRR_sub_popKRR_gt_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {k : X → X → ℝ} (M : MercerDecomposition k D)
    {tau delta eps : ℝ} (htau : 0 < tau) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} (hxs_ind : iIndepFun xs P)
    (hxs_meas : ∀ t, Measurable (xs t)) (hxs_law : ∀ t, Measure.map (xs t) P = D)
    (hφ_bdd : ∀ i z, |M.eigenfun i z| ≤ 1) (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun z ↦ |g z|))
    (heps : 0 ≤ eps) (hg_eps : supNorm g ≤ eps) :
    P.real {ω | ∃ x : X,
      2 * effectiveDim M tau * (1 + lebesgueConst M tau) *
          (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
            (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n) * eps <
        |empiricalKRR k (fun t ↦ xs t ω) (fun t ↦ g (xs t ω)) tau x - popKRR M tau g x|} ≤
      2 * delta / 3 :=
  (measureReal_mono Set.subset_union_right (measure_ne_top P _)).trans
    (measureReal_whitenedBadSet_or_empSubPop_gt_le M htau hdelta hn hxs_ind hxs_meas hxs_law
      hφ_bdd hn_sample hg_meas hg_bdd heps hg_eps)
/-- **Theorem B.1 (`\label{thm:fundlebtwo}`, Refined Pointwise Offline KRR Error Bound)**:
replaces `κ / tau` with `2 * effectiveDim M tau` under bounded eigenfunctions. -/
theorem empiricalKRR_refined_pointwise_error_bound {Ω X H : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure X} [IsProbabilityMeasure D]
    {k : X → X → ℝ} (hk_id : RKHS.IsScalarIdKernel H k) (M : MercerDecomposition k D)
    (hφ_bdd : ∀ i z, |M.eigenfun i z| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} {ys : Fin n → Ω → ℝ} {f : X → ℝ} {R : ℝ}
    (hNoise : HasOfflineSubgaussianNoise P D xs ys f R) (hf_meas : Measurable f)
    (fStar : H) (hf_bdd : BddAbove (Set.range fun z ↦ |f z - fStar z|))
    {tau delta : ℝ} (htau : 0 < tau) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta)) (x : X) :
    let eps := supNorm (fun z ↦ f z - fStar z)
    P.real {ω |
      (2 * R * Real.sqrt (Real.log (6 / delta)) + Real.sqrt ((n : ℝ) * tau) * ‖fStar‖) *
          Real.sqrt (2 * effectiveDim M tau / (n : ℝ)) +
        (lebesgueConst M tau + 1 +
          2 * effectiveDim M tau * (1 + lebesgueConst M tau) *
            (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
              (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n)) * eps <
      |empiricalKRR k (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x - f x|} ≤ delta := by
  intro eps; set fEps : X → ℝ := fun z ↦ f z - fStar z
  have h1 := measureReal_empiricalKRR_sub_fStar_gt_le hk_id M.measurable_uncurry_kernel hn hNoise
    hf_meas fStar htau (c := 3) (by norm_num) hdelta x
  rw [show (2 : ℝ) * 3 / delta = 6 / delta by ring] at h1
  have h23 := measureReal_whitenedBadSet_or_empSubPop_gt_le M htau hdelta hn
    hNoise.indep_xs hNoise.measurable_xs hNoise.map_xs hφ_bdd hn_sample (g := fEps)
    (hf_meas.sub (measurable_rkhs_apply hk_id M.measurable_uncurry_kernel fStar))
    hf_bdd (supNorm_nonneg fEps) le_rfl
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h23).trans_eq (by ring)))
  by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_exists] at hnot hω
  obtain ⟨hE1, hnot_bad, hE2⟩ := hnot
  have hσ := Real.sqrt_le_sqrt
    (posteriorVar_le_two_mul_tau_mul_effectiveDim_of_notMem M hn xs htau hφ_bdd hnot_bad x)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hR := hNoise.nonneg_R
  have hd_nn := effectiveDim_nonneg M htau.le
  have halg : (2 * R * Real.sqrt (Real.log (6 / delta)) / Real.sqrt ((n : ℝ) * tau) + ‖fStar‖) *
        Real.sqrt (2 * tau * effectiveDim M tau) =
      (2 * R * Real.sqrt (Real.log (6 / delta)) + Real.sqrt ((n : ℝ) * tau) * ‖fStar‖) *
        Real.sqrt (2 * effectiveDim M tau / (n : ℝ)) := by
    rw [Real.sqrt_mul hn_pos.le tau,
      show 2 * tau * effectiveDim M tau = tau * (2 * effectiveDim M tau) by ring,
      Real.sqrt_mul htau.le _, Real.sqrt_div (mul_nonneg (by norm_num) hd_nn) (n : ℝ)]
    field_simp [Real.sqrt_ne_zero'.mpr hn_pos, Real.sqrt_ne_zero'.mpr htau]
  have hT1 : 2 * R * posteriorStd k (fun t ↦ xs t ω) tau x * Real.sqrt (Real.log (6 / delta)) /
        Real.sqrt ((n : ℝ) * tau) + posteriorStd k (fun t ↦ xs t ω) tau x * ‖fStar‖ ≤
      (2 * R * Real.sqrt (Real.log (6 / delta)) + Real.sqrt ((n : ℝ) * tau) * ‖fStar‖) *
        Real.sqrt (2 * effectiveDim M tau / (n : ℝ)) := by
    rw [show 2 * R * posteriorStd k (fun t ↦ xs t ω) tau x * Real.sqrt (Real.log (6 / delta)) /
        Real.sqrt ((n : ℝ) * tau) + posteriorStd k (fun t ↦ xs t ω) tau x * ‖fStar‖ =
        (2 * R * Real.sqrt (Real.log (6 / delta)) / Real.sqrt ((n : ℝ) * tau) + ‖fStar‖) *
        posteriorStd k (fun t ↦ xs t ω) tau x by ring, ← halg]
    exact mul_le_mul_of_nonneg_left hσ (by positivity)
  have hp := abs_popKRR_sub_self_le hk_id M (tsum_nonneg M.eigenval_nonneg)
    (k_diag_le_tsum_of_eigenfun_bdd M hφ_bdd) htau hf_meas fStar hf_bdd x
  have h3 := abs_krr_split3 k (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau f fStar
    (popKRR M tau fEps) x
  have hE2x := hE2 x; linarith
/-- **Refined Pointwise Error Bound in the Small-Regularization Regime (`n * tau ≤ 1`,
`\eqref{eq:refinederr}`)**: replaces `√(n * tau)` with `1` in Theorem B.1. -/
theorem empiricalKRR_refined_error_bound_of_mul_tau_le_one {Ω X H : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure X} [IsProbabilityMeasure D]
    {k : X → X → ℝ} (hk_id : RKHS.IsScalarIdKernel H k) (M : MercerDecomposition k D)
    (hφ_bdd : ∀ i z, |M.eigenfun i z| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → Ω → X} {ys : Fin n → Ω → ℝ} {f : X → ℝ} {R : ℝ}
    (hNoise : HasOfflineSubgaussianNoise P D xs ys f R) (hf_meas : Measurable f)
    (fStar : H) (hf_bdd : BddAbove (Set.range fun z ↦ |f z - fStar z|))
    {tau delta : ℝ} (htau : 0 < tau) (hntau : (n : ℝ) * tau ≤ 1)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_sample : (n : ℝ) ≥ 64 * effectiveDim M tau *
      Real.log (576 * effectiveDim M tau / delta)) (x : X) :
    let eps := supNorm (fun z ↦ f z - fStar z)
    P.real {ω |
      (2 * R * Real.sqrt (Real.log (6 / delta)) + ‖fStar‖) *
          Real.sqrt (2 * effectiveDim M tau / (n : ℝ)) +
        (lebesgueConst M tau + 1 +
          2 * effectiveDim M tau * (1 + lebesgueConst M tau) *
            (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
              (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n)) * eps <
      |empiricalKRR k (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x - f x|} ≤ delta := by
  intro eps; refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (empiricalKRR_refined_pointwise_error_bound hk_id M hφ_bdd hn hNoise hf_meas fStar hf_bdd
      htau hdelta hn_sample x)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := mul_le_of_le_one_left (norm_nonneg fStar) (Real.sqrt_le_one.mpr hntau)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * R * Real.sqrt (Real.log (6 / delta)) +
    Real.sqrt ((n : ℝ) * tau) * ‖fStar‖ ≤ 2 * R * Real.sqrt (Real.log (6 / delta)) + ‖fStar‖)
    (Real.sqrt_nonneg (2 * effectiveDim M tau / (n : ℝ)))
  dsimp only [eps] at hω; linarith
end RefinedEffectiveDim
/-! ### 5. Counterexamples and Joint Non-Vacuity Witness -/
section CounterexamplesAndWitness
/-- **Counterexample (`main.tex:391–393`)**: `witnessMercer` satisfies `HasPolyEigendecay` for
`s = 1 / 2` while violating `effectiveDim witnessMercer tau ≤ C2 * tau ^ (-2)` for large `tau`. -/
theorem not_hasPolyEffectiveDim_unbounded_tau :
    HasPolyEigendecay witnessMercer (1 / 2) (2 ^ (1 / 2 : ℝ)) ∧
      ¬ ∃ C2 > 0, ∀ tau > 0, effectiveDim witnessMercer tau ≤ C2 * tau ^ (-1 / (1 / 2 : ℝ)) := by
  refine ⟨witnessHasPolyEigendecay (by norm_num), ?_⟩; rintro ⟨C2, hC2, hbound⟩
  set tau := max (1 : ℝ) (5 * C2)
  have htau1 : 1 ≤ tau := le_max_left _ _; have htau5 : 5 * C2 ≤ tau := le_max_right _ _
  have htau : 0 < tau := by linarith
  have h0 : (1 / 2 : ℝ) / (tau + 1 / 2) ≤ effectiveDim witnessMercer tau :=
    (summable_effectiveDim_term witnessMercer htau).le_tsum 0 fun i _ ↦ div_nonneg
      (witnessMercer.eigenval_nonneg i) (add_nonneg htau.le (witnessMercer.eigenval_nonneg i))
  have h_hi := hbound tau htau
  rw [show (-1 : ℝ) / (1 / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
    zpow_two, ← sq, ← div_eq_mul_inv] at h_hi
  have h1 : 1 / (4 * tau) ≤ (1 / 2 : ℝ) / (tau + 1 / 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have h_lt : C2 / tau ^ 2 < 1 / (4 * tau) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  linarith
private def wBase : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
private instance instWBase : IsProbabilityMeasure wBase := ⟨by
  rw [wBase, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]; norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma contProj : Continuous projToUnitCube := Continuous.subtype_mk
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_projIcc)) _
private lemma projVal {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (projToUnitCube t).1 0 = t := by
  change (EuclideanSpace.equiv (Fin 1) ℝ).symm
    (fun _ ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).1) 0 = t
  simp [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ht]
private lemma mapProj {ι : Type*} [Fintype ι] (i : ι) :
    Measure.map (fun ω : ι → ℝ ↦ projToUnitCube (ω i)) (Measure.pi fun _ ↦ wBase) =
      witnessMeasure := by
  change Measure.map (projToUnitCube ∘ Function.eval i) (Measure.pi fun _ ↦ wBase) = _
  rw [← Measure.map_map contProj.measurable (measurable_pi_apply i),
    (measurePreserving_eval (fun _ : ι ↦ wBase) i).map_eq]; rfl
private instance instWKernelOp :
    Fact (TauCeti.positiveDefiniteKernelOperator witnessKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
    (TauCeti.posSemidef_of_inner_eq (inner_rkhsVec_eq_kernel witnessMercer))⟩
private abbrev WitnessRKHS : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator witnessKernel)
private lemma isIdWitness : RKHS.IsScalarIdKernel WitnessRKHS witnessKernel := by
  rw [RKHS.isScalarIdKernel_iff]; intro x y; refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]; simp
private lemma measCoord0 : Measurable (fun z : unitCube 1 ↦ z.1 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp continuous_subtype_val.measurable
private lemma witnessLeb_le {tau : ℝ} (htau : 0 < tau) : lebesgueConst witnessMercer tau ≤ 2 := by
  have := isProbabilityMeasure_witnessMeasure; have : Nonempty (unitCube 1) := ⟨projToUnitCube 0⟩
  rw [lebesgueConst_def]; refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨g, hg_m, hg_bdd, hg_ne⟩, rfl⟩
  set E := supNorm g; have hE : 0 < E := lt_of_le_of_ne (supNorm_nonneg g) (Ne.symm hg_ne)
  obtain ⟨hc_s, hc_t⟩ := besselBdd witnessMercer hg_m (abs_le_supNorm hg_bdd)
  set c : ℕ → ℝ := fun i ↦ ∫ z, witnessEigenfun i z * g z ∂witnessMeasure
  have hc2 : c 0 ^ 2 + c 1 ^ 2 ≤ E ^ 2 := by
    have hle := hc_s.sum_le_tsum (Finset.range 2) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle; exact hle.trans hc_t
  refine (div_le_iff₀ hE).mpr (supNorm_le fun x ↦ ?_)
  have hpop : popKRR witnessMercer tau g x = ((1 / 2 : ℝ) * c 0 / (tau + 1 / 2)) *
      witnessEigenfun 0 x + ((1 / 2 : ℝ) * c 1 / (tau + 1 / 2)) * witnessEigenfun 1 x := by
    rw [popKRR_def, tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
      rcases i with _ | _ | i <;> [exact absurd (Finset.mem_range.mpr (by omega)) hi;
        exact absurd (Finset.mem_range.mpr (by omega)) hi;
        rw [show witnessMercer.eigenval (i + 2) = 0 from rfl, zero_mul, zero_div, zero_mul]],
      Finset.sum_range_succ, Finset.sum_range_one]; rfl
  have ha (r : ℝ) : ((1 / 2 : ℝ) * r / (tau + 1 / 2)) ^ 2 ≤ r ^ 2 := by
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg r) htau.le, mul_nonneg (sq_nonneg r) (sq_nonneg tau)]
  have hφ_sq : witnessEigenfun 0 x ^ 2 + witnessEigenfun 1 x ^ 2 = 2 := by
    have hφ : ∀ i z, witnessEigenfun i z = Real.sqrt 2 * Real.cos
        (((i / 2 + 1 : ℕ) : ℝ) * Real.pi * z.1 0 - ((i % 2 : ℕ) : ℝ) * (Real.pi / 2)) :=
      fun _ _ ↦ rfl
    have h0 : witnessEigenfun 0 x = Real.sqrt 2 * Real.cos (Real.pi * x.1 0) := by rw [hφ]; norm_num
    have h1 : witnessEigenfun 1 x = Real.sqrt 2 * Real.sin (Real.pi * x.1 0) := by
      rw [hφ]; norm_num; rw [Real.cos_sub_pi_div_two]
    rw [h0, h1, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one]
  have hcs : (((1 / 2 : ℝ) * c 0 / (tau + 1 / 2)) * witnessEigenfun 0 x +
      ((1 / 2 : ℝ) * c 1 / (tau + 1 / 2)) * witnessEigenfun 1 x) ^ 2 ≤ (2 * E) ^ 2 := by
    nlinarith [sq_nonneg (((1 / 2 : ℝ) * c 0 / (tau + 1 / 2)) * witnessEigenfun 1 x -
      ((1 / 2 : ℝ) * c 1 / (tau + 1 / 2)) * witnessEigenfun 0 x), ha (c 0), ha (c 1)]
  rw [hpop]; exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity))
/-- **Counterexample (`main.tex:361–367`)**: on `witnessKernel`, `witnessMeasure`, `n = 2`,
`R = 0`, the paper's un-`tau`-scaled drift `o_n` fails with probability `> delta`. -/
theorem not_fundleb_unscaled_tau :
    have := isProbabilityMeasure_witnessMeasure
    ∃ (Ω H : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (unitCube 1) ℝ)
      (xs : Fin 2 → Ω → unitCube 1) (ys : Fin 2 → Ω → ℝ) (f : unitCube 1 → ℝ)
      (fStar : H) (tau delta : ℝ) (x0 : unitCube 1),
      RKHS.IsScalarIdKernel H witnessKernel ∧
      HasOfflineSubgaussianNoise P witnessMeasure xs ys f 0 ∧
      Measurable f ∧ BddAbove (Set.range fun z ↦ |f z - fStar z|) ∧
      0 < tau ∧ delta ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let eps := supNorm (fun z ↦ f z - fStar z)
       let o_n := 4 * (1 : ℝ) ^ 2 / (3 * (2 : ℝ)) * Real.log (2 / delta) +
         (1 : ℝ) ^ 2 * (1 + Real.sqrt (Real.log (2 / delta))) / Real.sqrt (2 : ℝ)
       delta < P.real {ω |
         2 * (0 : ℝ) * posteriorStd witnessKernel (fun t ↦ xs t ω) tau x0 *
             Real.sqrt (Real.log (4 / delta)) / Real.sqrt ((2 : ℝ) * tau) +
           posteriorStd witnessKernel (fun t ↦ xs t ω) tau x0 * ‖fStar‖ +
           (lebesgueConst witnessMercer tau + 1 + o_n) * eps <
         |empiricalKRR witnessKernel (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x0 - f x0|}) := by
  have := isProbabilityMeasure_witnessMeasure; classical
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ wBase
  let xs : Fin 2 → (Fin 2 → ℝ) → unitCube 1 := fun t ω ↦ projToUnitCube (ω t)
  let f : unitCube 1 → ℝ := fun z ↦ if (0 : ℝ) ≤ z.1 0 then 1 else -1
  let ys : Fin 2 → (Fin 2 → ℝ) → ℝ := fun t ω ↦ f (xs t ω)
  let tau : ℝ := 1 / 1000000; let delta : ℝ := 1 / 8000000; let x0 := projToUnitCube (1 / 2)
  have htau : 0 < tau := by norm_num [tau]
  have hf_m : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const measCoord0) measurable_const measurable_const
  have hf_bdd : BddAbove (Set.range fun z ↦ |f z - (0 : WitnessRKHS) z|) := ⟨1,
    Set.forall_mem_range.mpr fun z ↦ by
      rw [RKHS.coe_zero, Pi.zero_apply, sub_zero]; dsimp [f]; split_ifs <;> norm_num⟩
  refine ⟨Fin 2 → ℝ, WitnessRKHS, inferInstance, inferInstance, P, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, xs, ys, f, 0, tau, delta, x0, isIdWitness,
    hasOfflineSubgaussianNoise_noiseless (iIndepFun_pi fun _ ↦ contProj.measurable.aemeasurable)
      (fun t ↦ contProj.measurable.comp (measurable_pi_apply t)) mapProj hf_m,
    hf_m, hf_bdd, htau, ⟨by norm_num [delta], by norm_num [delta]⟩, ?_⟩
  intro eps o_n; have : Nonempty (unitCube 1) := ⟨x0⟩
  have hleb := witnessLeb_le htau
  have heps : eps ≤ 1 := supNorm_le fun z ↦ by
    rw [RKHS.coe_zero, Pi.zero_apply, sub_zero]; dsimp [f]; split_ifs <;> norm_num
  have hlog2 : Real.log 2 ≤ 3 / 4 := by
    have h_exp : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 3 := by
      have h1 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one,
        div_one] at h1
      norm_num at h1
      have h3 : (8 / 3 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    have h_pow : (4 : ℝ) * Real.log 2 ≤ 3 := by
      have h2 := (Real.log_le_log (by positivity) h_exp).trans (Real.log_exp 3).le
      rw [Real.log_pow] at h2; simpa using h2
    linarith
  have hlog : Real.log (2 / delta) ≤ 18 :=
    (Real.log_le_log (by norm_num [delta]) (by norm_num [delta] : (2 : ℝ) / delta ≤ 2 ^ 24)).trans
      (by rw [Real.log_pow]; push_cast; linarith)
  have hsq1 : Real.sqrt (Real.log (2 / delta)) ≤ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hdiv : (1 : ℝ) ^ 2 * (1 + Real.sqrt (Real.log (2 / delta))) / Real.sqrt 2 ≤ 6 :=
    div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num)
      (by have := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2); nlinarith)
  have hon : o_n ≤ 18 := by dsimp [o_n]; linarith
  have hrhs_le : (lebesgueConst witnessMercer tau + 1 + o_n) * eps ≤ 21 :=
    (mul_le_mul_of_nonneg_right (by linarith) (supNorm_nonneg _)).trans
      (mul_le_of_le_one_right (by norm_num) heps)
  let I0 := Set.Ioo (1 / 1000 : ℝ) (1 / 500); let I1 := Set.Ioo (-1 / 500 : ℝ) (-1 / 1000)
  have hIoo {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hl : b - a = (1000 : ℝ)⁻¹) :
      wBase (Set.Ioo a b) = (2000 : ℝ≥0∞)⁻¹ := by
    rw [wBase, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
      Real.volume_Ioo, hl, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hPE : delta < P.real (Set.univ.pi ![I0, I1]) := by
    have hE_eq : P (Set.univ.pi ![I0, I1]) = 1 / 4000000 := by
      rw [Measure.pi_pi, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [I0, I1]; rw [hIoo (by norm_num) (by norm_num) (by norm_num),
        hIoo (by norm_num) (by norm_num) (by norm_num),
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    rw [Measure.real, hE_eq]; norm_num [delta]
  refine hPE.trans_le (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq, norm_zero, mul_zero, zero_mul, zero_div, add_zero, zero_add]
  have hω0 := hω 0 trivial; have hω1 := hω 1 trivial
  have hx0_v : x0.1 0 = 1 / 2 := projVal (by norm_num)
  have hxs0_v : (xs 0 ω).1 0 = ω 0 := projVal ⟨by linarith [hω0.1], by linarith [hω0.2]⟩
  have hxs1_v : (xs 1 ω).1 0 = ω 1 := projVal ⟨by linarith [hω1.1], by linarith [hω1.2]⟩
  have hy_v : (fun t ↦ ys t ω) = ![1, -1] := by
    ext t; fin_cases t <;> simp [ys, f, hxs0_v, hxs1_v, le_of_lt (by linarith [hω0.1] :
      (0 : ℝ) < ω 0), not_le.mpr (by linarith [hω1.2] : ω 1 < 0)]
  have hfx0 : f x0 = 1 := by simp [f, hx0_v]
  have hk_def : ∀ a b : unitCube 1, witnessKernel a b = Real.cos (Real.pi * (a.1 0 - b.1 0)) :=
    fun _ _ ↦ rfl
  set d := 1 + 2 * tau - Real.cos (Real.pi * (ω 0 - ω 1))
  have hd_pos : 0 < d := by linarith [Real.cos_le_one (Real.pi * (ω 0 - ω 1)), htau]
  set A := kernelGramMatrix witnessKernel (fun t ↦ xs t ω) +
    ((2 : ℝ) * tau) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_eig : A *ᵥ (d⁻¹ • ![(1 : ℝ), -1]) = ![1, -1] := by
    dsimp only [A]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        kernelGramMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, hk_def, hxs0_v, hxs1_v, sub_self, mul_zero, Real.cos_zero,
        show ω 1 - ω 0 = -(ω 0 - ω 1) by ring, mul_neg, Real.cos_neg]
      first | exact (by dsimp [d]; ring : _ = d * d⁻¹).trans (mul_inv_cancel₀ hd_pos.ne')
            | exact (by dsimp [d]; ring : _ = -(d * d⁻¹)).trans (by rw [mul_inv_cancel₀ hd_pos.ne'])
  have hA_inv : A⁻¹ *ᵥ ![1, -1] = d⁻¹ • ![1, -1] := by
    have hA_u := isUnit_kernelGramMatrix_add_smul witnessKernel (fun t ↦ xs t ω)
      (witnessKernel_isStationaryBounded.1 2 _) (by linarith : 0 < (2 : ℝ) * tau)
    nth_rw 1 [← hA_eig]; rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_u), Matrix.one_mulVec]
  have hkrr_eq : empiricalKRR witnessKernel (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x0 =
      (Real.sin (Real.pi * ω 0) - Real.sin (Real.pi * ω 1)) / d := by
    rw [hy_v, empiricalKRR_apply]; simp only [Nat.cast_ofNat]
    change kernelEvalVec witnessKernel (fun t ↦ xs t ω) x0 ⬝ᵥ (A⁻¹ *ᵥ ![1, -1]) = _
    rw [hA_inv]; simp only [dotProduct, Fin.sum_univ_two, kernelEvalVec_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hk_def, hxs0_v, hxs1_v, hx0_v,
      show Real.pi * (ω 0 - 1 / 2) = Real.pi * ω 0 - Real.pi / 2 by ring,
      show Real.pi * (ω 1 - 1 / 2) = Real.pi * ω 1 - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]; ring
  have hpi := Real.pi_pos
  have hsin_gt {t : ℝ} (ht : t ∈ I0) : 1 / 500 < Real.sin (Real.pi * t) := by
    have hle := Real.mul_le_sin (by nlinarith [ht.1])
      (by nlinarith [ht.2, Real.pi_gt_three, Real.pi_lt_four] : Real.pi * t ≤ Real.pi / 2)
    rw [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp [hpi.ne']] at hle; linarith [ht.1]
  have hsin0 := hsin_gt hω0
  have hsin1 : 1 / 500 < -Real.sin (Real.pi * ω 1) := by
    simpa [mul_neg, Real.sin_neg] using
      hsin_gt (t := -ω 1) ⟨by linarith [hω1.2], by linarith [hω1.1]⟩
  have hd_lt : d < 1 / 7000 := by
    set θ := Real.pi * (ω 0 - ω 1)
    have hθ_pos : 0 < θ := mul_pos hpi (by linarith [hω0.1, hω1.2])
    have hθ_lt : θ < 2 / 125 := by nlinarith [hω0.2, hω1.1, Real.pi_lt_four]
    have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      have h1 := Real.cos_sq_add_sin_sq (θ / 2); have h2 := Real.cos_add (θ / 2) (θ / 2)
      rw [show θ / 2 + θ / 2 = θ by ring, ← sq, ← sq] at h2
      have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      linarith
    have hθ2 : θ ^ 2 / 2 < 2 / 15625 := by nlinarith
    have htau_v : (tau : ℝ) = 1 / 1000000 := rfl; dsimp [d]; linarith
  have hkrr_gt : 28 < empiricalKRR witnessKernel (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x0 := by
    rw [hkrr_eq, lt_div_iff₀ hd_pos]; nlinarith
  linarith [lt_of_lt_of_le (by linarith [hfx0] : 27 < empiricalKRR witnessKernel
    (fun t ↦ xs t ω) (fun t ↦ ys t ω) tau x0 - f x0) (le_abs_self _)]
/-- **Joint Non-Vacuity Witness for Theorem 3.1 (`empiricalKRR_pointwise_error_bound`)**:
instantiates all hypotheses simultaneously with `R = 1 > 0`, `‖fStar‖ > 0`, and `eps > 0`. -/
theorem exists_witness_empiricalKRR_pointwise_error_bound :
    have := isProbabilityMeasure_witnessMeasure
    ∃ (Ω H : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (unitCube 1) ℝ)
      (xs : Fin 2 → Ω → unitCube 1) (ys : Fin 2 → Ω → ℝ) (f : unitCube 1 → ℝ)
      (R : ℝ) (fStar : H),
      RKHS.IsScalarIdKernel H witnessKernel ∧
      HasOfflineSubgaussianNoise P witnessMeasure xs ys f R ∧
      Measurable f ∧ BddAbove (Set.range fun z ↦ |f z - fStar z|) ∧
      0 < R ∧ 0 < ‖fStar‖ ∧ 0 < supNorm (fun z ↦ f z - fStar z) ∧
      ∀ {tau delta : ℝ}, 0 < tau → delta ∈ Set.Ioo (0 : ℝ) 1 → ∀ x : unitCube 1,
        let eps := supNorm (fun z ↦ f z - fStar z)
        P.real {ω |
          2 * R * posteriorStd witnessKernel (fun t ↦ xs t ω) tau x *
              Real.sqrt (Real.log (4 / delta)) / Real.sqrt ((2 : ℝ) * tau) +
            posteriorStd witnessKernel (fun t ↦ xs t ω) tau x * ‖fStar‖ +
            (lebesgueConst witnessMercer tau + 1 +
              (1 / tau) * (1 + lebesgueConst witnessMercer tau) *
                (4 / (3 * (2 : ℝ)) * Real.log (2 / delta) +
                  (1 + Real.sqrt (2 * Real.log (2 / delta))) / Real.sqrt (2 : ℝ))) * eps <
          |empiricalKRR witnessKernel (fun t ↦ xs t ω)
            (fun t ↦ ys t ω) tau x - f x|} ≤ delta := by
  have := isProbabilityMeasure_witnessMeasure
  let Ω := (Fin 2 ⊕ Fin 2) → ℝ; let P : Measure Ω := Measure.pi fun _ ↦ wBase
  let xs : Fin 2 → Ω → unitCube 1 := fun t ω ↦ projToUnitCube (ω (Sum.inl t))
  let ξ : Fin 2 → Ω → ℝ := fun t ω ↦ ω (Sum.inr t)
  let fStar : WitnessRKHS := RKHS.kerFun WitnessRKHS (projToUnitCube 0) 1
  let f : unitCube 1 → ℝ := fun z ↦ fStar z + (1 / 2 : ℝ) * z.1 0
  let ys : Fin 2 → Ω → ℝ := fun t ω ↦ f (xs t ω) + ξ t ω
  have hf_m : Measurable f := (measurable_rkhs_apply isIdWitness
    witnessMercer.measurable_uncurry_kernel fStar).add (measurable_const.mul measCoord0)
  have hxs_m (t : Fin 2) : Measurable (xs t) :=
    contProj.measurable.comp (measurable_pi_apply (Sum.inl t))
  have hξ_m (t : Fin 2) : Measurable (ξ t) := measurable_pi_apply (Sum.inr t)
  have h_joint : iIndep (Sum.elim (fun s : Fin 2 ↦ MeasurableSpace.comap (xs s) inferInstance)
      (fun s : Fin 2 ↦ MeasurableSpace.comap (ξ s) inferInstance)) P := by
    refine iIndep_of_iIndep_of_le (iIndepFun_pi fun (_ : Fin 2 ⊕ Fin 2) ↦ aemeasurable_id)
      fun | .inl s => ?_ | .inr s => le_rfl
    change MeasurableSpace.comap (projToUnitCube ∘ _) _ ≤ _; rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono contProj.measurable.comap_le
  have hξ_subG (t : Fin 2) : HasSubgaussianMGF (ξ t) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P := by
    have hmap := (measurePreserving_eval (fun _ : Fin 2 ⊕ Fin 2 ↦ wBase) (Sum.inr t)).map_eq
    have hm1 : ∀ᵐ x ∂wBase, x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff, wBase, smul_apply, smul_eq_mul, ae_iff.mp (ae_restrict_mem measurableSet_Icc),
        mul_zero]
    have hmem : ∀ᵐ ω ∂P, ξ t ω ∈ Set.Icc (-1 : ℝ) 1 :=
      (ae_map_iff (hξ_m t).aemeasurable measurableSet_Icc).mp (hmap.symm ▸ hm1)
    have hint : ∫ ω, ξ t ω ∂P = 0 := by
      have hi1 : ∫ x, x ∂wBase = 0 := by
        rw [wBase, integral_smul_measure, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]; norm_num
      have hi2 := integral_map (hξ_m t).aemeasurable
        (aestronglyMeasurable_id (μ := Measure.map (ξ t) P))
      change ∫ x, x ∂Measure.map (Function.eval (Sum.inr t)) P = ∫ ω, ξ t ω ∂P at hi2
      rw [← hi2, hmap, hi1]
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hξ_m t).aemeasurable hmem hint
    rwa [show ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ from by
      ext; change ((‖(1 : ℝ) - (-1)‖ / 2) ^ 2 : ℝ) = (1 : ℝ) ^ 2; rw [Real.norm_eq_abs]; norm_num]
      at hsg
  have hNoise := hasOfflineSubgaussianNoise_add_indep hxs_m
    (fun t ↦ mapProj (Sum.inl t)) hξ_m hf_m zero_le_one h_joint hξ_subG
  have hf_bdd : BddAbove (Set.range fun z ↦ |f z - fStar z|) := ⟨1 / 2, Set.forall_mem_range.mpr
    fun z ↦ by have hz := abs_le.mpr (z.2 0); dsimp [f]; rw [add_sub_cancel_left, abs_mul,
      abs_of_nonneg (by norm_num)]; linarith⟩
  have hfStar_pos : 0 < ‖fStar‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hk0 : witnessKernel (projToUnitCube 0) (projToUnitCube 0) = 1 := by
      change Real.cos (Real.pi * ((projToUnitCube 0).1 0 - (projToUnitCube 0).1 0)) = 1; simp
    have hval : fStar (projToUnitCube 0) = 1 := by
      rw [RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff WitnessRKHS witnessKernel).mp isIdWitness,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hk0]; norm_num
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval; norm_num at hval
  have heps_pos : 0 < supNorm (fun z ↦ f z - fStar z) := by
    have hle := abs_le_supNorm hf_bdd (projToUnitCube 1)
    have hval : |f (projToUnitCube 1) - fStar (projToUnitCube 1)| = 1 / 2 := by
      dsimp [f]; rw [add_sub_cancel_left, projVal (by norm_num)]; norm_num
    linarith
  exact ⟨Ω, WitnessRKHS, inferInstance, inferInstance, P, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, xs, ys, f, 1, fStar, isIdWitness, hNoise, hf_m,
    hf_bdd, zero_lt_one, hfStar_pos, heps_pos, fun htau hdelta x ↦
      empiricalKRR_pointwise_error_bound isIdWitness witnessMercer zero_le_one
        (fun z ↦ witnessKernel_isStationaryBounded.diag_le z) (by omega) hNoise hf_m fStar hf_bdd
        htau hdelta x⟩
end CounterexamplesAndWitness
end Papers.arxiv_2605_05967
end

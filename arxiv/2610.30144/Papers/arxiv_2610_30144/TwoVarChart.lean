module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.FiniteSampleCalibration

/-!
# Two-Variable Potential Chart, Metric Continuity, and Simplex Retraction

Formalizes the local regularity ingredients of the asymptotic calibration proof in
`arXiv:2610.30144` (`appendix.tex:393-400`):

1. Smooth two-variable local inverse chart $(r, q) \mapsto U(r, q)$ solving
   $\nabla A_{\gamma, r}(U(r, q)) = q$ near $(p^\star, p^\star)$.
2. Continuity of $r \mapsto M_{\gamma, r}(\nu_{\gamma, r})$ and
   $r \mapsto H_{\gamma, r}(\nu_{\gamma, r})$ within $\Delta_m$ at $p^\star \in \Delta_m^\circ$.
3. Global continuous retraction onto $\Delta_m(\epsilon / m)$ fixing $\Delta_m(\epsilon)$.

## Main declarations

* `Papers.arxiv_2610_30144.exists_twoVarPotentialChart`: smooth local inverse chart
  $(r, q) \mapsto U(r, q)$ near $(p^\star, p^\star)$.
* `Papers.arxiv_2610_30144.continuousWithinAt_localCovarianceM_self` and
  `Papers.arxiv_2610_30144.continuousWithinAt_localMetricH_self`: continuity of
  $M_{\gamma, r}$ and $H_{\gamma, r}$ at $p^\star \in \Delta_m^\circ$ (`appendix.tex:400`).
* `Papers.arxiv_2610_30144.retractToInteriorSimplex`: global continuous simplex retraction.

## Source correspondence

* `appendix.tex` (`appendix.tex:393-400`).

## Formalization Notes

None.
-/

public section

open Finset Real Filter
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section TwoVarChart

variable {m : ℕ}

lemma condSoftmax_add_const (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (u : Fin m → ℝ) (c : ℝ) (j i : Fin m) :
    condSoftmax C γ (fun k ↦ u k + c) j i = condSoftmax C γ u j i := by
  simp only [condSoftmax_def]
  have hterm (k : Fin m) :
      Real.exp ((u k + c - C k i) / γ) = Real.exp (c / γ) * Real.exp ((u k - C k i) / γ) := by
    rw [← Real.exp_add]; congr 1; field_simp [hγ.ne']; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

private lemma continuous_condSoftmax (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (j i : Fin m) :
    Continuous (fun u : Fin m → ℝ ↦ condSoftmax C γ u j i) := by
  have hcoord : Continuous (fun u : Fin m → ℝ ↦ u j) :=
    (continuous_pi_iff.1 continuous_id) j
  have hnum : Continuous (fun u : Fin m → ℝ ↦ Real.exp ((u j - C j i) / γ)) :=
    Real.continuous_exp.comp ((hcoord.sub continuous_const).div_const γ)
  have hden : Continuous (fun u : Fin m → ℝ ↦ ∑ k, Real.exp ((u k - C k i) / γ)) := by
    fun_prop
  have hne : ∀ u : Fin m → ℝ, ∑ k, Real.exp ((u k - C k i) / γ) ≠ 0 := fun u ↦
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'
  exact (hnum.div hden hne).congr fun u ↦ (condSoftmax_def C γ u j i).symm

lemma continuous_hessianLogPartitionA (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ hessianLogPartitionA C γ x.1 x.2) := by
  have hmat : Continuous (Matrix.of : (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) :=
    continuous_id
  have hentry (j k : Fin m) : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
      hessianLogPartitionA C γ x.1 x.2 j k) := by
    simp only [hessianLogPartitionA_apply]
    have hterm (i : Fin m) : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
        x.1 i * ((if j = k then condSoftmax C γ x.2 j i else 0) -
          condSoftmax C γ x.2 j i * condSoftmax C γ x.2 k i)) := by
      have hcoord : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ x.1 i) :=
        ((continuous_pi_iff.1 continuous_id) i).comp continuous_fst
      refine hcoord.mul ?_
      have h1 : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
          if j = k then condSoftmax C γ x.2 j i else 0) := by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]; exact (continuous_condSoftmax C γ k i).comp continuous_snd
        · simp only [hjk, ↓reduceIte]; exact continuous_const
      exact h1.sub (((continuous_condSoftmax C γ j i).comp continuous_snd).mul
        ((continuous_condSoftmax C γ k i).comp continuous_snd))
    fun_prop
  have heq : (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ hessianLogPartitionA C γ x.1 x.2) =
      fun x ↦ Matrix.of (fun j k ↦ hessianLogPartitionA C γ x.1 x.2 j k) := by
    ext x j k; rfl
  rw [heq]
  exact hmat.comp (continuous_pi fun j ↦ continuous_pi fun k ↦ hentry j k)

lemma hasStrictFDerivAt_gradLogPartitionA_prod (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (p₀ u₀ : Fin m → ℝ) :
    ∃ D_r : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
      (∀ δr j, D_r δr j = ∑ i, δr i * condSoftmax C γ u₀ j i) ∧
      ∃ D_u : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
        (∀ δu j, D_u δu j = (hessianLogPartitionA C γ p₀ u₀).mulVec δu j) ∧
        HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradLogPartitionA C γ x.1 x.2)
          (D_r.comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ)) +
           D_u.comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))) (p₀, u₀) := by
  let proj (k : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k
  let fstL := ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ)
  have hsoft (j i : Fin m) :
      HasStrictFDerivAt (fun u : Fin m → ℝ ↦ condSoftmax C γ u j i)
        (∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u₀ j i else 0) -
          condSoftmax C γ u₀ j i * condSoftmax C γ u₀ k i)) • proj k) u₀ := by
    have hexp (k : Fin m) :
        HasStrictFDerivAt (fun u : Fin m → ℝ ↦ Real.exp ((u k - C k i) / γ))
          (Real.exp ((u₀ k - C k i) / γ) • (γ⁻¹ • proj k)) u₀ := by
      have hlin : HasStrictFDerivAt (fun u : Fin m → ℝ ↦ (u k - C k i) / γ)
          (γ⁻¹ • proj k) u₀ :=
        (((proj k).hasStrictFDerivAt.sub_const (C k i)).const_mul γ⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ (div_eq_inv_mul _ _).symm)
      exact (Real.hasStrictDerivAt_exp ((u₀ k - C k i) / γ)).comp_hasStrictFDerivAt u₀ hlin
    have hden : HasStrictFDerivAt (fun u : Fin m → ℝ ↦ ∑ k, Real.exp ((u k - C k i) / γ))
        (∑ k, Real.exp ((u₀ k - C k i) / γ) • (γ⁻¹ • proj k)) u₀ :=
      HasStrictFDerivAt.fun_sum fun k _ ↦ hexp k
    set D : ℝ := ∑ k, Real.exp ((u₀ k - C k i) / γ)
    have hD_pos : 0 < D := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    have hinv := (hasStrictDerivAt_inv hD_pos.ne').comp_hasStrictFDerivAt u₀ hden
    refine (((hexp j).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        simp [condSoftmax_def, div_eq_mul_inv])).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, proj,
      smul_eq_mul, condSoftmax_def, Finset.mul_sum, Function.comp_apply]
    have hdiag : (∑ k, γ⁻¹ * (if j = k then Real.exp ((u₀ j - C j i) / γ) / D else 0) * v k) =
        γ⁻¹ * (Real.exp ((u₀ j - C j i) / γ) / D) * v j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]; simp
    simp only [D, sub_mul, mul_sub, Finset.sum_sub_distrib] at hdiag ⊢
    rw [hdiag, add_comm, sub_eq_add_neg]
    congr 1
    · field_simp [hD_pos.ne']
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hD_pos.ne']
  let D_r : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ∑ i, condSoftmax C γ u₀ j i • proj i
  let D_u : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ∑ i, p₀ i •
      ∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u₀ j i else 0) -
        condSoftmax C γ u₀ j i * condSoftmax C γ u₀ k i)) • proj k
  refine ⟨D_r, fun δr j ↦ ?_, D_u, fun δu j ↦ ?_, ?_⟩
  · simp only [D_r, ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, proj, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [D_u, ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, proj,
      Matrix.mulVec, dotProduct, hessianLogPartitionA_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm (j i : Fin m) :
      HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ x.1 i * condSoftmax C γ x.2 j i)
        ((condSoftmax C γ u₀ j i • proj i).comp fstL +
         (p₀ i • ∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u₀ j i else 0) -
           condSoftmax C γ u₀ j i * condSoftmax C γ u₀ k i)) • proj k).comp sndL) (p₀, u₀) := by
    have h1 : HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ x.1 i)
        ((proj i).comp fstL) (p₀, u₀) :=
      (proj i).hasStrictFDerivAt.comp (p₀, u₀) fstL.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ condSoftmax C γ x.2 j i)
        ((∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u₀ j i else 0) -
          condSoftmax C γ u₀ j i * condSoftmax C γ u₀ k i)) • proj k).comp sndL) (p₀, u₀) :=
      (hsoft j i).comp (p₀, u₀) sndL.hasStrictFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨δr, δu⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fstL, sndL, smul_eq_mul]
    exact add_comm _ _
  have hpi : HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
      fun j ↦ ∑ i, x.1 i * condSoftmax C γ x.2 j i)
      (ContinuousLinearMap.pi fun j ↦ ∑ i,
        ((condSoftmax C γ u₀ j i • proj i).comp fstL +
         (p₀ i • ∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u₀ j i else 0) -
           condSoftmax C γ u₀ j i * condSoftmax C γ u₀ k i)) • proj k).comp sndL)) (p₀, u₀) :=
    hasStrictFDerivAt_pi.2 fun j ↦ HasStrictFDerivAt.fun_sum fun i _ ↦ hterm j i
  have heq_grad : (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradLogPartitionA C γ x.1 x.2) =
      fun x j ↦ ∑ i, x.1 i * condSoftmax C γ x.2 j i := by
    ext x j; simp [gradLogPartitionA_def]
  rw [heq_grad]
  refine hpi.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δr, δu⟩ ↦ funext fun j ↦ ?_
  simp only [D_r, D_u, fstL, sndL, Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply, sum_apply, Finset.sum_add_distrib]

/-- Smooth two-variable local inverse chart $(r, q) \mapsto U(r, q)$ solving
$\nabla A_{\gamma, r}(U(r, q)) = q$ near $(p^\star, p^\star)$ (`appendix.tex:393-395`). -/
lemma exists_twoVarPotentialChart {p_star : Fin m → ℝ} (hp : p_star ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (U : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
      (dU : (Fin m → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)),
      U p_star p_star = semiDualPotential C γ p_star p_star ∧
      (∀ᶠ x in 𝓝 (p_star, p_star),
        (∑ j, x.1 j = 1) → (∑ j, x.2 j = 1) → gradLogPartitionA C γ x.1 (U x.1 x.2) = x.2) ∧
      HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ U x.1 x.2) dU (p_star, p_star) ∧
      (∀ {v : Fin m → ℝ}, v ∈ tangentSpace m →
        dU (0, v) = (localMetricH C γ p_star (semiDualPotential C γ p_star p_star)).mulVec v) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  set u_star := semiDualPotential C γ p_star p_star
  let meanCLM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ((∑ j, v j) / (m : ℝ)) • onesVec m
        map_add' := fun x y ↦ by ext j; simp [Finset.sum_add_distrib, add_div]
        map_smul' := fun (a : ℝ) x ↦ by ext j; simp [← Finset.mul_sum, mul_div_assoc] }
  have hmean_sum (v : Fin m → ℝ) : ∑ j, meanCLM v j = ∑ j, v j := by
    simp only [meanCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hmean_tang {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : meanCLM v = 0 := by
    ext j; simp [meanCLM, mem_tangentSpace_iff.1 hv]
  have hmean_one : meanCLM (onesVec m) = onesVec m := by
    ext j
    simp only [meanCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  obtain ⟨D_r, _, D_u, hDu_apply, hgrad_strict⟩ :=
    hasStrictFDerivAt_gradLogPartitionA_prod C hγ p_star u_star
  let H_CLM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (localMetricH C γ p_star u_star).mulVec v
        map_add' := fun v w ↦ Matrix.mulVec_add _ v w
        map_smul' := fun (a : ℝ) v ↦ Matrix.mulVec_smul _ a v }
  let L_fwd : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := D_u + meanCLM
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := H_CLM + meanCLM
  have hDu_eq_hess (w : Fin m → ℝ) :
      D_u w = (γ⁻¹ • localCovarianceM C γ p_star u_star).mulVec w := by
    ext j; rw [hDu_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, localCovarianceM_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  have hDu_H {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : D_u (H_CLM v) = v := by
    rw [hDu_eq_hess]
    exact inv_smul_localCovarianceM_mulVec_localMetricH C hγ hp u_star hv
  have hH_Du {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : H_CLM (D_u v) = v := by
    change (localMetricH C γ p_star u_star).mulVec (D_u v) = v
    rw [hDu_eq_hess]
    exact localMetricH_mulVec_inv_smul_localCovarianceM C hγ hp u_star hv
  have hDu_ones : D_u (onesVec m) = 0 := by
    rw [hDu_eq_hess, Matrix.smul_mulVec, localCovarianceM_mulVec_onesVec, smul_zero]
  have hH_ones : H_CLM (onesVec m) = 0 := localMetricH_mulVec_onesVec C hγ hp u_star
  have h_right : Function.RightInverse L_inv L_fwd := fun w ↦ by
    let c : ℝ := (∑ j, w j) / (m : ℝ)
    let w₀ : Fin m → ℝ := fun j ↦ w j - c
    have hw₀ : w₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace w
    have hw_eq : w = w₀ + c • onesVec m := by ext j; simp [w₀]
    have hmean_H : meanCLM (H_CLM w₀) = 0 :=
      hmean_tang (localMetricH_mulVec_mem_tangentSpace C hγ hp u_star w₀)
    have h1 : L_inv w = H_CLM w₀ + c • onesVec m := by
      rw [hw_eq]; simp [L_inv, map_add, map_smul, hH_ones, hmean_tang hw₀, hmean_one]
    rw [h1]
    simp only [L_fwd, add_apply, map_add, map_smul, hDu_H hw₀, hDu_ones,
      hmean_H, hmean_one, add_zero, zero_add]
    exact hw_eq.symm
  have h_left : Function.LeftInverse L_inv L_fwd := fun v ↦ by
    let c : ℝ := (∑ j, v j) / (m : ℝ)
    let v₀ : Fin m → ℝ := fun j ↦ v j - c
    have hv₀ : v₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace v
    have hv_eq : v = v₀ + c • onesVec m := by ext j; simp [v₀]
    have hDu_mem : D_u v₀ ∈ tangentSpace m := by
      rw [hDu_eq_hess, Matrix.smul_mulVec]
      exact (tangentSpace m).smul_mem γ⁻¹
        (localCovarianceM_mulVec_mem_tangentSpace C γ p_star u_star v₀)
    have h1 : L_fwd v = D_u v₀ + c • onesVec m := by
      rw [hv_eq]; simp [L_fwd, map_add, map_smul, hDu_ones, hmean_tang hv₀, hmean_one]
    rw [h1]
    simp only [L_inv, add_apply, map_add, map_smul, hH_Du hv₀, hH_ones,
      hmean_tang hDu_mem, hmean_one, add_zero, zero_add]
    exact hv_eq.symm
  let fstL := ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ)
  let E_fwd : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)) :=
    fstL.prod (D_r.comp fstL + L_fwd.comp sndL)
  let E_inv : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)) :=
    fstL.prod (L_inv.comp (sndL - D_r.comp fstL))
  have hE_left : Function.LeftInverse E_inv E_fwd := fun ⟨δr, δu⟩ ↦ by
    have h1 : (E_inv (E_fwd (δr, δu))).1 = δr := rfl
    have h2 : (E_inv (E_fwd (δr, δu))).2 = L_inv (D_r δr + L_fwd δu - D_r δr) := rfl
    rw [Prod.ext_iff]
    refine ⟨h1, ?_⟩
    rw [h2, add_sub_cancel_left, h_left δu]
  have hE_right : Function.RightInverse E_inv E_fwd := fun ⟨δr, δq⟩ ↦ by
    have h1 : (E_fwd (E_inv (δr, δq))).1 = δr := rfl
    have h2 : (E_fwd (E_inv (δr, δq))).2 = D_r δr + L_fwd (L_inv (δq - D_r δr)) := rfl
    rw [Prod.ext_iff]
    refine ⟨h1, ?_⟩
    rw [h2, h_right (δq - D_r δr), add_sub_cancel]
  let e := ContinuousLinearEquiv.equivOfInverse E_fwd E_inv hE_left hE_right
  let Φ : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun x ↦ (x.1, gradLogPartitionA C γ x.1 x.2 + meanCLM (x.2 - u_star))
  have hΦ_star : Φ (p_star, u_star) = (p_star, p_star) := by
    simp [Φ, u_star, gradLogPartitionA_semiDualPotential hp hp C hγ]
  have hmean_strict :
      HasStrictFDerivAt (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ meanCLM (x.2 - u_star))
        (meanCLM.comp sndL) (p_star, u_star) :=
    meanCLM.hasStrictFDerivAt.comp (p_star, u_star) (sndL.hasStrictFDerivAt.sub_const u_star)
  have hΦ_strict : HasStrictFDerivAt Φ (e : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] _)
      (p_star, u_star) := by
    refine fstL.hasStrictFDerivAt.prodMk ((hgrad_strict.add hmean_strict).congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun ⟨δr, δu⟩ ↦ funext fun j ↦ ?_
    simp [L_fwd, fstL, sndL, add_assoc]
  let invΦ := hΦ_strict.localInverse Φ e (p_star, u_star)
  let U : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) := fun r q ↦ (invΦ (r, q)).2
  let dU : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
    sndL.comp (e.symm : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] _)
  refine ⟨U, dU, ?_, ?_, ?_, ?_⟩
  · have h0 := hΦ_strict.localInverse_apply_image
    rw [hΦ_star] at h0
    exact congrArg Prod.snd h0
  · have hright_nhds : ∀ᶠ x in 𝓝 (p_star, p_star), Φ (invΦ x) = x := by
      simpa [invΦ, hΦ_star] using hΦ_strict.eventually_right_inverse
    filter_upwards [hright_nhds] with x hx hr1 hq1
    have hfst : (invΦ x).1 = x.1 := (Prod.ext_iff.mp hx).1
    have hsnd : gradLogPartitionA C γ (invΦ x).1 (invΦ x).2 +
        meanCLM ((invΦ x).2 - u_star) = x.2 := (Prod.ext_iff.mp hx).2
    rw [hfst] at hsnd
    have hgrad_sum : ∑ j, gradLogPartitionA C γ x.1 (invΦ x).2 j = 1 := by
      simp only [gradLogPartitionA_def]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_condSoftmax, mul_one]; exact hr1
    have hsum_eq := congrArg (fun v : Fin m → ℝ ↦ ∑ j, v j) hsnd
    simp only [Pi.add_apply, Finset.sum_add_distrib, hgrad_sum, hmean_sum] at hsum_eq
    have hmean0 : meanCLM ((invΦ x).2 - u_star) = 0 :=
      hmean_tang (mem_tangentSpace_iff.2 (by linarith))
    simp only [hmean0, add_zero] at hsnd
    exact hsnd
  · have hinv_strict : HasStrictFDerivAt invΦ
        (e.symm : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] _) (p_star, p_star) := by
      simpa [invΦ, hΦ_star] using hΦ_strict.to_localInverse
    exact sndL.hasStrictFDerivAt.comp (p_star, p_star) hinv_strict
  · intro v hv
    simp [dU, e, E_inv, L_inv, H_CLM, fstL, sndL, hmean_tang hv]

/-- Continuity of $r \mapsto M_{\gamma, r}(\nu_{\gamma, r})$ within $\Delta_m$ at
$p^\star \in \Delta_m^\circ$ (`appendix.tex:400`). -/
theorem continuousWithinAt_localCovarianceM_self {p_star : Fin m → ℝ}
    (hp : p_star ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ContinuousWithinAt (fun r : Fin m → ℝ ↦
      localCovarianceM C γ r (semiDualPotential C γ r r)) (simplex m) p_star := by
  obtain ⟨U, _, hU_star, hU_grad, hU_strict, _⟩ := exists_twoVarPotentialChart hp C hγ
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hdiag_cont : Continuous (fun r : Fin m → ℝ ↦ (r, r)) :=
    continuous_id.prodMk continuous_id
  have hU_diag_cont : ContinuousAt (fun r : Fin m → ℝ ↦ U r r) p_star :=
    ContinuousAt.comp (g := fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ U x.1 x.2)
      (f := fun r : Fin m → ℝ ↦ (r, r)) hU_strict.continuousAt hdiag_cont.continuousAt
  have hM_chart_cont : ContinuousAt (fun r : Fin m → ℝ ↦ localCovarianceM C γ r (U r r))
      p_star := by
    have h1 : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
        γ • hessianLogPartitionA C γ x.1 x.2) :=
      (continuous_hessianLogPartitionA C γ).const_smul γ
    have heq : (fun r : Fin m → ℝ ↦ localCovarianceM C γ r (U r r)) =
        (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦ γ • hessianLogPartitionA C γ x.1 x.2) ∘
          (fun r ↦ (r, U r r)) := by
      ext r j k; simp [localCovarianceM_apply]
    rw [heq]
    exact h1.continuousAt.comp (continuousAt_id.prodMk hU_diag_cont)
  refine hM_chart_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hU_star])
  filter_upwards [nhdsWithin_le_nhds ((isOpen_pos_orthant m).mem_nhds hp0),
    nhdsWithin_le_nhds (hdiag_cont.continuousAt.tendsto hU_grad),
    self_mem_nhdsWithin] with r hr0 hr_g hr_simp
  have hr1 : ∑ j, r j = 1 := (mem_simplex_iff.1 hr_simp).2
  have hr_int : r ∈ interiorSimplex m := mem_interiorSimplex_iff.2 ⟨hr0, hr1⟩
  have hgrad_eq : gradLogPartitionA C γ r (U r r) =
      gradLogPartitionA C γ r (semiDualPotential C γ r r) :=
    (hr_g hr1 hr1).trans (gradLogPartitionA_semiDualPotential hr_int hr_int C hγ).symm
  obtain ⟨c, hc⟩ := gradLogPartitionA_eq_implies_sub_const C hγ hr_int hgrad_eq
  have hUr_eq : U r r = fun j ↦ semiDualPotential C γ r r j + c := by
    ext j; linarith [hc j]
  ext j k
  simp only [localCovarianceM_apply, hessianLogPartitionA_apply, hUr_eq]
  simp_rw [condSoftmax_add_const C hγ]

/-- Shifting the ground cost matrix by a constant leaves `condSoftmax` invariant. -/
private lemma condSoftmax_sub_const_matrix (C : Matrix (Fin m) (Fin m) ℝ) (c₀ : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (u : Fin m → ℝ) (j i : Fin m) :
    condSoftmax (Matrix.of fun a b ↦ C a b - c₀) γ u j i = condSoftmax C γ u j i := by
  simp only [condSoftmax_def, Matrix.of_apply]
  have hterm (k : Fin m) :
      Real.exp ((u k - (C k i - c₀)) / γ) =
        Real.exp (c₀ / γ) * Real.exp ((u k - C k i) / γ) := by
    rw [← Real.exp_add]; congr 1; field_simp [hγ.ne']; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Shifting the ground cost matrix by a constant leaves `localMetricH` at the self-potential
invariant. -/
private lemma localMetricH_self_sub_const_matrix (C : Matrix (Fin m) (Fin m) ℝ) (c₀ : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {r : Fin m → ℝ} (hr : r ∈ interiorSimplex m) :
    localMetricH (Matrix.of fun a b ↦ C a b - c₀) γ r
        (semiDualPotential (Matrix.of fun a b ↦ C a b - c₀) γ r r) =
      localMetricH C γ r (semiDualPotential C γ r r) := by
  set C' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ C a b - c₀
  have hgrad_eq : gradLogPartitionA C γ r (semiDualPotential C' γ r r) =
      gradLogPartitionA C γ r (semiDualPotential C γ r r) := by
    have h1 : gradLogPartitionA C γ r (semiDualPotential C' γ r r) =
        gradLogPartitionA C' γ r (semiDualPotential C' γ r r) := by
      ext j; simp only [gradLogPartitionA_def, C', condSoftmax_sub_const_matrix C c₀ hγ]
    exact h1.trans ((gradLogPartitionA_semiDualPotential hr hr C' hγ).trans
      (gradLogPartitionA_semiDualPotential hr hr C hγ).symm)
  obtain ⟨c, hc⟩ := gradLogPartitionA_eq_implies_sub_const C hγ hr hgrad_eq
  have hshift : semiDualPotential C' γ r r = fun j ↦ semiDualPotential C γ r r j + c := by
    ext j; linarith [hc j]
  have hM_eq : localCovarianceM C' γ r (semiDualPotential C' γ r r) =
      localCovarianceM C γ r (semiDualPotential C γ r r) := by
    ext j k
    simp only [localCovarianceM_apply, hessianLogPartitionA_apply, hshift, C']
    simp_rw [condSoftmax_sub_const_matrix C c₀ hγ]
    simp_rw [condSoftmax_add_const C hγ]
  rw [localMetricH_def, localMetricH_def, hM_eq]

/-- Uniform operator bound on $H_{\gamma, r}(\nu_{\gamma, r})$ over $\Delta_m(\epsilon)$. -/
lemma exists_uniform_bound_localMetricH_self (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_H : ℝ, 0 < K_H ∧ ∀ {r : Fin m → ℝ}, r ∈ interiorSimplexEps m ε →
      ∀ v : Fin m → ℝ, ‖(localMetricH C γ r (semiDualPotential C γ r r)).mulVec v‖ ≤ K_H * ‖v‖ := by
  by_cases hm0 : m = 0
  · subst hm0; refine ⟨1, zero_lt_one, fun _ v ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_one (norm_nonneg v))]
    intro j; exact Fin.elim0 j
  have : NeZero m := ⟨hm0⟩
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : Fin m × Fin m ↦ C x.1 x.2)
  let M_C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : Fin m × Fin m ↦ C x.1 x.2 - c₀)
  let C' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ C a b - c₀
  have hC' : ∀ j i, 0 ≤ C' j i ∧ C' j i ≤ M_C := fun j i ↦
    ⟨sub_nonneg.2 (Finset.inf'_le (fun x : Fin m × Fin m ↦ C x.1 x.2) (Finset.mem_univ (j, i))),
     Finset.le_sup' (fun x : Fin m × Fin m ↦ C x.1 x.2 - c₀) (Finset.mem_univ (j, i))⟩
  let κ : ℝ := γ * Real.exp (2 * M_C / γ) / ε
  have hκ_pos : 0 < κ := by positivity
  refine ⟨(m : ℝ) * κ + 1, by positivity, fun {r} hr v ↦ ?_⟩
  have hr_int : r ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hr
  rw [← localMetricH_self_sub_const_matrix C c₀ hγ hr_int]
  set H := localMetricH C' γ r (semiDualPotential C' γ r r)
  let v₀ : Fin m → ℝ := fun j ↦ v j - (∑ k, v k) / (m : ℝ)
  have hv₀_tang : v₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace v
  have hHv_eq : H.mulVec v = H.mulVec v₀ := by
    have hv_decomp : v = v₀ + ((∑ k, v k) / (m : ℝ)) • onesVec m := by ext j; simp [v₀]
    rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul,
      localMetricH_mulVec_onesVec C' hγ hr_int, smul_zero, add_zero]
  have hquad_le : ∑ j, ∑ k, v₀ j * (H j k * v₀ k) ≤ κ * l2NormSq v₀ :=
    localMetricH_quadraticForm_le_of_mem_interiorSimplexEps hC' hγ hε hr hr hv₀_tang
  have hquad_ge : κ⁻¹ * l2NormSq (H.mulVec v₀) ≤ ∑ j, ∑ k, v₀ j * (H j k * v₀ k) := by
    set w := H.mulVec v₀
    have hw_tang : w ∈ tangentSpace m := localMetricH_mulVec_mem_tangentSpace C' hγ hr_int _ v₀
    have hM_w : (localCovarianceM C' γ r (semiDualPotential C' γ r r)).mulVec w = γ • v₀ := by
      have h1 := inv_smul_localCovarianceM_mulVec_localMetricH C' hγ hr_int
        (semiDualPotential C' γ r r) hv₀_tang
      have h2 := congrArg (fun z : Fin m → ℝ ↦ γ • z) h1
      simpa [w, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hγ.ne'] using h2
    have hquad_H : (∑ j, ∑ k, v₀ j * (H j k * v₀ k)) =
        γ⁻¹ * ∑ j, ∑ k, w j * (localCovarianceM C' γ r (semiDualPotential C' γ r r) j k * w k) := by
      rw [symm_quadraticForm_eq_dot_mulVec (localCovarianceM_transpose C' γ r _) w, hM_w,
        symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C' γ r _) v₀]
      simp only [w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      calc v₀ j * ∑ k, H j k * v₀ k
        _ = γ⁻¹ * ((∑ k, H j k * v₀ k) * (γ * v₀ j)) := by field_simp [hγ.ne']
    have hM_ge :=
      localCovarianceM_quadraticForm_ge_of_mem_interiorSimplexEps hC' hγ hε hr hr hw_tang
    have hcoeff : κ⁻¹ = γ⁻¹ * (ε * Real.exp (-2 * M_C / γ)) := by
      dsimp only [κ]
      rw [show -2 * M_C / γ = -(2 * M_C / γ) by ring, Real.exp_neg]
      field_simp [hγ.ne', hε.ne']
    rw [hquad_H, hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hM_ge (inv_nonneg.mpr hγ.le)
  have hl2_w : l2NormSq (H.mulVec v₀) ≤ κ ^ 2 * l2NormSq v₀ := by
    have h1 : κ⁻¹ * l2NormSq (H.mulVec v₀) ≤ κ * l2NormSq v₀ := hquad_ge.trans hquad_le
    have h2 := mul_le_mul_of_nonneg_left h1 hκ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul] at h2
    linarith [show κ * (κ * l2NormSq v₀) = κ ^ 2 * l2NormSq v₀ by ring]
  have hl2_v0_le : l2NormSq v₀ ≤ l2NormSq v := by
    set μ := (∑ k, v k) / (m : ℝ)
    have hexp : l2NormSq v = l2NormSq v₀ + (m : ℝ) * μ ^ 2 := by
      have hterm (j : Fin m) : v j ^ 2 = v₀ j ^ 2 + 2 * μ * v₀ j + μ ^ 2 := by
        dsimp only [v₀]; ring
      simp only [l2NormSq_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        mem_tangentSpace_iff.1 hv₀_tang, mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg μ)]
  rw [hHv_eq, pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg v))]
  intro j
  have hj_sq : (H.mulVec v₀ j) ^ 2 ≤ l2NormSq (H.mulVec v₀) := by
    rw [l2NormSq_def]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hl2_v_le : l2NormSq v ≤ (m : ℝ) * ‖v‖ ^ 2 := by
    rw [l2NormSq_def]
    calc ∑ k : Fin m, v k ^ 2 ≤ ∑ _k : Fin m, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
          sq_le_sq.2 (by
            simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] using norm_le_pi_norm v k)
      _ = (m : ℝ) * ‖v‖ ^ 2 := by simp
  have hsq_bound : (H.mulVec v₀ j) ^ 2 ≤ (((m : ℝ) * κ + 1) * ‖v‖) ^ 2 := by
    have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
    calc (H.mulVec v₀ j) ^ 2 ≤ l2NormSq (H.mulVec v₀) := hj_sq
      _ ≤ κ ^ 2 * l2NormSq v₀ := hl2_w
      _ ≤ κ ^ 2 * l2NormSq v := mul_le_mul_of_nonneg_left hl2_v0_le (sq_nonneg κ)
      _ ≤ κ ^ 2 * ((m : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hl2_v_le (sq_nonneg κ)
      _ ≤ ((m : ℝ) * κ + 1) ^ 2 * ‖v‖ ^ 2 := by
          have : (m : ℝ) * κ ^ 2 ≤ ((m : ℝ) * κ + 1) ^ 2 := by nlinarith [sq_nonneg κ]
          nlinarith [sq_nonneg ‖v‖]
      _ = (((m : ℝ) * κ + 1) * ‖v‖) ^ 2 := by ring
  calc ‖H.mulVec v₀ j‖ = Real.sqrt ((H.mulVec v₀ j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((((m : ℝ) * κ + 1) * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq_bound
    _ = ((m : ℝ) * κ + 1) * ‖v‖ := Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg v))

/-- Continuity of $r \mapsto H_{\gamma, r}(\nu_{\gamma, r})$ within $\Delta_m$ at
$p^\star \in \Delta_m^\circ$ (`appendix.tex:400`). -/
theorem continuousWithinAt_localMetricH_self {p_star : Fin m → ℝ}
    (hp : p_star ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ContinuousWithinAt (fun r : Fin m → ℝ ↦
      localMetricH C γ r (semiDualPotential C γ r r)) (simplex m) p_star := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p_star
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hp0 j
  have hp_min_le (j : Fin m) : p_min ≤ p_star j := Finset.inf'_le p_star (Finset.mem_univ j)
  obtain ⟨K_H, hKH_pos, hKH⟩ := exists_uniform_bound_localMetricH_self C hγ (half_pos hp_min_pos)
  set H_star := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
  set M_star := localCovarianceM C γ p_star (semiDualPotential C γ p_star p_star)
  have hM_cont := continuousWithinAt_localCovarianceM_self hp C hγ
  have hmat : Continuous (Matrix.of : (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) :=
    continuous_id
  have heq : (fun r : Fin m → ℝ ↦ localMetricH C γ r (semiDualPotential C γ r r)) =
      fun r ↦ Matrix.of (fun j k ↦ localMetricH C γ r (semiDualPotential C γ r r) j k) := by
    ext r j k; rfl
  rw [heq]
  refine (hmat.continuousAt (x := fun j k ↦ H_star j k)).comp_continuousWithinAt ?_
  rw [ContinuousWithinAt, tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro k
  change ContinuousWithinAt (fun r : Fin m → ℝ ↦
    localMetricH C γ r (semiDualPotential C γ r r) j k) (simplex m) p_star
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η : ℝ := ε / ((m : ℝ) * γ⁻¹ * K_H * (K_H + 1) + 1)
  have hη_pos : 0 < η := by positivity
  have hM_all : ∀ a b : Fin m, ∃ δ_ab > 0, ∀ {r : Fin m → ℝ}, r ∈ simplex m →
      dist r p_star < δ_ab →
      dist (localCovarianceM C γ r (semiDualPotential C γ r r) a b) (M_star a b) < η := by
    intro a b
    have hab : ContinuousWithinAt (fun r : Fin m → ℝ ↦
        localCovarianceM C γ r (semiDualPotential C γ r r) a b) (simplex m) p_star :=
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM_cont a) b)
    exact Metric.continuousWithinAt_iff.1 hab η hη_pos
  choose δ_mat hδ_pos hδ_spec using hM_all
  let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : Fin m × Fin m ↦ δ_mat x.1 x.2
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ ↦ hδ_pos x.1 x.2
  refine ⟨min δ₁ (p_min / 2), lt_min hδ₁_pos (half_pos hp_min_pos), fun {r} hr_simp hr_dist ↦ ?_⟩
  have hr_dist₁ : dist r p_star < δ₁ := lt_of_lt_of_le hr_dist (min_le_left _ _)
  have hr_dist₂ : dist r p_star < p_min / 2 := lt_of_lt_of_le hr_dist (min_le_right _ _)
  have hr_eps : r ∈ interiorSimplexEps m (p_min / 2) := by
    refine mem_interiorSimplexEps_iff.2 ⟨fun l ↦ ?_, (mem_simplex_iff.1 hr_simp).2⟩
    have hl : |r l - p_star l| ≤ dist r p_star := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (r - p_star) l
    linarith [(abs_le.mp (hl.trans hr_dist₂.le)).1, hp_min_le l]
  have hp_eps : p_star ∈ interiorSimplexEps m (p_min / 2) :=
    mem_interiorSimplexEps_iff.2 ⟨fun l ↦ by linarith [hp_min_le l, hp_min_pos], hp1⟩
  have hr_int : r ∈ interiorSimplex m :=
    interiorSimplexEps_subset_interiorSimplex (half_pos hp_min_pos) hr_eps
  set H_r := localMetricH C γ r (semiDualPotential C γ r r)
  set M_r := localCovarianceM C γ r (semiDualPotential C γ r r)
  let e_k : Fin m → ℝ := fun l ↦ if l = k then 1 else 0
  have he_norm : ‖e_k‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro l; dsimp only [e_k]; split_ifs <;> norm_num
  set w_r := H_r.mulVec e_k
  set w_star := H_star.mulVec e_k
  have hw_r_tang : w_r ∈ tangentSpace m :=
    localMetricH_mulVec_mem_tangentSpace C hγ hr_int _ e_k
  have hw_star_tang : w_star ∈ tangentSpace m :=
    localMetricH_mulVec_mem_tangentSpace C hγ hp _ e_k
  have hw_diff_tang : w_r - w_star ∈ tangentSpace m :=
    (tangentSpace m).sub_mem hw_r_tang hw_star_tang
  have hM_eq : M_r.mulVec w_r = M_star.mulVec w_star := by
    let e_k₀ : Fin m → ℝ := fun l ↦ e_k l - (∑ a, e_k a) / (m : ℝ)
    have he₀_tang : e_k₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace e_k
    have he_decomp : e_k = e_k₀ + ((∑ a, e_k a) / (m : ℝ)) • onesVec m := by ext l; simp [e_k₀]
    have hwr₀ : w_r = H_r.mulVec e_k₀ := by
      dsimp only [w_r]; rw [he_decomp, Matrix.mulVec_add, Matrix.mulVec_smul,
        localMetricH_mulVec_onesVec C hγ hr_int, smul_zero, add_zero]
    have hws₀ : w_star = H_star.mulVec e_k₀ := by
      dsimp only [w_star]; rw [he_decomp, Matrix.mulVec_add, Matrix.mulVec_smul,
        localMetricH_mulVec_onesVec C hγ hp, smul_zero, add_zero]
    have h1 := inv_smul_localCovarianceM_mulVec_localMetricH C hγ hr_int
      (semiDualPotential C γ r r) he₀_tang
    have h2 := inv_smul_localCovarianceM_mulVec_localMetricH C hγ hp
      (semiDualPotential C γ p_star p_star) he₀_tang
    rw [← hwr₀] at h1; rw [← hws₀] at h2
    have h3 : (γ⁻¹ • M_r).mulVec w_r = (γ⁻¹ • M_star).mulVec w_star := h1.trans h2.symm
    have h4 := congrArg (fun z : Fin m → ℝ ↦ γ • z) h3
    simpa [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hγ.ne'] using h4
  have hdiff_id : w_r - w_star = H_star.mulVec (γ⁻¹ • ((M_star - M_r).mulVec w_r)) := by
    have h1 : (γ⁻¹ • M_star).mulVec (w_r - w_star) = γ⁻¹ • ((M_star - M_r).mulVec w_r) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec, hM_eq]
    rw [← h1]
    exact (localMetricH_mulVec_inv_smul_localCovarianceM C hγ hp
      (semiDualPotential C γ p_star p_star) hw_diff_tang).symm
  have hwr_norm : ‖w_r‖ ≤ K_H :=
    (hKH hr_eps e_k).trans (mul_le_of_le_one_right hKH_pos.le he_norm)
  have hM_diff_norm : ‖(M_star - M_r).mulVec w_r‖ ≤ (m : ℝ) * η * K_H := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    calc ‖∑ b : Fin m, (M_star a b - M_r a b) * w_r b‖
      _ ≤ ∑ b : Fin m, ‖(M_star a b - M_r a b) * w_r b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Fin m, η * K_H := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
          have hb_dist : dist (M_r a b) (M_star a b) < η :=
            hδ_spec a b hr_simp (lt_of_lt_of_le hr_dist₁
              (Finset.inf'_le (fun x : Fin m × Fin m ↦ δ_mat x.1 x.2) (Finset.mem_univ (a, b))))
          rw [Real.dist_eq] at hb_dist
          exact mul_le_mul hb_dist.le ((norm_le_pi_norm w_r b).trans hwr_norm)
            (norm_nonneg _) hη_pos.le
      _ = (m : ℝ) * η * K_H := by simp [mul_assoc]
  have hw_diff_norm : ‖w_r - w_star‖ ≤ K_H * (γ⁻¹ * ((m : ℝ) * η * K_H)) := by
    rw [hdiff_id]
    refine (hKH hp_eps _).trans (mul_le_mul_of_nonneg_left ?_ hKH_pos.le)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact mul_le_mul_of_nonneg_left hM_diff_norm (inv_nonneg.mpr hγ.le)
  have hentry_eq : dist (H_r j k) (H_star j k) = ‖(w_r - w_star) j‖ := by
    rw [Real.dist_eq, Real.norm_eq_abs]
    have hval : (w_r - w_star) j = H_r j k - H_star j k := by
      simp only [w_r, w_star, Pi.sub_apply, Matrix.mulVec, dotProduct, e_k, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hval]
  rw [hentry_eq]
  refine ((norm_le_pi_norm (w_r - w_star) j).trans hw_diff_norm).trans_lt ?_
  dsimp only [η]
  rw [show K_H * (γ⁻¹ * ((m : ℝ) * (ε / ((m : ℝ) * γ⁻¹ * K_H * (K_H + 1) + 1)) * K_H)) =
      ε * (((m : ℝ) * γ⁻¹ * K_H * K_H) / ((m : ℝ) * γ⁻¹ * K_H * (K_H + 1) + 1)) by ring]
  have hfrac : ((m : ℝ) * γ⁻¹ * K_H * K_H) / ((m : ℝ) * γ⁻¹ * K_H * (K_H + 1) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.mpr hγ.le)]
  nlinarith

/-- Global continuous retraction of $\mathbb{R}^m$ onto $\Delta_m(\epsilon / m)$ that fixes
$\Delta_m(\epsilon)$ pointwise. -/
noncomputable def retractToInteriorSimplex (m : ℕ) (ε : ℝ) (r : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ max ε (min 1 (r j)) / ∑ k, max ε (min 1 (r k))

lemma continuous_retractToInteriorSimplex [NeZero m] {ε : ℝ} (hε : 0 < ε) :
    Continuous (retractToInteriorSimplex m ε) := by
  rw [continuous_pi_iff]
  intro j
  have hnum : Continuous (fun r : Fin m → ℝ ↦ max ε (min 1 (r j))) :=
    continuous_const.max (continuous_const.min (continuous_apply j))
  have hden : Continuous (fun r : Fin m → ℝ ↦ ∑ k, max ε (min 1 (r k))) := by
    fun_prop
  have hne : ∀ r : Fin m → ℝ, ∑ k, max ε (min 1 (r k)) ≠ 0 := fun r ↦
    (Finset.sum_pos (fun k _ ↦ lt_of_lt_of_le hε (le_max_left _ _)) Finset.univ_nonempty).ne'
  exact hnum.div hden hne

lemma retractToInteriorSimplex_mem [NeZero m] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (r : Fin m → ℝ) :
    retractToInteriorSimplex m ε r ∈ interiorSimplexEps m (ε / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hden_pos : 0 < ∑ k, max ε (min 1 (r k)) :=
    Finset.sum_pos (fun k _ ↦ lt_of_lt_of_le hε (le_max_left _ _)) Finset.univ_nonempty
  have hden_le : ∑ k, max ε (min 1 (r k)) ≤ m := by
    calc ∑ k : Fin m, max ε (min 1 (r k)) ≤ ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ max_le hε1 (min_le_left _ _)
      _ = m := by simp
  refine mem_interiorSimplexEps_iff.2 ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [retractToInteriorSimplex]
    calc ε / (m : ℝ) ≤ max ε (min 1 (r j)) / (m : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le
      _ ≤ max ε (min 1 (r j)) / ∑ k, max ε (min 1 (r k)) :=
          div_le_div_of_nonneg_left (le_trans hε.le (le_max_left _ _)) hden_pos hden_le
  · simp only [retractToInteriorSimplex, ← Finset.sum_div]
    exact div_self hden_pos.ne'

lemma retractToInteriorSimplex_eq_self {ε : ℝ} (hε : 0 ≤ ε) {r : Fin m → ℝ}
    (hr : r ∈ interiorSimplexEps m ε) :
    retractToInteriorSimplex m ε r = r := by
  obtain ⟨hr_eps, hr1⟩ := mem_interiorSimplexEps_iff.1 hr
  have hcoord (k : Fin m) : max ε (min 1 (r k)) = r k := by
    have hk_le1 : r k ≤ 1 := by
      calc r k ≤ ∑ j, r j :=
            Finset.single_le_sum (fun j _ ↦ hε.trans (hr_eps j)) (Finset.mem_univ k)
        _ = 1 := hr1
    rw [min_eq_right hk_le1, max_eq_right (hr_eps k)]
  ext j
  simp only [retractToInteriorSimplex, hcoord, hr1, div_one]

end TwoVarChart

end Papers.arxiv_2610_30144

end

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

public import Papers.arxiv_2610_30144.TwoVarChart

/-!
# Uniform Two-Variable Taylor Remainder of Forward Tangent-Centered Discrepancy

Proves the uniform two-variable Taylor expansion (`appendix.tex:394-399`) around $p^\star \in
\Delta_m^\circ$:
$$\bigl|D_\gamma^{\mathrm{TC}}(q \Vert r) - \tfrac{1}{2}(q - r)^{\mathsf T} H_{\gamma, r}
(q - r)\bigr| \le \varepsilon \|q - r\|_2^2$$
for all $(q, r) \in \Delta_m \times \Delta_m$ sufficiently close to $(p^\star, p^\star)$.

## Main declarations

* `Papers.arxiv_2610_30144.uniform_twoVar_tcDivergence_taylor`: uniform two-variable Taylor
  remainder bound (`\label{eq:random-taylor-app}`, `appendix.tex:394-399`).

## Source correspondence

* `appendix.tex` (`\label{eq:random-taylor-app}`,
  `appendix.tex:394-399`).

## Formalization Notes

None.
-/

public section

open Finset Real Filter
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section UniformTwoVarTaylor

variable {m : ℕ}

private lemma condSoftmax_le_one (C : Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ) (u : Fin m → ℝ) (j i : Fin m) : condSoftmax C γ u j i ≤ 1 := by
  rw [condSoftmax_def]
  have hden : 0 < ∑ l, Real.exp ((u l - C l i) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  exact (div_le_one hden).2
    (Finset.single_le_sum (f := fun l ↦ Real.exp ((u l - C l i) / γ))
      (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))

private lemma hessianLogPartitionA_mulVec_norm_le (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {r : Fin m → ℝ} (hr : r ∈ simplex m) (u v : Fin m → ℝ) :
    ‖(hessianLogPartitionA C γ r u).mulVec v‖ ≤ (m : ℝ) * γ⁻¹ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ k : Fin m, hessianLogPartitionA C γ r u j k * v k‖
    _ ≤ ∑ k : Fin m, ‖hessianLogPartitionA C γ r u j k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, γ⁻¹ * ‖v‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Real.norm_eq_abs]
        have hB_le : |hessianLogPartitionA C γ r u j k| ≤ γ⁻¹ := by
          simp only [hessianLogPartitionA_apply, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
          have hs_bound : |∑ i, r i * ((if j = k then condSoftmax C γ u j i else 0) -
              condSoftmax C γ u j i * condSoftmax C γ u k i)| ≤ 1 := by
            calc |∑ i, r i * ((if j = k then condSoftmax C γ u j i else 0) -
                    condSoftmax C γ u j i * condSoftmax C γ u k i)|
              _ ≤ ∑ i, |r i * ((if j = k then condSoftmax C γ u j i else 0) -
                    condSoftmax C γ u j i * condSoftmax C γ u k i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i, r i * 1 := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have hri0 : 0 ≤ r i := (mem_simplex_iff.1 hr).1 i
                  rw [abs_mul, abs_of_nonneg hri0]
                  refine mul_le_mul_of_nonneg_left ?_ hri0
                  have hs1 : 0 ≤ condSoftmax C γ u j i := (condSoftmax_pos C γ u j i).le
                  have hs1' : condSoftmax C γ u j i ≤ 1 := condSoftmax_le_one C γ u j i
                  have hs2 : 0 ≤ condSoftmax C γ u k i := (condSoftmax_pos C γ u k i).le
                  have hs2' : condSoftmax C γ u k i ≤ 1 := condSoftmax_le_one C γ u k i
                  rw [abs_le]; split_ifs <;> constructor <;> nlinarith
              _ = 1 := by simp [(mem_simplex_iff.1 hr).2]
          nlinarith [inv_nonneg.mpr hγ.le]
        exact mul_le_mul hB_le (norm_le_pi_norm v k) (norm_nonneg _) (by positivity)
    _ = (m : ℝ) * γ⁻¹ * ‖v‖ := by simp [mul_assoc]

private lemma exists_bregman_logPartitionA_remainder_le {p_star u_star : Fin m → ℝ}
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) {η₂ : ℝ} (hη₂_pos : 0 < η₂) :
    ∃ δ_A > 0, ∀ {r u₀ w : Fin m → ℝ},
      ‖r - p_star‖ < δ_A / 2 → ‖u₀ - u_star‖ < δ_A / 2 → ‖w‖ < δ_A / 2 →
      |logPartitionA C γ r (u₀ + w) - logPartitionA C γ r u₀ -
        vecDot (gradLogPartitionA C γ r u₀) w -
        2⁻¹ * ∑ j, ∑ k, w j * (hessianLogPartitionA C γ r u₀ j k * w k)| ≤
        η₂ * ‖w‖ ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩
    simp only [logPartitionA_def, vecDot_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      sub_self, abs_zero]
    positivity
  have : NeZero m := ⟨hm0⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hhess_all : ∀ j k : Fin m, ∃ δ_jk > 0, ∀ {r y : Fin m → ℝ},
      dist (r, y) (p_star, u_star) < δ_jk →
      dist (hessianLogPartitionA C γ r y j k) (hessianLogPartitionA C γ p_star u_star j k) <
        η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
    intro j k
    have hc : Continuous (fun x : (Fin m → ℝ) × (Fin m → ℝ) ↦
        hessianLogPartitionA C γ x.1 x.2 j k) :=
      (continuous_pi_iff.1 ((continuous_pi_iff.1 (continuous_hessianLogPartitionA C γ)) j)) k
    obtain ⟨δ, hδp, hδs⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (p_star, u_star)))
      (η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1))) (by positivity)
    exact ⟨δ, hδp, fun {r y} hxy ↦ hδs hxy⟩
  choose δ_mat hδ_pos hδ_spec using hhess_all
  let δ_A : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : Fin m × Fin m ↦ δ_mat x.1 x.2
  have hδA_pos : 0 < δ_A := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ ↦ hδ_pos x.1 x.2
  refine ⟨δ_A, hδA_pos, fun {r u₀ w} hr_d hu₀_d hw_d ↦ ?_⟩
  let vecDotCLM (y : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ j, y j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  let R : (Fin m → ℝ) → ℝ := fun z ↦
    logPartitionA C γ r (u₀ + z) - logPartitionA C γ r u₀ -
      vecDot (gradLogPartitionA C γ r u₀) z -
      2⁻¹ * ∑ j, ∑ k, z j * (hessianLogPartitionA C γ r u₀ j k * z k)
  let DR : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun z ↦
    vecDotCLM (gradLogPartitionA C γ r (u₀ + z) - gradLogPartitionA C γ r u₀ -
      (hessianLogPartitionA C γ r u₀).mulVec z)
  have hDR (z : Fin m → ℝ) : HasFDerivAt R (DR z) z := by
    have hadd : HasFDerivAt (fun v : Fin m → ℝ ↦ u₀ + v) (ContinuousLinearMap.id ℝ _) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_add u₀
    have h1 := (hasFDerivAt_logPartitionA C hγ r (u₀ + z)).comp z hadd
    have h2 : HasFDerivAt (fun v : Fin m → ℝ ↦ vecDot (gradLogPartitionA C γ r u₀) v)
        (vecDotCLM (gradLogPartitionA C γ r u₀)) z := by
      simp only [vecDot_def]
      exact HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.const_mul _
    have h3 : HasFDerivAt
        (fun v : Fin m → ℝ ↦ 2⁻¹ * ∑ j, ∑ k, v j * (hessianLogPartitionA C γ r u₀ j k * v k))
        (vecDotCLM ((hessianLogPartitionA C γ r u₀).mulVec z)) z := by
      have hterm (j k : Fin m) :
          HasFDerivAt (fun v : Fin m → ℝ ↦ v j * (hessianLogPartitionA C γ r u₀ j k * v k))
            ((z j * hessianLogPartitionA C γ r u₀ j k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k +
             (hessianLogPartitionA C γ r u₀ j k * z k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) z := by
        have hpj :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt (x := z)
        have hpk :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt (x := z)
        refine (hpj.mul (hpk.const_mul (hessianLogPartitionA C γ r u₀ j k))).congr_fderiv ?_
        ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
      refine ((HasFDerivAt.fun_sum fun j _ ↦
        HasFDerivAt.fun_sum fun k _ ↦ hterm j k).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v
      have hsymm : ∀ j k, hessianLogPartitionA C γ r u₀ j k =
          hessianLogPartitionA C γ r u₀ k j := by
        intro j k
        have ht := congrFun (congrFun (localCovarianceM_transpose C γ r u₀) j) k
        simp only [Matrix.transpose_apply, localCovarianceM_apply] at ht
        exact (mul_left_cancel₀ hγ.ne' ht).symm
      simp only [vecDotCLM, smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply,
        Matrix.mulVec, dotProduct, smul_eq_mul, Finset.sum_add_distrib]
      have hswap :
          (∑ j, ∑ k, z j * hessianLogPartitionA C γ r u₀ j k * v k) =
            ∑ j, ∑ k, hessianLogPartitionA C γ r u₀ j k * z k * v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsymm k j]; ring
      rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine (((h1.sub_const (logPartitionA C γ r u₀)).sub h2).sub h3).congr_fderiv ?_
    ext v
    simp only [DR, vecDotCLM, Pi.sub_apply, sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let hessCLM (y : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (hessianLogPartitionA C γ r y).mulVec v
        map_add' := fun v₁ v₂ ↦ Matrix.mulVec_add _ v₁ v₂
        map_smul' := fun (a : ℝ) v₁ ↦ Matrix.mulVec_smul _ a v₁ }
  have hgrad_deriv (y : Fin m → ℝ) :
      HasFDerivAt (fun v : Fin m → ℝ ↦ gradLogPartitionA C γ r v -
          (hessianLogPartitionA C γ r u₀).mulVec v)
        (hessCLM y - hessCLM u₀) y := by
    have h1 : HasFDerivAt (gradLogPartitionA C γ r) (hessCLM y) y := by
      obtain ⟨_, _, D_u, hDu, hs⟩ := hasStrictFDerivAt_gradLogPartitionA_prod C hγ r y
      refine ((hs.comp y ((hasStrictFDerivAt_const r y).prodMk
        (hasStrictFDerivAt_id y))).congr_fderiv ?_).hasFDerivAt
      ext v; simp [hessCLM, hDu]
    exact h1.sub (hessCLM u₀).hasFDerivAt
  have hu₀_star : dist (r, u₀) (p_star, u_star) < δ_A := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_eq_norm] using hr_d.trans (half_lt_self hδA_pos),
      by simpa [dist_eq_norm] using hu₀_d.trans (half_lt_self hδA_pos)⟩
  have hDR_bound : ∀ z ∈ Metric.closedBall (0 : Fin m → ℝ) ‖w‖, ‖DR z‖ ≤ η₂ * ‖w‖ := by
    intro z hz
    have hz_le : ‖z‖ ≤ ‖w‖ := by simpa using Metric.mem_closedBall.mp hz
    have hdiff_op : ∀ y ∈ Metric.closedBall u₀ ‖z‖,
        ‖hessCLM y - hessCLM u₀‖ ≤ η₂ / ((m : ℝ) + 1) := by
      intro y hy
      have hy_le : dist y u₀ ≤ ‖z‖ := Metric.mem_closedBall.mp hy
      have hy_star : dist (r, y) (p_star, u_star) < δ_A := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [dist_eq_norm] using hr_d.trans (half_lt_self hδA_pos), ?_⟩
        calc dist y u_star ≤ dist y u₀ + dist u₀ u_star := dist_triangle y u₀ u_star
          _ ≤ ‖z‖ + ‖u₀ - u_star‖ := by rw [dist_eq_norm]; exact add_le_add hy_le le_rfl
          _ ≤ ‖w‖ + ‖u₀ - u_star‖ := add_le_add hz_le le_rfl
          _ < δ_A / 2 + δ_A / 2 := add_lt_add hw_d hu₀_d
          _ = δ_A := add_halves δ_A
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro v
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      simp only [Pi.sub_apply, sub_apply, hessCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin m, (hessianLogPartitionA C γ r y j k * v k -
              hessianLogPartitionA C γ r u₀ j k * v k)‖
        _ ≤ ∑ k : Fin m, ‖(hessianLogPartitionA C γ r y j k -
              hessianLogPartitionA C γ r u₀ j k) * v k‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [← sub_mul]
        _ ≤ ∑ _k : Fin m, (2 * (η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1)))) * ‖v‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul]
            have hk1 := hδ_spec j k (lt_of_lt_of_le hy_star
              (Finset.inf'_le (fun x : Fin m × Fin m ↦ δ_mat x.1 x.2) (Finset.mem_univ (j, k))))
            have hk0 := hδ_spec j k (lt_of_lt_of_le hu₀_star
              (Finset.inf'_le (fun x : Fin m × Fin m ↦ δ_mat x.1 x.2) (Finset.mem_univ (j, k))))
            have htri : ‖hessianLogPartitionA C γ r y j k -
                hessianLogPartitionA C γ r u₀ j k‖ ≤
                2 * (η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1))) := by
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              linarith [dist_triangle_right (hessianLogPartitionA C γ r y j k)
                (hessianLogPartitionA C γ r u₀ j k)
                (hessianLogPartitionA C γ p_star u_star j k)]
            exact mul_le_mul htri (norm_le_pi_norm v k) (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * (2 * (η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1)))) * ‖v‖ := by simp [mul_assoc]
        _ ≤ η₂ / ((m : ℝ) + 1) * ‖v‖ := by
            have heq_f : (m : ℝ) * (2 * (η₂ / (2 * (m : ℝ) * ((m : ℝ) + 1)))) =
                η₂ / ((m : ℝ) + 1) := by field_simp [hm_ne]
            rw [heq_f]
    have hmvt_g := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun v : Fin m → ℝ ↦ gradLogPartitionA C γ r v -
        (hessianLogPartitionA C γ r u₀).mulVec v)
      (f' := fun y ↦ hessCLM y - hessCLM u₀) (s := Metric.closedBall u₀ ‖z‖)
      (C := η₂ / ((m : ℝ) + 1)) (x := u₀) (y := u₀ + z)
      (fun y _ ↦ (hgrad_deriv y).hasFDerivWithinAt)
      hdiff_op
      (convex_closedBall u₀ ‖z‖)
      (Metric.mem_closedBall_self (norm_nonneg z))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]))
    have hmvt_g' : ‖gradLogPartitionA C γ r (u₀ + z) - gradLogPartitionA C γ r u₀ -
        (hessianLogPartitionA C γ r u₀).mulVec z‖ ≤ η₂ / ((m : ℝ) + 1) * ‖z‖ := by
      have heq_sub :
          (gradLogPartitionA C γ r (u₀ + z) - (hessianLogPartitionA C γ r u₀).mulVec (u₀ + z)) -
            (gradLogPartitionA C γ r u₀ - (hessianLogPartitionA C γ r u₀).mulVec u₀) =
          gradLogPartitionA C γ r (u₀ + z) - gradLogPartitionA C γ r u₀ -
            (hessianLogPartitionA C γ r u₀).mulVec z := by
        rw [Matrix.mulVec_add]; ext j; simp; ring
      rw [← heq_sub]
      simpa only [add_sub_cancel_left] using hmvt_g
    rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg hη₂_pos.le (norm_nonneg w))]
    intro v
    simp only [DR, vecDotCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc ‖∑ j : Fin m, (gradLogPartitionA C γ r (u₀ + z) j - gradLogPartitionA C γ r u₀ j -
            (hessianLogPartitionA C γ r u₀).mulVec z j) * v j‖
      _ ≤ ∑ j : Fin m, ‖(gradLogPartitionA C γ r (u₀ + z) j - gradLogPartitionA C γ r u₀ j -
            (hessianLogPartitionA C γ r u₀).mulVec z j) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (η₂ / ((m : ℝ) + 1) * ‖z‖) * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm _ j).trans hmvt_g') (norm_le_pi_norm v j)
            (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * (η₂ / ((m : ℝ) + 1) * ‖z‖ * ‖v‖) := by simp [mul_assoc]
      _ ≤ η₂ * ‖w‖ * ‖v‖ := by
          have hm_le : (m : ℝ) * (η₂ / ((m : ℝ) + 1)) ≤ η₂ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          calc (m : ℝ) * (η₂ / ((m : ℝ) + 1) * ‖z‖ * ‖v‖)
            _ = ((m : ℝ) * (η₂ / ((m : ℝ) + 1))) * ‖z‖ * ‖v‖ := by ring
            _ ≤ η₂ * ‖w‖ * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul hm_le hz_le (norm_nonneg _) hη₂_pos.le)
                  (norm_nonneg v)
  have hmvt_R := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := R) (f' := DR) (s := Metric.closedBall (0 : Fin m → ℝ) ‖w‖)
    (C := η₂ * ‖w‖)
    (fun z _ ↦ (hDR z).hasFDerivWithinAt)
    hDR_bound
    (convex_closedBall (0 : Fin m → ℝ) ‖w‖)
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  have hR0 : R 0 = 0 := by simp [R, vecDot_def]
  rw [sub_zero, hR0, sub_zero, Real.norm_eq_abs] at hmvt_R
  simpa [sq, mul_assoc] using hmvt_R

/-- Uniform two-variable Taylor remainder bound (`appendix.tex:394-399`): for every $p^\star \in
\Delta_m^\circ$ and $\varepsilon > 0$,
there exists $\delta > 0$ such that for all $q, r \in \Delta_m$ with $\|q - p^\star\| < \delta$
and $\|r - p^\star\| < \delta$,
$\bigl|D_\gamma^{\mathrm{TC}}(q \Vert r) - \frac{1}{2}(q - r)^{\mathsf T} H_{\gamma, r}(q - r)\bigr|
\le \varepsilon \|q - r\|_2^2$. -/
theorem uniform_twoVar_tcDivergence_taylor {p_star : Fin m → ℝ}
    (hp : p_star ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {q r : Fin m → ℝ}, q ∈ simplex m → r ∈ simplex m →
      ‖q - p_star‖ < δ → ‖r - p_star‖ < δ →
      |tcDivergence C γ (semiDualPotential C γ r r) q r -
        2⁻¹ * ∑ j, ∑ k, (q j - r j) *
          (localMetricH C γ r (semiDualPotential C γ r r) j k * (q k - r k))| ≤
        ε * l2NormSq (q - r) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p_star
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hp0 j
  have hp_min_le (j : Fin m) : p_min ≤ p_star j := Finset.inf'_le p_star (Finset.mem_univ j)
  obtain ⟨K_H, hKH_pos, hKH⟩ := exists_uniform_bound_localMetricH_self C hγ (half_pos hp_min_pos)
  obtain ⟨U, dU, hU_star, hU_grad, hU_strict, hdU_tang⟩ := exists_twoVarPotentialChart hp C hγ
  set u_star := semiDualPotential C γ p_star p_star
  let η₂ : ℝ := ε / (2 * ((m : ℝ) * (K_H + 1) ^ 2 + 1))
  have hη₂_pos : 0 < η₂ := by positivity
  obtain ⟨δ_A, hδA_pos, hbreg_bound⟩ :=
    exists_bregman_logPartitionA_remainder_le (p_star := p_star) (u_star := u_star) C hγ hη₂_pos
  let η₁ : ℝ := min (min (ε / (2 * ((m : ℝ) * (2 * K_H + 6) + 1)))
    (K_H / (2 * (m : ℝ) * γ⁻¹ + 1))) (1 / 2)
  have hη₁_pos : 0 < η₁ := by positivity
  have hU_diff_strict := hU_strict.isLittleO
  rw [Asymptotics.isLittleO_iff] at hU_diff_strict
  obtain ⟨δ_U, hδU_pos, hδU⟩ := Metric.eventually_nhds_iff.mp (hU_diff_strict hη₁_pos)
  obtain ⟨δ_grad, hδgrad_pos, hδgrad⟩ := Metric.eventually_nhds_iff.mp hU_grad
  have hU_cont_star := hU_strict.continuousAt
  rw [Metric.continuousAt_iff] at hU_cont_star
  obtain ⟨δ_Uc, hδUc_pos, hδUc⟩ := hU_cont_star (δ_A / 4) (by positivity)
  have hH_all : ∀ j k : Fin m, ∃ δ_jk > 0, ∀ {r : Fin m → ℝ}, r ∈ simplex m →
      dist r p_star < δ_jk →
      dist (localMetricH C γ r (semiDualPotential C γ r r) j k)
        (localMetricH C γ p_star (semiDualPotential C γ p_star p_star) j k) < η₁ / (m : ℝ) := by
    intro j k
    have hc : ContinuousWithinAt (fun r : Fin m → ℝ ↦
        localMetricH C γ r (semiDualPotential C γ r r) j k) (simplex m) p_star :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (continuousWithinAt_localMetricH_self hp C hγ) j) k
    exact Metric.continuousWithinAt_iff.1 hc (η₁ / (m : ℝ))
      (div_pos hη₁_pos (Nat.cast_pos.mpr (NeZero.pos m)))
  choose δ_Hmat hδH_pos hδH_spec using hH_all
  let δ_H : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : Fin m × Fin m ↦ δ_Hmat x.1 x.2
  have hδH_pos : 0 < δ_H := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ ↦ hδH_pos x.1 x.2
  let δ : ℝ := min (min (p_min / 2) (δ_A / 2)) (min (min (δ_U / 2) δ_grad) (min δ_Uc δ_H))
  refine ⟨δ, by positivity, fun {q r} hq_simp hr_simp hq_d hr_d ↦ ?_⟩
  have hq_pmin : ‖q - p_star‖ < p_min / 2 :=
    lt_of_lt_of_le hq_d ((min_le_left _ _).trans (min_le_left _ _))
  have hr_pmin : ‖r - p_star‖ < p_min / 2 :=
    lt_of_lt_of_le hr_d ((min_le_left _ _).trans (min_le_left _ _))
  have hr_dA : ‖r - p_star‖ < δ_A / 2 :=
    lt_of_lt_of_le hr_d ((min_le_left _ _).trans (min_le_right _ _))
  have hq_dU : ‖q - p_star‖ < δ_U / 2 :=
    lt_of_lt_of_le hq_d ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr_dU : ‖r - p_star‖ < δ_U / 2 :=
    lt_of_lt_of_le hr_d ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hq_dgrad : ‖q - p_star‖ < δ_grad :=
    lt_of_lt_of_le hq_d ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr_dgrad : ‖r - p_star‖ < δ_grad :=
    lt_of_lt_of_le hr_d ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hq_dUc : ‖q - p_star‖ < δ_Uc :=
    lt_of_lt_of_le hq_d ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_dUc : ‖r - p_star‖ < δ_Uc :=
    lt_of_lt_of_le hr_d ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_dH : ‖r - p_star‖ < δ_H :=
    lt_of_lt_of_le hr_d ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hq_eps : q ∈ interiorSimplexEps m (p_min / 2) := by
    refine mem_interiorSimplexEps_iff.2 ⟨fun j ↦ ?_, (mem_simplex_iff.1 hq_simp).2⟩
    have hj : |q j - p_star j| ≤ ‖q - p_star‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (q - p_star) j
    linarith [(abs_le.mp (hj.trans hq_pmin.le)).1, hp_min_le j]
  have hr_eps : r ∈ interiorSimplexEps m (p_min / 2) := by
    refine mem_interiorSimplexEps_iff.2 ⟨fun j ↦ ?_, (mem_simplex_iff.1 hr_simp).2⟩
    have hj : |r j - p_star j| ≤ ‖r - p_star‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (r - p_star) j
    linarith [(abs_le.mp (hj.trans hr_pmin.le)).1, hp_min_le j]
  have hq_int : q ∈ interiorSimplex m :=
    interiorSimplexEps_subset_interiorSimplex (half_pos hp_min_pos) hq_eps
  have hr_int : r ∈ interiorSimplex m :=
    interiorSimplexEps_subset_interiorSimplex (half_pos hp_min_pos) hr_eps
  have hrq_grad : gradLogPartitionA C γ r (U r q) = q := by
    have hd : dist (r, q) (p_star, p_star) < δ_grad := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; exact ⟨hr_dgrad, hq_dgrad⟩
    exact hδgrad hd (mem_simplex_iff.1 hr_simp).2 (mem_simplex_iff.1 hq_simp).2
  have hrr_grad : gradLogPartitionA C γ r (U r r) = r := by
    have hd : dist (r, r) (p_star, p_star) < δ_grad := by
      rw [Prod.dist_eq, sup_lt_iff, dist_eq_norm]; exact ⟨hr_dgrad, hr_dgrad⟩
    exact hδgrad hd (mem_simplex_iff.1 hr_simp).2 (mem_simplex_iff.1 hr_simp).2
  set u := U r q
  set ur := U r r
  set H_r := localMetricH C γ r (semiDualPotential C γ r r)
  set H_star := localMetricH C γ p_star u_star
  obtain ⟨c_r, hc_r⟩ := gradLogPartitionA_eq_implies_sub_const C hγ hr_int
    (hrr_grad.trans (gradLogPartitionA_semiDualPotential hr_int hr_int C hγ).symm)
  have hur_shift : ur = fun j ↦ semiDualPotential C γ r r j + c_r := by
    ext j; linarith [hc_r j]
  have hhess_ur_eq : hessianLogPartitionA C γ r ur = hessianLogPartitionA C γ r
      (semiDualPotential C γ r r) := by
    ext j k
    simp only [hessianLogPartitionA_apply, hur_shift]
    simp_rw [condSoftmax_add_const C hγ]
  have hanc : tcDivergence C γ (semiDualPotential C γ r r) q r =
      vecDot (u - ur) (q - r) -
        (logPartitionA C γ r u - logPartitionA C γ r ur - vecDot r (u - ur)) := by
    have h1 := tcDivergence_eq_anchor_bregman hq_int hr_int hr_int C hγ hrq_grad
    simp only [tcDivergence_self, zero_add] at h1
    have hlogA_ur : logPartitionA C γ r ur =
        logPartitionA C γ r (semiDualPotential C γ r r) + c_r := by
      have hterm (i : Fin m) :
          Real.log (∑ j, Real.exp ((ur j - C j i) / γ)) =
            Real.log (∑ j, Real.exp ((semiDualPotential C γ r r j - C j i) / γ)) + c_r / γ := by
        have hexp : ∑ j, Real.exp ((ur j - C j i) / γ) =
            Real.exp (c_r / γ) *
              ∑ j, Real.exp ((semiDualPotential C γ r r j - C j i) / γ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have huj : (ur j - C j i) / γ = c_r / γ + (semiDualPotential C γ r r j - C j i) / γ := by
            rw [hur_shift]; dsimp only; field_simp [hγ.ne']; ring
          rw [huj, Real.exp_add]
        have hden : 0 < ∑ j, Real.exp ((semiDualPotential C γ r r j - C j i) / γ) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
        rw [hexp, Real.log_mul (Real.exp_pos _).ne' hden.ne', Real.log_exp]; ring
      rw [logPartitionA_def, logPartitionA_def]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have hsum_c : γ * ∑ i, r i * (c_r / γ) = c_r := by
        have hsum1 : ∑ i, r i * (c_r / γ) = (c_r / γ) * ∑ i, r i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum1, (mem_simplex_iff.1 hr_simp).2, mul_one]; field_simp [hγ.ne']
      linarith
    have hdot_ur : vecDot ur (q - r) = vecDot (semiDualPotential C γ r r) (q - r) := by
      simp only [vecDot_def, hur_shift, Pi.sub_apply]
      have hterm (j : Fin m) :
          (semiDualPotential C γ r r j + c_r) * (q j - r j) =
            semiDualPotential C γ r r j * (q j - r j) + c_r * (q j - r j) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        (mem_simplex_iff.1 hq_simp).2, (mem_simplex_iff.1 hr_simp).2, sub_self, mul_zero, add_zero]
    have hdot_qr : vecDot (u - ur) (q - r) =
        vecDot (u - semiDualPotential C γ r r) (q - r) := by
      simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hsub : ∑ j, ur j * (q j - r j) = ∑ j, semiDualPotential C γ r r j * (q j - r j) := by
        simpa [vecDot_def] using hdot_ur
      rw [hsub]
    have hdot_r : vecDot r (u - ur) = vecDot r (u - semiDualPotential C γ r r) - c_r := by
      simp only [vecDot_def, hur_shift, Pi.sub_apply]
      have hterm (j : Fin m) :
          r j * (u j - (semiDualPotential C γ r r j + c_r)) =
            r j * (u j - semiDualPotential C γ r r j) - c_r * r j := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (mem_simplex_iff.1 hr_simp).2, mul_one]
    rw [← hdot_qr] at h1
    rw [h1, hlogA_ur, hdot_r]
    ring
  have hqr_tang : q - r ∈ tangentSpace m := sub_mem_tangentSpace hq_simp hr_simp
  have hu_lin1 : ‖u - ur - dU (0, q - r)‖ ≤ η₁ * ‖q - r‖ := by
    have hpair_dist : dist ((r, q), (r, r)) ((p_star, p_star), (p_star, p_star)) < δ_U := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
        dist_eq_norm, dist_eq_norm]
      refine ⟨⟨hr_dU.trans (half_lt_self hδU_pos), hq_dU.trans (half_lt_self hδU_pos)⟩,
        ⟨hr_dU.trans (half_lt_self hδU_pos), hr_dU.trans (half_lt_self hδU_pos)⟩⟩
    have hdiff_eq : ((r, q), (r, r)).1 - ((r, q), (r, r)).2 = (0, q - r) := by
      ext <;> simp
    have hst := hδU hpair_dist
    rw [hdiff_eq] at hst
    simpa using hst
  have hdU_eq : dU (0, q - r) = H_star.mulVec (q - r) := hdU_tang hqr_tang
  have hH_diff_bound : ‖H_r.mulVec (q - r) - H_star.mulVec (q - r)‖ ≤ η₁ * ‖q - r‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hη₁_pos.le (norm_nonneg _))]
    intro j
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin m, (H_r j k * (q - r) k - H_star j k * (q - r) k)‖
      _ ≤ ∑ k : Fin m, ‖(H_r j k - H_star j k) * (q - r) k‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_); rw [← sub_mul]
      _ ≤ ∑ _k : Fin m, (η₁ / (m : ℝ)) * ‖q - r‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          have hk_d := hδH_spec j k hr_simp (lt_of_lt_of_le (by rwa [dist_eq_norm])
            (Finset.inf'_le (fun x : Fin m × Fin m ↦ δ_Hmat x.1 x.2) (Finset.mem_univ (j, k))))
          rw [Real.dist_eq] at hk_d
          exact mul_le_mul hk_d.le (norm_le_pi_norm (q - r) k) (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * ((η₁ / (m : ℝ)) * ‖q - r‖) := by simp
      _ = η₁ * ‖q - r‖ := by
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
          field_simp [hm_ne]
  have hu_lin : ‖u - ur - H_r.mulVec (q - r)‖ ≤ 2 * η₁ * ‖q - r‖ := by
    have htri : u - ur - H_r.mulVec (q - r) =
        (u - ur - dU (0, q - r)) + (H_star.mulVec (q - r) - H_r.mulVec (q - r)) := by
      rw [hdU_eq]; ext j; simp
    rw [htri]
    calc ‖(u - ur - dU (0, q - r)) + (H_star.mulVec (q - r) - H_r.mulVec (q - r))‖
      _ ≤ ‖u - ur - dU (0, q - r)‖ + ‖H_star.mulVec (q - r) - H_r.mulVec (q - r)‖ :=
          norm_add_le _ _
      _ ≤ η₁ * ‖q - r‖ + η₁ * ‖q - r‖ := by
          rw [norm_sub_rev (H_star.mulVec (q - r))]; exact add_le_add hu_lin1 hH_diff_bound
      _ = 2 * η₁ * ‖q - r‖ := by ring
  have hη₁_le_a : η₁ ≤ ε / (2 * ((m : ℝ) * (2 * K_H + 6) + 1)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη₁_le_b : η₁ ≤ K_H / (2 * (m : ℝ) * γ⁻¹ + 1) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη₁_le_half : η₁ ≤ 1 / 2 := min_le_right _ _
  have hu_norm : ‖u - ur‖ ≤ (K_H + 1) * ‖q - r‖ := by
    have h1 : u - ur = (u - ur - H_r.mulVec (q - r)) + H_r.mulVec (q - r) := by ext j; simp
    rw [h1]
    calc ‖(u - ur - H_r.mulVec (q - r)) + H_r.mulVec (q - r)‖
      _ ≤ ‖u - ur - H_r.mulVec (q - r)‖ + ‖H_r.mulVec (q - r)‖ := norm_add_le _ _
      _ ≤ 2 * η₁ * ‖q - r‖ + K_H * ‖q - r‖ := add_le_add hu_lin (hKH hr_eps (q - r))
      _ = (2 * η₁ + K_H) * ‖q - r‖ := by ring
      _ ≤ (K_H + 1) * ‖q - r‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hη₁_le_half]) (norm_nonneg _)
  have hur_dA4 : ‖ur - u_star‖ < δ_A / 4 := by
    have hd : dist (r, r) (p_star, p_star) < δ_Uc := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm]; exact ⟨hr_dUc, hr_dUc⟩
    have h1 := hδUc hd
    rwa [hU_star, dist_eq_norm] at h1
  have hu_dA4 : ‖u - u_star‖ < δ_A / 4 := by
    have hd : dist (r, q) (p_star, p_star) < δ_Uc := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm]; exact ⟨hr_dUc, hq_dUc⟩
    have h1 := hδUc hd
    rwa [hU_star, dist_eq_norm] at h1
  have hw_dA : ‖u - ur‖ < δ_A / 2 := by
    have h1 : u - ur = (u - u_star) - (ur - u_star) := by ext j; simp
    calc ‖u - ur‖ ≤ ‖u - u_star‖ + ‖ur - u_star‖ := by rw [h1]; exact norm_sub_le _ _
      _ < δ_A / 4 + δ_A / 4 := add_lt_add hu_dA4 hur_dA4
      _ = δ_A / 2 := by ring
  have hbreg := hbreg_bound (u₀ := ur) hr_dA (by linarith) hw_dA
  rw [add_sub_cancel] at hbreg
  have hdot_le (a b : Fin m → ℝ) : |vecDot a b| ≤ (m : ℝ) * (‖a‖ * ‖b‖) := by
    simp only [vecDot_def]
    calc |∑ j : Fin m, a j * b j| ≤ ∑ j : Fin m, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j)
            (abs_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * (‖a‖ * ‖b‖) := by simp
  set z := H_r.mulVec (q - r)
  have hBz : (hessianLogPartitionA C γ r ur).mulVec z = q - r := by
    rw [hhess_ur_eq]
    have h3 : (hessianLogPartitionA C γ r (semiDualPotential C γ r r)).mulVec z =
        (γ⁻¹ • localCovarianceM C γ r (semiDualPotential C γ r r)).mulVec z := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, localCovarianceM_apply,
        smul_eq_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
    rw [h3]
    exact inv_smul_localCovarianceM_mulVec_localMetricH C hγ hr_int
      (semiDualPotential C γ r r) hqr_tang
  have hq_quad : (∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))) =
      ∑ j, ∑ k, z j * (hessianLogPartitionA C γ r ur j k * z k) := by
    have h1 : (∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))) =
        ∑ j, (q - r) j * z j :=
      symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C γ r _) (q - r)
    have h3 : (∑ j, ∑ k, z j * (hessianLogPartitionA C γ r ur j k * z k)) =
        ∑ j, z j * ((hessianLogPartitionA C γ r ur).mulVec z j) := by
      refine symm_quadraticForm_eq_dot_mulVec ?_ z
      ext j k
      have ht := congrFun (congrFun (localCovarianceM_transpose C γ r ur) j) k
      simp only [Matrix.transpose_apply, localCovarianceM_apply] at ht
      exact mul_left_cancel₀ hγ.ne' ht
    rw [h1, h3, hBz]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm1 : |vecDot (u - ur) (q - r) -
      ∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))| ≤
      (m : ℝ) * (2 * η₁) * ‖q - r‖ ^ 2 := by
    have heq : vecDot (u - ur) (q - r) - ∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k)) =
        vecDot (u - ur - z) (q - r) := by
      have h1 : (∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))) = ∑ j, (q - r) j * z j :=
        symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C γ r _) (q - r)
      rw [h1]
      simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    calc |vecDot (u - ur - z) (q - r)| ≤ (m : ℝ) * (‖u - ur - z‖ * ‖q - r‖) := hdot_le _ _
      _ ≤ (m : ℝ) * ((2 * η₁ * ‖q - r‖) * ‖q - r‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu_lin (norm_nonneg _)) (Nat.cast_nonneg m)
      _ = (m : ℝ) * (2 * η₁) * ‖q - r‖ ^ 2 := by ring
  have hterm2 : |(∑ j, ∑ k, (u - ur) j * (hessianLogPartitionA C γ r ur j k * (u - ur) k)) -
      ∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))| ≤
      (m : ℝ) * (2 * η₁) * (K_H + 2) * ‖q - r‖ ^ 2 := by
    rw [hq_quad]
    have hB_symm : ∀ a b : Fin m → ℝ,
        vecDot a ((hessianLogPartitionA C γ r ur).mulVec b) =
          vecDot b ((hessianLogPartitionA C γ r ur).mulVec a) := by
      intro a b
      simp only [vecDot_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have ht := congrFun (congrFun (localCovarianceM_transpose C γ r ur) j) k
      simp only [Matrix.transpose_apply, localCovarianceM_apply] at ht
      rw [mul_left_cancel₀ hγ.ne' ht]; ring
    have hquad_diff' :
        (∑ j, ∑ k, (u - ur) j * (hessianLogPartitionA C γ r ur j k * (u - ur) k)) -
          ∑ j, ∑ k, z j * (hessianLogPartitionA C γ r ur j k * z k) =
          vecDot (u - ur - z) (q - r) +
            vecDot (u - ur - z) ((hessianLogPartitionA C γ r ur).mulVec (u - ur)) := by
      have hq1 : (∑ j, ∑ k, (u - ur) j * (hessianLogPartitionA C γ r ur j k * (u - ur) k)) =
          vecDot (u - ur) ((hessianLogPartitionA C γ r ur).mulVec (u - ur)) := by
        simp [vecDot_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      have hq2 : (∑ j, ∑ k, z j * (hessianLogPartitionA C γ r ur j k * z k)) =
          vecDot z ((hessianLogPartitionA C γ r ur).mulVec z) := by
        simp [vecDot_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [hq1, hq2, hBz]
      have hsym := hB_symm z (u - ur)
      rw [hBz] at hsym
      simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hsym ⊢
      linarith
    have hBu_bound : ‖(hessianLogPartitionA C γ r ur).mulVec (u - ur)‖ ≤
        (K_H + 1) * ‖q - r‖ := by
      have heqB : (hessianLogPartitionA C γ r ur).mulVec (u - ur) =
          (q - r) + (hessianLogPartitionA C γ r ur).mulVec (u - ur - z) := by
        rw [← hBz, ← Matrix.mulVec_add]; congr 1; ext j; simp
      rw [heqB]
      have hcoeff_K : (m : ℝ) * γ⁻¹ * (2 * η₁) ≤ K_H := by
        calc (m : ℝ) * γ⁻¹ * (2 * η₁) ≤
              (m : ℝ) * γ⁻¹ * (2 * (K_H / (2 * (m : ℝ) * γ⁻¹ + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hη₁_le_b zero_le_two) (by positivity)
          _ ≤ K_H := by
              rw [show (m : ℝ) * γ⁻¹ * (2 * (K_H / (2 * (m : ℝ) * γ⁻¹ + 1))) =
                K_H * ((2 * (m : ℝ) * γ⁻¹) / (2 * (m : ℝ) * γ⁻¹ + 1)) by ring]
              have hfr : (2 * (m : ℝ) * γ⁻¹) / (2 * (m : ℝ) * γ⁻¹ + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              exact mul_le_of_le_one_right hKH_pos.le hfr
      calc ‖(q - r) + (hessianLogPartitionA C γ r ur).mulVec (u - ur - z)‖
        _ ≤ ‖q - r‖ + ‖(hessianLogPartitionA C γ r ur).mulVec (u - ur - z)‖ := norm_add_le _ _
        _ ≤ ‖q - r‖ + (m : ℝ) * γ⁻¹ * ‖u - ur - z‖ :=
            add_le_add le_rfl (hessianLogPartitionA_mulVec_norm_le C hγ hr_simp ur _)
        _ ≤ ‖q - r‖ + (m : ℝ) * γ⁻¹ * (2 * η₁ * ‖q - r‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_lin (by positivity))
        _ = (1 + (m : ℝ) * γ⁻¹ * (2 * η₁)) * ‖q - r‖ := by ring
        _ ≤ (K_H + 1) * ‖q - r‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hcoeff_K]) (norm_nonneg _)
    rw [hquad_diff']
    have hprod1 : ‖u - ur - z‖ * ‖q - r‖ ≤ (2 * η₁ * ‖q - r‖) * ‖q - r‖ :=
      mul_le_mul_of_nonneg_right hu_lin (norm_nonneg _)
    have hprod2 : ‖u - ur - z‖ * ‖(hessianLogPartitionA C γ r ur).mulVec (u - ur)‖ ≤
        (2 * η₁ * ‖q - r‖) * ((K_H + 1) * ‖q - r‖) :=
      mul_le_mul hu_lin hBu_bound (norm_nonneg _) (by positivity)
    calc |vecDot (u - ur - z) (q - r) +
            vecDot (u - ur - z) ((hessianLogPartitionA C γ r ur).mulVec (u - ur))|
      _ ≤ |vecDot (u - ur - z) (q - r)| +
            |vecDot (u - ur - z) ((hessianLogPartitionA C γ r ur).mulVec (u - ur))| :=
          abs_add_le _ _
      _ ≤ (m : ℝ) * (‖u - ur - z‖ * ‖q - r‖) +
            (m : ℝ) * (‖u - ur - z‖ * ‖(hessianLogPartitionA C γ r ur).mulVec (u - ur)‖) :=
          add_le_add (hdot_le _ _) (hdot_le _ _)
      _ ≤ (m : ℝ) * ((2 * η₁ * ‖q - r‖) * ‖q - r‖) +
            (m : ℝ) * ((2 * η₁ * ‖q - r‖) * ((K_H + 1) * ‖q - r‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hprod1 (Nat.cast_nonneg m))
            (mul_le_mul_of_nonneg_left hprod2 (Nat.cast_nonneg m))
      _ = (m : ℝ) * (2 * η₁) * (K_H + 2) * ‖q - r‖ ^ 2 := by ring
  have hnorm_l2 : ‖q - r‖ ^ 2 ≤ l2NormSq (q - r) := by
    have hle_sqrt : ‖q - r‖ ≤ Real.sqrt (l2NormSq (q - r)) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      have hj : (q - r) j ^ 2 ≤ l2NormSq (q - r) := by
        rw [l2NormSq_def]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      calc ‖(q - r) j‖ = Real.sqrt ((q - r) j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (l2NormSq (q - r)) := Real.sqrt_le_sqrt hj
    calc ‖q - r‖ ^ 2 ≤ Real.sqrt (l2NormSq (q - r)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
      _ = l2NormSq (q - r) := Real.sq_sqrt (l2NormSq_nonneg _)
  rw [hanc]
  set Q_r := ∑ j, ∑ k, (q j - r j) * (H_r j k * (q k - r k))
  set Q_u := ∑ j, ∑ k, (u - ur) j * (hessianLogPartitionA C γ r ur j k * (u - ur) k)
  set RemA := logPartitionA C γ r u - logPartitionA C γ r ur - vecDot r (u - ur) - 2⁻¹ * Q_u
  have hdecomp :
      vecDot (u - ur) (q - r) -
        (logPartitionA C γ r u - logPartitionA C γ r ur - vecDot r (u - ur)) - 2⁻¹ * Q_r =
      (vecDot (u - ur) (q - r) - Q_r) - RemA - 2⁻¹ * (Q_u - Q_r) := by
    dsimp only [RemA]; ring
  rw [hdecomp]
  have hcomb :
      |(vecDot (u - ur) (q - r) - Q_r) - RemA - 2⁻¹ * (Q_u - Q_r)| ≤
        ((m : ℝ) * (2 * η₁) * (K_H + 3) + η₂ * (K_H + 1) ^ 2) * ‖q - r‖ ^ 2 := by
    have hrem_sq : |RemA| ≤ η₂ * (K_H + 1) ^ 2 * ‖q - r‖ ^ 2 := by
      have hbreg' : |RemA| ≤ η₂ * ‖u - ur‖ ^ 2 := by
        rw [hrr_grad] at hbreg; exact hbreg
      calc |RemA| ≤ η₂ * ‖u - ur‖ ^ 2 := hbreg'
        _ ≤ η₂ * ((K_H + 1) * ‖q - r‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) hη₂_pos.le
        _ = η₂ * (K_H + 1) ^ 2 * ‖q - r‖ ^ 2 := by ring
    calc |(vecDot (u - ur) (q - r) - Q_r) - RemA - 2⁻¹ * (Q_u - Q_r)|
      _ ≤ |(vecDot (u - ur) (q - r) - Q_r) - RemA| + |2⁻¹ * (Q_u - Q_r)| := abs_sub _ _
      _ ≤ |vecDot (u - ur) (q - r) - Q_r| + |RemA| + 2⁻¹ * |Q_u - Q_r| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          linarith [abs_sub (vecDot (u - ur) (q - r) - Q_r) RemA]
      _ ≤ (m : ℝ) * (2 * η₁) * ‖q - r‖ ^ 2 + η₂ * (K_H + 1) ^ 2 * ‖q - r‖ ^ 2 +
            2⁻¹ * ((m : ℝ) * (2 * η₁) * (K_H + 2) * ‖q - r‖ ^ 2) := by
          linarith [hterm1, hrem_sq, hterm2]
      _ = ((m : ℝ) * (2 * η₁) * (2 + 2⁻¹ * K_H) + η₂ * (K_H + 1) ^ 2) * ‖q - r‖ ^ 2 := by ring
      _ ≤ ((m : ℝ) * (2 * η₁) * (K_H + 3) + η₂ * (K_H + 1) ^ 2) * ‖q - r‖ ^ 2 := by
          have hcoeff_le : (m : ℝ) * (2 * η₁) * (2 + 2⁻¹ * K_H) + η₂ * (K_H + 1) ^ 2 ≤
              (m : ℝ) * (2 * η₁) * (K_H + 3) + η₂ * (K_H + 1) ^ 2 := by
            have hm_nn : 0 ≤ (m : ℝ) * (2 * η₁) := by positivity
            have hle : (m : ℝ) * (2 * η₁) * (2 + 2⁻¹ * K_H) ≤
                (m : ℝ) * (2 * η₁) * (K_H + 3) :=
              mul_le_mul_of_nonneg_left (by linarith [hKH_pos]) hm_nn
            linarith
          exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
  have hconst_le : (m : ℝ) * (2 * η₁) * (K_H + 3) + η₂ * (K_H + 1) ^ 2 ≤ ε := by
    have h1 : (m : ℝ) * (2 * η₁) * (K_H + 3) ≤ ε / 2 := by
      have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hKH3_pos : 0 ≤ K_H + 3 := by linarith
      have hden1_ne : (m : ℝ) * (2 * K_H + 6) + 1 ≠ 0 := by positivity
      calc (m : ℝ) * (2 * η₁) * (K_H + 3) ≤
            (m : ℝ) * (2 * (ε / (2 * ((m : ℝ) * (2 * K_H + 6) + 1)))) * (K_H + 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη₁_le_a zero_le_two) hm_pos)
              hKH3_pos
        _ = (ε / 2) * (((m : ℝ) * (2 * K_H + 6)) / ((m : ℝ) * (2 * K_H + 6) + 1)) := by
            field_simp [hden1_ne]; ring
        _ ≤ ε / 2 := by
            have hfr : ((m : ℝ) * (2 * K_H + 6)) / ((m : ℝ) * (2 * K_H + 6) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            exact mul_le_of_le_one_right (by positivity) hfr
    have h2 : η₂ * (K_H + 1) ^ 2 ≤ ε / 2 := by
      dsimp only [η₂]
      have hden2_ne : (m : ℝ) * (K_H + 1) ^ 2 + 1 ≠ 0 := by positivity
      rw [show (ε / (2 * ((m : ℝ) * (K_H + 1) ^ 2 + 1))) * (K_H + 1) ^ 2 =
        (ε / 2) * (((K_H + 1) ^ 2) / ((m : ℝ) * (K_H + 1) ^ 2 + 1)) by
        field_simp [hden2_ne]]
      have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
      have hfr : ((K_H + 1) ^ 2) / ((m : ℝ) * (K_H + 1) ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq_le : (K_H + 1) ^ 2 ≤ (m : ℝ) * (K_H + 1) ^ 2 := by
          calc (K_H + 1) ^ 2 = 1 * (K_H + 1) ^ 2 := (one_mul _).symm
            _ ≤ (m : ℝ) * (K_H + 1) ^ 2 := mul_le_mul_of_nonneg_right hm_ge1 (sq_nonneg _)
        linarith
      exact mul_le_of_le_one_right (by positivity) hfr
    linarith
  calc |vecDot (u - ur) (q - r) - Q_r - RemA - 2⁻¹ * (Q_u - Q_r)|
    _ ≤ ((m : ℝ) * (2 * η₁) * (K_H + 3) + η₂ * (K_H + 1) ^ 2) * ‖q - r‖ ^ 2 := hcomb
    _ ≤ ε * ‖q - r‖ ^ 2 := mul_le_mul_of_nonneg_right hconst_le (sq_nonneg _)
    _ ≤ ε * l2NormSq (q - r) := mul_le_mul_of_nonneg_left hnorm_l2 hε.le

end UniformTwoVarTaylor

end Papers.arxiv_2610_30144

end

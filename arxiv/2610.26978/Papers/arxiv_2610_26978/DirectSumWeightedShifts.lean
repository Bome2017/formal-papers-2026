module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26978.InvertibleWeightedShifts

/-!
# Direct Sums of Bilateral Weighted Backward Shifts (`arXiv:2610.26978`, Section 4, Part 1)

This module formalizes Theorem 4.4 and the direct-sum finite-support and Cesàro density
infrastructure in Section 4 of Cui Wang and Ze-Hua Zhou, *Convex-cyclic and super convex-cyclic
weighted shifts*, `arXiv:2610.26978`
(`superconvex-cyclic_WZ_.tex`, lines 327–333):

1. **Coordinatewise polynomial evaluation (`evalRealPoly_prodMap_apply`)**: evaluation of a real
   polynomial $P \in \mathbb{R}[X]$ at $T_1 \oplus T_2$ (`T₁.prodMap T₂`).
2. **Theorem 4.4 (`convexCyclicityCriterion_prodMap_bilateralWeightedBackwardShift`,
   `isConvexCyclic_prodMap_bilateralWeightedBackwardShift`)**: convex-cyclicity of the direct sum
   $B_1 \oplus B_2$ (`B₁.prodMap B₂`) on $\ell^p(\mathbb{Z}, \mathbb{K}) \times
   \ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) under the four limit conditions on
   $(a_n)$ and $(b_n)$.
3. **Cesàro density and finite-support infrastructure**: helper lemmas (`pos_balancing_seq`,
   `dense_image_evalRealPoly_cesaroConvexPoly_finiteSupportSpan`,
   `exists_cesaro_ne_zero_smul_mem_open`, and finite-index span convergence lemmas) used in
   `Papers/arxiv_2610_26978/DirectSumSuperConvexCyclic.lean` to prove the four-limit Theorem 4.5.
-/

public section

open Filter Topology Polynomial
open scoped ENNReal
open Dynamics

namespace Papers.arxiv_2610_26978

section DirectSumWeightedShifts

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma real_weight_upper_bound_of_norm_bdd {w : ℤ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M) : ∃ M : ℝ, ∀ m : ℤ, w m ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M, fun m ↦ (le_abs_self (w m)).trans (by simpa only [RCLike.norm_ofReal] using hM m)⟩

private lemma norm_ofReal_eq_of_pos {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (m : ℤ) :
    ‖((w m : ℝ) : 𝕜)‖ = w m := by
  rw [RCLike.norm_ofReal, abs_of_pos (hw_pos m)]

private lemma fwd_prod_inv_nonneg {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (n : ℕ) (j : ℤ) :
    0 ≤ (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ :=
  inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)

private lemma inv_natCast_le_two_mul_inv {n N : ℕ} (hn : 1 ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 * n) :
    ((n : ℝ))⁻¹ ≤ 2 * ((N : ℝ))⁻¹ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hle : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN
  rw [inv_le_iff_one_le_mul₀ hn_pos, ← inv_mul_cancel₀ hN_pos.ne']
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private lemma prodMap_pow_apply {X₁ X₂ : Type*} [AddCommGroup X₁] [Module 𝕜 X₁]
    [TopologicalSpace X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) (n : ℕ) (x : X₁ × X₂) :
    ((T₁.prodMap T₂) ^ n) x = ((T₁ ^ n) x.1, (T₂ ^ n) x.2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      ih]
    rfl

/-- Evaluation of a real polynomial $P \in \mathbb{R}[X]$ at a direct-sum operator
`T₁.prodMap T₂` decomposes coordinatewise:
$$P(T_1 \oplus T_2)(x_1, x_2) = (P(T_1) x_1, P(T_2) x_2).$$ -/
theorem evalRealPoly_prodMap_apply {X₁ X₂ : Type*} [AddCommGroup X₁] [Module 𝕜 X₁]
    [TopologicalSpace X₁] [ContinuousAdd X₁] [ContinuousSMul 𝕜 X₁] [AddCommGroup X₂]
    [Module 𝕜 X₂] [TopologicalSpace X₂] [ContinuousAdd X₂] [ContinuousSMul 𝕜 X₂]
    (P : ℝ[X]) (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) (x : X₁ × X₂) :
    evalRealPoly P (T₁.prodMap T₂) x = (evalRealPoly P T₁ x.1, evalRealPoly P T₂ x.2) := by
  rw [evalRealPoly_apply_eq_sum, evalRealPoly_apply_eq_sum, evalRealPoly_apply_eq_sum]
  have h1 := map_sum (AddMonoidHom.fst X₁ X₂)
    (fun i : ℕ ↦ algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x) P.support
  have h2 := map_sum (AddMonoidHom.snd X₁ X₂)
    (fun i : ℕ ↦ algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x) P.support
  refine Prod.ext (h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    (h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  · change (algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x).1 = _
    rw [Prod.smul_fst, prodMap_pow_apply]
  · change (algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x).2 = _
    rw [Prod.smul_snd, prodMap_pow_apply]

private lemma tendsto_bwd_all_indices_of_tendsto_zero {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ∏ s ∈ Finset.range (N + 1), w (-(s : ℤ)))
      atTop (nhds 0)) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range n, w (j - (s : ℤ))) atTop (nhds 0) := by
  let q : ℕ := j.natAbs
  obtain ⟨C, _, hC⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le
    hw_pos (real_weight_upper_bound_of_norm_bdd hbdd) hneg_lb q
  have hshift_lim : Tendsto (fun n : ℕ ↦ (2 * C) *
      (((n + q : ℕ) : ℝ)⁻¹ * ∏ s ∈ Finset.range ((n + q) + 1), w (-(s : ℤ)))) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hlim.comp (tendsto_add_atTop_nat q)).const_mul (2 * C)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le))
    ((eventually_ge_atTop (q + 1)).mono fun n hn ↦ ?_) hshift_lim
  have hbwd := (hC (n + q) (by omega) j (Finset.mem_Icc.mpr (by omega))).1
  rw [Nat.add_sub_cancel] at hbwd
  have hinv := inv_natCast_le_two_mul_inv (n := n) (N := n + q) (by omega) (by omega) (by omega)
  exact (mul_le_mul hinv hbwd (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)
    (by positivity)).trans_eq (by ring)

/-- Propagate the forward weight-product convergence $N (\prod_{s=0}^N w_s)^{-1} \to 0$ from
index $0$ to every index $j \in \mathbb{Z}$ under a negative-index lower bound $w_r \ge m > 0$. -/
theorem tendsto_fwd_all_indices_of_tendsto_zero {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hneg_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) * (∏ s ∈ Finset.range (N + 1), w (s : ℤ))⁻¹)
      atTop (nhds 0)) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹)
      atTop (nhds 0) := by
  let q : ℕ := j.natAbs
  obtain ⟨C, _, hC⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le
    hw_pos (real_weight_upper_bound_of_norm_bdd hbdd) hneg_lb q
  have hshift_lim : Tendsto (fun n : ℕ ↦ C *
      (((n + q : ℕ) : ℝ) * (∏ s ∈ Finset.range ((n + q) + 1), w (s : ℤ))⁻¹)) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hlim.comp (tendsto_add_atTop_nat q)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    mul_nonneg (by positivity) (fwd_prod_inv_nonneg hw_pos _ _))
    ((eventually_ge_atTop (q + 1)).mono fun n hn ↦ ?_) hshift_lim
  have hfwd := (hC (n + q) (by omega) j (Finset.mem_Icc.mpr (by omega))).2
  rw [Nat.add_sub_cancel] at hfwd
  have hle : (n : ℝ) ≤ ((n + q : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n q
  exact (mul_le_mul hle hfwd (fwd_prod_inv_nonneg hw_pos _ _) (by positivity)).trans_eq (by ring)

/-- Density of $(I - B)(Z)$ when the forward weight products tend to $0$ at every index. -/
theorem dense_image_one_sub_of_fwd_all (hp : p ≠ ⊤) {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hfwd : ∀ j : ℤ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹)
        atTop (nhds 0)) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    Dense (⇑(1 - B) '' (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) := by
  have hw_ne : ∀ m : ℤ, ((w m : ℝ) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  refine dense_image_one_sub_finiteSupportSpan hp (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd fun j ↦
    ⟨fun k ↦ k + 1, ?_⟩
  simp_rw [norm_ofReal_eq_of_pos hw_pos]
  exact squeeze_zero (fun k ↦ fwd_prod_inv_nonneg hw_pos (k + 1) j)
    (fun k ↦ le_mul_of_one_le_left (fwd_prod_inv_nonneg hw_pos (k + 1) j)
      (Nat.one_le_cast.mpr (Nat.succ_pos k)))
    ((hfwd j).comp (tendsto_add_atTop_nat 1))

private lemma tendsto_evalRealPoly_cesaro_one_sub_of_bwd_tendsto {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hbwd : ∀ j : ℤ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range n, w (j - (s : ℤ))) atTop (nhds 0))
    {y : lp (fun _ : ℤ ↦ 𝕜) p}
    (hy : y ∈ ⇑(1 - bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) ''
      (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    Tendsto (fun k : ℕ ↦ evalRealPoly (cesaroConvexPoly (k + 1)) B y) atTop (nhds 0) := by
  intro B; rcases hy with ⟨z, hz, rfl⟩
  let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ ((evalRealPoly (cesaroConvexPoly (k + 1)) B).comp (1 - B)).toLinearMap
  refine tendsto_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (fun j ↦ ?_) hz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hinv : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbwd1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ *
      ∏ s ∈ Finset.range (k + 1), ‖((w (j - (s : ℤ)) : ℝ) : 𝕜)‖) atTop (nhds 0) := by
    simp_rw [norm_ofReal_eq_of_pos hw_pos]; exact (hbwd j).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le
      (fun m : ℤ ↦ (w m : 𝕜)) hbdd (k + 1) j)
    (by simpa only [add_zero] using hinv.add hbwd1)

private lemma tendsto_weightedShiftRightInverseOp_of_fwd_tendsto {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hfwd : ∀ j : ℤ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹)
        atTop (nhds 0))
    {z : lp (fun _ : ℤ ↦ 𝕜) p} (hz : z ∈ finiteSupportSpan 𝕜 p) :
    Tendsto (fun k : ℕ ↦ weightedShiftRightInverseOp (p := p)
      (fun m : ℤ ↦ (w m : 𝕜)) hbdd k (k + 1) z) atTop (nhds 0) := by
  let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
  let S_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) (fun m : ℤ ↦ (w m : 𝕜)) hbdd k (k + 1)
  refine tendsto_finiteSupportSpan_of_tendsto_lpBasisVec (A := S_lin) (fun j ↦ ?_) hz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hfwd1 : Tendsto (fun k : ℕ ↦ (1 + ‖B‖) * (((k + 1 : ℕ) : ℝ) *
      (∏ s ∈ Finset.range (k + 1), ‖((w (j + (s : ℤ) + 1) : ℝ) : 𝕜)‖)⁻¹)) atTop (nhds 0) := by
    simp_rw [norm_ofReal_eq_of_pos hw_pos]
    simpa only [mul_zero, Function.comp_def] using
      ((hfwd j).comp (tendsto_add_atTop_nat 1)).const_mul (1 + ‖B‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_) hfwd1
  have hj : j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (by omega)
  rw [← mul_assoc]
  exact norm_weightedShiftRightInverseOp_lpBasisVec_le hj (fun m : ℤ ↦ (w m : 𝕜)) hbdd (k + 1)

private lemma tendsto_evalRealPoly_weightedShiftRightInverseOp_of_fwd_tendsto {w : ℤ → ℝ}
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hfwd : ∀ j : ℤ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹)
        atTop (nhds 0))
    {z : lp (fun _ : ℤ ↦ 𝕜) p} (hz : z ∈ finiteSupportSpan 𝕜 p) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    Tendsto (fun k : ℕ ↦ evalRealPoly (cesaroConvexPoly (k + 1)) B
      (weightedShiftRightInverseOp (p := p) (fun m : ℤ ↦ (w m : 𝕜)) hbdd k (k + 1) z))
      atTop (nhds z) := by
  intro B
  have hw_ne : ∀ m : ℤ, ((w m : ℝ) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  let S_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) (fun m : ℤ ↦ (w m : 𝕜)) hbdd k (k + 1)
  let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ (evalRealPoly (cesaroConvexPoly (k + 1)) B).toLinearMap.comp (S_lin k)
  refine tendsto_self_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (fun j ↦ ?_) hz
  have hS_pow_lim :
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (k + 1), ‖((w (j + (s : ℤ) + 1) : ℝ) : 𝕜)‖)⁻¹)
        atTop (nhds 0) := by
    simp_rw [norm_ofReal_eq_of_pos hw_pos]
    exact squeeze_zero (fun k ↦ fwd_prod_inv_nonneg hw_pos (k + 1) j)
      (fun k ↦ le_mul_of_one_le_left (fwd_prod_inv_nonneg hw_pos (k + 1) j)
        (Nat.one_le_cast.mpr (Nat.succ_pos k)))
      ((hfwd j).comp (tendsto_add_atTop_nat 1))
  have hrem : Tendsto (fun k : ℕ ↦ truncatedForwardShiftPow p
      (fun m : ℤ ↦ (w m : 𝕜)) k (k + 1) (lpBasisVec p j)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hS_pow_lim.congr' ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_)
    have hj : j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (by omega)
    exact (norm_truncatedForwardShiftPow_lpBasisVec hj (fun m : ℤ ↦ (w m : 𝕜)) (k + 1)).symm
  have hdiff : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
      truncatedForwardShiftPow p (fun m : ℤ ↦ (w m : 𝕜)) k (k + 1) (lpBasisVec p j))
      atTop (nhds (lpBasisVec p j)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  refine hdiff.congr' ((eventually_ge_atTop j.natAbs).mono fun k hk ↦ ?_)
  have hj : j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (by omega)
  dsimp only [A, S_lin]; rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec hj
    (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd (Nat.succ_pos k)).symm

/-- **Theorem 4.4 (Convex-Cyclicity Criterion for $B_1 \oplus B_2$)**
(`superconvex-cyclic_WZ_.tex`, lines 327–333): let $B_1, B_2$ be bilateral weighted backward shifts
on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) with positive bounded weight sequences
$(a_n)_{n \in \mathbb{Z}}$ and $(b_n)_{n \in \mathbb{Z}}$ bounded below by $m > 0$ on negative
indices (in particular, when $B_1, B_2$ are invertible). If
$\lim_{n \to \infty} n^{-1}\prod_{s=0}^n a_{-s}
  = \lim_{n \to \infty} n(\prod_{s=0}^n a_s)^{-1} = 0$ and
$\lim_{n \to \infty} n^{-1}\prod_{s=0}^n b_{-s}
  = \lim_{n \to \infty} n(\prod_{s=0}^n b_s)^{-1} = 0$,
then $B_1 \oplus B_2$ (`B₁.prodMap B₂`) satisfies `ConvexCyclicityCriterion (B₁.prodMap B₂)`. -/
theorem convexCyclicityCriterion_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (a b : ℤ → ℝ) (ha_pos : ∀ m : ℤ, 0 < a m) (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (hb_pos : ∀ m : ℤ, 0 < b m) (hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((b m : ℝ) : 𝕜)‖ ≤ M)
    (hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ b r)
    (ha_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range (n + 1), a (-(s : ℤ)))
      atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    (hb_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range (n + 1), b (-(s : ℤ)))
      atTop (nhds 0))
    (hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0)) :
    let B₁ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    let B₂ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (b m : 𝕜)) hbbdd
    ConvexCyclicityCriterion (B₁.prodMap B₂) := by
  intro B₁ B₂
  have ha_bwd_all := tendsto_bwd_all_indices_of_tendsto_zero ha_pos habdd ha_lb ha_bwd
  have ha_fwd_all := tendsto_fwd_all_indices_of_tendsto_zero ha_pos habdd ha_lb ha_fwd
  have hb_bwd_all := tendsto_bwd_all_indices_of_tendsto_zero hb_pos hbbdd hb_lb hb_bwd
  have hb_fwd_all := tendsto_fwd_all_indices_of_tendsto_zero hb_pos hbbdd hb_lb hb_fwd
  let Z : Set (lp (fun _ : ℤ ↦ 𝕜) p) := finiteSupportSpan 𝕜 p
  let Y₁ : Set (lp (fun _ : ℤ ↦ 𝕜) p) := ⇑(1 - B₁) '' Z
  let Y₂ : Set (lp (fun _ : ℤ ↦ 𝕜) p) := ⇑(1 - B₂) '' Z
  have hY₁_dense : Dense Y₁ := dense_image_one_sub_of_fwd_all hp ha_pos habdd ha_fwd_all
  have hY₂_dense : Dense Y₂ := dense_image_one_sub_of_fwd_all hp hb_pos hbbdd hb_fwd_all
  have hZ_dense : Dense Z := dense_finiteSupportSpan hp
  let P : ℕ → ℝ[X] := fun k ↦ cesaroConvexPoly (k + 1)
  have hP (k : ℕ) : IsConvexPolynomial (P k) := isConvexPolynomial_cesaroConvexPoly (Nat.succ_pos k)
  let S : ℕ → lp (fun _ : ℤ ↦ 𝕜) p × lp (fun _ : ℤ ↦ 𝕜) p →
      lp (fun _ : ℤ ↦ 𝕜) p × lp (fun _ : ℤ ↦ 𝕜) p := fun k z ↦
    (weightedShiftRightInverseOp (p := p) (fun m : ℤ ↦ (a m : 𝕜)) habdd k (k + 1) z.1,
      weightedShiftRightInverseOp (p := p) (fun m : ℤ ↦ (b m : 𝕜)) hbbdd k (k + 1) z.2)
  rw [convexCyclicityCriterion_iff]
  refine ⟨Y₁ ×ˢ Y₂, Z ×ˢ Z, hY₁_dense.prod hY₂_dense, hZ_dense.prod hZ_dense, P, hP, S,
    ?_, ?_, ?_⟩
  · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩; simp_rw [evalRealPoly_prodMap_apply]
    rw [show (0 : lp (fun _ : ℤ ↦ 𝕜) p × lp (fun _ : ℤ ↦ 𝕜) p) = (0, 0) from rfl, Prod.tendsto_iff]
    exact ⟨tendsto_evalRealPoly_cesaro_one_sub_of_bwd_tendsto ha_pos habdd ha_bwd_all hy₁,
      tendsto_evalRealPoly_cesaro_one_sub_of_bwd_tendsto hb_pos hbbdd hb_bwd_all hy₂⟩
  · rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩; dsimp only [S]
    rw [show (0 : lp (fun _ : ℤ ↦ 𝕜) p × lp (fun _ : ℤ ↦ 𝕜) p) = (0, 0) from rfl, Prod.tendsto_iff]
    exact ⟨tendsto_weightedShiftRightInverseOp_of_fwd_tendsto ha_pos habdd ha_fwd_all hz₁,
      tendsto_weightedShiftRightInverseOp_of_fwd_tendsto hb_pos hbbdd hb_fwd_all hz₂⟩
  · rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩; dsimp only [S]; simp_rw [evalRealPoly_prodMap_apply]
    rw [Prod.tendsto_iff]
    exact ⟨tendsto_evalRealPoly_weightedShiftRightInverseOp_of_fwd_tendsto
        ha_pos habdd ha_fwd_all hz₁,
      tendsto_evalRealPoly_weightedShiftRightInverseOp_of_fwd_tendsto
        hb_pos hbbdd hb_fwd_all hz₂⟩

/-- **Theorem 4.4** (`superconvex-cyclic_WZ_.tex`, lines 327–333): under the hypotheses of
`convexCyclicityCriterion_prodMap_bilateralWeightedBackwardShift`, the direct sum $B_1 \oplus B_2$
is convex-cyclic. -/
theorem isConvexCyclic_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (a b : ℤ → ℝ) (ha_pos : ∀ m : ℤ, 0 < a m) (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (hb_pos : ∀ m : ℤ, 0 < b m) (hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((b m : ℝ) : 𝕜)‖ ≤ M)
    (hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ b r)
    (ha_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range (n + 1), a (-(s : ℤ)))
      atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    (hb_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ∏ s ∈ Finset.range (n + 1), b (-(s : ℤ)))
      atTop (nhds 0))
    (hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0)) :
    let B₁ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    let B₂ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (b m : 𝕜)) hbbdd
    IsConvexCyclic (B₁.prodMap B₂) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_prodMap_bilateralWeightedBackwardShift hp a b ha_pos habdd ha_lb
      hb_pos hbbdd hb_lb ha_bwd ha_fwd hb_bwd hb_fwd)

/-- Positive balancing sequence $\theta_k = \sqrt{\beta_k}/\sqrt{\alpha_k} + (2^k \alpha_k)^{-1}$
satisfying $\theta_k > 0$, $\theta_k \to 0$, $\theta_k \alpha_k \to 0$, and
$\theta_k^{-1} \beta_k \to 0$ whenever $\alpha_k \ge 1$, $\beta_k \ge 0$, $\beta_k \to 0$, and
$\alpha_k \beta_k \to 0$. -/
theorem pos_balancing_seq {α β : ℕ → ℝ} (hα : ∀ k, 1 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hβ_lim : Tendsto β atTop (nhds 0)) (hαβ_lim : Tendsto (fun k ↦ α k * β k) atTop (nhds 0)) :
    let θ : ℕ → ℝ := fun k ↦ Real.sqrt (β k) / Real.sqrt (α k) + ((2 : ℝ) ^ k * α k)⁻¹
    (∀ k, 0 < θ k) ∧
      Tendsto θ atTop (nhds 0) ∧
      Tendsto (fun k ↦ θ k * α k) atTop (nhds 0) ∧
      Tendsto (fun k ↦ (θ k)⁻¹ * β k) atTop (nhds 0) := by
  intro θ
  have hα_pos (k : ℕ) : 0 < α k := lt_of_lt_of_le zero_lt_one (hα k)
  have hsqrt_α_ge1 (k : ℕ) : 1 ≤ Real.sqrt (α k) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hα k)
  have hsqrt_α_pos (k : ℕ) : 0 < Real.sqrt (α k) := lt_of_lt_of_le zero_lt_one (hsqrt_α_ge1 k)
  have hinv_two : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  have hsqrt_β_lim : Tendsto (fun k ↦ Real.sqrt (β k)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hβ_lim
  have hsqrt_αβ_lim : Tendsto (fun k ↦ Real.sqrt (α k * β k)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hαβ_lim
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ Real.sqrt (β k) / Real.sqrt (α k) := by positivity
    have h2 : 0 < ((2 : ℝ) ^ k * α k)⁻¹ := inv_pos.mpr (mul_pos (by positivity) (hα_pos k))
    linarith
  · refine squeeze_zero (fun k ↦ by
      have h1 : 0 ≤ Real.sqrt (β k) / Real.sqrt (α k) := by positivity
      have h2 : 0 ≤ ((2 : ℝ) ^ k * α k)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg (by positivity) (hα_pos k).le)
      linarith) (fun k ↦ ?_) (by simpa only [add_zero] using hsqrt_β_lim.add hinv_two)
    dsimp only [θ]
    refine add_le_add ?_ ?_
    · exact div_le_self (Real.sqrt_nonneg _) (hsqrt_α_ge1 k)
    · rw [inv_le_inv₀ (mul_pos (by positivity) (hα_pos k)) (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (hα k)
  · have heq : (fun k ↦ θ k * α k) = fun k ↦ Real.sqrt (α k * β k) + ((2 : ℝ) ^ k)⁻¹ := by
      ext k
      dsimp only [θ]
      rw [add_mul]
      have h1 : Real.sqrt (β k) / Real.sqrt (α k) * α k = Real.sqrt (α k * β k) := by
        have hsq : α k = Real.sqrt (α k) * Real.sqrt (α k) :=
          (Real.mul_self_sqrt (hα_pos k).le).symm
        calc
          Real.sqrt (β k) / Real.sqrt (α k) * α k
            = Real.sqrt (β k) * ((Real.sqrt (α k))⁻¹ * (Real.sqrt (α k) * Real.sqrt (α k))) := by
              rw [div_eq_mul_inv, ← hsq, mul_assoc]
          _ = Real.sqrt (β k) * Real.sqrt (α k) := by
              rw [inv_mul_cancel_left₀ (hsqrt_α_pos k).ne']
          _ = Real.sqrt (α k * β k) := by
              rw [mul_comm, Real.sqrt_mul (hα_pos k).le]
      have h2 : ((2 : ℝ) ^ k * α k)⁻¹ * α k = ((2 : ℝ) ^ k)⁻¹ := by
        rw [mul_inv_rev, mul_comm (α k)⁻¹, mul_assoc, inv_mul_cancel₀ (hα_pos k).ne', mul_one]
      rw [h1, h2]
    rw [heq]
    simpa only [add_zero] using hsqrt_αβ_lim.add hinv_two
  · refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hsqrt_αβ_lim
    · have hθ_pos : 0 < θ k := by
        have h1 : 0 ≤ Real.sqrt (β k) / Real.sqrt (α k) := by positivity
        have h2 : 0 < ((2 : ℝ) ^ k * α k)⁻¹ := inv_pos.mpr (mul_pos (by positivity) (hα_pos k))
        linarith
      exact mul_nonneg (inv_nonneg.mpr hθ_pos.le) (hβ k)
    · rcases eq_or_lt_of_le (hβ k) with hβ0 | hβ_pos
      · rw [← hβ0, mul_zero, mul_zero, Real.sqrt_zero]
      · have hq_pos : 0 < Real.sqrt (β k) / Real.sqrt (α k) :=
          div_pos (Real.sqrt_pos.mpr hβ_pos) (hsqrt_α_pos k)
        have hq_le : Real.sqrt (β k) / Real.sqrt (α k) ≤ θ k := by
          dsimp only [θ]
          have h2 : 0 < ((2 : ℝ) ^ k * α k)⁻¹ := inv_pos.mpr (mul_pos (by positivity) (hα_pos k))
          linarith
        have hinv_le : (θ k)⁻¹ ≤ Real.sqrt (α k) / Real.sqrt (β k) := by
          rw [← inv_div]
          exact inv_anti₀ hq_pos hq_le
        calc
          (θ k)⁻¹ * β k ≤ (Real.sqrt (α k) / Real.sqrt (β k)) * β k :=
            mul_le_mul_of_nonneg_right hinv_le (hβ k)
          _ = Real.sqrt (α k * β k) := by
            have hsq : β k = Real.sqrt (β k) * Real.sqrt (β k) := (Real.mul_self_sqrt (hβ k)).symm
            calc
              Real.sqrt (α k) / Real.sqrt (β k) * β k
                = Real.sqrt (α k) *
                    ((Real.sqrt (β k))⁻¹ * (Real.sqrt (β k) * Real.sqrt (β k))) := by
                  rw [div_eq_mul_inv, ← hsq, mul_assoc]
              _ = Real.sqrt (α k) * Real.sqrt (β k) := by
                  rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hβ_pos).ne']
              _ = Real.sqrt (α k * β k) := (Real.sqrt_mul (hα_pos k).le (β k)).symm

private lemma bilateralWeightedBackwardShift_mem_finiteSupportSpan {w : ℤ → 𝕜}
    {hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M} {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ finiteSupportSpan 𝕜 p) :
    bilateralWeightedBackwardShift p w hbdd z ∈ finiteSupportSpan 𝕜 p := by
  rw [finiteSupportSpan_def] at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [bilateralWeightedBackwardShift_lpBasisVec]
    exact Submodule.smul_mem _ _ (lpBasisVec_mem_finiteSupportSpan _)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private lemma bilateralWeightedBackwardShift_pow_mem_finiteSupportSpan {w : ℤ → 𝕜}
    {hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M} (n : ℕ) {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ finiteSupportSpan 𝕜 p) :
    (bilateralWeightedBackwardShift p w hbdd ^ n) z ∈ finiteSupportSpan 𝕜 p := by
  induction n with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact bilateralWeightedBackwardShift_mem_finiteSupportSpan ih

/-- Finite-support invariance under real polynomial evaluation of a bilateral weighted backward
shift. -/
theorem evalRealPoly_bilateralWeightedBackwardShift_mem_finiteSupportSpan {w : ℤ → 𝕜}
    {hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M} (P : ℝ[X]) {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ finiteSupportSpan 𝕜 p) :
    evalRealPoly P (bilateralWeightedBackwardShift p w hbdd) z ∈ finiteSupportSpan 𝕜 p := by
  rw [evalRealPoly_apply_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact bilateralWeightedBackwardShift_pow_mem_finiteSupportSpan i hz

/-- Real polynomial evaluation $P(T)$ commutes with $I - T$. -/
theorem evalRealPoly_comm_one_sub {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    (P : ℝ[X]) (T : X →L[𝕜] X) (x : X) :
    evalRealPoly P T ((1 - T) x) = (1 - T) (evalRealPoly P T x) := by
  change (evalRealPoly P T * (1 - T)) x = ((1 - T) * evalRealPoly P T) x
  have hcomm : evalRealPoly P T * (1 - T) = (1 - T) * evalRealPoly P T := by
    rw [evalRealPoly_eq_aeval]
    have h1 : (1 - T : X →L[𝕜] X) = Polynomial.aeval T (1 - Polynomial.X : 𝕜[X]) := by
      simp
    rw [h1, ← map_mul, ← map_mul, mul_comm]
  rw [hcomm]

private lemma prod_range_shift_mul {w : ℤ → 𝕜} (j : ℤ) (r m : ℕ) :
    (∏ s ∈ Finset.range m, w (j + (((r + 1) * m : ℕ) : ℤ) - (s : ℤ))) =
      ∏ s ∈ Finset.range m, w (j + ((r * m : ℕ) : ℤ) + (s : ℤ) + 1) := by
  have h1 : ∀ s ∈ Finset.range m,
      w (j + (((r + 1) * m : ℕ) : ℤ) - (s : ℤ)) =
        w (j + ((r * m : ℕ) : ℤ) + ((m - 1 - s : ℕ) : ℤ) + 1) := fun s hs ↦ by
    have hsm : s < m := Finset.mem_range.mp hs
    congr 1
    have hsub : ((m - 1 - s : ℕ) : ℤ) = (m : ℤ) - 1 - (s : ℤ) := by omega
    rw [hsub]
    push_cast
    ring
  rw [Finset.prod_congr rfl h1]
  exact Finset.prod_range_reflect
    (fun t : ℕ ↦ w (j + ((r * m : ℕ) : ℤ) + (t : ℤ) + 1)) m

/-- Density of $P_m(B)(Z)$ for every Cesàro convex polynomial $P_m$ ($m \ge 1$) when the forward
weight products tend to $0$ at every index. -/
theorem dense_image_evalRealPoly_cesaroConvexPoly_finiteSupportSpan (hp : p ≠ ⊤)
    {w : ℤ → ℝ} (hw_pos : ∀ r : ℤ, 0 < w r) (hbdd : ∃ M : ℝ, ∀ r : ℤ, ‖((w r : ℝ) : 𝕜)‖ ≤ M)
    (hfwd : ∀ j : ℤ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹)
        atTop (nhds 0))
    {m : ℕ} (hm : 1 ≤ m) :
    let B := bilateralWeightedBackwardShift p (fun r : ℤ ↦ (w r : 𝕜)) hbdd
    Dense (⇑(evalRealPoly (cesaroConvexPoly m) B) ''
      (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) := by
  intro B
  let wk : ℤ → 𝕜 := fun r ↦ (w r : 𝕜)
  have hwk_ne : ∀ r : ℤ, wk r ≠ 0 := fun r ↦ RCLike.ofReal_ne_zero.mpr (hw_pos r).ne'
  let R : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p := evalRealPoly (cesaroConvexPoly m) B
  let img : Submodule 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) := (finiteSupportSpan 𝕜 p).map R.toLinearMap
  change Dense (img : Set (lp (fun _ : ℤ ↦ 𝕜) p))
  have hm_ne : ((m : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hR_one_sub (v : lp (fun _ : ℤ ↦ 𝕜) p) :
      R (((m : ℝ) : 𝕜) • (1 - B) v) = (1 - B ^ m) v := by
    dsimp only [R]
    rw [map_smul]
    change ((m : ℝ) : 𝕜) • ((evalRealPoly (cesaroConvexPoly m) B * (1 - B)) v) = (1 - B ^ m) v
    rw [evalRealPoly_cesaroConvexPoly_mul_one_sub]
    simp only [RCLike.ofReal_inv, smul_apply, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  have he_mem (j : ℤ) : (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) ∈ img.topologicalClosure := by
    let u : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun r ↦
      (∏ s ∈ Finset.range (r * m), (wk (j + (s : ℤ) + 1))⁻¹) •
        lpBasisVec p (j + ((r * m : ℕ) : ℤ))
    have hstep (r : ℕ) : (1 - B ^ m) (-u (r + 1)) = u r - u (r + 1) := by
      rw [map_neg, sub_apply, one_apply_eq_self, neg_sub]
      dsimp only [u]
      rw [map_smul, bilateralWeightedBackwardShift_pow_lpBasisVec, smul_smul]
      have hidx : j + (((r + 1) * m : ℕ) : ℤ) - (m : ℤ) = j + ((r * m : ℕ) : ℤ) := by
        push_cast; ring
      have hsplit : (r + 1) * m = r * m + m := by ring
      have hprod_eq :
          (∏ s ∈ Finset.range m, (wk (j + ((r * m + s : ℕ) : ℤ) + 1))⁻¹) *
            (∏ s ∈ Finset.range m, wk (j + (((r + 1) * m : ℕ) : ℤ) - (s : ℤ))) = 1 := by
        rw [prod_range_shift_mul, Finset.prod_inv_distrib]
        have hcongr :
            (∏ s ∈ Finset.range m, wk (j + ((r * m + s : ℕ) : ℤ) + 1)) =
              ∏ s ∈ Finset.range m, wk (j + ((r * m : ℕ) : ℤ) + (s : ℤ) + 1) :=
          Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring_nf
        rw [hcongr]
        exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hwk_ne _)
      rw [hsplit] at hprod_eq
      change ((∏ s ∈ Finset.range ((r + 1) * m), (wk (j + (s : ℤ) + 1))⁻¹) *
          ∏ s ∈ Finset.range m, wk (j + (((r + 1) * m : ℕ) : ℤ) - (s : ℤ))) •
          lpBasisVec p (j + (((r + 1) * m : ℕ) : ℤ) - (m : ℤ)) -
          (∏ s ∈ Finset.range ((r + 1) * m), (wk (j + (s : ℤ) + 1))⁻¹) •
            lpBasisVec p (j + (((r + 1) * m : ℕ) : ℤ)) =
        (∏ s ∈ Finset.range (r * m), (wk (j + (s : ℤ) + 1))⁻¹) •
          lpBasisVec p (j + ((r * m : ℕ) : ℤ)) -
          (∏ s ∈ Finset.range ((r + 1) * m), (wk (j + (s : ℤ) + 1))⁻¹) •
            lpBasisVec p (j + (((r + 1) * m : ℕ) : ℤ))
      rw [hidx, hsplit, Finset.prod_range_add, mul_assoc, hprod_eq, mul_one]
    have htel (L : ℕ) :
        (1 - B ^ m) (∑ r ∈ Finset.range L, -u (r + 1)) =
          (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - u L := by
      rw [map_sum, Finset.sum_congr rfl fun r _ ↦ hstep r, Finset.sum_range_sub' u L]
      dsimp only [u]
      simp
    have hu_lim : Tendsto (fun L : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - u L)
        atTop (nhds (lpBasisVec p j)) := by
      have hinv_all :
          Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹) atTop (nhds 0) :=
        squeeze_zero' (Eventually.of_forall fun n ↦ fwd_prod_inv_nonneg hw_pos n j)
          ((eventually_ge_atTop 1).mono fun n hn ↦
            le_mul_of_one_le_left (fwd_prod_inv_nonneg hw_pos n j) (Nat.one_le_cast.mpr hn))
          (hfwd j)
      have hmul_top : Tendsto (fun L : ℕ ↦ L * m) atTop atTop :=
        tendsto_atTop_mono (fun L ↦ Nat.le_mul_of_pos_right L (by omega)) tendsto_id
      have hu0 : Tendsto u atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (hinv_all.comp hmul_top).congr fun L ↦ ?_
        dsimp only [u, Function.comp_def, wk]
        rw [norm_smul, norm_lpBasisVec, mul_one, norm_prod]
        simp_rw [norm_inv, norm_ofReal_eq_of_pos hw_pos]
        rw [Finset.prod_inv_distrib]
      simpa only [sub_zero] using tendsto_const_nhds.sub hu0
    refine mem_closure_of_tendsto hu_lim (Eventually.of_forall fun L ↦ ?_)
    let v : lp (fun _ : ℤ ↦ 𝕜) p := ∑ r ∈ Finset.range L, -u (r + 1)
    have hv_mem : v ∈ finiteSupportSpan 𝕜 p :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.neg_mem _
        (Submodule.smul_mem _ _ (lpBasisVec_mem_finiteSupportSpan _))
    have h1B_mem : ((m : ℝ) : 𝕜) • (1 - B) v ∈ finiteSupportSpan 𝕜 p := by
      refine Submodule.smul_mem _ _ ?_
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.sub_mem _ hv_mem (bilateralWeightedBackwardShift_mem_finiteSupportSpan hv_mem)
    exact ⟨((m : ℝ) : 𝕜) • (1 - B) v, h1B_mem, (hR_one_sub v).trans (htel L)⟩
  have hspan_sub :
      (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p)) ⊆
        closure (img : Set (lp (fun _ : ℤ ↦ 𝕜) p)) := by
    rw [← img.topologicalClosure_coe]
    change finiteSupportSpan 𝕜 p ≤ img.topologicalClosure
    rw [finiteSupportSpan_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact he_mem j
  intro x
  exact closure_minimal hspan_sub isClosed_closure (dense_finiteSupportSpan hp x)

omit [Fact (1 ≤ p)] in
/-- Every vector in `finiteSupportSpan 𝕜 p` lies in the span of `{lpBasisVec p j : |j| ≤ q}` for
some `q : ℕ`. -/
theorem exists_Icc_bound_of_mem_finiteSupportSpan {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ finiteSupportSpan 𝕜 p) :
    ∃ q : ℕ, z ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) := by
  rw [finiteSupportSpan_def] at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    refine ⟨j.natAbs, Submodule.subset_span ⟨j, ?_, rfl⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega))
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨q₁, hx⟩ ⟨q₂, hy⟩
    refine ⟨max q₁ q₂, Submodule.add_mem _ ?_ ?_⟩
    · refine Submodule.span_mono (Set.image_mono ?_) hx
      intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢
      omega
    · refine Submodule.span_mono (Set.image_mono ?_) hy
      intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢
      omega
  · rintro c x _ ⟨q, hx⟩
    exact ⟨q, Submodule.smul_mem _ c hx⟩

/-- Convergence to $0$ on the span of `{lpBasisVec p j : |j| ≤ q}` from basis convergence. -/
theorem tendsto_span_Icc_of_basis {q : ℕ}
    {A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hA : ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      Tendsto (fun k : ℕ ↦ A k (lpBasisVec p j)) atTop (nhds 0))
    {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ))) :
    Tendsto (fun k : ℕ ↦ A k z) atTop (nhds 0) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, hj, rfl⟩
    exact hA j (Finset.mem_coe.mp hj)
  · simp only [map_zero]; exact tendsto_const_nhds
  · intro x y _ _ hx hy; simpa only [map_add, add_zero] using hx.add hy
  · intro c x _ hx; simpa only [map_smul, smul_zero] using hx.const_smul c

/-- Convergence to the identity on the span of `{lpBasisVec p j : |j| ≤ q}` from basis
convergence. -/
theorem tendsto_self_span_Icc_of_basis {q : ℕ}
    {A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hA : ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      Tendsto (fun k : ℕ ↦ A k (lpBasisVec p j)) atTop (nhds (lpBasisVec p j)))
    {z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hz : z ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ))) :
    Tendsto (fun k : ℕ ↦ A k z) atTop (nhds z) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, hj, rfl⟩
    exact hA j (Finset.mem_coe.mp hj)
  · simp only [map_zero]; exact tendsto_const_nhds
  · intro x y _ _ hx hy; simpa only [map_add] using hx.add hy
  · intro c x _ hx; simpa only [map_smul] using hx.const_smul c

/-- Norm-product convergence to $0$ on the span of `{lpBasisVec p j : |j| ≤ q}` from pairwise
basis norm-product convergence. -/
theorem tendsto_mul_norm_span_Icc_of_basis {q : ℕ}
    {A C : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hAC : ∀ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      Tendsto (fun k : ℕ ↦ ‖A k (lpBasisVec p h)‖ * ‖C k (lpBasisVec p j)‖) atTop (nhds 0))
    {u z : lp (fun _ : ℤ ↦ 𝕜) p}
    (hu : u ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)))
    (hz : z ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ))) :
    Tendsto (fun k : ℕ ↦ ‖A k u‖ * ‖C k z‖) atTop (nhds 0) := by
  have hleft (h : ℤ) (hh : h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ)) :
      Tendsto (fun k : ℕ ↦ ‖A k (lpBasisVec p h)‖ * ‖C k z‖) atTop (nhds 0) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, hj, rfl⟩
      exact hAC h hh j (Finset.mem_coe.mp hj)
    · simp only [map_zero, norm_zero, mul_zero]; exact tendsto_const_nhds
    · intro x y _ _ hx hy
      refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
        (by simpa only [add_zero] using hx.add hy)
      calc
        ‖A k (lpBasisVec p h)‖ * ‖C k (x + y)‖
          ≤ ‖A k (lpBasisVec p h)‖ * (‖C k x‖ + ‖C k y‖) := by
            rw [map_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = ‖A k (lpBasisVec p h)‖ * ‖C k x‖ + ‖A k (lpBasisVec p h)‖ * ‖C k y‖ := by ring
    · intro c x _ hx
      have hcongr : (fun k ↦ ‖A k (lpBasisVec p h)‖ * ‖C k (c • x)‖) =
          fun k ↦ ‖c‖ * (‖A k (lpBasisVec p h)‖ * ‖C k x‖) := by
        ext k; rw [map_smul, norm_smul]; ring
      rw [hcongr]
      simpa only [mul_zero] using hx.const_mul ‖c‖
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨h, hh, rfl⟩
    exact hleft h (Finset.mem_coe.mp hh)
  · simp only [map_zero, norm_zero, zero_mul]; exact tendsto_const_nhds
  · intro x y _ _ hx hy
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [add_zero] using hx.add hy)
    calc
      ‖A k (x + y)‖ * ‖C k z‖
        ≤ (‖A k x‖ + ‖A k y‖) * ‖C k z‖ := by
          rw [map_add]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = ‖A k x‖ * ‖C k z‖ + ‖A k y‖ * ‖C k z‖ := by ring
  · intro c x _ hx
    have hcongr : (fun k ↦ ‖A k (c • x)‖ * ‖C k z‖) =
        fun k ↦ ‖c‖ * (‖A k x‖ * ‖C k z‖) := by
      ext k; rw [map_smul, norm_smul]; ring
    rw [hcongr]
    simpa only [mul_zero] using hx.const_mul ‖c‖

/-- First-stage Cesàro witness for Theorem 4.5: given nonempty open sets $U, V$ in
$\ell^p(\mathbb{Z}, \mathbb{K})$, there exist $m \ge 1$, a nonzero scalar $\mu \in \mathbb{K}$,
and $u \in Z$ such that $(I - B) u \in U$ and $\mu P_m(B)(I - B) u \in V$. -/
theorem exists_cesaro_ne_zero_smul_mem_open (hp : p ≠ ⊤)
    {a : ℤ → ℝ} (ha_pos : ∀ m : ℤ, 0 < a m)
    (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (ha_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    {U V : Set (lp (fun _ : ℤ ↦ 𝕜) p)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hV : IsOpen V) (hVne : V.Nonempty) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    ∃ m : ℕ, 1 ≤ m ∧ ∃ μ : 𝕜, μ ≠ 0 ∧
      ∃ u ∈ finiteSupportSpan 𝕜 p,
        (1 - B) u ∈ U ∧ μ • evalRealPoly (cesaroConvexPoly m) B ((1 - B) u) ∈ V := by
  intro B
  have ha_fwd_all := tendsto_fwd_all_indices_of_tendsto_zero ha_pos habdd ha_lb ha_fwd
  let Z : Set (lp (fun _ : ℤ ↦ 𝕜) p) := finiteSupportSpan 𝕜 p
  let Y : Set (lp (fun _ : ℤ ↦ 𝕜) p) := ⇑(1 - B) '' Z
  have hY_dense : Dense Y := dense_image_one_sub_of_fwd_all hp ha_pos habdd ha_fwd_all
  have hZ_dense : Dense Z := dense_finiteSupportSpan hp
  obtain ⟨y, hyU, ⟨u₀, hu₀, rfl⟩⟩ := hY_dense.inter_open_nonempty U hU hUne
  obtain ⟨z, hzV, hzZ⟩ := hZ_dense.inter_open_nonempty V hV hVne
  obtain ⟨q₁, hu₀_q⟩ := exists_Icc_bound_of_mem_finiteSupportSpan hu₀
  obtain ⟨q₂, hz_q⟩ := exists_Icc_bound_of_mem_finiteSupportSpan hzZ
  let q : ℕ := max q₁ q₂
  have hu₀_span : u₀ ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega) hu₀_q
  have hz_span : z ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega) hz_q
  obtain ⟨C, hC1, hC⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le
    ha_pos (real_weight_upper_bound_of_norm_bdd habdd) ha_lb q
  let M : ℕ → ℕ := fun k ↦ k + q + 1
  let A_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ ((evalRealPoly (cesaroConvexPoly (k + 1)) B).comp (1 - B)).toLinearMap
  let S_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) (fun r : ℤ ↦ (a r : 𝕜)) habdd q (k + 1)
  have hS_lim : Tendsto (fun k : ℕ ↦ S_lin k z) atTop (nhds 0) := by
    refine tendsto_span_Icc_of_basis (q := q) (A := S_lin) (fun j hj ↦ ?_) hz_span
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ (1 + ‖B‖) * (((k + 1 : ℕ) : ℝ) *
        (∏ s ∈ Finset.range (k + 1), a (j + (s : ℤ) + 1))⁻¹)) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((ha_fwd_all j).comp (tendsto_add_atTop_nat 1)).const_mul (1 + ‖B‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    have hle := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hj
      (fun r : ℤ ↦ (a r : 𝕜)) habdd (k + 1)
    simp_rw [norm_ofReal_eq_of_pos ha_pos] at hle
    exact hle.trans_eq (by ring)
  have hAS_lim : Tendsto (fun k : ℕ ↦ ‖A_lin k u₀‖ * ‖S_lin k z‖) atTop (nhds 0) := by
    refine tendsto_mul_norm_span_Icc_of_basis (q := q) (A := A_lin) (C := S_lin)
      (fun h hh j hj ↦ ?_) hu₀_span hz_span
    have hinv_M : Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹)
        atTop (nhds 0) := by
      have hfwd_M := ha_fwd.comp (tendsto_add_atTop_nat (q + 1))
      refine squeeze_zero (fun _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le))
        (fun k ↦ ?_) hfwd_M
      have h1 : (1 : ℝ) ≤ ((M k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by dsimp [M]; omega)
      exact le_mul_of_one_le_left (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le)) h1
    have hprod_M : Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹) atTop (nhds 0) :=
      ha_prod.comp (tendsto_add_atTop_nat (q + 1))
    have hdom : Tendsto (fun k : ℕ ↦ (1 + ‖B‖) * C *
        ((∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹ +
          C * ((∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) *
            (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹))) atTop (nhds 0) := by
      have h0 := hinv_M.add (by simpa only [mul_zero] using hprod_M.const_mul C)
      rw [add_zero] at h0
      simpa only [mul_zero] using h0.const_mul ((1 + ‖B‖) * C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop q).mono fun k hk ↦ ?_) hdom
    have hMk : 2 * q + 1 ≤ M k := by dsimp [M]; omega
    have hsub : M k - q = k + 1 := by dsimp [M]; omega
    have hbwd := (hC (M k) hMk h hh).1
    have hfwd' := (hC (M k) hMk j hj).2
    rw [hsub] at hbwd hfwd'
    have hA_le := norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le (p := p)
      (fun r : ℤ ↦ (a r : 𝕜)) habdd (k + 1) h
    have hS_le := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hj
      (fun r : ℤ ↦ (a r : 𝕜)) habdd (k + 1)
    simp_rw [norm_ofReal_eq_of_pos ha_pos] at hA_le hS_le
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h1 : ‖A_lin k (lpBasisVec p h)‖ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ *
        (1 + C * ∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) := by
      calc
        ‖A_lin k (lpBasisVec p h)‖
          ≤ (((k + 1 : ℕ) : ℝ))⁻¹ + (((k + 1 : ℕ) : ℝ))⁻¹ *
              ∏ s ∈ Finset.range (k + 1), a (h - (s : ℤ)) := hA_le
        _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ + (((k + 1 : ℕ) : ℝ))⁻¹ *
              (C * ∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hbwd (by positivity)) _
        _ = (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + C * ∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) := by
            ring
    have h2 : ‖S_lin k (lpBasisVec p j)‖ ≤
        (1 + ‖B‖) * ((k + 1 : ℕ) : ℝ) * (C * (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹) :=
      hS_le.trans (mul_le_mul_of_nonneg_left hfwd' (by positivity))
    have h1_nonneg : 0 ≤ (((k + 1 : ℕ) : ℝ))⁻¹ *
        (1 + C * ∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) :=
      mul_nonneg (by positivity)
        (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans hC1)
          (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le)))
    calc
      ‖A_lin k (lpBasisVec p h)‖ * ‖S_lin k (lpBasisVec p j)‖
        ≤ ((((k + 1 : ℕ) : ℝ))⁻¹ * (1 + C * ∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ)))) *
            ((1 + ‖B‖) * ((k + 1 : ℕ) : ℝ) *
              (C * (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹)) :=
          mul_le_mul h1 h2 (norm_nonneg _) h1_nonneg
      _ = (1 + ‖B‖) * C * ((((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)) *
            ((∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹ +
              C * ((∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) *
                (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹))) := by ring
      _ = (1 + ‖B‖) * C *
            ((∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹ +
              C * ((∏ s ∈ Finset.range (M k + 1), a (-(s : ℤ))) *
                (∏ s ∈ Finset.range (M k + 1), a (s : ℤ))⁻¹)) := by
          rw [inv_mul_cancel₀ hk_ne, one_mul]
  have hPS_lim : Tendsto (fun k : ℕ ↦ evalRealPoly (cesaroConvexPoly (k + 1)) B (S_lin k z))
      atTop (nhds z) := by
    have ha_ne : ∀ r : ℤ, ((a r : ℝ) : 𝕜) ≠ 0 := fun r ↦ RCLike.ofReal_ne_zero.mpr (ha_pos r).ne'
    let E : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ (evalRealPoly (cesaroConvexPoly (k + 1)) B).toLinearMap.comp (S_lin k)
    refine tendsto_self_span_Icc_of_basis (q := q) (A := E) (fun j hj ↦ ?_) hz_span
    have hrem : Tendsto (fun k : ℕ ↦ truncatedForwardShiftPow p
        (fun r : ℤ ↦ (a r : 𝕜)) q (k + 1) (lpBasisVec p j)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (k + 1), a (j + (s : ℤ) + 1))⁻¹)
          atTop (nhds 0) :=
        squeeze_zero (fun k ↦ fwd_prod_inv_nonneg ha_pos (k + 1) j)
          (fun k ↦ le_mul_of_one_le_left (fwd_prod_inv_nonneg ha_pos (k + 1) j)
            (Nat.one_le_cast.mpr (Nat.succ_pos k)))
          ((ha_fwd_all j).comp (tendsto_add_atTop_nat 1))
      refine hinv.congr fun k ↦ ?_
      rw [norm_truncatedForwardShiftPow_lpBasisVec hj]
      simp_rw [norm_ofReal_eq_of_pos ha_pos]
    have hdiff : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
        truncatedForwardShiftPow p (fun r : ℤ ↦ (a r : 𝕜)) q (k + 1) (lpBasisVec p j))
        atTop (nhds (lpBasisVec p j)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem
    refine hdiff.congr fun k ↦ ?_
    dsimp only [E, S_lin]; rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    exact (evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec hj
      (fun r : ℤ ↦ (a r : 𝕜)) ha_ne habdd (Nat.succ_pos k)).symm
  let α : ℕ → ℝ := fun k ↦ ‖A_lin k u₀‖ + 1
  let β : ℕ → ℝ := fun k ↦ ‖S_lin k z‖
  have hβ_lim : Tendsto β atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mp hS_lim
  have hαβ_lim : Tendsto (fun k ↦ α k * β k) atTop (nhds 0) := by
    have heq : (fun k ↦ α k * β k) = fun k ↦ ‖A_lin k u₀‖ * ‖S_lin k z‖ + ‖S_lin k z‖ := by
      ext k; dsimp only [α, β]; ring
    rw [heq]; simpa only [add_zero] using hAS_lim.add hβ_lim
  obtain ⟨hθ_pos, _, hθα_lim, hθinvβ_lim⟩ :=
    pos_balancing_seq (α := α) (β := β) (fun k ↦ by dsimp [α]; linarith [norm_nonneg (A_lin k u₀)])
      (fun _ ↦ norm_nonneg _) hβ_lim hαβ_lim
  let θ : ℕ → ℝ := fun k ↦ Real.sqrt (β k) / Real.sqrt (α k) + ((2 : ℝ) ^ k * α k)⁻¹
  let lam : ℕ → 𝕜 := fun k ↦ (θ k : 𝕜)
  have hlam_ne (k : ℕ) : lam k ≠ 0 := RCLike.ofReal_ne_zero.mpr (hθ_pos k).ne'
  have hTy_lim : Tendsto (fun k ↦ lam k • A_lin k u₀) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hθα_lim
    dsimp only [lam, α]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hθ_pos k)]
    exact mul_le_mul_of_nonneg_left (by linarith) (hθ_pos k).le
  have hSz_lim : Tendsto (fun k ↦ (lam k)⁻¹ • S_lin k z) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hθinvβ_lim
    dsimp only [lam, β]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hθ_pos k)]
  have hU_lim : Tendsto (fun k ↦ (1 - B) u₀ + (lam k)⁻¹ • S_lin k z) atTop (nhds ((1 - B) u₀)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hSz_lim
  have hV_lim : Tendsto (fun k ↦
      lam k • evalRealPoly (cesaroConvexPoly (k + 1)) B ((1 - B) u₀ + (lam k)⁻¹ • S_lin k z))
      atTop (nhds z) := by
    have heq : (fun k ↦
        lam k • evalRealPoly (cesaroConvexPoly (k + 1)) B ((1 - B) u₀ + (lam k)⁻¹ • S_lin k z)) =
        fun k ↦ lam k • A_lin k u₀ + evalRealPoly (cesaroConvexPoly (k + 1)) B (S_lin k z) := by
      funext k
      rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ (hlam_ne k), one_smul]
      rfl
    rw [heq]; simpa only [zero_add] using hTy_lim.add hPS_lim
  obtain ⟨k, hkU, hkV⟩ :=
    ((hU_lim.eventually (hU.mem_nhds hyU)).and (hV_lim.eventually (hV.mem_nhds hzV))).exists
  let W : Set (lp (fun _ : ℤ ↦ 𝕜) p) :=
    U ∩ (fun x ↦ lam k • evalRealPoly (cesaroConvexPoly (k + 1)) B x) ⁻¹' V
  have hW_open : IsOpen W := hU.inter (hV.preimage
    ((evalRealPoly (cesaroConvexPoly (k + 1)) B).continuous.const_smul (lam k)))
  have hW_ne : W.Nonempty := ⟨(1 - B) u₀ + (lam k)⁻¹ • S_lin k z, hkU, hkV⟩
  obtain ⟨_, ⟨hxU, hxV⟩, ⟨u, huZ, rfl⟩⟩ := hY_dense.inter_open_nonempty W hW_open hW_ne
  exact ⟨k + 1, Nat.succ_pos k, lam k, hlam_ne k, u, huZ, hxU, hxV⟩

end DirectSumWeightedShifts

end Papers.arxiv_2610_26978

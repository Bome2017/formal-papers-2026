module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09565.Boundedness
public import Papers.arxiv_2608_09565.WeightVariation

import PaperLib.Optimization.FirstOrder.MeanHessian
import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Fixed-Point Drift Bounds for Streaming Distributed Optimization

Complete formalization of Lemma 3 and Proposition 2 of `arXiv:2608.09565v1` under standard Lean
axioms, establishing the unified single-step fixed-point drift bound across DGD and ATC diffusion,
the weight-variation and positive weight-increase drift bounds, sharper `G_Z / μ` drift bounds for
uniform-shrinkage steps, and specialized drift bounds for the four canonical temporal weighting
families.

## Source correspondence

- `norm_fixedPoint_succ_sub_le`: unified single-step fixed-point drift bound
  (`\label{lem:generic-drift-unified}`, `\label{eq:generic-drift-unified}`).
- `gradient_stackedWeightedLoss_succ_sub`, `norm_fixedPoint_succ_sub_le_sum_abs`,
  `norm_fixedPoint_succ_sub_le_weightIncreaseSum`, `norm_fixedPoint_succ_sub_le_of_le`:
  weight-variation gradient decomposition and general fixed-point drift bounds
  (`\label{eq:fp_drift_weight_variation}`, `\label{eq:fp_drift_gen_It}`,
  `\label{eq:fp_drift_monotone_old_weights}`).
- `norm_fixedPoint_succ_sub_le_shrinkage_step`, `norm_fixedPoint_succ_sub_shrinkageWeights`,
  `norm_fixedPoint_succ_sub_uniform_sharp`, `norm_fixedPoint_succ_sub_discounted_sharp`,
  `norm_fixedPoint_succ_sub_windowedUniform_sharp_of_lt`,
  `norm_fixedPoint_succ_sub_windowedDiscounted_sharp_of_lt`: sharper `G_Z / μ` drift bounds for
  uniform-shrinkage steps (`\label{eq:uniform_shrinkage_recursion}`,
  `\label{eq:beta_weights_closed_form}`).
- `norm_fixedPoint_succ_sub_kernelWeights_of_antitone`, `norm_fixedPoint_succ_sub_uniform`,
  `norm_fixedPoint_succ_sub_discounted`, `norm_fixedPoint_succ_sub_windowedUniform`,
  `norm_fixedPoint_succ_sub_windowedDiscounted`, `prop_drift_canonical_weights`:
  antitone-kernel and canonical weighting drift bounds
  (`\label{prop:drift_canonical_weights}`, `\label{eq:drift_uniform_simple}`,
  `\label{eq:drift_discounted_simple}`, `\label{eq:drift_window_uniform_simple}`,
  `\label{eq:drift_window_discounted_simple}`).
-/

public section

namespace Papers.arxiv_2608_09565

open scoped Matrix Kronecker InnerProductSpace

variable {N d : ℕ}

/-! ### Generic fixed-point drift bound (Lemma 3) -/

section GenericDrift

open scoped Matrix.Norms.L2Operator

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {a : ℕ → ℕ → ℝ} {C μ L η : ℝ}

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪S.toEuclideanLin x, x⟫_ℝ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct, mul_comm] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x.ofLp

private lemma mu_mul_norm_sq_le_inner_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℝ} (hA : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    μ * ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ := by
  have h0 := inner_toEuclideanLin_nonneg_of_posSemidef hA x
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  linarith

private lemma inner_le_L_mul_norm_sq_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {L : ℝ} (hA : (L • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, x⟫_ℝ ≤ L * ‖x‖ ^ 2 := by
  have h0 := inner_toEuclideanLin_nonneg_of_posSemidef hA x
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  linarith

private lemma norm_le_one_div_mul_of_mul_norm_sq_le {μ a b : ℝ} (hμ : 0 < μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : μ * a ^ 2 ≤ b * a) :
    a ≤ (1 / μ) * b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · positivity
  · have h1 : μ * a ≤ b := by
      have h' : (μ * a) * a ≤ b * a := by linarith [show (μ * a) * a = μ * a ^ 2 by ring]
      exact le_of_mul_le_mul_right h' ha_pos
    exact ((le_div_iff₀' hμ).mpr h1).trans_eq (by ring)

/-- **Lemma 3 (`lem:generic-drift-unified`):** unified single-step fixed-point drift bound
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le \frac{1}{\mu}
\|\nabla \overline{f}_{t+1}(\widetilde{\bm{\mathsf{w}}}_{t+1}) -
\nabla \overline{f}_t(\widetilde{\bm{\mathsf{w}}}_{t+1})\|$ for all $t \ge 1$ under both DGD
($\mathbf{Z} = \mathbf{I}$) and ATC diffusion ($\mathbf{Z} = \mathbf{M}$). -/
theorem norm_fixedPoint_succ_sub_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ ≤
      (1 / μ) * ‖gradient (stackedWeightedLoss ℓ a (t + 1)) (fixedPoint M Z ℓ a η (t + 1)) -
        gradient (stackedWeightedLoss ℓ a t) (fixedPoint M Z ℓ a η (t + 1))‖ := by
  have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
  let w₁ : StackedVec N d := fixedPoint M Z ℓ a η (t + 1)
  let w₀ : StackedVec N d := fixedPoint M Z ℓ a η t
  let dVec : StackedVec N d := w₁ - w₀
  let gDiff : StackedVec N d :=
    gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ - gradient (stackedWeightedLoss ℓ a t) w₁
  obtain ⟨A, hA_symm, hA_lo, hA_hi, hA_sec⟩ := exists_meanHessian_stackedVec
    (differentiable_stackedWeightedLoss hℓ a t)
    (strongConvexOn_stackedWeightedLoss hℓ ha ht)
    (lipschitz_gradient_stackedWeightedLoss hℓ ha ht) hℓ.mu_le_L w₀ w₁
  have hrel₁ := fixedPoint_linear_relation hM hℓ ha hη ht1
  have hrel₀ := fixedPoint_linear_relation hM hℓ ha hη ht
  have hsub_rel : (1 - liftedMatrix d M).toEuclideanLin dVec +
      η • (liftedMatrix d Z).toEuclideanLin (gDiff + A.toEuclideanLin dVec) = 0 := by
    have hgrad_eq : gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ -
        gradient (stackedWeightedLoss ℓ a t) w₀ = gDiff + A.toEuclideanLin dVec := by
      rw [hA_sec]; dsimp only [gDiff]; abel
    have h0 : ((1 - liftedMatrix d M).toEuclideanLin w₁ +
        η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁)) -
        ((1 - liftedMatrix d M).toEuclideanLin w₀ +
        η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w₀)) = 0 := by
      rw [hrel₁, hrel₀, sub_self]
    have hsub_vec (B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
        B.toEuclideanLin w₁ - B.toEuclideanLin w₀ = B.toEuclideanLin dVec :=
      (map_sub B.toEuclideanLin w₁ w₀).symm
    have hlin : ((1 - liftedMatrix d M).toEuclideanLin w₁ +
        η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁)) -
        ((1 - liftedMatrix d M).toEuclideanLin w₀ +
        η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w₀)) =
        (1 - liftedMatrix d M).toEuclideanLin dVec +
          η • (liftedMatrix d Z).toEuclideanLin
            (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ -
              gradient (stackedWeightedLoss ℓ a t) w₀) := by
      have h1 := hsub_vec (1 - liftedMatrix d M)
      have h2 := map_sub (liftedMatrix d Z).toEuclideanLin
        (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁)
        (gradient (stackedWeightedLoss ℓ a t) w₀)
      calc ((1 - liftedMatrix d M).toEuclideanLin w₁ +
            η • (liftedMatrix d Z).toEuclideanLin
              (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁)) -
            ((1 - liftedMatrix d M).toEuclideanLin w₀ +
            η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w₀))
          = ((1 - liftedMatrix d M).toEuclideanLin w₁ -
              (1 - liftedMatrix d M).toEuclideanLin w₀) +
              η • ((liftedMatrix d Z).toEuclideanLin
                (gradient (stackedWeightedLoss ℓ a (t + 1)) w₁) -
                (liftedMatrix d Z).toEuclideanLin
                  (gradient (stackedWeightedLoss ℓ a t) w₀)) := by
            rw [smul_sub]; abel
        _ = _ := by rw [h1, h2]
    rwa [hlin, hgrad_eq] at h0
  rcases isContractiveStepsize_iff.mp hη with ⟨hη_pos, ⟨hZ, _⟩ | ⟨hZ, hη_le⟩⟩
  · rw [hZ, liftedMatrix_one, Matrix.toLpLin_one, LinearMap.id_apply, smul_add] at hsub_rel
    have h_dgd : (1 - liftedMatrix d M).toEuclideanLin dVec + η • A.toEuclideanLin dVec =
        -(η • gDiff) := by
      calc (1 - liftedMatrix d M).toEuclideanLin dVec + η • A.toEuclideanLin dVec
          = ((1 - liftedMatrix d M).toEuclideanLin dVec +
              (η • gDiff + η • A.toEuclideanLin dVec)) - η • gDiff := by abel
        _ = -(η • gDiff) := by rw [hsub_rel, zero_sub]
    have hinner := congr_arg (fun z : StackedVec N d ↦ ⟪z, dVec⟫_ℝ) h_dgd
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, real_inner_smul_left] at hinner
    have hpsd_M : 0 ≤ ⟪(1 - liftedMatrix d M).toEuclideanLin dVec, dVec⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef (posSemidef_one_sub_liftedMatrix d hM) dVec
    have hpsd_A : μ * ‖dVec‖ ^ 2 ≤ ⟪A.toEuclideanLin dVec, dVec⟫_ℝ :=
      mu_mul_norm_sq_le_inner_of_posSemidef hA_lo dVec
    have hcs : -⟪gDiff, dVec⟫_ℝ ≤ ‖gDiff‖ * ‖dVec‖ :=
      (neg_le_abs ⟪gDiff, dVec⟫_ℝ).trans (abs_real_inner_le_norm gDiff dVec)
    have hη_A : η * (μ * ‖dVec‖ ^ 2) ≤ η * ⟪A.toEuclideanLin dVec, dVec⟫_ℝ :=
      mul_le_mul_of_nonneg_left hpsd_A hη_pos.le
    have hη_cs : -(η * ⟪gDiff, dVec⟫_ℝ) ≤ η * (‖gDiff‖ * ‖dVec‖) := by
      have := mul_le_mul_of_nonneg_left hcs hη_pos.le
      linarith
    have hquad : μ * ‖dVec‖ ^ 2 ≤ ‖gDiff‖ * ‖dVec‖ :=
      le_of_mul_le_mul_left (by linarith) hη_pos
    exact norm_le_one_div_mul_of_mul_norm_sq_le hℓ.mu_pos (norm_nonneg dVec)
      (norm_nonneg gDiff) hquad
  · rw [hZ] at hsub_rel
    have h_diff_eq : dVec = (liftedMatrix d M).toEuclideanLin
        ((1 - η • A).toEuclideanLin dVec - η • gDiff) := by
      have h1 : (1 - liftedMatrix d M).toEuclideanLin dVec =
          dVec - (liftedMatrix d M).toEuclideanLin dVec := by
        ext p; simp [Matrix.toLpLin_apply]
      have h2 : (1 - η • A).toEuclideanLin dVec = dVec - η • A.toEuclideanLin dVec := by
        ext p; simp [Matrix.toLpLin_apply]
      rw [h2, map_sub, map_sub, map_smul, map_smul]
      rw [h1, map_add, smul_add] at hsub_rel
      calc dVec
          = (dVec - (liftedMatrix d M).toEuclideanLin dVec +
              (η • (liftedMatrix d M).toEuclideanLin gDiff +
                η • (liftedMatrix d M).toEuclideanLin (A.toEuclideanLin dVec))) +
              (liftedMatrix d M).toEuclideanLin dVec -
              η • (liftedMatrix d M).toEuclideanLin (A.toEuclideanLin dVec) -
              η • (liftedMatrix d M).toEuclideanLin gDiff := by abel
        _ = _ := by rw [hsub_rel, zero_add]
    have hnn := one_sub_eta_mul_mu_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη
    have hI_etaA : ‖(1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) - η • A‖ ≤ 1 - η * μ := by
      refine (Optimization.l2_opNorm_one_sub_smul_le hA_symm hA_lo hA_hi hη_pos.le).trans ?_
      rw [abs_of_nonneg hnn, max_le_iff]
      refine ⟨le_rfl, abs_le.mpr ⟨?_, by nlinarith [hℓ.mu_le_L]⟩⟩
      linarith [(le_div_iff₀ (by linarith [hℓ.mu_pos, hℓ.mu_le_L])).mp hη_le]
    have hnorm_le : ‖dVec‖ ≤ (1 - η * μ) * ‖dVec‖ + η * ‖gDiff‖ := by
      calc ‖dVec‖
          = ‖(liftedMatrix d M).toEuclideanLin
              ((1 - η • A).toEuclideanLin dVec - η • gDiff)‖ := congr_arg norm h_diff_eq
        _ ≤ ‖liftedMatrix d M‖ * ‖(1 - η • A).toEuclideanLin dVec - η • gDiff‖ :=
            norm_toEuclideanLin_le _ _
        _ ≤ 1 * ‖(1 - η • A).toEuclideanLin dVec - η • gDiff‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_liftedMatrix_mixingMatrix_le d hM)
              (norm_nonneg _)
        _ = ‖(1 - η • A).toEuclideanLin dVec - η • gDiff‖ := one_mul _
        _ ≤ ‖(1 - η • A).toEuclideanLin dVec‖ + ‖η • gDiff‖ := norm_sub_le _ _
        _ ≤ ‖(1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) - η • A‖ * ‖dVec‖ +
              η * ‖gDiff‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
            exact add_le_add (norm_toEuclideanLin_le _ dVec) le_rfl
        _ ≤ (1 - η * μ) * ‖dVec‖ + η * ‖gDiff‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hI_etaA (norm_nonneg dVec)) le_rfl
    have hmul_mu : μ * ‖dVec‖ ≤ ‖gDiff‖ := by
      have h1 : η * (μ * ‖dVec‖) ≤ η * ‖gDiff‖ := by linarith
      exact le_of_mul_le_mul_left h1 hη_pos
    exact ((le_div_iff₀' hℓ.mu_pos).mpr hmul_mu).trans_eq (by ring)

/-! ### Weight-variation gradient identity and general drift bounds -/

/-- Temporal difference of weighted stacked gradients:
$\nabla \overline{f}_{t+1}(\bm{\mathsf{w}}) - \nabla \overline{f}_t(\bm{\mathsf{w}}) =
a_{t+1}(t+1) \nabla f_{t+1}(\bm{\mathsf{w}}) + \sum_{i=1}^t (a_i(t+1) - a_i(t))
\nabla f_i(\bm{\mathsf{w}})$. -/
theorem gradient_stackedWeightedLoss_succ_sub (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (a : ℕ → ℕ → ℝ) (t : ℕ) (w : StackedVec N d) :
    gradient (stackedWeightedLoss ℓ a (t + 1)) w - gradient (stackedWeightedLoss ℓ a t) w =
      a (t + 1) (t + 1) • gradient (stackedInstantLoss ℓ (t + 1)) w +
        ∑ i ∈ Finset.Icc 1 t, (a (t + 1) i - a t i) • gradient (stackedInstantLoss ℓ i) w := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [gradient_stackedWeightedLoss hℓ a (t + 1) w, gradient_stackedWeightedLoss hℓ a t w,
    hIcc, Finset.sum_insert (by simp), add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (a (t + 1) i) (a t i) _).symm

/-- Weight-variation fixed-point drift bound (`eq:fp_drift_weight_variation`):
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le \frac{G_Z}{\mu}
\bigl(a_{t+1}(t+1) + \sum_{i=1}^t |a_i(t+1) - a_i(t)|\bigr)$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_le_sum_abs [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ ≤
      (gradBoundConst M Z C μ L / μ) *
        (a (t + 1) (t + 1) + ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i|) := by
  have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
  let w₁ : StackedVec N d := fixedPoint M Z ℓ a η (t + 1)
  have ha_nn : 0 ≤ a (t + 1) (t + 1) := ha.nonneg (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩)
  have hgrad_le : ‖gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ -
      gradient (stackedWeightedLoss ℓ a t) w₁‖ ≤
      gradBoundConst M Z C μ L *
        (a (t + 1) (t + 1) + ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i|) := by
    rw [gradient_stackedWeightedLoss_succ_sub hℓ a t w₁]
    calc ‖a (t + 1) (t + 1) • gradient (stackedInstantLoss ℓ (t + 1)) w₁ +
            ∑ i ∈ Finset.Icc 1 t, (a (t + 1) i - a t i) • gradient (stackedInstantLoss ℓ i) w₁‖
        ≤ ‖a (t + 1) (t + 1) • gradient (stackedInstantLoss ℓ (t + 1)) w₁‖ +
            ‖∑ i ∈ Finset.Icc 1 t,
              (a (t + 1) i - a t i) • gradient (stackedInstantLoss ℓ i) w₁‖ := norm_add_le _ _
      _ ≤ a (t + 1) (t + 1) * ‖gradient (stackedInstantLoss ℓ (t + 1)) w₁‖ +
            ∑ i ∈ Finset.Icc 1 t,
              ‖(a (t + 1) i - a t i) • gradient (stackedInstantLoss ℓ i) w₁‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nn]
          exact add_le_add le_rfl (norm_sum_le _ _)
      _ = a (t + 1) (t + 1) * ‖gradient (stackedInstantLoss ℓ (t + 1)) w₁‖ +
            ∑ i ∈ Finset.Icc 1 t,
              |a (t + 1) i - a t i| * ‖gradient (stackedInstantLoss ℓ i) w₁‖ := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ a (t + 1) (t + 1) * gradBoundConst M Z C μ L +
            ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i| * gradBoundConst M Z C μ L := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (norm_gradient_stackedInstantLoss_fixedPoint_le hM hℓ hC ha hη ht1 ht1) ha_nn)
            (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (norm_gradient_stackedInstantLoss_fixedPoint_le hM hℓ hC ha hη ht1
                (Finset.mem_Icc.mp hi).1)
              (abs_nonneg _))
      _ = gradBoundConst M Z C μ L *
            (a (t + 1) (t + 1) + ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i|) := by
          rw [← Finset.sum_mul]; ring
  refine (norm_fixedPoint_succ_sub_le hM hℓ ha hη ht).trans ?_
  exact (mul_le_mul_of_nonneg_left hgrad_le (one_div_nonneg.mpr hℓ.mu_pos.le)).trans_eq
    (by ring)

/-- General weight-increase fixed-point drift bound (`eq:fp_drift_gen_It`):
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le \frac{2 G_Z}{\mu}
(a_{t+1}(t+1) + I_t)$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_le_weightIncreaseSum [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * (a (t + 1) (t + 1) + weightIncreaseSum a t) := by
  refine (norm_fixedPoint_succ_sub_le_sum_abs hM hℓ hC ha hη ht).trans_eq ?_
  rw [sum_abs_weight_sub_eq ha ht]
  ring

/-- Monotone old-weights fixed-point drift bound (`eq:fp_drift_monotone_old_weights`): when
$a_i(t+1) \le a_i(t)$ for all $1 \le i \le t$,
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu} a_{t+1}(t+1)$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_le_of_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (hle : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i ≤ a t i) :
    ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * a (t + 1) (t + 1) := by
  refine (norm_fixedPoint_succ_sub_le_weightIncreaseSum hM hℓ hC ha hη ht).trans_eq ?_
  rw [weightIncreaseSum_eq_zero_of_le hle, add_zero]

/-! ### Sharper shrinkage-step drift bounds -/

private lemma norm_gradient_stackedInstantLoss_sub_weighted_le
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (w : StackedVec N d)
    (hw : ‖w‖ ≤ Real.sqrt N * fixedPointBoundConst M Z C μ L) :
    ‖gradient (stackedInstantLoss ℓ s) w - gradient (stackedWeightedLoss ℓ a t) w‖ ≤
      gradBoundConst M Z C μ L := by
  obtain ⟨A₁, hA₁_symm, hA₁_lo, hA₁_hi, hA₁_sec⟩ := exists_meanHessian_stackedVec
    (differentiable_stackedInstantLoss hℓ hs) (strongConvexOn_stackedInstantLoss hℓ hs)
    (lipschitz_gradient_stackedInstantLoss hℓ hs) hℓ.mu_le_L 0 w
  obtain ⟨A₂, hA₂_symm, hA₂_lo, hA₂_hi, hA₂_sec⟩ := exists_meanHessian_stackedVec
    (differentiable_stackedWeightedLoss hℓ a t) (strongConvexOn_stackedWeightedLoss hℓ ha ht)
    (lipschitz_gradient_stackedWeightedLoss hℓ ha ht) hℓ.mu_le_L 0 w
  have hsplit : gradient (stackedInstantLoss ℓ s) w - gradient (stackedWeightedLoss ℓ a t) w =
      (A₁ - A₂).toEuclideanLin w +
        (gradient (stackedInstantLoss ℓ s) 0 - gradient (stackedWeightedLoss ℓ a t) 0) := by
    rw [map_sub, LinearMap.sub_apply]
    have h1 : A₁.toEuclideanLin w =
        gradient (stackedInstantLoss ℓ s) w - gradient (stackedInstantLoss ℓ s) 0 := by
      simpa using hA₁_sec
    have h2 : A₂.toEuclideanLin w =
        gradient (stackedWeightedLoss ℓ a t) w - gradient (stackedWeightedLoss ℓ a t) 0 := by
      simpa using hA₂_sec
    rw [h1, h2]
    abel
  have hA_diff : ‖A₁ - A₂‖ ≤ L - μ := by
    refine (Optimization.l2_opNorm_le_max_abs_of_rayleigh_sandwich (hA₁_symm.sub hA₂_symm)
      (a := -(L - μ)) (b := L - μ) fun z ↦ ?_).trans ?_
    · have h1_lo := mu_mul_norm_sq_le_inner_of_posSemidef hA₁_lo z
      have h1_hi := inner_le_L_mul_norm_sq_of_posSemidef hA₁_hi z
      have h2_lo := mu_mul_norm_sq_le_inner_of_posSemidef hA₂_lo z
      have h2_hi := inner_le_L_mul_norm_sq_of_posSemidef hA₂_hi z
      rw [map_sub, LinearMap.sub_apply, inner_sub_left]
      constructor <;> nlinarith
    · rw [abs_neg, max_self, abs_of_nonneg (sub_nonneg.mpr hℓ.mu_le_L)]
  have hC0 : 0 ≤ C := (hasBoundedSampleMinimizers_iff.mp hC).1.le
  have hL0 : 0 ≤ L := hℓ.mu_pos.le.trans hℓ.mu_le_L
  have htri : ‖gradient (stackedInstantLoss ℓ s) w - gradient (stackedWeightedLoss ℓ a t) w‖ ≤
      (L - μ) * (Real.sqrt N * fixedPointBoundConst M Z C μ L) + 2 * Real.sqrt N * L * C := by
    rw [hsplit]
    have hlin : ‖(A₁ - A₂).toEuclideanLin w‖ ≤
        (L - μ) * (Real.sqrt N * fixedPointBoundConst M Z C μ L) :=
      (norm_toEuclideanLin_le (A₁ - A₂) w).trans
        (mul_le_mul hA_diff hw (norm_nonneg w) (sub_nonneg.mpr hℓ.mu_le_L))
    have hzero : ‖gradient (stackedInstantLoss ℓ s) 0 - gradient (stackedWeightedLoss ℓ a t) 0‖ ≤
        2 * Real.sqrt N * L * C := by
      calc ‖gradient (stackedInstantLoss ℓ s) 0 - gradient (stackedWeightedLoss ℓ a t) 0‖
          ≤ ‖gradient (stackedInstantLoss ℓ s) 0‖ + ‖gradient (stackedWeightedLoss ℓ a t) 0‖ :=
            norm_sub_le _ _
        _ ≤ Real.sqrt N * L * C + Real.sqrt N * L * C :=
            add_le_add (norm_gradient_stackedInstantLoss_zero_le hℓ hC hs)
              (norm_gradient_stackedWeightedLoss_zero_le hℓ hC ha ht)
        _ = 2 * Real.sqrt N * L * C := by ring
    exact (norm_add_le _ _).trans (add_le_add hlin hzero)
  have hkey : 2 * L * C ≤ (L + μ) * fixedPointBoundConst M Z C μ L := by
    have hCZ := mul_sqrt_condNumber_le_fixedPointBoundConst M Z hC0 hℓ.mu_pos hℓ.mu_le_L
    have hmul_CZ : (L + μ) * (C * Real.sqrt (condNumber μ L)) ≤
        (L + μ) * fixedPointBoundConst M Z C μ L :=
      mul_le_mul_of_nonneg_left hCZ (by linarith [hℓ.mu_pos])
    have hsμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hℓ.mu_pos
    have hsq : 0 ≤ (Real.sqrt L - Real.sqrt μ) ^ 2 := sq_nonneg _
    have hroots : 2 * Real.sqrt L * Real.sqrt μ ≤ L + μ := by
      nlinarith [Real.sq_sqrt hL0, Real.sq_sqrt hℓ.mu_pos.le]
    have hcond : Real.sqrt (condNumber μ L) = Real.sqrt L / Real.sqrt μ := by
      rw [condNumber_def, Real.sqrt_div hL0]
    have h2L : 2 * L ≤ (L + μ) * Real.sqrt (condNumber μ L) := by
      rw [hcond, ← mul_div_assoc, le_div_iff₀ hsμ_pos]
      calc 2 * L * Real.sqrt μ
          = 2 * Real.sqrt L ^ 2 * Real.sqrt μ := by rw [Real.sq_sqrt hL0]
        _ = (2 * Real.sqrt L * Real.sqrt μ) * Real.sqrt L := by ring
        _ ≤ (L + μ) * Real.sqrt L := mul_le_mul_of_nonneg_right hroots (Real.sqrt_nonneg L)
    calc 2 * L * C
        ≤ (L + μ) * Real.sqrt (condNumber μ L) * C := mul_le_mul_of_nonneg_right h2L hC0
      _ = (L + μ) * (C * Real.sqrt (condNumber μ L)) := by ring
      _ ≤ (L + μ) * fixedPointBoundConst M Z C μ L := hmul_CZ
  refine htri.trans ?_
  rw [gradBoundConst_def]
  have hN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hdiff_id : 2 * L * Real.sqrt N * fixedPointBoundConst M Z C μ L -
      ((L - μ) * (Real.sqrt N * fixedPointBoundConst M Z C μ L) + 2 * Real.sqrt N * L * C) =
      Real.sqrt N * ((L + μ) * fixedPointBoundConst M Z C μ L - 2 * L * C) := by ring
  nlinarith

/-- Sharper fixed-point drift bound for any uniform-shrinkage step
$a_i(t+1) = (1 - a_{t+1}(t+1)) a_i(t)$ ($1 \le i \le t$):
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu} a_{t+1}(t+1)$. -/
theorem norm_fixedPoint_succ_sub_le_shrinkage_step [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t)
    (hshrink : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i = (1 - a (t + 1) (t + 1)) * a t i) :
    ‖fixedPoint M Z ℓ a η (t + 1) - fixedPoint M Z ℓ a η t‖ ≤
      (gradBoundConst M Z C μ L / μ) * a (t + 1) (t + 1) := by
  have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
  let w₁ : StackedVec N d := fixedPoint M Z ℓ a η (t + 1)
  have ha_nn : 0 ≤ a (t + 1) (t + 1) := ha.nonneg (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩)
  have hdiff_eq : gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ -
      gradient (stackedWeightedLoss ℓ a t) w₁ =
      a (t + 1) (t + 1) •
        (gradient (stackedInstantLoss ℓ (t + 1)) w₁ - gradient (stackedWeightedLoss ℓ a t) w₁) :=
    gradient_stackedWeightedLoss_of_shrinkage_step ℓ a t hshrink w₁
      fun n i hi1 _ ↦ hℓ.differentiable n i hi1 (blockProj n w₁)
  have hgrad_le : ‖gradient (stackedWeightedLoss ℓ a (t + 1)) w₁ -
      gradient (stackedWeightedLoss ℓ a t) w₁‖ ≤
      a (t + 1) (t + 1) * gradBoundConst M Z C μ L := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left
      (norm_gradient_stackedInstantLoss_sub_weighted_le hℓ hC ha ht1 ht w₁
        (norm_fixedPoint_le hM hℓ hC ha hη ht1))
      ha_nn
  refine (norm_fixedPoint_succ_sub_le hM hℓ ha hη ht).trans ?_
  exact (mul_le_mul_of_nonneg_left hgrad_le (one_div_nonneg.mpr hℓ.mu_pos.le)).trans_eq
    (by ring)

end GenericDrift

/-! ### Sharper drift bounds for uniform-shrinkage and transient windowed rules -/

section ShrinkageSpecializations

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {C μ L η : ℝ}

/-- Sharper fixed-point drift bound for uniform-shrinkage weights (`eq:beta_weights_closed_form`):
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu} \beta_{t+1}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_shrinkageWeights [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {β : ℕ → ℝ} (hβ1 : β 1 = 1) (hβ : ∀ k, 2 ≤ k → 0 ≤ β k ∧ β k ≤ 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ (shrinkageWeights β) η (t + 1) -
      fixedPoint M Z ℓ (shrinkageWeights β) η t‖ ≤
      (gradBoundConst M Z C μ L / μ) * β (t + 1) := by
  refine (norm_fixedPoint_succ_sub_le_shrinkage_step hM hℓ hC
    (isSimplexWeight_shrinkageWeights hβ1 hβ) hη ht
    (shrinkageWeights_shrinkage_step β t)).trans_eq ?_
  rw [shrinkageWeights_self β (Nat.le_add_left 1 t)]

/-- Sharper fixed-point drift bound under uniform weights:
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu (t + 1)}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_uniform_sharp [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ uniformWeights η (t + 1) - fixedPoint M Z ℓ uniformWeights η t‖ ≤
      gradBoundConst M Z C μ L / (μ * ((t : ℝ) + 1)) := by
  refine (norm_fixedPoint_succ_sub_le_shrinkage_step hM hℓ hC
    isSimplexWeight_uniformWeights hη ht (uniformWeights_shrinkage_step t)).trans_eq ?_
  rw [uniformWeights_self (Nat.le_add_left 1 t), div_mul_div_comm, mul_one]
  push_cast
  ring

/-- Sharper fixed-point drift bound under exponentially discounted weights:
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^{t+1}}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_discounted_sharp [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ (discountedWeights γ) η (t + 1) -
      fixedPoint M Z ℓ (discountedWeights γ) η t‖ ≤
      (gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ (t + 1))) := by
  refine (norm_fixedPoint_succ_sub_le_shrinkage_step hM hℓ hC
    (isSimplexWeight_discountedWeights hγ0) hη ht
    (discountedWeights_shrinkage_step hγ0 hγ1 t)).trans_eq ?_
  rw [discountedWeights_self hγ1.ne (Nat.le_add_left 1 t)]

/-- Sharper transient fixed-point drift bound under windowed-uniform weights when $1 \le t < m$:
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu (t + 1)}$. -/
theorem norm_fixedPoint_succ_sub_windowedUniform_sharp_of_lt [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    ‖fixedPoint M Z ℓ (windowedUniformWeights m) η (t + 1) -
      fixedPoint M Z ℓ (windowedUniformWeights m) η t‖ ≤
      gradBoundConst M Z C μ L / (μ * ((t : ℝ) + 1)) := by
  have hmt : t + 1 ≤ m := by omega
  refine (norm_fixedPoint_succ_sub_le_shrinkage_step hM hℓ hC
    (isSimplexWeight_windowedUniformWeights hm) hη ht
    (windowedUniformWeights_shrinkage_step hmt)).trans_eq ?_
  rw [windowedUniformWeights_eq_uniformWeights_of_le hmt,
    uniformWeights_self (Nat.le_add_left 1 t), div_mul_div_comm, mul_one]
  push_cast
  ring

/-- Sharper transient fixed-point drift bound under windowed-discounted weights when
$1 \le t < m$:
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^{t+1}}$. -/
theorem norm_fixedPoint_succ_sub_windowedDiscounted_sharp_of_lt [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    ‖fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η (t + 1) -
      fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η t‖ ≤
      (gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ (t + 1))) := by
  have hmt : t + 1 ≤ m := by omega
  refine (norm_fixedPoint_succ_sub_le_shrinkage_step hM hℓ hC
    (isSimplexWeight_windowedDiscountedWeights hγ0 hm) hη ht
    (windowedDiscountedWeights_shrinkage_step hγ0 hγ1 hmt)).trans_eq ?_
  rw [windowedDiscountedWeights_eq_discountedWeights_of_le γ hmt,
    discountedWeights_self hγ1.ne (Nat.le_add_left 1 t)]

end ShrinkageSpecializations

/-! ### Canonical temporal-weight drift bounds (Proposition 2) -/

section CanonicalDrift

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {C μ L η : ℝ}

/-- Fixed-point drift bound for any stationary kernel `kernelWeights g` with non-increasing
nonnegative kernel sequence `g`:
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu} \frac{g_0}{S_{t+1}}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_kernelWeights_of_antitone [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hg0 : 0 < g 0) (hant : Antitone g)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ (kernelWeights g) η (t + 1) -
      fixedPoint M Z ℓ (kernelWeights g) η t‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * (g 0 / kernelSum g (t + 1)) := by
  refine (norm_fixedPoint_succ_sub_le_of_le hM hℓ hC
    (isSimplexWeight_kernelWeights hg hg0) hη ht
    (kernelWeights_succ_le_of_antitone hg hg0 hant ht)).trans_eq ?_
  rw [kernelWeights_of_le g (Nat.le_add_left 1 t) le_rfl, Nat.sub_self]

/-- **Proposition 2 (`prop:drift_canonical_weights`), uniform weights
(`eq:drift_uniform_simple`):**
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu (t + 1)}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_uniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ uniformWeights η (t + 1) - fixedPoint M Z ℓ uniformWeights η t‖ ≤
      2 * gradBoundConst M Z C μ L / (μ * ((t : ℝ) + 1)) := by
  refine (norm_fixedPoint_succ_sub_le_of_le hM hℓ hC
    isSimplexWeight_uniformWeights hη ht (uniformWeights_succ_le ht)).trans_eq ?_
  rw [uniformWeights_self (Nat.le_add_left 1 t), div_mul_div_comm, mul_one]
  push_cast
  ring

/-- **Proposition 2 (`prop:drift_canonical_weights`), exponentially discounted weights
(`eq:drift_discounted_simple`):**
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^{t+1}}$ for all $t \ge 1$. -/
theorem norm_fixedPoint_succ_sub_discounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M Z ℓ (discountedWeights γ) η (t + 1) -
      fixedPoint M Z ℓ (discountedWeights γ) η t‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ (t + 1))) := by
  refine (norm_fixedPoint_succ_sub_le_of_le hM hℓ hC
    (isSimplexWeight_discountedWeights hγ0) hη ht
    (discountedWeights_succ_le hγ0 hγ1.le ht)).trans_eq ?_
  rw [discountedWeights_self hγ1.ne (Nat.le_add_left 1 t)]

/-- **Proposition 2 (`prop:drift_canonical_weights`), windowed-uniform weights
(`eq:drift_window_uniform_simple`):**
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu m}$ for all $t \ge m$. -/
theorem norm_fixedPoint_succ_sub_windowedUniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (hmt : m ≤ t) :
    ‖fixedPoint M Z ℓ (windowedUniformWeights m) η (t + 1) -
      fixedPoint M Z ℓ (windowedUniformWeights m) η t‖ ≤
      2 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) := by
  have ht : 1 ≤ t := hm.trans hmt
  refine (norm_fixedPoint_succ_sub_le_of_le hM hℓ hC
    (isSimplexWeight_windowedUniformWeights hm) hη ht
    (windowedUniformWeights_succ_le hm ht)).trans_eq ?_
  rw [windowedUniformWeights_self_of_le hm (by omega : m ≤ t + 1), div_mul_div_comm, mul_one]

/-- **Proposition 2 (`prop:drift_canonical_weights`), windowed-discounted weights
(`eq:drift_window_discounted_simple`):**
$\|\widetilde{\bm{\mathsf{w}}}_{t+1} - \widetilde{\bm{\mathsf{w}}}_t\| \le
\frac{2 G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^m}$ for all $t \ge m$. -/
theorem norm_fixedPoint_succ_sub_windowedDiscounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (hmt : m ≤ t) :
    ‖fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η (t + 1) -
      fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η t‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) := by
  have ht : 1 ≤ t := hm.trans hmt
  refine (norm_fixedPoint_succ_sub_le_of_le hM hℓ hC
    (isSimplexWeight_windowedDiscountedWeights hγ0 hm) hη ht
    (windowedDiscountedWeights_succ_le hγ0 hγ1.le hm ht)).trans_eq ?_
  rw [windowedDiscountedWeights_self_of_le hγ1.ne hm (by omega : m ≤ t + 1)]

/-- **Proposition 2 (`prop:drift_canonical_weights`):** bundled summary of the single-step
fixed-point drift bounds for uniform, exponentially discounted, windowed-uniform, and
windowed-discounted temporal weights. -/
theorem prop_drift_canonical_weights [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) :
    (∀ t, 1 ≤ t →
      ‖fixedPoint M Z ℓ uniformWeights η (t + 1) -
        fixedPoint M Z ℓ uniformWeights η t‖ ≤
        2 * gradBoundConst M Z C μ L / (μ * ((t : ℝ) + 1))) ∧
    (∀ t, 1 ≤ t →
      ‖fixedPoint M Z ℓ (discountedWeights γ) η (t + 1) -
        fixedPoint M Z ℓ (discountedWeights γ) η t‖ ≤
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ (t + 1)))) ∧
    (∀ t, m ≤ t →
      ‖fixedPoint M Z ℓ (windowedUniformWeights m) η (t + 1) -
        fixedPoint M Z ℓ (windowedUniformWeights m) η t‖ ≤
        2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) ∧
    (∀ t, m ≤ t →
      ‖fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η (t + 1) -
        fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η t‖ ≤
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m))) :=
  ⟨fun _ ht ↦ norm_fixedPoint_succ_sub_uniform hM hℓ hC hη ht,
   fun _ ht ↦ norm_fixedPoint_succ_sub_discounted hM hℓ hC hγ0 hγ1 hη ht,
   fun _ hmt ↦ norm_fixedPoint_succ_sub_windowedUniform hM hℓ hC hm hη hmt,
   fun _ hmt ↦ norm_fixedPoint_succ_sub_windowedDiscounted hM hℓ hC hγ0 hγ1 hm hη hmt⟩

end CanonicalDrift

end Papers.arxiv_2608_09565

end

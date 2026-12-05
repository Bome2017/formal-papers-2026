module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.PassFiltrations
public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Forward Bias Propagation, Lemma 2, and Fourth-Moment Bounds

This module formalizes forward-pass bias propagation, Lemma 2 (`lemma:biased term estimation`),
and second/fourth-moment error estimates of `arXiv:2602.20646v1` (`main.tex:624–648, 706–740`)
under standard Lean axioms.

## Main results

* `sq_sum_Ico_le_geom`, `pow_four_sum_le_card_cube_mul_sum_pow_four`: geometric Cauchy-Schwarz
  and discrete Hölder fourth-power bounds.
* `condExp_adjoint_matrixToCLM_apply`: conditional expectation pull-out for adjoints of matrices.
* `condExp_jacobian₂_sub_opNorm_sq_ae_le`, `condExp_jacobian₂_sub_frobenius_sq_ae_le`,
  `condExp_jacobian₁_sub_frobenius_sq_ae_le`,
  `HasPassFiltrations.lemma_biased_term_estimation_opNorm`,
  `HasPassFiltrations.lemma_biased_term_estimation_frobenius`: Lemma 2 in operator/Frobenius norms.
* `norm_pertForwardPass_sub_pow_four_le`,
  `HasPassFiltrations.integral_norm_pertForwardPass_sub_pow_four_le`,
  `norm_zeroEpsBackwardPass_sub_pow_four_le`,
  `HasPassFiltrations.integral_norm_zeroEpsBackwardPass_sub_pow_four_le`:
  pointwise and integrated fourth-moment bounds.
* `HasPassFiltrations.integral_norm_condExp_pertForwardPass_sub_sq_le` and
  `HasPassFiltrations.integral_norm_condExp_zeroEpsBackwardPass_sub_sq_le`:
  `𝒢 t 0`-conditional bias propagation (`main.tex:706–740`).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius BigOperators

/-! ### Elementary geometric and fourth-power sum helpers -/

/-- Weighted Cauchy-Schwarz bound for a finite sum over `Ico a b` with geometric base `r > 0`. -/
theorem sq_sum_Ico_le_geom {a b : ℕ} {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico a b, f m) ^ 2 ≤
      (∑ p ∈ Finset.range (b - a), r⁻¹ ^ p) * ∑ m ∈ Finset.Ico a b, r ^ (m - a) * f m ^ 2 := by
  have hrew : ∑ m ∈ Finset.Ico a b, f m =
      ∑ m ∈ Finset.Ico a b, (Real.sqrt r⁻¹ ^ (m - a)) * (Real.sqrt r ^ (m - a) * f m) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← mul_assoc, ← mul_pow, ← Real.sqrt_mul (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne', Real.sqrt_one, one_pow, one_mul]
  rw [hrew]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a b)
    (fun m ↦ Real.sqrt r⁻¹ ^ (m - a)) (fun m ↦ Real.sqrt r ^ (m - a) * f m)).trans_eq ?_
  have hsq : ∀ (x : ℝ) (hx : 0 ≤ x) (k : ℕ), (Real.sqrt x ^ k) ^ 2 = x ^ k := fun x hx k ↦ by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hx]
  congr 1
  · rw [Finset.sum_congr rfl fun m _ ↦ hsq r⁻¹ (inv_nonneg.mpr hr.le) (m - a),
      Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.add_sub_cancel_left]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, hsq r hr.le (m - a)]

/-- Discrete Hölder fourth-power bound for sums of nonnegative terms. -/
theorem pow_four_sum_le_card_cube_mul_sum_pow_four {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 :=
  pow_sum_le_card_mul_sum_pow hf 3

private theorem geom_rec_sum_range (r a : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    r * (a * ∑ k ∈ Finset.range m, r ^ (m - 1 - k) * g k) + a * g m =
      a * ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * g k := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add, mul_left_comm r a]
  congr 1; refine congr_arg (a * ·) ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have := Finset.mem_range.mp hk; rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ', mul_assoc]

private theorem geom_rec_Ico_mul {N : ℕ} (A r : ℝ) (i : Fin N) (g : ℕ → ℝ) :
    A * g (i : ℕ) + r * (A * ∑ m ∈ Finset.Ico (i.succ : ℕ) N, r ^ (m - (i.succ : ℕ)) * g m) =
      A * ∑ m ∈ Finset.Ico (i.castSucc : ℕ) N, r ^ (m - (i.castSucc : ℕ)) * g m := by
  have hIco : Finset.Ico (i.castSucc : ℕ) N = insert (i : ℕ) (Finset.Ico (i.succ : ℕ) N) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Ico, Fin.val_castSucc, Fin.val_succ]
    have := i.isLt; omega
  rw [mul_left_comm r A, ← mul_add, hIco, Finset.sum_insert (by simp [Fin.val_succ]),
    Fin.val_castSucc, Nat.sub_self, pow_zero, one_mul]
  congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_Ico, Fin.val_succ] at hm ⊢
  rw [show m - (i : ℕ) = (m - ((i : ℕ) + 1)) + 1 by omega, pow_succ', mul_assoc]

private theorem sum_range_sum_range_swap (M : ℕ) (a : ℕ → ℕ → ℝ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range j, a j k * F k =
      ∑ k ∈ Finset.range M, (∑ j ∈ Finset.Ico (k + 1) M, a j k) * F k := by
  have h1 : ∀ j ∈ Finset.range M, ∑ k ∈ Finset.range j, a j k * F k =
      ∑ k ∈ Finset.range M, if k < j then a j k * F k else 0 := fun j hj ↦ by
    have := Finset.mem_range.mp hj; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr
    (by ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
    fun _ _ ↦ rfl

/-! ### Matrix, Hessian continuity, and conditional expectation pull-out helpers -/

private theorem sq_le_mul_sq_of_norm_le {E : Type*} [SeminormedAddCommGroup E] {x : E}
    {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (h : ‖x‖ ≤ c * v) : ‖x‖ ^ 2 ≤ c ^ 2 * v ^ 2 :=
  ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hv)).mpr h).trans_eq (mul_pow _ _ _)

private theorem integrable_of_pow_four {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (h4 : Integrable (fun ω ↦ ‖f ω‖ ^ 4) P) : Integrable f P :=
  integrable_of_integrable_norm_sq hf (integrable_norm_sq_of_integrable_norm_pow_four h4)

private theorem integrable_clm_apply_of_norm_le {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : Ω → (E →L[ℝ] F)} {X : Ω → E} {C : ℝ}
    (hL_sm : AEStronglyMeasurable L P) (hL_bdd : ∀ ω, ‖L ω‖ ≤ C)
    (hX_sm : AEStronglyMeasurable X P) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ L ω (X ω)) P :=
  (hX_int.norm.const_mul (max C 0)).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hL_sm.prodMk hX_sm))
    (Filter.Eventually.of_forall fun ω ↦ ((L ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hL_bdd ω).trans (le_max_left _ _)) (norm_nonneg _)))

private theorem norm_adjoint_matrixToCLM_apply_le {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (v : Euc p) :
    ‖(ContinuousLinearMap.adjoint (matrixToCLM M)) v‖ ≤ ‖M‖ * ‖v‖ :=
  ((ContinuousLinearMap.adjoint (matrixToCLM M)).le_opNorm v).trans <| by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (opNorm_matrixToCLM_le_frobeniusNorm M) (norm_nonneg v)

private theorem abs_matrix_entry_le_norm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (j : Fin p) (k : Fin q) : |M j k| ≤ ‖M‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, frobenius_norm_sq]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

private noncomputable def matrixEntryCLM (p q : ℕ) (j : Fin p) (k : Fin q) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := Matrix (Fin p) (Fin q) ℝ) (F := ℝ)
    { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change |M j k| ≤ 1 * ‖M‖; rw [one_mul]; exact abs_matrix_entry_le_norm M j k

private noncomputable def matrixToCLMCLM (p q : ℕ) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := Matrix (Fin p) (Fin q) ℝ) (F := Euc q →L[ℝ] Euc p)
    { toFun := matrixToCLM, map_add' := matrixToCLM_add, map_smul' := matrixToCLM_smul }
    1 fun M ↦ by rw [one_mul]; exact opNorm_matrixToCLM_le_frobeniusNorm M

private noncomputable def eucCoordCLM (n : ℕ) (i : Fin n) : Euc n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

section OperatorContinuity

variable {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}

private theorem continuous_pair_partialFDeriv₁ (net : OperatorChain N d_y d_w) (i : Fin N)
    (hc : ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ partialFDeriv₁ net i p.1 p.2) := by
  simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using
    (continuous_partialFDeriv₁ net i hc).comp (continuous_mkJoint continuous_fst continuous_snd)

private theorem continuous_pair_jacobian₁ (net : OperatorChain N d_y d_w) (i : Fin N)
    (hc : ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ jacobian₁ net i p.1 p.2) := by
  rw [show (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ jacobian₁ net i p.1 p.2) =
      fun p ↦ clmToMatrixCLM _ _ (partialFDeriv₁ net i p.1 p.2) from by
    ext p j k; rw [jacobian₁_def, clmToMatrixCLM_apply]]
  exact (clmToMatrixCLM _ _).continuous.comp (continuous_pair_partialFDeriv₁ net i hc)

private theorem continuous_pair_jacobian₂ (net : OperatorChain N d_y d_w) (i : Fin N)
    (hc : ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ jacobian₂ net i p.1 p.2) := by
  have hp : Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦
      partialFDeriv₂ net i p.1 p.2) := by
    simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using
      (continuous_partialFDeriv₂ net i hc).comp (continuous_mkJoint continuous_fst continuous_snd)
  rw [show (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ jacobian₂ net i p.1 p.2) =
      fun p ↦ clmToMatrixCLM _ _ (partialFDeriv₂ net i p.1 p.2) from by
    ext p j k; rw [jacobian₂_def, clmToMatrixCLM_apply]]
  exact (clmToMatrixCLM _ _).continuous.comp hp

private theorem continuous_pair_fullHessian_entry {net : OperatorChain N d_y d_w}
    {C_df C_d2f L_f L_df L_d2f : ℝ} (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (i : Fin N) (j : Fin (d_y i.succ)) (α β : Fin (d_y i.castSucc + d_w i)) :
    Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦
      fullHessian net i (mkJoint p.1 p.2) j α β) :=
  (LipschitzWith.of_dist_le_mul (K := (⟨L_d2f, hop.l_d2f_pos.le⟩ : NNReal))
    (f := fun z : JointInput (d_y i.castSucc) (d_w i) ↦ fullHessian net i z j α β)
    fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    change |fullHessian net i z₁ j α β - fullHessian net i z₂ j α β| ≤ L_d2f * ‖z₁ - z₂‖
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hop.l_d2f_pos.le (norm_nonneg _)), sq_abs]
    have hle : ∑ j', ∑ α', ∑ β',
        (fullHessian net i z₁ j' α' β' - fullHessian net i z₂ j' α' β') ^ 2 ≤
        (L_d2f * ‖z₁ - z₂‖) ^ 2 :=
      (pow_le_pow_left₀ (tensorFrobeniusNorm_nonneg _) (hop.lip_fullHessian i z₁ z₂) 2).trans_eq'
        (tensorFrobeniusNorm_sq _)
    exact (Finset.single_le_sum (f := fun β' ↦ (fullHessian net i z₁ j α β' -
        fullHessian net i z₂ j α β') ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)).trans <|
      (Finset.single_le_sum (f := fun α' ↦ ∑ β', (fullHessian net i z₁ j α' β' -
          fullHessian net i z₂ j α' β') ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans <|
        (Finset.single_le_sum (f := fun j' ↦ ∑ α', ∑ β', (fullHessian net i z₁ j' α' β' -
            fullHessian net i z₂ j' α' β') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)).trans hle).continuous.comp
    (continuous_mkJoint continuous_fst continuous_snd)

end OperatorContinuity

private theorem abs_tensor_entry_le_of_contract_le {p r q : ℕ} {H : Tensor3 p r q} {C : ℝ}
    (hC : ∀ v : Euc q, ‖tensorVecContract H v‖ ≤ C * ‖v‖) (j : Fin p) (α : Fin r) (β : Fin q) :
    |H j α β| ≤ C := by
  let v : Euc q := EuclideanSpace.single β (1 : ℝ)
  rw [show H j α β = tensorVecContract H v j α by simp [v, tensorVecContract_apply]]
  exact (abs_matrix_entry_le_norm _ j α).trans ((hC v).trans (by simp [v]))

private theorem condExp_sum_mul_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {ι : Type*} [Fintype ι] (hm : m ≤ mΩ)
    {a b bCE : Ω → ι → ℝ} {C : ℝ} (ha_sm : ∀ k, StronglyMeasurable[m] (fun ω ↦ a ω k))
    (ha_bdd : ∀ k ω, |a ω k| ≤ C) (hb_int : ∀ k, Integrable (fun ω ↦ b ω k) P)
    (hb_pull : ∀ k, (fun ω ↦ bCE ω k) =ᵐ[P] P[fun ω' ↦ b ω' k | m]) :
    (∀ k, Integrable (fun ω ↦ a ω k * b ω k) P) ∧
      P[fun ω ↦ ∑ k : ι, a ω k * b ω k | m] =ᵐ[P] fun ω ↦ ∑ k : ι, a ω k * bCE ω k := by
  have hmul : ∀ k, Integrable (fun ω ↦ a ω k * b ω k) P ∧
      P[fun ω ↦ a ω k * b ω k | m] =ᵐ[P] fun ω ↦ a ω k * P[fun ω' ↦ b ω' k | m] ω := fun k ↦ by
    have hab : Integrable (fun ω ↦ a ω k * b ω k) P := ((hb_int k).norm.const_mul (max C 0)).mono'
      (((ha_sm k).mono hm).aestronglyMeasurable.mul (hb_int k).1)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((ha_bdd k ω).trans (le_max_left _ _)) (norm_nonneg _))
    exact ⟨hab, condExp_mul_of_stronglyMeasurable_left (ha_sm k) hab (hb_int k)⟩
  refine ⟨fun k ↦ (hmul k).1, ?_⟩
  have hsum : (fun ω ↦ ∑ k : ι, a ω k * b ω k) = ∑ k : ι, fun ω ↦ a ω k * b ω k := by
    ext ω; simp [Finset.sum_apply]
  filter_upwards [condExp_finsetSum (m := m) (μ := P) (s := Finset.univ) fun k _ ↦ (hmul k).1,
    ae_all_iff.mpr fun k ↦ (hmul k).2, ae_all_iff.mpr hb_pull] with ω hs hp hbp
  rw [hsum, show P[∑ k : ι, fun ω' ↦ a ω' k * b ω' k | m] ω =
      ∑ k : ι, P[fun ω' ↦ a ω' k * b ω' k | m] ω from by simpa [Finset.sum_apply] using hs]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hp k, ← hbp k]

private theorem condExp_tensorVecContract_apply {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {p r q : ℕ} (hm : m ≤ mΩ)
    {H : Ω → Tensor3 p r q} {Z : Ω → Euc q} {C : ℝ}
    (hH_meas : ∀ j α β, StronglyMeasurable[m] (fun ω ↦ H ω j α β))
    (hH_bdd : ∀ j α β ω, |H ω j α β| ≤ C) (hZ : Integrable Z P) :
    Integrable (fun ω ↦ tensorVecContract (H ω) (Z ω)) P ∧
      P[fun ω ↦ tensorVecContract (H ω) (Z ω) | m] =ᵐ[P]
        fun ω ↦ tensorVecContract (H ω) (P[Z | m] ω) := by
  have hentry_mul : ∀ j α, (∀ β : Fin q, Integrable (fun ω ↦ H ω j α β * (Z ω).ofLp β) P) ∧
      P[fun ω ↦ ∑ β : Fin q, H ω j α β * (Z ω).ofLp β | m] =ᵐ[P]
        fun ω ↦ ∑ β : Fin q, H ω j α β * (P[Z | m] ω).ofLp β := fun j α ↦
    condExp_sum_mul_eq hm (hH_meas j α) (hH_bdd j α)
      (fun β ↦ (eucCoordCLM q β).integrable_comp hZ)
      (fun β ↦ ((eucCoordCLM q β).comp_condExp_comm (m := m) hZ).trans
        (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)))
  let E (j : Fin p) (α : Fin r) : Matrix (Fin p) (Fin r) ℝ :=
    Matrix.of fun j' α' ↦ if j' = j ∧ α' = α then 1 else 0
  have hInt : Integrable (fun ω ↦ tensorVecContract (H ω) (Z ω)) P := by
    rw [show (fun ω ↦ tensorVecContract (H ω) (Z ω)) = fun ω ↦ ∑ j : Fin p, ∑ α : Fin r,
        (∑ β : Fin q, H ω j α β * (Z ω).ofLp β) • E j α from by
      ext ω j₀ α₀
      simp only [tensorVecContract_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E,
        Matrix.of_apply]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun α _ ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ j₀) h),
        Finset.sum_eq_single α₀ (fun α _ hα ↦ by simp [hα.symm])
          (fun h ↦ absurd (Finset.mem_univ α₀) h)]; simp]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun α _ ↦
        (MeasureTheory.integrable_finsetSum Finset.univ fun β _ ↦
          (hentry_mul j α).1 β).smul_const (E j α)
  refine ⟨hInt, ?_⟩
  have hentry : ∀ j α, (fun ω ↦ P[fun ω' ↦ tensorVecContract (H ω') (Z ω') | m] ω j α) =ᵐ[P]
      fun ω ↦ tensorVecContract (H ω) (P[Z | m] ω) j α := fun j α ↦ by
    have hcomm := ((matrixEntryCLM p r j α).comp_condExp_comm (m := m) hInt).trans
      (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦
        tensorVecContract_apply (H ω) (Z ω) j α))
    filter_upwards [hcomm, (hentry_mul j α).2] with ω hc hm'
    change (P[fun ω' ↦ tensorVecContract (H ω') (Z ω') | m] ω) j α = _ at hc
    exact (hc.trans hm').trans (tensorVecContract_apply (H ω) (P[Z | m] ω) j α).symm
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hentry j)] with ω hω
  ext j α; exact hω j α

private theorem aesm_adjoint_matrixToCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {p q : ℕ} {M : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hM : AEStronglyMeasurable M P) :
    AEStronglyMeasurable (fun ω ↦ ContinuousLinearMap.adjoint (matrixToCLM (M ω))) P :=
  (ContinuousLinearMap.adjoint.continuous.comp
    (matrixToCLMCLM p q).continuous).comp_aestronglyMeasurable hM

/-- Conditional expectation pull-out for an integrable random matrix acting via its adjoint on a
bounded `m`-measurable random vector:
`P[ω ↦ (matrixToCLM (M ω)).adjoint (v ω) | m] =ᵐ[P]
  fun ω ↦ (matrixToCLM (P[M | m] ω)).adjoint (v ω)`. -/
theorem condExp_adjoint_matrixToCLM_apply {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {p q : ℕ} (hm : m ≤ mΩ)
    {v : Ω → Euc p} {Cv : ℝ} (hv_meas : StronglyMeasurable[m] v) (hv_bdd : ∀ ω, ‖v ω‖ ≤ Cv)
    {M : Ω → Matrix (Fin p) (Fin q) ℝ} (hM : Integrable M P) :
    P[fun ω ↦ (ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (v ω) | m] =ᵐ[P]
      fun ω ↦ (ContinuousLinearMap.adjoint (matrixToCLM (P[M | m] ω))) (v ω) := by
  have h_prod_int :
      Integrable (fun ω ↦ (ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (v ω)) P :=
    (hM.norm.const_mul (max Cv 0)).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((aesm_adjoint_matrixToCLM hM.1).prodMk (hv_meas.mono hm).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ (norm_adjoint_matrixToCLM_apply_le (M ω) (v ω)).trans
        ((mul_le_mul_of_nonneg_left ((hv_bdd ω).trans (le_max_left _ _))
          (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hcoord : ∀ j : Fin q,
      (fun ω ↦ (P[fun ω' ↦ (ContinuousLinearMap.adjoint (matrixToCLM (M ω'))) (v ω') | m]
        ω).ofLp j) =ᵐ[P]
        fun ω ↦ ((ContinuousLinearMap.adjoint (matrixToCLM (P[M | m] ω))) (v ω)).ofLp j :=
    fun j ↦ by
    have hcomm_L := ((eucCoordCLM q j).comp_condExp_comm (m := m) h_prod_int).trans
      (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        change ((ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (v ω)).ofLp j =
          ∑ i : Fin p, (v ω).ofLp i * M ω i j
        rw [← matrixToCLM_transpose, matrixToCLM_apply_ofLp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, mul_comm]))
    have hpull := (condExp_sum_mul_eq hm
      (fun i ↦ (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable hv_meas)
      (fun i ω ↦ (PiLp.norm_apply_le _ i).trans (hv_bdd ω))
      (fun i ↦ (matrixEntryCLM p q i j).integrable_comp hM)
      (fun i ↦ ((matrixEntryCLM p q i j).comp_condExp_comm (m := m) hM).trans
        (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)))).2
    filter_upwards [hcomm_L, hpull] with ω hL hp
    change (P[fun ω' ↦ (ContinuousLinearMap.adjoint (matrixToCLM (M ω'))) (v ω') | m] ω).ofLp j =
      P[fun ω' ↦ ∑ i : Fin p, (v ω').ofLp i * M ω' i j | m] ω at hL
    change P[fun ω' ↦ ∑ i : Fin p, (v ω').ofLp i * M ω' i j | m] ω =
      ∑ i : Fin p, (v ω).ofLp i * (P[M | m] ω) i j at hp
    rw [hL, hp, ← matrixToCLM_transpose, matrixToCLM_apply_ofLp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, mul_comm]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext j; exact hω j

/-! ### Lemma 2: Biased term estimation (`main.tex:624–648`) -/

private theorem condExp_matrixDiff_taylor_ae_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ) {p s q r : ℕ}
    (J : Euc r → Euc q → Matrix (Fin p) (Fin s) ℝ) (H : Euc r → Euc q → Tensor3 p s r)
    (L_df L_d2f : ℝ) (hL_d2f : 0 ≤ L_d2f)
    (hJ_cont : Continuous (fun z : Euc r × Euc q ↦ J z.1 z.2))
    (hJ_lip : ∀ y₁ y₂ w, ‖J y₁ w - J y₂ w‖ ≤ L_df * ‖y₁ - y₂‖)
    (hH_meas : ∀ (y : Ω → Euc r) (w : Ω → Euc q), StronglyMeasurable[m] y →
      StronglyMeasurable[m] w → ∀ j α β, StronglyMeasurable[m] (fun ω ↦ H (y ω) (w ω) j α β))
    (hH_bdd : ∀ y v w, ‖tensorVecContract (H y w) v‖ ≤ L_df * ‖v‖)
    (hrem_le : ∀ y₁ y₂ w, ‖J y₂ w - J y₁ w - tensorVecContract (H y₁ w) (y₂ - y₁)‖ ≤
      L_d2f / 2 * ‖y₂ - y₁‖ ^ 2)
    {yPert yExact : Ω → Euc r} {w_i : Ω → Euc q}
    (hyPert_meas : AEStronglyMeasurable yPert P) (hyExact_meas : StronglyMeasurable[m] yExact)
    (hw_meas : StronglyMeasurable[m] w_i) (hy4 : Integrable (fun ω ↦ ‖yPert ω - yExact ω‖ ^ 4) P) :
    ∃ R : Ω → Matrix (Fin p) (Fin s) ℝ,
      P[fun ω' ↦ J (yPert ω') (w_i ω') - J (yExact ω') (w_i ω') | m] =ᵐ[P]
        (fun ω ↦ tensorVecContract (H (yExact ω) (w_i ω))
            (P[fun ω' ↦ yPert ω' - yExact ω' | m] ω) + P[R | m] ω) ∧
      (fun ω ↦ 2 * ‖P[R | m] ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ L_d2f ^ 2 * P[fun ω' ↦ ‖yPert ω' - yExact ω'‖ ^ 4 | m] ω := by
  let Z : Ω → Euc r := fun ω ↦ yPert ω - yExact ω
  have hZ := integrable_of_pow_four
    (hyPert_meas.sub (hyExact_meas.mono hm).aestronglyMeasurable) hy4
  let D : Ω → Matrix (Fin p) (Fin s) ℝ := fun ω ↦ J (yPert ω) (w_i ω) - J (yExact ω) (w_i ω)
  have hw_ae : AEStronglyMeasurable w_i P := (hw_meas.mono hm).aestronglyMeasurable
  have hD_int : Integrable D P := (hZ.norm.const_mul L_df).mono'
    ((hJ_cont.comp_aestronglyMeasurable (hyPert_meas.prodMk hw_ae)).sub
      (hJ_cont.comp_aestronglyMeasurable
        ((hyExact_meas.mono hm).aestronglyMeasurable.prodMk hw_ae)))
    (Filter.Eventually.of_forall fun ω ↦ hJ_lip (yPert ω) (yExact ω) (w_i ω))
  obtain ⟨hL_int, hL_ce⟩ := condExp_tensorVecContract_apply hm
    (hH_meas yExact w_i hyExact_meas hw_meas)
    (fun j α β ω ↦ abs_tensor_entry_le_of_contract_le (fun v ↦ hH_bdd (yExact ω) v (w_i ω)) j α β)
    hZ
  let L : Ω → Matrix (Fin p) (Fin s) ℝ := fun ω ↦ tensorVecContract (H (yExact ω) (w_i ω)) (Z ω)
  let R : Ω → Matrix (Fin p) (Fin s) ℝ := fun ω ↦ D ω - L ω
  have hR_int : Integrable R P := hD_int.sub hL_int
  have hR_sq_le : ∀ ω, ‖R ω‖ ^ 2 ≤ (L_d2f / 2 * ‖Z ω‖ ^ 2) ^ 2 := fun ω ↦ by
    dsimp only [R, D, L, Z]
    exact (sq_le_mul_sq_of_norm_le (div_nonneg hL_d2f zero_le_two) (sq_nonneg _)
      (hrem_le (yExact ω) (yPert ω) (w_i ω))).trans_eq (by ring)
  have hR2_int : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P :=
    (hy4.const_mul ((L_d2f / 2) ^ 2)).mono' (hR_int.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hR_sq_le ω).trans_eq (by ring))
  refine ⟨R, ?_, ?_⟩
  · have hadd := condExp_add hL_int hR_int m
    have hD_ce := condExp_congr_ae (m := m) (μ := P) (f := D)
      (g := (fun ω ↦ tensorVecContract (H (yExact ω) (w_i ω)) ((yPert - yExact) ω)) + R)
      (Filter.Eventually.of_forall fun ω ↦ show D ω =
        tensorVecContract (H (yExact ω) (w_i ω)) ((yPert - yExact) ω) + R ω by
        simp [R, D, L, Z])
    filter_upwards [hD_ce, hadd, hL_ce] with ω hd ha hl
    change P[D | m] ω = tensorVecContract (H (yExact ω) (w_i ω)) (P[Z | m] ω) + P[R | m] ω
    rw [hd, ha, Pi.add_apply]
    change P[fun ω' ↦ tensorVecContract (H (yExact ω') (w_i ω')) ((yPert - yExact) ω') | m] ω +
      P[R | m] ω = _
    rw [hl]; rfl
  · have hmono := condExp_mono (m := m) (hR2_int.const_mul 2) (hy4.const_mul (L_d2f ^ 2))
      (Filter.Eventually.of_forall fun ω ↦ by
        calc 2 * ‖R ω‖ ^ 2 ≤ 2 * (L_d2f / 2 * ‖Z ω‖ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (hR_sq_le ω) zero_le_two
          _ = 1 / 2 * (L_d2f ^ 2 * ‖Z ω‖ ^ 4) := by ring
          _ ≤ L_d2f ^ 2 * ‖Z ω‖ ^ 4 := by
              nlinarith [sq_nonneg L_d2f, pow_nonneg (norm_nonneg (Z ω)) 4])
    filter_upwards [norm_condExp_sq_ae_le (m := m) hR2_int,
      (condExp_smul (2 : ℝ) (fun ω' ↦ ‖R ω'‖ ^ 2) m).symm, hmono,
      condExp_smul (L_d2f ^ 2) (fun ω' ↦ ‖Z ω'‖ ^ 4) m] with ω hj hs1 hm' hs2
    calc 2 * ‖P[R | m] ω‖ ^ 2 ≤ 2 * P[fun ω' ↦ ‖R ω'‖ ^ 2 | m] ω := by gcongr
      _ = P[fun ω' ↦ 2 * ‖R ω'‖ ^ 2 | m] ω := hs1
      _ ≤ P[fun ω' ↦ L_d2f ^ 2 * ‖Z ω'‖ ^ 4 | m] ω := hm'
      _ = L_d2f ^ 2 * P[fun ω' ↦ ‖Z ω'‖ ^ 4 | m] ω := hs2

private theorem matrix_frob_sq_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {p s : ℕ} {D M R : Ω → Matrix (Fin p) (Fin s) ℝ} {B₁ B₂ : Ω → ℝ} {L_df : ℝ} (hL : 0 ≤ L_df)
    (hce : D =ᵐ[P] fun ω ↦ M ω + R ω) (hM : ∀ ω, ‖M ω‖ ≤ L_df * B₁ ω) (hB₁ : ∀ ω, 0 ≤ B₁ ω)
    (hR : (fun ω ↦ 2 * ‖R ω‖ ^ 2) ≤ᵐ[P] B₂) :
    (fun ω ↦ ‖D ω‖ ^ 2) ≤ᵐ[P] fun ω ↦ 2 * L_df ^ 2 * B₁ ω ^ 2 + B₂ ω := by
  filter_upwards [hce, hR] with ω hc hr
  rw [hc]; linarith [norm_add_sq_le_two (M ω) (R ω), sq_le_mul_sq_of_norm_le hL (hB₁ ω) (hM ω)]

private theorem condExp_jacobian₂_taylor {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ) {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    {d_w : Fin N → ℕ} {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    {yPert yExact : Ω → Euc (d_y i.castSucc)} {w_i : Ω → Euc (d_w i)}
    (hyPert_meas : AEStronglyMeasurable yPert P) (hyExact_meas : StronglyMeasurable[m] yExact)
    (hw_meas : StronglyMeasurable[m] w_i) (hy4 : Integrable (fun ω ↦ ‖yPert ω - yExact ω‖ ^ 4) P) :
    ∃ R : Ω → Matrix (Fin (d_y i.succ)) (Fin (d_w i)) ℝ,
      P[fun ω' ↦ jacobian₂ net i (yPert ω') (w_i ω') -
          jacobian₂ net i (yExact ω') (w_i ω') | m] =ᵐ[P]
        (fun ω ↦ tensorVecContract (mixedHessian₂₁ net i (yExact ω) (w_i ω))
            (P[fun ω' ↦ yPert ω' - yExact ω' | m] ω) + P[R | m] ω) ∧
      (fun ω ↦ 2 * ‖P[R | m] ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ L_d2f ^ 2 * P[fun ω' ↦ ‖yPert ω' - yExact ω'‖ ^ 4 | m] ω :=
  condExp_matrixDiff_taylor_ae_le hm (jacobian₂ net i) (mixedHessian₂₁ net i) L_df L_d2f
    hop.l_d2f_pos.le (continuous_pair_jacobian₂ net i (hop.contDiff_one i))
    (hop.norm_jacobian₂_sub_le i) (fun y w hy hw j α β ↦ by
      rw [show (fun ω ↦ mixedHessian₂₁ net i (y ω) (w ω) j α β) = fun ω ↦ fullHessian net i
          (mkJoint (y ω) (w ω)) j (finSumFinEquiv (Sum.inr α)) (finSumFinEquiv (Sum.inl β)) from
        by ext ω; exact mixedHessian₂₁_eq_fullHessian net i (hop.contDiff i) (y ω) (w ω) j α β]
      exact (continuous_pair_fullHessian_entry hop i j _ _).comp_stronglyMeasurable (hy.prodMk hw))
    (hop.frobeniusNorm_tensorVecContract_mixedHessian₂₁_le i)
    (hop.norm_jacobian₂_taylor_remainder_le i) hyPert_meas hyExact_meas hw_meas hy4

/-- Lemma 2 (`lemma:biased term estimation`, `main.tex:624–648`) in the induced operator norm for
`jacobian₂`: `‖E^m[∇₂ f_i(yPert, w_i) - ∇₂ f_i(yExact, w_i)]‖_op² ≤
2 C_{∇²f}² ‖E^m[yPert - yExact]‖² + L_{∇²f}² E^m[‖yPert - yExact‖⁴]` a.s. -/
theorem condExp_jacobian₂_sub_opNorm_sq_ae_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    {yPert yExact : Ω → EuclideanSpace ℝ (Fin (d_y i.castSucc))}
    {w_i : Ω → EuclideanSpace ℝ (Fin (d_w i))}
    (hyPert_meas : AEStronglyMeasurable yPert P) (hyExact_meas : StronglyMeasurable[m] yExact)
    (hw_meas : StronglyMeasurable[m] w_i)
    (hy4 : Integrable (fun ω ↦ ‖yPert ω - yExact ω‖ ^ 4) P) :
    (fun ω ↦ ‖matrixToCLM (P[fun ω' ↦ jacobian₂ net i (yPert ω') (w_i ω') -
        jacobian₂ net i (yExact ω') (w_i ω') | m] ω)‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * C_d2f ^ 2 * ‖P[fun ω' ↦ yPert ω' - yExact ω' | m] ω‖ ^ 2 +
        L_d2f ^ 2 * P[fun ω' ↦ ‖yPert ω' - yExact ω'‖ ^ 4 | m] ω := by
  obtain ⟨R, hce, hrem⟩ := condExp_jacobian₂_taylor hm hop i hyPert_meas hyExact_meas hw_meas hy4
  filter_upwards [hce, hrem] with ω hc hr
  rw [hc, matrixToCLM_add]
  have h2 := norm_add_sq_le_two (matrixToCLM (tensorVecContract
    (mixedHessian₂₁ net i (yExact ω) (w_i ω)) (P[fun ω' ↦ yPert ω' - yExact ω' | m] ω)))
    (matrixToCLM (P[R | m] ω))
  have hlin := sq_le_mul_sq_of_norm_le hop.c_d2f_pos.le (norm_nonneg _)
    (hop.opNorm_tensorVecContract_mixedHessian₂₁_le i (yExact ω)
      (P[fun ω' ↦ yPert ω' - yExact ω' | m] ω) (w_i ω))
  have hmat := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (opNorm_matrixToCLM_le_frobeniusNorm (P[R | m] ω))
  linarith

/-- Lemma 2 (`lemma:biased term estimation`) in Frobenius norm for `jacobian₂`:
`‖E^m[jacobian₂(yPert, w_i) - jacobian₂(yExact, w_i)]‖² ≤
2 L_{∇f}² ‖E^m[yPert - yExact]‖² + L_{∇²f}² E^m[‖yPert - yExact‖⁴]` a.s. -/
theorem condExp_jacobian₂_sub_frobenius_sq_ae_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    {yPert yExact : Ω → EuclideanSpace ℝ (Fin (d_y i.castSucc))}
    {w_i : Ω → EuclideanSpace ℝ (Fin (d_w i))}
    (hyPert_meas : AEStronglyMeasurable yPert P) (hyExact_meas : StronglyMeasurable[m] yExact)
    (hw_meas : StronglyMeasurable[m] w_i)
    (hy4 : Integrable (fun ω ↦ ‖yPert ω - yExact ω‖ ^ 4) P) :
    (fun ω ↦ ‖P[fun ω' ↦ jacobian₂ net i (yPert ω') (w_i ω') -
        jacobian₂ net i (yExact ω') (w_i ω') | m] ω‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * L_df ^ 2 * ‖P[fun ω' ↦ yPert ω' - yExact ω' | m] ω‖ ^ 2 +
        L_d2f ^ 2 * P[fun ω' ↦ ‖yPert ω' - yExact ω'‖ ^ 4 | m] ω := by
  obtain ⟨R, hce, hrem⟩ := condExp_jacobian₂_taylor hm hop i hyPert_meas hyExact_meas hw_meas hy4
  exact matrix_frob_sq_ae_le hop.l_df_pos.le hce
    (fun ω ↦ hop.frobeniusNorm_tensorVecContract_mixedHessian₂₁_le i (yExact ω) _ (w_i ω))
    (fun _ ↦ norm_nonneg _) hrem

/-- Lemma 2 (`lemma:biased term estimation`) in Frobenius norm for `jacobian₁`:
`‖E^m[jacobian₁(yPert, w_i) - jacobian₁(yExact, w_i)]‖² ≤
2 L_{∇f}² ‖E^m[yPert - yExact]‖² + L_{∇²f}² E^m[‖yPert - yExact‖⁴]` a.s. -/
theorem condExp_jacobian₁_sub_frobenius_sq_ae_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    {yPert yExact : Ω → EuclideanSpace ℝ (Fin (d_y i.castSucc))}
    {w_i : Ω → EuclideanSpace ℝ (Fin (d_w i))}
    (hyPert_meas : AEStronglyMeasurable yPert P) (hyExact_meas : StronglyMeasurable[m] yExact)
    (hw_meas : StronglyMeasurable[m] w_i)
    (hy4 : Integrable (fun ω ↦ ‖yPert ω - yExact ω‖ ^ 4) P) :
    (fun ω ↦ ‖P[fun ω' ↦ jacobian₁ net i (yPert ω') (w_i ω') -
        jacobian₁ net i (yExact ω') (w_i ω') | m] ω‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * L_df ^ 2 * ‖P[fun ω' ↦ yPert ω' - yExact ω' | m] ω‖ ^ 2 +
        L_d2f ^ 2 * P[fun ω' ↦ ‖yPert ω' - yExact ω'‖ ^ 4 | m] ω := by
  obtain ⟨R, hce, hrem⟩ := condExp_matrixDiff_taylor_ae_le hm (jacobian₁ net i)
    (pureHessian₁₁ net i) L_df L_d2f hop.l_d2f_pos.le
    (continuous_pair_jacobian₁ net i (hop.contDiff_one i)) (hop.norm_jacobian₁_sub_le i)
    (fun y w hy hw j α β ↦ by
      rw [show (fun ω ↦ pureHessian₁₁ net i (y ω) (w ω) j α β) = fun ω ↦ fullHessian net i
          (mkJoint (y ω) (w ω)) j (finSumFinEquiv (Sum.inl α)) (finSumFinEquiv (Sum.inl β)) from
        by ext ω; exact pureHessian₁₁_eq_fullHessian net i (hop.contDiff i) (y ω) (w ω) j α β]
      exact (continuous_pair_fullHessian_entry hop i j _ _).comp_stronglyMeasurable (hy.prodMk hw))
    (hop.frobeniusNorm_tensorVecContract_pureHessian₁₁_le i)
    (hop.norm_jacobian₁_taylor_remainder_le i) hyPert_meas hyExact_meas hw_meas hy4
  exact matrix_frob_sq_ae_le hop.l_df_pos.le hce
    (fun ω ↦ hop.frobeniusNorm_tensorVecContract_pureHessian₁₁_le i (yExact ω) _ (w_i ω))
    (fun _ ↦ norm_nonneg _) hrem

section HasPassFiltrationsHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}

private theorem HasPassFiltrations.sm_forwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (t : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t 0] (fun ω ↦ forwardPass net (x t ω) (w t ω) k) :=
  hf.stronglyMeasurable_forwardPass (fun j ↦ (hop.contDiff_one j).continuous) t k

private theorem HasPassFiltrations.aesm_pertForwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (t : ℕ) (k : Fin (N + 1)) :
    AEStronglyMeasurable (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) k) P :=
  ((hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous) t k).mono
    (hf.𝒢_le t k)).aestronglyMeasurable

private theorem HasPassFiltrations.aesm_pertForwardPass_sub
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (t : ℕ) (k : Fin (N + 1)) :
    AEStronglyMeasurable (fun ω ↦
      pertForwardPass net (x t ω) (w t ω) (δ t ω) k - forwardPass net (x t ω) (w t ω) k) P :=
  (hf.aesm_pertForwardPass hop t k).sub
    ((hf.sm_forwardPass hop t k).mono (hf.𝒢_le t 0)).aestronglyMeasurable

private theorem HasPassFiltrations.sm_w_coord (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (t : ℕ) (i : Fin N) : StronglyMeasurable[𝒢 t 0] (fun ω ↦ (w t ω).ofLp i) :=
  (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
    ((hf.stronglyMeasurable_w t).mono (hf.le_𝒢₀ t))

private theorem HasPassFiltrations.integrable_δ_pow_four
    (_hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (i : Fin N) (hi : (i : ℕ) < N - 1) : Integrable (fun ω ↦ ‖δ t ω i‖ ^ 4) P := by
  have h := hδ4 ⟨i, hi⟩; rwa [show fwdIdx ⟨i, hi⟩ = i from Fin.ext (val_fwdIdx ⟨i, hi⟩)] at h

/-- Specialized Lemma 2 (`lemma:biased term estimation`, `main.tex:624–648`) at
`m = 𝒢 t i.castSucc` in the induced operator norm for `jacobian₂`. -/
theorem HasPassFiltrations.lemma_biased_term_estimation_opNorm [IsFiniteMeasure P]
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P) (i : Fin N) :
    (fun ω ↦ ‖matrixToCLM (P[fun ω' ↦
        jacobian₂ net i (pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc)
          ((w t ω').ofLp i) -
        jacobian₂ net i (forwardPass net (x t ω') (w t ω') i.castSucc) ((w t ω').ofLp i) |
        𝒢 t i.castSucc] ω)‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * C_d2f ^ 2 * ‖P[fun ω' ↦
          pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
          forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t i.castSucc] ω‖ ^ 2 +
        L_d2f ^ 2 * P[fun ω' ↦
          ‖pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
            forwardPass net (x t ω') (w t ω') i.castSucc‖ ^ 4 | 𝒢 t i.castSucc] ω :=
  condExp_jacobian₂_sub_opNorm_sq_ae_le (hf.𝒢_le t i.castSucc) hop i
    (hf.aesm_pertForwardPass hop t i.castSucc)
    ((hf.sm_forwardPass hop t i.castSucc).mono ((𝒢 t).mono (Fin.zero_le _)))
    ((hf.sm_w_coord t i).mono ((𝒢 t).mono (Fin.zero_le _)))
    (hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc i.isLt)

/-- Specialized Lemma 2 (`lemma:biased term estimation`, `main.tex:624–648`) at
`m = 𝒢 t i.castSucc` in the Frobenius norm for `jacobian₂`. -/
theorem HasPassFiltrations.lemma_biased_term_estimation_frobenius [IsFiniteMeasure P]
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P) (i : Fin N) :
    (fun ω ↦ ‖P[fun ω' ↦
        jacobian₂ net i (pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc)
          ((w t ω').ofLp i) -
        jacobian₂ net i (forwardPass net (x t ω') (w t ω') i.castSucc) ((w t ω').ofLp i) |
        𝒢 t i.castSucc] ω‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * L_df ^ 2 * ‖P[fun ω' ↦
          pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
          forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t i.castSucc] ω‖ ^ 2 +
        L_d2f ^ 2 * P[fun ω' ↦
          ‖pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
            forwardPass net (x t ω') (w t ω') i.castSucc‖ ^ 4 | 𝒢 t i.castSucc] ω :=
  condExp_jacobian₂_sub_frobenius_sq_ae_le (hf.𝒢_le t i.castSucc) hop i
    (hf.aesm_pertForwardPass hop t i.castSucc)
    ((hf.sm_forwardPass hop t i.castSucc).mono ((𝒢 t).mono (Fin.zero_le _)))
    ((hf.sm_w_coord t i).mono ((𝒢 t).mono (Fin.zero_le _)))
    (hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc i.isLt)

end HasPassFiltrationsHelpers

/-! ### Pointwise and integrated fourth-moment bounds -/

private theorem norm_adjoint_partialFDeriv₁_sub_apply_sq_le {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    {d_w : Fin N → ℕ} {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : Euc (d_y i.castSucc)) (w : Euc (d_w i)) (v : Euc (d_y i.succ)) :
    ‖(ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₁ w) -
        ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₂ w)) v‖ ^ 2 ≤
      L_df ^ 2 * ‖v‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans
    (hop.norm_adjoint_partialFDeriv_blocks_sq_le i y₁ y₂ w v)

/-- Pointwise fourth-power forward error bound (`main.tex:738`) for any layer `m < N`. -/
theorem norm_pertForwardPass_sub_pow_four_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y)
    (m : Fin (N + 1)) (hm : (m : ℕ) < N) :
    ‖pertForwardPass net x₀ w₀ δ₀ m - forwardPass net x₀ w₀ m‖ ^ 4 ≤
      8 * ∑ k ∈ Finset.range (m : ℕ),
        (8 * L_f ^ 4) ^ ((m : ℕ) - 1 - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 4 else 0) := by
  induction hn : (m : ℕ) generalizing m with
  | zero => have hm0 : m = 0 := Fin.ext hn; subst hm0; simp
  | succ n ih =>
    have hnN : n < N := by omega
    let i : Fin N := ⟨n, hnN⟩
    have hmi : m = i.succ := Fin.ext (by simp [i, hn]); subst hmi
    have ih' := ih i.castSucc (by simp [i]; omega) (by simp [i])
    set yP := pertForwardPass net x₀ w₀ δ₀ i.castSucc
    set yE := forwardPass net x₀ w₀ i.castSucc
    have hsplit : ‖pertForwardPass net x₀ w₀ δ₀ i.succ - forwardPass net x₀ w₀ i.succ‖ ^ 4 ≤
        8 * L_f ^ 4 * ‖yP - yE‖ ^ 4 + 8 * ‖δ₀ i‖ ^ 4 := by
      rw [pertForwardPass_succ, forwardPass_succ,
        show net.op i yP (w₀.ofLp i) + δ₀ i - net.op i yE (w₀.ofLp i) =
          (net.op i yP (w₀.ofLp i) - net.op i yE (w₀.ofLp i)) + δ₀ i by abel]
      have hpow := (pow_le_pow_left₀ (norm_nonneg _) (hop.lip_op i yP yE (w₀.ofLp i)) 4).trans_eq
        (mul_pow _ _ _)
      linarith [norm_add_pow_four_le_eight
        (net.op i yP (w₀.ofLp i) - net.op i yE (w₀.ofLp i)) (δ₀ i)]
    let g : ℕ → ℝ := fun k ↦ if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 4 else 0
    have hstep : 8 * L_f ^ 4 * ‖yP - yE‖ ^ 4 + 8 * ‖δ₀ i‖ ^ 4 ≤
        8 * L_f ^ 4 * (8 * ∑ k ∈ Finset.range n, (8 * L_f ^ 4) ^ (n - 1 - k) * g k) + 8 * g n := by
      rw [show g n = ‖δ₀ i‖ ^ 4 by simp [g, hnN, i]]; gcongr
    exact hsplit.trans (hstep.trans_eq (geom_rec_sum_range (8 * L_f ^ 4) 8 n g))

/-- Pointwise fourth-power error bound for the zero-backward-noise pass `v̂_k - v_k`. -/
theorem norm_zeroEpsBackwardPass_sub_pow_four_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y)
    (k : Fin (N + 1)) :
    ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) k - backwardPass net x₀ w₀ k‖ ^ 4 ≤
      8 * constCv N C_df ^ 4 * L_df ^ 4 * ∑ m ∈ Finset.Ico (k : ℕ) N,
        (8 * C_df ^ 4) ^ (m - (k : ℕ)) *
          (if hm : m < N then
            ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
              forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4
          else 0) := by
  refine Fin.reverseInduction (by simp) (fun i ih ↦ ?_) k
  let Cv := constCv N C_df
  set yP := pertForwardPass net x₀ w₀ δ₀ i.castSucc; set yE := forwardPass net x₀ w₀ i.castSucc
  set vZ := pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) i.succ
  set vE := backwardPass net x₀ w₀ i.succ
  set A₁ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yP (w₀.ofLp i))
  set A₀ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yE (w₀.ofLp i))
  have hsplit : ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) i.castSucc -
      backwardPass net x₀ w₀ i.castSucc‖ ^ 4 ≤
      8 * C_df ^ 4 * ‖vZ - vE‖ ^ 4 + 8 * Cv ^ 4 * L_df ^ 4 * ‖yP - yE‖ ^ 4 := by
    rw [pertBackwardPass_castSucc, backwardPass_castSucc, add_zero,
      show A₁ vZ - A₀ vE = A₁ (vZ - vE) + (A₁ - A₀) vE by simp only [map_sub, sub_apply]; abel]
    have hb1 : ‖A₁ (vZ - vE)‖ ^ 4 ≤ C_df ^ 4 * ‖vZ - vE‖ ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by simpa only [A₁, LinearIsometryEquiv.norm_map] using
          hop.opNorm_partialFDeriv₁_le i yP (w₀.ofLp i)) (norm_nonneg _))) 4).trans_eq
        (mul_pow _ _ _)
    have hb2 : ‖(A₁ - A₀) vE‖ ^ 4 ≤ Cv ^ 4 * L_df ^ 4 * ‖yP - yE‖ ^ 4 := by
      have h2 := (norm_adjoint_partialFDeriv₁_sub_apply_sq_le hop i yP yE (w₀.ofLp i) vE).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hop.norm_backwardPass_sq_le hdN x₀ w₀ i.succ) (sq_nonneg _))
          (sq_nonneg _)).trans_eq (by
            dsimp only [Cv]; ring :
            L_df ^ 2 * constCv N C_df ^ 2 * ‖yP - yE‖ ^ 2 = Cv ^ 2 * L_df ^ 2 * ‖yP - yE‖ ^ 2))
      exact ((pow_le_pow_left₀ (sq_nonneg _) h2 2).trans_eq' (by ring)).trans_eq (by ring)
    linarith [norm_add_pow_four_le_eight (A₁ (vZ - vE)) ((A₁ - A₀) vE)]
  let g : ℕ → ℝ := fun m ↦ if hm : m < N then
    ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
      forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4 else 0
  let A : ℝ := 8 * Cv ^ 4 * L_df ^ 4
  have hstep : 8 * C_df ^ 4 * ‖vZ - vE‖ ^ 4 + A * ‖yP - yE‖ ^ 4 ≤
      8 * C_df ^ 4 * (A * ∑ m ∈ Finset.Ico (i.succ : ℕ) N,
        (8 * C_df ^ 4) ^ (m - (i.succ : ℕ)) * g m) + A * g (i : ℕ) := by
    rw [show g (i : ℕ) = ‖yP - yE‖ ^ 4 by simp only [g, i.isLt, ↓reduceDIte]; rfl]; gcongr
  exact hsplit.trans
    (hstep.trans_eq (by rw [add_comm]; exact geom_rec_Ico_mul A (8 * C_df ^ 4) i g))

private theorem integral_le_mul_sum_ite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {N : ℕ} (s : Finset ℕ) (hs : ∀ m ∈ s, m < N) (A : ℝ) (w : ℕ → ℝ)
    {F : Ω → ℝ} {G : (m : ℕ) → m < N → Ω → ℝ}
    (hF : Integrable F P) (hG : ∀ (m : ℕ) (hm : m < N), m ∈ s → Integrable (G m hm) P)
    (hpt : ∀ ω, F ω ≤ A * ∑ m ∈ s, w m * (if hm : m < N then G m hm ω else 0)) :
    ∫ ω, F ω ∂P ≤ A * ∑ m ∈ s, w m * (if hm : m < N then ∫ ω, G m hm ω ∂P else 0) := by
  have hint : ∀ m ∈ s, Integrable (fun ω ↦ w m * (if hm : m < N then G m hm ω else 0)) P :=
    fun m hm ↦ by
      have hmN := hs m hm; simpa only [hmN, ↓reduceDIte] using (hG m hmN hm).const_mul (w m)
  refine (integral_mono hF ((MeasureTheory.integrable_finsetSum s hint).const_mul A)
    hpt).trans_eq ?_
  rw [integral_const_mul, MeasureTheory.integral_finsetSum s hint]
  exact congr_arg (A * ·) (Finset.sum_congr rfl fun m hm ↦ by
    have hmN := hs m hm; simp only [hmN, ↓reduceDIte, integral_const_mul])

private theorem integral_norm_condExp_three_le {Ω E_X E_Y : Type*}
    {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [CompleteSpace E_X]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [CompleteSpace E_Y]
    (hm : m ≤ mΩ) (c₁ c₂ c₃ C_A : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hCA : 0 ≤ C_A)
    {X : Ω → E_X} {Y : Ω → E_Y} {A : Ω → (E_Y →L[ℝ] E_X)} {T₂ T₃ S₂ S₃ : Ω → E_X} {B₂ B₃ : Ω → ℝ}
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P)
    (hA_int : Integrable (fun ω ↦ A ω (Y ω)) P) (hT₂ : Integrable T₂ P) (hT₃ : Integrable T₃ P)
    (hA_bdd : ∀ ω, ‖A ω‖ ≤ C_A) (hX_eq : X = fun ω ↦ A ω (Y ω) + T₂ ω + T₃ ω)
    (hceA : P[fun ω ↦ A ω (Y ω) | m] =ᵐ[P] fun ω ↦ A ω (P[Y | m] ω))
    (hS₂ : S₂ =ᵐ[P] P[T₂ | m]) (hS₃ : S₃ =ᵐ[P] P[T₃ | m])
    (hU_ae : (fun ω ↦ ‖S₂ ω‖ ^ 2) ≤ᵐ[P] B₂) (hV_ae : (fun ω ↦ ‖S₃ ω‖ ^ 2) ≤ᵐ[P] B₃)
    (hB₂ : Integrable B₂ P) (hB₃ : Integrable B₃ P)
    (hpt : ∀ a b c : E_X, ‖a + b + c‖ ^ 2 ≤ c₁ * ‖a‖ ^ 2 + c₂ * ‖b‖ ^ 2 + c₃ * ‖c‖ ^ 2) :
    ∫ ω, ‖P[X | m] ω‖ ^ 2 ∂P ≤
      c₁ * C_A ^ 2 * ∫ ω, ‖P[Y | m] ω‖ ^ 2 ∂P + c₂ * ∫ ω, B₂ ω ∂P + c₃ * ∫ ω, B₃ ω ∂P := by
  have hp1 := (integrable_norm_condExp_sq hm hY2).const_mul (c₁ * C_A ^ 2)
  have hp2 := hB₂.const_mul c₂; have hp3 := hB₃.const_mul c₃
  have hce : P[X | m] =ᵐ[P] fun ω ↦ A ω (P[Y | m] ω) + S₂ ω + S₃ ω := by
    rw [hX_eq]
    filter_upwards [condExp_add (hA_int.add hT₂) hT₃ m, condExp_add hA_int hT₂ m,
      hceA, hS₂, hS₃] with ω h1 h2 hA hs2 hs3
    rw [show P[fun ω' ↦ A ω' (Y ω') + T₂ ω' + T₃ ω' | m] ω =
        P[(fun ω' ↦ A ω' (Y ω')) + T₂ | m] ω + P[T₃ | m] ω from h1,
      show P[(fun ω' ↦ A ω' (Y ω')) + T₂ | m] ω =
        P[fun ω' ↦ A ω' (Y ω') | m] ω + P[T₂ | m] ω from h2, hA, hs2, hs3]
  refine (integral_mono_ae (integrable_norm_condExp_sq hm hX2) ((hp1.add hp2).add hp3) ?_).trans_eq
    ?_
  · filter_upwards [hce, hU_ae, hV_ae] with ω hω hU hV
    rw [hω, Pi.add_apply, Pi.add_apply]
    have hA : ‖A ω (P[Y | m] ω)‖ ^ 2 ≤ C_A ^ 2 * ‖P[Y | m] ω‖ ^ 2 :=
      sq_le_mul_sq_of_norm_le hCA (norm_nonneg _)
        (((A ω).le_opNorm (P[Y | m] ω)).trans
          (mul_le_mul_of_nonneg_right (hA_bdd ω) (norm_nonneg _)))
    calc ‖A ω (P[Y | m] ω) + S₂ ω + S₃ ω‖ ^ 2
      _ ≤ c₁ * ‖A ω (P[Y | m] ω)‖ ^ 2 + c₂ * ‖S₂ ω‖ ^ 2 + c₃ * ‖S₃ ω‖ ^ 2 := hpt _ _ _
      _ ≤ c₁ * (C_A ^ 2 * ‖P[Y | m] ω‖ ^ 2) + c₂ * B₂ ω + c₃ * B₃ ω := by gcongr
      _ = c₁ * C_A ^ 2 * ‖P[Y | m] ω‖ ^ 2 + c₂ * B₂ ω + c₃ * B₃ ω := by ring
  · exact (integral_add (hp1.add hp2) hp3).trans
      ((congrArg₂ (· + ·) (integral_add hp1 hp2) (integral_const_mul c₃ B₃)).trans (by
        rw [integral_const_mul, integral_const_mul]))

section HasPassFiltrationsMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}

/-- Integrated fourth-moment forward error bound (`main.tex:738`) for any layer `m < N`. -/
theorem HasPassFiltrations.integral_norm_pertForwardPass_sub_pow_four_le
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (m : Fin (N + 1)) (hm : (m : ℕ) < N) :
    ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) m -
        forwardPass net (x t ω) (w t ω) m‖ ^ 4 ∂P ≤
      8 * ∑ k ∈ Finset.range (m : ℕ), (8 * L_f ^ 4) ^ ((m : ℕ) - 1 - k) *
        (if hk : k < N then ∫ ω, ‖δ t ω ⟨k, hk⟩‖ ^ 4 ∂P else 0) :=
  integral_le_mul_sum_ite (Finset.range (m : ℕ)) (fun _ hk ↦ (Finset.mem_range.mp hk).trans hm)
    8 (fun k ↦ (8 * L_f ^ 4) ^ ((m : ℕ) - 1 - k))
    (hf.integrable_pow_four_pertForwardPass_sub hop hδ4 m hm)
    (fun k hkN hk ↦ hf.integrable_δ_pow_four hδ4 ⟨k, hkN⟩
      (by have := Finset.mem_range.mp hk; dsimp only; omega))
    fun ω ↦ norm_pertForwardPass_sub_pow_four_le hop (x t ω) (w t ω) (δ t ω) m hm

/-- Integrated fourth-moment error bound for the zero-backward-noise pass `v̂_k - v_k`
(`1 ≤ k ≤ N`). -/
theorem HasPassFiltrations.integral_norm_zeroEpsBackwardPass_sub_pow_four_le
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ} (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (k : Fin (N + 1)) (hk : 1 ≤ (k : ℕ)) :
    ∫ ω, ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) k -
        backwardPass net (x t ω) (w t ω) k‖ ^ 4 ∂P ≤
      8 * constCv N C_df ^ 4 * L_df ^ 4 * ∑ m ∈ Finset.Ico (k : ℕ) N,
        (8 * C_df ^ 4) ^ (m - (k : ℕ)) *
          (if hm : m < N then
            ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨m, Nat.lt_succ_of_lt hm⟩ -
              forwardPass net (x t ω) (w t ω) ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4 ∂P
          else 0) :=
  integral_le_mul_sum_ite (Finset.Ico (k : ℕ) N) (fun _ hm ↦ (Finset.mem_Ico.mp hm).2)
    (8 * constCv N C_df ^ 4 * L_df ^ 4) (fun m ↦ (8 * C_df ^ 4) ^ (m - (k : ℕ)))
    (hf.integrable_pow_four_zeroEpsBackwardPass_sub hop hdN hδ4 k hk)
    (fun m hmN _ ↦
      hf.integrable_pow_four_pertForwardPass_sub hop hδ4 ⟨m, Nat.lt_succ_of_lt hmN⟩ hmN)
    fun ω ↦ norm_zeroEpsBackwardPass_sub_pow_four_le hop hdN (x t ω) (w t ω) (δ t ω) k

/-! ### Conditional `𝒢 t 0` bias propagation (`main.tex:706–740`) -/

private theorem forward_condExp_step_le (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (i : Fin N) (hi : (i.succ : ℕ) < N) :
    ∫ ω, ‖P[fun ω' ↦ pertForwardPass net (x t ω') (w t ω') (δ t ω') i.succ -
        forwardPass net (x t ω') (w t ω') i.succ | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      4 * C_df ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
          forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t 0] ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖P[fun ω' ↦ δ t ω' i | 𝒢 t i.castSucc] ω‖ ^ 2 ∂P +
        L_df ^ 2 * ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
          forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 ∂P := by
  let yP (ω : Ω) := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
  let yE (ω : Ω) := forwardPass net (x t ω) (w t ω) i.castSucc
  let Z (ω : Ω) := yP ω - yE ω
  have hy4 := hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc i.isLt
  have hZ := integrable_of_pow_four (hf.aesm_pertForwardPass_sub hop t i.castSucc) hy4
  have hZ_succ4 := hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.succ hi
  have hZ_succ := integrable_of_pow_four (hf.aesm_pertForwardPass_sub hop t i.succ) hZ_succ4
  have hδ2_i := integrable_norm_sq_of_integrable_norm_pow_four
    (hf.integrable_δ_pow_four hδ4 i (by simp only [Fin.val_succ] at hi; omega))
  have hδ_int := integrable_of_integrable_norm_sq
    ((hf.stronglyMeasurable_δ t i).mono (hf.𝒢_le t i.succ)).aestronglyMeasurable hδ2_i
  let A (ω : Ω) := partialFDeriv₁ net i (yE ω) ((w t ω).ofLp i)
  have hA_sm : StronglyMeasurable[𝒢 t 0] A :=
    (continuous_pair_partialFDeriv₁ net i (hop.contDiff_one i)).comp_stronglyMeasurable
      ((hf.sm_forwardPass hop t i.castSucc).prodMk (hf.sm_w_coord t i))
  have hA_bdd : ∀ ω, ‖A ω‖ ≤ C_df := fun ω ↦ hop.opNorm_partialFDeriv₁_le i _ _
  have hAZ_int := integrable_clm_apply_of_norm_le (hA_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable
    hA_bdd (hf.aesm_pertForwardPass_sub hop t i.castSucc) hZ
  let R (ω : Ω) := (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.succ -
    forwardPass net (x t ω) (w t ω) i.succ) - δ t ω i - A ω (Z ω)
  have hR_int : Integrable R P := (hZ_succ.sub hδ_int).sub hAZ_int
  have hR_bd : ∀ ω, ‖R ω‖ ≤ L_df / 2 * ‖Z ω‖ ^ 2 := fun ω ↦ by
    rw [show R ω = net.op i (yP ω) ((w t ω).ofLp i) - net.op i (yE ω) ((w t ω).ofLp i) -
        A ω (Z ω) by simp only [R, yP, yE, pertForwardPass_succ, forwardPass_succ]; abel_nf]
    exact hop.norm_op_taylor_remainder_le i _ _ ((w t ω).ofLp i)
  have hR2_int : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P := (hy4.const_mul ((L_df / 2) ^ 2)).mono'
    (hR_int.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_mul_sq_of_norm_le (div_nonneg hop.l_df_pos.le zero_le_two) (sq_nonneg _)
        (hR_bd ω)).trans_eq (by ring))
  have hint := integral_norm_condExp_three_le (hf.𝒢_le t 0) 4 4 2 C_df (by norm_num) (by norm_num)
    (by norm_num) hop.c_df_pos.le (integrable_norm_sq_of_integrable_norm_pow_four hZ_succ4)
    (integrable_norm_sq_of_integrable_norm_pow_four hy4) hAZ_int hR_int hδ_int hA_bdd
    (by ext ω; simp only [R, Z, yP, yE]; abel_nf) (condExp_clm_apply (hf.𝒢_le t 0) hA_sm hA_bdd hZ)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (integrable_norm_condExp_sq (hf.𝒢_le t 0) hR2_int)
    (integrable_norm_condExp_sq (hf.𝒢_le t 0) hδ2_i)
    fun a b c ↦ by linarith [norm_add_sq_le_two (a + b) c, norm_add_sq_le_two a b]
  have hR_le : 4 * ∫ ω, ‖P[R | 𝒢 t 0] ω‖ ^ 2 ∂P ≤ L_df ^ 2 * ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
    have h1 := integral_norm_condExp_sq_le (hf.𝒢_le t 0) hR2_int
    have h2 := integral_mono (hR2_int.const_mul 4) (hy4.const_mul (L_df ^ 2)) fun ω ↦
      (mul_le_mul_of_nonneg_left (sq_le_mul_sq_of_norm_le
        (div_nonneg hop.l_df_pos.le zero_le_two) (sq_nonneg _) (hR_bd ω))
        (by norm_num)).trans_eq (by ring)
    rw [integral_const_mul, integral_const_mul] at h2; linarith
  have hδ_tower := integral_norm_condExp_sq_le_of_le
    ((𝒢 t).mono (Fin.zero_le i.castSucc)) (hf.𝒢_le t i.castSucc) hδ2_i
  linarith

/-- Intermediate `𝒢 t 0`-conditional `L²` bias propagation for the perturbed forward pass
(`main.tex:727`) before substituting the fourth-moment forward error bound. -/
theorem HasPassFiltrations.integral_norm_condExp_pertForwardPass_sub_sq_le_forward
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (m : Fin (N + 1)) (hm : (m : ℕ) < N) :
    ∫ ω, ‖P[fun ω' ↦ pertForwardPass net (x t ω') (w t ω') (δ t ω') m -
        forwardPass net (x t ω') (w t ω') m | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      2 * ∑ k ∈ Finset.range (m : ℕ), (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - k) *
        (if hk : k < N then
          ∫ ω, ‖P[fun ω' ↦ δ t ω' ⟨k, hk⟩ | 𝒢 t (⟨k, hk⟩ : Fin N).castSucc] ω‖ ^ 2 ∂P
        else 0) +
      L_df ^ 2 * ∑ k ∈ Finset.range (m : ℕ), (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - k) *
        (if hk : k < N then
          ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨k, Nat.lt_succ_of_lt hk⟩ -
            forwardPass net (x t ω) (w t ω) ⟨k, Nat.lt_succ_of_lt hk⟩‖ ^ 4 ∂P
        else 0) := by
  induction hn : (m : ℕ) generalizing m with
  | zero => have hm0 : m = 0 := Fin.ext hn; subst hm0; simp
  | succ n ih =>
    have hnN : n < N := by omega
    let i : Fin N := ⟨n, hnN⟩
    have hmi : m = i.succ := Fin.ext (by simp [i, hn]); subst hmi
    have ih' := ih i.castSucc (by simp [i]; omega) (by simp [i])
    have hstep := forward_condExp_step_le hf hop hδ4 i hm
    let g₁ : ℕ → ℝ := fun k ↦ if hk : k < N then
      ∫ ω, ‖P[fun ω' ↦ δ t ω' ⟨k, hk⟩ | 𝒢 t (⟨k, hk⟩ : Fin N).castSucc] ω‖ ^ 2 ∂P else 0
    let g₂ : ℕ → ℝ := fun k ↦ if hk : k < N then
      ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨k, Nat.lt_succ_of_lt hk⟩ -
        forwardPass net (x t ω) (w t ω) ⟨k, Nat.lt_succ_of_lt hk⟩‖ ^ 4 ∂P else 0
    have hih_mul := mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 4 * C_df ^ 2)
    have h1 := geom_rec_sum_range (4 * C_df ^ 2) 2 n g₁
    have h2 := geom_rec_sum_range (4 * C_df ^ 2) (L_df ^ 2) n g₂
    rw [show g₁ n = ∫ ω, ‖P[fun ω' ↦ δ t ω' i | 𝒢 t i.castSucc] ω‖ ^ 2 ∂P by
      simp only [g₁, hnN, ↓reduceDIte]; rfl] at h1
    rw [show g₂ n = ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 ∂P by
      simp only [g₂, hnN, ↓reduceDIte]; rfl] at h2
    simp only [Fin.val_succ, Nat.add_sub_cancel] at *; linarith

/-- `𝒢 t 0`-conditional `L²` bias propagation for the perturbed forward pass (`main.tex:728`) for
any layer `m < N`. -/
theorem HasPassFiltrations.integral_norm_condExp_pertForwardPass_sub_sq_le
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (m : Fin (N + 1)) (hm : (m : ℕ) < N) :
    ∫ ω, ‖P[fun ω' ↦ pertForwardPass net (x t ω') (w t ω') (δ t ω') m -
        forwardPass net (x t ω') (w t ω') m | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      2 * ∑ k ∈ Finset.range (m : ℕ), (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - k) *
        (if hk : k < N then
          ∫ ω, ‖P[fun ω' ↦ δ t ω' ⟨k, hk⟩ | 𝒢 t (⟨k, hk⟩ : Fin N).castSucc] ω‖ ^ 2 ∂P
        else 0) +
      8 * L_df ^ 2 * ∑ k ∈ Finset.range (m : ℕ),
        (∑ j ∈ Finset.Ico (k + 1) (m : ℕ),
          (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - j) * (8 * L_f ^ 4) ^ (j - 1 - k)) *
        (if hk : k < N then ∫ ω, ‖δ t ω ⟨k, hk⟩‖ ^ 4 ∂P else 0) := by
  let F : ℕ → ℝ := fun k ↦ if hk : k < N then ∫ ω, ‖δ t ω ⟨k, hk⟩‖ ^ 4 ∂P else 0
  have hsum_le : ∑ j ∈ Finset.range (m : ℕ), (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - j) *
      (if hj : j < N then
        ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨j, Nat.lt_succ_of_lt hj⟩ -
          forwardPass net (x t ω) (w t ω) ⟨j, Nat.lt_succ_of_lt hj⟩‖ ^ 4 ∂P else 0) ≤
      8 * ∑ j ∈ Finset.range (m : ℕ), ∑ k ∈ Finset.range j,
        ((4 * C_df ^ 2) ^ ((m : ℕ) - 1 - j) * (8 * L_f ^ 4) ^ (j - 1 - k)) * F k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjN : j < N := (Finset.mem_range.mp hj).trans hm
    have h4 := hf.integral_norm_pertForwardPass_sub_pow_four_le hop hδ4
      ⟨j, Nat.lt_succ_of_lt hjN⟩ hjN
    simp only [hjN, ↓reduceDIte]
    refine (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by positivity) _)).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]
    exact congr_arg (8 * ·) (Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc])
  have hswap := sum_range_sum_range_swap (m : ℕ)
    (fun j k ↦ (4 * C_df ^ 2) ^ ((m : ℕ) - 1 - j) * (8 * L_f ^ 4) ^ (j - 1 - k)) F
  have hbase := hf.integral_norm_condExp_pertForwardPass_sub_sq_le_forward hop hδ4 m hm
  have hrhs := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg L_df)
  rw [hswap, ← mul_assoc, mul_comm (L_df ^ 2) 8] at hrhs; linarith

private theorem zeroEpsBackwardPass_condExp_step_le (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ} (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (i : Fin N) (hi : 1 ≤ (i.castSucc : ℕ)) :
    ∫ ω, ‖P[fun ω' ↦
        pertBackwardPass net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) i.castSucc -
          backwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      3 * C_df ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertBackwardPass net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) i.succ -
            backwardPass net (x t ω') (w t ω') i.succ | 𝒢 t 0] ω‖ ^ 2 ∂P +
        6 * constCv N C_df ^ 2 * L_df ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
            forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t 0] ω‖ ^ 2 ∂P +
        (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∫ ω, ‖
          pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
            forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 ∂P +
        (3 / 2 * L_df ^ 2) * ∫ ω, ‖
          pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ -
            backwardPass net (x t ω) (w t ω) i.succ‖ ^ 4 ∂P := by
  let Cv := constCv N C_df
  let yP (ω : Ω) := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
  let yE (ω : Ω) := forwardPass net (x t ω) (w t ω) i.castSucc
  let dy (ω : Ω) := yP ω - yE ω
  let vZ (ω : Ω) := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ
  let vE (ω : Ω) := backwardPass net (x t ω) (w t ω) i.succ
  let dv (ω : Ω) := vZ ω - vE ω
  let dvP (ω : Ω) := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.castSucc -
    backwardPass net (x t ω) (w t ω) i.castSucc
  let wi (ω : Ω) := (w t ω).ofLp i
  have hdy4 := hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc i.isLt
  have hdv4 := hf.integrable_pow_four_zeroEpsBackwardPass_sub hop hdN hδ4 i.succ (by simp)
  have hdvP4 := hf.integrable_pow_four_zeroEpsBackwardPass_sub hop hdN hδ4 i.castSucc hi
  have haesm_b : ∀ k : Fin (N + 1), AEStronglyMeasurable (fun ω ↦
      pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) k -
        backwardPass net (x t ω) (w t ω) k) P := fun k ↦
    ((hf.stronglyMeasurable_zeroEpsBackwardPass hop.contDiff_one t k).mono
      (hf.𝒢_le t (Fin.last N)) |>.sub ((hf.stronglyMeasurable_backwardPass hop.contDiff_one t
      k).mono (hf.𝒢_le t 0))).aestronglyMeasurable
  have hdy_int := integrable_of_pow_four (hf.aesm_pertForwardPass_sub hop t i.castSucc) hdy4
  have hdv_int := integrable_of_pow_four (haesm_b i.succ) hdv4
  have hdvP_int := integrable_of_pow_four (haesm_b i.castSucc) hdvP4
  let A₀ (ω : Ω) := ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yE ω) (wi ω))
  have hA₀_sm : StronglyMeasurable[𝒢 t 0] A₀ := (ContinuousLinearMap.adjoint.continuous.comp
    (continuous_pair_partialFDeriv₁ net i (hop.contDiff_one i))).comp_stronglyMeasurable
    ((hf.sm_forwardPass hop t i.castSucc).prodMk (hf.sm_w_coord t i))
  have hA₀_bdd : ∀ ω, ‖A₀ ω‖ ≤ C_df := fun ω ↦ by
    simpa only [A₀, LinearIsometryEquiv.norm_map] using hop.opNorm_partialFDeriv₁_le i _ _
  let T₁ (ω : Ω) := A₀ ω (dv ω)
  have hT₁_int := integrable_clm_apply_of_norm_le
    (hA₀_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable hA₀_bdd (haesm_b i.succ) hdv_int
  let M (ω : Ω) := jacobian₁ net i (yP ω) (wi ω) - jacobian₁ net i (yE ω) (wi ω)
  have hw_ae : AEStronglyMeasurable wi P :=
    ((hf.sm_w_coord t i).mono (hf.𝒢_le t 0)).aestronglyMeasurable
  have hM_int : Integrable M P := (hdy_int.norm.const_mul L_df).mono'
    (((continuous_pair_jacobian₁ net i (hop.contDiff_one i)).comp_aestronglyMeasurable
      ((hf.aesm_pertForwardPass hop t i.castSucc).prodMk hw_ae)).sub
      ((continuous_pair_jacobian₁ net i (hop.contDiff_one i)).comp_aestronglyMeasurable
        (((hf.sm_forwardPass hop t i.castSucc).mono (hf.𝒢_le t 0)).aestronglyMeasurable.prodMk
          hw_ae)))
    (Filter.Eventually.of_forall fun ω ↦ hop.norm_jacobian₁_sub_le i _ _ (wi ω))
  have hvE_sm := hf.stronglyMeasurable_backwardPass hop.contDiff_one t i.succ
  have hvE_bdd : ∀ ω, ‖vE ω‖ ≤ Cv := fun ω ↦ hop.norm_backwardPass_le hdN (x t ω) (w t ω) _
  let T₂ (ω : Ω) := (ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (vE ω)
  have hT₂_int : Integrable T₂ P := (hdy_int.norm.const_mul (Cv * L_df)).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((aesm_adjoint_matrixToCLM hM_int.1).prodMk (hvE_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun ω ↦ (norm_adjoint_matrixToCLM_apply_le (M ω) (vE ω)).trans
      ((mul_le_mul (hop.norm_jacobian₁_sub_le i _ _ (wi ω)) (hvE_bdd ω) (norm_nonneg _)
        (mul_nonneg hop.l_df_pos.le (norm_nonneg _))).trans_eq (by ring)))
  let B₂ (ω : Ω) := Cv ^ 2 * (2 * L_df ^ 2 * ‖P[dy | 𝒢 t 0] ω‖ ^ 2 +
    L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω)
  have hT₂_ae : (fun ω ↦ ‖P[T₂ | 𝒢 t 0] ω‖ ^ 2) ≤ᵐ[P] B₂ := by
    filter_upwards [condExp_adjoint_matrixToCLM_apply (hf.𝒢_le t 0) hvE_sm hvE_bdd hM_int,
      condExp_jacobian₁_sub_frobenius_sq_ae_le (hf.𝒢_le t 0) hop i
        (hf.aesm_pertForwardPass hop t i.castSucc) (hf.sm_forwardPass hop t i.castSucc)
        (hf.sm_w_coord t i) hdy4] with ω h2 hJ
    rw [h2]
    have hsq := sq_le_mul_sq_of_norm_le (norm_nonneg _) (constCv_pos N C_df).le
      ((norm_adjoint_matrixToCLM_apply_le (P[M | 𝒢 t 0] ω) (vE ω)).trans
        (mul_le_mul_of_nonneg_left (hvE_bdd ω) (norm_nonneg _)))
    exact (hsq.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hJ (sq_nonneg Cv))
  let T₃ (ω : Ω) := dvP ω - T₁ ω - T₂ ω
  have hT₃_int : Integrable T₃ P := (hdvP_int.sub hT₁_int).sub hT₂_int
  have hT₃_bd : ∀ ω, ‖T₃ ω‖ ^ 2 ≤ L_df ^ 2 / 2 * ‖dy ω‖ ^ 4 + L_df ^ 2 / 2 * ‖dv ω‖ ^ 4 :=
    fun ω ↦ by
    have hM_eq : ContinuousLinearMap.adjoint (matrixToCLM (M ω)) =
        ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω)) - A₀ ω := by
      simp only [M, matrixToCLM_sub, jacobian₁_def, matrixToCLM_clmToMatrix, map_sub, A₀]
    rw [show T₃ ω = (ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω)) - A₀ ω)
        (dv ω) by
      change dvP ω - A₀ ω (dv ω) -
        (ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (vE ω) = _
      rw [hM_eq]
      change (pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.castSucc -
          backwardPass net (x t ω) (w t ω) i.castSucc) - A₀ ω (vZ ω - vE ω) -
          (ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω)) - A₀ ω) (vE ω) = _
      rw [pertBackwardPass_castSucc, backwardPass_castSucc, add_zero]
      change (ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω))) (vZ ω) -
          A₀ ω (vE ω) - A₀ ω (vZ ω - vE ω) -
          (ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω)) - A₀ ω) (vE ω) =
          (ContinuousLinearMap.adjoint (partialFDeriv₁ net i (yP ω) (wi ω)) - A₀ ω) (vZ ω - vE ω)
      simp only [sub_apply, map_sub]
      abel]
    have h1 := norm_adjoint_partialFDeriv₁_sub_apply_sq_le hop i (yP ω) (yE ω) (wi ω) (dv ω)
    nlinarith [sq_nonneg (‖dy ω‖ ^ 2 - ‖dv ω‖ ^ 2), show (0 : ℝ) ≤ L_df ^ 2 / 2 by positivity]
  have hT₃2_int : Integrable (fun ω ↦ ‖T₃ ω‖ ^ 2) P :=
    ((hdy4.const_mul (L_df ^ 2 / 2)).add (hdv4.const_mul (L_df ^ 2 / 2))).mono'
      (hT₃_int.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; exact hT₃_bd ω)
  have hq2a := (integrable_norm_condExp_sq (hf.𝒢_le t 0)
    (integrable_norm_sq_of_integrable_norm_pow_four hdy4)).const_mul (2 * L_df ^ 2)
  have hq2b : Integrable (fun ω ↦ L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω) P :=
    integrable_condExp.const_mul (L_d2f ^ 2)
  have hint := integral_norm_condExp_three_le (hf.𝒢_le t 0) 3 3 3 C_df (by norm_num) (by norm_num)
    (by norm_num) hop.c_df_pos.le (integrable_norm_sq_of_integrable_norm_pow_four hdvP4)
    (integrable_norm_sq_of_integrable_norm_pow_four hdv4) hT₁_int hT₂_int hT₃_int hA₀_bdd
    (funext fun ω ↦ by change dvP ω = A₀ ω (dv ω) + T₂ ω + (dvP ω - A₀ ω (dv ω) - T₂ ω); abel)
    (condExp_clm_apply (hf.𝒢_le t 0) hA₀_sm hA₀_bdd hdv_int) Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl hT₂_ae (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ((hq2a.add hq2b).const_mul (Cv ^ 2)) (integrable_norm_condExp_sq (hf.𝒢_le t 0) hT₃2_int)
    norm_add_three_sq_le_three
  have hB₂_eq : ∫ ω, B₂ ω ∂P = Cv ^ 2 * (2 * L_df ^ 2 * ∫ ω, ‖P[dy | 𝒢 t 0] ω‖ ^ 2 ∂P +
      L_d2f ^ 2 * ∫ ω, ‖dy ω‖ ^ 4 ∂P) := by
    change ∫ ω, Cv ^ 2 * ((2 * L_df ^ 2 * ‖P[dy | 𝒢 t 0] ω‖ ^ 2) +
      (L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω)) ∂P = _
    rw [integral_const_mul, integral_add hq2a hq2b, integral_const_mul, integral_const_mul,
      integral_condExp (hf.𝒢_le t 0)]
  have hT₃_le : 3 * ∫ ω, ‖P[T₃ | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      3 / 2 * L_df ^ 2 * ∫ ω, ‖dy ω‖ ^ 4 ∂P + 3 / 2 * L_df ^ 2 * ∫ ω, ‖dv ω‖ ^ 4 ∂P := by
    have h1 := integral_norm_condExp_sq_le (hf.𝒢_le t 0) hT₃2_int
    have hr := (integral_mono hT₃2_int
      ((hdy4.const_mul (L_df ^ 2 / 2)).add (hdv4.const_mul (L_df ^ 2 / 2))) hT₃_bd).trans_eq
      (integral_add (hdy4.const_mul (L_df ^ 2 / 2)) (hdv4.const_mul (L_df ^ 2 / 2)))
    rw [integral_const_mul, integral_const_mul] at hr; linarith
  rw [hB₂_eq] at hint; linarith

/-- `𝒢 t 0`-conditional `L²` bias propagation for the zero-backward-noise pass (`1 ≤ k ≤ N`). -/
theorem HasPassFiltrations.integral_norm_condExp_zeroEpsBackwardPass_sub_sq_le
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ} (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (k : Fin (N + 1)) (hk : 1 ≤ (k : ℕ)) :
    ∫ ω, ‖P[fun ω' ↦
        pertBackwardPass net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) k -
          backwardPass net (x t ω') (w t ω') k | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      6 * constCv N C_df ^ 2 * L_df ^ 2 * ∑ m ∈ Finset.Ico (k : ℕ) N,
        (3 * C_df ^ 2) ^ (m - (k : ℕ)) *
          (if hm : m < N then
            ∫ ω, ‖P[fun ω' ↦
              pertForwardPass net (x t ω') (w t ω') (δ t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ -
                forwardPass net (x t ω') (w t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ | 𝒢 t 0] ω‖ ^ 2 ∂P
          else 0) +
      (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.Ico (k : ℕ) N,
        (3 * C_df ^ 2) ^ (m - (k : ℕ)) *
          (if hm : m < N then
            ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨m, Nat.lt_succ_of_lt hm⟩ -
              forwardPass net (x t ω) (w t ω) ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4 ∂P
          else 0) +
      (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.Ico (k : ℕ) N,
        (3 * C_df ^ 2) ^ (m - (k : ℕ)) *
          (if hm : m < N then
            ∫ ω, ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0)
                ⟨m + 1, Nat.succ_lt_succ hm⟩ -
              backwardPass net (x t ω) (w t ω) ⟨m + 1, Nat.succ_lt_succ hm⟩‖ ^ 4 ∂P
          else 0) := by
  induction hn : N - (k : ℕ) generalizing k with
  | zero =>
    have hk_last : k = Fin.last N := Fin.ext (by have := k.isLt; simp; omega)
    subst hk_last; simp
  | succ n ih =>
    have hk_lt : (k : ℕ) < N := by have := k.isLt; omega
    obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = i.castSucc := ⟨⟨k, hk_lt⟩, Fin.ext rfl⟩
    have ih' := ih i.succ (by simp)
      (by simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at hn; omega)
    have hstep := zeroEpsBackwardPass_condExp_step_le hf hop hdN hδ4 i hk
    let g₁ : ℕ → ℝ := fun m ↦ if hm : m < N then
      ∫ ω, ‖P[fun ω' ↦
        pertForwardPass net (x t ω') (w t ω') (δ t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ -
          forwardPass net (x t ω') (w t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ | 𝒢 t 0] ω‖ ^ 2 ∂P else 0
    let g₂ : ℕ → ℝ := fun m ↦ if hm : m < N then
      ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨m, Nat.lt_succ_of_lt hm⟩ -
        forwardPass net (x t ω) (w t ω) ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4 ∂P else 0
    let g₃ : ℕ → ℝ := fun m ↦ if hm : m < N then
      ∫ ω, ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0)
          ⟨m + 1, Nat.succ_lt_succ hm⟩ -
        backwardPass net (x t ω) (w t ω) ⟨m + 1, Nat.succ_lt_succ hm⟩‖ ^ 4 ∂P else 0
    have hmul := mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 3 * C_df ^ 2)
    have h1 := geom_rec_Ico_mul (6 * constCv N C_df ^ 2 * L_df ^ 2) (3 * C_df ^ 2) i g₁
    have h2 := geom_rec_Ico_mul (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2)
      (3 * C_df ^ 2) i g₂
    have h3 := geom_rec_Ico_mul (3 / 2 * L_df ^ 2) (3 * C_df ^ 2) i g₃
    rw [show g₁ (i : ℕ) = ∫ ω, ‖P[fun ω' ↦
        pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
          forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t 0] ω‖ ^ 2 ∂P by
      simp only [g₁, i.isLt, ↓reduceDIte]; rfl] at h1
    rw [show g₂ (i : ℕ) = ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 ∂P by
      simp only [g₂, i.isLt, ↓reduceDIte]; rfl] at h2
    rw [show g₃ (i : ℕ) = ∫ ω, ‖
        pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ -
          backwardPass net (x t ω) (w t ω) i.succ‖ ^ 4 ∂P by
      simp only [g₃, i.isLt, ↓reduceDIte]; rfl] at h3
    linarith

end HasPassFiltrationsMoments

end Papers.arxiv_2602_20646

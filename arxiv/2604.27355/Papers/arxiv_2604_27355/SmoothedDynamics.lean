module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2604_27355.ProblemAndPGD
public import Papers.arxiv_2604_27355.SLSErrorSystem
public import Papers.arxiv_2604_27355.SmoothLinearization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Smoothed Projected Gradient Descent Dynamics and Regularity Bounds

Formalization under standard Lean axioms of the randomized ball smoothing constructions, spherical
gradient formula, Lipschitz and curvature bounds for smoothed functions and smoothed PGD dynamics,
and quadratic-plus-smoothing disturbance bounds in Section 5.3 of
`5_Methods.tex`.

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Smoothed PGD definitions**: `stateControlEucCLE`, `pgdStepOnEuc`, `smoothedPgdFun`,
  `thickenedBallSet`.
* **Properties of smoothed functions**: `prop6_vecLInfNorm_vecBallSmooth_sub_le`,
  `prop6_gradient_coord_eq_sphere`, `prop6_vecL1Norm_gradient_sub_le`.
* **Smoothed PGD regularity and bounds**: `continuous_pgdStepOnEuc`, `contDiff_smoothedPgdFun`,
  `contDiff_smoothedFullPgdStep`, `exists_smoothedFullPgd_bounds`,
  `abs_smoothed_linearizationError_le`, `abs_smoothedLinearizationDisturbance_le`.

## Source correspondence

Read against `5_Methods.tex`:

* `\label{Eqn: True Dynamics, Smoothed}`, `\label{Eqn: Full State Dynamics, Smoothed}`:
  `smoothedPgdFun`, `fullPgdStep (smoothedPgdFun J C δ)`.
* `\label{Prop: Properties of Smoothed Functions}`: `prop6_vecLInfNorm_vecBallSmooth_sub_le`,
  `prop6_gradient_coord_eq_sphere` (repaired from ball to unit sphere),
  `prop6_vecL1Norm_gradient_sub_le`.
* `\label{Prop: Properties of Smoothed Full Dynamics}`,
  `\label{Eqn: Smoothed Dynamics vs. Dynamics, Error Bound}`,
  `\label{Eqn: Smoothed Dynamics Gradient, Lipschitz Constant}`: `exists_smoothedFullPgd_bounds`.
* `\label{Eqn: Quadratic Bound on Linearization Error, with Smoothed Dynamics}`,
  `\label{Eqn: Disturbance Bound, Stacked, with Smoothed Dynamics}`:
  `abs_smoothed_linearizationError_le`, `abs_smoothedLinearizationDisturbance_le`.

## Formalization notes

* In Section V-C:
  1. `\eqref{Eqn: True Dynamics, Smoothed}` writes `\mathbb{B}_2^{n+d}` in the subscript of
     `\mathrm{Unif}` even though smoothing acts on `(\zeta, \alpha) \in \mathbb{R}^{n+d+1}`.
  2. Item (2) of `\ref{Prop: Properties of Smoothed Functions}` integrates over
     `\mathrm{Unif}(\mathbb{B}_2^m)` instead of `\mathrm{Unif}(\partial \mathbb{B}_2^m)`, and
     items (2)–(3) can fail at the boundary `\delta = C_\delta` when `h` is only locally
     Lipschitz on `S_h \oplus C_\delta I_m \mathbb{B}_2^m` without neighborhood continuity; here
     `prop6_gradient_coord_eq_sphere` and `prop6_vecL1Norm_gradient_sub_le` assume
     `0 < \delta < C_\delta`.
  3. The proof of `\ref{Prop: Properties of Smoothed Full Dynamics}` restricts `\alpha` to
     `[c_\alpha, C_\alpha]` rather than thickening `[\alpha - \delta, \alpha + \delta]`; here we
     work on the genuine `C_\delta`-thickening of `trajStateControlDomain`.
  4. `\eqref{Eqn: Disturbance Bound, Stacked, with Smoothed Dynamics}` omits the sampling radius
     factor `\delta` in `2 \ell_{\tilde{f}} I_{n+d}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

section StateControlEquiv

/-- Continuous linear equivalence between `(StateIdx n d → ℝ) × ℝ` and
`EuclideanSpace ℝ (StateIdx n d ⊕ Unit)`. -/
@[expose] def stateControlEucCLE (n d : ℕ) :
    ((StateIdx n d → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (StateIdx n d ⊕ Unit) where
  toFun p := WithLp.toLp 2 (Sum.elim p.1 (fun _ ↦ p.2))
  invFun x := (fun i ↦ x.ofLp (Sum.inl i), x.ofLp (Sum.inr ()))
  left_inv p := by ext <;> rfl
  right_inv x := by
    ext (i | u)
    · rfl
    · cases u; rfl
  map_add' p q := by ext (i | u) <;> rfl
  map_smul' c p := by ext (i | u) <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : StateIdx n d ⊕ Unit ↦ ℝ)).comp
      (continuous_pi fun idx ↦ ?_)
    rcases idx with i | _
    · exact (continuous_apply i).comp continuous_fst
    · exact continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Sum.inl i)).continuous).prodMk
      (EuclideanSpace.proj (Sum.inr ())).continuous

theorem stateControlEucCLE_apply_inl {n d : ℕ} (p : (StateIdx n d → ℝ) × ℝ) (i : StateIdx n d) :
    (stateControlEucCLE n d p).ofLp (Sum.inl i) = p.1 i := rfl

@[simp, grind =]
theorem stateControlEucCLE_apply_inr {n d : ℕ} (p : (StateIdx n d → ℝ) × ℝ) (u : Unit) :
    (stateControlEucCLE n d p).ofLp (Sum.inr u) = p.2 := by cases u; rfl

@[simp, grind =]
theorem stateControlEucCLE_symm_fst {n d : ℕ} (x : EuclideanSpace ℝ (StateIdx n d ⊕ Unit))
    (i : StateIdx n d) : ((stateControlEucCLE n d).symm x).1 i = x.ofLp (Sum.inl i) := rfl

@[simp, grind =]
theorem stateControlEucCLE_symm_snd {n d : ℕ} (x : EuclideanSpace ℝ (StateIdx n d ⊕ Unit)) :
    ((stateControlEucCLE n d).symm x).2 = x.ofLp (Sum.inr ()) := rfl

theorem stateControlEucCLE_single_inl {n d : ℕ} (j : StateIdx n d) :
    stateControlEucCLE n d (Pi.single j 1, 0) = EuclideanSpace.single (Sum.inl j) (1 : ℝ) := by
  ext (i | u)
  · rw [stateControlEucCLE_apply_inl]
    simp [EuclideanSpace.single, Pi.single_apply, eq_comm]
  · rw [stateControlEucCLE_apply_inr]
    simp [EuclideanSpace.single]

theorem stateControlEucCLE_single_inr {n d : ℕ} :
    stateControlEucCLE n d (0, 1) = EuclideanSpace.single (Sum.inr ()) (1 : ℝ) := by
  ext (i | u)
  · rw [stateControlEucCLE_apply_inl]
    simp [EuclideanSpace.single]
  · cases u
    rw [stateControlEucCLE_apply_inr]
    simp [EuclideanSpace.single]

lemma vecLInfNorm_stateControlEucCLE_sub {n d : ℕ} (p q : (StateIdx n d → ℝ) × ℝ) :
    vecLInfNorm ((stateControlEucCLE n d p - stateControlEucCLE n d q).ofLp) =
      vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) := by
  congr 1
  ext (i | u)
  · rw [PiLp.sub_apply, stateControlEucCLE_apply_inl, stateControlEucCLE_apply_inl]
    rfl
  · cases u
    rw [PiLp.sub_apply, stateControlEucCLE_apply_inr, stateControlEucCLE_apply_inr]
    rfl

end StateControlEquiv

section PropertiesOfSmoothedFunctions

/-- `C`-thickening `S ⊕ C · closedBall 0 1` in any pseudo-metric space. -/
@[expose] def thickenedBallSet {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : ℝ) : Set E :=
  {w : E | ∃ z ∈ S, w ∈ closedBall z r}

theorem thickenedBallSet_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : ℝ) :
    thickenedBallSet S r = {w : E | ∃ z ∈ S, w ∈ closedBall z r} := rfl

@[simp, grind =]
theorem mem_thickenedBallSet_iff {E : Type*} [PseudoMetricSpace E] {S : Set E} {r : ℝ} {w : E} :
    w ∈ thickenedBallSet S r ↔ ∃ z ∈ S, w ∈ closedBall z r := Iff.rfl

theorem subset_thickenedBallSet {E : Type*} [PseudoMetricSpace E] (S : Set E) {r : ℝ}
    (hr : 0 ≤ r) : S ⊆ thickenedBallSet S r :=
  fun z hz ↦ ⟨z, hz, mem_closedBall_self hr⟩

lemma isBounded_thickenedBallSet {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : Bornology.IsBounded S) (r : ℝ) : Bornology.IsBounded (thickenedBallSet S r) := by
  by_cases hSne : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hSne
    obtain ⟨B, hB⟩ := hS.subset_closedBall z₀
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall z₀ (B + max r 0))).subset ?_
    rintro w ⟨z, hz, hw⟩
    rw [mem_closedBall]
    linarith [dist_triangle w z z₀, mem_closedBall.1 hw, mem_closedBall.1 (hB hz), le_max_left r 0]
  · rw [Set.not_nonempty_iff_eq_empty.1 hSne]
    convert Bornology.isBounded_empty (α := E)
    ext w
    simp [thickenedBallSet]

private lemma isProbBallEuc {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1) :=
  isProbabilityMeasure_uniformBallMeasure zero_le_one

private lemma isProbSphereEuc {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  inferInstance

private lemma continuous_metricProj_ext_of_lip
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S_h : Set (EuclideanSpace ℝ ι)} {C_δ ℓ : ℝ} (hCδ : 0 ≤ C_δ)
    {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hh_lip : ∀ x ∈ thickenedBallSet S_h C_δ, ∀ y ∈ thickenedBallSet S_h C_δ,
      vecLInfNorm (h x - h y).ofLp ≤ ℓ * vecLInfNorm (x - y).ofLp)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ S_h) :
    Continuous (fun w ↦ h (Optimization.metricProj (closedBall z C_δ) w)) := by
  have hne : (closedBall z C_δ).Nonempty := ⟨z, mem_closedBall_self hCδ⟩
  have hsub : closedBall z C_δ ⊆ thickenedBallSet S_h C_δ := fun w hw ↦ ⟨z, hz, hw⟩
  have hcont_h : ContinuousOn h (thickenedBallSet S_h C_δ) := by
    let K : ℝ≥0 := ⟨Real.sqrt (Fintype.card κ) * max ℓ 0, by positivity⟩
    refine LipschitzOnWith.continuousOn (K := K) ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 : dist (h x) (h y) ≤ Real.sqrt (Fintype.card κ) * vecLInfNorm (h x - h y).ofLp := by
      rw [dist_eq_norm]
      exact euclidNorm_le_sqrt_mul_vecLInfNorm (h x - h y)
    have h2 : vecLInfNorm (h x - h y).ofLp ≤ max ℓ 0 * vecLInfNorm (x - y).ofLp :=
      (hh_lip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left ℓ 0) (vecLInfNorm_nonneg _))
    have h3 : vecLInfNorm (x - y).ofLp ≤ dist x y := by
      rw [dist_eq_norm]
      exact vecLInfNorm_le_euclidNorm (x - y)
    calc dist (h x) (h y)
        ≤ Real.sqrt (Fintype.card κ) * (max ℓ 0 * dist x y) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 (le_max_right ℓ 0))) (Real.sqrt_nonneg _))
      _ = (K : ℝ) * dist x y := by
          rw [show (K : ℝ) = Real.sqrt (Fintype.card κ) * max ℓ 0 from rfl]; ring
  refine hcont_h.comp_continuous (Optimization.continuous_metricProj (closedBall z C_δ))
    fun w ↦ hsub (Optimization.metricProj_mem hne isClosed_closedBall (convex_closedBall z C_δ) w)

private lemma vecBallSmooth_eq_metricProj_ext
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {z : EuclideanSpace ℝ ι} {C_δ δ : ℝ} (hδ_nn : 0 ≤ δ)
    {w : EuclideanSpace ℝ ι} (hw : dist w z ≤ C_δ - δ) :
    NonsmoothOptimization.vecBallSmooth δ h w =
      NonsmoothOptimization.vecBallSmooth δ
        (fun y ↦ h (Optimization.metricProj (closedBall z C_δ) y)) w := by
  rw [NonsmoothOptimization.vecBallSmooth_def, NonsmoothOptimization.vecBallSmooth_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1] with u hu
  have hu_norm : ‖u‖ ≤ 1 := by simpa using hu
  have hmem : w + δ • u ∈ closedBall z C_δ := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w + δ • u - z‖ = ‖(w - z) + δ • u‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖δ • u‖ := norm_add_le _ _
      _ ≤ (C_δ - δ) + δ * 1 :=
        add_le_add (by simpa [dist_eq_norm] using hw)
          (by
            rw [norm_smul, Real.norm_of_nonneg hδ_nn]
            exact mul_le_mul_of_nonneg_left hu_norm hδ_nn)
      _ = C_δ := by ring
  rw [Optimization.metricProj_eq_self hmem]

private lemma integrable_ball_shift_real {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) (δ : ℝ) (z : EuclideanSpace ℝ ι) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ g (z + δ • u))
      (uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1) := by
  have hshift : Continuous (fun u : EuclideanSpace ℝ ι ↦ z + δ • u) :=
    continuous_const.add (continuous_id.const_smul δ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).exists_bound_of_continuousOn
    (hg.comp hshift).continuousOn
  refine Integrable.of_bound (hg.comp hshift).aestronglyMeasurable C ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1] with u hu
  exact hC u hu

/-- **Proposition 6(1)**: Uniform $\ell_\infty$ approximation error
`‖h̃(z; δ) - h(z)‖_∞ ≤ ℓ * δ` over `S_h`, assuming `h` is `ℓ`-Lipschitz in
$\ell_\infty$-norm on the `C_δ`-thickening `thickenedBallSet S_h C_δ`. -/
theorem prop6_vecLInfNorm_vecBallSmooth_sub_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S_h : Set (EuclideanSpace ℝ ι)} {C_δ δ ℓ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ C_δ)
    (hℓ : 0 ≤ ℓ) {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hh_lip : ∀ x ∈ thickenedBallSet S_h C_δ, ∀ y ∈ thickenedBallSet S_h C_δ,
      vecLInfNorm (h x - h y).ofLp ≤ ℓ * vecLInfNorm (x - y).ofLp)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ S_h) :
    vecLInfNorm (NonsmoothOptimization.vecBallSmooth δ h z - h z).ofLp ≤ ℓ * δ := by
  have := isProbBallEuc (ι := ι)
  have hCδ_nn : 0 ≤ C_δ := hδ_pos.le.trans hδ_le
  let h_ext : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
    fun w ↦ h (Optimization.metricProj (closedBall z C_δ) w)
  have hh_ext_cont : Continuous h_ext := continuous_metricProj_ext_of_lip hCδ_nn hh_lip hz
  have hvb_eq : NonsmoothOptimization.vecBallSmooth δ h z =
      NonsmoothOptimization.vecBallSmooth δ h_ext z :=
    vecBallSmooth_eq_metricProj_ext hδ_pos.le (by simp [hδ_le])
  rw [vecLInfNorm_le_iff (mul_nonneg hℓ hδ_pos.le)]
  intro i
  change |(NonsmoothOptimization.vecBallSmooth δ h z).ofLp i - (h z).ofLp i| ≤ ℓ * δ
  rw [hvb_eq, NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply hh_ext_cont δ z i,
    NonsmoothOptimization.ballSmoothedFun_def]
  have hid_eq : (h z).ofLp i =
      ∫ _ : EuclideanSpace ℝ ι, (h z).ofLp i ∂uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1 := by
    simp
  have hcont_i : Continuous (fun w ↦ (h_ext w).ofLp i) :=
    (EuclideanSpace.proj i).continuous.comp hh_ext_cont
  rw [hid_eq, ← integral_sub (integrable_ball_shift_real hcont_i δ z)
      (integrable_const ((h z).ofLp i)),
    ← Real.norm_eq_abs,
    ← show (∫ _ : EuclideanSpace ℝ ι, (ℓ * δ) ∂uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1) =
        ℓ * δ by simp]
  refine norm_integral_le_of_norm_le (integrable_const (ℓ * δ)) ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ ι) 1] with u hu
  have hu_norm : ‖u‖ ≤ 1 := by simpa using hu
  have hz_mem : z ∈ thickenedBallSet S_h C_δ := subset_thickenedBallSet S_h hCδ_nn hz
  have hzu_cb : z + δ • u ∈ closedBall z C_δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact (mul_le_mul_of_nonneg_left hu_norm hδ_pos.le).trans (by linarith)
  have hzu_mem : z + δ • u ∈ thickenedBallSet S_h C_δ := ⟨z, hz, hzu_cb⟩
  have hext_eq : h_ext (z + δ • u) = h (z + δ • u) := by
    dsimp only [h_ext]; rw [Optimization.metricProj_eq_self hzu_cb]
  rw [hext_eq]
  have hcoord_le : ‖(h (z + δ • u)).ofLp i - (h z).ofLp i‖ ≤
      vecLInfNorm (h (z + δ • u) - h z).ofLp := by
    simpa [Real.norm_eq_abs] using abs_apply_le_vecLInfNorm (h (z + δ • u) - h z).ofLp i
  have hstep_le := hh_lip (z + δ • u) hzu_mem z hz_mem
  have hdiff_le : vecLInfNorm ((z + δ • u) - z).ofLp ≤ δ := by
    rw [show ((z + δ • u) - z).ofLp = δ • u.ofLp by ext j; simp]
    rw [vecLInfNorm_def, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact (mul_le_mul_of_nonneg_left ((vecLInfNorm_le_euclidNorm u).trans hu_norm)
      hδ_pos.le).trans_eq (mul_one δ)
  exact hcoord_le.trans (hstep_le.trans (mul_le_mul_of_nonneg_left hdiff_le hℓ))

/-- **Proposition 6(2) (repaired spherical expectation)**: exact gradient of the `i`-th
coordinate of `vecBallSmooth δ h` at `z ∈ S_h` for `0 < δ < C_δ`, expressed as an expectation over
`uniformSphereMeasure` without global continuity of `h`. -/
theorem prop6_gradient_coord_eq_sphere
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S_h : Set (EuclideanSpace ℝ ι)} {C_δ δ ℓ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C_δ)
    {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hh_lip : ∀ x ∈ thickenedBallSet S_h C_δ, ∀ y ∈ thickenedBallSet S_h C_δ,
      vecLInfNorm (h x - h y).ofLp ≤ ℓ * vecLInfNorm (x - y).ofLp)
    (i : κ) {z : EuclideanSpace ℝ ι} (hz : z ∈ S_h) :
    gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z =
      ((Fintype.card ι : ℝ) / δ) •
        ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
          (h (z + δ • (u : EuclideanSpace ℝ ι))).ofLp i • (u : EuclideanSpace ℝ ι)
            ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have hCδ_nn : 0 ≤ C_δ := (hδ_pos.trans hδ_lt).le
  let h_ext : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
    fun w ↦ h (Optimization.metricProj (closedBall z C_δ) w)
  have hh_ext_cont : Continuous h_ext := continuous_metricProj_ext_of_lip hCδ_nn hh_lip hz
  have hev : (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) =ᶠ[𝓝 z]
      NonsmoothOptimization.ballSmoothedFun δ (fun w ↦ (h_ext w).ofLp i) := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds z (sub_pos.mpr hδ_lt)) fun w hw ↦ ?_
    dsimp only
    rw [vecBallSmooth_eq_metricProj_ext hδ_pos.le (mem_ball.1 hw).le]
    exact NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply hh_ext_cont δ w i
  have hcont_i : Continuous (fun w ↦ (h_ext w).ofLp i) :=
    (EuclideanSpace.proj i).continuous.comp hh_ext_cont
  rw [hev.gradient_eq,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hcont_i hδ_pos z,
    finrank_euclideanSpace]
  refine congrArg (((Fintype.card ι : ℝ) / δ) • ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
  have hu_mem : z + δ • (u : EuclideanSpace ℝ ι) ∈ closedBall z C_δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hδ_lt.le
  dsimp only [h_ext]
  rw [Optimization.metricProj_eq_self hu_mem]

/-- **Proposition 6(3)**: `(ℓ∞ → ℓ₁)` Lipschitz gradient bound
`‖∇ h̃_i(z; δ) - ∇ h̃_i(z'; δ)‖_1 ≤ (m^{3/2} / δ) * ℓ * ‖z - z'‖_∞` over `S_h` for
`0 < δ < C_δ`. -/
theorem prop6_vecL1Norm_gradient_sub_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S_h : Set (EuclideanSpace ℝ ι)} {C_δ δ ℓ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C_δ)
    (hℓ : 0 ≤ ℓ) {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hh_lip : ∀ x ∈ thickenedBallSet S_h C_δ, ∀ y ∈ thickenedBallSet S_h C_δ,
      vecLInfNorm (h x - h y).ofLp ≤ ℓ * vecLInfNorm (x - y).ofLp)
    {z z' : EuclideanSpace ℝ ι} (hz : z ∈ S_h) (hz' : z' ∈ S_h) (i : κ) :
    vecL1Norm (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z -
        gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z').ofLp ≤
      ((Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) / δ * ℓ) * vecLInfNorm (z - z').ofLp := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    simp [vecL1Norm_def]
  have hcard_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
  have : Nonempty ι := Fintype.card_pos_iff.1 hcard_pos
  have := isProbSphereEuc (ι := ι)
  have hCδ_nn : 0 ≤ C_δ := (hδ_pos.trans hδ_lt).le
  let E := EuclideanSpace ℝ ι
  let μS := uniformSphereMeasure E
  let φ : E → sphere (0 : E) 1 → E :=
    fun w u ↦ (h (w + δ • (u : E))).ofLp i • (u : E)
  have hφ_int : ∀ w ∈ S_h, Integrable (φ w) μS := fun w hw ↦ by
    let h_ext : E → EuclideanSpace ℝ κ :=
      fun y ↦ h (Optimization.metricProj (closedBall w C_δ) y)
    have hh_ext_cont : Continuous h_ext := continuous_metricProj_ext_of_lip hCδ_nn hh_lip hw
    let ψ : sphere (0 : E) 1 → E := fun u ↦ (h_ext (w + δ • (u : E))).ofLp i • (u : E)
    have hψ_cont : Continuous ψ := by
      have hshift : Continuous (fun u : sphere (0 : E) 1 ↦ w + δ • (u : E)) :=
        continuous_const.add
          ((continuous_subtype_val (p := fun x : E ↦ x ∈ sphere (0 : E) 1)).const_smul δ)
      exact (((EuclideanSpace.proj i).continuous.comp hh_ext_cont).comp hshift).smul
        continuous_subtype_val
    have heq : φ w = ψ := funext fun u ↦ by
      have hu_mem : w + δ • (u : E) ∈ closedBall w C_δ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le, norm_eq_of_mem_sphere u, mul_one]
        exact hδ_lt.le
      dsimp only [φ, ψ, h_ext]
      rw [Optimization.metricProj_eq_self hu_mem]
    rw [heq]
    obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
      (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hψ_cont.continuousOn
    exact Integrable.of_bound hψ_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun u ↦ hC u (mem_univ u))
  have hgrad_diff :
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z -
        gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z' =
      ((Fintype.card ι : ℝ) / δ) • ∫ u : sphere (0 : E) 1, (φ z u - φ z' u) ∂μS := by
    rw [prop6_gradient_coord_eq_sphere hδ_pos hδ_lt hh_lip i hz,
      prop6_gradient_coord_eq_sphere hδ_pos hδ_lt hh_lip i hz', ← smul_sub,
      ← integral_sub (hφ_int z hz) (hφ_int z' hz')]
  let B : ℝ := ℓ * vecLInfNorm (z - z').ofLp
  have hB_nn : 0 ≤ B := mul_nonneg hℓ (vecLInfNorm_nonneg _)
  have hnorm_int : ‖∫ u : sphere (0 : E) 1, (φ z u - φ z' u) ∂μS‖ ≤ B := by
    rw [← show (∫ _ : sphere (0 : E) 1, B ∂μS) = B by simp]
    refine norm_integral_le_of_norm_le (integrable_const B) (Filter.Eventually.of_forall fun u ↦ ?_)
    have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hzu : z + δ • (u : E) ∈ thickenedBallSet S_h C_δ := by
      refine ⟨z, hz, ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, hu_norm, mul_one]
      exact hδ_lt.le
    have hzu' : z' + δ • (u : E) ∈ thickenedBallSet S_h C_δ := by
      refine ⟨z', hz', ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, hu_norm, mul_one]
      exact hδ_lt.le
    have hpt_sub : φ z u - φ z' u =
        ((h (z + δ • (u : E))).ofLp i - (h (z' + δ • (u : E))).ofLp i) • (u : E) := by
      dsimp only [φ]; rw [sub_smul]
    rw [hpt_sub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    have hcoord : |(h (z + δ • (u : E))).ofLp i - (h (z' + δ • (u : E))).ofLp i| ≤
        vecLInfNorm (h (z + δ • (u : E)) - h (z' + δ • (u : E))).ofLp :=
      abs_apply_le_vecLInfNorm (h (z + δ • (u : E)) - h (z' + δ • (u : E))).ofLp i
    have hlip := hh_lip (z + δ • (u : E)) hzu (z' + δ • (u : E)) hzu'
    have hshift : ((z + δ • (u : E)) - (z' + δ • (u : E))).ofLp = (z - z').ofLp := by
      ext j
      rw [PiLp.sub_apply, PiLp.sub_apply]
      change (z.ofLp j + δ * (u : E).ofLp j) - (z'.ofLp j + δ * (u : E).ofLp j) =
        z.ofLp j - z'.ofLp j
      ring
    rw [hshift] at hlip
    exact hcoord.trans hlip
  have hnorm_grad :
      ‖gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z -
          gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z'‖ ≤
        ((Fintype.card ι : ℝ) / δ) * B := by
    rw [hgrad_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hnorm_int (by positivity)
  have hsqrt_pow :
      Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) =
        (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = (1 / 2 : ℝ) + (1 : ℝ) by ring,
      Real.rpow_add (Nat.cast_pos.2 hcard_pos), Real.rpow_one]
  calc vecL1Norm (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z -
          gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z').ofLp
      ≤ Real.sqrt (Fintype.card ι) *
          ‖gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z -
            gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ h w).ofLp i) z'‖ :=
        vecL1Norm_le_sqrt_mul_euclidNorm _
    _ ≤ Real.sqrt (Fintype.card ι) * (((Fintype.card ι : ℝ) / δ) * B) :=
        mul_le_mul_of_nonneg_left hnorm_grad (Real.sqrt_nonneg _)
    _ = ((Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) / δ * ℓ) * vecLInfNorm (z - z').ofLp := by
        dsimp only [B]
        rw [← hsqrt_pow]
        ring

end PropertiesOfSmoothedFunctions

section SmoothedPGDDynamics

variable {n d : ℕ}

/-- Unsmoothed PGD map packaged as a function on `EuclideanSpace ℝ (StateIdx n d ⊕ Unit)`. -/
@[expose] def pgdStepOnEuc
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (StateIdx n d ⊕ Unit)) : EuclideanSpace ℝ (Fin n) :=
  let p := (stateControlEucCLE n d).symm x
  let pr := pairOfStateVec p.1
  pgdStep J C pr.1 pr.2 p.2

theorem pgdStepOnEuc_def
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (StateIdx n d ⊕ Unit)) :
    pgdStepOnEuc J C x =
      pgdStep J C (pairOfStateVec ((stateControlEucCLE n d).symm x).1).1
        (pairOfStateVec ((stateControlEucCLE n d).symm x).1).2
        ((stateControlEucCLE n d).symm x).2 := rfl

@[simp, grind =]
theorem pgdStepOnEuc_apply_stateControl
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    pgdStepOnEuc J C (stateControlEucCLE n d (stateVecOfPair ξ θ, α)) = pgdStep J C ξ θ α := by
  simp [pgdStepOnEuc_def, pairOfStateVec_stateVecOfPair]

/-- Randomized ball-smoothed PGD update
`\tilde{f}_{\mathrm{PGD}}(\xi, \theta, \alpha; \delta)`. -/
@[expose] def smoothedPgdFun
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
    (stateControlEucCLE n d (stateVecOfPair ξ θ, α))

theorem smoothedPgdFun_def
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    smoothedPgdFun J C δ ξ θ α =
      NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
        (stateControlEucCLE n d (stateVecOfPair ξ θ, α)) := rfl

theorem fullPgdStep_smoothedPgdFun_apply
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (ζ : StateIdx n d → ℝ) (α : ℝ) :
    fullPgdStep (smoothedPgdFun J C δ) ζ α =
      stateVecOfPair
        (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
          (stateControlEucCLE n d (ζ, α)))
        (pairOfStateVec ζ).2 := by
  change stateVecOfPair (smoothedPgdFun J C δ (pairOfStateVec ζ).1 (pairOfStateVec ζ).2 α)
      (pairOfStateVec ζ).2 = _
  rw [smoothedPgdFun_def, stateVecOfPair_pairOfStateVec]

/-- Continuity of `pgdStepOnEuc J C` under `ObjAssumptions`. -/
theorem continuous_pgdStepOnEuc
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) :
    Continuous (pgdStepOnEuc J C) := by
  let extract : ((StateIdx n d → ℝ) × ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ ((pairOfStateVec p.1).1, (pairOfStateVec p.1).2, p.2)
  have hex_cont : Continuous extract := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_snd)
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp continuous_fst)
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun j ↦ (continuous_apply (Sum.inr j)).comp continuous_fst)
  have heq : pgdStepOnEuc J C =
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        pgdStep J C q.1 q.2.1 q.2.2) ∘
        (extract ∘ (stateControlEucCLE n d).symm) := by
    funext x
    exact pgdStepOnEuc_def J C x
  rw [heq]
  exact (continuous_pgdStep hJ).comp (hex_cont.comp (stateControlEucCLE n d).symm.continuous)

/-- Continuous differentiability (`ContDiff ℝ 1`) of `smoothedPgdFun J C δ` in `(ζ, α)`. -/
theorem contDiff_smoothedPgdFun
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun p : (StateIdx n d → ℝ) × ℝ ↦
      smoothedPgdFun J C δ (pairOfStateVec p.1).1 (pairOfStateVec p.1).2 p.2) := by
  have heq : (fun p : (StateIdx n d → ℝ) × ℝ ↦
        smoothedPgdFun J C δ (pairOfStateVec p.1).1 (pairOfStateVec p.1).2 p.2) =
      fun p ↦ NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
        (stateControlEucCLE n d p) := by
    ext p i
    simp [smoothedPgdFun_def, stateVecOfPair_pairOfStateVec]
  rw [heq]
  exact (NonsmoothOptimization.contDiff_vecBallSmooth (continuous_pgdStepOnEuc hJ) hδ).comp
    (stateControlEucCLE n d).contDiff

/-- Continuous differentiability (`ContDiff ℝ 1`) of the full augmented smoothed PGD map
`(ζ, α) ↦ fullPgdStep (smoothedPgdFun J C δ) ζ α` for arbitrary constraint sets `C` and
`δ > 0`. -/
theorem contDiff_smoothedFullPgdStep
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun p : (StateIdx n d → ℝ) × ℝ ↦
      fullPgdStep (smoothedPgdFun J C δ) p.1 p.2) := by
  have hsm : ContDiff ℝ 1 (fun p : (StateIdx n d → ℝ) × ℝ ↦
      NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C) (stateControlEucCLE n d p)) :=
    (NonsmoothOptimization.contDiff_vecBallSmooth (continuous_pgdStepOnEuc hJ) hδ).comp
      (stateControlEucCLE n d).contDiff
  let sndEuc : ((StateIdx n d → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))).comp
      ((stateVecCLE n d).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (StateIdx n d → ℝ) ℝ))
  have heq : (fun p : (StateIdx n d → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2) =
      fun p ↦ stateVecCLE n d
        (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C) (stateControlEucCLE n d p),
          sndEuc p) := by
    ext p idx
    rw [fullPgdStep_smoothedPgdFun_apply]
    rfl
  rw [heq]
  exact (stateVecCLE n d).contDiff.comp (hsm.prodMk sndEuc.contDiff)

private lemma lipschitzOn_pgdStepOnEuc_of_isBounded
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L)
    {T : Set (EuclideanSpace ℝ (StateIdx n d ⊕ Unit))} (hT : Bornology.IsBounded T) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ x ∈ T, ∀ y ∈ T,
      vecLInfNorm (pgdStepOnEuc J C x - pgdStepOnEuc J C y).ofLp ≤
        ℓ * vecLInfNorm (x - y).ofLp := by
  let E := EuclideanSpace ℝ (StateIdx n d ⊕ Unit)
  let unproj : E → EuclideanSpace ℝ (Fin n) := fun x ↦
    let p := (stateControlEucCLE n d).symm x
    let pr := pairOfStateVec p.1
    pr.1 - p.2 • gradXi J pr.1 pr.2
  let ξCLM : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl (Sum.inl i)))
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inl (Sum.inl i))).continuous) }
  let θCLM : E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inl (Sum.inr j)))
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (EuclideanSpace.proj (Sum.inl (Sum.inr j))).continuous) }
  let αCLM : E →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr ())
  have hunproj_eq : unproj = fun x ↦ ξCLM x - αCLM x • (Function.uncurry (gradXi J))
      (ξCLM x, θCLM x) := by
    ext x i; rfl
  have hunproj_c1 : ContDiff ℝ 1 unproj := by
    rw [hunproj_eq]
    exact ξCLM.contDiff.sub
      (αCLM.contDiff.smul (hJ.contDiff_gradXi.comp (ξCLM.prod θCLM).contDiff))
  obtain ⟨B, hB⟩ := hT.subset_closedBall 0
  let R : ℝ := max B 0
  have hT_sub : T ⊆ closedBall (0 : E) R :=
    hB.trans (closedBall_subset_closedBall (le_max_left B 0))
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hunproj_c1.continuous_fderiv one_ne_zero).continuousOn
  let K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let mDim : ℕ := Fintype.card (StateIdx n d ⊕ Unit)
  let ℓ : ℝ := max (K₀ * Real.sqrt mDim) 1
  refine ⟨ℓ, by positivity, fun x hx y hy ↦ ?_⟩
  have hxR : x ∈ closedBall (0 : E) R := hT_sub hx
  have hyR : y ∈ closedBall (0 : E) R := hT_sub hy
  have hlip_unproj : ‖unproj x - unproj y‖ ≤ K₀ * ‖x - y‖ :=
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hunproj_c1.differentiable one_ne_zero) z)
      (fun z hz ↦ (hK z hz).trans (le_max_left K 0)) hyR hxR |>.trans_eq
        (by rw [norm_sub_rev x y])
  have hproj_step : ‖pgdStepOnEuc J C x - pgdStepOnEuc J C y‖ ≤ ‖unproj x - unproj y‖ := by
    have h := (Optimization.lipschitzWith_one_metricProj C).dist_le_mul (unproj x) (unproj y)
    simpa only [pgdStepOnEuc_def, pgdStep_def, dist_eq_norm, NNReal.coe_one, one_mul] using h
  have hl1 := vecLInfNorm_le_euclidNorm (pgdStepOnEuc J C x - pgdStepOnEuc J C y)
  have hl2 := euclidNorm_le_sqrt_mul_vecLInfNorm (x - y)
  have hl2' : K₀ * ‖x - y‖ ≤ K₀ * (Real.sqrt mDim * vecLInfNorm (x - y).ofLp) :=
    mul_le_mul_of_nonneg_left hl2 hK₀
  have hl3 : K₀ * Real.sqrt mDim ≤ ℓ := le_max_left _ _
  exact hl1.trans (hproj_step.trans (hlip_unproj.trans (hl2'.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl3 (vecLInfNorm_nonneg _)))))

private lemma gradFullPgdCoord_smoothed_inl_eq
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin n) (ζ : StateIdx n d → ℝ) (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) (Sum.inl i) ζ α =
      (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C) w).ofLp i)
        (stateControlEucCLE n d (ζ, α))).ofLp := by
  let g : EuclideanSpace ℝ (StateIdx n d ⊕ Unit) → ℝ :=
    fun w ↦ (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C) w).ofLp i
  have hg_c1 : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1
      ((EuclideanSpace.proj i) ∘ NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C))
    exact (EuclideanSpace.proj i).contDiff.comp
      (NonsmoothOptimization.contDiff_vecBallSmooth (continuous_pgdStepOnEuc hJ) hδ)
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable one_ne_zero
  have hcomp_eq : (fun p : (StateIdx n d → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inl i)) =
      fun p ↦ g (stateControlEucCLE n d p) := by
    ext p
    rw [fullPgdStep_smoothedPgdFun_apply]
    simp [g]
  have hf_eq : fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inl i)) (ζ, α) =
      (fderiv ℝ g (stateControlEucCLE n d (ζ, α))).comp
        (stateControlEucCLE n d).toContinuousLinearMap := by
    rw [hcomp_eq]
    exact ((hg_diff _).hasFDerivAt.comp (ζ, α)
      (stateControlEucCLE n d).toContinuousLinearMap.hasFDerivAt).fderiv
  have hgrad_inner : ∀ v, fderiv ℝ g (stateControlEucCLE n d (ζ, α)) v =
      ⟪gradient g (stateControlEucCLE n d (ζ, α)), v⟫_ℝ := fun v ↦ by
    rw [(hg_diff _).hasGradientAt.hasFDerivAt.fderiv]
    simp
  ext idx
  rcases idx with j | u
  · rw [gradFullPgdCoord_inl, hf_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      stateControlEucCLE_single_inl, hgrad_inner, EuclideanSpace.inner_single_right, one_mul]
    rfl
  · cases u
    rw [gradFullPgdCoord_inr, hf_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      stateControlEucCLE_single_inr, hgrad_inner, EuclideanSpace.inner_single_right, one_mul]
    rfl

private lemma gradFullPgdCoord_smoothed_inr_eq
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (δ : ℝ) (j : Fin d) (ζ : StateIdx n d → ℝ) (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) (Sum.inr j) ζ α =
      Sum.elim (fun l ↦ if l = Sum.inr j then 1 else 0) (fun _ ↦ 0) := by
  let pJ : ((StateIdx n d → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx n d ↦ ℝ) (Sum.inr j)).comp
      (ContinuousLinearMap.fst ℝ (StateIdx n d → ℝ) ℝ)
  have heq : (fun p : (StateIdx n d → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inr j)) = pJ := by
    ext p; simp [pJ, fullPgdStep_inr]
  have hfd : fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inr j)) (ζ, α) = pJ := by
    rw [heq]; exact pJ.hasFDerivAt.fderiv
  ext (l | u)
  · rw [gradFullPgdCoord_inl, hfd]
    simp [pJ, Pi.single_apply, eq_comm]
  · rw [gradFullPgdCoord_inr, hfd]
    simp [pJ]

/-- **Proposition 7 (`Prop: Properties of Smoothed Full Dynamics`)**: Under Assumptions 1–4 and
`0 < c_α ≤ C_α < 2 / L`, for any `C_δ : ℝ`, there exists `ℓ > 0` (independent of `δ`) and for
every `δ ∈ (0, C_δ]` positive curvature bounds `μ̃_i` such that over `trajStateControlDomain`:
1. `‖fullPgdStep (smoothedPgdFun J C δ) ζ α - fullPgdStep (pgdStep J C) ζ α‖_∞ ≤ ℓ * δ`, and
2. `‖∇ f̃_i(ζ, α) - ∇ f̃_i(ζ', α')‖_1 ≤ μ̃_i * ‖(ζ - ζ', α - α')‖_∞`. -/
theorem exists_smoothedFullPgd_bounds
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (CDelta : ℝ) (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (hCα : CAlpha < 2 / L) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ δ ∈ Set.Ioc 0 CDelta,
      ∃ μTilde : StateIdx n d → ℝ, (∀ i, 0 < μTilde i) ∧
        (∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
          vecLInfNorm (fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 -
            fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * δ) ∧
        (∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
          ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
            ∀ i : StateIdx n d,
              vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
                gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
                μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2))) := by
  let S_h : Set (EuclideanSpace ℝ (StateIdx n d ⊕ Unit)) :=
    stateControlEucCLE n d '' trajStateControlDomain J C S₀ Θ cAlpha CAlpha
  have hdom_bd : Bornology.IsBounded (trajStateControlDomain J C S₀ Θ cAlpha CAlpha) :=
    isBounded_trajStateControlDomain hJ hC hΘ hS₀ hcα hcC hCα
  have hS_bd : Bornology.IsBounded S_h :=
    (stateControlEucCLE n d).toContinuousLinearMap.lipschitzWith.isBounded_image hdom_bd
  have hthick_bd : Bornology.IsBounded (thickenedBallSet S_h (CDelta + 1)) :=
    isBounded_thickenedBallSet hS_bd (CDelta + 1)
  obtain ⟨ℓ, hℓ_pos, hℓ_lip⟩ := lipschitzOn_pgdStepOnEuc_of_isBounded hJ hthick_bd
  refine ⟨ℓ, hℓ_pos, fun δ ⟨hδ_pos, hδ_le⟩ ↦ ?_⟩
  let mDim : ℕ := Fintype.card (StateIdx n d ⊕ Unit)
  let cVal : ℝ := max ((mDim : ℝ) ^ ((3 : ℝ) / 2) / δ * ℓ) 1
  have hcVal_pos : 0 < cVal := by positivity
  refine ⟨fun _ ↦ cVal, fun _ ↦ hcVal_pos, fun p hp ↦ ?_, fun p hp q hq idx ↦ ?_⟩
  · have hp_mem : stateControlEucCLE n d p ∈ S_h := ⟨p, hp, rfl⟩
    have hprop := prop6_vecLInfNorm_vecBallSmooth_sub_le hδ_pos (by linarith : δ ≤ CDelta + 1)
      hℓ_pos.le hℓ_lip hp_mem
    have hdiff_eq :
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 - fullPgdStep (pgdStep J C) p.1 p.2 =
          Sum.elim
            (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
                (stateControlEucCLE n d p) -
              pgdStepOnEuc J C (stateControlEucCLE n d p)).ofLp
            (0 : Fin d → ℝ) := by
      ext (i | j)
      · rw [Pi.sub_apply, fullPgdStep_smoothedPgdFun_apply, stateVecOfPair_inl, fullPgdStep_inl,
          Sum.elim_inl, PiLp.sub_apply, pgdStepOnEuc_def]
        simp [stateControlEucCLE]
      · rw [Pi.sub_apply, fullPgdStep_smoothedPgdFun_apply, stateVecOfPair_inr, fullPgdStep_inr,
          pairOfStateVec_snd_apply, sub_self, Sum.elim_inr]
        rfl
    rw [hdiff_eq, vecLInfNorm_sum_elim, show vecLInfNorm (0 : Fin d → ℝ) = 0 from norm_zero,
      max_eq_left (vecLInfNorm_nonneg _)]
    exact hprop
  · rcases idx with i | j
    · have hp_mem : stateControlEucCLE n d p ∈ S_h := ⟨p, hp, rfl⟩
      have hq_mem : stateControlEucCLE n d q ∈ S_h := ⟨q, hq, rfl⟩
      have hprop := prop6_vecL1Norm_gradient_sub_le hδ_pos (by linarith : δ < CDelta + 1)
        hℓ_pos.le hℓ_lip hp_mem hq_mem i
      rw [gradFullPgdCoord_smoothed_inl_eq hJ hδ_pos i p.1 p.2,
        gradFullPgdCoord_smoothed_inl_eq hJ hδ_pos i q.1 q.2]
      have hsub_ofLp :
          (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp i) (stateControlEucCLE n d p)).ofLp -
            (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp i) (stateControlEucCLE n d q)).ofLp =
          (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp i) (stateControlEucCLE n d p) -
            gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp i) (stateControlEucCLE n d q)).ofLp := rfl
      rw [hsub_ofLp, ← vecLInfNorm_stateControlEucCLE_sub p q]
      exact hprop.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecLInfNorm_nonneg _))
    · rw [gradFullPgdCoord_smoothed_inr_eq δ j p.1 p.2,
        gradFullPgdCoord_smoothed_inr_eq δ j q.1 q.2, sub_self,
        show vecL1Norm (0 : StateIdx n d ⊕ Unit → ℝ) = 0 by simp [vecL1Norm_def]]
      exact mul_nonneg hcVal_pos.le (vecLInfNorm_nonneg _)

/-- **Quadratic linearization error bound for smoothed PGD dynamics**
(`\eqref{Eqn: Quadratic Bound on Linearization Error, with Smoothed Dynamics}`). -/
theorem abs_smoothed_linearizationError_le
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hΘ : ParamAssumptions Θ)
    {cAlpha CAlpha δ : ℝ} (hδ : 0 < δ)
    {μTilde : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μTilde i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
          μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζ ζHat : StateIdx n d → ℝ} {α αHat : ℝ}
    (hp : (ζ, α) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha)
    (hq : (ζHat, αHat) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha) (i : StateIdx n d) :
    |linearizationError (fullPgdStep (smoothedPgdFun J C δ)) ζ α ζHat αHat i| ≤
      μTilde i * (vecLInfNorm (Sum.elim (ζ - ζHat) (fun _ : Unit ↦ α - αHat))) ^ 2 :=
  abs_linearizationError_le (convex_trajStateControlDomain J C S₀ hΘ.convex cAlpha CAlpha)
    (contDiff_smoothedFullPgdStep hJ hδ) hμ_nn hμ hp hq i

/-- **Combined smoothing-plus-linearization disturbance bound**
(repaired `\eqref{Eqn: Disturbance Bound, Stacked, with Smoothed Dynamics}` with factor `\delta`):
for `(ζ, α)` and `(ζHat, αHat)` in `trajStateControlDomain`,
`|\tilde{d}_i| \le 2 \ell \delta + \tilde{\mu}_i \|(\Delta\zeta, \Delta\alpha)\|_\infty^2`. -/
theorem abs_smoothedLinearizationDisturbance_le
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hΘ : ParamAssumptions Θ)
    {cAlpha CAlpha δ ℓ : ℝ} (hδ : 0 < δ)
    (hℓ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      vecLInfNorm (fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 -
        fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * δ)
    {μTilde : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μTilde i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
          μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζ ζHat : StateIdx n d → ℝ} {α αHat : ℝ}
    (hp : (ζ, α) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha)
    (hq : (ζHat, αHat) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha) (i : StateIdx n d) :
    |smoothedLinearizationDisturbance (fullPgdStep (pgdStep J C))
        (fullPgdStep (smoothedPgdFun J C δ)) ζ α ζHat αHat i| ≤
      2 * ℓ * δ +
        μTilde i * (vecLInfNorm (Sum.elim (ζ - ζHat) (fun _ : Unit ↦ α - αHat))) ^ 2 := by
  rw [smoothedLinearizationDisturbance_def]
  simp only [Pi.add_apply, Pi.sub_apply]
  have hlin := abs_smoothed_linearizationError_le hJ hΘ hδ hμ_nn hμ hp hq i
  have hp_sm : |fullPgdStep (pgdStep J C) ζ α i - fullPgdStep (smoothedPgdFun J C δ) ζ α i| ≤
      ℓ * δ := by
    rw [abs_sub_comm]
    exact (abs_apply_le_vecLInfNorm _ i).trans (hℓ (ζ, α) hp)
  have hq_sm :
      |fullPgdStep (smoothedPgdFun J C δ) ζHat αHat i -
          fullPgdStep (pgdStep J C) ζHat αHat i| ≤ ℓ * δ :=
    (abs_apply_le_vecLInfNorm _ i).trans (hℓ (ζHat, αHat) hq)
  have htri :
      |linearizationError (fullPgdStep (smoothedPgdFun J C δ)) ζ α ζHat αHat i +
          (fullPgdStep (pgdStep J C) ζ α i - fullPgdStep (smoothedPgdFun J C δ) ζ α i) +
          (fullPgdStep (smoothedPgdFun J C δ) ζHat αHat i -
            fullPgdStep (pgdStep J C) ζHat αHat i)| ≤
        |linearizationError (fullPgdStep (smoothedPgdFun J C δ)) ζ α ζHat αHat i| +
          |fullPgdStep (pgdStep J C) ζ α i - fullPgdStep (smoothedPgdFun J C δ) ζ α i| +
          |fullPgdStep (smoothedPgdFun J C δ) ζHat αHat i -
            fullPgdStep (pgdStep J C) ζHat αHat i| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end SmoothedPGDDynamics

end Papers.arxiv_2604_27355

end

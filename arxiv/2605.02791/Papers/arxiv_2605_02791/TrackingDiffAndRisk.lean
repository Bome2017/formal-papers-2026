module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.MeasureTheory.Function.L1Space.Dual
public import TauCeti.MeasureTheory.Function.Lp.Dual
public import Papers.arxiv_2605_02791.TrackingAndExistence
public import Papers.arxiv_2605_02791.LinearizedDifferentiability

/-!
# Differentiability of $\mathcal{J}_u$, Risk-Measure Calculus, and Primal Optimality Conditions

This module formalizes:
* **Theorem 5.6** (`thm:frechet_diff`, `main.tex:1109-1146`): continuous Fréchet differentiability
  of the ensemble tracking map $u \mapsto \mathcal{J}_u \in L^1_\mu(\Theta, \mathbb{R})$, its
  pointwise integral formula $D_u \mathcal{J}_u[v](\theta) = \int_{[0, T]} D_x a(t, x_u^\theta(t),
  \theta) \cdot y_{u, v}^\theta(t)\,d\nu(t)$, and weak-to-strong operator-norm convergence of
  $D_u \mathcal{J}_{u_m}$ along weakly convergent control sequences;
* **Risk-measure regularity & Hadamard calculus** under `RiskMeasureAssumptions` (`ass:sigma_1`):
  global finiteness, continuity, local Lipschitzness, nonempty subdifferential
  $\partial \mathcal{R}(W) \subseteq L^\infty_\mu(\Theta, \mathbb{R})$, and support-function
  representation of the Hadamard directional derivative;
* **Control dual representation** $L^{q'}([0, T], \mathbb{R}^k) \twoheadrightarrow
  (L^q([0, T], \mathbb{R}^k))^*$ and subdifferential calculus for the running cost $\rho$;
* **Theorem 6.1** (`thm:pfoop`, `eq:primal-opt`, `main.tex:1161-1169`): primal first-order
  optimality condition over any (not necessarily convex) admissible control set $\mathcal{U}$.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### Part 1: Fréchet Differentiability & Weak-to-Strong Compactness of $\mathcal{J}_u$
(Theorem 5.6, `thm:frechet_diff`) -/

section TrackingDifferentiability

variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}

theorem AdmissibleIntegrandAssumptions.one_le_p₁ {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    1 ≤ p₁ := by
  linarith [(admissibleIntegrandAssumptions_iff.mp ha).2.1]

theorem AdmissibleIntegrandAssumptions.p₁_le_p₀ {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    p₁ ≤ p₀ :=
  (admissibleIntegrandAssumptions_iff.mp ha).2.2.1.trans
    (by linarith [(admissibleIntegrandAssumptions_iff.mp ha).1])

/-- Explicit Fréchet differential
$D_u \mathcal{J}_u = \langle \nu, \cdot \rangle \circ A'(X^u) \circ D_u X^u
\in \mathcal{L}(L^q([0, T], \mathbb{R}^k), L^1_\mu(\Theta, \mathbb{R}))$
(`thm:frechet_diff`, `main.tex:1117`). -/
def trackingTermFDerivCLM (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p₀ p₁ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ControlLp T k q) :
    ControlLp T k q →L[ℝ] Lp ℝ 1 μ :=
  (radonIntegralCLM T ν).comp
    ((nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u)).comp
      (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u))

theorem trackingTermFDerivCLM_def (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p₀ p₁ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ControlLp T k q) :
    trackingTermFDerivCLM T q μ ν p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ a u =
      (radonIntegralCLM T ν).comp
        ((nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u)).comp
          (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u)) := by rfl

@[simp, grind =]
theorem trackingTermFDerivCLM_apply (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p₀ p₁ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (a : ℝ → StateVec n → Θ → ℝ)
    (u v : ControlLp T k q) :
    trackingTermFDerivCLM T q μ ν p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ a u v =
      radonIntegralCLM T ν
        (nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u)
          (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u v)) := by rfl

/-- Fréchet differentiability of $u \mapsto \mathcal{J}_u$
(`thm:frechet_diff`, `main.tex:1109-1128`): $u \mapsto \mathcal{J}_u$ is Fréchet differentiable at
every $u \in L^q([0, T], \mathbb{R}^k)$ with derivative `trackingTermFDerivCLM`. -/
theorem hasFDerivAt_trackingTerm {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u : ControlLp T k q) :
    HasFDerivAt (fun w : ControlLp T k q ↦ trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a w)
      (trackingTermFDerivCLM T q μ ν p₀ p₁ hT hq ha.one_le_p₁ ha.p₁_le_p₀ F hF hFs hx₀ a u) u := by
  have hp₀ : 2 ≤ p₀ := by linarith [(admissibleIntegrandAssumptions_iff.mp ha).1]
  have hp₁₂ : p₁ ≤ p₀ / 2 := (admissibleIntegrandAssumptions_iff.mp ha).2.2.1
  have h1 := hasFDerivAt_ensembleTrajLp1 hT hq hp₀ ha.one_le_p₁ hp₁₂ hF hFs hx₀ u
  have h2 := hasFDerivAt_nemytskijACont ha
    (ensembleTrajLp1 T μ ha.one_le_p₁ ha.p₁_le_p₀ F x₀ u)
  have h3 := (radonIntegralCLM (E := Lp ℝ 1 μ) T ν).hasFDerivAt
    (x := nemytskijACont T μ p₁ a (ensembleTrajLp1 T μ ha.one_le_p₁ ha.p₁_le_p₀ F x₀ u))
  have hcomp := h3.comp u (h2.comp u h1)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  simp only [Function.comp_def, trackingTerm_def, trackingPath_def]

/-- Pointwise integral formula for $D_u \mathcal{J}_u$ (`thm:frechet_diff`, `main.tex:1118`):
for $\mu$-a.e. $\theta \in \Theta$,
$D_u \mathcal{J}_u[v](\theta) = \int_{[0, T]} D_x a(t, x_u^\theta(t), \theta)[y_{u, v}^\theta(t)]
\,d\nu(t)$. -/
theorem coeFn_trackingTermFDerivCLM_ae {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u v : ControlLp T k q) :
    (trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀ F hF hFs hx₀ a u v :
        Θ → ℝ) =ᵐ[μ]
      fun θ ↦ ∫ t in Icc 0 T,
        fderiv ℝ (fun z ↦ a t z θ) (pointwiseTraj T F x₀ u θ t)
          (pointwiseLinTraj T F x₀ u v θ t) ∂ν := by
  have hp₁2 : 2 < p₁ := (admissibleIntegrandAssumptions_iff.mp ha).2.1
  have hp₁ : 1 ≤ p₁ := ha.one_le_p₁
  have hp₁_gt : 1 < p₁ := by linarith
  have hp₁₀ : p₁ ≤ p₀ := ha.p₁_le_p₀
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp₁_gt
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨L', hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  have hL : 0 ≤ L := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC : 0 ≤ C := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  obtain ⟨_, hx₀_mem⟩ := initialDataAssumption_iff.mp hx₀
  obtain ⟨C_der, g_der, g_bar_da, hC_der, hg_der0, hg_der_mem, hg_bar0, hg_bar_mem, hda_bnd⟩ :=
    ae_bound_fderiv_admissibleIntegrand ha
  set W := nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u)
    (ensembleLinTrajCLM T q μ p₀ p₁ hT.le hq hp₁ hp₁₀ F hF hFs hx₀ u v)
  let f : ℝ → Θ → ℝ := fun t θ ↦
    fderiv ℝ (fun z ↦ a t z θ) (pointwiseTraj T F x₀ u θ t) (pointwiseLinTraj T F x₀ u v θ t)
  have hW_ae : ∀ t (ht : t ∈ Icc 0 T), (W ⟨t, ht⟩ : Θ → ℝ) =ᵐ[μ] f t := by
    intro t ht
    have h1 := nemytskijFDerivCont_apply ha (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u)
      (ensembleLinTrajCLM T q μ p₀ p₁ hT.le hq hp₁ hp₁₀ F hF hFs hx₀ u v) ⟨t, ht⟩
    have h2 := coeFn_nemytskijDerSlice_apply ha ht
      (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u ⟨t, ht⟩)
      (ensembleLinTrajCLM T q μ p₀ p₁ hT.le hq hp₁ hp₁₀ F hF hFs hx₀ u v ⟨t, ht⟩)
    rw [show W ⟨t, ht⟩ = nemytskijDerSlice μ p₁ a t
      (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u ⟨t, ht⟩)
      (ensembleLinTrajCLM T q μ p₀ p₁ hT.le hq hp₁ hp₁₀ F hF hFs hx₀ u v ⟨t, ht⟩) from h1]
    filter_upwards [h2, coeFn_ensembleTrajLp1_ae hT hq hp₁ hp₁₀ hF hx₀ u ⟨t, ht⟩,
      coeFn_ensembleLinTrajCLM_ae hT.le hq hp₁ hp₁₀ hF hFs hx₀ u v ⟨t, ht⟩] with θ hθ hX hY
    rw [hθ, hX, hY]
  have hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (f t) μ := fun t ht ↦
    (Lp.aestronglyMeasurable (W ⟨t, ht⟩)).congr (hW_ae t ht)
  have hcont : ∀ᵐ θ ∂μ, ContinuousOn (fun t ↦ f t θ) (Icc 0 T) := by
    have hda_c := (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1
    filter_upwards [hda_c, hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ ⟨_, hda⟩ hθ hs
    have hX := continuousOn_pointwiseTraj hT.le x₀ hθ hq u
    have hY := continuousOn_pointwiseLinTraj (x₀ := x₀) hT.le hL hθ hs hq u v
    have hmap : ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ a t z θ) (pointwiseTraj T F x₀ u θ t))
        (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hpair : Continuous (fun t : Icc (0 : ℝ) T ↦
          (t, pointwiseTraj T F x₀ u θ t.1)) :=
        continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hX)
      exact hda.comp hpair
    exact hmap.clm_apply hY
  have hdom : ∃ dom : Θ → ℝ, Integrable dom μ ∧ ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ‖f t θ‖ ≤ dom θ := by
    set U := controlCoordL1 T u; set V := controlCoordL1 T v; set E := Real.exp (L * U)
    have hU0 : 0 ≤ U := controlCoordL1_nonneg T u
    have hV0 : 0 ≤ V := controlCoordL1_nonneg T v
    have hE0 : 0 ≤ E := Real.exp_nonneg _
    let Bx θ := (‖x₀ θ‖ + C * U) * E
    let By θ := (C + L * Bx θ) * E * V
    let Bda θ := C_der * (Bx θ) ^ (p₁ - 1) + 2 * g_der θ * Bx θ + g_bar_da θ
    refine ⟨fun θ ↦ Bda θ * By θ, ?_, ?_⟩
    · have hBx_mem : MemLp Bx (ENNReal.ofReal p₁) μ :=
        ((hx₀_mem.norm.add (memLp_const (C * U))).mul_const E).mono_exponent
          (ENNReal.ofReal_le_ofReal hp₁₀)
      have hBy_mem : MemLp By (ENNReal.ofReal p₁) μ :=
        (((memLp_const C).add (hBx_mem.const_mul L)).mul_const E).mul_const V
      have hBx_nn : ∀ θ, 0 ≤ Bx θ := fun θ ↦ by dsimp only [Bx]; positivity
      have hBx_p1m1 : MemLp (fun θ ↦ (Bx θ) ^ (p₁ - 1)) (ENNReal.ofReal (conjugateExp p₁)) μ := by
        have hmul : conjugateExp p₁ * (p₁ - 1) = p₁ := by
          rw [conjugateExp_apply]; field_simp [(by linarith : p₁ - 1 ≠ 0)]
        have hpos : 0 < p₁ - 1 := by linarith
        have hq'pos : 0 < conjugateExp p₁ := by
          rw [conjugateExp_apply]; exact div_pos (by linarith) (by linarith)
        have hnorm_eq : (fun θ ↦ (Bx θ) ^ (p₁ - 1)) = fun θ ↦ ‖Bx θ‖ ^ (p₁ - 1) :=
          funext fun θ ↦ by rw [Real.norm_of_nonneg (hBx_nn θ)]
        rw [memLp_iff, hnorm_eq, eLpNorm_norm_rpow Bx hBx_mem.aestronglyMeasurable hpos,
          ← ENNReal.ofReal_mul hq'pos.le, hmul]
        exact ENNReal.rpow_lt_top_of_nonneg hpos.le hBx_mem.eLpNorm_ne_top
      have hgBx : MemLp (fun θ ↦ g_der θ * Bx θ) (ENNReal.ofReal (conjugateExp p₁)) μ := by
        have _ : ENNReal.HolderTriple (ENNReal.ofReal p₁)
            (ENNReal.ofReal (p₁ / (p₁ - 2))) (ENNReal.ofReal (conjugateExp p₁)) := by
          constructor
          have h1 : 0 < p₁ / (p₁ - 2) := div_pos (by linarith) (by linarith)
          have h2 : 0 < p₁ := by linarith
          have h3 : 0 < conjugateExp p₁ := by
            rw [conjugateExp_apply]; exact div_pos (by linarith) (by linarith)
          rw [← ENNReal.ofReal_inv_of_pos h2, ← ENNReal.ofReal_inv_of_pos h1,
            ← ENNReal.ofReal_inv_of_pos h3,
            ← ENNReal.ofReal_add (inv_nonneg.mpr h2.le) (inv_nonneg.mpr h1.le)]
          congr 1
          rw [conjugateExp_apply]
          have hp1ne : p₁ ≠ 0 := h2.ne'
          have hp2ne : p₁ - 2 ≠ 0 := by linarith
          have hp1m1 : p₁ - 1 ≠ 0 := by linarith
          field_simp [hp1ne, hp2ne, hp1m1]; ring
        have hmul := hBx_mem.fun_mul hg_der_mem (r := ENNReal.ofReal (conjugateExp p₁))
        simpa only [mul_comm] using hmul
      have hBda_mem : MemLp Bda (ENNReal.ofReal (conjugateExp p₁)) μ :=
        ((hBx_p1m1.const_mul C_der).add (by
          simpa only [mul_assoc] using hgBx.const_mul 2)).add hg_bar_mem
      have _ := holderConjugate_ofReal_conjugateExp hp₁_gt
      exact hBda_mem.integrable_mul hBy_mem
    · filter_upwards [hda_bnd, hg_der0, hg_bar0, hFLC.ae_goodFieldParam,
        hFsL'.ae_goodSmoothParam] with θ hda hg0 hgb0 hθ hs t ht
      have hX_le : ‖pointwiseTraj T F x₀ u θ t‖ ≤ Bx θ :=
        norm_pointwiseTraj_le hT.le x₀ hθ hq u ht
      have hY_le : ‖pointwiseLinTraj T F x₀ u v θ t‖ ≤ By θ :=
        (norm_pointwiseLinTraj_le (x₀ := x₀) hT.le hL hθ hs hq u v ht).trans_eq
          (by dsimp only [By, Bx, E, U, V]; ring)
      have hda_le : ‖fderiv ℝ (fun z ↦ a t z θ) (pointwiseTraj T F x₀ u θ t)‖ ≤ Bda θ := by
        refine (hda t ht _).trans ?_
        dsimp only [Bda]
        gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hda_le hY_le (norm_nonneg _) (by
          dsimp only [Bda, Bx]; positivity))
  exact coeFn_radonIntegralCLM_Lp_ae W
    (integrable_uncurry_of_continuousOn_of_bound hmeas hcont hdom) hW_ae

/-- Gradient-inner-product form of `coeFn_trackingTermFDerivCLM_ae`
(`main.tex:1209`). -/
theorem coeFn_trackingTermFDerivCLM_ae_stateGrad {T q : ℝ} {μ : Measure Θ}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u v : ControlLp T k q) :
    (trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀ F hF hFs hx₀ a u v :
        Θ → ℝ) =ᵐ[μ]
      fun θ ↦ ∫ t in Icc 0 T,
        ⟪stateGrad (fun z ↦ a t z θ) (pointwiseTraj T F x₀ u θ t),
          pointwiseLinTraj T F x₀ u v θ t⟫_ℝ ∂ν := by
  filter_upwards [coeFn_trackingTermFDerivCLM_ae (ν := ν) hT hq hF hFs hx₀ ha u v] with θ hθ
  rw [hθ]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [inner_stateGrad_left]

/-- Weak-to-strong operator-norm continuity of $D_u \mathcal{J}_u$ (`thm:frechet_diff`,
`main.tex:1122-1146`): if $u_m \rightharpoonup u_\infty$ weakly in $L^q([0, T], \mathbb{R}^k)$,
then $D_u \mathcal{J}_{u_m} \to D_u \mathcal{J}_{u_\infty}$ in operator norm. -/
theorem tendsto_trackingTermFDerivCLM_of_weakTendsto {T q : ℝ} {μ : Measure Θ}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
    Tendsto
      (fun m ↦ trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
        F hF hFs hx₀ a (uSeq m))
      atTop
      (𝓝 (trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
        F hF hFs hx₀ a uInf)) := by
  have hp₁ : 1 ≤ p₁ := ha.one_le_p₁
  have hp₁₀ : p₁ ≤ p₀ := ha.p₁_le_p₀
  have hX := tendsto_ensembleTrajLp1_of_weakTendsto hT hq hp₁ hp₁₀ hF hx₀ hw
  have hA'_cont : Continuous (nemytskijFDerivCont T μ p₁ a) := by
    have hcd := (contDiff_one_nemytskijACont ha).continuous_fderiv one_ne_zero
    exact hcd.congr fun Z ↦ (hasFDerivAt_nemytskijACont ha Z).fderiv
  have hA' : Tendsto
      (fun m ↦ nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ (uSeq m)))
      atTop
      (𝓝 (nemytskijFDerivCont T μ p₁ a (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ uInf))) :=
    (hA'_cont.tendsto _).comp hX
  have hDX := tendsto_ensembleLinTrajCLM_of_weakTendsto hT.le hq hp₁ hp₁₀ hF hFs hx₀ hw
  let comp1 := ContinuousLinearMap.compL ℝ (ControlLp T k q)
    (C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) (C(Icc (0 : ℝ) T, Lp ℝ 1 μ))
  let comp2 := ContinuousLinearMap.compL ℝ (ControlLp T k q)
    (C(Icc (0 : ℝ) T, Lp ℝ 1 μ)) (Lp ℝ 1 μ) (radonIntegralCLM T ν)
  exact comp2.continuous.continuousAt.tendsto.comp
    (comp1.continuous₂.continuousAt.tendsto.comp (hA'.prodMk_nhds hDX))

/-- Continuous Fréchet differentiability ($C^1$) of $u \mapsto \mathcal{J}_u$ on
$L^q([0, T], \mathbb{R}^k)$ (`thm:frechet_diff`, `main.tex:1115`). -/
theorem contDiff_one_trackingTerm {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ContDiff ℝ 1 (fun u : ControlLp T k q ↦ trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a u) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀ F hF hFs hx₀ a,
      continuous_iff_seqContinuous.mpr fun _ _ hu ↦
        tendsto_trackingTermFDerivCLM_of_weakTendsto hT hq hF hFs hx₀ ha (Tendsto.weakTendsto hu),
      hasFDerivAt_trackingTerm hT.le hq hF hFs hx₀ ha⟩

end TrackingDifferentiability

/-! ### Part 2: General Banach-Space Convex Directional Derivatives & Subdifferentials -/

section ConvexCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every continuous convex real-valued functional on a normed space is locally Lipschitz. -/
theorem locallyLipschitz_of_convexOn_continuous {φ : E → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) : LocallyLipschitz φ := by
  have hloc := (hconv.locallyLipschitzOn_iff_continuousOn isOpen_univ).mpr hcont.continuousOn
  intro x
  simpa only [nhdsWithin_univ] using hloc (mem_univ x)

/-- Monotonicity of convex difference quotients
$\tau \mapsto (\varphi(x + \tau d) - \varphi(x))/\tau$ on $(0, \infty)$. -/
theorem monotoneOn_convex_quotient {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E) :
    MonotoneOn (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have ht0 : 0 < t := ht
  have hst' : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs0.le ht0.le, (div_le_one ht0).mpr hst⟩
  have hcomb : x + s • d = (1 - s / t) • x + (s / t) • (x + t • d) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne', sub_smul, one_smul]
    abel
  have hineq := hconv.2 (mem_univ x) (mem_univ (x + t • d))
    (sub_nonneg.mpr hst'.2) hst'.1 (sub_add_cancel 1 (s / t))
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  rw [div_le_div_iff₀ hs0 ht0]
  have hmul := mul_le_mul_of_nonneg_left hineq ht0.le
  have hcancel : t * ((s / t) * φ (x + t • d)) = s * φ (x + t • d) := by
    field_simp [ht0.ne']
  have hcancel2 : t * ((1 - s / t) * φ x) = (t - s) * φ x := by
    field_simp [ht0.ne']
  linarith [mul_add t ((1 - s / t) * φ x) ((s / t) * φ (x + t • d))]

/-- Lower bound on convex difference quotients:
$\varphi(x) - \varphi(x - d) \le (\varphi(x + \tau d) - \varphi(x)) / \tau$ for $\tau > 0$. -/
theorem sub_le_convex_quotient {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E)
    {τ : ℝ} (hτ : 0 < τ) :
    φ x - φ (x - d) ≤ (φ (x + τ • d) - φ x) / τ := by
  have hden : 0 < 1 + τ := by linarith
  have hcomb : x = (τ / (1 + τ)) • (x - d) + (1 / (1 + τ)) • (x + τ • d) := by
    rw [smul_sub, smul_add, smul_smul]
    have h1 : (1 / (1 + τ)) * τ = τ / (1 + τ) := by ring
    rw [h1]
    have h2 : (τ / (1 + τ)) • x + (1 / (1 + τ)) • x = x := by
      rw [← add_smul, ← add_div, add_comm τ 1, div_self hden.ne', one_smul]
    calc x = (τ / (1 + τ)) • x + (1 / (1 + τ)) • x := h2.symm
      _ = (τ / (1 + τ)) • x - (τ / (1 + τ)) • d +
          ((1 / (1 + τ)) • x + (τ / (1 + τ)) • d) := by abel
  have hineq := hconv.2 (mem_univ (x - d)) (mem_univ (x + τ • d))
    (div_nonneg hτ.le hden.le) (div_nonneg zero_le_one hden.le)
    (by field_simp [hden.ne']; ring)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  rw [le_div_iff₀ hτ]
  have hmul := mul_le_mul_of_nonneg_left hineq hden.le
  have h1 : (1 + τ) * ((τ / (1 + τ)) * φ (x - d)) = τ * φ (x - d) := by field_simp [hden.ne']
  have h2 : (1 + τ) * ((1 / (1 + τ)) * φ (x + τ • d)) = φ (x + τ • d) := by field_simp [hden.ne']
  linarith [mul_add (1 + τ) ((τ / (1 + τ)) * φ (x - d)) ((1 / (1 + τ)) * φ (x + τ • d))]

/-- Right-sided Gâteaux directional derivative existence for any convex real-valued functional. -/
theorem tendsto_directionalDeriv_of_convexOn {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E) :
    Tendsto (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ) (𝓝[>] (0 : ℝ))
      (𝓝 (directionalDeriv φ x d)) := by
  set q : ℝ → ℝ := fun τ ↦ (φ (x + τ • d) - φ x) / τ
  have hmono : MonotoneOn q (Ioi 0) := monotoneOn_convex_quotient hconv x d
  have hbdd : BddBelow (q '' Ioi 0) :=
    ⟨φ x - φ (x - d), by rintro _ ⟨τ, hτ, rfl⟩; exact sub_le_convex_quotient hconv x d hτ⟩
  set L : ℝ := sInf (q '' Ioi 0)
  have htend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ eventually_nhdsWithin_of_forall fun τ hτ ↦
      ha.trans_le (csInf_le hbdd ⟨τ, hτ, rfl⟩), fun b hb ↦ ?_⟩
    have hne : (q '' Ioi 0).Nonempty := ⟨q 1, 1, zero_lt_one, rfl⟩
    obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
    exact (hmono hτ.1 hτ₀ hτ.2.le).trans_lt hlt
  rw [Tendsto.directionalDeriv_eq htend]
  exact htend

theorem directionalDeriv_le_quotient {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E)
    {τ : ℝ} (hτ : 0 < τ) :
    directionalDeriv φ x d ≤ (φ (x + τ • d) - φ x) / τ := by
  refine le_of_tendsto (tendsto_directionalDeriv_of_convexOn hconv x d) ?_
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  exact monotoneOn_convex_quotient hconv x d hs.1 hτ hs.2.le

theorem directionalDeriv_le_sub {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E) :
    directionalDeriv φ x d ≤ φ (x + d) - φ x := by
  simpa only [one_smul, div_one] using directionalDeriv_le_quotient hconv x d zero_lt_one

theorem directionalDeriv_zero {φ : E → ℝ} (x : E) : directionalDeriv φ x 0 = 0 := by
  have h : Tendsto (fun τ : ℝ ↦ (φ (x + τ • (0 : E)) - φ x) / τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simp only [smul_zero, add_zero, sub_self, zero_div]
    exact tendsto_const_nhds
  exact Tendsto.directionalDeriv_eq h

theorem directionalDeriv_smul_of_nonneg {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d : E)
    {c : ℝ} (hc : 0 ≤ c) :
    directionalDeriv φ x (c • d) = c * directionalDeriv φ x d := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [directionalDeriv_zero]
  have hcomp : Tendsto (fun τ : ℝ ↦ τ * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ ↦ mul_pos hτ hcpos⟩
    have h0 : Tendsto (fun τ : ℝ ↦ τ * c) (𝓝 (0 : ℝ)) (𝓝 (0 * c)) :=
      (continuous_mul_const c).continuousAt.tendsto
    simpa only [zero_mul] using h0.mono_left nhdsWithin_le_nhds
  have ht := ((tendsto_directionalDeriv_of_convexOn hconv x d).comp hcomp).const_mul c
  refine Tendsto.directionalDeriv_eq (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  simp only [Function.comp_def, smul_smul]
  field_simp [hcpos.ne', hτ.ne']

theorem directionalDeriv_add_le {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x d₁ d₂ : E) :
    directionalDeriv φ x (d₁ + d₂) ≤ directionalDeriv φ x d₁ + directionalDeriv φ x d₂ := by
  have h1 := tendsto_directionalDeriv_of_convexOn hconv x (d₁ + d₂)
  have h2 := (tendsto_directionalDeriv_of_convexOn hconv x d₁).add
    (tendsto_directionalDeriv_of_convexOn hconv x d₂)
  have hcomp : Tendsto (fun τ : ℝ ↦ 2 * τ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦
      mul_pos zero_lt_two hτ⟩
    have h0 : Tendsto (fun τ : ℝ ↦ (2 : ℝ) * τ) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)) :=
      (continuous_const_mul (2 : ℝ)).continuousAt.tendsto
    simpa only [mul_zero] using h0.mono_left nhdsWithin_le_nhds
  have h2' := h2.comp hcomp
  refine le_of_tendsto_of_tendsto h1 h2' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  simp only [Function.comp_def]
  have hcomb : x + τ • (d₁ + d₂) =
      ((1 / 2 : ℝ) • (x + (2 * τ) • d₁)) + ((1 / 2 : ℝ) • (x + (2 * τ) • d₂)) := by
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
    have hhalf : (1 / 2 : ℝ) * (2 * τ) = τ := by ring
    rw [hhalf]
    have hx : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
      rw [← add_smul]; norm_num
    calc x + (τ • d₁ + τ • d₂)
      _ = ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x) + (τ • d₁ + τ • d₂) := by rw [hx]
      _ = (1 / 2 : ℝ) • x + τ • d₁ + ((1 / 2 : ℝ) • x + τ • d₂) := by abel
  have hineq := hconv.2 (mem_univ (x + (2 * τ) • d₁)) (mem_univ (x + (2 * τ) • d₂))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  rw [← add_div, div_le_div_iff₀ hτ (by linarith)]
  nlinarith

theorem convexOn_directionalDeriv {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (x : E) :
    ConvexOn ℝ univ (directionalDeriv φ x) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul, ← directionalDeriv_smul_of_nonneg hconv x _ ha,
    ← directionalDeriv_smul_of_nonneg hconv x _ hb] using
    directionalDeriv_add_le hconv x (a • d₁) (b • d₂)

/-- Local Lipschitz bound and continuity of `directionalDeriv φ x` when `φ` is continuous convex. -/
theorem lipschitzWith_directionalDeriv {φ : E → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) (x : E) :
    ∃ K : ℝ≥0, LipschitzWith K (directionalDeriv φ x) := by
  obtain ⟨K, s, hs, hLip⟩ := locallyLipschitz_of_convexOn_continuous hconv hcont x
  refine ⟨K, LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_⟩
  rw [Real.dist_eq, abs_le]
  have hsub (a b : E) : directionalDeriv φ x a - directionalDeriv φ x b ≤ K * ‖a - b‖ := by
    have h1 : directionalDeriv φ x a ≤
        directionalDeriv φ x b + directionalDeriv φ x (a - b) := by
      simpa only [add_sub_cancel] using directionalDeriv_add_le hconv x b (a - b)
    have h2 : directionalDeriv φ x (a - b) ≤ K * ‖a - b‖ := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
      by_cases hab : a - b = 0
      · rw [hab, directionalDeriv_zero, norm_zero, mul_zero]
      · set τ := r / (2 * ‖a - b‖)
        have hτ : 0 < τ := div_pos hr (by positivity)
        have hmem1 : x ∈ s := mem_of_mem_nhds hs
        have hmem2 : x + τ • (a - b) ∈ s := hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hτ.le]
          dsimp only [τ]
          have : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr hab
          calc r / (2 * ‖a - b‖) * ‖a - b‖ = r / 2 := by field_simp [this]
            _ < r := half_lt_self hr)
        have hd := hLip.dist_le_mul (x + τ • (a - b)) hmem2 x hmem1
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ.le] at hd
        have hle := (le_abs_self _).trans hd
        have hq : (φ (x + τ • (a - b)) - φ x) / τ ≤ K * ‖a - b‖ := by
          rw [div_le_iff₀ hτ]; linarith
        exact (directionalDeriv_le_quotient hconv x (a - b) hτ).trans hq
    linarith
  exact ⟨by have := hsub d₂ d₁; rw [norm_sub_rev, ← dist_eq_norm] at this; linarith,
    by rw [dist_eq_norm]; exact hsub d₁ d₂⟩

/-- Hadamard directional differentiability of every continuous convex functional on a normed space
(following Bonnans–Shapiro). -/
theorem tendsto_hadamard_of_convexOn {φ : E → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) (x : E)
    {dSeq : ℕ → E} {d : E} {τSeq : ℕ → ℝ}
    (hd : Tendsto dSeq atTop (𝓝 d)) (hτ_pos : ∀ m, 0 < τSeq m)
    (hτ_zero : Tendsto τSeq atTop (𝓝 0)) :
    Tendsto (fun m ↦ (φ (x + τSeq m • dSeq m) - φ x) / τSeq m) atTop
      (𝓝 (directionalDeriv φ x d)) := by
  obtain ⟨K, s, hs, hLip⟩ := locallyLipschitz_of_convexOn_continuous hconv hcont x
  have hτ_nhds : Tendsto τSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ_zero, Eventually.of_forall hτ_pos⟩
  have hbase := (tendsto_directionalDeriv_of_convexOn hconv x d).comp hτ_nhds
  have h1 : Tendsto (fun m ↦ x + τSeq m • dSeq m) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hτ_zero.smul hd)
  have h2 : Tendsto (fun m ↦ x + τSeq m • d) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hτ_zero.smul (tendsto_const_nhds (x := d)))
  have herr : Tendsto (fun m ↦
      (φ (x + τSeq m • dSeq m) - φ (x + τSeq m • d)) / τSeq m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hd).const_mul (K : ℝ))
    filter_upwards [h1.eventually hs, h2.eventually hs] with m hm1 hm2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hτ_pos m), div_le_iff₀ (hτ_pos m)]
    have hle := hLip.dist_le_mul _ hm1 _ hm2
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hτ_pos m).le] at hle
    linarith
  simpa only [add_zero] using (hbase.add herr).congr fun m ↦ by
    dsimp only [Function.comp_def]; ring

/-- Hahn–Banach existence of a continuous linear subgradient attaining `directionalDeriv φ x d`
for any continuous convex functional `φ : E → ℝ`. -/
theorem exists_strongDual_subgrad_attaining_directionalDeriv {φ : E → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) (x d : E) :
    ∃ L : StrongDual ℝ E,
      (∀ y : E, φ x + L (y - x) ≤ φ y) ∧ L d = directionalDeriv φ x d := by
  let ψ : E → ℝ := directionalDeriv φ x
  have hψ_conv : ConvexOn ℝ univ ψ := convexOn_directionalDeriv hconv x
  obtain ⟨K, hK⟩ := lipschitzWith_directionalDeriv hconv hcont x
  have hψ_cont : Continuous ψ := hK.continuous
  let S : Set (E × ℝ) := {p | ψ p.1 < p.2}
  have hS_open : IsOpen S := isOpen_lt (hψ_cont.comp continuous_fst) continuous_snd
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change ψ (a • p₁.1 + b • p₂.1) < a * p₁.2 + b * p₂.2
    have hle := hψ_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    rw [smul_eq_mul, smul_eq_mul] at hle
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_add, one_mul] at hle ⊢
      exact hle.trans_lt hp₂
    · exact hle.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha')
        (mul_le_mul_of_nonneg_left hp₂.le hb))
  have hnot : (d, ψ d) ∉ S := lt_irrefl (ψ d)
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_open_point hS_conv hS_open hnot
  let ℓ : StrongDual ℝ E := Λ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := Λ (0, 1)
  have hΛ_eq (h : E) (r : ℝ) : Λ (h, r) = ℓ h + c * r := by
    have hsplit : (h, r) = ContinuousLinearMap.inl ℝ E ℝ h + r • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hc_neg : c < 0 := by
    have h1 := hΛ (d, ψ d + 1) (by change ψ d < ψ d + 1; linarith)
    rw [hΛ_eq, hΛ_eq] at h1
    linarith
  let L : StrongDual ℝ E := (-c)⁻¹ • ℓ
  have hL_le : ∀ h : E, L h - ψ h ≤ L d - ψ d := by
    intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : (h, ψ h + ε) ∈ S := by change ψ h < ψ h + ε; linarith
    have h1 := hΛ (h, ψ h + ε) hmem
    rw [hΛ_eq, hΛ_eq] at h1
    have hneg : 0 < -c := by linarith
    have h2 : ℓ h - (-c) * (ψ h + ε) < ℓ d - (-c) * ψ d := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hneg)
    have hL_apply (z : E) : L z = (-c)⁻¹ * ℓ z := rfl
    rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hneg.ne', one_mul,
      ← mul_assoc, inv_mul_cancel₀ hneg.ne', one_mul] at h3
    rw [hL_apply h, hL_apply d]
    linarith
  have h0 : 0 ≤ L d - ψ d := by
    have := hL_le 0
    have hψ0 : ψ 0 = 0 := directionalDeriv_zero x
    rw [map_zero, hψ0, sub_zero] at this
    exact this
  have h2d : L d - ψ d ≤ 0 := by
    have := hL_le ((2 : ℝ) • d)
    rw [map_smul, smul_eq_mul] at this
    have hψ2 : ψ ((2 : ℝ) • d) = 2 * ψ d :=
      directionalDeriv_smul_of_nonneg hconv x d (by norm_num)
    linarith
  have hLd : L d = ψ d := by linarith
  refine ⟨L, fun y ↦ ?_, hLd⟩
  have hsub : L (y - x) ≤ ψ (y - x) := by
    have := hL_le (y - x); linarith
  have hψle := directionalDeriv_le_sub hconv x (y - x)
  rw [add_sub_cancel] at hψle
  linarith

end ConvexCalculus

/-! ### Part 3: Risk-Measure Finiteness, Continuity, Hadamard Calculus & Control Duals -/

section RiskMeasureCalculus

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Under `RiskMeasureAssumptions` (`ass:sigma_1`), $\mathcal{R}$ is globally finite on
$L^1_\mu(\Theta, \mathbb{R})$. -/
theorem riskMeasure_lt_top {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) (W : Lp ℝ 1 μ) :
    R W < ⊤ := by
  rcases riskMeasureAssumptions_iff.mp hR with
    ⟨hbot, _, hconv, hmono, hconst, _, ⟨W₀, hW₀_int⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hW₀_int)
  have hW₀_intL1 : Integrable (W₀ : Θ → ℝ) μ := L1.integrable_coeFn W₀
  have hW_intL1 : Integrable (W : Θ → ℝ) μ := L1.integrable_coeFn W
  let Vfun (m : ℕ) (θ : Θ) : ℝ := max (W₀ θ) (-(m : ℝ))
  have hV_mem (m : ℕ) : MemLp (Vfun m) 1 μ := by
    rw [memLp_one_iff_integrable]
    exact hW₀_intL1.sup (integrable_const (-(m : ℝ)))
  have hV_tend : Tendsto (fun m ↦ ‖(hV_mem m).toLp (Vfun m) - W₀‖) atTop (𝓝 0) := by
    have hint : Tendsto (fun m ↦ ∫ θ, ‖Vfun m θ - W₀ θ‖ ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Θ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ ‖W₀ θ‖)
        (fun m ↦ ((hV_mem m).aestronglyMeasurable.sub hW₀_intL1.aestronglyMeasurable).norm)
        hW₀_intL1.norm (fun m ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦ ?_)
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        dsimp only [Vfun]
        rcases le_total (W₀ θ) (-(m : ℝ)) with hle | hle
        · rw [max_eq_right hle, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_left hle, sub_self, abs_zero]
          exact abs_nonneg _
      · obtain ⟨M, hM⟩ := exists_nat_gt (-W₀ θ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M] with m hm
        have hle : -(m : ℝ) ≤ W₀ θ := by
          have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
          linarith
        simp [Vfun, max_eq_left hle]
    refine hint.congr fun m ↦ ?_
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hV_mem m).toLp (Vfun m)) W₀,
      (hV_mem m).coeFn_toLp] with θ h1 h2
    rw [h1, Pi.sub_apply, h2]
  let Ufun (m : ℕ) (θ : Θ) : ℝ := 2 * max (W θ - (m : ℝ)) 0
  have hU_mem (m : ℕ) : MemLp (Ufun m) 1 μ := by
    rw [memLp_one_iff_integrable]
    exact ((hW_intL1.sub (integrable_const (m : ℝ))).sup (integrable_const 0)).const_mul 2
  have hU_tend : Tendsto (fun m ↦ ‖(hU_mem m).toLp (Ufun m)‖) atTop (𝓝 0) := by
    have hint : Tendsto (fun m ↦ ∫ θ, ‖Ufun m θ‖ ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Θ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ 2 * ‖W θ‖)
        (fun m ↦ (hU_mem m).aestronglyMeasurable.norm)
        (hW_intL1.norm.const_mul 2) (fun m ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦ ?_)
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        dsimp only [Ufun]
        have hnn : 0 ≤ 2 * max (W θ - (m : ℝ)) 0 := by positivity
        rw [abs_of_nonneg hnn]
        rcases le_total (W θ - (m : ℝ)) 0 with hle | hle
        · rw [max_eq_right hle, mul_zero]; positivity
        · rw [max_eq_left hle]
          have : W θ ≤ |W θ| := le_abs_self _
          linarith [Nat.cast_nonneg (α := ℝ) m]
      · obtain ⟨K, hK⟩ := exists_nat_gt (W θ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K] with m hm
        have hle : W θ - (m : ℝ) ≤ 0 := by
          have : (K : ℝ) ≤ m := Nat.cast_le.mpr hm
          linarith
        simp [Ufun, max_eq_right hle]
    refine hint.congr fun m ↦ ?_
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((hU_mem m).coeFn_toLp.mono fun θ h ↦ by
      change ‖Ufun m θ‖ = ‖((hU_mem m).toLp (Ufun m) : Θ → ℝ) θ‖
      rw [h])
  obtain ⟨M, hM⟩ := (hV_tend.eventually (gt_mem_nhds (half_pos hr))).exists
  obtain ⟨K, hK⟩ := (hU_tend.eventually (gt_mem_nhds (half_pos hr))).exists
  let V : Lp ℝ 1 μ := (hV_mem M).toLp (Vfun M) + (hU_mem K).toLp (Ufun K)
  have hV_ball : V ∈ Metric.ball W₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(hV_mem M).toLp (Vfun M) + (hU_mem K).toLp (Ufun K) - W₀‖
      _ = ‖((hV_mem M).toLp (Vfun M) - W₀) + (hU_mem K).toLp (Ufun K)‖ := by congr 1; abel
      _ ≤ ‖(hV_mem M).toLp (Vfun M) - W₀‖ + ‖(hU_mem K).toLp (Ufun K)‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add hM hK
      _ = r := add_halves r
  have hRV : R V < ⊤ := hball hV_ball
  let c : ℝ := 2 * (K : ℝ) + (M : ℝ)
  have hRc : R (constL1 μ c) < ⊤ := hconst c
  have hdom : (W : Θ → ℝ) ≤ᵐ[μ]
      (((1 / 2 : ℝ) • V + (1 - (1 / 2 : ℝ)) • constL1 μ c : Lp ℝ 1 μ) : Θ → ℝ) := by
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • V) ((1 - (1 / 2 : ℝ)) • constL1 μ c),
      Lp.coeFn_smul (1 / 2 : ℝ) V, Lp.coeFn_smul (1 - (1 / 2 : ℝ)) (constL1 μ c),
      Lp.coeFn_add ((hV_mem M).toLp (Vfun M)) ((hU_mem K).toLp (Ufun K)),
      (hV_mem M).coeFn_toLp, (hU_mem K).coeFn_toLp, coeFn_constL1 μ c] with
      θ h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4, Pi.add_apply,
      h5, h6, h7, Function.const_apply, smul_eq_mul, smul_eq_mul]
    have hVge : -(M : ℝ) ≤ Vfun M θ := le_max_right _ _
    have hUge : W θ - (K : ℝ) ≤ max (W θ - (K : ℝ)) 0 := le_max_left _ _
    dsimp only [Ufun, c]
    linarith
  have hstep1 : R W ≤ R ((1 / 2 : ℝ) • V + (1 - (1 / 2 : ℝ)) • constL1 μ c) := hmono _ _ hdom
  have hstep2 := hconv V (constL1 μ c) (1 / 2) (by constructor <;> norm_num)
  have hfin : (((1 / 2 : ℝ) : EReal) * R V +
      ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * R (constL1 μ c)) < ⊤ := by
    rw [← EReal.coe_toReal hRV.ne (hbot V), ← EReal.coe_toReal hRc.ne (hbot (constL1 μ c)),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  exact (hstep1.trans hstep2).trans_lt hfin

/-- Real-valued realization $\mathcal{R}_0(W) = \mathrm{toReal}(\mathcal{R}(W))$ of a globally
finite risk measure on $L^1_\mu(\Theta, \mathbb{R})$. -/
def riskReal {μ : Measure Θ} (R : Lp ℝ 1 μ → EReal) (W : Lp ℝ 1 μ) : ℝ :=
  (R W).toReal

theorem riskReal_def {μ : Measure Θ} (R : Lp ℝ 1 μ → EReal) (W : Lp ℝ 1 μ) :
    riskReal R W = (R W).toReal := by rfl

@[simp, grind =]
theorem riskReal_apply {μ : Measure Θ} (R : Lp ℝ 1 μ → EReal) (W : Lp ℝ 1 μ) :
    riskReal R W = (R W).toReal := by rfl

theorem coe_riskReal {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) (W : Lp ℝ 1 μ) :
    ((riskReal R W : ℝ) : EReal) = R W :=
  EReal.coe_toReal (riskMeasure_lt_top hR W).ne ((riskMeasureAssumptions_iff.mp hR).1 W)

theorem convexOn_riskReal {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) :
    ConvexOn ℝ univ (riskReal R) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  have hconv := (riskMeasureAssumptions_iff.mp hR).2.2.1
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hineq := hconv W₁ W₂ a ⟨ha, by linarith⟩
  rw [← coe_riskReal hR (a • W₁ + (1 - a) • W₂), ← coe_riskReal hR W₁,
    ← coe_riskReal hR W₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hineq
  simpa only [smul_eq_mul] using hineq

theorem lowerSemicontinuous_riskReal {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) :
    LowerSemicontinuous (riskReal R) := by
  have hlsc := (riskMeasureAssumptions_iff.mp hR).2.2.2.2.2.1
  intro W y hy
  have hlt : (y : EReal) < R W := by
    rw [← coe_riskReal hR W, EReal.coe_lt_coe_iff]; exact hy
  filter_upwards [hlsc W (y : EReal) hlt] with W' hW'
  rw [← coe_riskReal hR W'] at hW'
  exact EReal.coe_lt_coe_iff.mp hW'

/-- Continuity of $\mathcal{R}_0$ on $L^1_\mu(\Theta, \mathbb{R})$ via the Baire category theorem
and `ConvexOn.continuousOn_tfae`. -/
theorem continuous_riskReal {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) :
    Continuous (riskReal R) := by
  have _ : BaireSpace (Lp ℝ 1 μ) := BaireSpace.of_completelyPseudoMetrizable
  let C : ℕ → Set (Lp ℝ 1 μ) := fun n ↦ {W | riskReal R W ≤ (n : ℝ)}
  have hclosed : ∀ n, IsClosed (C n) := fun n ↦ by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro W hW
    have hgt : (n : ℝ) < riskReal R W := lt_of_not_ge hW
    filter_upwards [lowerSemicontinuous_riskReal hR W (n : ℝ) hgt] with W' hW'
    exact not_le_of_gt hW'
  have hunion : (⋃ n : ℕ, C n) = univ := by
    ext W; simp only [mem_iUnion, mem_univ, iff_true, C, mem_ofPred_eq]
    exact exists_nat_ge (riskReal R W)
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  obtain ⟨W₁, hW₁⟩ := hn
  have hbdd : (𝓝 W₁).IsBoundedUnder (· ≤ ·) (riskReal R) :=
    ⟨(n : ℝ), eventually_map.mpr (mem_interior_iff_mem_nhds.mp hW₁)⟩
  have hiff := ((convexOn_riskReal hR).continuousOn_tfae isOpen_univ univ_nonempty).out 4 2
  exact continuousOn_univ.mp (hiff.mp ⟨W₁, mem_univ W₁, hbdd⟩)

/-- Subgradient attainment and support-function formula for $\mathcal{R}_0'(W; H)$ over
$\partial \mathcal{R}(W) \subseteq L^\infty_\mu(\Theta, \mathbb{R})$ (`ass:sigma_1`). -/
theorem exists_mem_riskSubdifferential_attaining_directionalDeriv {μ : Measure Θ}
    [IsFiniteMeasure μ] {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    (W H : Lp ℝ 1 μ) :
    ∃ ϑ ∈ riskSubdifferential μ R W,
      ∫ θ, ϑ θ * H θ ∂μ = directionalDeriv (riskReal R) W H := by
  obtain ⟨L, hsub, hLd⟩ := exists_strongDual_subgrad_attaining_directionalDeriv
    (convexOn_riskReal hR) (continuous_riskReal hR) W H
  let ϑ : Lp ℝ ⊤ μ := (Lp.dualOneEquiv ℝ μ).symm L
  refine ⟨ϑ, ?_, ?_⟩
  · rw [mem_riskSubdifferential_iff]
    refine ⟨(riskMeasureAssumptions_iff.mp hR).1 W, (riskMeasure_lt_top hR W).ne, fun W' ↦ ?_⟩
    rw [Lp.integral_dualOneEquiv_symm_mul, ← coe_riskReal hR W, ← coe_riskReal hR W',
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hsub W'
  · rw [Lp.integral_dualOneEquiv_symm_mul, hLd]

theorem riskSubdifferential_nonempty {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) (W : Lp ℝ 1 μ) :
    (riskSubdifferential μ R W).Nonempty :=
  let ⟨ϑ, hϑ, _⟩ := exists_mem_riskSubdifferential_attaining_directionalDeriv hR W 0
  ⟨ϑ, hϑ⟩

theorem integral_le_directionalDeriv_riskReal {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {W H : Lp ℝ 1 μ} {ϑ : Lp ℝ ⊤ μ} (hϑ : ϑ ∈ riskSubdifferential μ R W) :
    ∫ θ, ϑ θ * H θ ∂μ ≤ directionalDeriv (riskReal R) W H := by
  have hsub := (mem_riskSubdifferential_iff.mp hϑ).2.2
  refine ge_of_tendsto (tendsto_directionalDeriv_of_convexOn (convexOn_riskReal hR) W H) ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hineq := hsub (W + τ • H)
  rw [add_sub_cancel_left, ← coe_riskReal hR W, ← coe_riskReal hR (W + τ • H),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  have hsmul : ∫ θ, ϑ θ * ((τ • H : Lp ℝ 1 μ) : Θ → ℝ) θ ∂μ = τ * ∫ θ, ϑ θ * H θ ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul τ H] with θ hθ
    rw [hθ, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul] at hineq
  rw [le_div_iff₀ hτ]
  linarith

/-- Support-function identity
$\mathcal{R}_0'(W; H) = \sup_{\vartheta \in \partial \mathcal{R}(W)}
\int_\Theta \vartheta(\theta) H(\theta)\,d\mu(\theta)$. -/
theorem directionalDeriv_riskReal_eq_sSup {μ : Measure Θ} [IsFiniteMeasure μ]
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R) (W H : Lp ℝ 1 μ) :
    directionalDeriv (riskReal R) W H =
      sSup ((fun ϑ : Lp ℝ ⊤ μ ↦ ∫ θ, ϑ θ * H θ ∂μ) '' riskSubdifferential μ R W) := by
  obtain ⟨ϑ₀, hϑ₀, hval⟩ := exists_mem_riskSubdifferential_attaining_directionalDeriv hR W H
  refine le_antisymm ?_ ?_
  · rw [← hval]
    refine le_csSup ?_ ⟨ϑ₀, hϑ₀, rfl⟩
    exact ⟨directionalDeriv (riskReal R) W H,
      by rintro _ ⟨ϑ, hϑ, rfl⟩; exact integral_le_directionalDeriv_riskReal hR hϑ⟩
  · refine csSup_le ⟨_, ⟨ϑ₀, hϑ₀, rfl⟩⟩ ?_
    rintro _ ⟨ϑ, hϑ, rfl⟩
    exact integral_le_directionalDeriv_riskReal hR hϑ

end RiskMeasureCalculus

/-! ### Part 4: Coordinatewise Control Dual Representation ($L^{q'} \twoheadrightarrow (L^q)^*$) -/

section ControlDualRepresentation

private lemma lp_coeFn_finset_sum {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} (s : Finset ι) (f : ι → Lp E p μ) :
    ∀ᵐ x ∂μ, ((∑ i ∈ s, f i : Lp E p μ) : α → E) x = ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    filter_upwards [ih, Lp.coeFn_add (f a) (∑ i ∈ s, f i)] with x hx hadd
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hx, Finset.sum_insert ha]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Continuous linear embedding of the $i$-th scalar component
$L^q([0, T], \mathbb{R}) \to L^q([0, T], \mathbb{R}^k)$. -/
def coordToControlCLM {k : ℕ} (T q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (i : Fin k) :
    Lp ℝ (ENNReal.ofReal q) (timeMeasure T) →L[ℝ] ControlLp T k q :=
  ContinuousLinearMap.compLpL (ENNReal.ofReal q) (timeMeasure T)
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ)
         map_add' := fun r s ↦ add_smul r s _
         map_smul' := fun c r ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] } :
        ℝ →ₗ[ℝ] ControlVec k))

theorem coeFn_coordToControlCLM {k : ℕ} (T q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (i : Fin k) (g : Lp ℝ (ENNReal.ofReal q) (timeMeasure T)) :
    (coordToControlCLM T q i g : ℝ → ControlVec k) =ᵐ[timeMeasure T]
      fun t ↦ g t • EuclideanSpace.single i (1 : ℝ) :=
  ContinuousLinearMap.coeFn_compLpL _ g

/-- Coordinate projection $L^q([0, T], \mathbb{R}^k) \to L^q([0, T], \mathbb{R})$. -/
def controlToCoordCLM {k : ℕ} (T q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (i : Fin k) :
    ControlLp T k q →L[ℝ] Lp ℝ (ENNReal.ofReal q) (timeMeasure T) :=
  ContinuousLinearMap.compLpL (ENNReal.ofReal q) (timeMeasure T)
    (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem coeFn_controlToCoordCLM {k : ℕ} (T q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (i : Fin k) (u : ControlLp T k q) :
    (controlToCoordCLM T q i u : ℝ → ℝ) =ᵐ[timeMeasure T] fun t ↦ u t i :=
  ContinuousLinearMap.coeFn_compLpL _ u

theorem sum_coordToControlCLM_controlToCoordCLM {k : ℕ} (T q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : ControlLp T k q) :
    ∑ i : Fin k, coordToControlCLM T q i (controlToCoordCLM T q i u) = u := by
  refine Lp.ext_iff.mpr ?_
  have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin k))
    (fun i ↦ coordToControlCLM T q i (controlToCoordCLM T q i u))
  have hcoords : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin k,
      (coordToControlCLM T q i (controlToCoordCLM T q i u) : ℝ → ControlVec k) t =
      u t i • EuclideanSpace.single i (1 : ℝ) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [coeFn_coordToControlCLM T q i (controlToCoordCLM T q i u),
      coeFn_controlToCoordCLM T q i u] with t h1 h2
    rw [h1, h2]
  filter_upwards [hsum, hcoords] with t ht hc
  rw [ht]
  ext j
  simp [hc, Pi.single_apply]

/-- Riesz representation of any continuous linear functional $L \in (L^q([0, T], \mathbb{R}^k))^*$
as an element of $L^{q'}([0, T], \mathbb{R}^k)$ (`1 < q < ∞`). -/
def strongDualToControlDual {k : ℕ} (T : ℝ) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))]
    (L : StrongDual ℝ (ControlLp T k q)) : ControlDualLp T k q :=
  have _ := (holderConjugate_ofReal_conjugateExp hq).symm
  have hq1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
  ∑ i : Fin k, coordToControlCLM T (conjugateExp q) i
    ((Lp.dualEquiv ℝ (timeMeasure T) (ENNReal.ofReal (conjugateExp q)) (ENNReal.ofReal q)
      hq1 ENNReal.ofReal_ne_top).symm (L.comp (coordToControlCLM T q i)))

theorem integral_inner_strongDualToControlDual {k : ℕ} {T q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))]
    (L : StrongDual ℝ (ControlLp T k q)) (u : ControlLp T k q) :
    ∫ t, ⟪u t, strongDualToControlDual T hq L t⟫_ℝ ∂timeMeasure T = L u := by
  have _ := holderConjugate_ofReal_conjugateExp hq
  have _ := (holderConjugate_ofReal_conjugateExp hq).symm
  have hq1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
  let η : Fin k → Lp ℝ (ENNReal.ofReal (conjugateExp q)) (timeMeasure T) := fun i ↦
    (Lp.dualEquiv ℝ (timeMeasure T) (ENNReal.ofReal (conjugateExp q)) (ENNReal.ofReal q)
      hq1 ENNReal.ofReal_ne_top).symm (L.comp (coordToControlCLM T q i))
  have hη_eq : strongDualToControlDual T hq L =
      ∑ i : Fin k, coordToControlCLM T (conjugateExp q) i (η i) := rfl
  have hae_inner : ∀ᵐ t ∂timeMeasure T,
      ⟪u t, strongDualToControlDual T hq L t⟫_ℝ =
        ∑ i : Fin k, η i t * (controlToCoordCLM T q i u) t := by
    have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin k))
      (fun i ↦ coordToControlCLM T (conjugateExp q) i (η i))
    have hc1 : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin k,
        (coordToControlCLM T (conjugateExp q) i (η i) : ℝ → ControlVec k) t =
        η i t • EuclideanSpace.single i (1 : ℝ) :=
      ae_all_iff.mpr fun i ↦ coeFn_coordToControlCLM T (conjugateExp q) i (η i)
    have hc2 : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin k,
        (controlToCoordCLM T q i u : ℝ → ℝ) t = u t i :=
      ae_all_iff.mpr fun i ↦ coeFn_controlToCoordCLM T q i u
    filter_upwards [hsum, hc1, hc2] with t hst h1 h2
    rw [hη_eq, hst, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1 i, h2 i, inner_smul_right, PiLp.inner_apply]
    simp
  have hint_i (i : Fin k) :
      Integrable (fun t ↦ η i t * (controlToCoordCLM T q i u) t) (timeMeasure T) :=
    (Lp.memLp (η i)).integrable_mul (Lp.memLp (controlToCoordCLM T q i u))
  rw [integral_congr_ae hae_inner, integral_finset_sum_real _ _ fun i _ ↦ hint_i i]
  have hterm (i : Fin k) :
      ∫ t, η i t * (controlToCoordCLM T q i u) t ∂timeMeasure T =
        L (coordToControlCLM T q i (controlToCoordCLM T q i u)) :=
    Lp.integral_dualEquiv_symm_mul hq1 ENNReal.ofReal_ne_top
      (L.comp (coordToControlCLM T q i)) (controlToCoordCLM T q i u)
  simp_rw [hterm, ← map_sum, sum_coordToControlCLM_controlToCoordCLM]

end ControlDualRepresentation

/-! ### Part 5: Primal First-Order Optimality Conditions (Theorem 6.1, `thm:pfoop`) -/

section PrimalOptimality

variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}

/-- **Primal First-Order Optimality Conditions** (`thm:pfoop`, `eq:primal-opt`,
`main.tex:1161-1169`): for any admissible set $\mathcal{U} \subseteq L^q([0, T], \mathbb{R}^k)$
(not necessarily convex) and any local or global minimizer $u^\star \in \mathcal{U}$ of
$\mathcal{I}(u) = \mathcal{R}(\mathcal{J}_u) + \alpha \rho(u)$,
$$\sup_{\vartheta \in \partial \mathcal{R}(\mathcal{J}_{u^\star})}
  \mathbb{E}_\mu[\vartheta \, D_u \mathcal{J}_{u^\star}[\delta u]]
  + \alpha \rho'(u^\star; \delta u) \ge 0
  \qquad \forall \delta u \in T_{\mathcal{U}}(u^\star).$$ -/
theorem primal_first_order_optimality {T q α : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {U : Set (ControlLp T k q)} {uStar : ControlLp T k q} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u)
    {δu : ControlLp T k q} (hδu : δu ∈ posTangentConeAt U uStar) :
    0 ≤ sSup ((fun ϑ : Lp ℝ ⊤ μ ↦
        ∫ θ, ϑ θ *
          trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
            F hF hFs hx₀ a uStar δu θ ∂μ) ''
        riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar)) +
      α * directionalDeriv (runningCost T q f) uStar δu := by
  set J := fun w : ControlLp T k q ↦ trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a w
  set DJ := trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
    F hF hFs hx₀ a uStar
  rw [← directionalDeriv_riskReal_eq_sSup hR (J uStar) (DJ δu)]
  obtain ⟨dSeq, τSeq, hd_tend, hτ_pos, hτ_zero, hmem⟩ :=
    (mem_posTangentConeAt_iff_seq huStar).mp hδu
  let HSeq : ℕ → Lp ℝ 1 μ := fun m ↦ (τSeq m)⁻¹ • (J (uStar + τSeq m • dSeq m) - J uStar)
  have hH_tend : Tendsto HSeq atTop (𝓝 (DJ δu)) := by
    have hfd := hasFDerivAt_trackingTerm (ν := ν) hT.le hq hF hFs hx₀ ha uStar
    have hrem := hfd.isLittleO
    have hstep : Tendsto (fun m ↦ τSeq m • dSeq m) atTop (𝓝 (0 : ControlLp T k q)) := by
      simpa using hτ_zero.smul hd_tend
    have hlittle : Tendsto (fun m ↦
        (τSeq m)⁻¹ • (J (uStar + τSeq m • dSeq m) - J uStar - DJ (τSeq m • dSeq m)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd_bdd : ∃ M > 0, ∀ᶠ m in atTop, ‖dSeq m‖ ≤ M := by
        refine ⟨‖δu‖ + 1, by positivity, ?_⟩
        filter_upwards [hd_tend.norm.eventually (gt_mem_nhds (lt_add_one ‖δu‖))] with m hm
        exact hm.le
      obtain ⟨M, hM, hdM⟩ := hd_bdd
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hbound := hrem.bound (div_pos (half_pos hε) hM)
      have hstep' : Tendsto (fun m ↦ uStar + τSeq m • dSeq m) atTop (𝓝 uStar) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := uStar)).add hstep
      have hev := hstep'.eventually hbound
      filter_upwards [hev, hdM] with m hm hmM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hτ_pos m).le)]
      have hle : ‖J (uStar + τSeq m • dSeq m) - J uStar - DJ (τSeq m • dSeq m)‖ ≤
          ((ε / 2) / M) * ‖τSeq m • dSeq m‖ := by
        simpa only [add_sub_cancel_left] using hm
      rw [norm_smul, Real.norm_of_nonneg (hτ_pos m).le] at hle
      have h1 : (τSeq m)⁻¹ * ‖J (uStar + τSeq m • dSeq m) - J uStar - DJ (τSeq m • dSeq m)‖ ≤
          ((ε / 2) / M) * ‖dSeq m‖ := by
        calc (τSeq m)⁻¹ * ‖J (uStar + τSeq m • dSeq m) - J uStar - DJ (τSeq m • dSeq m)‖
          _ ≤ (τSeq m)⁻¹ * (((ε / 2) / M) * (τSeq m * ‖dSeq m‖)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hτ_pos m).le)
          _ = ((ε / 2) / M) * ‖dSeq m‖ := by field_simp [(hτ_pos m).ne']
      calc (τSeq m)⁻¹ * ‖J (uStar + τSeq m • dSeq m) - J uStar - DJ (τSeq m • dSeq m)‖
        _ ≤ ((ε / 2) / M) * ‖dSeq m‖ := h1
        _ ≤ ((ε / 2) / M) * M := mul_le_mul_of_nonneg_left hmM (div_nonneg (half_pos hε).le hM.le)
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM.ne'
        _ < ε := half_lt_self hε
    have hlin : Tendsto (fun m ↦ DJ (dSeq m)) atTop (𝓝 (DJ δu)) :=
      (DJ.continuous.tendsto δu).comp hd_tend
    simpa only [zero_add] using (hlittle.add hlin).congr fun m ↦ by
      dsimp only [HSeq]
      rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (hτ_pos m).ne', one_smul, sub_add_cancel]
  have hR_had : Tendsto
      (fun m ↦ (riskReal R (J (uStar + τSeq m • dSeq m)) - riskReal R (J uStar)) / τSeq m)
      atTop (𝓝 (directionalDeriv (riskReal R) (J uStar) (DJ δu))) := by
    have h1 := tendsto_hadamard_of_convexOn (convexOn_riskReal hR) (continuous_riskReal hR)
      (J uStar) hH_tend hτ_pos hτ_zero
    refine h1.congr fun m ↦ ?_
    congr 2
    dsimp only [HSeq]
    rw [smul_smul, mul_inv_cancel₀ (hτ_pos m).ne', one_smul, add_sub_cancel]
  have hρ_had : Tendsto
      (fun m ↦ α * ((runningCost T q f (uStar + τSeq m • dSeq m) -
        runningCost T q f uStar) / τSeq m))
      atTop (𝓝 (α * directionalDeriv (runningCost T q f) uStar δu)) :=
    (tendsto_hadamard_of_convexOn (convexOn_runningCost hf) (continuous_runningCost hf)
      uStar hd_tend hτ_pos hτ_zero).const_mul α
  have hsum := hR_had.add hρ_had
  refine ge_of_tendsto hsum (Eventually.of_forall fun m ↦ ?_)
  have hle := hmin (uStar + τSeq m • dSeq m) (hmem m)
  simp only [ensembleObjective_apply] at hle
  rw [← coe_riskReal hR (J uStar), ← coe_riskReal hR (J (uStar + τSeq m • dSeq m)),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hnum : 0 ≤ (riskReal R (J (uStar + τSeq m • dSeq m)) - riskReal R (J uStar)) +
      α * (runningCost T q f (uStar + τSeq m • dSeq m) - runningCost T q f uStar) := by linarith
  have hdiv : 0 ≤ ((riskReal R (J (uStar + τSeq m • dSeq m)) - riskReal R (J uStar)) +
      α * (runningCost T q f (uStar + τSeq m • dSeq m) - runningCost T q f uStar)) / τSeq m :=
    div_nonneg hnum (hτ_pos m).le
  linarith [show ((riskReal R (J (uStar + τSeq m • dSeq m)) - riskReal R (J uStar)) +
      α * (runningCost T q f (uStar + τSeq m • dSeq m) - runningCost T q f uStar)) / τSeq m =
      (riskReal R (J (uStar + τSeq m • dSeq m)) - riskReal R (J uStar)) / τSeq m +
      α * ((runningCost T q f (uStar + τSeq m • dSeq m) -
        runningCost T q f uStar) / τSeq m) by ring]

end PrimalOptimality

end Papers.arxiv_2605_02791

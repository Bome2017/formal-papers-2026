module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import Papers.arxiv_2605_29194.StructuredTransitions

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2605_29194.EmpiricalW2Rate
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Verified Source Discrepancy Counterexamples (`arXiv:2605.29194v1`)

Compiling mathematical disproofs and counterexamples for the two verified source discrepancies in
`main.tex` (`arXiv:2605.29194v1`):

1. **All-realizations `(A1)+(A3)` collapse for `M ≥ 2` (`main.tex:265–272, 674–691`)**:
   Requiring `∀ ω, LipschitzWith L_F (F ω)` and `∀ ω, InterpolatesStep (F ω)` across all
   realizations under i.i.d. sampling with `M ≥ 2` collapses `π` to a deterministic graph
   (`dist p.2 q.2 ≤ L_F * dist p.1 q.1` on `π.support`), making `(A1)+(A3)` uninhabitable for
   every genuinely stochastic one-to-many transition law `π` (`ν` arbitrary).
2. **Corollary 3.2 and SDE prefactor discrepancy (`main.tex:277–284, 692–699, 751–778`)**:
   Substituting `W₂(F_# η̃_t, F_# η̂_t)² ≤ 2(1 + dt² L_R²) W₂(η̃_t, η̂_t)²` (or `3(1 + ...)` for
   the SDE form) into `\label{eq:appdx:triangle}` yields `24 max(C_in, C_out)` (and `32 max` for
   the SDE) under the paper's triangle bounds `main.tex:733, 738` — or `12 max(C_in, C_out)` under
   Hilbert-space gluing (and strictly `> 8` even after optimizing Young's inequality since
   `(2 + √2)² > 8`) — rather than the claimed constant `C = 8 max(C_in, C_out)`.

## Main declarations

* `Papers.arxiv_2605_29194.stochastic_collapse_of_uniform_interpolant`,
  `Papers.arxiv_2605_29194.not_exists_uniform_interpolant_of_stochastic_support`,
  `Papers.arxiv_2605_29194.counterexample_a1_a3_stochastic_uninhabitable`: Erratum 1 disproof
  and explicit `(A1)+(A2)+(A4)`-inhabiting stochastic counterexample in `ℝ² × ℝ³` (`M = 2`).
* `Papers.arxiv_2605_29194.cor32_paper_intermediate_gt_eight`,
  `Papers.arxiv_2605_29194.cor32_glued_optimal_young_gt_eight`,
  `Papers.arxiv_2605_29194.sde_three_term_intermediate_gt_eight`: Erratum 2 sharp constant
  discrepancy proofs.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 265–284, 674–699, and 723–778.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_29194

private lemma measure_pos_of_isOpen_of_mem_support {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} {x : α} (hx : x ∈ μ.support) {U : Set α}
    (hU : IsOpen U) (hxU : x ∈ U) : 0 < μ U := by
  have hev : ∀ᶠ u in (𝓝 x).smallSets, u ⊆ U :=
    Filter.eventually_smallSets.mpr ⟨U, hU.mem_nhds hxU, fun _ hu ↦ hu⟩
  rcases ((Measure.mem_support_iff.mp hx).and_eventually hev).exists with ⟨u, hu_pos, hu_sub⟩
  exact hu_pos.trans_le (measure_mono hu_sub)

/-! ### Erratum 1: `(A1)+(A3)` collapse for `M ≥ 2` and stochastic counterexample -/

/-- Deterministic collapse under i.i.d. training sampling with `M ≥ 2` and all-realizations
Lipschitz interpolation: if for every realization `ω` there exists an `L_F`-Lipschitz map `F ω`
interpolating the training batch, then every `p, q ∈ π.support` must satisfy
`dist p.2 q.2 ≤ L_F * dist p.1 q.1`, forcing `π` onto a deterministic Lipschitz graph regardless
of the label distribution `ν`. -/
theorem stochastic_collapse_of_uniform_interpolant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n d : ℕ} (hM : 2 ≤ M)
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    {F : Ω → LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_lip : ∀ ω, LipschitzWith L_F (F ω))
    (hF_int : ∀ ω, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ hatXi i ω))
    {p q : StateSpace n × StateSpace n} (hp : p ∈ π.support) (hq : q ∈ π.support) :
    dist p.2 q.2 ≤ (L_F : ℝ) * dist p.1 q.1 := by
  have hsupp_ne : ν.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : ν Set.univ = 0 := by
      rw [← Set.compl_empty, ← hemp]
      exact Measure.measure_compl_support
    simp at h0
  obtain ⟨ξ₀, hξ₀⟩ := hsupp_ne
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hP01 : HasLaw (fun ω ↦ ((hatXCurr i₀ ω, hatXNext i₀ ω), (hatXCurr i₁ ω, hatXNext i₁ ω)))
      (π.prod π) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hHatPair_law i₀) (hHatPair_law i₁)).mp
      (hHatPair_indep.indepFun hi01)
  have hX01 : HasLaw (fun ω ↦ (hatXi i₀ ω, hatXi i₁ ω)) (ν.prod ν) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hHatXi_law i₀) (hHatXi_law i₁)).mp
      (hHatXi_indep.indepFun hi01)
  have hInd01 : IndepFun
      (fun ω ↦ ((hatXCurr i₀ ω, hatXNext i₀ ω), (hatXCurr i₁ ω, hatXNext i₁ ω)))
      (fun ω ↦ (hatXi i₀ ω, hatXi i₁ ω)) P :=
    hTrain_indep.comp ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁))
      ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁))
  let Z : Ω → ((StateSpace n × StateSpace n) × (StateSpace n × StateSpace n)) ×
      (LabelSpace d × LabelSpace d) :=
    fun ω ↦ (((hatXCurr i₀ ω, hatXNext i₀ ω), (hatXCurr i₁ ω, hatXNext i₁ ω)),
      (hatXi i₀ ω, hatXi i₁ ω))
  have hZ_law : HasLaw Z ((π.prod π).prod (ν.prod ν)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hP01 hX01).mp hInd01
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := ε / (4 * (L_F : ℝ) + 4)
  have hr_pos : 0 < r := div_pos hε (by positivity)
  let U_p : Set (StateSpace n × StateSpace n) :=
    Metric.ball p.1 r ×ˢ Metric.ball p.2 r
  let U_q : Set (StateSpace n × StateSpace n) :=
    Metric.ball q.1 r ×ˢ Metric.ball q.2 r
  let V : Set (LabelSpace d) := Metric.ball ξ₀ r
  have hUp_open : IsOpen U_p := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hUq_open : IsOpen U_q := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hUp_pos : 0 < π U_p :=
    measure_pos_of_isOpen_of_mem_support hp hUp_open ⟨Metric.mem_ball_self hr_pos,
      Metric.mem_ball_self hr_pos⟩
  have hUq_pos : 0 < π U_q :=
    measure_pos_of_isOpen_of_mem_support hq hUq_open ⟨Metric.mem_ball_self hr_pos,
      Metric.mem_ball_self hr_pos⟩
  have hV_pos : 0 < ν V :=
    measure_pos_of_isOpen_of_mem_support hξ₀ hV_open (Metric.mem_ball_self hr_pos)
  let S := (U_p ×ˢ U_q) ×ˢ (V ×ˢ V)
  have hS_meas : MeasurableSet S :=
    ((hUp_open.measurableSet.prod hUq_open.measurableSet).prod
      (hV_open.measurableSet.prod hV_open.measurableSet))
  have hS_pos : 0 < ((π.prod π).prod (ν.prod ν)) S := by
    dsimp [S]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (ENNReal.mul_pos hUp_pos.ne' hUq_pos.ne').ne'
      (ENNReal.mul_pos hV_pos.ne' hV_pos.ne').ne'
  have hPre_pos : 0 < P (Z ⁻¹' S) := by
    rw [← Measure.map_apply_of_aemeasurable hZ_law.aemeasurable hS_meas, hZ_law.map_eq]
    exact hS_pos
  have hPre_ne : (Z ⁻¹' S).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by simp [hemp] at hPre_pos
  obtain ⟨ω, hω⟩ := hPre_ne
  rcases hω with ⟨⟨⟨hx0, hy0⟩, ⟨hx1, hy1⟩⟩, ⟨hxi0, hxi1⟩⟩
  dsimp only [Z] at hx0 hy0 hx1 hy1 hxi0 hxi1
  rw [Metric.mem_ball] at hx0 hy0 hx1 hy1 hxi0 hxi1
  have hint0 : F ω (mkLifted (hatXCurr i₀ ω) (hatXi i₀ ω)) = hatXNext i₀ ω :=
    (interpolatesStep_iff.mp (hF_int ω)) i₀
  have hint1 : F ω (mkLifted (hatXCurr i₁ ω) (hatXi i₁ ω)) = hatXNext i₁ ω :=
    (interpolatesStep_iff.mp (hF_int ω)) i₁
  have hlip := (hF_lip ω).dist_le_mul (mkLifted (hatXCurr i₀ ω) (hatXi i₀ ω))
    (mkLifted (hatXCurr i₁ ω) (hatXi i₁ ω))
  rw [hint0, hint1, dist_mkLifted] at hlip
  have hsqrt_le : √(‖hatXCurr i₀ ω - hatXCurr i₁ ω‖ ^ 2 + ‖hatXi i₀ ω - hatXi i₁ ω‖ ^ 2) ≤
      dist (hatXCurr i₀ ω) (hatXCurr i₁ ω) + dist (hatXi i₀ ω) (hatXi i₁ ω) := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [dist_nonneg (x := hatXCurr i₀ ω) (y := hatXCurr i₁ ω),
      dist_nonneg (x := hatXi i₀ ω) (y := hatXi i₁ ω)]
  have hdx : dist (hatXCurr i₀ ω) (hatXCurr i₁ ω) ≤ dist p.1 q.1 + 2 * r := by
    have h1 := dist_triangle (hatXCurr i₀ ω) p.1 (hatXCurr i₁ ω)
    have h2 := dist_triangle p.1 q.1 (hatXCurr i₁ ω)
    rw [dist_comm (hatXCurr i₁ ω) q.1] at hx1
    linarith
  have hdxi : dist (hatXi i₀ ω) (hatXi i₁ ω) ≤ 2 * r := by
    have h1 := dist_triangle (hatXi i₀ ω) ξ₀ (hatXi i₁ ω)
    rw [dist_comm ξ₀ (hatXi i₁ ω)] at h1
    linarith
  have hdy : dist p.2 q.2 ≤ dist (hatXNext i₀ ω) (hatXNext i₁ ω) + 2 * r := by
    have h1 := dist_triangle p.2 (hatXNext i₀ ω) q.2
    have h2 := dist_triangle (hatXNext i₀ ω) (hatXNext i₁ ω) q.2
    rw [dist_comm p.2 (hatXNext i₀ ω)] at h1
    linarith
  have hmul : (4 * (L_F : ℝ) + 2) * r ≤ ε := by
    dsimp [r]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [L_F.coe_nonneg]
  have hlip' : dist (hatXNext i₀ ω) (hatXNext i₁ ω) ≤
      (L_F : ℝ) * (dist (hatXCurr i₀ ω) (hatXCurr i₁ ω) + dist (hatXi i₀ ω) (hatXi i₁ ω)) :=
    hlip.trans (mul_le_mul_of_nonneg_left hsqrt_le L_F.coe_nonneg)
  have hdx_comb : (L_F : ℝ) *
      (dist (hatXCurr i₀ ω) (hatXCurr i₁ ω) + dist (hatXi i₀ ω) (hatXi i₁ ω)) ≤
      (L_F : ℝ) * (dist p.1 q.1 + 4 * r) := by
    refine mul_le_mul_of_nonneg_left ?_ L_F.coe_nonneg
    linarith
  linarith

/-- Any transition law `π` having genuine one-to-many stochasticity (`y₁ ≠ y₂` at a common
state `x` in `π.support`) cannot satisfy `(A1)+(A3)` uniformly across all realizations when
`M ≥ 2`. -/
theorem not_exists_uniform_interpolant_of_stochastic_support {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n d : ℕ} (hM : 2 ≤ M)
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    {x y₁ y₂ : StateSpace n} (hne : y₁ ≠ y₂)
    (hp₁ : (x, y₁) ∈ π.support) (hp₂ : (x, y₂) ∈ π.support) :
    ¬ ∃ (F : Ω → LiftedSpace n d → StateSpace n) (L_F : ℝ≥0),
        (∀ ω, LipschitzWith L_F (F ω)) ∧
        (∀ ω, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
          (fun i ↦ hatXi i ω)) := by
  rintro ⟨F, L_F, hF_lip, hF_int⟩
  have hle := stochastic_collapse_of_uniform_interpolant hM hHatPair_law hHatPair_indep
    hHatXi_law hHatXi_indep hTrain_indep hF_lip hF_int hp₁ hp₂
  simp only [dist_self, mul_zero] at hle
  exact hne (dist_le_zero.mp hle)

/-- **Concrete uninhabitable `(A1)+(A3)` counterexample on a genuinely stochastic system**:
in `ℝ² × ℝ³` (`M = 2`, `M̃ = 1`, `ν = stdGaussian (LabelSpace 3)`,
`π = (1/2) δ_{(0,0)} + (1/2) δ_{(0, e₀)} = transitionCoupling (δ_0) κ`), every standing assumption
`(A1)`, `(A2)`, and `(A4)` holds, the conditional kernel `κ 0` is strictly non-Dirac (`(0, 0)`
and `(0, e₀)` both lie in `π.support`), yet uniform `(A3)` across all realizations is false. -/
theorem counterexample_a1_a3_stochastic_uninhabitable :
    let e₀ : StateSpace 2 := EuclideanSpace.single 0 1
    let ρ₀ : Measure (StateSpace 2) := Measure.dirac 0
    let outLaw : Measure (StateSpace 2) :=
      discreteMeasure (fun b : Bool ↦ if b then (0 : StateSpace 2) else e₀) (fun _ ↦ 1 / 2)
    let κ : Kernel (StateSpace 2) (StateSpace 2) := Kernel.const (StateSpace 2) outLaw
    let π : Measure (StateSpace 2 × StateSpace 2) := transitionCoupling ρ₀ κ
    let ν : Measure (LabelSpace 3) := ProbabilityTheory.stdGaussian (LabelSpace 3)
    let Ω := (Fin 2 → StateSpace 2 × StateSpace 2) × (Fin 2 → LabelSpace 3) ×
      (Fin 1 → StateSpace 2 × StateSpace 2) × (Fin 1 → LabelSpace 3)
    let P : Measure Ω :=
      (Measure.pi fun _ : Fin 2 ↦ π).prod
        ((Measure.pi fun _ : Fin 2 ↦ ν).prod
          ((Measure.pi fun _ : Fin 1 ↦ π).prod (Measure.pi fun _ : Fin 1 ↦ ν)))
    let hatXCurr : Fin 2 → Ω → StateSpace 2 := fun i ω ↦ (ω.1 i).1
    let hatXNext : Fin 2 → Ω → StateSpace 2 := fun i ω ↦ (ω.1 i).2
    let hatXi : Fin 2 → Ω → LabelSpace 3 := fun i ω ↦ ω.2.1 i
    IsProbabilityMeasure π ∧
    IsProbabilityMeasure ν ∧
    IsProbabilityMeasure P ∧
    TauCeti.HasFiniteMoment 2 (π.map Prod.fst) ∧
    TauCeti.HasFiniteMoment 2 (π.map Prod.snd) ∧
    TauCeti.HasFiniteMoment 2 ν ∧
    (∃ cIn αIn, HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn) ∧
    (∃ cOut αOut, HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut) ∧
    ((0 : StateSpace 2) ≠ e₀) ∧
    (∀ y, κ 0 ≠ Measure.dirac y) ∧
    (((0 : StateSpace 2), (0 : StateSpace 2)) ∈ π.support) ∧
    (((0 : StateSpace 2), e₀) ∈ π.support) ∧
    (∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P) ∧
    iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P ∧
    (∀ i, HasLaw (hatXi i) ν P) ∧
    iIndepFun hatXi P ∧
    IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P ∧
    ¬ ∃ (F : Ω → LiftedSpace 2 3 → StateSpace 2) (L_F : ℝ≥0),
        (∀ ω, LipschitzWith L_F (F ω)) ∧
        (∀ ω, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
          (fun i ↦ hatXi i ω)) := by
  intro e₀ ρ₀ outLaw κ π ν Ω P hatXCurr hatXNext hatXi
  have hw_nn : ∀ _ : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ ↦ by norm_num
  have hw_sum : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by simp
  have _ : IsProbabilityMeasure outLaw := isProbabilityMeasure_discreteMeasure hw_nn hw_sum
  have hπ_eq : π = discreteMeasure (fun b : Bool ↦ ((0 : StateSpace 2),
      if b then (0 : StateSpace 2) else e₀)) (fun _ ↦ 1 / 2) := by
    dsimp only [π, κ, ρ₀, outLaw]
    rw [transitionCoupling_def, Measure.compProd_const, Measure.dirac_prod,
      map_discreteMeasure (measurable_prodMk_left)]
    rfl
  have hπ_prob : IsProbabilityMeasure π := by
    rw [hπ_eq]; exact isProbabilityMeasure_discreteMeasure hw_nn hw_sum
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hπ_fst : π.map Prod.fst = Measure.dirac (0 : StateSpace 2) := by
    rw [hπ_eq, map_discreteMeasure measurable_fst, discreteMeasure_def]
    simp only [Function.comp_def, Fintype.sum_bool, ← add_smul,
      ← ENNReal.ofReal_add (hw_nn true) (hw_nn false)]
    norm_num
  have hπ_snd : π.map Prod.snd = outLaw := by
    rw [hπ_eq, map_discreteMeasure measurable_snd]
    rfl
  have hπ₁_mom : TauCeti.HasFiniteMoment 2 (π.map Prod.fst) := by
    rw [hπ_fst]
    exact TauCeti.hasFiniteMoment_dirac 2 0
  have hπ₂_mom : TauCeti.HasFiniteMoment 2 (π.map Prod.snd) := by
    rw [hπ_snd]
    exact hasFiniteMoment_discreteMeasure
  have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
    TauCeti.hasFiniteMoment_def.mpr ⟨0,
      (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr
        (ProbabilityTheory.IsGaussian.memLp_id ν 2 (by norm_num))⟩
  have hRateIn : ∃ cIn αIn, HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn := by
    rw [hπ_fst]
    exact exists_hasEmpiricalW2Rate_pairedInputLaw_dirac_stdGaussian 0
  have hRateOut : ∃ cOut αOut, HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut := by
    rw [hπ_snd]
    refine ⟨_, _, hasEmpiricalW2Rate_discreteMeasure hw_nn hw_sum (D := 1) fun s t ↦ ?_⟩
    cases s <;> cases t <;> simp [e₀, dist_eq_norm, norm_neg]
  have he₀_ne : (0 : StateSpace 2) ≠ e₀ := by
    intro h
    have h0 := congrArg (fun v : StateSpace 2 ↦ v 0) h
    simp [e₀] at h0
  have hκ_nonDirac : ∀ y, κ 0 ≠ Measure.dirac y := by
    intro y heq
    have hval := congrArg (fun μ : Measure (StateSpace 2) ↦ μ {0}) heq
    have hlhs : (κ 0) {0} = ENNReal.ofReal (1 / 2) := by
      dsimp [κ, outLaw]
      rw [discreteMeasure_def, sum_apply, Fintype.sum_bool]
      simp [he₀_ne.symm, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton _)] at hval
    by_cases hy : y = 0
    · subst hy
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
      have : (1 / 2 : ℝ) = 1 := by simpa using congrArg ENNReal.toReal hval
      norm_num at this
    · simp only [Set.mem_singleton_iff, hy, not_false_eq_true, Set.indicator_of_notMem] at hval
      have : (1 / 2 : ℝ) = 0 := by simpa using congrArg ENNReal.toReal hval
      norm_num at this
  have hsupp_mem : ∀ b : Bool,
      ((0 : StateSpace 2), if b then (0 : StateSpace 2) else e₀) ∈ π.support := by
    intro b
    let pt : StateSpace 2 × StateSpace 2 := (0, if b then (0 : StateSpace 2) else e₀)
    have hpos_of_mem : ∀ U : Set (StateSpace 2 × StateSpace 2),
        IsOpen U → pt ∈ U → 0 < π U := by
      intro U hU hpU
      rw [hπ_eq, discreteMeasure_def, sum_apply]
      have hterm : 0 < ENNReal.ofReal (1 / 2) * Measure.dirac pt U := by
        rw [Measure.dirac_apply' pt hU.measurableSet, Set.indicator_of_mem hpU, Pi.one_apply,
          mul_one]
        norm_num
      exact hterm.trans_le (Finset.single_le_sum (f := fun b' : Bool ↦
        (ENNReal.ofReal (1 / 2) • Measure.dirac ((0 : StateSpace 2),
          if b' then (0 : StateSpace 2) else e₀)) U) (fun _ _ ↦ by positivity) (Finset.mem_univ b))
    rw [Measure.mem_support_iff]
    intro hev
    rw [Filter.eventually_smallSets] at hev
    obtain ⟨U, hU_nhds, hU_neg⟩ := hev
    obtain ⟨V, hV_sub, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact hU_neg V hV_sub (hpos_of_mem V hV_open hpV)
  have hsupp0 : ((0 : StateSpace 2), (0 : StateSpace 2)) ∈ π.support := by
    simpa using hsupp_mem true
  have hsuppe : ((0 : StateSpace 2), e₀) ∈ π.support := by
    simpa using hsupp_mem false
  have hmp1 : MeasurePreserving (fun ω : Ω ↦ ω.1) P (Measure.pi fun _ : Fin 2 ↦ π) :=
    MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P (Measure.pi fun _ : Fin 2 ↦ ν) :=
    MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  have hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P := fun i ↦ by
    change HasLaw (fun ω : Ω ↦ (fun ω' : Fin 2 → StateSpace 2 × StateSpace 2 ↦ ω' i) ω.1) π P
    exact (MeasureTheory.measurePreserving_eval _ i).hasLaw.comp hmp1.hasLaw
  have hHatPair_pi : HasLaw (fun ω ↦ (fun i ↦ (hatXCurr i ω, hatXNext i ω)))
      (Measure.pi fun _ : Fin 2 ↦ π) P := by
    change HasLaw (fun ω : Ω ↦ ω.1) (Measure.pi fun _ : Fin 2 ↦ π) P
    exact hmp1.hasLaw
  have hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P :=
    (iIndepFun_iff_hasLaw_pi_pi hHatPair_law).mpr hHatPair_pi
  have hHatXi_law : ∀ i, HasLaw (hatXi i) ν P := fun i ↦ by
    change HasLaw (fun ω : Ω ↦ (fun ω' : Fin 2 → LabelSpace 3 ↦ ω' i) ω.2.1) ν P
    exact (MeasureTheory.measurePreserving_eval _ i).hasLaw.comp hmp2.hasLaw
  have hHatXi_pi : HasLaw (fun ω i ↦ hatXi i ω) (Measure.pi fun _ : Fin 2 ↦ ν) P := by
    change HasLaw (fun ω : Ω ↦ ω.2.1) (Measure.pi fun _ : Fin 2 ↦ ν) P
    exact hmp2.hasLaw
  have hHatXi_indep : iIndepFun hatXi P :=
    (iIndepFun_iff_hasLaw_pi_pi hHatXi_law).mpr hHatXi_pi
  have hTrain_indep :
      IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    dsimp only [P, hatXCurr, hatXNext, hatXi]
    have hinter : ((fun ω : Ω ↦ ω.1) ⁻¹' s) ∩ ((fun ω : Ω ↦ ω.2.1) ⁻¹' t) =
        s ×ˢ (t ×ˢ Set.univ) := by
      ext ω
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, trivial⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hpre1 : ((fun ω : Ω ↦ ω.1) ⁻¹' s) = s ×ˢ Set.univ := by
      ext ω
      exact ⟨fun h1 ↦ ⟨h1, trivial⟩, fun ⟨h1, _⟩ ↦ h1⟩
    have hpre2 : ((fun ω : Ω ↦ ω.2.1) ⁻¹' t) = Set.univ ×ˢ (t ×ˢ Set.univ) := by
      ext ω
      exact ⟨fun h2 ↦ ⟨trivial, h2, trivial⟩, fun ⟨_, h2, _⟩ ↦ h2⟩
    rw [hinter, hpre1, hpre2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod]
    simp
  have hNo : ¬ ∃ (F : Ω → LiftedSpace 2 3 → StateSpace 2) (L_F : ℝ≥0),
      (∀ ω, LipschitzWith L_F (F ω)) ∧
      (∀ ω, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
        (fun i ↦ hatXi i ω)) :=
    not_exists_uniform_interpolant_of_stochastic_support le_rfl hHatPair_law hHatPair_indep
      hHatXi_law hHatXi_indep hTrain_indep he₀_ne hsupp0 hsuppe
  exact ⟨hπ_prob, hν_prob, hP_prob, hπ₁_mom, hπ₂_mom, hν_mom, hRateIn, hRateOut, he₀_ne,
    hκ_nonDirac, hsupp0, hsuppe, hHatPair_law, hHatPair_indep, hHatXi_law, hHatXi_indep,
    hTrain_indep, hNo⟩

/-! ### Erratum 2: Corollary 3.2 and SDE intermediate constant discrepancies (`main.tex:751–778`) -/

/-- Intermediate arithmetic obstruction for the residual pushforward prefactor: substituting
`W₂(F_# η̃_t, F_# η̂_t)² ≤ 2(1 + dt² L_R²) W₂(η̃_t, η̂_t)²` into the squared triangle
inequality `2 W_push² + 2 W_out²` yields prefactor `24 max(C_in, C_out)` under triangle bounds
and `12 max(C_in, C_out)` under Hilbert-space gluing, both strictly larger than `8 max` whenever
`0 < C_in = C_out`. -/
theorem cor32_paper_intermediate_gt_eight {c : ℝ} (hc : 0 < c) (dt L_R : ℝ) :
    8 * c * (1 + dt ^ 2 * L_R ^ 2) < 8 * c * (1 + dt ^ 2 * L_R ^ 2) + 4 * c ∧
    8 * c * (1 + dt ^ 2 * L_R ^ 2) + 4 * c =
      12 * c * (1 + dt ^ 2 * L_R ^ 2) - 4 * c * (dt ^ 2 * L_R ^ 2) ∧
    8 * c * (1 + dt ^ 2 * L_R ^ 2) < 16 * c * (1 + dt ^ 2 * L_R ^ 2) + 8 * c := by
  refine ⟨by linarith, by ring, ?_⟩
  have h_nn : 0 ≤ c * (dt ^ 2 * L_R ^ 2) := mul_nonneg hc.le (by positivity)
  linarith

/-- Optimal Young's inequality obstruction on the residual pushforward split: even after replacing
`(a + b)² ≤ 2 a² + 2 b²` by the optimal weighted Young inequality
`(a + b)² ≤ (1 + η) a² + (1 + η⁻¹) b²` (`η > 0`) on the Hilbert-gluing terms `W_push² = 4 C_in`
and `W_out² = 2 C_out` at `L_R = 0, C_in = C_out = 1`, the resulting prefactor is at least
`(2 + √2)² = 6 + 4√2 > 8` for every `η > 0`. -/
theorem cor32_glued_optimal_young_gt_eight :
    (8 : ℝ) < (2 + √2) ^ 2 ∧
    ∀ {η : ℝ}, 0 < η → (2 + √2) ^ 2 ≤ (1 + η) * 4 + (1 + η⁻¹) * 2 := by
  have hsq : (2 + √2) ^ 2 = 6 + 4 * √2 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  have hgt : (8 : ℝ) < 6 + 4 * √2 := by
    have h4 : (2 : ℝ) ^ 2 < (4 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hlt : (2 : ℝ) < 4 * √2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  refine ⟨hsq ▸ hgt, fun {η} hη ↦ ?_⟩
  rw [hsq]
  have hne : η ≠ 0 := hη.ne'
  have hdiff : (1 + η) * 4 + (1 + η⁻¹) * 2 - (6 + 4 * √2) =
      (2 * η - √2) ^ 2 / η := by
    have hsqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hne]
    nlinarith [hsqrt2]
  have hnn : 0 ≤ (2 * η - √2) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  linarith

/-- Discretized SDE three-term intermediate arithmetic obstruction: substituting
`W₂(F_# η̃_t, F_# η̂_t)² ≤ 3(1 + dt² L_b² + ε² L_σ²) W₂(η̃_t, η̂_t)²` yields
`24 C_in (1 + dt² L_b² + ε² L_σ²) + 8 C_out` under triangle bounds (`32 max` at `0`) and
`12 C_in (1 + dt² L_b² + ε² L_σ²) + 4 C_out` under Hilbert gluing (`16 max` at `0`), while even
optimal Young balancing gives at least `(√6 + √2)² = 8 + 4√3 > 8` for every `η > 0`. -/
theorem sde_three_term_intermediate_gt_eight :
    (8 : ℝ) < (√6 + √2) ^ 2 ∧
    (∀ {η : ℝ}, 0 < η → (√6 + √2) ^ 2 ≤ (1 + η) * 6 + (1 + η⁻¹) * 2) ∧
    (∀ {c : ℝ}, 0 < c → ∀ dt ε L_b L_σ : ℝ,
      8 * c * (1 + dt ^ 2 * L_b ^ 2 + ε ^ 2 * L_σ ^ 2) <
        12 * c * (1 + dt ^ 2 * L_b ^ 2 + ε ^ 2 * L_σ ^ 2) + 4 * c ∧
      8 * c * (1 + dt ^ 2 * L_b ^ 2 + ε ^ 2 * L_σ ^ 2) <
        24 * c * (1 + dt ^ 2 * L_b ^ 2 + ε ^ 2 * L_σ ^ 2) + 8 * c) := by
  have hsqrt12 : √6 * √2 = 2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hsq : (√6 + √2) ^ 2 = 8 + 4 * √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt zero_le_two, hsqrt12]
  have hgt : (8 : ℝ) < 8 + 4 * √3 := by
    have hpos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨hsq ▸ hgt, fun {η} hη ↦ ?_, fun {c} hc dt ε L_b L_σ ↦ ?_⟩
  · rw [hsq]
    have hne : η ≠ 0 := hη.ne'
    have h12 : (2 * √3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hdiff : (1 + η) * 6 + (1 + η⁻¹) * 2 - (8 + 4 * √3) =
        (6 * η - 2 * √3) ^ 2 / (6 * η) := by
      field_simp [hne]
      nlinarith [h12]
    have hnn : 0 ≤ (6 * η - 2 * √3) ^ 2 / (6 * η) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · have h_nn : 0 ≤ c * (dt ^ 2 * L_b ^ 2 + ε ^ 2 * L_σ ^ 2) := mul_nonneg hc.le (by positivity)
    constructor <;> linarith

end Papers.arxiv_2605_29194

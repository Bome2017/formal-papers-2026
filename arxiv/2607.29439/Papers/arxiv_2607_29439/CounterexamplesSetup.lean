module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.PoissonThinning

/-!
# General Two-Type Setup and Renewal-Restart Coupling for Counterexamples

Formalization of Sections 4.2–4.3 setup (`SyS.tex`, lines 970–995, 1030–1128) of
`arXiv:2607.29439v1` for the two-type $\\mathrm{M}_t/\\mathrm{G}(\\Psi)/1+\\mathrm{H}(\\Psi)$
counterexamples:
- Cutoff thinning rate `cutoffRate`, two-point patience measure `twoTypeMeasure`, deterministic
  service kernel `detServiceKernel`, and early-join event `noEarlyJoinEvent`.
- Renewal-restart invariance under `shiftAt`, exact probability
  `measureReal_noEarlyJoinEvent_compl`, workload characterization before $t = 1$ and $t = 2$,
  integrability at $t = 2$, and the general ineffectiveness criterion
  `not_effective_of_compl_integral_lt`.

## Main declarations

- `cutoffRate`, `twoTypeMeasure`, `detServiceKernel`, `noEarlyJoinEvent`,
  `measureReal_noEarlyJoinEvent_compl`.
- `ceP`, `ceB`, `ceC`, `shiftAt`, `ce_probs`, `ae_good_paths`, `workloadPath_ge_add_jumps`,
  `workloadPath_one_two_type`, `baseline_before_one_characterization`,
  `measurableSet_all_not_two_before`, `prob_all_not_two_before`, `shiftAt_arrival_and_count`,
  `post_one_model_dynamics`, `integrable_workload_at_two`, `not_effective_of_compl_integral_lt`,
  `shiftAt_compl_event_prob`, `prob_first_in_interval_type`, `setIntegral_ge_const_mul_prob_subset`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- General construction (`SyS.tex`, lines 970–995): `cutoffRate`, `twoTypeMeasure`,
  `detServiceKernel`, `noEarlyJoinEvent`.
- Early-join probability and renewal-restart coupling (`SyS.tex`, lines 1030–1128):
  `measureReal_noEarlyJoinEvent_compl`, `shiftAt`, `shiftAt_compl_event_prob`,
  `not_effective_of_compl_integral_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Part 1: General Construction (`SyS.tex`, §4.2, lines 970–995) -/

/-- Admission thinning rate $\lambda(t) = 0$ for $t < 1$ and $\lambda(t) = \lambda_h$ for
$t \ge 1$ (`SyS.tex`, lines 974–979). -/
noncomputable def cutoffRate (lam_h : ℝ) (t : ℝ≥0) : ℝ := if (t : ℝ) < 1 then 0 else lam_h

theorem cutoffRate_def (lam_h : ℝ) :
    cutoffRate lam_h = fun t : ℝ≥0 ↦ if (t : ℝ) < 1 then 0 else lam_h := by rfl

@[simp] theorem cutoffRate_apply (lam_h : ℝ) (t : ℝ≥0) :
    cutoffRate lam_h t = if (t : ℝ) < 1 then 0 else lam_h := by rfl

@[fun_prop] theorem measurable_cutoffRate (lam_h : ℝ) : Measurable (cutoffRate lam_h) :=
  Measurable.ite (measurableSet_lt NNReal.continuous_coe.measurable measurable_const)
    measurable_const measurable_const

/-- Two-point patience type measure $H = (1 - q)\delta_1 + q\delta_2$ (`SyS.tex`, lines
982–989). -/
noncomputable def twoTypeMeasure (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 1 + ENNReal.ofReal q • Measure.dirac 2

theorem twoTypeMeasure_def (q : ℝ) :
    twoTypeMeasure q =
      ENNReal.ofReal (1 - q) • Measure.dirac 1 + ENNReal.ofReal q • Measure.dirac 2 := by rfl

theorem isProbabilityMeasure_twoTypeMeasure {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoTypeMeasure q) := ⟨by
  rw [twoTypeMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hq.2.le) hq.1.le]; norm_num⟩

@[simp] theorem twoTypeMeasure_singleton_one {q : ℝ} (_hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    twoTypeMeasure q {(1 : ℝ)} = ENNReal.ofReal (1 - q) := by
  rw [twoTypeMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton 1),
    Measure.dirac_apply' 2 (measurableSet_singleton 1),
    Set.indicator_of_notMem (by simp : (2 : ℝ) ∉ {(1 : ℝ)}), smul_eq_mul, smul_eq_mul]; simp

@[simp] theorem twoTypeMeasure_singleton_two {q : ℝ} (_hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    twoTypeMeasure q {(2 : ℝ)} = ENNReal.ofReal q := by
  rw [twoTypeMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 1 (measurableSet_singleton 2),
    Set.indicator_of_notMem (by simp : (1 : ℝ) ∉ {(2 : ℝ)}),
    Measure.dirac_apply_of_mem (Set.mem_singleton 2), smul_eq_mul, smul_eq_mul]; simp

theorem ae_mem_twoTypeMeasure {q : ℝ} (_hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ y ∂twoTypeMeasure q, y = 1 ∨ y = 2 := by
  rw [ae_iff, twoTypeMeasure_def, add_apply, smul_apply, smul_apply]
  have hS : MeasurableSet {y : ℝ | ¬ (y = 1 ∨ y = 2)} :=
    ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton 2)).compl
  change ENNReal.ofReal (1 - q) • (Measure.dirac 1) {y : ℝ | ¬ (y = 1 ∨ y = 2)} +
      ENNReal.ofReal q • (Measure.dirac 2) {y : ℝ | ¬ (y = 1 ∨ y = 2)} = 0
  rw [Measure.dirac_apply' 1 hS, Measure.dirac_apply' 2 hS,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]; simp

/-- Deterministic service kernel $\Psi(\cdot; y) = \delta_{\varphi(y)}$ (`SyS.tex`, line 993). -/
noncomputable def detServiceKernel (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ProbabilityTheory.Kernel ℝ ℝ := ProbabilityTheory.Kernel.deterministic φ hφ

theorem detServiceKernel_def (φ : ℝ → ℝ) (hφ : Measurable φ) :
    detServiceKernel φ hφ = ProbabilityTheory.Kernel.deterministic φ hφ := by rfl

theorem isMarkovKernel_detServiceKernel (φ : ℝ → ℝ) (hφ : Measurable φ) :
    IsMarkovKernel (detServiceKernel φ hφ) :=
  ProbabilityTheory.Kernel.isMarkovKernel_deterministic hφ

theorem detServiceKernel_Iic_zero {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_pos : ∀ y, 0 < φ y) (y : ℝ) : detServiceKernel φ hφ y (Set.Iic 0) = 0 := by
  rw [detServiceKernel_def, ProbabilityTheory.Kernel.deterministic_apply,
    Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_notMem (Set.notMem_Iic.mpr (hφ_pos y))]

/-- Event $E$ that no customer joins the uncontrolled system during $[0, 1]$ (`SyS.tex`, line
1030). -/
noncomputable def noEarlyJoinEvent (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    Set ImpatientSpace :=
  let _ := isProbabilityMeasure_twoTypeMeasure hq; let _ := isMarkovKernel_detServiceKernel φ hφ
  let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
    (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos
  {ω | ∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false}

theorem noEarlyJoinEvent_def (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos =
      let _ := isProbabilityMeasure_twoTypeMeasure hq
      let _ := isMarkovKernel_detServiceKernel φ hφ
      let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
        (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos
      {ω | ∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false} := by rfl

theorem measurableSet_noEarlyJoinEvent (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    MeasurableSet (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos) := by
  let _ := isProbabilityMeasure_twoTypeMeasure hq; let _ := isMarkovKernel_detServiceKernel φ hφ
  let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
    (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos
  rw [noEarlyJoinEvent_def, show {ω | ∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false} =
      ⋂ n : ℕ, ({ω | B.T n ω ≤ 1}ᶜ ∪ {ω | B.joinDec n ω = false}) by ext ω; simp [imp_iff_not_or]]
  exact MeasurableSet.iInter fun n ↦ ((measurableSet_le (B.hT_meas n) measurable_const).compl).union
    (B.measurable_joinDec n (measurableSet_singleton false))

/-! ### Part 2: Common Sample-Space Helpers for Two-Type Poisson Queues -/

section CommonSetup

/-- Ambient product measure for the two-type counterexample family. -/
noncomputable def ceP (lam_h q : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measure ImpatientSpace := impatientMeasure lam_h (twoTypeMeasure q) (detServiceKernel φ hφ)

/-- Baseline model for the two-type counterexample family. -/
noncomputable def ceB (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :=
  let _ := isProbabilityMeasure_twoTypeMeasure hq; let _ := isMarkovKernel_detServiceKernel φ hφ
  impatientBaselineModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
    (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos

/-- Controlled model for the two-type counterexample family with `cutoffRate`. -/
noncomputable def ceC (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :=
  let _ := isProbabilityMeasure_twoTypeMeasure hq; let _ := isMarkovKernel_detServiceKernel φ hφ
  impatientControlledModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
    (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos (measurable_cutoffRate lam_h)

theorem ceP_def (lam_h q : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ceP lam_h q φ hφ = impatientMeasure lam_h (twoTypeMeasure q) (detServiceKernel φ hφ) := by
  rfl

theorem ceB_def (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    ceB lam_h hlam q hq φ hφ hφ_pos =
      let _ := isProbabilityMeasure_twoTypeMeasure hq
      let _ := isMarkovKernel_detServiceKernel φ hφ
      impatientBaselineModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
        (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos := by
  rfl

theorem ceC_def (lam_h : ℝ) (hlam : 0 < lam_h) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    ceC lam_h hlam q hq φ hφ hφ_pos =
      let _ := isProbabilityMeasure_twoTypeMeasure hq
      let _ := isMarkovKernel_detServiceKernel φ hφ
      impatientControlledModel lam_h hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
        (detServiceKernel_Iic_zero hφ hφ_pos) 2 two_pos (measurable_cutoffRate lam_h) := by
  rfl

theorem ce_probs {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsProbabilityMeasure (nnrealExpMeasure lam_h) ∧ IsProbabilityMeasure (uniformMeasure 0 1) ∧
      IsProbabilityMeasure (twoTypeMeasure q) ∧ IsMarkovKernel (detServiceKernel φ hφ) ∧
      IsProbabilityMeasure (ceP lam_h q φ hφ) := by
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have := isProbabilityMeasure_twoTypeMeasure hq; have := isMarkovKernel_detServiceKernel φ hφ
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  change IsProbabilityMeasure (impatientMeasure lam_h (twoTypeMeasure q) (detServiceKernel φ hφ))
  rw [impatientMeasure_def]; infer_instance

private lemma ceB_joinDec {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) (k : ℕ) (ω : ImpatientSpace) :
    (ceB lam_h hlam q hq φ hφ hφ_pos).joinDec k ω =
      decide (preJumpWorkload 2 (fun i ↦ (ceB lam_h hlam q hq φ hφ hφ_pos).T i ω)
        (fun i ↦ (ceB lam_h hlam q hq φ hφ hφ_pos).jump i ω) k ≤ (ω.2.1 k).1) := by
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; change B.joinDec k ω = _
  rw [BaselineModel.joinDec_apply, baselineJoinRec_eq, impatientJoinRule_apply,
    show B.Y k ω = (ω.2.1 k).1 from by simp [B, ceB],
    show baselineJumpRec 2 impatientJoinRule (fun m ↦ B.T m ω) (fun m ↦ B.Y m ω)
      (fun m ↦ B.S m ω) = fun i ↦ B.jump i ω from funext fun i ↦ (B.jump_def i ω).symm,
    Real.coe_toNNReal _ (preJumpWorkload_nonneg _ _ _ _)]

private lemma ceC_joinDec {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) (k : ℕ) (ω : ImpatientSpace) :
    (ceC lam_h hlam q hq φ hφ hφ_pos).joinDec k ω =
      decide (preJumpWorkload 2 (fun i ↦ (ceC lam_h hlam q hq φ hφ hφ_pos).T i ω)
        (fun i ↦ (ceC lam_h hlam q hq φ hφ hφ_pos).jump i ω) k ≤ (ω.2.1 k).1) := by
  let C := ceC lam_h hlam q hq φ hφ hφ_pos; change C.joinDec k ω = _
  rw [ControlledModel.joinDec_apply, ctrlJoinRec_eq, impatientJoinRule_apply,
    show C.Y k ω = (ω.2.1 k).1 from by simp [C, ceC],
    show ctrlJumpRec 2 impatientJoinRule (fun m ↦ C.T m ω) (fun m ↦ C.Y m ω)
      (fun m ↦ C.S m ω) (fun m ↦ C.J m ω) = fun i ↦ C.jump i ω from
      funext fun i ↦ (C.jump_def i ω).symm,
    Real.coe_toNNReal _ (preJumpWorkload_nonneg _ _ _ _)]

private lemma isValidArrivalSeq_shift_sub {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (N : ℕ)
    {c : ℝ≥0} (hc : ∀ k, c < τ (N + k)) : IsValidArrivalSeq (fun i ↦ τ (N + i) - c) := by
  rw [isValidArrivalSeq_iff]
  refine ⟨fun i ↦ tsub_pos_of_lt (hc i), strictMono_nat_of_lt_succ fun i ↦ ?_,
    tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  · have h1 := hc i; have h2 : τ (N + i) < τ (N + (i + 1)) := hτ.strictMono (by omega)
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub h1.le, NNReal.coe_sub (h1.le.trans h2.le)]
    linarith [NNReal.coe_lt_coe.mpr h2]
  · rcases tendsto_atTop_atTop.mp hτ.tendsto_atTop (b + c) with ⟨M, hM⟩
    exact ⟨M, fun n hn ↦ le_tsub_of_add_le_right (hM (N + n) (by omega))⟩

private lemma expMeasure_singleton_zero {r : ℝ} (c : ℝ) : expMeasure r {c} = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton c),
    setLIntegral_measure_zero _ _ Real.volume_singleton]

private lemma hasLaw_eval_infinitePi_nnrealExp {lam_h : ℝ} (hlam : 0 < lam_h) (k : ℕ) :
    HasLaw (fun u : ℕ → ℝ≥0 ↦ (u k : ℝ)) (expMeasure lam_h)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h) := by
  have := isProbabilityMeasure_expMeasure hlam; have := isProbabilityMeasure_nnrealExpMeasure hlam
  refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  rw [show (fun u : ℕ → ℝ≥0 ↦ (u k : ℝ)) = NNReal.toReal ∘ fun u ↦ u k from rfl,
    ← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply k),
    Measure.infinitePi_map_eval (fun _ ↦ nnrealExpMeasure lam_h) k, nnrealExpMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure lam_h] id :=
    (ae_pos_expMeasure lam_h).mono fun x hx ↦ Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

theorem ae_good_paths {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y) :
    ∀ᵐ ω ∂ceP lam_h q φ hφ,
      IsValidArrivalSeq (fun n ↦ impatientArrival n ω) ∧ (∀ n, 0 < impatientGap n ω) ∧
        (∀ t, arrivalCountSeq (fun n ↦ impatientArrival n ω) t = renewalCountNat impatientGap t ω) ∧
        (∀ n, (ω.2.1 n).1 = 1 ∨ (ω.2.1 n).1 = 2) ∧ (∀ n, (ω.2.1 n).2 = φ (ω.2.1 n).1) ∧
        (∀ n, ω.2.2 n ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ n, impatientArrival n ω ≠ 1) ∧
        (∀ n, impatientArrival n ω ≠ 2) ∧
        (∀ n, 0 < (ceB lam_h hlam q hq φ hφ hφ_pos).S n ω) ∧
        (∀ n, 0 < (ceC lam_h hlam q hq φ hφ hφ_pos).S n ω) := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  have : IsProbabilityMeasure (expMeasure lam_h) := isProbabilityMeasure_expMeasure hlam
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ
  have hY_ae : ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n : ℕ, (ω.2.1 n).1 = 1 ∨ (ω.2.1 n).1 = 2 := by
    have hS12 : MeasurableSet {y : ℝ | ¬ (y = 1 ∨ y = 2)} :=
      ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton 2)).compl
    rw [ae_all_iff]; intro n; refine ae_iff.mpr ?_
    rw [show {ω : ImpatientSpace | ¬ ((ω.2.1 n).1 = 1 ∨ (ω.2.1 n).1 = 2)} =
        B.Y n ⁻¹' {y : ℝ | ¬ (y = 1 ∨ y = 2)} by ext ω; simp [B, ceB],
      show ceP lam_h q φ hφ = B.P by simp [B, ceB, ceP],
      ← Measure.map_apply (B.hY_meas n) hS12, (B.hasLaw_Y n).map_eq]
    exact ae_iff.mp (ae_mem_twoTypeMeasure hq)
  have hS_ae : ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n : ℕ, (ω.2.1 n).2 = φ (ω.2.1 n).1 := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≠ φ p.1} :=
      (measurableSet_eq_fun measurable_snd (hφ.comp measurable_fst)).compl
    have hnull : (twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ) {p : ℝ × ℝ | p.2 ≠ φ p.1} = 0 := by
      rw [Measure.compProd_apply hset]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ ?_)
      change (detServiceKernel φ hφ y) (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 ≠ φ p.1}) = 0
      rw [detServiceKernel_def, ProbabilityTheory.Kernel.deterministic_apply,
        Measure.dirac_apply' _ (hset.preimage measurable_prodMk_left)]
      simp [Set.indicator_of_notMem]
    have hYS_law : HasLaw (fun ω : ImpatientSpace ↦ ω.2.1) μ_YS (ceP lam_h q φ hφ) := by
      have hsnd : (ceP lam_h q φ hφ).map Prod.snd =
          μ_YS.prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) := by
        change (impatientMeasure lam_h _ _).map Prod.snd = _; rw [impatientMeasure_def]
        exact Measure.snd_prod
      exact ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
        rw [show (fun ω : ImpatientSpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, hsnd]; exact Measure.fst_prod⟩
    rw [ae_all_iff]; intro n
    have hm_n : Measurable (fun ω : ImpatientSpace ↦ ω.2.1 n) :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    have hcomp : HasLaw ((fun v : ℕ → ℝ × ℝ ↦ v n) ∘ fun ω : ImpatientSpace ↦ ω.2.1)
        (twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ) (ceP lam_h q φ hφ) :=
      (⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩ :
        HasLaw (fun v : ℕ → ℝ × ℝ ↦ v n) _ μ_YS).comp hYS_law
    refine ae_iff.mpr ?_
    rw [show {ω : ImpatientSpace | (ω.2.1 n).2 ≠ φ (ω.2.1 n).1} =
        (fun ω : ImpatientSpace ↦ ω.2.1 n) ⁻¹' {p : ℝ × ℝ | p.2 ≠ φ p.1} from rfl,
      ← Measure.map_apply hm_n hset,
      show (fun ω : ImpatientSpace ↦ ω.2.1 n) =
        (fun v : ℕ → ℝ × ℝ ↦ v n) ∘ fun ω : ImpatientSpace ↦ ω.2.1 from rfl,
      hcomp.map_eq, hnull]
  have hno_at : ∀ t : ℝ≥0, ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n : ℕ, impatientArrival n ω ≠ t := fun t ↦ by
    have hind := (iIndepFun_impatientGap hlam (twoTypeMeasure q) (detServiceKernel φ hφ)).comp
      (fun _ x ↦ (x : ℝ)) fun _ ↦ NNReal.continuous_coe.measurable
    have hlaw := hasLaw_impatientGap_expMeasure hlam (twoTypeMeasure q) (detServiceKernel φ hφ)
    rw [ae_all_iff]; intro n
    let X : ImpatientSpace → ℝ := fun ω ↦ (impatientGap 0 ω : ℝ)
    let Y : ImpatientSpace → ℝ := fun ω ↦ ∑ i : Finset.Ico 1 (n + 1), (impatientGap i.1 ω : ℝ)
    have hX : Measurable X := NNReal.continuous_coe.measurable.comp (measurable_impatientGap 0)
    have hY : Measurable Y := Finset.measurable_sum _ fun i _ ↦
      NNReal.continuous_coe.measurable.comp (measurable_impatientGap i.1)
    have hind_split : IndepFun X Y (ceP lam_h q φ hφ) :=
      ((hind.indepFun_finset {0} (Finset.Ico 1 (n + 1)) (by simp)
        fun k ↦ NNReal.continuous_coe.measurable.comp (measurable_impatientGap k)).comp
        (measurable_pi_apply ⟨0, Finset.mem_singleton_self 0⟩)
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).congr
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ by dsimp only [Y]; simp)
    have hsum : ∀ ω, (impatientArrival n ω : ℝ) = X ω + Y ω := fun ω ↦ by
      simp only [impatientArrival_eq_sum, impatientGap_apply, X, Y]
      rw [show Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) by ext k; simp; omega,
        Finset.sum_insert (by simp), ← Finset.sum_coe_sort (Finset.Ico 1 (n + 1))]; push_cast; rfl
    let S : Set (ℝ × ℝ) := {p | p.1 + p.2 = (t : ℝ)}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
    refine ae_iff.mpr ?_
    convert (by
      rw [← Measure.map_apply (hX.prodMk hY) hS,
        hind_split.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
        show (ceP lam_h q φ hφ).map X = expMeasure lam_h from (hlaw 0).map_eq,
        Measure.prod_apply_symm hS]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ ?_)
      change (expMeasure lam_h) ((fun x : ℝ ↦ (x, y)) ⁻¹' S) = 0
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' S = {(t : ℝ) - y} by ext x; simp [S, eq_sub_iff_add_eq],
        expMeasure_singleton_zero] : (ceP lam_h q φ hφ) ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = 0) using 2
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_not, S, ← hsum ω, NNReal.coe_inj]
  filter_upwards [ae_isValidArrivalSeq_impatientArrival hlam (twoTypeMeasure q)
      (detServiceKernel φ hφ), hY_ae, hS_ae,
      (by simpa [ceP, C, ceC, impatientControlledModel_P, impatientControlledModel_Z] using
        C.ae_mem_Ioo_Z : ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n, ω.2.2 n ∈ Set.Ioo (0 : ℝ) 1),
      hno_at 1, hno_at 2,
      (by simpa [B, ceB, ceP] using B.ae_pos_S :
        ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n, 0 < B.S n ω),
      (by simpa [C, ceC, ceP] using C.ae_pos_S :
        ∀ᵐ ω ∂ceP lam_h q φ hφ, ∀ n, 0 < C.S n ω)] with ω h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3, h4, h5, h6, h7, h8⟩

theorem workloadPath_ge_add_jumps {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (t : ℝ≥0) :
    x + (∑ n ∈ Finset.range (arrivalCountSeq τ t), u n) - (t : ℝ) ≤ workloadPath x τ u t := by
  rw [workloadPath_apply_of_valid hx hτ hu, rawWorkload_apply, rawNetput_eq_sum_range hτ]
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) :=
    ⟨min (x - (t : ℝ)) 0, fun _ ⟨s, hs, h⟩ ↦ h ▸ min_le_min_right 0 (by
      have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
      have hsum : 0 ≤ ∑ n ∈ Finset.range (arrivalCountSeq τ s), u n :=
        Finset.sum_nonneg fun n _ ↦ hu n
      rw [rawNetput_eq_sum_range hτ]; linarith)⟩
  have hInf : sInf ((fun s : ℝ≥0 ↦ min (rawNetput x τ u s) 0) '' Set.Icc 0 t) ≤ 0 :=
    (csInf_le hbdd ⟨0, ⟨zero_le, zero_le⟩, rfl⟩).trans_eq <| by
      dsimp only; rw [rawNetput_zero hτ.pos, min_eq_right hx]
  linarith

private lemma preJumpWorkload_eq_two_sub_of_no_join {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {k : ℕ} (hk_le : τ k ≤ 1) {u : ℕ → ℝ} (h0 : ∀ j < k, u j = 0) :
    preJumpWorkload 2 τ u k = 2 - (τ k : ℝ) := by
  induction k with
  | zero =>
    rw [preJumpWorkload_zero,
      max_eq_left (sub_nonneg.mpr ((NNReal.coe_le_coe.mpr hk_le).trans one_le_two))]
  | succ j ih =>
    have hj_lt : τ j ≤ 1 := (hτ.strictMono (lt_add_one j)).le.trans hk_le
    have hτj1 : (τ (j + 1) : ℝ) ≤ 2 := (NNReal.coe_le_coe.mpr hk_le).trans one_le_two
    rw [preJumpWorkload_succ, ih hj_lt fun i hi ↦ h0 i (Nat.lt_succ_of_lt hi),
      h0 j (lt_add_one j), add_zero,
      show 2 - (τ j : ℝ) - ((τ (j + 1) : ℝ) - (τ j : ℝ)) = 2 - (τ (j + 1) : ℝ) by ring,
      max_eq_left (sub_nonneg.mpr hτj1)]

private lemma workloadPath_eq_two_sub_of_no_join {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {t : ℝ≥0} (ht : t ≤ 1) (h0 : ∀ k, τ k ≤ t → u k = 0) :
    workloadPath 2 τ u t = 2 - (t : ℝ) := by
  have ht_pos : (t : ℝ) ≤ 2 := (NNReal.coe_le_coe.mpr ht).trans one_le_two
  cases hk : arrivalCountSeq τ t with
  | zero =>
    rw [workloadPath_of_lt_first two_pos.le hτ hu ((arrivalCountSeq_eq_zero_iff hτ).mp hk),
      max_eq_left (sub_nonneg.mpr ht_pos)]
  | succ m =>
    rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
    have hm_zero : ∀ k ≤ m, u k = 0 := fun k hk_le ↦ h0 k ((hτ.strictMono.monotone hk_le).trans h1)
    rw [workloadPath_of_mem_Ico two_pos.le hτ hu h1 h2, postJumpWorkload_apply,
      preJumpWorkload_eq_two_sub_of_no_join hτ (h1.trans ht) fun j hj ↦ hm_zero j hj.le,
      hm_zero m le_rfl, add_zero,
      show 2 - (τ m : ℝ) - ((t : ℝ) - (τ m : ℝ)) = 2 - (t : ℝ) by ring,
      max_eq_left (sub_nonneg.mpr ht_pos)]

theorem workloadPath_one_two_type {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ)
    (hno1 : ∀ k, τ k ≠ 1) {y : ℕ → ℝ} (hy : ∀ k, y k = 1 ∨ y k = 2) {φ : ℝ → ℝ}
    (hφ_pos : ∀ z, 0 < φ z) (hφ2 : 1 ≤ φ 2) {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu : ∀ k, u k = if decide (preJumpWorkload 2 τ u k ≤ y k) then φ (y k) else 0) :
    ((∀ k, τ k ≤ 1 → u k = 0) ↔ (∀ k, τ k ≤ 1 → y k ≠ 2)) ∧
      ((∀ k, τ k ≤ 1 → u k = 0) → workloadPath 2 τ u 1 = 1) ∧
      ((∃ k, τ k ≤ 1 ∧ u k ≠ 0) → workloadPath 2 τ u 1 = 1 + φ 2) := by
  have hlt1 : ∀ k, τ k ≤ 1 → (τ k : ℝ) < 1 := fun k hk ↦ by
    have := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hk (hno1 k)); norm_num at this; exact this
  have hiff : (∀ k, τ k ≤ 1 → u k = 0) ↔ (∀ k, τ k ≤ 1 → y k ≠ 2) := by
    refine ⟨fun h0 k hk hy2 ↦ ?_, fun hno2 k hk ↦ ?_⟩
    · have hpre := preJumpWorkload_eq_two_sub_of_no_join hτ hk
        fun j hj ↦ h0 j ((hτ.strictMono hj).le.trans hk)
      have hτk : (0 : ℝ) < (τ k : ℝ) := NNReal.coe_pos.mpr (hτ.pos k)
      have huk := h0 k hk; rw [hu k, hpre, hy2, decide_eq_true (by linarith)] at huk
      exact (hφ_pos 2).ne' (by simpa using huk)
    · induction k using Nat.strong_induction_on with
      | _ k ih =>
        have hY1 := (hy k).resolve_right (hno2 k hk)
        have hpre := preJumpWorkload_eq_two_sub_of_no_join hτ hk fun j hj ↦
          ih j hj ((hτ.strictMono hj).le.trans hk)
        have hτk := hlt1 k hk; rw [hu k, hpre, hY1, decide_eq_false (by linarith)]; simp
  refine ⟨hiff, fun h0 ↦ ?_, fun hex ↦ ?_⟩
  · rw [show (1 : ℝ) = (2 : ℝ) - ((1 : ℝ≥0) : ℝ) by norm_num]
    exact workloadPath_eq_two_sub_of_no_join hτ hu_nn le_rfl h0
  · classical
    let m := Nat.find hex; have hm := Nat.find_spec hex
    have hm_pre := preJumpWorkload_eq_two_sub_of_no_join hτ hm.1 fun k hk ↦
      not_not.mp fun hne ↦ Nat.find_min hex hk ⟨(hτ.strictMono hk).le.trans hm.1, hne⟩
    have hτm : (0 : ℝ) < (τ m : ℝ) := NNReal.coe_pos.mpr (hτ.pos m); have hτm1 := hlt1 m hm.1
    have hle_m : 2 - (τ m : ℝ) ≤ y m := by
      by_contra hlt; apply hm.2; rw [hu m, hm_pre, decide_eq_false hlt]; simp
    have hym : y m = 2 := (hy m).resolve_left fun h1 ↦ by linarith
    have hum : u m = φ 2 := by rw [hu m, hm_pre, hym, decide_eq_true (by linarith)]; simp
    have hpost_m : postJumpWorkload 2 τ u m = 2 + φ 2 - (τ m : ℝ) := by
      rw [postJumpWorkload_apply, hm_pre, hum]; ring
    have hafter : ∀ k, m < k → τ k ≤ 1 →
        u k = 0 ∧ preJumpWorkload 2 τ u k = 2 + φ 2 - (τ k : ℝ) := fun k hk ↦ by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk1; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hprev : postJumpWorkload 2 τ u k' = 2 + φ 2 - (τ k' : ℝ) := by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hmk
          · exact hpost_m
          · have ihk := ih k' (lt_add_one k') hmk ((hτ.strictMono (lt_add_one k')).le.trans hk1)
            rw [postJumpWorkload_apply, ihk.2, ihk.1, add_zero]
        have hk'1 := hlt1 _ hk1
        have hpre_k : preJumpWorkload 2 τ u (k' + 1) = 2 + φ 2 - (τ (k' + 1) : ℝ) := by
          rw [preJumpWorkload_succ, ← postJumpWorkload_apply, hprev,
            show 2 + φ 2 - (τ k' : ℝ) - ((τ (k' + 1) : ℝ) - (τ k' : ℝ)) =
              2 + φ 2 - (τ (k' + 1) : ℝ) by ring, max_eq_left (by linarith)]
        refine ⟨?_, hpre_k⟩
        rw [hu (k' + 1), hpre_k, decide_eq_false (by rcases hy (k' + 1) with h | h <;> linarith)]
        simp
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero
      (lt_of_le_of_lt (Nat.zero_le m) ((lt_arrivalCountSeq_iff hτ).mpr hm.1)).ne'
    rcases (arrivalCountSeq_eq_succ_iff hτ).mp hM with ⟨hM_le, h1_lt⟩
    have hpost_M : postJumpWorkload 2 τ u M = 2 + φ 2 - (τ M : ℝ) := by
      have hm_lt : m < M.succ := hM ▸ (lt_arrivalCountSeq_iff hτ).mpr hm.1
      rcases eq_or_lt_of_le (show m ≤ M by omega) with rfl | hmM
      · exact hpost_m
      · have hMi := hafter M hmM hM_le; rw [postJumpWorkload_apply, hMi.2, hMi.1, add_zero]
    rw [workloadPath_of_mem_Ico two_pos.le hτ hu_nn hM_le h1_lt, hpost_M,
      show 2 + φ 2 - (τ M : ℝ) - ((1 : ℝ≥0) - (τ M : ℝ)) = 1 + φ 2 by norm_num; ring,
      max_eq_left (by linarith [(hφ_pos 2).le])]

theorem baseline_before_one_characterization {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) :
    let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
    ∀ᵐ ω ∂ceP lam_h q φ hφ,
      ((∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false) ↔
        ∀ n < renewalCountNat impatientGap 1 ω, (ω.2.1 n).1 ≠ 2) ∧
      ((∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false) →
        B.workload ω 1 = 1 ∧ C.workload ω 1 = 1 ∧ ∀ n, 1 < B.T n ω → C.J n ω = true) ∧
      (¬ (∀ n, B.T n ω ≤ 1 → B.joinDec n ω = false) →
        B.workload ω 1 = 1 + φ 2 ∧ C.workload ω 1 = 1 ∧ ∀ n, 1 < B.T n ω → C.J n ω = true) := by
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  filter_upwards [ae_good_paths hlam hq hφ hφ_pos] with ω hω
  rcases hω with ⟨hτ, _, hcount, hY, hS, hZ, hno1, _, _, _⟩
  have hT_eq : (fun k ↦ B.T k ω) = fun k ↦ impatientArrival k ω := by simp [B, ceB]
  have hCT_eq : (fun k ↦ C.T k ω) = fun k ↦ impatientArrival k ω := by simp [C, ceC]
  have hno1_B : ∀ k, B.T k ω ≠ 1 := fun k ↦ by rw [congrFun hT_eq k]; exact hno1 k
  have hcount_iff : ∀ k, B.T k ω ≤ 1 ↔ k < renewalCountNat impatientGap 1 ω := fun k ↦ by
    rw [congrFun hT_eq k, ← hcount 1, lt_arrivalCountSeq_iff hτ]
  have hC_J_gt1 : ∀ k, 1 < B.T k ω → C.J k ω = true := fun k hk ↦ by
    have hk1 : ¬ (B.T k ω : ℝ) < 1 :=
      not_lt.mpr (by have := NNReal.coe_le_coe.mpr hk.le; norm_num at this; exact this)
    rw [show C.J k ω = decide (ω.2.2 k ≤ cutoffRate lam_h (B.T k ω) / lam_h) by
      simp [C, ceC, congrFun hT_eq k], cutoffRate_apply]
    simp only [hk1, ↓reduceIte, div_self hlam.ne', decide_eq_true_eq]; exact (hZ k).2.le
  have hC_W1 : C.workload ω 1 = 1 := by
    rw [ControlledModel.workload_apply, show (1 : ℝ) = (2 : ℝ) - ((1 : ℝ≥0) : ℝ) by norm_num]
    refine workloadPath_eq_two_sub_of_no_join (hCT_eq ▸ hτ) (fun k ↦ C.jump_nonneg k ω) le_rfl
      fun k hk ↦ ?_
    have hk1 : (C.T k ω : ℝ) < 1 := by
      have hkB := lt_of_le_of_ne (by rwa [congrFun hT_eq k, ← congrFun hCT_eq k]) (hno1_B k)
      have := NNReal.coe_lt_coe.mpr hkB
      rw [congrFun hT_eq k, ← congrFun hCT_eq k] at this; norm_num at this; exact this
    have hJk : C.J k ω = false := by
      rw [show C.J k ω = decide (ω.2.2 k ≤ cutoffRate lam_h (C.T k ω) / lam_h) by simp [C, ceC],
        cutoffRate_apply]
      simp only [hk1, ↓reduceIte, zero_div, decide_eq_false_iff_not, not_le]; exact (hZ k).1
    rw [ControlledModel.jump_apply, hJk, Bool.and_false]; simp
  have hu_eq : ∀ k, B.jump k ω =
      if decide (preJumpWorkload 2 (fun i ↦ B.T i ω) (fun i ↦ B.jump i ω) k ≤ (ω.2.1 k).1)
      then φ (ω.2.1 k).1 else 0 := fun k ↦ by
    rw [BaselineModel.jump_apply, ceB_joinDec, show B.S k ω = (ω.2.1 k).2 by simp [B, ceB],
      hS k, max_eq_left (hφ_pos _).le]
  have hjoin_f : ∀ k, B.joinDec k ω = false ↔ B.jump k ω = 0 := fun k ↦ by
    rw [BaselineModel.jump_apply, show B.S k ω = (ω.2.1 k).2 by simp [B, ceB], hS k,
      max_eq_left (hφ_pos _).le]
    cases B.joinDec k ω <;> simp [(hφ_pos _).ne']
  have hwp :=
    workloadPath_one_two_type (hT_eq ▸ hτ) hno1_B hY hφ_pos hφ2 (fun k ↦ B.jump_nonneg k ω) hu_eq
  refine ⟨⟨fun h n hn ↦ hwp.1.mp (fun k hk ↦ (hjoin_f k).mp (h k hk)) n ((hcount_iff n).mpr hn),
      fun h n hn ↦ (hjoin_f n).mpr (hwp.1.mpr (fun k hk ↦ h k ((hcount_iff k).mp hk)) n hn)⟩,
    fun hno ↦ ⟨?_, hC_W1, hC_J_gt1⟩, fun hex ↦ ⟨?_, hC_W1, hC_J_gt1⟩⟩
  · rw [BaselineModel.workload_apply]; exact hwp.2.1 fun k hk ↦ (hjoin_f k).mp (hno k hk)
  · rw [BaselineModel.workload_apply]; apply hwp.2.2
    push Not at hex; rcases hex with ⟨k, hkT, hkJ⟩
    exact ⟨k, hkT, fun h0 ↦ hkJ ((hjoin_f k).mpr h0)⟩

theorem measurableSet_all_not_two_before (t : ℝ≥0) :
    MeasurableSet {ω : ImpatientSpace |
      ∀ n < renewalCountNat impatientGap t ω, (ω.2.1 n).1 ≠ 2} := by
  rw [show {ω : ImpatientSpace | ∀ n < renewalCountNat impatientGap t ω, (ω.2.1 n).1 ≠ 2} =
      ⋃ n : ℕ, {ω | renewalCountNat impatientGap t ω = n} ∩ ⋂ i : Fin n, {ω | (ω.2.1 i.1).1 ≠ 2}
      by ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
         exact ⟨fun h ↦ ⟨_, rfl, fun i ↦ h i.1 i.2⟩, fun ⟨n, hn, h⟩ k hk ↦ h ⟨k, hn ▸ hk⟩⟩]
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_renewalCountNat measurable_impatientGap t) (measurableSet_singleton n)).inter
      (MeasurableSet.iInter fun i ↦ (measurableSet_singleton (2 : ℝ)).compl.preimage
        (measurable_fst.comp ((measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd))))

theorem prob_all_not_two_before {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ≥0) :
    (ceP lam_h q φ hφ) {ω : ImpatientSpace | ∀ n < renewalCountNat impatientGap t ω,
        (ω.2.1 n).1 ≠ 2} =
      ENNReal.ofReal (Real.exp (-lam_h * (t : ℝ) * q)) := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let F : Set ImpatientSpace := {ω | ∀ n < renewalCountNat impatientGap t ω, (ω.2.1 n).1 ≠ 2}
  let μ_Δ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ
  let μ_Z := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hF_union : F = ⋃ n : ℕ, F ∩ {ω | renewalCountNat impatientGap t ω = n} := by ext ω; simp
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (F ∩ {ω | renewalCountNat impatientGap t ω = i})
      (F ∩ {ω | renewalCountNat impatientGap t ω = j}) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2)
  have hslice : ∀ n : ℕ, F ∩ {ω | renewalCountNat impatientGap t ω = n} =
      ({u : ℕ → ℝ≥0 | renewalCountNat (fun k (v : ℕ → ℝ≥0) ↦ v k) t u = n}) ×ˢ
        (({v : ℕ → ℝ × ℝ | ∀ i : Fin n, (v i.1).1 ≠ 2}) ×ˢ (Set.univ : Set (ℕ → ℝ))) := fun n ↦ by
    ext ⟨u, v, w⟩
    have hc : renewalCountNat impatientGap t (u, v, w) =
        renewalCountNat (fun k (z : ℕ → ℝ≥0) ↦ z k) t u := by
      rw [show impatientGap = fun k (ω : ImpatientSpace) ↦ (ω.1 : ℕ → ℝ≥0) k from
        funext fun k ↦ funext fun ω ↦ impatientGap_apply k ω]
      exact renewalCountNat_comp (fun k (z : ℕ → ℝ≥0) ↦ z k) Prod.fst t (u, v, w)
    simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, hc]
    exact ⟨fun ⟨h1, rfl⟩ ↦ ⟨rfl, fun i ↦ h1 i.1 i.2⟩, fun ⟨rfl, h2⟩ ↦ ⟨fun k hk ↦ h2 ⟨k, hk⟩, rfl⟩⟩
  have hYS_1 : (twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ) (Prod.fst ⁻¹' {(2 : ℝ)}ᶜ) =
      ENNReal.ofReal (1 - q) := by
    rw [show Prod.fst ⁻¹' {(2 : ℝ)}ᶜ = ({(2 : ℝ)}ᶜ : Set ℝ) ×ˢ Set.univ by ext p; simp,
      Measure.compProd_apply_prod (measurableSet_singleton (2 : ℝ)).compl MeasurableSet.univ]
    simp_rw [show ∀ y : ℝ, detServiceKernel φ hφ y Set.univ = 1 from fun _ ↦ measure_univ,
      setLIntegral_one]
    have hc := measure_compl (μ := twoTypeMeasure q) (measurableSet_singleton (2 : ℝ))
      (measure_ne_top _ _)
    rwa [measure_univ, twoTypeMeasure_singleton_two hq, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hq.1.le] at hc
  have hYS_n : ∀ n : ℕ,
      μ_YS {v : ℕ → ℝ × ℝ | ∀ i : Fin n, (v i.1).1 ≠ 2} = ENNReal.ofReal ((1 - q) ^ n) := fun n ↦ by
    rw [show {v : ℕ → ℝ × ℝ | ∀ i : Fin n, (v i.1).1 ≠ 2} =
        ((Finset.range n : Finset ℕ) : Set ℕ).pi fun _ ↦ Prod.fst ⁻¹' {(2 : ℝ)}ᶜ by
          ext v; simp [Fin.forall_iff],
      Measure.infinitePi_pi _ fun _ _ ↦ (measurableSet_singleton (2 : ℝ)).compl.preimage
        measurable_fst,
      Finset.prod_congr rfl fun _ _ ↦ hYS_1, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hq.2.le)]
  have hΔ_n : ∀ n : ℕ,
      μ_Δ {u : ℕ → ℝ≥0 | renewalCountNat (fun k (v : ℕ → ℝ≥0) ↦ v k) t u = n} =
        ENNReal.ofReal (Real.exp (-lam_h * (t : ℝ)) * (lam_h * (t : ℝ)) ^ n / n.factorial) :=
    fun n ↦ by
      let r : ℝ≥0 := ⟨lam_h, hlam.le⟩
      have hlaw := hasLaw_renewalCountNat_poissonMeasure (r := r) (t := t)
        (iIndepFun_eval_infinitePi _) (fun k ↦ hasLaw_eval_infinitePi_nnrealExp hlam k)
      rw [show {u : ℕ → ℝ≥0 | renewalCountNat (fun k (v : ℕ → ℝ≥0) ↦ v k) t u = n} =
          (renewalCountNat (fun k (v : ℕ → ℝ≥0) ↦ v k) t) ⁻¹' {n} from rfl,
        ← Measure.map_apply (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t)
          (measurableSet_singleton n),
        hlaw.map_eq, poissonMeasure_singleton, NNReal.coe_mul, neg_mul]; rfl
  have hP_n : ∀ n : ℕ, (ceP lam_h q φ hφ) (F ∩ {ω | renewalCountNat impatientGap t ω = n}) =
      ENNReal.ofReal (Real.exp (-lam_h * (t : ℝ)) *
        ((lam_h * (t : ℝ) * (1 - q)) ^ n / n.factorial)) := fun n ↦ by
    rw [hslice n, show ceP lam_h q φ hφ = μ_Δ.prod (μ_YS.prod μ_Z) from impatientMeasure_def _ _ _,
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, hΔ_n n, hYS_n n,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [show (lam_h * (t : ℝ) * (1 - q)) ^ n = (lam_h * (t : ℝ)) ^ n * (1 - q) ^ n from
      mul_pow _ _ n]; ring
  have hsum := Real.summable_pow_div_factorial (lam_h * (t : ℝ) * (1 - q))
  change (ceP lam_h q φ hφ) F = _
  rw [hF_union, measure_iUnion hdisj fun n ↦ (measurableSet_all_not_two_before t).inter
    ((measurable_renewalCountNat measurable_impatientGap t) (measurableSet_singleton n))]
  simp_rw [hP_n]
  have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-lam_h * (t : ℝ)) *
      ((lam_h * (t : ℝ) * (1 - q)) ^ n / n.factorial) := fun n ↦ by
    have : 0 ≤ lam_h * (t : ℝ) * (1 - q) := mul_nonneg (mul_nonneg hlam.le t.coe_nonneg)
      (sub_nonneg.mpr hq.2.le)
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left _), hsum.tsum_mul_left _,
    show (∑' n : ℕ, (lam_h * (t : ℝ) * (1 - q)) ^ n / n.factorial) =
        Real.exp (lam_h * (t : ℝ) * (1 - q)) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      exact tsum_congr fun n ↦ by rw [smul_eq_mul, inv_mul_eq_div], ← Real.exp_add]
  congr 2; ring

private lemma measureReal_noEarlyJoinEvent_compl_eq {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) :
    (ceP lam_h q φ hφ).real (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ =
      1 - Real.exp (-lam_h * q) ∧
      0 < (ceP lam_h q φ hφ).real (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  have hEF_ae : noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos =ᵐ[ceP lam_h q φ hφ]
      {ω | ∀ n < renewalCountNat impatientGap 1 ω, (ω.2.1 n).1 ≠ 2} :=
    (baseline_before_one_characterization hlam hq hφ hφ_pos hφ2).mono fun ω hω ↦ by
      simpa [noEarlyJoinEvent_def, ceB] using hω.1
  have hprob : (ceP lam_h q φ hφ).real (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ =
      1 - Real.exp (-lam_h * q) := by
    rw [probReal_compl_eq_one_sub (measurableSet_noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos),
      measureReal_def, measure_congr hEF_ae, prob_all_not_two_before hlam hq hφ 1,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, NNReal.coe_one, mul_one]
  exact ⟨hprob, by rw [hprob, sub_pos, Real.exp_lt_one_iff]; nlinarith [hq.1]⟩

/-! ### Part 3: Post-$t = 1$ Renewal Restart, Integrability, and Remark 9 -/

/-- Post-`t` renewal-restarted sample-space shift map on `ImpatientSpace`. -/
noncomputable def shiftAt (t : ℝ≥0) (ω : ImpatientSpace) : ImpatientSpace :=
  (fun k ↦ renewalRestart impatientGap t k ω,
   fun k ↦ ω.2.1 (renewalCountNat impatientGap t ω + k),
   fun k ↦ ω.2.2 (renewalCountNat impatientGap t ω + k))

theorem shiftAt_def (t : ℝ≥0) (ω : ImpatientSpace) :
    shiftAt t ω =
      (fun k ↦ renewalRestart impatientGap t k ω,
       fun k ↦ ω.2.1 (renewalCountNat impatientGap t ω + k),
       fun k ↦ ω.2.2 (renewalCountNat impatientGap t ω + k)) := by
  rfl

private lemma noEarlyJoinEvent_slices {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) :
    ∃ F : Set ImpatientSpace, noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos =ᵐ[ceP lam_h q φ hφ] F ∧
      (∀ n : ℕ, ∃ (A_Δ : Set (Fin n → ℝ≥0)) (A_YS : Set (Fin n → ℝ × ℝ)) (A_Z : Set (Fin n → ℝ)),
        MeasurableSet A_Δ ∧ MeasurableSet A_YS ∧ MeasurableSet A_Z ∧
          Fᶜ ∩ {ω | renewalCountNat impatientGap 1 ω = n} =
            {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧ renewalCountNat impatientGap 1 ω = n ∧
              (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧ (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z}) := by
  let F : Set ImpatientSpace := {ω | ∀ i < renewalCountNat impatientGap 1 ω, (ω.2.1 i).1 ≠ 2}
  refine ⟨F, (baseline_before_one_characterization hlam hq hφ hφ_pos hφ2).mono fun ω hω ↦
      by simpa [F, noEarlyJoinEvent_def, ceB] using hω.1,
    fun n ↦ ⟨Set.univ, {v | ∃ i : Fin n, (v i).1 = 2}, Set.univ, .univ, ?_, .univ, ?_⟩⟩
  · rw [show {v : Fin n → ℝ × ℝ | ∃ i : Fin n, (v i).1 = 2} =
      ⋃ i : Fin n, {v : Fin n → ℝ × ℝ | (v i).1 = 2} by ext v; simp]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_singleton (2 : ℝ)).preimage (measurable_fst.comp (measurable_pi_apply i))
  · ext ω; simp only [F, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, and_true, not_forall, not_not]
    exact ⟨fun ⟨⟨k, hk, h2⟩, hN⟩ ↦ ⟨hN, ⟨⟨k, hN ▸ hk⟩, h2⟩⟩,
      fun ⟨hN, ⟨i, hi⟩⟩ ↦ ⟨⟨i.1, hN ▸ i.2, hi⟩, hN⟩⟩

private lemma max_sub_add_eq_max_sub {a d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) :
    max (max (a - d₁) 0 - d₂) 0 = max (a - (d₁ + d₂)) 0 := by
  rcases le_total d₁ a with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), show a - d₁ - d₂ = a - (d₁ + d₂) by ring]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_sub, max_eq_right (neg_nonpos.mpr hd₂),
      max_eq_right (sub_nonpos.mpr (by linarith))]

private lemma post_one_step_dynamics {w0 : ℝ} (hw0 : 0 ≤ w0) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (N : ℕ) (hTN : ∀ k < N, τ k ≤ 1) (hT_after : ∀ k, 1 < τ (N + k))
    (hw1 : workloadPath 2 τ u 1 = w0) (hN_lt : 1 < τ N) :
    ∀ k : ℕ, preJumpWorkload 2 τ u (N + k) =
        preJumpWorkload w0 (fun i ↦ τ (N + i) - 1) (fun i ↦ u (N + i)) k ∧
      ∀ t : ℝ≥0, 1 ≤ t → workloadPath 2 τ u t =
        workloadPath w0 (fun i ↦ τ (N + i) - 1) (fun i ↦ u (N + i)) (t - 1) := by
  let τ' : ℕ → ℝ≥0 := fun i ↦ τ (N + i) - 1; let u' : ℕ → ℝ := fun i ↦ u (N + i)
  have hτ'_valid : IsValidArrivalSeq τ' := isValidArrivalSeq_shift_sub hτ N hT_after
  have hbase : ∀ (r : ℝ≥0), 1 ≤ r →
      (N = 0 → max (2 - (r : ℝ)) 0 = max (w0 - ((r : ℝ) - 1)) 0) ∧
      (∀ m, N = m + 1 → max (postJumpWorkload 2 τ u m - ((r : ℝ) - (τ m : ℝ))) 0 =
        max (w0 - ((r : ℝ) - 1)) 0) := fun r hr1 ↦ by
    refine ⟨fun hN0 ↦ ?_, fun m hNm ↦ ?_⟩
    · subst hN0
      have hw1' : workloadPath 2 τ u 1 = 1 := by
        rw [workloadPath_of_lt_first two_pos.le hτ hu (by simpa using hN_lt)]; norm_num
      rw [← hw1, hw1', show 2 - (r : ℝ) = 1 - ((r : ℝ) - 1) by ring]
    · subst hNm
      have h_at_1 : w0 = max (postJumpWorkload 2 τ u m - (1 - (τ m : ℝ))) 0 := by
        rw [← hw1, workloadPath_of_mem_Ico two_pos.le hτ hu (hTN m (Nat.lt_succ_self m)) hN_lt]
        simp
      have hd2 : 0 ≤ (r : ℝ) - 1 := sub_nonneg.mpr <| by
        have := NNReal.coe_le_coe.mpr hr1; norm_num at this; exact this
      rw [h_at_1, max_sub_add_eq_max_sub hd2]; congr 2; ring
  have hbridge : ∀ (r : ℝ≥0), 1 ≤ r → r < τ N →
      workloadPath 2 τ u r = max (w0 - ((r : ℝ) - 1)) 0 := fun r hr1 hrN ↦ by
    cases hN : N with
    | zero => rw [workloadPath_of_lt_first two_pos.le hτ hu (hN ▸ hrN)]; exact (hbase r hr1).1 hN
    | succ m =>
      rw [workloadPath_of_mem_Ico two_pos.le hτ hu ((hTN m (by omega)).trans hr1) (hN ▸ hrN)]
      exact (hbase r hr1).2 m hN
  have hpre : ∀ k : ℕ, preJumpWorkload 2 τ u (N + k) = preJumpWorkload w0 τ' u' k := fun k ↦ by
    induction k with
    | zero =>
      rw [preJumpWorkload_zero,
        show (τ' 0 : ℝ) = (τ N : ℝ) - 1 from by simp [τ', NNReal.coe_sub hN_lt.le]]
      cases hN : N with
      | zero => rw [Nat.add_zero, preJumpWorkload_zero]; exact (hbase (τ 0) (hN ▸ hN_lt).le).1 hN
      | succ m =>
        rw [Nat.add_zero, preJumpWorkload_succ, ← postJumpWorkload_apply]
        exact (hbase (τ (m + 1)) (hN ▸ hN_lt).le).2 m hN
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 from rfl, preJumpWorkload_succ, preJumpWorkload_succ, ih]
      dsimp only [τ', u']
      rw [NNReal.coe_sub (hT_after k).le, NNReal.coe_sub (hT_after (k + 1)).le]; congr 1; ring
  refine fun k ↦ ⟨hpre k, fun t ht ↦ ?_⟩
  cases hm : arrivalCountSeq τ' (t - 1) with
  | zero =>
    have hlt' := (arrivalCountSeq_eq_zero_iff hτ'_valid).mp hm
    have ht_ltN : t < τ N := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub ht] at hlt'
      change (t : ℝ) - 1 < ((τ (N + 0) - 1 : ℝ≥0) : ℝ) at hlt'
      rw [Nat.add_zero, NNReal.coe_sub hN_lt.le] at hlt'; norm_num at hlt'; exact hlt'
    rw [workloadPath_of_lt_first hw0 hτ'_valid (fun i ↦ hu (N + i)) hlt',
      NNReal.coe_sub ht, hbridge t ht ht_ltN]; norm_num
  | succ m =>
    rcases (arrivalCountSeq_eq_succ_iff hτ'_valid).mp hm with ⟨h1', h2'⟩
    have h1 : τ (N + m) ≤ t := by
      rw [← NNReal.coe_le_coe] at h1' ⊢
      rw [NNReal.coe_sub (hT_after m).le, NNReal.coe_sub ht] at h1'; linarith
    have h2 : t < τ (N + m + 1) := by
      rw [← NNReal.coe_lt_coe] at h2' ⊢
      rw [NNReal.coe_sub ht, NNReal.coe_sub (hT_after (m + 1)).le] at h2'
      change (t : ℝ) - 1 < (τ (N + (m + 1)) : ℝ) - 1 at h2'
      rw [show N + m + 1 = N + (m + 1) from Nat.add_assoc N m 1]; linarith
    rw [workloadPath_of_mem_Ico two_pos.le hτ hu h1 h2,
      workloadPath_of_mem_Ico hw0 hτ'_valid (fun i ↦ hu (N + i)) h1' h2',
      postJumpWorkload_apply, postJumpWorkload_apply, hpre m,
      show ((t - 1 : ℝ≥0) : ℝ) - (τ' m : ℝ) = (t : ℝ) - (τ (N + m) : ℝ) by
        rw [NNReal.coe_sub ht, NNReal.coe_sub (hT_after m).le]; ring]

theorem shiftAt_arrival_and_count {ω : ImpatientSpace} (t s : ℝ≥0)
    (hτ : IsValidArrivalSeq (fun n ↦ impatientArrival n ω)) (hpos : ∀ n, 0 < impatientGap n ω)
    (hcount : ∀ r, arrivalCountSeq (fun n ↦ impatientArrival n ω) r =
      renewalCountNat impatientGap r ω) :
    let N := renewalCountNat impatientGap t ω
    (∀ k, impatientArrival k (shiftAt t ω) = impatientArrival (N + k) ω - t) ∧
      (∀ k, t < impatientArrival (N + k) ω) ∧
      IsValidArrivalSeq (fun k ↦ impatientArrival (N + k) ω - t) ∧
      renewalCountNat impatientGap s (shiftAt t ω) =
        arrivalCountSeq (fun k ↦ impatientArrival (N + k) ω - t) s ∧
      IsValidArrivalSeq (fun k ↦ impatientArrival k (shiftAt t ω)) ∧
      (∀ k, 0 < impatientGap k (shiftAt t ω)) ∧
      (∀ r, arrivalCountSeq (fun k ↦ impatientArrival k (shiftAt t ω)) r =
        renewalCountNat impatientGap r (shiftAt t ω)) := by
  intro N
  have hgt : ∀ k, t < impatientArrival (N + k) ω := fun k ↦
    (hcount t ▸ lt_tau_arrivalCountSeq hτ t).trans_le
      (hτ.strictMono.monotone (Nat.le_add_right N k))
  have harr : ∀ k, impatientArrival k (shiftAt t ω) = impatientArrival (N + k) ω - t := fun k ↦ by
    induction k with
    | zero =>
      rw [impatientArrival_def, arrival_succ, arrival_zero, zero_add, impatientGap_apply]
      change renewalRestart impatientGap t 0 ω = impatientArrival (N + 0) ω - t
      rw [renewalRestart_zero, renewalExcess_def, Nat.add_zero, arrival_def,
        impatientArrival_eq_sum]; simp [impatientGap_apply, N]
    | succ k ih =>
      rw [impatientArrival_eq_sum, Finset.sum_range_succ,
        show ∑ i ∈ Finset.range (k + 1), (shiftAt t ω).1 i =
          impatientArrival k (shiftAt t ω) by simp [impatientArrival_eq_sum], ih]
      change impatientArrival (N + k) ω - t + renewalRestart impatientGap t (k + 1) ω = _
      rw [renewalRestart_succ]
      have hsucc : impatientArrival (N + (k + 1)) ω =
          impatientArrival (N + k) ω + impatientGap (N + k + 1) ω := by
        simp only [impatientArrival_eq_sum, impatientGap_apply, Nat.add_assoc]
        exact Finset.sum_range_succ _ _
      rw [hsucc, tsub_add_eq_add_tsub (hgt k).le]
  have hτ'_valid := isValidArrivalSeq_shift_sub hτ N hgt
  have hpos_shift : ∀ k, 0 < impatientGap k (shiftAt t ω) := fun k ↦ by
    cases k with
    | zero =>
      rw [impatientGap_apply]; change 0 < renewalRestart impatientGap t 0 ω
      rw [renewalRestart_zero, renewalExcess_def]
      have h0 := hgt 0; rw [Nat.add_zero, impatientArrival_def] at h0; exact tsub_pos_of_lt h0
    | succ k =>
      rw [impatientGap_apply]; change 0 < renewalRestart impatientGap t (k + 1) ω
      rw [renewalRestart_succ]; exact hpos _
  have htend_shift : Tendsto (fun n ↦ arrival impatientGap n (shiftAt t ω)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    rcases tendsto_atTop_atTop.mp hτ'_valid.tendsto_atTop b with ⟨M, hM⟩
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show arrival impatientGap (m + 1) (shiftAt t ω) = impatientArrival m (shiftAt t ω) by
      rw [impatientArrival_def, arrival_def], harr m]
    exact hM m (by omega)
  have hcnt : ∀ r, renewalCountNat impatientGap r (shiftAt t ω) =
      arrivalCountSeq (fun k ↦ impatientArrival (N + k) ω - t) r := fun r ↦ by
    rw [← arrivalCountSeq_arrival_eq_renewalCountNat hpos_shift htend_shift r]
    exact congrArg (fun f ↦ arrivalCountSeq f r) (funext fun k ↦ by
      have hk := harr k; rwa [impatientArrival_def] at hk)
  refine ⟨harr, hgt, hτ'_valid, hcnt s, ?_, hpos_shift, fun r ↦ ?_⟩
  · rw [show (fun k ↦ impatientArrival k (shiftAt t ω)) = fun k ↦ impatientArrival (N + k) ω - t
      from funext harr]; exact hτ'_valid
  · rw [hcnt r, show (fun k ↦ impatientArrival k (shiftAt t ω)) =
      fun k ↦ impatientArrival (N + k) ω - t from funext harr]

theorem post_one_model_dynamics {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    {ω : ImpatientSpace} (hτ : IsValidArrivalSeq (fun n ↦ impatientArrival n ω))
    (hpos : ∀ n, 0 < impatientGap n ω)
    (hcount : ∀ r,
      arrivalCountSeq (fun n ↦ impatientArrival n ω) r = renewalCountNat impatientGap r ω)
    (hS : ∀ n, (ω.2.1 n).2 = φ (ω.2.1 n).1)
    (hBS : ∀ n, 0 < (ceB lam_h hlam q hq φ hφ hφ_pos).S n ω)
    (hCS : ∀ n, 0 < (ceC lam_h hlam q hq φ hφ hφ_pos).S n ω) :
    let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
    let N := renewalCountNat impatientGap 1 ω
    let τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
    IsValidArrivalSeq τ' ∧ (∀ k, 1 < impatientArrival (N + k) ω) ∧
      (∀ wB : ℝ, 0 ≤ wB → B.workload ω 1 = wB →
        (∀ k, preJumpWorkload 2 (fun i ↦ B.T i ω) (fun i ↦ B.jump i ω) (N + k) =
          preJumpWorkload wB τ' (fun i ↦ B.jump (N + i) ω) k) ∧
        B.workload ω 2 = workloadPath wB τ' (fun i ↦ B.jump (N + i) ω) 1 ∧
        (∀ k, B.jump (N + k) ω = if decide (preJumpWorkload wB τ' (fun i ↦ B.jump (N + i) ω) k ≤
          (ω.2.1 (N + k)).1) then φ (ω.2.1 (N + k)).1 else 0)) ∧
      (∀ wC : ℝ, 0 ≤ wC → C.workload ω 1 = wC → (∀ k, 1 < B.T (N + k) ω → C.J (N + k) ω = true) →
        (∀ k, preJumpWorkload 2 (fun i ↦ C.T i ω) (fun i ↦ C.jump i ω) (N + k) =
          preJumpWorkload wC τ' (fun i ↦ C.jump (N + i) ω) k) ∧
        C.workload ω 2 = workloadPath wC τ' (fun i ↦ C.jump (N + i) ω) 1 ∧
        (∀ k, C.jump (N + k) ω = if decide (preJumpWorkload wC τ' (fun i ↦ C.jump (N + i) ω) k ≤
          (ω.2.1 (N + k)).1) then φ (ω.2.1 (N + k)).1 else 0)) := by
  intro B C N τ'
  have hsh := shiftAt_arrival_and_count 1 1 hτ hpos hcount
  have hT_eq : (fun k ↦ B.T k ω) = fun k ↦ impatientArrival k ω := by simp [B, ceB]
  have hCT_eq : (fun k ↦ C.T k ω) = fun k ↦ impatientArrival k ω := by simp [C, ceC]
  have hT'_eq : (fun i ↦ B.T (N + i) ω - 1) = τ' := funext fun i ↦ by rw [congrFun hT_eq (N + i)]
  have hCT'_eq : (fun i ↦ C.T (N + i) ω - 1) = τ' := funext fun i ↦ by rw [congrFun hCT_eq (N + i)]
  refine ⟨hsh.2.2.1, hsh.2.1, fun wB hwB hBW1 ↦ ?_, fun wC hwC hCW1 hCJ ↦ ?_⟩
  · have hpostB := post_one_step_dynamics hwB (hT_eq ▸ hτ) (fun k ↦ B.jump_nonneg k ω) N
      (fun k hk ↦ (lt_arrivalCountSeq_iff (hT_eq ▸ hτ)).mp ((hT_eq ▸ hcount 1) ▸ hk))
      (fun k ↦ by rw [congrFun hT_eq (N + k)]; exact hsh.2.1 k)
      (by rwa [← BaselineModel.workload_apply]) (by rw [congrFun hT_eq N]; exact hsh.2.1 0)
    refine ⟨fun k ↦ by rw [(hpostB k).1, hT'_eq], ?_, fun k ↦ ?_⟩
    · rw [BaselineModel.workload_apply, (hpostB 0).2 2 one_le_two, hT'_eq,
        show (2 : ℝ≥0) - 1 = 1 from by rw [← NNReal.coe_inj, NNReal.coe_sub one_le_two]; norm_num]
    · have hb := ceB_joinDec hlam hq hφ hφ_pos (N + k) ω
      rw [show preJumpWorkload 2 (fun i ↦ B.T i ω) (fun i ↦ B.jump i ω) (N + k) =
        preJumpWorkload wB τ' (fun i ↦ B.jump (N + i) ω) k by rw [(hpostB k).1, hT'_eq]] at hb
      rw [BaselineModel.jump_apply, hb, max_eq_left (hBS (N + k)).le,
        show B.S (N + k) ω = (ω.2.1 (N + k)).2 by simp [B, ceB], hS (N + k)]
  · have hpostC := post_one_step_dynamics hwC (hCT_eq ▸ hτ) (fun k ↦ C.jump_nonneg k ω) N
      (fun k hk ↦ (lt_arrivalCountSeq_iff (hCT_eq ▸ hτ)).mp ((hCT_eq ▸ hcount 1) ▸ hk))
      (fun k ↦ by rw [congrFun hCT_eq (N + k)]; exact hsh.2.1 k)
      (by rwa [← ControlledModel.workload_apply]) (by rw [congrFun hCT_eq N]; exact hsh.2.1 0)
    refine ⟨fun k ↦ by rw [(hpostC k).1, hCT'_eq], ?_, fun k ↦ ?_⟩
    · rw [ControlledModel.workload_apply, (hpostC 0).2 2 one_le_two, hCT'_eq,
        show (2 : ℝ≥0) - 1 = 1 from by rw [← NNReal.coe_inj, NNReal.coe_sub one_le_two]; norm_num]
    · have hc := ceC_joinDec hlam hq hφ hφ_pos (N + k) ω
      rw [show preJumpWorkload 2 (fun i ↦ C.T i ω) (fun i ↦ C.jump i ω) (N + k) =
        preJumpWorkload wC τ' (fun i ↦ C.jump (N + i) ω) k by rw [(hpostC k).1, hCT'_eq]] at hc
      have hCJk : C.J (N + k) ω = true :=
        hCJ k (by rw [congrFun hT_eq (N + k)]; exact hsh.2.1 k)
      rw [ControlledModel.jump_apply, hc, hCJk, Bool.and_true, max_eq_left (hCS (N + k)).le,
        show C.S (N + k) ω = (ω.2.1 (N + k)).2 by simp [C, ceC], hS (N + k)]

private lemma ae_eq_on_noEarlyJoinEvent {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) :
    ∀ᵐ ω ∂ceP lam_h q φ hφ, ω ∈ noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos →
      (ceB lam_h hlam q hq φ hφ hφ_pos).workload ω 2 =
        (ceC lam_h hlam q hq φ hφ hφ_pos).workload ω 2 := by
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  filter_upwards [ae_good_paths hlam hq hφ hφ_pos,
    baseline_before_one_characterization hlam hq hφ hφ_pos hφ2] with ω hω hchar hE
  rcases hω with ⟨hτ, hpos, hcount, _, hS, _, _, _, hBS, hCS⟩
  rcases hchar.2.1 (by simpa [noEarlyJoinEvent_def, B, ceB] using hE) with ⟨hBW1, hCW1, hCJ⟩
  rcases post_one_model_dynamics hlam hq hφ hφ_pos hτ hpos hcount hS hBS hCS with
    ⟨_, _, hB_dyn, hC_dyn⟩
  rcases hB_dyn 1 zero_le_one hBW1 with ⟨_, hBW2, hBu⟩
  rcases hC_dyn 1 zero_le_one hCW1 (fun k hk ↦ hCJ (renewalCountNat impatientGap 1 ω + k) hk) with
    ⟨_, hCW2, hCu⟩
  let N := renewalCountNat impatientGap 1 ω
  let τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
  have hjump_eq : ∀ k : ℕ, B.jump (N + k) ω = C.jump (N + k) ω := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [hBu k, hCu k, preJumpWorkload_congr 1 (fun _ _ ↦ rfl) ih]
  rw [hBW2, hCW2, funext hjump_eq]

theorem integrable_workload_at_two {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    {M : ℝ} (hM1 : φ 1 ≤ M) (hM2 : φ 2 ≤ M) :
    Integrable (fun ω ↦ (ceB lam_h hlam q hq φ hφ hφ_pos).workload ω 2) (ceP lam_h q φ hφ) ∧
      Integrable (fun ω ↦ (ceC lam_h hlam q hq φ hφ hφ_pos).workload ω 2) (ceP lam_h q φ hφ) := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  have hbound : ∀ᵐ ω ∂ceP lam_h q φ hφ,
      B.workload ω 2 ≤ 2 + max 2 M ∧ C.workload ω 2 ≤ 2 + max 2 M := by
    filter_upwards [ae_good_paths hlam hq hφ hφ_pos] with ω hω
    rcases hω with ⟨hτ, _, _, hY, hS, _, _, _, hBS, hCS⟩
    have hM_nn : 0 ≤ M := (hφ_pos 1).le.trans hM1
    have hS_le : ∀ k, (ω.2.1 k).2 ≤ M := fun k ↦ by
      rw [hS k]; rcases hY k with h1 | h2 <;> [rwa [h1]; rwa [h2]]
    have hY_le : ∀ k, (ω.2.1 k).1 ≤ 2 := fun k ↦ by rcases hY k with h1 | h2 <;> linarith
    have hgen : ∀ (τ : ℕ → ℝ≥0) (u : ℕ → ℝ) (join : ℕ → Bool), IsValidArrivalSeq τ →
        (∀ k, 0 ≤ u k) → (∀ k, join k = true → preJumpWorkload 2 τ u k ≤ 2) →
        (∀ k, u k = if join k then (ω.2.1 k).2 else 0) →
        workloadPath 2 τ u 2 ≤ 2 + max 2 M := fun τ u join hτ' hu' hpre_join hu_eq ↦ by
      have hpre_le : ∀ k, preJumpWorkload 2 τ u k ≤ 2 + M := fun k ↦ by
        induction k with
        | zero =>
          rw [preJumpWorkload_zero]; have := NNReal.coe_nonneg (τ 0)
          exact max_le (by linarith) (by linarith)
        | succ m ih =>
          rw [preJumpWorkload_succ]; refine max_le ?_ (by linarith)
          have hd : 0 ≤ (τ (m + 1) : ℝ) - (τ m : ℝ) :=
            sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ'.strictMono (lt_add_one m)).le)
          by_cases hjm : join m = true
          · have := hpre_join m hjm; have : u m ≤ M := by rw [hu_eq m, hjm]; simp [hS_le m]
            linarith
          · have hum0 : u m = 0 := by rw [hu_eq m, Bool.eq_false_iff.mpr hjm]; simp
            linarith
      have hpost_le : ∀ k, postJumpWorkload 2 τ u k ≤ 2 + M := fun k ↦ by
        by_cases hj : join k = true
        · rw [postJumpWorkload_apply, hu_eq k, hj]; simp only [↓reduceIte]
          exact add_le_add (hpre_join k hj) (hS_le k)
        · rw [postJumpWorkload_apply, hu_eq k, Bool.eq_false_iff.mpr hj]; simpa using hpre_le k
      cases hk : arrivalCountSeq τ 2 with
      | zero =>
        rw [workloadPath_of_lt_first two_pos.le hτ' hu' ((arrivalCountSeq_eq_zero_iff hτ').mp hk)]
        norm_num; positivity
      | succ m =>
        rcases (arrivalCountSeq_eq_succ_iff hτ').mp hk with ⟨h1, h2⟩
        rw [workloadPath_of_mem_Ico two_pos.le hτ' hu' h1 h2]
        have hm2 : (τ m : ℝ) ≤ ((2 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h1; norm_num at hm2
        exact max_le ((sub_le_self _ (sub_nonneg.mpr hm2)).trans
          ((hpost_le m).trans (by linarith [le_max_right 2 M]))) (by positivity)
    have hT_eq : (fun k ↦ B.T k ω) = fun k ↦ impatientArrival k ω := by simp [B, ceB]
    have hCT_eq : (fun k ↦ C.T k ω) = fun k ↦ impatientArrival k ω := by simp [C, ceC]
    refine ⟨?_, ?_⟩
    · rw [BaselineModel.workload_apply]
      refine hgen _ _ (fun k ↦ B.joinDec k ω) (hT_eq ▸ hτ) (fun k ↦ B.jump_nonneg k ω)
        (fun k hk ↦ ?_) fun k ↦ by
          rw [BaselineModel.jump_apply, max_eq_left (hBS k).le]; simp [B, ceB]
      rw [ceB_joinDec, decide_eq_true_eq] at hk; exact hk.trans (hY_le k)
    · rw [ControlledModel.workload_apply]
      refine hgen _ _ (fun k ↦ C.joinDec k ω && C.J k ω) (hCT_eq ▸ hτ)
        (fun k ↦ C.jump_nonneg k ω) (fun k hk ↦ ?_) fun k ↦ by
          rw [ControlledModel.jump_apply, max_eq_left (hCS k).le]; simp [C, ceC]
      have hk1 : C.joinDec k ω = true := (Bool.and_eq_true _ _ |>.mp hk).1
      rw [ceC_joinDec, decide_eq_true_eq] at hk1; exact hk1.trans (hY_le k)
  refine ⟨Integrable.of_bound
      ((SkorokhodSpace.measurable_eval 2).comp B.measurable_workload).aestronglyMeasurable
      (2 + max 2 M) (hbound.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          rw [BaselineModel.workload_apply]; exact workloadPath_nonneg two_pos.le _ _ _)]
        exact hω.1),
    Integrable.of_bound
      ((SkorokhodSpace.measurable_eval 2).comp C.measurable_workload).aestronglyMeasurable
      (2 + max 2 M) (hbound.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          rw [ControlledModel.workload_apply]; exact workloadPath_nonneg two_pos.le _ _ _)]
        exact hω.2)⟩

theorem not_effective_of_compl_integral_lt {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) {M : ℝ} (hM1 : φ 1 ≤ M) (hM2 : φ 2 ≤ M)
    (hlt : ∫ ω in (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ,
        (ceB lam_h hlam q hq φ hφ hφ_pos).workload ω 2 ∂ceP lam_h q φ hφ <
      ∫ ω in (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ,
        (ceC lam_h hlam q hq φ hφ hφ_pos).workload ω 2 ∂ceP lam_h q φ hφ) :
    ∫ ω, (ceB lam_h hlam q hq φ hφ hφ_pos).workload ω 2 ∂ceP lam_h q φ hφ <
        ∫ ω, (ceC lam_h hlam q hq φ hφ hφ_pos).workload ω 2 ∂ceP lam_h q φ hφ ∧
      ¬ IsEffectivePolicy (ceB lam_h hlam q hq φ hφ hφ_pos)
        (ceC lam_h hlam q hq φ hφ hφ_pos) ∧
      ¬ IsInitiallyBusyPeriodEffective (ceB lam_h hlam q hq φ hφ hφ_pos)
        (ceC lam_h hlam q hq φ hφ hφ_pos) := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let P := ceP lam_h q φ hφ; let E := noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  have hE_meas := measurableSet_noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos
  rcases integrable_workload_at_two hlam hq hφ hφ_pos hM1 hM2 with ⟨hB_int, hC_int⟩
  have hE_eq := setIntegral_congr_ae hE_meas (ae_eq_on_noEarlyJoinEvent hlam hq hφ hφ_pos hφ2)
  have hW_lt : ∫ ω, B.workload ω 2 ∂P < ∫ ω, C.workload ω 2 ∂P := by
    have hB_sp := integral_add_compl hE_meas hB_int; have hC_sp := integral_add_compl hE_meas hC_int
    dsimp only [P, E, B, C] at hE_eq hB_sp hC_sp hlt ⊢; linarith
  have hstop_two : ∀ (τ : ℕ → ℝ≥0) (u : ℕ → ℝ), IsValidArrivalSeq τ → (∀ k, 0 ≤ u k) →
      stopAtZeroMap (workloadPath 2 τ u) 2 = workloadPath 2 τ u 2 := fun τ u hτ hu ↦ by
    have hhit : ((2 : ℝ≥0) : ℝ≥0∞) ≤ zeroHitTime (workloadPath 2 τ u) := by
      rw [le_zeroHitTime_iff_forall_lt_pos]; intro s hs
      have hge := (workloadPath_apply_of_valid two_pos.le hτ hu s).symm ▸
        rawWorkload_ge_sub two_pos.le hτ hu s
      have hs2 : (s : ℝ) < 2 := NNReal.coe_lt_coe.mpr hs; linarith
    rw [stopAtZeroMap_workloadPath_apply two_pos.le 2]; split_ifs with htop
    · rfl
    · rw [min_eq_left (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]; exact hhit)]
  have hstop_B : ∀ᵐ ω ∂B.P, B.stoppedWorkload ω 2 = B.workload ω 2 := B.hT_valid.mono fun ω hτ ↦ by
    rw [BaselineModel.stoppedWorkload_eq, BaselineModel.workload_apply]
    exact hstop_two _ _ hτ fun k ↦ B.jump_nonneg k ω
  have hstop_C : ∀ᵐ ω ∂C.P, C.stoppedWorkload ω 2 = C.workload ω 2 := C.hT_valid.mono fun ω hτ ↦ by
    rw [ControlledModel.stoppedWorkload_eq, ControlledModel.workload_apply]
    exact hstop_two _ _ hτ fun k ↦ C.jump_nonneg k ω
  have hV_lt' : ∫ ω, B.stoppedWorkload ω 2 ∂B.P < ∫ ω, C.stoppedWorkload ω 2 ∂C.P := by
    rw [integral_congr_ae hstop_B, integral_congr_ae hstop_C,
      show B.P = P by simp [B, ceB, P, ceP], show C.P = P by simp [C, ceC, P, ceP]]; exact hW_lt
  have hV_not_eff : ¬ IsInitiallyBusyPeriodEffective B C := by
    intro heff; rw [isInitiallyBusyPeriodEffective_iff] at heff
    have hB_V_int : Integrable (fun w : SkorokhodSpace ℝ ↦ w 2) (B.P.map B.stoppedWorkload) :=
      (integrable_map_measure (SkorokhodSpace.measurable_eval 2).aestronglyMeasurable
        B.measurable_stoppedWorkload.aemeasurable).mpr
        ((by simpa [B, ceB, ceP] using hB_int : Integrable (fun ω ↦ B.workload ω 2) B.P).congr
          (hstop_B.mono fun _ h ↦ h.symm))
    have hC_V_int : Integrable (fun w : SkorokhodSpace ℝ ↦ w 2) (C.P.map C.stoppedWorkload) :=
      (integrable_map_measure (SkorokhodSpace.measurable_eval 2).aestronglyMeasurable
        C.measurable_stoppedWorkload.aemeasurable).mpr
        ((by simpa [C, ceC, ceP] using hC_int : Integrable (fun ω ↦ C.workload ω 2) C.P).congr
          (hstop_C.mono fun _ h ↦ h.symm))
    have hle := heff.integral_le (SkorokhodSpace.measurable_eval 2)
      (SkorokhodSpace.monotone_eval 2) hC_V_int hB_V_int
    rw [integral_map C.measurable_stoppedWorkload.aemeasurable
        (SkorokhodSpace.measurable_eval 2).aestronglyMeasurable,
      integral_map B.measurable_stoppedWorkload.aemeasurable
        (SkorokhodSpace.measurable_eval 2).aestronglyMeasurable] at hle
    exact not_lt_of_ge hle hV_lt'
  exact ⟨hW_lt, fun heff ↦ hV_not_eff heff.isInitiallyBusyPeriodEffective, hV_not_eff⟩

theorem shiftAt_compl_event_prob {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) {A : Set ImpatientSpace} (hA : MeasurableSet A) :
    MeasurableSet ((noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ ∩ shiftAt 1 ⁻¹' A) ∧
      (ceP lam_h q φ hφ) ((noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ ∩ shiftAt 1 ⁻¹' A) =
        (ceP lam_h q φ hφ) (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ *
          (ceP lam_h q φ hφ) A := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let P := ceP lam_h q φ hφ; let E := noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos
  rcases noEarlyJoinEvent_slices hlam hq hφ hφ_pos hφ2 with ⟨F, hEF, hFc_slices⟩
  have hshift := indepFun_and_hasLaw_renewalRestart_shifted_of_slices lam_h hlam (twoTypeMeasure q)
    (detServiceKernel φ hφ) 1 Fᶜ hFc_slices
  have hcongr_inter : (Eᶜ ∩ shiftAt 1 ⁻¹' A : Set ImpatientSpace) =ᵐ[P]
      (Fᶜ ∩ shiftAt 1 ⁻¹' A : Set ImpatientSpace) := by
    filter_upwards [hEF.compl] with ω hω
    simpa [Set.mem_inter_iff, Set.mem_preimage] using and_congr_left' hω
  refine ⟨(measurableSet_noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos).compl.inter (hshift.1 hA),
    ?_⟩
  change P (Eᶜ ∩ shiftAt 1 ⁻¹' A) = P Eᶜ * P A
  rw [measure_congr hcongr_inter, measure_congr hEF.compl]; exact hshift.2.2.2 hA

theorem prob_first_in_interval_type {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (s : ℝ≥0) :
    (ceP lam_h q φ hφ) {ω : ImpatientSpace | ω.1 0 < s ∧ (ω.2.1 0).1 = 1} =
      ENNReal.ofReal ((1 - Real.exp (-lam_h * (s : ℝ))) * (1 - q)) := by
  rcases ce_probs hlam hq hφ with ⟨_, _, _, _, _⟩
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ
  have hset : {ω : ImpatientSpace | ω.1 0 < s ∧ (ω.2.1 0).1 = 1} =
      ({u : ℕ → ℝ≥0 | u 0 < s}) ×ˢ
        (({v : ℕ → ℝ × ℝ | (v 0).1 = 1}) ×ˢ (Set.univ : Set (ℕ → ℝ))) := by ext ⟨u, v, w⟩; simp
  have hΔ0 : (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h) {u : ℕ → ℝ≥0 | u 0 < s} =
      ENNReal.ofReal (1 - Real.exp (-lam_h * (s : ℝ))) := by
    have : IsProbabilityMeasure (expMeasure lam_h) := isProbabilityMeasure_expMeasure hlam
    rw [show {u : ℕ → ℝ≥0 | u 0 < s} = (fun u : ℕ → ℝ≥0 ↦ u 0) ⁻¹' Set.Iio s from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio,
      Measure.infinitePi_map_eval (fun _ ↦ nnrealExpMeasure lam_h) 0, nnrealExpMeasure_def,
      Measure.map_apply measurable_real_toNNReal measurableSet_Iio]
    have hpre : Real.toNNReal ⁻¹' Set.Iio s =ᵐ[expMeasure lam_h] Set.Iio (s : ℝ) :=
      (ae_pos_expMeasure lam_h).mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iio, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.le]
    have hcomp := measure_compl (μ := expMeasure lam_h)
      (measurableSet_Ici (a := (s : ℝ))) (measure_ne_top _ _)
    rw [measure_univ, Set.compl_Ici] at hcomp
    have hIci : expMeasure lam_h (Set.Ici (s : ℝ)) = expMeasure lam_h (Set.Ioi (s : ℝ)) := by
      rw [show Set.Ici (s : ℝ) = Set.Ioi (s : ℝ) ∪ {(s : ℝ)} by
          ext x; simp [le_iff_lt_or_eq, eq_comm],
        measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
          (measurableSet_singleton _), expMeasure_singleton_zero, add_zero]
    rw [measure_congr hpre, hcomp, hIci, measure_Ioi_expMeasure hlam (s : ℝ)]
    simp [NNReal.coe_nonneg s, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
      neg_mul]
  have hYS0 : μ_YS {v : ℕ → ℝ × ℝ | (v 0).1 = 1} = ENNReal.ofReal (1 - q) := by
    have hm0 : Measurable (fun v : ℕ → ℝ × ℝ ↦ v 0) := measurable_pi_apply 0
    have hpre1 : {v : ℕ → ℝ × ℝ | (v 0).1 = 1} =
        (fun v : ℕ → ℝ × ℝ ↦ v 0) ⁻¹' ({(1 : ℝ)} ×ˢ Set.univ) := by ext v; simp
    rw [hpre1, ← Measure.map_apply hm0 ((measurableSet_singleton (1 : ℝ)).prod MeasurableSet.univ),
      Measure.infinitePi_map_eval (fun _ ↦ twoTypeMeasure q ⊗ₘ detServiceKernel φ hφ) 0,
      Measure.compProd_apply_prod (measurableSet_singleton (1 : ℝ)) MeasurableSet.univ]
    simp_rw [show ∀ y : ℝ, detServiceKernel φ hφ y Set.univ = 1 from fun _ ↦ measure_univ,
      setLIntegral_one, twoTypeMeasure_singleton_one hq]
  rw [hset, ceP, impatientMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    hΔ0, hYS0, ← ENNReal.ofReal_mul (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg s])))]

theorem setIntegral_ge_const_mul_prob_subset {P : Measure ImpatientSpace}
    [IsProbabilityMeasure P] {f : ImpatientSpace → ℝ} {S E₀ : Set ImpatientSpace} {c : ℝ}
    (hE₀ : MeasurableSet E₀) (hf_int : Integrable f P)
    (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (hSub : E₀ ⊆ S) (hc_ge : ∀ᵐ ω ∂P, ω ∈ E₀ → c ≤ f ω) :
    c * P.real E₀ ≤ ∫ ω in S, f ω ∂P := by
  have h1 : ∫ ω in E₀, c ∂P ≤ ∫ ω in E₀, f ω ∂P :=
    setIntegral_mono_ae_restrict (integrableOn_const (C := c) (hs := (measure_lt_top P E₀).ne))
      hf_int.integrableOn <| by
      filter_upwards [ae_restrict_mem hE₀, ae_restrict_of_ae hc_ge] with ω hωE hcf; exact hcf hωE
  have h2 : ∫ ω in E₀, f ω ∂P ≤ ∫ ω in S, f ω ∂P :=
    setIntegral_mono_set hf_int.integrableOn (ae_restrict_of_ae hf_nn)
      (Filter.Eventually.of_forall fun _ h ↦ hSub h)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; exact h1.trans h2

end CommonSetup

/-- Exact probability of $E^c$ (at least one Type-2 customer joins during $[0, 1]$), equal to
$1 - e^{-\lambda_h q} > 0$ (`SyS.tex`, §4.3, lines 1030–1128). -/
theorem measureReal_noEarlyJoinEvent_compl {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) :
    let _ := isProbabilityMeasure_twoTypeMeasure hq
    let _ := isMarkovKernel_detServiceKernel φ hφ
    let P := impatientMeasure lam_h (twoTypeMeasure q) (detServiceKernel φ hφ)
    P.real (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ = 1 - Real.exp (-lam_h * q) ∧
      0 < P.real (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ :=
  measureReal_noEarlyJoinEvent_compl_eq hlam hq hφ hφ_pos hφ2


end Papers.arxiv_2607_29439

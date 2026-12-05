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

public import Papers.arxiv_2607_29439.CouplingValidity
public import Papers.arxiv_2607_29439.StateDependentQueue

/-!
# Section 5.3 Stability of State-Dependent `M_{ℓ,w}/G/1+H` Queues

Completes Section 5.3 (, `SyS.tex`, lines 1372–1417) of
`arXiv:2607.29439v1` under standard Lean axioms:
1. Lewis–Shedler thinning acceptance-probability law (`StateDepImpatientQueue.thinning_prob_eq`),
   exercising `StateDepImpatientQueue.hlam_bounds`.
2. Application of Theorem 3 (`isInitiallyBusyPeriodEffective_of_typeIndep` /
   `lintegral_hitZero_le_of_typeIndep`) and Equation (5) (,
   `SyS.tex`, line 1409) to `Q : StateDepImpatientQueue`, proving
   `StateDepImpatientQueue.isInitiallyBusyPeriodEffective`,
   `StateDepImpatientQueue.lintegral_hitZero_le_baseline`,
   `StateDepImpatientQueue.exists_linear_bound_lintegral_hitZero_of_drift`, and
   `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_drift` (including both the `H {⊤}` and
   `y ↑ ∞` tail-limit forms of the drift condition).
3. Unconditional stability of the initially empty `M_{ℓ,w}/G/1+H` queue (`SyS.tex`, lines 1377,
   1391, 1406–1413): finiteness of the `G`-integrated expected initial busy period (`< ⊤`) and
   finite expected regenerative cycle length for time-homogeneous `0 < lam 0 0` (`ofHomogRate`).

## Main declarations

- `StateDepImpatientQueue.thinning_prob_eq`
- `StateDepImpatientQueue.isInitiallyBusyPeriodEffective`,
  `StateDepImpatientQueue.lintegral_hitZero_le_baseline`
- `StateDepImpatientQueue.exists_linear_bound_lintegral_hitZero_of_drift`,
  `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_drift`,
  `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_tailLimit_drift`
- `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift`,
  `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_tailLimit_drift`,
  `lintegral_emptyQueue_cycleLength_lt_top_of_drift`

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Section 5.3 thinning step (`SyS.tex`, lines 1393–1404): `StateDepImpatientQueue.thinning_prob_eq`.
- Section 5.3 application of Theorem 3 + eq. (5) (, `SyS.tex`,
  lines 1389–1413): `StateDepImpatientQueue.isInitiallyBusyPeriodEffective`,
  `StateDepImpatientQueue.lintegral_hitZero_le_baseline`,
  `StateDepImpatientQueue.exists_linear_bound_lintegral_hitZero_of_drift`,
  `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_drift`,
  `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_tailLimit_drift`.
- Initially empty `M_{ℓ,w}/G/1+H` queue first busy period & regenerative cycle (`SyS.tex`,
  lines 1377, 1389–1413): `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift`,
  `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_tailLimit_drift`,
  `lintegral_emptyQueue_cycleLength_lt_top_of_drift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Part 1: Lewis–Shedler Acceptance Law and Busy-Period Dominance (`Theorem 3`) -/

namespace StateDepImpatientQueue

/-- Exact thinning retention probability on the unit uniform randomizer `Z ~ U(0, 1)`: using
`Q.hlam_bounds`, for any `t ℓ w`, `lam t ℓ w / lam_h ∈ [0, 1]` and hence
`uniformMeasure 0 1 {z | z ≤ Q.lam t ℓ w / Q.lam_h} = ENNReal.ofReal (Q.lam t ℓ w / Q.lam_h)`
(`SyS.tex`, lines 1400–1404). -/
theorem thinning_prob_eq (Q : StateDepImpatientQueue) (t : ℝ≥0) (l : ℕ) (w : ℝ≥0) :
    TauCeti.Probability.uniformMeasure 0 1 {z : ℝ | z ≤ Q.lam t l w / Q.lam_h} =
      ENNReal.ofReal (Q.lam t l w / Q.lam_h) := by
  have hb := Q.hlam_bounds t l w
  have h0 : 0 ≤ Q.lam t l w / Q.lam_h := div_nonneg hb.1 Q.hlam_pos.le
  have h1 : Q.lam t l w / Q.lam_h ≤ 1 := (div_le_one Q.hlam_pos).mpr hb.2
  rw [TauCeti.Probability.uniformMeasure_apply,
    show {z : ℝ | z ≤ Q.lam t l w / Q.lam_h} ∩ Set.Ioc 0 1 =
      Set.Ioc 0 (Q.lam t l w / Q.lam_h) by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      exact ⟨fun ⟨hz, h0z, _⟩ ↦ ⟨h0z, hz⟩, fun ⟨h0z, hz⟩ ↦ ⟨hz, h0z, hz.trans h1⟩⟩,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, sub_zero]

/-- By Theorem 3 (`isInitiallyBusyPeriodEffective_of_typeIndep`), every state-dependent
`StateDepImpatientQueue` (including time-varying arrival rates) is initially busy-period effective
relative to the homogeneous `M/G/1+H` baseline queue of rate `Q.lam_h` (`SyS.tex`, lines
1406–1407). -/
theorem isInitiallyBusyPeriodEffective (Q : StateDepImpatientQueue) :
    IsInitiallyBusyPeriodEffective Q.toBaselineModel Q.toControlledModel :=
  isInitiallyBusyPeriodEffective_of_typeIndep Q.toBaselineModel Q.toControlledModel
    Q.hasSameArrivalLaw (isTypeIndepKernel_const Q.G)

/-- Expected initial busy period of `Q.toControlledModel` is bounded above by that of the
dominating homogeneous baseline `Q.toBaselineModel` (`SyS.tex`, lines 1406–1407). -/
theorem lintegral_hitZero_le_baseline (Q : StateDepImpatientQueue) :
    ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P ≤
      ∫⁻ ω, Q.toBaselineModel.hitZero ω ∂Q.toBaselineModel.P :=
  lintegral_hitZero_le_of_typeIndep Q.toBaselineModel Q.toControlledModel Q.hasSameArrivalLaw
    (isTypeIndepKernel_const Q.G)

/-- Linear-in-`x` expected busy-period bound for `Q.toControlledModel` (`SyS.tex`, lines
1389–1413): there exist `A, B_const : ℝ≥0` depending only on `(lam_h, G, H)` (not on `lam` or
`x`) such that under `lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1`,
`∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P ≤ ENNReal.ofReal (A * Q.x + B_const)`.
-/
theorem exists_linear_bound_lintegral_hitZero_of_drift {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) :
    ∃ (A B_const : ℝ≥0), ∀ (Q : StateDepImpatientQueue),
      Q.lam_h = lam_h → Q.G = G → Q.H = H →
        ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P ≤
          ENNReal.ofReal ((A : ℝ) * Q.x + B_const) := by
  rcases Papers.arxiv_2607_29439.exists_linear_bound_lintegral_hitZero_of_drift
      hlam G hG_pos hG_fin H hdrift with ⟨A, B_const, hbound⟩
  refine ⟨A, B_const, fun Q hQ_lam hQ_G hQ_H ↦ ?_⟩
  rcases Q with ⟨lam_h', hlam', lam, hlam_m, hlam_b, G', hG'_prob, hG'_pos, H', hH'_prob, x, hx⟩
  dsimp only at hQ_lam hQ_G hQ_H
  subst hQ_lam; subst hQ_G; subst hQ_H
  let Q0 : StateDepImpatientQueue :=
    { lam_h := lam_h', hlam_pos := hlam', lam := lam, hlam_meas := hlam_m, hlam_bounds := hlam_b,
      G := G', hG_prob := hG'_prob, hG_pos := hG'_pos, H := H', hH_prob := hH'_prob, x := x,
      hx := hx }
  have hle := lintegral_hitZero_le_baseline Q0
  have hbase : ∫⁻ ω, Q0.toBaselineModel.hitZero ω ∂Q0.toBaselineModel.P =
      ∫⁻ ω, (homogImpatientBaselineModel lam_h' hlam G' hG_pos H' hx).hitZero ω
        ∂(homogImpatientBaselineModel lam_h' hlam G' hG_pos H' hx).P := by
    rw [StateDepImpatientQueue.toBaselineModel_def]
  exact hle.trans (hbase.le.trans (hbound hx))

/-- Finite expected busy period for any `StateDepImpatientQueue` under the drift condition
`Q.lam_h * (∫ s, s ∂Q.G) * (Q.H {⊤}).toReal < 1` and `∫⁻ s, ENNReal.ofReal s ∂Q.G < ⊤`. -/
theorem lintegral_hitZero_lt_top_of_drift (Q : StateDepImpatientQueue)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂Q.G < ⊤)
    (hdrift : Q.lam_h * (∫ s, s ∂Q.G) * (Q.H {⊤}).toReal < 1) :
    ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P < ⊤ := by
  have := Q.hG_prob; have := Q.hH_prob
  have hle := Q.lintegral_hitZero_le_baseline
  rw [Q.toBaselineModel_def] at hle
  exact hle.trans_lt
    (lintegral_hitZero_homogImpatient_lt_top_of_drift Q.hlam_pos Q.G Q.hG_pos hG_fin Q.H hdrift
      Q.hx)

private lemma tail_limit_eq_singleton_top {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {p_inf : ℝ}
    (hlim : Tendsto (fun y : ℝ≥0 ↦ (H (Set.Ioi (y : ℝ≥0∞))).toReal) atTop (𝓝 p_inf)) :
    (H {⊤}).toReal = p_inf :=
  tendsto_nhds_unique
    ((ENNReal.continuousAt_toReal (measure_ne_top H {⊤})).tendsto.comp
      (tendsto_measure_Ioi_atTop_singleton_top H)) hlim

/-- Equivalent tail-limit formulation of eq. (5) (, `SyS.tex`,
line 1409): if $\lim_{y \uparrow \infty} [1 - H(y)] = p_\infty$ and
$\lambda_h (\int_0^\infty s\,dG(s))\, p_\infty < 1$, then `Q.toControlledModel` has finite
expected busy period. -/
theorem lintegral_hitZero_lt_top_of_tailLimit_drift (Q : StateDepImpatientQueue)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂Q.G < ⊤) {p_inf : ℝ}
    (hlim : Tendsto (fun y : ℝ≥0 ↦ (Q.H (Set.Ioi (y : ℝ≥0∞))).toReal) atTop (𝓝 p_inf))
    (hdrift : Q.lam_h * (∫ s, s ∂Q.G) * p_inf < 1) :
    ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P < ⊤ := by
  have := Q.hH_prob
  rw [← tail_limit_eq_singleton_top hlim] at hdrift
  exact Q.lintegral_hitZero_lt_top_of_drift hG_fin hdrift

end StateDepImpatientQueue

/-! ### Part 2: Unconditional Initially-Empty `M_{ℓ,w}/G/1+H` Queue (`SyS.tex`, §5.3) -/

/-- **Section 5.3 unconditional stability for the initially empty `M_{ℓ,w}/G/1+H` queue**
(`SyS.tex`, lines 1372–1413): in the system empty at $t = 0$, the first arrival occurs after an
idle interval and necessarily joins (seeing workload $0$ and any patience $Y \in [0, \infty]$) with
service time $x \sim G$. Conditioned on $x > 0$, the post-first-join workload evolves as
`Q(x).toControlledModel`, whose expected remaining busy period is bounded uniformly by
$A x + B_{\mathrm{const}}$ via Theorem 3 and eq. (5). Integrating over $x \sim G$ yields a finite
expected first busy period `< ⊤` whenever `∫⁻ s, ENNReal.ofReal s ∂G < ⊤` and
`lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1`. -/
theorem lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift
    (lam_h : ℝ) (hlam : 0 < lam_h)
    (lam : ℝ≥0 → ℕ → ℝ≥0 → ℝ)
    (hlam_meas : Measurable (fun p : ℝ≥0 × ℕ × ℝ≥0 ↦ lam p.1 p.2.1 p.2.2))
    (hlam_bounds : ∀ t l w, 0 ≤ lam t l w ∧ lam t l w ≤ lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) :
    ∫⁻ x : ℝ, (if hx : 0 < x then
      let Q : StateDepImpatientQueue :=
        ⟨lam_h, hlam, lam, hlam_meas, hlam_bounds, G, inferInstance, hG_pos, H, inferInstance,
          x, hx⟩
      ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
      else 0) ∂G < ⊤ := by
  classical
  rcases StateDepImpatientQueue.exists_linear_bound_lintegral_hitZero_of_drift hlam G hG_pos
      hG_fin H hdrift with ⟨A, B_const, hbound⟩
  let F : ℝ → ℝ≥0∞ := fun x ↦ if hx : 0 < x then
    let Q : StateDepImpatientQueue :=
      ⟨lam_h, hlam, lam, hlam_meas, hlam_bounds, G, inferInstance, hG_pos, H, inferInstance, x, hx⟩
    ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
    else 0
  have hF_ae : F ≤ᵐ[G] fun x ↦ ENNReal.ofReal (A : ℝ) * ENNReal.ofReal x +
      ENNReal.ofReal (B_const : ℝ) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hbound_le : ENNReal.ofReal ((A : ℝ) * x + B_const) ≤
        ENNReal.ofReal (A : ℝ) * ENNReal.ofReal x + ENNReal.ofReal (B_const : ℝ) := by
      have h1 : (A : ℝ) * x + B_const ≤ (A : ℝ) * max x 0 + B_const :=
        add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left x 0) A.2) _
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      have hx0 : 0 ≤ max x 0 := le_max_right x 0
      calc ENNReal.ofReal ((A : ℝ) * max x 0 + (B_const : ℝ))
          = ENNReal.ofReal ((A : ℝ) * max x 0) + ENNReal.ofReal (B_const : ℝ) :=
            ENNReal.ofReal_add (mul_nonneg A.2 hx0) B_const.2
        _ = ENNReal.ofReal (A : ℝ) * ENNReal.ofReal (max x 0) + ENNReal.ofReal (B_const : ℝ) :=
            congrArg (· + ENNReal.ofReal (B_const : ℝ)) (ENNReal.ofReal_mul A.2)
        _ ≤ ENNReal.ofReal (A : ℝ) * ENNReal.ofReal x + ENNReal.ofReal (B_const : ℝ) := by
            refine add_le_add_left (mul_le_mul_right ?_ _) _
            by_cases hxn : 0 ≤ x
            · rw [max_eq_left hxn]
            · rw [max_eq_right (le_of_not_ge hxn), ENNReal.ofReal_zero]; exact zero_le
    by_cases hx : 0 < x
    · simp only [F, dite_eq_left hx]
      exact (hbound ⟨lam_h, hlam, lam, hlam_meas, hlam_bounds, G, inferInstance, hG_pos, H,
        inferInstance, x, hx⟩ rfl rfl rfl).trans hbound_le
    · simp only [F, dite_eq_right hx, zero_le]
  have hlin_lt : ∫⁻ x : ℝ, (ENNReal.ofReal (A : ℝ) * ENNReal.ofReal x +
      ENNReal.ofReal (B_const : ℝ)) ∂G < ⊤ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ ENNReal.measurable_ofReal,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin, ENNReal.ofReal_lt_top⟩
  exact (lintegral_mono_ae hF_ae).trans_lt hlin_lt

/-- Tail-limit formulation of `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift` matching
Equation (5) (, `SyS.tex`, line 1409) with explicit limit
$\lim_{y \uparrow \infty} [1 - H(y)] = p_\infty$. -/
theorem lintegral_emptyQueue_firstBusyPeriod_lt_top_of_tailLimit_drift
    (lam_h : ℝ) (hlam : 0 < lam_h)
    (lam : ℝ≥0 → ℕ → ℝ≥0 → ℝ)
    (hlam_meas : Measurable (fun p : ℝ≥0 × ℕ × ℝ≥0 ↦ lam p.1 p.2.1 p.2.2))
    (hlam_bounds : ∀ t l w, 0 ≤ lam t l w ∧ lam t l w ≤ lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] {p_inf : ℝ}
    (hlim : Tendsto (fun y : ℝ≥0 ↦ (H (Set.Ioi (y : ℝ≥0∞))).toReal) atTop (𝓝 p_inf))
    (hdrift : lam_h * (∫ s, s ∂G) * p_inf < 1) :
    ∫⁻ x : ℝ, (if hx : 0 < x then
      let Q : StateDepImpatientQueue :=
        ⟨lam_h, hlam, lam, hlam_meas, hlam_bounds, G, inferInstance, hG_pos, H,
          inferInstance, x, hx⟩
      ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
      else 0) ∂G < ⊤ := by
  have htop_eq : (H {⊤}).toReal = p_inf := tendsto_nhds_unique
    ((ENNReal.continuousAt_toReal (measure_ne_top H {⊤})).tendsto.comp
      (tendsto_measure_Ioi_atTop_singleton_top H)) hlim
  rw [← htop_eq] at hdrift
  exact lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift lam_h hlam lam hlam_meas hlam_bounds
    G hG_pos hG_fin H hdrift

/-- **Section 5.3 finite expected regenerative cycle length (`SyS.tex`, lines 1389–1413)**:
in a time-homogeneous state-dependent `M_{ℓ,w}/G/1+H` queue (`ofHomogRate`) with positive
empty-state arrival rate `0 < lam 0 0`, the idle period before the first customer arrives is
`Exponential(lam 0 0)` with finite mean `(lam 0 0)⁻¹`, and summing with the `G`-integrated
expected first busy period gives finite expected first regenerative cycle length `< ⊤`. -/
theorem lintegral_emptyQueue_cycleLength_lt_top_of_drift
    (lam_h : ℝ) (hlam : 0 < lam_h)
    (lam : ℕ → ℝ≥0 → ℝ)
    (hlam_meas : Measurable (fun p : ℕ × ℝ≥0 ↦ lam p.1 p.2))
    (hlam_bounds : ∀ l w, 0 ≤ lam l w ∧ lam l w ≤ lam_h)
    (hlam0_pos : 0 < lam 0 0)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) :
    (∫⁻ t : ℝ, ENNReal.ofReal t ∂ProbabilityTheory.expMeasure (lam 0 0)) +
      ∫⁻ x : ℝ, (if hx : 0 < x then
        let Q := StateDepImpatientQueue.ofHomogRate lam_h hlam lam hlam_meas hlam_bounds G hG_pos
          H x hx
        ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
        else 0) ∂G < ⊤ := by
  have hidle_lt : ∫⁻ t : ℝ, ENNReal.ofReal t ∂ProbabilityTheory.expMeasure (lam 0 0) < ⊤ := by
    have hnn : ∀ᵐ t ∂ProbabilityTheory.expMeasure (lam 0 0), 0 ≤ t :=
      (TauCeti.Probability.ae_pos_expMeasure (lam 0 0)).mono fun _ ht ↦ ht.le
    have hint : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure (lam 0 0)) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure hlam0_pos 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_lt_top
  refine ENNReal.add_lt_top.mpr ⟨hidle_lt, ?_⟩
  have hcongr : (fun x : ℝ ↦ if hx : 0 < x then
      let Q := StateDepImpatientQueue.ofHomogRate lam_h hlam lam hlam_meas hlam_bounds G hG_pos
        H x hx
      ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
      else 0) = fun x : ℝ ↦ if hx : 0 < x then
        let Q : StateDepImpatientQueue :=
          ⟨lam_h, hlam, (fun _ l w ↦ lam l w), hlam_meas.comp measurable_snd,
            (fun _ l w ↦ hlam_bounds l w), G, inferInstance, hG_pos, H, inferInstance, x, hx⟩
        ∫⁻ ω, Q.toControlledModel.hitZero ω ∂Q.toControlledModel.P
        else 0 := by
    ext x
    by_cases hx : 0 < x
    · simp only [dite_eq_left hx]
      rw [StateDepImpatientQueue.ofHomogRate_def]
    · simp only [dite_eq_right hx]
  rw [hcongr]
  exact lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift lam_h hlam (fun _ l w ↦ lam l w)
    (hlam_meas.comp measurable_snd) (fun _ l w ↦ hlam_bounds l w) G hG_pos hG_fin H hdrift

end Papers.arxiv_2607_29439

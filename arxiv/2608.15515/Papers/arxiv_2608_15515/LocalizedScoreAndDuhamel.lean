module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.PowerCoupling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Active Coupling Gap, Stopped Score Energy Summary, and Localized Duhamel Identity

Active coupling gap $R_\theta := \max(0, \ell - F_\theta(V_\theta))$, active event
$\mathcal{E}_\theta := \{R_\theta \ge 10\}$ ($\alpha = 5$), frozen state-dependent power exponent
$\bar\delta := 5 \mathbf{1}_{\mathcal{E}_\theta} / (R_\theta + 1)$, the random-exponent coupled
process $(V_t, W_t)$, the stopped score-energy bound (`lem:score-summary`, Eq.
`eq:power-energy-summary`), and the localized Duhamel identity (`eq:localized-Duhamel-power`),
formalized in Lean with standard Lean axioms.

## Main declarations

- `thetaGap`, `deltaOfState`, `activeEvent`: active gap $R_\theta$, exponent $\bar\delta \in
  [0, 5/11]$, and event $\mathcal{E}_\theta \in \mathcal{F}_\theta$.
- `powerCoupledPairProcess`, `powerCoupledPairProcessPre`, `powerCoupledProcess`,
  `powerCoupledProcessPre`, `powerStoppedMultiplier`, `powerStoppedMultiplierAt`: coupled pair
  $(V_t, W_t)$ and exponential multiplier driven by the frozen $\mathcal{F}_\theta$-measurable
  exponent $\bar\delta(V_\theta)$.
- `supermartingale_powerStoppedMultiplier_mul_revTransitionOp`,
  `powerStoppedMultiplier_weighted_comparison`: Proposition `prop:power-supermartingale`
  (Eq. `eq:power-weighted-comparison`) for the random-exponent coupling.
- `scoreEnergyOn`, `scoreEnergyOn_le`: localized stopped score energy $\mathcal{S}_A$ and its
  upper bound (`lem:score-summary`, Eq. `eq:power-energy-summary`).
- `localized_duhamel_identity`: localized Duhamel identity (`eq:localized-Duhamel-power`).
- `integral_mul_le_sqrt_mul_sqrt`: Bochner Cauchy–Schwarz inequality on finite-measure spaces.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 3, 4.1, 4.3, and 5.1, Eqs. `eq:R-theta-definition`,
  `eq:power-energy-summary`, `eq:localized-Duhamel-power`, and Proposition
  `prop:power-supermartingale`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section LocalizedScoreAndDuhamel

private lemma revFiltration_le (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Remaining logarithmic gap $R_\theta(x) := \max(0, \ell - F_\theta(x))$ above the starting
state $x$. -/
@[expose] def thetaGap {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    ℝ :=
  max 0 (ℓ - revLogDensity T θ f x)

/-- Definitional unfolding of `thetaGap`. -/
lemma thetaGap_def {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    thetaGap T θ f ℓ x = max 0 (ℓ - revLogDensity T θ f x) := rfl

/-- Nonnegativity of `thetaGap`. -/
@[simp]
lemma thetaGap_nonneg {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    0 ≤ thetaGap T θ f ℓ x :=
  le_max_left 0 _

/-- Frozen power-coupling exponent $\bar{\delta}(x) := 5 \mathbf{1}_{\{R_\theta(x) \ge 10\}} /
(R_\theta(x) + 1)$ for $\alpha = 5$. -/
@[expose] def deltaOfState {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    ℝ :=
  if 10 ≤ thetaGap T θ f ℓ x then 5 / (thetaGap T θ f ℓ x + 1) else 0

/-- Definitional unfolding of `deltaOfState`. -/
lemma deltaOfState_def {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    deltaOfState T θ f ℓ x =
      if 10 ≤ thetaGap T θ f ℓ x then 5 / (thetaGap T θ f ℓ x + 1) else 0 := rfl

lemma deltaOfState_nonneg {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ)
    (x : Fin n → Bool) : 0 ≤ deltaOfState T θ f ℓ x := by
  rw [deltaOfState_def]; split_ifs
  · exact div_nonneg (by norm_num) (by linarith [thetaGap_nonneg T θ f ℓ x])
  · exact le_rfl

lemma deltaOfState_le {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    deltaOfState T θ f ℓ x ≤ 5 / 11 := by
  rw [deltaOfState_def]; split_ifs with h
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  · norm_num

lemma deltaOfState_lt_one {n : ℕ} (T θ : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (x : Fin n → Bool) :
    deltaOfState T θ f ℓ x < 1 :=
  (deltaOfState_le T θ f ℓ x).trans_lt (by norm_num)

lemma deltaOfState_mul_add_one {n : ℕ} {T θ : ℝ} {f : (Fin n → Bool) → ℝ} {ℓ : ℝ}
    {x : Fin n → Bool} (h : 10 ≤ thetaGap T θ f ℓ x) :
    deltaOfState T θ f ℓ x * (thetaGap T θ f ℓ x + 1) = 5 := by
  rw [deltaOfState_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  field_simp [(by linarith : thetaGap T θ f ℓ x + 1 ≠ 0)]

/-- Active power-coupling event $\mathcal{E}_\theta := \{R_\theta(V_\theta) \ge 2\alpha\}$ with
$\alpha = 5$. -/
@[expose] def activeEvent {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ ℓ : ℝ) :
    Set (CubePoissonSpace n) :=
  {ω | 10 ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω)}

/-- Definitional unfolding of `activeEvent`. -/
lemma activeEvent_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ ℓ : ℝ) :
    activeEvent T M f θ ℓ = {ω | 10 ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω)} := rfl

/-- The active event $\mathcal{E}_\theta$ is $\mathcal{F}_\theta$-measurable. -/
lemma measurableSet_activeEvent_revFiltration {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ ℓ : ℝ) : MeasurableSet[revFiltration n M θ] (activeEvent T M f θ ℓ) := by
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M θ
  exact measurableSet_le measurable_const ((Measurable.of_discrete (f := thetaGap T θ f ℓ)).comp
    (measurable_reverseProcess_revFiltration T M f θ))

lemma thetaGap_eq_sub_of_mem_activeEvent {n : ℕ} {T M : ℝ} {f : (Fin n → Bool) → ℝ}
    {θ ℓ : ℝ} {ω : CubePoissonSpace n} (hω : ω ∈ activeEvent T M f θ ℓ) :
    thetaGap T θ f ℓ (reverseProcess T M f θ ω) =
      ℓ - revLogDensity T θ f (reverseProcess T M f θ ω) := by
  rw [activeEvent_def, Set.mem_ofPred_eq, thetaGap_def] at hω
  exact max_eq_right (by linarith [le_max_iff.mp hω |>.resolve_left (by norm_num)])

lemma revLogDensity_le_of_mem_activeEvent {n : ℕ} {T M : ℝ} {f : (Fin n → Bool) → ℝ}
    {θ ℓ : ℝ} {ω : CubePoissonSpace n} (hω : ω ∈ activeEvent T M f θ ℓ) :
    revLogDensity T θ f (reverseProcess T M f θ ω) ≤ ℓ - 10 := by
  have h := hω
  rw [activeEvent_def, Set.mem_ofPred_eq, thetaGap_eq_sub_of_mem_activeEvent hω] at h
  linarith

lemma lt_revLogDensity_of_notMem_activeEvent {n : ℕ} {T M : ℝ} {f : (Fin n → Bool) → ℝ}
    {θ ℓ : ℝ} {ω : CubePoissonSpace n} (hω : ω ∉ activeEvent T M f θ ℓ) :
    ℓ - 10 < revLogDensity T θ f (reverseProcess T M f θ ω) := by
  rw [activeEvent_def, Set.mem_ofPred_eq, thetaGap_def, not_le] at hω
  linarith [lt_of_le_of_lt (le_max_right _ _) hω]

/-- Coupled pair process $(V_t, W_t)$ driven by the $\mathcal{F}_\theta$-measurable exponent
$\bar{\delta}(V_\theta)$. -/
@[expose] def powerCoupledPairProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) : (Fin n → Bool) × (Fin n → Bool) :=
  coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
    (reverseProcess T M f θ) t ω

/-- Definitional unfolding of `powerCoupledPairProcess`. -/
lemma powerCoupledPairProcess_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) :
    powerCoupledPairProcess T M f θ To ℓ t ω =
      coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
        (reverseProcess T M f θ) t ω := rfl

/-- Left-limit coupled pair process $(V_{t-}, W_{t-})$ driven by $\bar{\delta}(V_\theta)$. -/
@[expose] def powerCoupledPairProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) : (Fin n → Bool) × (Fin n → Bool) :=
  coupledPairProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
    (reverseProcess T M f θ) t ω

/-- Definitional unfolding of `powerCoupledPairProcessPre`. -/
lemma powerCoupledPairProcessPre_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) :
    powerCoupledPairProcessPre T M f θ To ℓ t ω =
      coupledPairProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
        (reverseProcess T M f θ) t ω := rfl

/-- Right-continuous power-coupled process $W_t$ driven by $\bar{\delta}(V_\theta)$. -/
@[expose] def powerCoupledProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  (powerCoupledPairProcess T M f θ To ℓ t ω).2

/-- Definitional unfolding of `powerCoupledProcess`. -/
lemma powerCoupledProcess_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) :
    powerCoupledProcess T M f θ To ℓ t ω =
      (powerCoupledPairProcess T M f θ To ℓ t ω).2 := rfl

/-- Left-limit power-coupled process $W_{t-}$ driven by $\bar{\delta}(V_\theta)$. -/
@[expose] def powerCoupledProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  (powerCoupledPairProcessPre T M f θ To ℓ t ω).2

/-- Definitional unfolding of `powerCoupledProcessPre`. -/
lemma powerCoupledProcessPre_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ t : ℝ) (ω : CubePoissonSpace n) :
    powerCoupledProcessPre T M f θ To ℓ t ω =
      (powerCoupledPairProcessPre T M f θ To ℓ t ω).2 := rfl

/-- Stopped power multiplier $M_{T_{\mathrm{o}}}$ for the random-exponent coupling. -/
@[expose] def powerStoppedMultiplier {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) : ℝ :=
  stoppedPowerMultiplier T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
    (reverseProcess T M f θ) ω

/-- Definitional unfolding of `powerStoppedMultiplier`. -/
lemma powerStoppedMultiplier_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) :
    powerStoppedMultiplier T M f θ To ℓ ω =
      stoppedPowerMultiplier T M f θ To ℓ (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
        (reverseProcess T M f θ) ω := rfl

lemma powerCoupledPairProcess_fst {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t : ℝ} (hθt : θ ≤ t) (To ℓ : ℝ) (ω : CubePoissonSpace n) :
    (powerCoupledPairProcess T M f θ To ℓ t ω).1 = reverseProcess T M f t ω := by
  rw [powerCoupledPairProcess_def, coupledPairProcess_fst T M f hθt]

lemma powerCoupledPairProcessPre_fst {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t : ℝ} (hθt : θ < t) (To ℓ : ℝ) (ω : CubePoissonSpace n) :
    (powerCoupledPairProcessPre T M f θ To ℓ t ω).1 = reverseProcessPre T M f t ω := by
  rw [powerCoupledPairProcessPre_def, coupledPairProcessPre_fst T M f hθt]

lemma powerCoupledProcess_theta {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) :
    powerCoupledProcess T M f θ To ℓ θ ω = reverseProcess T M f θ ω := by
  rw [powerCoupledProcess_def, powerCoupledPairProcess_def, coupledPairProcess_theta]

lemma measurable_powerCoupledPairProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ powerCoupledPairProcess T M f θ To ℓ p.1 p.2) := by
  classical
  have hxθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le n M θ) le_rfl
  intro S _
  have hpre : (fun p : ℝ × CubePoissonSpace n ↦
      powerCoupledPairProcess T M f θ To ℓ p.1 p.2) ⁻¹' S =
      ⋃ x₀ : Fin n → Bool, {p : ℝ × CubePoissonSpace n | reverseProcess T M f θ p.2 = x₀} ∩
        ((fun p : ℝ × CubePoissonSpace n ↦
          coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
            (reverseProcess T M f θ) p.1 p.2) ⁻¹' S) := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨reverseProcess T M f θ p.2, rfl, hp⟩, fun ⟨x₀, hx₀, hp⟩ ↦ by
      simpa [powerCoupledPairProcess_def, hx₀] using hp⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun x₀ ↦ ?_
  have hm1 : MeasurableSet {p : ℝ × CubePoissonSpace n | reverseProcess T M f θ p.2 = x₀} :=
    measurableSet_eq_fun (hxθ_meas.comp measurable_snd) measurable_const
  have hm2 := measurable_coupledPairProcess T M f hθTo ℓ (deltaOfState T θ f ℓ x₀)
    (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ)
    (Set.toFinite S).measurableSet
  exact hm1.inter hm2

lemma measurable_powerCoupledPairProcess_revFiltration {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) :
    @Measurable (CubePoissonSpace n) ((Fin n → Bool) × (Fin n → Bool)) (revFiltration n M t) _
      (powerCoupledPairProcess T M f θ To ℓ t) := by
  classical
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
  have hxθ_t : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono ((revFiltration n M).mono hθt) le_rfl
  intro S _
  have hpre : (powerCoupledPairProcess T M f θ To ℓ t) ⁻¹' S =
      ⋃ x₀ : Fin n → Bool, {ω : CubePoissonSpace n | reverseProcess T M f θ ω = x₀} ∩
        ((coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ) t) ⁻¹' S) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨reverseProcess T M f θ ω, rfl, hω⟩, fun ⟨x₀, hx₀, hω⟩ ↦ by
      simpa [powerCoupledPairProcess_def, hx₀] using hω⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun x₀ ↦ ?_
  have hm1 : MeasurableSet[revFiltration n M t]
      {ω : CubePoissonSpace n | reverseProcess T M f θ ω = x₀} :=
    measurableSet_eq_fun hxθ_t measurable_const
  have hm2 := measurable_coupledPairProcess_revFiltration T M f hθt htTo ℓ
    (deltaOfState T θ f ℓ x₀) (reverseProcess T M f θ)
    (measurable_reverseProcess_revFiltration T M f θ) (Set.toFinite S).measurableSet
  exact hm1.inter hm2

lemma measurable_powerCoupledProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ powerCoupledProcess T M f θ To ℓ p.1 p.2) :=
  measurable_snd.comp (measurable_powerCoupledPairProcess T M f hθTo ℓ)

lemma measurable_powerCoupledProcess_revFiltration {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) :
    @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _
      (powerCoupledProcess T M f θ To ℓ t) :=
  measurable_snd.comp (measurable_powerCoupledPairProcess_revFiltration T M f hθt htTo ℓ)

/-- Left-limit pathwise measurable equality: `jumpFoldLt = jumpFoldLe` outside the finite jump
set of each sample path `ω`. -/
lemma powerCoupledPairProcessPre_eq_ae_time {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) :
    ∀ᵐ t ∂volume, powerCoupledPairProcessPre T M f θ To ℓ t ω =
      powerCoupledPairProcess T M f θ To ℓ t ω := by
  let S : Set ℝ := ↑((taggedJumpPoints T M ω).image fun p ↦ (ofLex p).1)
  have hS : volume S = 0 := (Finset.finite_toSet _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hS] with t ht
  have hno : ∀ p ∈ taggedJumpPoints T M ω, (ofLex p).1 ≠ t := by
    intro p hp hpt
    exact ht (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, hpt⟩))
  have hfilt : ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.le⟩,
      fun ⟨hp, hle⟩ ↦ ⟨hp, lt_of_le_of_ne hle (hno p hp)⟩⟩
  rw [powerCoupledPairProcessPre_def, powerCoupledPairProcess_def,
    coupledPairProcessPre_def, coupledPairProcess_def, jumpFoldLt_def, jumpFoldLe_def, hfilt]

lemma reverseProcessPre_eq_ae_time {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (ω : CubePoissonSpace n) :
    ∀ᵐ t ∂volume, reverseProcessPre T M f t ω = reverseProcess T M f t ω := by
  let S : Set ℝ := ↑((taggedJumpPoints T M ω).image fun p ↦ (ofLex p).1)
  have hS : volume S = 0 := (Finset.finite_toSet _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hS] with t ht
  have hno : ∀ p ∈ taggedJumpPoints T M ω, (ofLex p).1 ≠ t := by
    intro p hp hpt
    exact ht (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, hpt⟩))
  have hfilt : ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.le⟩,
      fun ⟨hp, hle⟩ ↦ ⟨hp, lt_of_le_of_ne hle (hno p hp)⟩⟩
  rw [reverseProcessPre_def, reverseProcess_def, jumpFoldLt_def, jumpFoldLe_def, hfilt]

/-- Stopped power multiplier at time $t \in [\theta, T_{\mathrm{o}}]$ for the random-exponent
coupling driven by $\bar\delta(V_\theta)$. -/
@[expose] def powerStoppedMultiplierAt {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ : ℝ) (ω : CubePoissonSpace n) : ℝ :=
  stoppedPowerMultiplierAt T M f θ t To ℓ
    (deltaOfState T θ f ℓ (reverseProcess T M f θ ω)) (reverseProcess T M f θ) ω

/-- Definitional unfolding of `powerStoppedMultiplierAt`. -/
lemma powerStoppedMultiplierAt_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ : ℝ) (ω : CubePoissonSpace n) :
    powerStoppedMultiplierAt T M f θ t To ℓ ω =
      stoppedPowerMultiplierAt T M f θ t To ℓ
        (deltaOfState T θ f ℓ (reverseProcess T M f θ ω)) (reverseProcess T M f θ) ω := rfl

lemma powerStoppedMultiplierAt_nonneg {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ : ℝ) (ω : CubePoissonSpace n) :
    0 ≤ powerStoppedMultiplierAt T M f θ t To ℓ ω :=
  stoppedPowerMultiplierAt_nonneg _ _ _ _ _ _ _ _ _ _

lemma powerStoppedMultiplierAt_To {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) :
    powerStoppedMultiplierAt T M f θ To To ℓ ω = powerStoppedMultiplier T M f θ To ℓ ω := rfl

lemma powerStoppedMultiplierAt_theta {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) (ω : CubePoissonSpace n) :
    powerStoppedMultiplierAt T M f θ θ To ℓ ω = 1 := by
  rw [powerStoppedMultiplierAt_def, stoppedPowerMultiplierAt_theta T M f hθTo,
    powerMultiplier_def, powerGap_def]
  simp only [↓reduceIte]
  have h0 : revLogDensity T θ f (reverseProcess T M f θ ω) -
      (1 - deltaOfState T θ f ℓ (reverseProcess T M f θ ω)) *
        revLogDensity T θ f (reverseProcess T M f θ ω) -
      deltaOfState T θ f ℓ (reverseProcess T M f θ ω) *
        revLogDensity T θ f (reverseProcess T M f θ ω) = 0 := by ring
  rw [h0, Real.exp_zero]

lemma measurable_powerStoppedMultiplierAt_revFiltration {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (hToT : To ≤ T)
    (hf : ∀ z, 0 < f z) (ℓ : ℝ) :
    @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (powerStoppedMultiplierAt T M f θ t To ℓ) := by
  classical
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
  have hVθ_t : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono ((revFiltration n M).mono hθt) le_rfl
  rw [show powerStoppedMultiplierAt T M f θ t To ℓ = fun ω ↦ ∑ x₀ : Fin n → Bool,
      if reverseProcess T M f θ ω = x₀ then
        stoppedPowerMultiplierAt T M f θ t To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ) ω
      else 0 from funext fun ω ↦ by
    rw [Finset.sum_eq_single (reverseProcess T M f θ ω) (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [powerStoppedMultiplierAt_def]]
  exact Finset.measurable_sum Finset.univ fun x₀ _ ↦ Measurable.ite
    (measurableSet_eq_fun hVθ_t measurable_const)
    (measurable_stoppedPowerMultiplierAt_revFiltration T M f hθt htTo hToT hf ℓ
      (deltaOfState T θ f ℓ x₀) (reverseProcess T M f θ)
      (measurable_reverseProcess_revFiltration T M f θ))
    measurable_const

lemma integrable_powerStoppedMultiplierAt {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (hToT : To ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) :
    Integrable (powerStoppedMultiplierAt T M f θ t To ℓ) (cubePoissonMeasure μ₀ T M) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le n M θ) le_rfl
  have hterm_int : ∀ x₀ : Fin n → Bool,
      Integrable (fun ω ↦ ({ω | reverseProcess T M f θ ω = x₀}).indicator
        (stoppedPowerMultiplierAt T M f θ t To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ)) ω) μ := fun x₀ ↦
    (integrable_stoppedPowerMultiplierAt μ₀ hθt htTo hToT hf ℓ
      (deltaOfState_nonneg T θ f ℓ x₀) (reverseProcess T M f θ)
      (measurable_reverseProcess_revFiltration T M f θ)).indicator
        (hVθ_meas (measurableSet_singleton x₀))
  rw [show powerStoppedMultiplierAt T M f θ t To ℓ = fun ω ↦ ∑ x₀ : Fin n → Bool,
      ({ω | reverseProcess T M f θ ω = x₀}).indicator
        (stoppedPowerMultiplierAt T M f θ t To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ)) ω from funext fun ω ↦ by
    rw [Finset.sum_eq_single (reverseProcess T M f θ ω)
      (fun b _ hb ↦ Set.indicator_of_notMem (fun (h : reverseProcess T M f θ ω = b) ↦ hb h.symm)
        _)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Set.indicator_of_mem (show reverseProcess T M f θ ω = reverseProcess T M f θ ω from rfl),
      powerStoppedMultiplierAt_def]]
  exact integrable_finsetSum Finset.univ fun x₀ _ ↦ hterm_int x₀

/-- **Proposition `prop:power-supermartingale`** for the random-exponent coupling: for any
nonnegative terminal test $h : \{0, 1\}^n \to \mathbb{R}_{\ge 0}$, the switched product process
$M_t (P_{t, T_{\mathrm{o}}}^{\mathrm{rev}} h)(W_t)$ with frozen $\mathcal{F}_\theta$-measurable
exponent $\bar\delta(V_\theta)$ is a supermartingale on $[\theta, T_{\mathrm{o}}]$ with respect to
$(\mathcal{G}_t)_{t \in [\theta, T_{\mathrm{o}}]}$. -/
theorem supermartingale_powerStoppedMultiplier_mul_revTransitionOp {n : ℕ}
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    (h : (Fin n → Bool) → ℝ) (hh : ∀ z, 0 ≤ h z) :
    let ℱ : Filtration (Set.Icc θ To) (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
      { seq := fun t ↦ revFiltration n M t.1
        mono' := fun _ _ hst ↦ (revFiltration n M).mono hst
        le' := fun t ↦ revSigma_le n M t.1 }
    Supermartingale
      (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
        powerStoppedMultiplierAt T M f θ t.1 To ℓ ω *
          revTransitionOp T t.1 To f h (powerCoupledProcess T M f θ To ℓ t.1 ω))
      ℱ (cubePoissonMeasure μ₀ T M) := by
  classical
  intro ℱ
  let μ := cubePoissonMeasure μ₀ T M
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hadp : StronglyAdapted ℱ (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
      powerStoppedMultiplierAt T M f θ t.1 To ℓ ω *
        revTransitionOp T t.1 To f h (powerCoupledProcess T M f θ To ℓ t.1 ω)) := by
    intro ⟨t, ht⟩
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
    have hM_meas := measurable_powerStoppedMultiplierAt_revFiltration T M f ht.1 ht.2 hToT.le hf ℓ
    have hW_meas := measurable_powerCoupledProcess_revFiltration T M f ht.1 ht.2 ℓ
    have hH_meas : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
        (fun ω ↦ revTransitionOp T t To f h (powerCoupledProcess T M f θ To ℓ t ω)) :=
      (Measurable.of_discrete (α := Fin n → Bool) (f := revTransitionOp T t To f h)).comp hW_meas
    exact StronglyMeasurable.mul
      (f := fun ω ↦ powerStoppedMultiplierAt T M f θ t To ℓ ω)
      (g := fun ω ↦ revTransitionOp T t To f h (powerCoupledProcess T M f θ To ℓ t ω))
      hM_meas.stronglyMeasurable hH_meas.stronglyMeasurable
  have hint : ∀ t : Set.Icc θ To, Integrable (fun ω ↦
      powerStoppedMultiplierAt T M f θ t.1 To ℓ ω *
        revTransitionOp T t.1 To f h (powerCoupledProcess T M f θ To ℓ t.1 ω)) μ := by
    intro ⟨t, ht⟩
    have hW_meas : Measurable (powerCoupledProcess T M f θ To ℓ t) :=
      (measurable_powerCoupledProcess_revFiltration T M f ht.1 ht.2 ℓ).mono
        (revFiltration_le n M t) le_rfl
    have hH_meas : Measurable (fun ω ↦
        revTransitionOp T t To f h (powerCoupledProcess T M f θ To ℓ t ω)) :=
      (Measurable.of_discrete (α := Fin n → Bool) (f := revTransitionOp T t To f h)).comp hW_meas
    have h1 := (integrable_powerStoppedMultiplierAt (M := M) μ₀ ht.1 ht.2 hToT.le hf ℓ).bdd_mul
      hH_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (revTransitionOp T t To f h y))
          (Finset.mem_univ _))
    simpa only [mul_comm] using h1
  rw [← neg_neg (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
    powerStoppedMultiplierAt T M f θ t.1 To ℓ ω *
      revTransitionOp T t.1 To f h (powerCoupledProcess T M f θ To ℓ t.1 ω))]
  refine (submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg) ?_).neg
  intro ⟨s, hs⟩ ⟨t, ht⟩ hst A hA
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  have hAm := revFiltration_le n M s A hA
  let Ax : (Fin n → Bool) → Set (CubePoissonSpace n) :=
    fun x₀ ↦ A ∩ {ω | reverseProcess T M f θ ω = x₀}
  have hAx_meas : ∀ x₀, MeasurableSet[revFiltration n M s] (Ax x₀) := fun x₀ ↦
    hA.inter (((measurable_reverseProcess_revFiltration T M f θ).mono
      ((revFiltration n M).mono hs.1) le_rfl) (measurableSet_singleton x₀))
  have hAx_m : ∀ x₀, MeasurableSet (Ax x₀) := fun x₀ ↦ revFiltration_le n M s _ (hAx_meas x₀)
  have hpart : ∀ (g : CubePoissonSpace n → ℝ), Integrable g μ →
      (∫ ω in A, g ω ∂μ) = ∑ x₀ : Fin n → Bool, ∫ ω in Ax x₀, g ω ∂μ := by
    intro g hg
    rw [← integral_indicator hAm]; simp_rw [← integral_indicator (hAx_m _)]
    rw [← integral_finsetSum Finset.univ fun x₀ _ ↦ hg.indicator (hAx_m x₀)]
    congr 1; ext ω; by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (reverseProcess T M f θ ω)
          (fun x₀ _ hx ↦ Set.indicator_of_notMem (fun (h : ω ∈ Ax x₀) ↦ hx h.2.symm) _)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem (show ω ∈ Ax (reverseProcess T M f θ ω) from ⟨hω, rfl⟩)]
    · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
      intro x₀ _; exact Set.indicator_of_notMem (fun (h : ω ∈ Ax x₀) ↦ hω h.1) _
  rw [hpart _ (hint ⟨t, ht⟩), hpart _ (hint ⟨s, hs⟩)]
  refine Finset.sum_le_sum fun x₀ _ ↦ ?_
  have hsup_x := (supermartingale_stoppedPowerMultiplier_mul_revTransitionOp μ₀ ha0 ha1 hT hθ0 hM
    hf ℓ (deltaOfState_nonneg T θ f ℓ x₀) (deltaOfState_lt_one T θ f ℓ x₀)
    (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ)
    h hh).setIntegral_le (i := ⟨s, hs⟩) (j := ⟨t, ht⟩) hst (hAx_meas x₀)
  refine (setIntegral_congr_fun (hAx_m x₀) fun ω hω ↦ ?_).symm.le.trans (hsup_x.trans
    (setIntegral_congr_fun (hAx_m x₀) fun ω hω ↦ ?_).le)
  · have hx : reverseProcess T M f θ ω = x₀ := hω.2
    simp only [powerStoppedMultiplierAt_def, powerCoupledProcess_def,
      powerCoupledPairProcess_def, hx]
  · have hx : reverseProcess T M f θ ω = x₀ := hω.2
    simp only [powerStoppedMultiplierAt_def, powerCoupledProcess_def,
      powerCoupledPairProcess_def, hx]

/-- **Proposition `prop:power-supermartingale` (weighted comparison, Eq.
`eq:power-weighted-comparison`)** for the random-exponent coupling: for every nonnegative test
$h : \{0, 1\}^n \to \mathbb{R}_{\ge 0}$ and every event $A \in \mathcal{F}_\theta$,
$\mathbb{E}[\mathbf{1}_A M_{T_{\mathrm{o}}} h(W_{T_{\mathrm{o}}})]
\le \mathbb{E}[\mathbf{1}_A h(V_{T_{\mathrm{o}}})]$. -/
theorem powerStoppedMultiplier_weighted_comparison {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (h : (Fin n → Bool) → ℝ) (hh : ∀ z, 0 ≤ h z) :
    ∫ ω in A, powerStoppedMultiplier T M f θ To ℓ ω *
        h (powerCoupledProcess T M f θ To ℓ To ω) ∂(cubePoissonMeasure μ₀ T M) ≤
      ∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M) := by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have hM_rate : ∀ t ∈ Set.Icc θ To, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    (revJumpRate_le ha0 ha1 hT ht.2 hf i x).trans
      ((half_le_self (zero_lt_one.trans hk1).le).trans hM)
  have hsup := (supermartingale_powerStoppedMultiplier_mul_revTransitionOp μ₀ ha0 ha1 hT hθ0 hM
    hf ℓ h hh).setIntegral_le (i := ⟨θ, le_rfl, hθTo⟩) (j := ⟨To, hθTo, le_rfl⟩) hθTo hA
  have hrTo : ∀ v, revTransitionOp T To To f h v = h v := fun v ↦ by
    rw [revTransitionOp_def, sub_self, heatFlow_zero, mul_div_cancel_right₀ _
      (heatFlow_pos hf (sub_nonneg.mpr hToT.le) v).ne']
  have hLHS : (∫ ω in A, powerStoppedMultiplier T M f θ To ℓ ω *
      h (powerCoupledProcess T M f θ To ℓ To ω) ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, powerStoppedMultiplierAt T M f θ To To ℓ ω *
        revTransitionOp T To To f h (powerCoupledProcess T M f θ To ℓ To ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
    refine setIntegral_congr_fun (revFiltration_le n M θ A hA) fun ω _ ↦ ?_
    rw [powerStoppedMultiplierAt_To, hrTo]
  have hRHS_eq : (∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, powerStoppedMultiplierAt T M f θ θ To ℓ ω *
        revTransitionOp T θ To f h (powerCoupledProcess T M f θ To ℓ θ ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
    have hce := condExp_reverseProcess_eq μ₀ hθ0 hθTo hToT.le hMpos hf hM_rate h
    have hint_h : Integrable (fun ω ↦ h (reverseProcess T M f To ω))
        (cubePoissonMeasure μ₀ T M) :=
      integrable_comp_finite _ ((measurable_reverseProcess_revFiltration T M f To).mono
        (revFiltration_le n M To) le_rfl) h
    have hset : (∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M)) =
        ∫ ω in A, (cubePoissonMeasure μ₀ T M)[fun ω ↦ h (reverseProcess T M f To ω) |
          revFiltration n M θ] ω ∂(cubePoissonMeasure μ₀ T M) :=
      (setIntegral_condExp (revFiltration_le n M θ) hint_h hA).symm
    rw [hset]
    refine setIntegral_congr_ae (revFiltration_le n M θ A hA) ?_
    filter_upwards [hce] with ω hω _
    rw [powerStoppedMultiplierAt_theta T M f hθTo, one_mul, powerCoupledProcess_theta, ← hω]
  rw [hLHS, hRHS_eq]
  exact hsup

/-- Stopped score energy $\mathcal{S}_A := \mathbb{E}[\mathbf{1}_A \bar\delta^2
\int_\theta^\tau \sum_{i=1}^n S_i(t, V_{t-})^2 \, \mathrm{d}t]$ on an event $A$. -/
@[expose] def scoreEnergyOn {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) : ℝ :=
  ∫ ω in A, deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 *
      (∫ t in Set.Ioc θ (revStoppingTime T M f θ To ℓ ω),
        ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2)
    ∂(cubePoissonMeasure μ₀ T M)

/-- Definitional unfolding of `scoreEnergyOn`. -/
lemma scoreEnergyOn_def {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) :
    scoreEnergyOn μ₀ T M f θ To ℓ A =
      ∫ ω in A, deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 *
          (∫ t in Set.Ioc θ (revStoppingTime T M f θ To ℓ ω),
            ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2)
        ∂(cubePoissonMeasure μ₀ T M) := rfl

lemma scoreEnergyOn_nonneg {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) :
    0 ≤ scoreEnergyOn μ₀ T M f θ To ℓ A :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Lemma `lem:score-summary` (Eq. `eq:power-energy-summary`)**: For every
$A \in \mathcal{F}_\theta$ with $A \subseteq \mathcal{E}_\theta$,
$\mathcal{S}_A \le 25 \frac{\kappa_a}{\Lambda_a} \mathbb{E}[\frac{\mathbf{1}_A}{R_\theta + 1}]
+ 25(\kappa_a - 1)\mathbb{E}[\frac{\mathbf{1}_A}{(R_\theta + 1)^2}]$. -/
theorem scoreEnergyOn_le {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (hAE : A ⊆ activeEvent T M f θ ℓ) :
    scoreEnergyOn μ₀ T M f θ To ℓ A ≤
      25 * (kappa a / lambdaConst a) *
        (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹
          ∂(cubePoissonMeasure μ₀ T M)) +
      25 * (kappa a - 1) *
        (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2
          ∂(cubePoissonMeasure μ₀ T M)) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let τ := revStoppingTime T M f θ To ℓ
  have hAm := revFiltration_le n M θ A hA
  have hk1 := one_lt_kappa ha0 ha1
  have hlogk : 0 < Real.log (kappa a) := Real.log_pos hk1
  have hksub : 0 < kappa a - 1 := sub_pos.mpr hk1
  have hk0 : 0 < kappa a := zero_lt_one.trans hk1
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hV_meas := measurable_reverseProcess T M f
  have hVlt_meas := measurable_reverseProcessPre T M f
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le n M θ) le_rfl
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ
  let Ax : (Fin n → Bool) → Set (CubePoissonSpace n) :=
    fun x ↦ A ∩ {ω | reverseProcess T M f θ ω = x}
  have hAx_meas : ∀ x, MeasurableSet[revFiltration n M θ] (Ax x) := fun x ↦
    hA.inter ((measurable_reverseProcess_revFiltration T M f θ) (measurableSet_singleton x))
  have hAx_m : ∀ x, MeasurableSet (Ax x) := fun x ↦ revFiltration_le n M θ _ (hAx_meas x)
  let e_score : CubePoissonSpace n → ℝ := fun ω ↦
    ∫ t in Set.Ioc θ (τ ω), ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2
  have he_int : Integrable (fun ω ↦ deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 * e_score ω)
      μ := by
    let g_sq : ℝ → (Fin n → Bool) → ℝ := fun t x ↦ ∑ i : Fin n, scoreCoord T t f i x ^ 2
    have hg_cont : ∀ x, ContinuousOn (fun t ↦ g_sq t x) (Set.Icc θ To) := fun x ↦
      continuousOn_iff_continuous_domRestrict.mpr (continuous_sum_univ Finset.univ _ fun i _ ↦ by
        simp only [scoreCoord_def, edgeRatio_def]
        exact ((continuous_const.sub
          (((continuous_heatFlow_sub T f (flipCoord x i)).comp continuous_subtype_val).div
            ((continuous_heatFlow_sub T f x).comp continuous_subtype_val)
            fun ⟨s, hs⟩ ↦ (heatFlow_pos hf (sub_nonneg.mpr (hs.2.trans hToT.le)) x).ne')).div_const
          2).pow 2)
    obtain ⟨C_sq, hC_sq⟩ := exists_bound_clamp_Icc θ To g_sq hg_cont
    let G_sq : ℝ × CubePoissonSpace n → ℝ := fun p ↦
      if p.1 ≤ τ p.2 then
        (if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0)
      else 0
    have hG_meas : Measurable G_sq := by
      have hm_clamp : Measurable (fun p : ℝ × CubePoissonSpace n ↦
          if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0) := by
        rw [show (fun p : ℝ × CubePoissonSpace n ↦
            if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0) =
            fun p ↦ ∑ x : Fin n → Bool,
              if reverseProcessPre T M f p.1 p.2 = x then
                (if p.1 ∈ Set.Icc θ To then g_sq p.1 x else 0) else 0 from
          funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
        exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
          (measurableSet_eq_fun hVlt_meas measurable_const)
          ((measurable_clamp_Icc θ To g_sq hg_cont).comp (measurable_fst.prodMk measurable_const))
          measurable_const
      exact Measurable.ite (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd))
        hm_clamp measurable_const
    have he_eq : e_score = fun ω ↦ ∫ t in Set.Ioc θ To, G_sq (t, ω) := by
      ext ω; dsimp only [e_score, G_sq]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t; by_cases ht : t ∈ Set.Ioc θ To
      · have htIcc : t ∈ Set.Icc θ To := Set.Ioc_subset_Icc_self ht
        by_cases htτ : t ≤ τ ω
        · simp [ht, htτ, show t ∈ Set.Ioc θ (τ ω) from ⟨ht.1, htτ⟩, htIcc.1, htIcc.2, g_sq]
        · simp [ht, htτ, show t ∉ Set.Ioc θ (τ ω) from fun h ↦ htτ h.2]
      · simp [ht, show t ∉ Set.Ioc θ (τ ω) from fun h ↦ ht ⟨h.1, h.2.trans (hτ_bds ω).2⟩]
    have hν_fin : IsFiniteMeasure (volume.restrict (Set.Ioc θ To)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have he_meas : Measurable e_score := by
      rw [he_eq]; exact hG_meas.stronglyMeasurable.integral_prod_left'.measurable
    have hC_sq0 : 0 ≤ C_sq := (abs_nonneg _).trans (hC_sq θ default)
    have h_es_int : Integrable e_score μ :=
      Integrable.of_bound he_meas.aestronglyMeasurable
        (C_sq * (volume.restrict (Set.Ioc θ To)).real Set.univ) (ae_of_all _ fun ω ↦ by
          rw [he_eq]
          refine norm_integral_le_of_norm_le_const (C := C_sq) (ae_of_all _ fun t ↦ ?_)
          dsimp only [G_sq]; split_ifs with h1 h2
          · simpa [Real.norm_eq_abs, h2] using hC_sq t (reverseProcessPre T M f t ω)
          · simp [hC_sq0]
          · simp [hC_sq0])
    have hδ_meas : Measurable (fun ω ↦ deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2) :=
      ((Measurable.of_discrete (f := fun x ↦ deltaOfState T θ f ℓ x ^ 2)).comp hVθ_meas)
    refine Integrable.bdd_mul (c := (1 : ℝ)) h_es_int
      (by simpa only [mul_comm] using hδ_meas.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [deltaOfState_nonneg T θ f ℓ (reverseProcess T M f θ ω),
          deltaOfState_lt_one T θ f ℓ (reverseProcess T M f θ ω)])
  have hr1_int : Integrable (fun ω ↦ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹) μ :=
    integrable_comp_finite μ hVθ_meas (fun x ↦ (thetaGap T θ f ℓ x + 1)⁻¹)
  have hr2_int : Integrable (fun ω ↦ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2) μ :=
    integrable_comp_finite μ hVθ_meas (fun x ↦ (thetaGap T θ f ℓ x + 1)⁻¹ ^ 2)
  have hpart : ∀ (g : CubePoissonSpace n → ℝ), Integrable g μ →
      (∫ ω in A, g ω ∂μ) = ∑ x : Fin n → Bool, ∫ ω in Ax x, g ω ∂μ := by
    intro g hg
    rw [← integral_indicator hAm]; simp_rw [← integral_indicator (hAx_m _)]
    rw [← integral_finsetSum Finset.univ fun x _ ↦ hg.indicator (hAx_m x)]
    congr 1; ext ω; by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (reverseProcess T M f θ ω)
          (fun x _ hx ↦ Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hx h.2.symm) _)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem (show ω ∈ Ax (reverseProcess T M f θ ω) from ⟨hω, rfl⟩)]
    · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
      intro x _; exact Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hω h.1) _
  let g_log : ℝ → (Fin n → Bool) → ℝ := fun s z ↦ revLogDensity T s f z
  have hg_log_cont : ∀ z, ContinuousOn (fun s ↦ g_log s z) (Set.Icc θ To) := fun z ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
      (hasDerivAt_revLogDensity hf (hs.2.trans hToT.le) z).continuousAt.comp_of_eq
        continuousAt_subtype_val rfl)
  obtain ⟨C_log, hC_log⟩ := exists_bound_clamp_Icc θ To g_log hg_log_cont
  have hintτ : Integrable (fun ω ↦ revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω)) μ := by
    have hclamp_m : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then g_log p.1 (reverseProcess T M f p.1 p.2) else 0) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦
          if p.1 ∈ Set.Icc θ To then g_log p.1 (reverseProcess T M f p.1 p.2) else 0) =
          fun p ↦ ∑ z : Fin n → Bool,
            if reverseProcess T M f p.1 p.2 = z then
              (if p.1 ∈ Set.Icc θ To then g_log p.1 z else 0) else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
      exact Finset.measurable_sum Finset.univ fun z _ ↦ Measurable.ite
        (measurableSet_eq_fun hV_meas measurable_const)
        ((measurable_clamp_Icc θ To g_log hg_log_cont).comp
          (measurable_fst.prodMk measurable_const))
        measurable_const
    have hm_τ : Measurable (fun ω ↦ revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω)) := by
      rw [show (fun ω ↦ revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω)) =
          fun ω ↦ if τ ω ∈ Set.Icc θ To then g_log (τ ω) (reverseProcess T M f (τ ω) ω) else 0 from
        funext fun ω ↦ by
          have hmem : τ ω ∈ Set.Icc θ To := hτ_bds ω
          dsimp only [g_log]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem hc]]
      exact hclamp_m.comp (hτ_meas.prodMk measurable_id)
    refine Integrable.of_bound hm_τ.aestronglyMeasurable C_log (ae_of_all _ fun ω ↦ ?_)
    have hC := hC_log (τ ω) (reverseProcess T M f (τ ω) ω)
    have hmem : τ ω ∈ Set.Icc θ To := hτ_bds ω
    dsimp only [g_log] at hC
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem hc] at hC
    simpa [Real.norm_eq_abs] using hC
  have hintθ : Integrable (fun ω ↦ revLogDensity T θ f (reverseProcess T M f θ ω)) μ :=
    integrable_comp_finite μ hVθ_meas _
  rw [scoreEnergyOn_def, hpart _ he_int, hpart _ hr1_int, hpart _ hr2_int,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx_emp : (Ax x).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hx_emp
    have hx_gap : 10 ≤ thetaGap T θ f ℓ x := by
      have hω₀E := hAE hω₀.1
      rw [activeEvent_def, Set.mem_ofPred_eq, hω₀.2] at hω₀E
      exact hω₀E
    have h_atom : (∫ ω in Ax x, deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 *
        e_score ω ∂μ) = deltaOfState T θ f ℓ x ^ 2 * ∫ ω in Ax x, e_score ω ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hAx_m x) fun ω hω ↦ ?_
      rw [hω.2]
    have h1 := stopped_score_energy_le μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ (hAx_meas x)
    have h2 : (∫ ω in Ax x, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
        revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) ≤
        ∫ _ in Ax x, (thetaGap T θ f ℓ x + 1 + Real.log (kappa a)) ∂μ := by
      refine integral_mono_ae (hintτ.sub hintθ).integrableOn
        (integrable_const _).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (ae_hasDistinctJumpTimes μ₀ T M),
        ae_restrict_mem (hAx_m x)] with ω hd hω
      have hsub := revLogDensity_revStoppingTime_sub_le ha0 ha1 hT hθTo hf ℓ ω hd
      change revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
          revLogDensity T θ f (reverseProcess T M f θ ω) ≤
        max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 + Real.log (kappa a) at hsub
      rw [thetaGap_def, ← hω.2]
      exact hsub
    have hδsq_nonneg : 0 ≤ deltaOfState T θ f ℓ x ^ 2 := sq_nonneg _
    have hκ_ratio_nonneg : 0 ≤ (kappa a - 1) / Real.log (kappa a) := div_nonneg hksub.le hlogk.le
    have hgap_pos : 0 < thetaGap T θ f ℓ x + 1 := by linarith
    have h_int_const : (∫ _ in Ax x, (thetaGap T θ f ℓ x + 1 + Real.log (kappa a)) ∂μ) =
        (thetaGap T θ f ℓ x + 1 + Real.log (kappa a)) * μ.real (Ax x) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h_r1_eval : (∫ ω in Ax x, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ) =
        (thetaGap T θ f ℓ x + 1)⁻¹ * μ.real (Ax x) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (μ := μ) (s := Ax x)
        (c := (thetaGap T θ f ℓ x + 1)⁻¹)]
      exact setIntegral_congr_fun (hAx_m x) fun ω hω ↦ by rw [hω.2]
    have h_r2_eval : (∫ ω in Ax x, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ) =
        (thetaGap T θ f ℓ x + 1)⁻¹ ^ 2 * μ.real (Ax x) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (μ := μ) (s := Ax x)
        (c := (thetaGap T θ f ℓ x + 1)⁻¹ ^ 2)]
      exact setIntegral_congr_fun (hAx_m x) fun ω hω ↦ by rw [hω.2]
    have h_alg : deltaOfState T θ f ℓ x ^ 2 * ((kappa a - 1) / Real.log (kappa a)) *
        (thetaGap T θ f ℓ x + 1 + Real.log (kappa a)) =
        25 * (kappa a / lambdaConst a) * (thetaGap T θ f ℓ x + 1)⁻¹ +
        25 * (kappa a - 1) * (thetaGap T θ f ℓ x + 1)⁻¹ ^ 2 := by
      have hδ_eq : deltaOfState T θ f ℓ x = 5 / (thetaGap T θ f ℓ x + 1) := by
        rw [deltaOfState_def, ite_eq_left_iff.mpr fun hc ↦ absurd hx_gap hc]
      rw [hδ_eq, lambdaConst_def]
      field_simp [hk0.ne', hksub.ne', hlogk.ne', hgap_pos.ne']
      ring
    calc (∫ ω in Ax x, deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 * e_score ω ∂μ)
        = deltaOfState T θ f ℓ x ^ 2 * ∫ ω in Ax x, e_score ω ∂μ := h_atom
      _ ≤ deltaOfState T θ f ℓ x ^ 2 *
          (((kappa a - 1) / Real.log (kappa a)) *
            ∫ ω in Ax x, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
              revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) :=
          mul_le_mul_of_nonneg_left h1 hδsq_nonneg
      _ ≤ deltaOfState T θ f ℓ x ^ 2 *
          (((kappa a - 1) / Real.log (kappa a)) *
            ∫ _ in Ax x, (thetaGap T θ f ℓ x + 1 + Real.log (kappa a)) ∂μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hκ_ratio_nonneg) hδsq_nonneg
      _ = (deltaOfState T θ f ℓ x ^ 2 * ((kappa a - 1) / Real.log (kappa a)) *
          (thetaGap T θ f ℓ x + 1 + Real.log (kappa a))) * μ.real (Ax x) := by
          rw [h_int_const]; ring
      _ = 25 * (kappa a / lambdaConst a) * ((thetaGap T θ f ℓ x + 1)⁻¹ * μ.real (Ax x)) +
          25 * (kappa a - 1) * ((thetaGap T θ f ℓ x + 1)⁻¹ ^ 2 * μ.real (Ax x)) := by
          rw [h_alg]; ring
      _ = 25 * (kappa a / lambdaConst a) *
            (∫ ω in Ax x, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ) +
          25 * (kappa a - 1) *
            (∫ ω in Ax x, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ) := by
          rw [h_r1_eval, h_r2_eval]
  · simp [Set.not_nonempty_iff_eq_empty.mp hx_emp]

/-- **Localized Duhamel identity (`eq:localized-Duhamel-power`)**: for any test function $\phi$ and
event $A \in \mathcal{F}_\theta$,
$\mathbb{E}[\mathbf{1}_A (\phi(W_{T_{\mathrm{o}}}) - \phi(V_{T_{\mathrm{o}}}))]
= \mathbb{E}[\mathbf{1}_A \int_\theta^\tau \mathcal{B}_t U_t(V_{t-}, W_{t-}) \, \mathrm{d}t]$. -/
theorem localized_duhamel_identity {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    ∫ ω in A, (φ (powerCoupledProcess T M f θ To ℓ To ω) -
        φ (reverseProcess T M f To ω)) ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc θ To, ∫ ω in A,
        (if t ≤ revStoppingTime T M f θ To ℓ ω then
          perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (duhamelVal a To T t f φ) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)
        else 0) ∂(cubePoissonMeasure μ₀ T M) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let τ := revStoppingTime T M f θ To ℓ
  have hAm := revFiltration_le n M θ A hA
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le n M θ) le_rfl
  have hVTo_meas : Measurable (reverseProcess T M f To) :=
    (measurable_reverseProcess_revFiltration T M f To).mono (revFiltration_le n M To) le_rfl
  have hWTo_meas : Measurable (powerCoupledProcess T M f θ To ℓ To) :=
    (measurable_powerCoupledProcess_revFiltration T M f hθTo le_rfl ℓ).mono
      (revFiltration_le n M To) le_rfl
  have hUθ_eq : (∫ ω in A, duhamelVal a To T θ f φ (reverseProcess T M f θ ω)
      (reverseProcess T M f θ ω) ∂μ) = ∫ ω in A, φ (reverseProcess T M f To ω) ∂μ :=
    setIntegral_duhamelVal_diag_eq μ₀ ha0 ha1 hT hθ0 hθTo hM hf φ hA
  have hint_W : Integrable (fun ω ↦ φ (powerCoupledProcess T M f θ To ℓ To ω)) μ :=
    integrable_comp_finite μ hWTo_meas φ
  have hint_V : Integrable (fun ω ↦ φ (reverseProcess T M f To ω)) μ :=
    integrable_comp_finite μ hVTo_meas φ
  have hint_Uθ : Integrable (fun ω ↦ duhamelVal a To T θ f φ (reverseProcess T M f θ ω)
      (reverseProcess T M f θ ω)) μ :=
    integrable_comp_finite μ hVθ_meas (fun x ↦ duhamelVal a To T θ f φ x x)
  rw [integral_sub hint_W.integrableOn hint_V.integrableOn, ← hUθ_eq,
    ← integral_sub hint_W.integrableOn hint_Uθ.integrableOn]
  let Ax : (Fin n → Bool) → Set (CubePoissonSpace n) :=
    fun x ↦ A ∩ {ω | reverseProcess T M f θ ω = x}
  have hAx_meas : ∀ x, MeasurableSet[revFiltration n M θ] (Ax x) := fun x ↦
    hA.inter ((measurable_reverseProcess_revFiltration T M f θ) (measurableSet_singleton x))
  have hAx_m : ∀ x, MeasurableSet (Ax x) := fun x ↦ revFiltration_le n M θ _ (hAx_meas x)
  have hpart_A : ∀ (g : CubePoissonSpace n → ℝ), Integrable g μ →
      (∫ ω in A, g ω ∂μ) = ∑ x : Fin n → Bool, ∫ ω in Ax x, g ω ∂μ := by
    intro g hg
    rw [← integral_indicator hAm]; simp_rw [← integral_indicator (hAx_m _)]
    rw [← integral_finsetSum Finset.univ fun x _ ↦ hg.indicator (hAx_m x)]
    congr 1; ext ω; by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (reverseProcess T M f θ ω)
          (fun x _ hx ↦ Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hx h.2.symm) _)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem (show ω ∈ Ax (reverseProcess T M f θ ω) from ⟨hω, rfl⟩)]
    · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
      intro x _; exact Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hω h.1) _
  have hint_sub : Integrable (fun ω ↦ φ (powerCoupledProcess T M f θ To ℓ To ω) -
      duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (reverseProcess T M f θ ω)) μ :=
    hint_W.sub hint_Uθ
  rw [hpart_A _ hint_sub]
  have h_atom_eq : ∀ x : Fin n → Bool, (∫ ω in Ax x,
      (φ (powerCoupledProcess T M f θ To ℓ To ω) -
        duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (reverseProcess T M f θ ω)) ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω in Ax x,
        (if t ≤ τ ω then
          perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (duhamelVal a To T t f φ) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)
        else 0) ∂μ := by
    intro x
    have hdyn := dynkin_coupledPairProcess_duhamel μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ
      (deltaOfState_nonneg T θ f ℓ x) (deltaOfState_lt_one T θ f ℓ x) φ
      (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ) (hAx_meas x)
    have hL : (∫ ω in Ax x, (φ (powerCoupledProcess T M f θ To ℓ To ω) -
        duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (reverseProcess T M f θ ω)) ∂μ) =
        ∫ ω in Ax x, (φ (coupledProcess T M f θ To ℓ (deltaOfState T θ f ℓ x)
          (reverseProcess T M f θ) To ω) -
          duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (reverseProcess T M f θ ω)) ∂μ :=
      setIntegral_congr_fun (hAx_m x) fun ω hω ↦ by
        dsimp only [powerCoupledProcess, powerCoupledPairProcess]; rw [hω.2]
    have hR : (∫ t in Set.Ioc θ To, ∫ ω in Ax x,
        (if t ≤ τ ω then
          perturbGen T t f (deltaOfState T θ f ℓ x) (duhamelVal a To T t f φ)
            (reverseProcessPre T M f t ω)
            (coupledProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x)
              (reverseProcess T M f θ) t ω)
        else 0) ∂μ) =
        ∫ t in Set.Ioc θ To, ∫ ω in Ax x,
          (if t ≤ τ ω then
            perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
              (duhamelVal a To T t f φ) (reverseProcessPre T M f t ω)
              (powerCoupledProcessPre T M f θ To ℓ t ω)
          else 0) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        setIntegral_congr_fun (hAx_m x) fun ω hω ↦ by
          dsimp only [powerCoupledProcessPre, powerCoupledPairProcessPre]; rw [hω.2]
    rw [hL, hdyn, hR]
  simp_rw [h_atom_eq]
  let G : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    if t ≤ τ ω then
      perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
        (duhamelVal a To T t f φ) (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω)
    else 0
  let p_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) → ℝ := fun t q ↦
    perturbGen T t f (deltaOfState T θ f ℓ q.1) (duhamelVal a To T t f φ) q.2.1 q.2.2
  have hp_cont : ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ p_fn t q) (Set.Icc θ To) := fun ⟨x₀, u, v⟩ ↦ by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    dsimp only [p_fn, perturbGen_def, diffY_def]
    have hcont_du : ∀ a' b', Continuous (fun s : Set.Icc θ To ↦ duhamelVal a To T s.1 f φ a' b') :=
      fun a' b' ↦ continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
        (hasDerivAt_duhamelVal ha0 ha1 hT hs.2 hf φ a' b').continuousAt.comp_of_eq
          continuousAt_subtype_val rfl
    refine continuous_sum_univ Finset.univ _ fun i _ ↦ ?_
    have hsc : Continuous (fun s : Set.Icc θ To ↦ scoreCoord T s.1 f i u) := by
      simp only [scoreCoord_def, edgeRatio_def]
      exact (continuous_const.sub (((continuous_heatFlow_sub T f (flipCoord u i)).comp
        continuous_subtype_val).div ((continuous_heatFlow_sub T f u).comp continuous_subtype_val)
        fun ⟨s, hs⟩ ↦ (heatFlow_pos hf (sub_nonneg.mpr (hs.2.trans hToT.le)) u).ne')).div_const 2
    have hbr : Continuous (fun s : Set.Icc θ To ↦ scoreCoord T s.1 f i u *
        if 0 < scoreCoord T s.1 f i u then
          duhamelVal a To T s.1 f φ u (flipCoord v i) - duhamelVal a To T s.1 f φ u v
        else
          duhamelVal a To T s.1 f φ (flipCoord u i) (flipCoord v i) -
            duhamelVal a To T s.1 f φ (flipCoord u i) v) := by
      simp_rw [mul_ite]
      refine Continuous.if (fun s hs ↦ ?_)
        (hsc.mul ((hcont_du u (flipCoord v i)).sub (hcont_du u v)))
        (hsc.mul ((hcont_du (flipCoord u i) (flipCoord v i)).sub
          (hcont_du (flipCoord u i) v)))
      simp [(frontier_lt_subset_eq continuous_const hsc hs).symm]
    have hpr : Continuous (fun s : Set.Icc θ To ↦
        powerSplitCoeff T s.1 f (deltaOfState T θ f ℓ x₀) i u) := by
      have her := continuous_edgeRatio_subtype (a := θ) hToT.le hf i u
      have hY : ∀ s : Set.Icc θ To, 0 < edgeRatio T s.1 f i u :=
        fun s ↦ edgeRatio_pos hf (s.2.2.trans hToT.le) i u
      have hδ₀ := deltaOfState_nonneg T θ f ℓ x₀
      have hpr_on : ContinuousOn (powerSplitRatio (deltaOfState T θ f ℓ x₀)) (Set.Ioi 0) := by
        set δ := deltaOfState T θ f ℓ x₀
        rcases eq_or_lt_of_le hδ₀ with h0 | hpos
        · refine (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ ?_
          simp only [← h0, powerSplitRatio_def, Real.rpow_zero, sub_self, zero_div, sub_zero,
            Real.rpow_one]
          split_ifs <;> rfl
        · have hd_rpow : ∀ p : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ p) p (1 : ℝ) := fun p ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log x * p)) p (1 : ℝ) := by
              have hl : HasDerivAt (fun x : ℝ ↦ Real.log x * p) (1⁻¹ * p) (1 : ℝ) :=
                (Real.hasDerivAt_log one_ne_zero).mul_const p
              simpa using hl.exp
            exact h1.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds zero_lt_one)
              fun x (hx : 0 < x) ↦ Real.rpow_def_of_pos hx p)
          intro y hy
          rcases lt_trichotomy y 1 with hlt | rfl | hgt
          · refine ContinuousAt.continuousWithinAt ?_
            have hcat : ContinuousAt
                (fun z : ℝ ↦ ((1 : ℝ) - z ^ δ) / ((1 : ℝ) - z)) y :=
              ((continuousAt_const.sub (Real.continuousAt_rpow_const y δ (Or.inl hy.ne'))).div
                (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hlt.ne'))
            exact hcat.congr (eventually_of_mem (Iio_mem_nhds hlt) fun z (hz : z < 1) ↦ by
              simp only [powerSplitRatio_def, hz, ↓reduceIte])
          · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
            have hL : Tendsto (powerSplitRatio δ) (nhdsWithin 1 (Set.Iio 1)) (nhds δ) :=
              ((hasDerivAt_iff_tendsto_slope.mp (hd_rpow δ)).mono_left
                (nhdsWithin_mono 1 (s := Set.Iio 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne)).congr'
                (eventually_nhdsWithin_of_forall fun z (hz : z < 1) ↦ by
                  simp only [slope_def_field, Real.one_rpow, powerSplitRatio_def, hz, ↓reduceIte]
                  rw [← neg_div_neg_eq (1 - z ^ δ) (1 - z)]; ring_nf)
            have hdR : HasDerivAt (fun x : ℝ ↦ x - x ^ (1 - δ)) δ 1 := by
              have hsub := (hasDerivAt_id (1 : ℝ)).sub (hd_rpow (1 - δ))
              refine hsub.congr_deriv ?_; ring
            have hR : Tendsto (powerSplitRatio δ) (nhdsWithin 1 (Set.Ioi 1)) (nhds δ) :=
              ((hasDerivAt_iff_tendsto_slope.mp hdR).mono_left
                (nhdsWithin_mono 1 (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne')).congr'
                (eventually_nhdsWithin_of_forall fun z (hz : 1 < z) ↦ by
                  simp only [slope_def_field, sub_self, sub_zero, Real.one_rpow,
                    powerSplitRatio_def, lt_asymm hz, ne_of_gt hz, ↓reduceIte])
            obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
            obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR ε hε
            refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
            simp only [powerSplitRatio_def, lt_irrefl, ↓reduceIte]
            rcases lt_trichotomy z 1 with hlt | rfl | hgt
            · exact hB₁ hlt (lt_of_lt_of_le hz (min_le_left _ _))
            · simpa using hε
            · exact hB₂ hgt (lt_of_lt_of_le hz (min_le_right _ _))
          · refine ContinuousAt.continuousWithinAt ?_
            have hcat : ContinuousAt
                (fun z : ℝ ↦ (z - z ^ (1 - δ)) / (z - (1 : ℝ))) y :=
              ((continuousAt_id.sub (Real.continuousAt_rpow_const y (1 - δ) (Or.inl hy.ne'))).div
                (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hgt.ne'))
            exact hcat.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : 1 < z) ↦ by
              simp only [powerSplitRatio_def, lt_asymm hz, ne_of_gt hz, ↓reduceIte])
      exact (hpr_on.comp_continuous her hY).congr fun s ↦ by
        simp [powerSplitCoeff_def]
    exact (hpr.mul hbr).congr fun s ↦ by dsimp only [Pi.mul_apply]; ring
  obtain ⟨Cp, hCp⟩ := exists_bound_clamp_Icc θ To p_fn hp_cont
  have hCp0 : 0 ≤ Cp := (abs_nonneg _).trans (hCp θ default)
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  have hW_lt_pair_meas : Measurable
      (fun p : ℝ × CubePoissonSpace n ↦ powerCoupledProcessPre T M f θ To ℓ p.1 p.2) := by
    let Q := CubePoissonSpace n × Fin n × ℝ × ℝ × ((Fin n → Bool) × (Fin n → Bool))
    intro S _
    have hpre : (fun p : ℝ × CubePoissonSpace n ↦
        powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ⁻¹' S =
        ⋃ x₀ : Fin n → Bool, {p : ℝ × CubePoissonSpace n | reverseProcess T M f θ p.2 = x₀} ∩
          ((fun p : ℝ × CubePoissonSpace n ↦ coupledProcessPre T M f θ To ℓ
            (deltaOfState T θ f ℓ x₀) (reverseProcess T M f θ) p.1 p.2) ⁻¹' S) := by
      ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨reverseProcess T M f θ p.2, rfl, h⟩, fun ⟨x₀, hx₀, h⟩ ↦ by
        simpa [powerCoupledProcessPre_def, powerCoupledPairProcessPre_def, hx₀] using h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun x₀ ↦
      (measurableSet_eq_fun (hVθ_meas.comp measurable_snd) measurable_const).inter ?_
    let δ := deltaOfState T θ f ℓ x₀
    have hstep_m : Measurable
        (fun q : Q ↦ coupledPairStep T M f θ To ℓ δ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
      have hm_ω : Measurable (fun q : Q ↦ q.1) := measurable_fst
      have hm_i : Measurable (fun q : Q ↦ q.2.1) := measurable_fst.comp measurable_snd
      have hm_s : Measurable (fun q : Q ↦ q.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hm_z : Measurable (fun q : Q ↦ q.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hm_u : Measurable (fun q : Q ↦ q.2.2.2.2.1) := measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hm_v : Measurable (fun q : Q ↦ q.2.2.2.2.2) := measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have h1 := (measurable_revStep T f).comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk
        (hm_z.prodMk hm_u))))
      have hbr_m : ∀ active : Bool, Measurable (fun q : Q ↦
          coupledStep T f δ active q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
        fun active ↦ by
          have hrate := measurable_coordRate (fun i s x ↦ coupledJumpRate T s f δ active i x)
            fun i x ↦ by
              simp only [coupledJumpRate_def, edgeRatio_def, powerSplitCoeff_def, scoreCoord_def]
              have her : Measurable (fun s : ℝ ↦
                  heatFlow (T - s) f (flipCoord x i) / heatFlow (T - s) f x) :=
                (continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
                  (continuous_heatFlow_sub T f x).measurable
              refine (her.div_const 2).add ?_
              cases active
              · simp [measurable_const]
              · have hpr_m : Measurable (powerSplitRatio δ) := by
                  rw [show powerSplitRatio δ = fun y ↦ if y < 1 then (1 - y ^ δ) / (1 - y)
                      else if y = 1 then δ else (y - y ^ (1 - δ)) / (y - 1) from
                    funext fun y ↦ powerSplitRatio_def δ y]
                  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
                    ((measurable_const.sub (measurable_id.pow_const δ)).div
                      (measurable_const.sub measurable_id))
                    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
                      measurable_const
                      ((measurable_id.sub (measurable_id.pow_const (1 - δ))).div
                        (measurable_id.sub measurable_const)))
                exact (hpr_m.comp her).mul ((measurable_const.sub her).div_const 2)
          have hm_rate : Measurable (fun q : Q ↦
              coupledJumpRate T q.2.2.1 f δ active q.2.1 q.2.2.2.2.1) := by
            change Measurable (fun q : Q ↦ (fun q' : CubePoissonSpace n × Fin n × ℝ × ℝ ×
                (Fin n → Bool) ↦ coupledJumpRate T q'.2.2.1 f δ active q'.2.1 q'.2.2.2.2)
              (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))
            exact hrate.comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk (hm_z.prodMk hm_u))))
          exact Measurable.ite (measurableSet_le hm_z hm_rate)
            ((Measurable.of_discrete (f := Function.uncurry (flipCoord (n := n)))).comp
              (hm_v.prodMk hm_i)) hm_v
      have heq : (fun q : Q ↦ coupledPairStep T M f θ To ℓ δ q.1 q.2.1 q.2.2.1 q.2.2.2.1
          q.2.2.2.2) = fun q ↦ if q.2.2.1 ≤ θ then (q.2.2.2.2.1, q.2.2.2.2.2) else
            (revStep T f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
              if q.2.2.1 ≤ τ q.1 then
                coupledStep T f δ true q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
              else
                coupledStep T f δ false q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
        ext q : 1; rw [coupledPairStep_def]
        by_cases hθ : q.2.2.1 ≤ θ <;> by_cases hτs : q.2.2.1 ≤ τ q.1 <;>
          simp [hθ, hτs, τ]
      rw [heq]
      exact Measurable.ite (measurableSet_le hm_s measurable_const) (hm_u.prodMk hm_v)
        (h1.prodMk (Measurable.ite (measurableSet_le hm_s (hτ_meas.comp hm_ω))
          (hbr_m true) (hbr_m false)))
    have hlt_m := measurable_snd.comp (measurable_jumpFoldLt T M
      (fun ω ↦ (reverseProcess T M f θ ω, reverseProcess T M f θ ω))
      (coupledPairStep T M f θ To ℓ δ) (hVθ_meas.prodMk hVθ_meas) hstep_m)
    exact hlt_m (Set.toFinite S).measurableSet
  have hG_pair_m : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then G p.1 p.2 else 0) := by
    have hm_clamp : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then
          p_fn p.1 (reverseProcess T M f θ p.2, reverseProcessPre T M f p.1 p.2,
            powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
        else 0) := by
      let Yp : ℝ × CubePoissonSpace n → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
        fun p ↦ (reverseProcess T M f θ p.2, reverseProcessPre T M f p.1 p.2,
          powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      have hYp : Measurable Yp :=
        (hVθ_meas.comp measurable_snd).prodMk
          ((measurable_reverseProcessPre T M f).prodMk hW_lt_pair_meas)
      rw [show (fun p : ℝ × CubePoissonSpace n ↦
          if p.1 ∈ Set.Icc θ To then p_fn p.1 (Yp p) else 0) = fun p ↦
          ∑ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
            if Yp p = q then (if p.1 ∈ Set.Icc θ To then p_fn p.1 q else 0) else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
      exact Finset.measurable_sum Finset.univ fun q _ ↦ Measurable.ite
        (measurableSet_eq_fun hYp measurable_const)
        ((measurable_clamp_Icc θ To p_fn hp_cont).comp (measurable_fst.prodMk measurable_const))
        measurable_const
    rw [show (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ To then G p.1 p.2 else 0) =
        fun p ↦ if p.1 ≤ τ p.2 then (if p.1 ∈ Set.Icc θ To then p_fn p.1
          (reverseProcess T M f θ p.2, reverseProcessPre T M f p.1 p.2,
            powerCoupledProcessPre T M f θ To ℓ p.1 p.2) else 0) else 0 from
      funext fun p ↦ by dsimp only [G, p_fn]; by_cases hp : p.1 ∈ Set.Icc θ To <;>
        by_cases hτ : p.1 ≤ τ p.2 <;> simp [hp, hτ]]
    exact Measurable.ite (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd))
      hm_clamp measurable_const
  have hG_int_t : ∀ t ∈ Set.Ioc θ To, Integrable (G t) μ := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc θ To := Set.Ioc_subset_Icc_self ht
    have hG_meas_t : Measurable (G t) := by
      have heq : G t = fun ω ↦ if t ∈ Set.Icc θ To then G t ω else 0 :=
        funext fun ω ↦ by simp [htIcc.1, htIcc.2]
      rw [heq]
      exact hG_pair_m.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound hG_meas_t.aestronglyMeasurable Cp (ae_of_all _ fun ω ↦ ?_)
    dsimp only [G]; split_ifs
    · simpa [Real.norm_eq_abs, htIcc.1, htIcc.2, p_fn] using hCp t
        (reverseProcess T M f θ ω, reverseProcessPre T M f t ω,
          powerCoupledProcessPre T M f θ To ℓ t ω)
    · simpa [norm_zero] using hCp0
  have h_sum_int : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      IntegrableOn (fun t ↦ ∫ ω in Ax x, G t ω ∂μ) (Set.Ioc θ To) volume := fun x _ ↦ by
    have hm_x : Measurable (fun t ↦ ∫ ω, (Ax x).indicator (fun _ ↦ (1 : ℝ)) ω *
        (if t ∈ Set.Icc θ To then G t ω else 0) ∂μ) :=
      (((measurable_const.indicator (hAx_m x)).comp measurable_snd).mul
        hG_pair_m).stronglyMeasurable.integral_prod_right'.measurable
    have hm_on : Measurable (fun t ↦ if t ∈ Set.Icc θ To then ∫ ω in Ax x, G t ω ∂μ else 0) := by
      convert hm_x using 1
      ext t; by_cases ht : t ∈ Set.Icc θ To
      · simp only [ht, ↓reduceIte, ← integral_indicator (hAx_m x)]
        congr 1; ext ω; by_cases hω : ω ∈ Ax x <;> simp [hω]
      · simp [ht]
    have hν_fin : IsFiniteMeasure (volume.restrict (Set.Ioc θ To)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have h_bdd : IntegrableOn (fun t ↦ if t ∈ Set.Icc θ To then ∫ ω in Ax x, G t ω ∂μ else 0)
        (Set.Ioc θ To) volume := by
      refine Integrable.of_bound hm_on.aestronglyMeasurable Cp (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc θ To
      · have hnorm : ‖∫ ω in Ax x, G t ω ∂μ‖ ≤ Cp := by
          rw [← integral_indicator (hAx_m x)]
          have hb : ‖∫ ω, (Ax x).indicator (G t) ω ∂μ‖ ≤ Cp * μ.real Set.univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ by
              by_cases hω : ω ∈ Ax x
              · rw [Set.indicator_of_mem hω]; dsimp only [G]; split_ifs
                · simpa [Real.norm_eq_abs, ht.1, ht.2, p_fn] using hCp t
                    (reverseProcess T M f θ ω, reverseProcessPre T M f t ω,
                      powerCoupledProcessPre T M f θ To ℓ t ω)
                · simpa [norm_zero] using hCp0
              · rw [Set.indicator_of_notMem hω, norm_zero]; exact hCp0)
          rwa [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hb
        simpa [ht] using hnorm
      · simp only [ht, ↓reduceIte, norm_zero]; exact hCp0
    exact h_bdd.congr_fun (fun t ht ↦ by
      simp [Set.Ioc_subset_Icc_self ht]) measurableSet_Ioc
  rw [← integral_finsetSum Finset.univ h_sum_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [hpart_A _ (hG_int_t t ht)]


/-- Elementary Cauchy–Schwarz inequality on a finite-measure space:
$\int f g \le \sqrt{\int f^2} \sqrt{\int g^2}$ for $L^2$-bounded measurable $f, g$. -/
lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := ∫ ω, f ω ^ 2 ∂μ
  let B : ℝ := ∫ ω, f ω * g ω ∂μ
  let C : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hC0 : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * f ω + g ω) ^ 2) =
        fun ω ↦ t ^ 2 * f ω ^ 2 + (2 * t * (f ω * g ω) + g ω ^ 2) := by
      ext ω; ring
    have hint1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) μ := hf2.const_mul (t ^ 2)
    have hint2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω) + g ω ^ 2) μ :=
      (hfg.const_mul (2 * t)).add hg2
    rw [hexp, integral_add hint1 hint2, integral_add (hfg.const_mul (2 * t)) hg2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hB_sq : B ^ 2 ≤ A * C := by
    by_cases hA_pos : 0 < A
    · have ht := hquad (-B / A)
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hcalc, div_nonneg_iff] at ht
      rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
    · have hA_zero : A = 0 := le_antisymm (not_lt.mp hA_pos) hA0
      rw [hA_zero] at hquad ⊢
      have hB_zero : B = 0 := by
        by_contra hBne
        have ht := hquad (-(C + 1) / (2 * B))
        have hcalc : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
          field_simp [hBne]; ring
        linarith
      rw [hB_zero]; norm_num
  calc B ≤ |B| := le_abs_self B
    _ ≤ Real.sqrt (A * C) := Real.abs_le_sqrt hB_sq
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA0 C

end LocalizedScoreAndDuhamel

end Papers.arxiv_2608_15515


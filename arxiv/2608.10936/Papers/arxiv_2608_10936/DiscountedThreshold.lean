module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Alexey Piunovskiy,
   Yi Zhang, "Threshold Structure of Optimal Policies in Restart POMDPs", arXiv:2608.10936 (v1),
   https://arxiv.org/abs/2608.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2608_10936.Bellman

/-!
# Elapsed-Time Threshold Structure and State Monotonicity for Discounted Cost

This module establishes the threshold structure of $\gamma$-discounted optimal policies for the
reduced Belief MDP under Assumption 1 (`OneStepCostDeterioration`), together with antitonicity
of the optimal threshold index $k^\star_\gamma(x)$ in the post-restart state $x$ under stochastic
monotonicity of $P$, and shows that the no-downward-move property implies Assumption 1.

## Main declarations

* `Papers.arxiv_2608_10936.iterKernelCost_mono`,
  `Papers.arxiv_2608_10936.lintegral_iterKernelCost_mono`: monotonicity of expected $k$-step
  state cost $(P^k F)(x)$ and $\int (P^k F)(x)\,\mu(dx)$ in elapsed time $k$ (`lem:PkF_increasing`).
* `Papers.arxiv_2608_10936.optimalDiscountedValue_monotone_k`: monotonicity of $k \mapsto
  V_\gamma(x, k)$ for every $x \in \mathbf{X}$.
* `Papers.arxiv_2608_10936.optimalThreshold`,
  `Papers.arxiv_2608_10936.optimalThresholdDetPolicy`,
  `Papers.arxiv_2608_10936.exists_discountedOptimal_thresholdPolicy`: definition of
  $k^\star_\gamma(x) \in \mathbb{N}_0 \cup \{\infty\}$ (`eq:kstar_def`) and existence of a
  $\gamma$-discounted optimal deterministic stationary policy with threshold structure
  (`thm:elapsed_time_threshold`).
* `Papers.arxiv_2608_10936.isStochasticallyMonotone_pow`,
  `Papers.arxiv_2608_10936.optimalDiscountedValue_monotone_x`,
  `Papers.arxiv_2608_10936.optimalThreshold_antitone`: preservation of stochastic monotonicity
  under kernel powers (`Daley1968`), monotonicity of $x \mapsto V_\gamma(x, k)$, and antitonicity
  $x \le_{\mathbf{X}} x' \implies k^\star_\gamma(x) \ge k^\star_\gamma(x')$
  (`thm:kstar_monotone_in_x`).
* `Papers.arxiv_2608_10936.oneStepCostDeterioration_of_hasNoDownwardMove`: implication from
  the no-downward-move condition (`eq:ND`) and monotonicity of $F$ to Assumption 1
  (`lem:ND_implies_PF_ge_F`).

## Source correspondence

* `main.tex` (Section 4):
  * : `iterKernelCost_mono`, `lintegral_iterKernelCost_mono`.
  * , , :
    `optimalThreshold`, `optimalThresholdDetPolicy`, `exists_discountedOptimal_thresholdPolicy`.
  * : `isStochasticallyMonotone_pow`,
    `optimalDiscountedValue_monotone_x`, `optimalThreshold_antitone`.
  * , :
    `oneStepCostDeterioration_of_hasNoDownwardMove`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_10936

section ElapsedTimeThreshold

variable {X : Type*} [MeasurableSpace X]

lemma iterKernelCost_le_succ (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (k : ℕ) (x : X) :
    iterKernelCost P k F x ≤ iterKernelCost P (k + 1) F x := by
  rw [iterKernelCost_succ_right P k hF x, iterKernelCost_def]
  exact lintegral_mono h1

/-- Pointwise monotonicity of $k \mapsto (P^k F)(x)$ under Assumption 1 (`ass:PFgeF`). -/
theorem iterKernelCost_mono (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (x : X) :
    Monotone (fun k : ℕ ↦ iterKernelCost P k F x) :=
  monotone_nat_of_le_succ fun k ↦ iterKernelCost_le_succ P hF h1 k x

/-- Lemma 1 (`lem:PkF_increasing`): under Assumption 1 (`ass:PFgeF`), for any measure $\mu$ on
$\mathbf{X}$ and $k \in \mathbb{N}_0$,
$\int_{\mathbf{X}} (P^{k+1} F)(x)\,\mu(dx) \ge \int_{\mathbf{X}} (P^k F)(x)\,\mu(dx)$. -/
theorem lintegral_iterKernelCost_mono (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (μ : Measure X) (k : ℕ) :
    ∫⁻ x, iterKernelCost P k F x ∂μ ≤ ∫⁻ x, iterKernelCost P (k + 1) F x ∂μ :=
  lintegral_mono fun x ↦ iterKernelCost_le_succ P hF h1 k x

lemma bellmanOp_monotone_k (P : Kernel X X) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0)
    {v : BeliefState X → ℝ≥0∞} (hv : ∀ x : X, Monotone (fun k : ℕ ↦ v (x, k))) (x : X) :
    Monotone (fun k : ℕ ↦ bellmanOp P ν F G γ v (x, k)) := by
  intro k₁ k₂ hk
  simp only [bellmanOp_apply]
  gcongr
  · exact iterKernelCost_mono P hF h1 x hk
  · exact hv x (Nat.add_le_add_right hk 1)

lemma valueIter_monotone_k (P : Kernel X X) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) (x : X) :
    Monotone (fun k : ℕ ↦ valueIter P ν F G γ m (x, k)) := by
  induction m generalizing x with
  | zero => intro _ _ _; exact le_rfl
  | succ m ih =>
    intro k₁ k₂ hk
    simp only [valueIter_succ]
    exact bellmanOp_monotone_k P ν hF h1 G γ ih x hk

/-- For each $x \in \mathbf{X}$, the optimal $\gamma$-discounted value $k \mapsto V_\gamma(x, k)$
is nondecreasing in the elapsed time $k \in \mathbb{N}_0$. -/
theorem optimalDiscountedValue_monotone_k (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (x : X) :
    Monotone (fun k : ℕ ↦
      optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k)) := by
  intro k₁ k₂ hk
  dsimp only
  rw [optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ (x, k₁),
    optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ (x, k₂)]
  exact iSup_mono fun m ↦ valueIter_monotone_k P ν hF h1 G γ m x hk

/-- Optimal restart threshold index (`eq:kstar_def`):
$k^\star_\gamma(x) := \inf\{k \in \mathbb{N}_0 : A(\gamma) \le G(n) + \gamma V_\gamma(x, k + 1)\}
\in \mathbb{N}_0 \cup \{\infty\}$. -/
noncomputable def optimalThreshold (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (x : X) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧
    restartDiscountedCost P ν F G γ ≤
      (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
        optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1)}

lemma optimalThreshold_le_coe_iff (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (x : X) (k : ℕ) :
    optimalThreshold P ν F G γ x ≤ (k : ℕ∞) ↔
      restartDiscountedCost P ν F G γ ≤
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1) := by
  constructor
  · intro hle
    by_contra hnot
    have hbound : ((k + 1 : ℕ) : ℕ∞) ≤ optimalThreshold P ν F G γ x := by
      refine le_sInf ?_
      rintro n ⟨j, rfl, hj⟩
      have hkj : k < j := by
        by_contra hjk
        have hle' : j + 1 ≤ k + 1 := by omega
        have hmono := optimalDiscountedValue_monotone_k P ν hF h1 G γ x hle'
        have hstep : (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
            optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, j + 1) ≤
            (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
            optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1) := by
          gcongr
        exact hnot (hj.trans hstep)
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hkj)
    have hcontr := hbound.trans hle
    rw [Nat.cast_le] at hcontr
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

lemma lt_optimalThreshold_iff (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (x : X) (k : ℕ) :
    (k : ℕ∞) < optimalThreshold P ν F G γ x ↔
      (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
        optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1) <
        restartDiscountedCost P ν F G γ := by
  rw [lt_iff_not_ge, optimalThreshold_le_coe_iff P ν hF h1 G γ x k, not_le]

/-- Canonical $\gamma$-discounted optimal threshold stationary policy $\varphi^\star_\gamma$
defined by `thresholdPolicy (optimalThreshold P ν F G γ)` (`Kostia2026Eqn08`). -/
noncomputable def optimalThresholdDetPolicy (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    DetStationaryPolicy (BeliefState X) RestartAction where
  act := thresholdPolicy (optimalThreshold P ν F G γ)
  measurable_act := by
    have heq : thresholdPolicy (optimalThreshold P ν F G γ) = fun s : BeliefState X ↦
        if restartDiscountedCost P ν F G γ ≤
          (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
            optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (s.1, s.2 + 1)
        then .restart else .noIntervention := by
      ext ⟨x, k⟩
      simp only [thresholdPolicy_apply, optimalThreshold_le_coe_iff P ν hF h1 G γ x k]
    rw [heq]
    have hv := measurable_optimalDiscountedValue P ν hF G γ
    have hR : Measurable (fun s : BeliefState X ↦
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (s.1, s.2 + 1)) :=
      measurable_const.add
        (measurable_const.mul (hv.comp (measurable_fst.prodMk (measurable_snd.add_const 1))))
    exact Measurable.ite (measurableSet_le measurable_const hR) measurable_const measurable_const

/-- Theorem 1 (`thm:elapsed_time_threshold`): under Assumption 1 (`ass:PFgeF`), for every
$\gamma \in (0, 1]$ there exists a $\gamma$-discounted optimal deterministic stationary policy
$\varphi^\star_\gamma$ having threshold structure in the elapsed time $k$ with threshold
$k^\star_\gamma(x) \in \mathbb{N}_0 \cup \{\infty\}$. -/
theorem exists_discountedOptimal_thresholdPolicy (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    ∃ φ : DetStationaryPolicy (BeliefState X) RestartAction,
      HasThresholdStructure φ.act ∧
      φ.act = thresholdPolicy (optimalThreshold P ν F G γ) ∧
      IsDiscountedOptimal (beliefKernel ν) (beliefStepCost P F G) γ φ.toPolicy := by
  refine ⟨optimalThresholdDetPolicy P ν hF h1 G γ,
    hasThresholdStructure_thresholdPolicy _, rfl, ?_⟩
  refine isDiscountedOptimal_of_attains_bellmanMin P ν hF G γ
    (optimalThresholdDetPolicy P ν hF h1 G γ) fun x k ↦ ?_
  dsimp only [optimalThresholdDetPolicy]
  rw [thresholdPolicy_apply]
  by_cases hle : optimalThreshold P ν F G γ x ≤ (k : ℕ∞)
  · simp only [hle, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro _; exact (optimalThreshold_le_coe_iff P ν hF h1 G γ x k).mp hle
  · simp only [hle, ↓reduceIte]
    constructor
    · intro _; exact le_of_lt ((lt_optimalThreshold_iff P ν hF h1 G γ x k).mp (not_le.mp hle))
    · intro h; cases h

end ElapsedTimeThreshold

section StateMonotonicity

variable {X : Type*} [MeasurableSpace X] [PartialOrder X]

/-- For a Markov kernel `P` on a partially ordered measurable space, the paper's bounded-monotone
expectation condition `IsStochasticallyMonotone P` (`main.tex:424`) is equivalent to PaperLib's
upper-set stochastic monotonicity `ProbabilityTheory.IsStochasticallyMonotoneKernel P`. -/
theorem isStochasticallyMonotone_iff_isStochasticallyMonotoneKernel
    (P : Kernel X X) [IsMarkovKernel P] :
    IsStochasticallyMonotone P ↔ ProbabilityTheory.IsStochasticallyMonotoneKernel P := by
  constructor
  · rw [ProbabilityTheory.isStochasticallyMonotoneKernel_iff]
    intro hP x₁ x₂ hx
    rw [ProbabilityTheory.isStochasticallyDominated_iff]
    refine ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
    have hmono : Monotone (U.indicator (1 : X → ℝ)) := fun a b hab ↦ by
      by_cases ha : a ∈ U
      · simp [ha, hU_upper hab ha]
      · by_cases hb : b ∈ U <;> simp [ha, hb]
    have hlow : BddBelow (Set.range (U.indicator (1 : X → ℝ))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have hup : BddAbove (Set.range (U.indicator (1 : X → ℝ))) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, rfl⟩
      by_cases hy : y ∈ U <;> simp [hy]
    have hint := hP (U.indicator (1 : X → ℝ)) (measurable_const.indicator hU_meas) hlow hup hmono hx
    dsimp only at hint
    rw [MeasureTheory.integral_indicator_one hU_meas,
      MeasureTheory.integral_indicator_one hU_meas,
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def] at hint
    exact (ENNReal.toReal_le_toReal (measure_ne_top (P x₁) U) (measure_ne_top (P x₂) U)).mp hint
  · intro hP g hg hlow hup hg_mono x₁ x₂ hx
    obtain ⟨a, ha⟩ := hlow
    obtain ⟨b, hb⟩ := hup
    have hint_of : ∀ x : X, Integrable g (P x) := fun x ↦ by
      refine Integrable.of_bound hg.aestronglyMeasurable (max |a| |b|) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      have hga : a ≤ g y := ha ⟨y, rfl⟩
      have hgb : g y ≤ b := hb ⟨y, rfl⟩
      have ha1 : -max |a| |b| ≤ a := by
        have : |a| ≤ max |a| |b| := le_max_left _ _
        linarith [neg_abs_le a]
      have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact (hP.isStochasticallyDominated hx).integral_le_of_monotone
      hg_mono hg (hint_of x₁) (hint_of x₂)

/-- Stochastic monotonicity is preserved under all kernel powers $P^k$ (`Daley1968`), deduced from
`ProbabilityTheory.IsStochasticallyMonotoneKernel.pow`. -/
theorem isStochasticallyMonotone_pow (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) (k : ℕ) :
    IsStochasticallyMonotone (P ^ k) := by
  have hPk : IsMarkovKernel (P ^ k) := by
    induction k with
    | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
    | succ j ih =>
      rw [pow_succ]
      change IsMarkovKernel ((P ^ j) ∘ₖ P)
      exact @Kernel.IsMarkovKernel.comp X X X _ _ _ (P ^ j) ih P _
  exact (isStochasticallyMonotone_iff_isStochasticallyMonotoneKernel (P ^ k)).mpr
    (((isStochasticallyMonotone_iff_isStochasticallyMonotoneKernel P).mp hP).pow k)

/-- If $F$ is measurable and nondecreasing and $P$ is stochastically monotone, then
$x \mapsto (P^k F)(x)$ is nondecreasing for every $k \in \mathbb{N}_0$. -/
theorem iterKernelCost_monotone_x (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) {F : X → ℝ≥0∞} (hF : Measurable F) (hF_mono : Monotone F)
    (k : ℕ) :
    Monotone (iterKernelCost P k F) := by
  have hPk : IsMarkovKernel (P ^ k) := by
    induction k with
    | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
    | succ k ihk =>
      rw [pow_succ]
      change IsMarkovKernel ((P ^ k) ∘ₖ P)
      exact @Kernel.IsMarkovKernel.comp X X X _ _ _ (P ^ k) ihk P _
  let FN : ℕ → X → ℝ≥0∞ := fun N y ↦ min (F y) (N : ℝ≥0∞)
  have hFN_meas : ∀ N, Measurable (FN N) := fun N ↦ hF.min measurable_const
  have hFN_mono : ∀ N, Monotone (FN N) := fun N y₁ y₂ hy ↦ min_le_min_right _ (hF_mono hy)
  have hFN_le : ∀ N y, FN N y ≤ (N : ℝ≥0∞) := fun N y ↦ min_le_right _ _
  have hFN_sup : ∀ y, (⨆ N : ℕ, FN N y) = F y := fun y ↦ by
    refine le_antisymm (iSup_le fun N ↦ min_le_left _ _) ?_
    cases hFy : F y with
    | top =>
      rw [top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge r
      have hN' : (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hN
      have heq : FN N y = (N : ℝ≥0∞) := by simp [FN, hFy]
      exact hN'.trans (heq ▸ le_iSup (fun n ↦ FN n y) N)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
      have hN' : (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
        exact_mod_cast hN
      have heq : FN N y = (r : ℝ≥0∞) := by
        simp [FN, hFy, min_eq_left hN']
      rw [← heq]
      exact le_iSup (fun n ↦ FN n y) N
  have hFN_int_mono : ∀ N : ℕ, Monotone (fun x : X ↦ ∫⁻ y, FN N y ∂((P ^ k) x)) := by
    intro N x₁ x₂ hx
    dsimp only
    let gN : X → ℝ := fun y ↦ (FN N y).toReal
    have hgN_meas : Measurable gN := ENNReal.measurable_toReal.comp (hFN_meas N)
    have hgN_low : BddBelow (Set.range gN) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact ENNReal.toReal_nonneg
    have hgN_up : BddAbove (Set.range gN) := by
      refine ⟨(N : ℝ), ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 : (FN N y).toReal ≤ (N : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (hFN_le N y)
      simpa using h1
    have hgN_mono : Monotone gN := fun y₁ y₂ hy ↦
      ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (hFN_le N y₂))
        (hFN_mono N hy)
    have hsm := isStochasticallyMonotone_pow P hP k gN hgN_meas hgN_low hgN_up hgN_mono hx
    dsimp only at hsm
    have hbochner : ∀ x : X, ∫ y, gN y ∂((P ^ k) x) = (∫⁻ y, FN N y ∂((P ^ k) x)).toReal := by
      intro x
      have hint_eq : ∫ y, gN y ∂((P ^ k) x) =
          (∫⁻ y, ENNReal.ofReal (gN y) ∂((P ^ k) x)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          hgN_meas.aestronglyMeasurable
      rw [hint_eq]
      congr 1
      refine lintegral_congr fun y ↦ ?_
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (hFN_le N y))
    rw [hbochner x₁, hbochner x₂] at hsm
    have hfin1 : ∫⁻ y, FN N y ∂((P ^ k) x₁) < ⊤ := by
      calc
        ∫⁻ y, FN N y ∂((P ^ k) x₁) ≤ ∫⁻ _, (N : ℝ≥0∞) ∂((P ^ k) x₁) := lintegral_mono (hFN_le N)
        _ = (N : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.natCast_lt_top N
    have hfin2 : ∫⁻ y, FN N y ∂((P ^ k) x₂) < ⊤ := by
      calc
        ∫⁻ y, FN N y ∂((P ^ k) x₂) ≤ ∫⁻ _, (N : ℝ≥0∞) ∂((P ^ k) x₂) := lintegral_mono (hFN_le N)
        _ = (N : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.natCast_lt_top N
    exact (ENNReal.toReal_le_toReal hfin1.ne hfin2.ne).mp hsm
  intro x₁ x₂ hx
  simp only [iterKernelCost_def]
  have h1 : (∫⁻ y, F y ∂((P ^ k) x₁)) = ⨆ N : ℕ, ∫⁻ y, FN N y ∂((P ^ k) x₁) := by
    rw [← lintegral_iSup hFN_meas (fun m n hmn y ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))]
    exact lintegral_congr fun y ↦ by rw [hFN_sup y]
  have h2 : (∫⁻ y, F y ∂((P ^ k) x₂)) = ⨆ N : ℕ, ∫⁻ y, FN N y ∂((P ^ k) x₂) := by
    rw [← lintegral_iSup hFN_meas (fun m n hmn y ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))]
    exact lintegral_congr fun y ↦ by rw [hFN_sup y]
  rw [h1, h2]
  exact iSup_mono fun N ↦ hFN_int_mono N hx

lemma bellmanOp_monotone_x (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (hF_mono : Monotone F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0)
    {v : BeliefState X → ℝ≥0∞} (hv : ∀ k : ℕ, Monotone (fun x : X ↦ v (x, k))) (k : ℕ) :
    Monotone (fun x : X ↦ bellmanOp P ν F G γ v (x, k)) := by
  intro x₁ x₂ hx
  simp only [bellmanOp_apply]
  gcongr
  · exact iterKernelCost_monotone_x P hP hF hF_mono k hx
  · exact hv (k + 1) hx

lemma valueIter_monotone_x (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (hF_mono : Monotone F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m k : ℕ) :
    Monotone (fun x : X ↦ valueIter P ν F G γ m (x, k)) := by
  induction m generalizing k with
  | zero => intro _ _ _; exact le_rfl
  | succ m ih =>
    intro x₁ x₂ hx
    simp only [valueIter_succ]
    exact bellmanOp_monotone_x P hP ν hF hF_mono G γ ih k hx

/-- Under stochastic monotonicity of $P$ and monotonicity of $F$, the optimal $\gamma$-discounted
value $x \mapsto V_\gamma(x, k)$ is nondecreasing in $x \in \mathbf{X}$ for every $k$. -/
theorem optimalDiscountedValue_monotone_x (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (hF_mono : Monotone F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (k : ℕ) :
    Monotone (fun x : X ↦
      optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k)) := by
  intro x₁ x₂ hx
  dsimp only
  rw [optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ (x₁, k),
    optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ (x₂, k)]
  exact iSup_mono fun m ↦ valueIter_monotone_x P hP ν hF hF_mono G γ m k hx

/-- Theorem 2 (`thm:kstar_monotone_in_x`): if $(\mathbf{X}, \le_{\mathbf{X}})$ is partially
ordered, $F$ is measurable and nondecreasing, $P$ is stochastically monotone, and Assumption 1
(`ass:PFgeF`) holds, then $x \mapsto k^\star_\gamma(x)$ is antitone:
$x \le_{\mathbf{X}} x' \implies k^\star_\gamma(x) \ge k^\star_\gamma(x')$. -/
theorem optimalThreshold_antitone (P : Kernel X X) [IsMarkovKernel P]
    (hP : IsStochasticallyMonotone P) (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (hF_mono : Monotone F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    Antitone (optimalThreshold P ν F G γ) := by
  intro x₁ x₂ hx
  refine le_sInf ?_
  rintro n ⟨k, rfl, hk⟩
  refine sInf_le ⟨k, rfl, hk.trans ?_⟩
  have hmono := optimalDiscountedValue_monotone_x P hP ν hF hF_mono G γ (k + 1) hx
  gcongr

/-- Lemma 2 (`lem:ND_implies_PF_ge_F`): if $(\mathbf{X}, \le_{\mathbf{X}})$ is partially ordered
with measurable principal upper sets $\uparrow x = [x, \infty)$, $F$ is nondecreasing, and $P$
satisfies the no-downward-move property $P(\uparrow x \mid x) = 1$ (`eq:ND`), then Assumption 1
(`ass:PFgeF`) holds. -/
theorem oneStepCostDeterioration_of_hasNoDownwardMove (P : Kernel X X) [IsMarkovKernel P]
    (hIci : ∀ x : X, MeasurableSet (Set.Ici x)) (hND : HasNoDownwardMove P)
    {F : X → ℝ≥0∞} (hF_mono : Monotone F) :
    OneStepCostDeterioration P F := by
  intro x
  rw [iterKernelCost_def, pow_one]
  have hae : ∀ᵐ y ∂(P x), F x ≤ F y := by
    rw [ae_iff]
    have hcompl : P x (Set.Ici x)ᶜ = 0 := by
      rw [measure_compl (hIci x) (measure_ne_top (P x) _), hND x, measure_univ, tsub_self]
    refine measure_mono_null (fun y hy ↦ ?_) hcompl
    exact fun hxy ↦ hy (hF_mono hxy)
  calc
    F x = ∫⁻ _, F x ∂(P x) := by simp
    _ ≤ ∫⁻ y, F y ∂(P x) := lintegral_mono_ae hae

end StateMonotonicity

end Papers.arxiv_2608_10936

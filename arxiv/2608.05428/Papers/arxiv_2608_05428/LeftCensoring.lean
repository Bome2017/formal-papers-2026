module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05428.OrderRank

/-!
# Multiple Left-Censoring Models and Discrete Power-CDF Characterization

Probabilistic analysis of multiple left-censoring models in which a nonnegative target lifetime
$Y$ competes with independent nonnegative censoring variables $C_1, \ldots, C_n$ so that the
observed maximum is $Z = \max\{Y, C_1, \ldots, C_n\}$ and the uncensored indicator is
$\delta = \mathbf{1}_{\{Y \ge C_j \text{ for all } j\}}$. Specializing the general order-statistic
and rank-indicator theory to the maximum order statistic ($k = n + 1$, index $i = 0$) yields a
reweighted probability measure $\mathbb{P}^*$ on $\mathbb{R}$ whose survival function agrees on
$[0, \infty)$ with the marginal survival function of $Z$ if and only if $Z$ and $\delta$ are
independent. For the discrete power-CDF family $F_\theta(k) = F_0(k)^\theta$ on $\mathbb{N}$,
ties at the minimum support point induce dependence unless the baseline law is a Dirac point mass.

## Main declarations

- `Papers.arxiv_2608_05428.leftCensoredTime`, `Papers.arxiv_2608_05428.leftCensoredIndicator`,
  `Papers.arxiv_2608_05428.leftCensoredWeight`, `Papers.arxiv_2608_05428.leftReweightedMeasure`:
  observed maximum, uncensored indicator, conditional uncensored weight, and reweighted law
  $\mathbb{P}^*$ for multiple left-censoring.
- `Papers.arxiv_2608_05428.survivalFun_leftReweightedMeasure_eq_iff_indepFun`,
  `Papers.arxiv_2608_05428.cdf_leftReweightedMeasure_eq_iff_indepFun`: reweighted survival and CDF
  characterizations of independence between `leftCensoredTime` and `leftCensoredIndicator`.
- `Papers.arxiv_2608_05428.discretePowerPMF`, `Papers.arxiv_2608_05428.discretePowerLaw`:
  discrete power-CDF laws $F_\theta(k) = F_0(k)^\theta$ on $\mathbb{N} \subset \mathbb{R}$, together
  with `Papers.arxiv_2608_05428.cdf_leftReweightedMeasure_discretePowerLaw_minSupport`,
  `Papers.arxiv_2608_05428.erratum_ex41_discretePowerLaw_not_indepFun`, and
  `Papers.arxiv_2608_05428.indepFun_leftCensored_discretePowerLaw_iff_exists_dirac`.

## Source correspondence

Formalizes Section 4.1 of `main.tex` (`arXiv:2608.05428`):
- `\label{cor:multiple-left-censoring}`: `leftCensoredTime`, `leftCensoredIndicator`,
  `leftCensoredWeight`, `leftReweightedMeasure`, `leftReweightedMeasure_real_apply`,
  `survivalFun_leftReweightedMeasure_eq_iff_indepFun`, `cdf_leftReweightedMeasure_eq_iff_indepFun`.
- Discrete power-CDF example (lines 1353--1409): `discretePowerPMF`, `discretePowerLaw`,
  `cdf_discretePowerLaw`, `cdf_discretePowerLaw_mul_prod`,
  `cdf_leftReweightedMeasure_discretePowerLaw_minSupport`,
  `erratum_ex41_discretePowerLaw_not_indepFun`,
  `indepFun_leftCensored_discretePowerLaw_iff_exists_dirac`.

## Formalization Notes

- **Section 4.1, discrete power-CDF example (lines 1353--1409)**: For a discrete baseline law
  $\mu_0$ on $\mathbb{N}$ with minimum support atom $k_0$, the event $\{Z \le k_0\}$ coincides
  almost surely with $\{Y = k_0,\; C_j = k_0\;\forall j\} \subseteq \{\delta = 1\}$, so the
  reweighted CDF at $k_0$ evaluates to
  $F^*(k_0) = F_0(k_0)^{\theta_Y + \sum_j \theta_j} / \mathbb{P}(\delta = 1)$
  (`cdf_leftReweightedMeasure_discretePowerLaw_minSupport`) rather than
  $F_0(k_0)^{\theta_Y + \sum_j \theta_j}$ whenever $\mathbb{P}(\delta = 1) < 1$. On the uniform
  two-point law on $\{0, 1\}$ with $n = 1$ and $\theta_Y = \theta_1 = 1$, $F^*(0) = 1/3 \ne 1/4$
  and $Z$ is not independent of $\delta$ (`erratum_ex41_discretePowerLaw_not_indepFun`). Within
  this discrete family for $n \ge 1$, $Z$ and $\delta$ are independent if and only if $\mu_0$ is a
  Dirac point mass (`indepFun_leftCensored_discretePowerLaw_iff_exists_dirac`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

/-! ### Multiple left-censoring model and reweighted survival characterization -/

section MultipleLeftCensoring

private lemma measurable_cons {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y) (hC : ∀ j, Measurable (C j)) :
    ∀ i : Fin (n + 1), Measurable (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C i) :=
  Fin.cases hY hC

private lemma ae_nonneg_cons {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) :
    ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, 0 ≤ Fin.cons (α := fun _ ↦ Ω → ℝ) Y C i ω :=
  Fin.cases hY hC

/-- Equivalence between joint independence of `Fin.cons Y (fun _ : Fin 1 ↦ C)` and pairwise
independence `IndepFun Y C P` on a probability space. -/
theorem iIndepFun_cons_singleton_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y C : Ω → ℝ} :
    iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y (fun _ : Fin 1 ↦ C)) P ↔ IndepFun Y C P := by
  refine ⟨fun h ↦ by simpa using h.indepFun (by decide : (0 : Fin 2) ≠ 1), fun h ↦ ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS
    rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact h.measure_inter_preimage_eq_mul _ _ (hsets 0 (by simp)) (hsets 1 (by simp))
  · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp

/-- Observed maximum $Z(\omega) = \max\{Y(\omega), C_1(\omega), \ldots, C_n(\omega)\}$ in the
multiple left-censoring model, realized as the `(n + 1)`-th order statistic of `Fin.cons Y C`. -/
@[expose] noncomputable def leftCensoredTime {n : ℕ} {Ω : Type*} (Y : Ω → ℝ)
    (C : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) ω

/-- Definitional expansion of `leftCensoredTime`. -/
theorem leftCensoredTime_def {n : ℕ} {Ω : Type*} (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    leftCensoredTime Y C ω = kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) ω := rfl

/-- Sublevel characterization of `leftCensoredTime`: `leftCensoredTime Y C ω ≤ z` holds if and only
if `Y ω ≤ z` and `C j ω ≤ z` for all `j : Fin n`. -/
theorem leftCensoredTime_le_iff {n : ℕ} {Ω : Type*} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {ω : Ω} {z : ℝ} :
    leftCensoredTime Y C ω ≤ z ↔ Y ω ≤ z ∧ ∀ j : Fin n, C j ω ≤ z := by
  rw [leftCensoredTime_def, kthOrderStat_self_eq_sup', Finset.sup'_le_iff]
  simp [Fin.forall_fin_succ]

@[simp, grind =]
theorem leftCensoredTime_zero {Ω : Type*} (Y : Ω → ℝ) (C : Fin 0 → Ω → ℝ) (ω : Ω) :
    leftCensoredTime Y C ω = Y ω :=
  eq_of_forall_ge_iff fun z ↦ by rw [leftCensoredTime_le_iff]; simp

@[simp, grind =]
theorem leftCensoredTime_one {Ω : Type*} (Y : Ω → ℝ) (C : Fin 1 → Ω → ℝ) (ω : Ω) :
    leftCensoredTime Y C ω = max (Y ω) (C 0 ω) :=
  eq_of_forall_ge_iff fun z ↦ by rw [leftCensoredTime_le_iff, max_le_iff]; simp

/-- Measurability of `leftCensoredTime Y C` when `Y` and all `C j` are measurable. -/
@[fun_prop]
theorem measurable_leftCensoredTime {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y) (hC : ∀ j, Measurable (C j)) :
    Measurable (leftCensoredTime Y C) :=
  measurable_kthOrderStat (measurable_cons hY hC) (n + 1)

/-- Survival function of `P.map (leftCensoredTime Y C)` under mutual independence of `Y` and `C`.
-/
theorem survivalFun_map_leftCensoredTime {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (z : ℝ) :
    survivalFun (P.map (leftCensoredTime Y C)) z =
      1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z) := by
  change survivalFun (P.map (kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1))) z = _
  rw [survivalFun_map_lastOrderStat_eq_one_sub_prod (measurable_cons hY hC) hindep (by omega) z,
    Fin.prod_univ_succ]
  simp

/-- Cumulative distribution function of `P.map (leftCensoredTime Y C)` as the product of the
marginal CDFs of `Y` and `C j` under mutual independence. -/
theorem cdf_map_leftCensoredTime {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (z : ℝ) :
    cdf (P.map (leftCensoredTime Y C)) z =
      cdf (P.map Y) z * ∏ j : Fin n, cdf (P.map (C j)) z := by
  have h := survivalFun_map_leftCensoredTime hY hC hindep z
  simp only [survivalFun_def, sub_sub_cancel] at h
  linarith

/-- Uncensored indicator $\delta(\omega) = \mathbf{1}_{\{\forall j,\; C_j(\omega) \le Y(\omega)\}}$
in the multiple left-censoring model. -/
@[expose] noncomputable def leftCensoredIndicator {n : ℕ} {Ω : Type*} (Y : Ω → ℝ)
    (C : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Set.indicator {ω' | ∀ j : Fin n, C j ω' ≤ Y ω'} 1 ω

/-- Definitional expansion of `leftCensoredIndicator`. -/
theorem leftCensoredIndicator_def {n : ℕ} {Ω : Type*} (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftCensoredIndicator Y C = Set.indicator {ω' | ∀ j : Fin n, C j ω' ≤ Y ω'} 1 := rfl

/-- Pointwise conditional evaluation of `leftCensoredIndicator`. -/
theorem leftCensoredIndicator_apply {n : ℕ} {Ω : Type*} (Y : Ω → ℝ) (C : Fin n → Ω → ℝ)
    (ω : Ω) :
    leftCensoredIndicator Y C ω = if ∀ j : Fin n, C j ω ≤ Y ω then 1 else 0 := by
  classical
  simp [leftCensoredIndicator_def, Set.indicator_apply]

/-- Identification of `leftCensoredIndicator Y C` with the maximum-rank indicator
`rankIndicator (Fin.cons Y C) (n + 1) 0`. -/
theorem leftCensoredIndicator_eq_rankIndicator {n : ℕ} {Ω : Type*} (Y : Ω → ℝ)
    (C : Fin n → Ω → ℝ) (ω : Ω) :
    leftCensoredIndicator Y C ω =
      rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 ω := by
  classical
  rw [leftCensoredIndicator_apply]
  have hiff : rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 ω = 1 ↔
      ∀ j : Fin n, C j ω ≤ Y ω := by
    rw [rankIndicator_last_eq_one_iff]; simp [Fin.forall_fin_succ]
  rcases rankIndicator_eq_one_or_zero (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 ω
    with h1 | h0
  · rw [h1, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hiff.mp h1))]
  · have hnot : ¬ ∀ j : Fin n, C j ω ≤ Y ω := fun hall ↦ by have := hiff.mpr hall; linarith
    rw [h0, ite_eq_right_iff.mpr fun hall ↦ False.elim (hnot hall)]

@[simp, grind =]
theorem leftCensoredIndicator_zero {Ω : Type*} (Y : Ω → ℝ) (C : Fin 0 → Ω → ℝ) (ω : Ω) :
    leftCensoredIndicator Y C ω = 1 := by simp [leftCensoredIndicator_apply]

@[simp, grind =]
theorem leftCensoredIndicator_one {Ω : Type*} (Y : Ω → ℝ) (C : Fin 1 → Ω → ℝ) (ω : Ω) :
    leftCensoredIndicator Y C ω = Set.indicator {ω' | C 0 ω' ≤ Y ω'} 1 ω := by
  classical
  simp [leftCensoredIndicator_apply, Set.indicator_apply]

@[simp, grind =]
theorem leftCensoredIndicator_eq_one_iff {n : ℕ} {Ω : Type*} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {ω : Ω} :
    leftCensoredIndicator Y C ω = 1 ↔ ∀ j : Fin n, C j ω ≤ Y ω := by
  classical
  simp [leftCensoredIndicator_apply]

/-- Measurability of `leftCensoredIndicator Y C` when `Y` and all `C j` are measurable. -/
@[fun_prop]
theorem measurable_leftCensoredIndicator {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y) (hC : ∀ j, Measurable (C j)) :
    Measurable (leftCensoredIndicator Y C) := by
  have heq : leftCensoredIndicator Y C =
      rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 :=
    funext (leftCensoredIndicator_eq_rankIndicator Y C)
  rw [heq]; exact measurable_rankIndicator (measurable_cons hY hC) (n + 1) 0

/-- Conditional uncensored weight $\prod_{j=1}^n (1 - S_{C_j}(y))$ evaluated at target threshold
`y : ℝ`. -/
@[expose] noncomputable def leftCensoredWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) : ℝ :=
  ∏ j : Fin n, (1 - survivalFun (P.map (C j)) y)

/-- Definitional expansion of `leftCensoredWeight`. -/
theorem leftCensoredWeight_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Fin n → Ω → ℝ) (y : ℝ) :
    leftCensoredWeight P C y = ∏ j : Fin n, (1 - survivalFun (P.map (C j)) y) := rfl

@[simp, grind =]
theorem leftCensoredWeight_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Fin 0 → Ω → ℝ) (y : ℝ) :
    leftCensoredWeight P C y = 1 := by simp [leftCensoredWeight_def]

@[simp, grind =]
theorem leftCensoredWeight_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Fin 1 → Ω → ℝ) (y : ℝ) :
    leftCensoredWeight P C y = 1 - survivalFun (P.map (C 0)) y := by simp [leftCensoredWeight_def]

/-- Product-of-CDFs representation of `leftCensoredWeight`:
`leftCensoredWeight P C y = ∏ j, cdf (P.map (C j)) y`. -/
theorem leftCensoredWeight_eq_prod_cdf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Fin n → Ω → ℝ) (y : ℝ) :
    leftCensoredWeight P C y = ∏ j : Fin n, cdf (P.map (C j)) y := by
  rw [leftCensoredWeight_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [survivalFun_def, sub_sub_cancel]

/-- `leftCensoredWeight` takes values in `[0, ∞)`. -/
theorem leftCensoredWeight_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Fin n → Ω → ℝ) (y : ℝ) :
    0 ≤ leftCensoredWeight P C y := by
  rw [leftCensoredWeight_eq_prod_cdf]
  exact Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (C j)) y

/-- Under mutual independence of `Y` and `C`, `leftCensoredWeight P C y` agrees with the general
maximum-rank weight `rankWeight P (Fin.cons Y C) (n + 1) 0 y`. -/
theorem leftCensoredWeight_eq_rankWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (y : ℝ) :
    leftCensoredWeight P C y =
      rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 y := by
  rw [rankWeight_last_eq_prod (measurable_cons hY hC) hindep 0 y, leftCensoredWeight_def]
  have herase : (Finset.univ.erase (0 : Fin (n + 1))) =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    exact Fin.cases ⟨fun h ↦ False.elim (h rfl), fun ⟨j, hj⟩ ↦ False.elim (Fin.succ_ne_zero j hj)⟩
      (fun j ↦ ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ Fin.succ_ne_zero j⟩) i
  rw [herase, Finset.prod_map]
  rfl

/-- Disintegration identity for `leftCensoredWeight`: under mutual independence of `Y` and `C`,
integrating `leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω)` recovers
`P.real {ω | Y ω ∈ A ∧ leftCensoredIndicator Y C ω = 1}`. -/
theorem integral_leftCensoredWeight_mul_indicator {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hY : Measurable Y) (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω, leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω) ∂P =
      P.real {ω | Y ω ∈ A ∧ leftCensoredIndicator Y C ω = 1} := by
  have heq : (fun ω ↦ leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω)) =
      fun ω ↦ rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0
          (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C 0 ω) *
        A.indicator 1 (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C 0 ω) := by
    ext ω; rw [Fin.cons_zero, leftCensoredWeight_eq_rankWeight hY hC hindep (Y ω)]
  rw [heq, integral_rankWeight_mul_indicator (measurable_cons hY hC) hindep (n + 1) 0 hA]
  congr 1; ext ω; simp [leftCensoredIndicator_eq_rankIndicator]

/-- Expectation of `leftCensoredWeight P C (Y ω)` equals the uncensored probability
`P.real {ω | leftCensoredIndicator Y C ω = 1}`. -/
theorem integral_leftCensoredWeight_eq_measureReal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hY : Measurable Y) (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) :
    ∫ ω, leftCensoredWeight P C (Y ω) ∂P =
      P.real {ω | leftCensoredIndicator Y C ω = 1} := by
  simpa using integral_leftCensoredWeight_mul_indicator hY hC hindep MeasurableSet.univ

/-- Reweighted Borel measure $\mathbb{P}^*$ on `ℝ` for multiple left-censoring, tilting `P` by
`ω ↦ leftCensoredWeight P C (Y ω)`, pushing forward along `Y`, and normalizing by its expectation.
-/
@[expose] noncomputable def leftReweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∫ ω, leftCensoredWeight P C (Y ω) ∂P))⁻¹ •
    (P.withDensity fun ω ↦ ENNReal.ofReal (leftCensoredWeight P C (Y ω))).map Y

/-- Definitional expansion of `leftReweightedMeasure`. -/
theorem leftReweightedMeasure_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftReweightedMeasure P Y C =
      (ENNReal.ofReal (∫ ω, leftCensoredWeight P C (Y ω) ∂P))⁻¹ •
        (P.withDensity fun ω ↦ ENNReal.ofReal (leftCensoredWeight P C (Y ω))).map Y := rfl

/-- Under mutual independence of `Y` and `C`, `leftReweightedMeasure P Y C` coincides with
`reweightedMeasure P (Fin.cons Y C) (n + 1) 0`. -/
theorem leftReweightedMeasure_eq_reweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hY : Measurable Y) (hC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) :
    leftReweightedMeasure P Y C =
      reweightedMeasure P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 := by
  have hw := funext (leftCensoredWeight_eq_rankWeight hY hC hindep)
  rw [leftReweightedMeasure_def, reweightedMeasure_def, Fin.cons_zero, hw]

/-- Whenever `Y` is measurable and `0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P`,
`leftReweightedMeasure P Y C` is a Borel probability measure. -/
theorem isProbabilityMeasure_leftReweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    IsProbabilityMeasure (leftReweightedMeasure P Y C) := by
  have hint : Integrable (fun ω ↦ leftCensoredWeight P C (Y ω)) P := by
    contrapose! hpos; rw [integral_undef hpos]
  have hlint : ∫⁻ ω, ENNReal.ofReal (leftCensoredWeight P C (Y ω)) ∂P =
      ENNReal.ofReal (∫ ω, leftCensoredWeight P C (Y ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ leftCensoredWeight_nonneg P C (Y ω))).symm
  refine ⟨?_⟩
  rw [leftReweightedMeasure_def, smul_apply, Measure.map_apply hY MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- Real evaluation of `leftReweightedMeasure P Y C` on a measurable set `A : Set ℝ` as a ratio of
weighted expectations. -/
theorem leftReweightedMeasure_real_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) {A : Set ℝ} (hA : MeasurableSet A) :
    (leftReweightedMeasure P Y C).real A =
      (∫ ω, leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω) ∂P) /
        (∫ ω, leftCensoredWeight P C (Y ω) ∂P) := by
  have hint : Integrable (fun ω ↦ leftCensoredWeight P C (Y ω)) P := by
    contrapose! hpos; rw [integral_undef hpos]
  have hintA : Integrable (fun ω ↦ leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω)) P := by
    have heq : (fun ω ↦ leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω)) =
        (Y ⁻¹' A).indicator (fun ω ↦ leftCensoredWeight P C (Y ω)) := by
      ext ω; by_cases h : Y ω ∈ A <;> simp [h]
    rw [heq]; exact hint.indicator (hY hA)
  have hnnA : 0 ≤ᵐ[P] fun ω ↦ leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω) :=
    ae_of_all _ fun ω ↦ mul_nonneg (leftCensoredWeight_nonneg P C (Y ω))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hlintA : ∫⁻ ω in Y ⁻¹' A, ENNReal.ofReal (leftCensoredWeight P C (Y ω)) ∂P =
      ENNReal.ofReal (∫ ω, leftCensoredWeight P C (Y ω) * A.indicator 1 (Y ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintA hnnA, ← lintegral_indicator (hY hA)]
    exact lintegral_congr fun ω ↦ by by_cases h : Y ω ∈ A <;> simp [h]
  rw [measureReal_def, leftReweightedMeasure_def, smul_apply, Measure.map_apply hY hA,
    withDensity_apply _ (hY hA), hlintA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnnA),
    div_eq_inv_mul]

/-- Quotient representation of `cdf (leftReweightedMeasure P Y C) z`. -/
theorem cdf_leftReweightedMeasure_eq_div {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hY : Measurable Y)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) (z : ℝ) :
    cdf (leftReweightedMeasure P Y C) z =
      (∫ ω, leftCensoredWeight P C (Y ω) * (Set.Iic z).indicator 1 (Y ω) ∂P) /
        (∫ ω, leftCensoredWeight P C (Y ω) ∂P) := by
  have inst := isProbabilityMeasure_leftReweightedMeasure hY hpos
  rw [cdf_eq_real, leftReweightedMeasure_real_apply hY hpos measurableSet_Iic]

/-- Necessary and sufficient reweighted-survival characterization of independence between the
observed maximum `leftCensoredTime Y C` and uncensored indicator `leftCensoredIndicator Y C` for
independent nonnegative random variables `Y, C_1, \ldots, C_n`. -/
theorem survivalFun_leftReweightedMeasure_eq_iff_indepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    (∀ z ≥ 0, survivalFun (leftReweightedMeasure P Y C) z =
        1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)) ↔
      IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  have hpos' : 0 < ∫ ω, rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0
      (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C 0 ω) ∂P := by
    convert hpos using 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      (leftCensoredWeight_eq_rankWeight hmeasY hmeasC hindep (Y ω)).symm)
  have hδ : leftCensoredIndicator Y C =
      rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1) 0 :=
    funext (leftCensoredIndicator_eq_rankIndicator Y C)
  change (∀ z ≥ 0, survivalFun (leftReweightedMeasure P Y C) z = _) ↔
    IndepFun (kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) (n + 1))
      (leftCensoredIndicator Y C) P
  rw [leftReweightedMeasure_eq_reweightedMeasure hmeasY hmeasC hindep, hδ,
    ← survivalFun_reweightedMeasure_eq_iff_indepFun (measurable_cons hmeasY hmeasC) hindep
      (ae_nonneg_cons hnnY hnnC) (by omega) le_rfl 0 hpos']
  refine forall₂_congr fun z _ ↦ ?_
  rw [← survivalFun_map_leftCensoredTime hmeasY hmeasC hindep z]; rfl

/-- Equivalent CDF formulation of `survivalFun_leftReweightedMeasure_eq_iff_indepFun`: on `[0, ∞)`,
`cdf (leftReweightedMeasure P Y C)` equals the product of the marginal CDFs if and only if
`leftCensoredTime Y C` and `leftCensoredIndicator Y C` are independent. -/
theorem cdf_leftReweightedMeasure_eq_iff_indepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    (∀ z ≥ 0, cdf (leftReweightedMeasure P Y C) z =
        cdf (P.map Y) z * ∏ j : Fin n, cdf (P.map (C j)) z) ↔
      IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  rw [← survivalFun_leftReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC hpos]
  refine forall₂_congr fun z _ ↦ ?_
  simp only [survivalFun_def, sub_sub_cancel]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end MultipleLeftCensoring

/-! ### Discrete power-CDF family and tie-induced dependence -/

section DiscretePowerFamily

/-- Probability mass weights on `ℕ` whose cumulative sums match `(μ₀.real {j | j ≤ k}) ^ θ` for
`0 < θ` and vanish when `θ ≤ 0`. -/
@[expose] noncomputable def discretePowerPMF (μ₀ : Measure ℕ) (θ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if 0 < θ then
    match k with
    | 0 => ENNReal.ofReal ((μ₀.real {0}) ^ θ)
    | m + 1 => ENNReal.ofReal ((μ₀.real {j | j ≤ m + 1}) ^ θ - (μ₀.real {j | j ≤ m}) ^ θ)
  else 0

/-- Definitional expansion of `discretePowerPMF`. -/
theorem discretePowerPMF_def (μ₀ : Measure ℕ) (θ : ℝ) (k : ℕ) :
    discretePowerPMF μ₀ θ k =
      if 0 < θ then
        match k with
        | 0 => ENNReal.ofReal ((μ₀.real {0}) ^ θ)
        | m + 1 => ENNReal.ofReal ((μ₀.real {j | j ≤ m + 1}) ^ θ - (μ₀.real {j | j ≤ m}) ^ θ)
      else 0 := rfl

@[simp, grind =]
theorem discretePowerPMF_of_nonpos (μ₀ : Measure ℕ) {θ : ℝ} (hθ : θ ≤ 0) (k : ℕ) :
    discretePowerPMF μ₀ θ k = 0 := by
  have hnot : ¬ 0 < θ := not_lt.mpr hθ
  simp [discretePowerPMF_def, hnot]

@[simp, grind =]
theorem discretePowerPMF_zero_of_pos (μ₀ : Measure ℕ) {θ : ℝ} (hθ : 0 < θ) :
    discretePowerPMF μ₀ θ 0 = ENNReal.ofReal ((μ₀.real {0}) ^ θ) := by
  simp [discretePowerPMF_def, hθ]

@[simp, grind =]
theorem discretePowerPMF_succ_of_pos (μ₀ : Measure ℕ) {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    discretePowerPMF μ₀ θ (m + 1) =
      ENNReal.ofReal ((μ₀.real {j | j ≤ m + 1}) ^ θ - (μ₀.real {j | j ≤ m}) ^ θ) := by
  simp [discretePowerPMF_def, hθ]

/-- Discrete Borel measure on `ℝ` supported on `ℕ ⊂ ℝ` with cumulative distribution function
$F_\theta(k) = F_0(k)^\theta$ on `ℕ` for `0 < θ`. -/
@[expose] noncomputable def discretePowerLaw (μ₀ : Measure ℕ) (θ : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ discretePowerPMF μ₀ θ k • Measure.dirac (k : ℝ)

/-- Definitional expansion of `discretePowerLaw`. -/
theorem discretePowerLaw_def (μ₀ : Measure ℕ) (θ : ℝ) :
    discretePowerLaw μ₀ θ =
      Measure.sum fun k : ℕ ↦ discretePowerPMF μ₀ θ k • Measure.dirac (k : ℝ) := rfl

/-- Evaluation of `discretePowerLaw μ₀ θ` on a measurable set `A : Set ℝ`. -/
theorem discretePowerLaw_apply (μ₀ : Measure ℕ) (θ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    discretePowerLaw μ₀ θ A =
      ∑' k : ℕ, discretePowerPMF μ₀ θ k * (Measure.dirac (k : ℝ)) A := by
  rw [discretePowerLaw_def, Measure.sum_apply _ hA]
  rfl

private lemma sum_discretePowerPMF_range (μ₀ : Measure ℕ) [IsFiniteMeasure μ₀] {θ : ℝ}
    (hθ : 0 < θ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), discretePowerPMF μ₀ θ k) =
      ENNReal.ofReal ((μ₀.real {j | j ≤ N}) ^ θ) := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, discretePowerPMF_zero_of_pos μ₀ hθ]
    have h0 : ({j : ℕ | j ≤ 0} : Set ℕ) = {0} := by ext j; simp
    rw [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, discretePowerPMF_succ_of_pos μ₀ hθ m]
    have hle : μ₀.real {j | j ≤ m} ≤ μ₀.real {j | j ≤ m + 1} :=
      measureReal_mono fun _ hj ↦ Nat.le_succ_of_le hj
    have hrpow := Real.rpow_le_rpow (measureReal_nonneg (μ := μ₀)) hle hθ.le
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg measureReal_nonneg θ) (sub_nonneg.mpr hrpow),
      add_sub_cancel]

/-- `discretePowerLaw μ₀ θ` assigns zero mass to `(-∞, 0)`. -/
@[simp, grind =]
theorem discretePowerLaw_Iio_zero (μ₀ : Measure ℕ) (θ : ℝ) :
    discretePowerLaw μ₀ θ (Set.Iio 0) = 0 := by
  rw [discretePowerLaw_apply μ₀ θ measurableSet_Iio]
  have hzero : ∀ k : ℕ, discretePowerPMF μ₀ θ k * (Measure.dirac (k : ℝ)) (Set.Iio 0) = 0 := by
    intro k
    rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (not_lt.mpr (Nat.cast_nonneg k)), mul_zero]
  simp_rw [hzero, tsum_zero]

/-- If `μ₀` assigns zero mass below `k₀ : ℕ` and `0 < θ`, then `discretePowerLaw μ₀ θ` assigns zero
mass to `(-∞, k₀)`. -/
theorem discretePowerLaw_Iio_natCast (μ₀ : Measure ℕ) {θ : ℝ} (hθ : 0 < θ) {k₀ : ℕ}
    (hk₀ : μ₀ {j | j < k₀} = 0) :
    discretePowerLaw μ₀ θ (Set.Iio (k₀ : ℝ)) = 0 := by
  rw [discretePowerLaw_apply μ₀ θ measurableSet_Iio]
  have hterm : ∀ k : ℕ,
      discretePowerPMF μ₀ θ k * (Measure.dirac (k : ℝ)) (Set.Iio (k₀ : ℝ)) = 0 := by
    intro k
    rcases lt_or_ge k k₀ with hlt | hge
    · have hle_zero : ∀ m : ℕ, m ≤ k → μ₀.real {j | j ≤ m} = 0 := fun m hm ↦ by
        have hsub : ({j : ℕ | j ≤ m} : Set ℕ) ⊆ {j | j < k₀} :=
          fun _ hj ↦ lt_of_le_of_lt (le_trans hj hm) hlt
        rw [measureReal_def, measure_mono_null hsub hk₀, ENNReal.toReal_zero]
      cases k with
      | zero =>
        have h0 : ({0} : Set ℕ) = {j | j ≤ 0} := by ext j; simp
        rw [discretePowerPMF_zero_of_pos μ₀ hθ, h0, hle_zero 0 le_rfl,
          Real.zero_rpow hθ.ne', ENNReal.ofReal_zero, zero_mul]
      | succ m =>
        rw [discretePowerPMF_succ_of_pos μ₀ hθ m, hle_zero (m + 1) le_rfl,
          hle_zero m (Nat.le_succ m), sub_self, ENNReal.ofReal_zero, zero_mul]
    · rw [Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (not_lt.mpr (Nat.cast_le.mpr hge)), mul_zero]
  simp_rw [hterm, tsum_zero]

/-- When `μ₀` is a probability measure on `ℕ` and `0 < θ`, `discretePowerLaw μ₀ θ` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_discretePowerLaw (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀] {θ : ℝ}
    (hθ : 0 < θ) :
    IsProbabilityMeasure (discretePowerLaw μ₀ θ) := by
  refine ⟨?_⟩
  rw [discretePowerLaw_apply μ₀ θ MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  have ht1 := (ENNReal.tendsto_nat_tsum (discretePowerPMF μ₀ θ)).comp (tendsto_add_atTop_nat 1)
  have hcdf_lim : Tendsto (fun N : ℕ ↦ μ₀.real {j | j ≤ N}) atTop (𝓝 1) := by
    have heq : (fun N : ℕ ↦ μ₀.real {j | j ≤ N}) =
        fun N : ℕ ↦ cdf (μ₀.map (Nat.cast : ℕ → ℝ)) (N : ℝ) := by
      ext N; rw [Measure.cdf_map_natCast μ₀ (Nat.cast_nonneg N), Nat.floor_natCast]; rfl
    rw [heq]
    exact (tendsto_cdf_atTop (μ₀.map (Nat.cast : ℕ → ℝ))).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), discretePowerPMF μ₀ θ k) atTop
      (𝓝 1) := by
    simp_rw [sum_discretePowerPMF_range μ₀ hθ]
    have hrpow : Tendsto (fun N : ℕ ↦ (μ₀.real {j | j ≤ N}) ^ θ) atTop (𝓝 ((1 : ℝ) ^ θ)) :=
      (Real.continuousAt_rpow_const 1 θ (Or.inl one_ne_zero)).tendsto.comp hcdf_lim
    rw [Real.one_rpow] at hrpow
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
  exact tendsto_nhds_unique ht1 ht2

/-- Closed-form CDF of `discretePowerLaw μ₀ θ` for `[IsProbabilityMeasure μ₀]` and `0 < θ`:
`if 0 ≤ x then (μ₀.real {j | j ≤ ⌊x⌋₊}) ^ θ else 0`. -/
theorem cdf_discretePowerLaw (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀] {θ : ℝ} (hθ : 0 < θ)
    (x : ℝ) :
    cdf (discretePowerLaw μ₀ θ) x =
      if 0 ≤ x then (μ₀.real {j | j ≤ ⌊x⌋₊}) ^ θ else 0 := by
  have inst := isProbabilityMeasure_discretePowerLaw μ₀ hθ
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, cdf_eq_real, measureReal_def,
      discretePowerLaw_apply μ₀ θ measurableSet_Iic,
      tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
    · have hsum : (∑ k ∈ Finset.range (⌊x⌋₊ + 1),
          discretePowerPMF μ₀ θ k * (Measure.dirac (k : ℝ)) (Set.Iic x)) =
          ∑ k ∈ Finset.range (⌊x⌋₊ + 1), discretePowerPMF μ₀ θ k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem
            ((Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
            Pi.one_apply, mul_one]
      rw [hsum, sum_discretePowerPMF_range μ₀ hθ ⌊x⌋₊,
        ENNReal.toReal_ofReal (Real.rpow_nonneg measureReal_nonneg θ)]
    · intro k hk
      have hnot : (k : ℝ) ∉ Set.Iic x := fun hle ↦
        (not_le.mpr (Nat.lt_of_not_ge fun hle' ↦
          hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle')))) ((Nat.le_floor_iff hx).mpr hle)
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem hnot, mul_zero]
  · rw [ite_eq_right hx]
    exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (discretePowerLaw μ₀ θ)
      (discretePowerLaw_Iio_zero μ₀ θ) (not_le.mp hx)

/-- At every natural point `(k : ℝ)`, `cdf (discretePowerLaw μ₀ θ) (k : ℝ)` equals
`cdf (μ₀.map (Nat.cast : ℕ → ℝ)) (k : ℝ) ^ θ`. -/
@[simp, grind =]
theorem cdf_discretePowerLaw_natCast (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀] {θ : ℝ}
    (hθ : 0 < θ) (k : ℕ) :
    cdf (discretePowerLaw μ₀ θ) (k : ℝ) =
      cdf (μ₀.map (Nat.cast : ℕ → ℝ)) (k : ℝ) ^ θ := by
  rw [cdf_discretePowerLaw μ₀ hθ (k : ℝ), ite_eq_left (Nat.cast_nonneg k),
    Measure.cdf_map_natCast μ₀ (Nat.cast_nonneg k), Nat.floor_natCast]; rfl

/-- Product-of-CDFs identity at natural points `(k : ℝ)` for independent components in the discrete
power-CDF family. -/
theorem cdf_discretePowerLaw_mul_prod {n : ℕ} (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀]
    {θY : ℝ} {θC : Fin n → ℝ} (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j) (k : ℕ) :
    cdf (discretePowerLaw μ₀ θY) (k : ℝ) * ∏ j : Fin n, cdf (discretePowerLaw μ₀ (θC j)) (k : ℝ) =
      cdf (μ₀.map (Nat.cast : ℕ → ℝ)) (k : ℝ) ^ (θY + ∑ j : Fin n, θC j) := by
  simp only [cdf_discretePowerLaw_natCast μ₀ hθY k,
    fun j ↦ cdf_discretePowerLaw_natCast μ₀ (hθC j) k]
  have hsum_pos : 0 < θY + ∑ j : Fin n, θC j :=
    add_pos_of_pos_of_nonneg hθY (Finset.sum_nonneg fun j _ ↦ (hθC j).le)
  rcases (cdf_nonneg (μ₀.map (Nat.cast : ℕ → ℝ)) (k : ℝ)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hθY.ne', zero_mul, Real.zero_rpow hsum_pos.ne']
  · rw [← Real.rpow_sum_of_pos hpos, ← Real.rpow_add hpos]

/-- For a Dirac baseline `μ₀ = Measure.dirac k₀` and `0 < θ`, `discretePowerLaw` equals
`Measure.dirac (k₀ : ℝ)`. -/
@[simp, grind =]
theorem discretePowerLaw_dirac (k₀ : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    discretePowerLaw (Measure.dirac k₀) θ = Measure.dirac (k₀ : ℝ) := by
  have inst := isProbabilityMeasure_discretePowerLaw (Measure.dirac k₀) hθ
  rw [← Measure.cdf_eq_iff, StieltjesFunction.ext_iff]
  intro x
  rw [cdf_discretePowerLaw (Measure.dirac k₀) hθ x, cdf_eq_real]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, measureReal_def, Measure.dirac_apply' k₀ (s := {j | j ≤ ⌊x⌋₊}) trivial,
      measureReal_def, Measure.dirac_apply' (k₀ : ℝ) measurableSet_Iic]
    by_cases hk : (k₀ : ℝ) ≤ x
    · rw [Set.indicator_of_mem ((Nat.le_floor_iff hx).mpr hk), Set.indicator_of_mem hk,
        Pi.one_apply, Pi.one_apply, ENNReal.toReal_one, Real.one_rpow]
    · rw [Set.indicator_of_notMem (fun hle ↦ hk ((Nat.le_floor_iff hx).mp hle)),
        Set.indicator_of_notMem hk, ENNReal.toReal_zero, Real.zero_rpow hθ.ne']
  · rw [ite_eq_right hx, measureReal_def, Measure.dirac_apply' (k₀ : ℝ) measurableSet_Iic,
      Set.indicator_of_notMem (fun hle ↦ hx ((Nat.cast_nonneg k₀).trans hle)), ENNReal.toReal_zero]

/-- At any threshold `k₀ : ℕ` with `μ₀ {j | j < k₀} = 0`, the sublevel event
`leftCensoredTime Y C ω ≤ (k₀ : ℝ)` coincides `P`-almost surely with the simultaneous tie event
`Y ω = (k₀ : ℝ) ∧ ∀ j, C j ω = (k₀ : ℝ)`. -/
theorem ae_leftCensoredTime_le_iff_eq_of_discretePowerLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ₀ : Measure ℕ} {θY : ℝ} {θC : Fin n → ℝ}
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hlawY : HasLaw Y (discretePowerLaw μ₀ θY) P)
    (hlawC : ∀ j, HasLaw (C j) (discretePowerLaw μ₀ (θC j)) P)
    {k₀ : ℕ} (hk₀ : μ₀ {j | j < k₀} = 0) :
    ∀ᵐ ω ∂P, leftCensoredTime Y C ω ≤ (k₀ : ℝ) ↔
      (Y ω = (k₀ : ℝ) ∧ ∀ j : Fin n, C j ω = (k₀ : ℝ)) := by
  have haeY : ∀ᵐ ω ∂P, (k₀ : ℝ) ≤ Y ω := by
    have hnull : (P.map Y) (Set.Iio (k₀ : ℝ)) = 0 := by
      rw [hlawY.map_eq]; exact discretePowerLaw_Iio_natCast μ₀ hθY hk₀
    exact (ae_of_ae_map hlawY.aemeasurable
      (measure_eq_zero_iff_ae_notMem.mp hnull)).mono fun _ h ↦ not_lt.mp h
  have haeC : ∀ j : Fin n, ∀ᵐ ω ∂P, (k₀ : ℝ) ≤ C j ω := fun j ↦ by
    have hnull : (P.map (C j)) (Set.Iio (k₀ : ℝ)) = 0 := by
      rw [(hlawC j).map_eq]; exact discretePowerLaw_Iio_natCast μ₀ (hθC j) hk₀
    exact (ae_of_ae_map (hlawC j).aemeasurable
      (measure_eq_zero_iff_ae_notMem.mp hnull)).mono fun _ h ↦ not_lt.mp h
  filter_upwards [haeY, ae_all_iff.mpr haeC] with ω hYge hCge
  rw [leftCensoredTime_le_iff]
  exact ⟨fun ⟨hYle, hCle⟩ ↦ ⟨le_antisymm hYle hYge, fun j ↦ le_antisymm (hCle j) (hCge j)⟩,
    fun ⟨hYeq, hCeq⟩ ↦ ⟨hYeq.le, fun j ↦ (hCeq j).le⟩⟩

/-- Exact minimum-support formula for `cdf (leftReweightedMeasure P Y C) (k₀ : ℝ)` under the
discrete power-CDF family: whenever `μ₀ {j | j < k₀} = 0` and `0 < μ₀.real {j | j ≤ k₀}`,
`cdf (leftReweightedMeasure P Y C) (k₀ : ℝ)` equals
`(μ₀.real {j | j ≤ k₀}) ^ (θY + ∑ j, θC j) / P.real {ω | leftCensoredIndicator Y C ω = 1}`. -/
theorem cdf_leftReweightedMeasure_discretePowerLaw_minSupport {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] {θY : ℝ} {θC : Fin n → ℝ}
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlawY : HasLaw Y (discretePowerLaw μ₀ θY) P)
    (hlawC : ∀ j, HasLaw (C j) (discretePowerLaw μ₀ (θC j)) P)
    {k₀ : ℕ} (hk₀_lt : μ₀ {j | j < k₀} = 0) (hk₀_pos : 0 < μ₀.real {j | j ≤ k₀}) :
    0 < P.real {ω | leftCensoredIndicator Y C ω = 1} ∧
      cdf (leftReweightedMeasure P Y C) (k₀ : ℝ) =
        (μ₀.real {j | j ≤ k₀}) ^ (θY + ∑ j : Fin n, θC j) /
          P.real {ω | leftCensoredIndicator Y C ω = 1} := by
  have hae_tie := ae_leftCensoredTime_le_iff_eq_of_discretePowerLaw hθY hθC hlawY hlawC hk₀_lt
  have hae_set : ({ω | Y ω ≤ (k₀ : ℝ) ∧ leftCensoredIndicator Y C ω = 1} : Set Ω) =ᵐ[P]
      {ω | leftCensoredTime Y C ω ≤ (k₀ : ℝ)} := by
    filter_upwards [hae_tie] with ω hω
    simp only [leftCensoredIndicator_eq_one_iff]
    exact ⟨fun ⟨hYle, hCle⟩ ↦ leftCensoredTime_le_iff.mpr ⟨hYle, fun j ↦ (hCle j).trans hYle⟩,
      fun hZle ↦ by
        rcases hω.mp hZle with ⟨hYeq, hCeq⟩
        exact ⟨hYeq.le, fun j ↦ by rw [hCeq j, hYeq]⟩⟩
  have hZ_prob : P.real {ω | leftCensoredTime Y C ω ≤ (k₀ : ℝ)} =
      (μ₀.real {j | j ≤ k₀}) ^ (θY + ∑ j : Fin n, θC j) := by
    have hmapZ : P.real {ω | leftCensoredTime Y C ω ≤ (k₀ : ℝ)} =
        cdf (P.map (leftCensoredTime Y C)) (k₀ : ℝ) := by
      rw [cdf_eq_real, map_measureReal_apply (measurable_leftCensoredTime hmeasY hmeasC)
        measurableSet_Iic]; rfl
    rw [hmapZ, cdf_map_leftCensoredTime hmeasY hmeasC hindep (k₀ : ℝ), hlawY.map_eq,
      show (∏ j : Fin n, cdf (P.map (C j)) (k₀ : ℝ)) =
        ∏ j : Fin n, cdf (discretePowerLaw μ₀ (θC j)) (k₀ : ℝ) from
        Finset.prod_congr rfl fun j _ ↦ by rw [(hlawC j).map_eq],
      cdf_discretePowerLaw_mul_prod μ₀ hθY hθC k₀,
      Measure.cdf_map_natCast μ₀ (Nat.cast_nonneg k₀), Nat.floor_natCast]; rfl
  have hnum_eq : P.real {ω | Y ω ≤ (k₀ : ℝ) ∧ leftCensoredIndicator Y C ω = 1} =
      (μ₀.real {j | j ≤ k₀}) ^ (θY + ∑ j : Fin n, θC j) :=
    (measureReal_congr hae_set).trans hZ_prob
  have hδ_pos : 0 < P.real {ω | leftCensoredIndicator Y C ω = 1} :=
    (Real.rpow_pos_of_pos hk₀_pos _).trans_le
      (hnum_eq.symm.trans_le (measureReal_mono fun _ h ↦ h.2))
  have hint_eq := integral_leftCensoredWeight_eq_measureReal hmeasY hmeasC hindep
  refine ⟨hδ_pos, ?_⟩
  rw [cdf_leftReweightedMeasure_eq_div hmeasY (by rwa [hint_eq]) (k₀ : ℝ),
    integral_leftCensoredWeight_mul_indicator hmeasY hmeasC hindep measurableSet_Iic, hint_eq]
  congr 1

/-- Counterexample on the uniform two-point baseline law `μ₀ = 2⁻¹ • dirac 0 + 2⁻¹ • dirac 1`
with `n = 1` and `θ_Y = θ_1 = 1`: `cdf (leftReweightedMeasure P Y C) 0 = 1 / 3` whereas
`(μ₀.real {j | j ≤ 0}) ^ (1 + 1) = 1 / 4`, and `leftCensoredTime Y C` is not independent of
`leftCensoredIndicator Y C`. -/
theorem erratum_ex41_discretePowerLaw_not_indepFun :
    let μ₀ : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    let P : Measure (ℝ × ℝ) := (discretePowerLaw μ₀ 1).prod (discretePowerLaw μ₀ 1)
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : Fin 1 → ℝ × ℝ → ℝ := fun _ ↦ Prod.snd
    IsProbabilityMeasure μ₀ ∧
      cdf (leftReweightedMeasure P Y C) 0 = 1 / 3 ∧
      (μ₀.real {j | j ≤ 0}) ^ ((1 : ℝ) + 1) = 1 / 4 ∧
      ¬ IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  intro μ₀ P Y C
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have instLaw := isProbabilityMeasure_discretePowerLaw μ₀ zero_lt_one
  have instP : IsProbabilityMeasure P := inferInstance
  have hμ₀_zero : μ₀.real {j | j ≤ 0} = 1 / 2 := by
    rw [show ({j : ℕ | j ≤ 0} : Set ℕ) = {0} from by ext j; simp, measureReal_def]
    simp only [μ₀, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0), Measure.dirac_apply' (1 : ℕ) trivial,
      Set.indicator_of_notMem (by simp : (1 : ℕ) ∉ ({0} : Set ℕ)), mul_one, mul_zero, add_zero,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hrpow_quarter : (μ₀.real {j | j ≤ 0}) ^ ((1 : ℝ) + 1) = 1 / 4 := by rw [hμ₀_zero]; norm_num
  have hμ₀_one : μ₀.real {j | j ≤ 1} = 1 := by
    have huniv : ({j : ℕ | j ≤ 1} : Set ℕ) =ᵐ[μ₀] Set.univ := by
      rw [Filter.eventuallyEqSet_iff, ae_iff,
        show {a : ℕ | ¬ (a ∈ ({j : ℕ | j ≤ 1} : Set ℕ) ↔ a ∈ (Set.univ : Set ℕ))} =
          {j | 1 < j} from by ext j; simp]
      simp only [μ₀, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' (0 : ℕ) trivial, Measure.dirac_apply' (1 : ℕ) trivial,
        Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp), mul_zero, add_zero]
    rw [measureReal_congr huniv, probReal_univ]
  have hlaw_eq : discretePowerLaw μ₀ 1 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    ext A hA
    rw [discretePowerLaw_apply μ₀ 1 hA, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one,
        discretePowerPMF_zero_of_pos μ₀ zero_lt_one, discretePowerPMF_succ_of_pos μ₀ zero_lt_one 0,
        show ({0} : Set ℕ) = {j | j ≤ 0} from by ext j; simp, hμ₀_zero, hμ₀_one, Real.rpow_one,
        Real.rpow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 from by norm_num,
        show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ from by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring_nf
    · intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 :=
        ⟨k - 2, by have := not_lt.mp fun hlt ↦ hk (Finset.mem_range.mpr hlt); omega⟩
      have h1_le : ∀ r : ℕ, 1 ≤ r → μ₀.real {j | j ≤ r} = 1 := fun r hr ↦
        le_antisymm measureReal_le_one (hμ₀_one ▸ measureReal_mono fun _ hj ↦ hj.trans hr)
      rw [discretePowerPMF_succ_of_pos μ₀ zero_lt_one (m + 1),
        h1_le (m + 2) (by omega), h1_le (m + 1) (by omega), sub_self, ENNReal.ofReal_zero, zero_mul]
  have hindep : iIndepFun (Fin.cons (α := fun _ ↦ ℝ × ℝ → ℝ) Y C) P :=
    iIndepFun_cons_singleton_iff.mpr (indepFun_prod measurable_id measurable_id)
  have hlawY : HasLaw Y (discretePowerLaw μ₀ 1) P :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hlawC : ∀ j : Fin 1, HasLaw (C j) (discretePowerLaw μ₀ 1) P :=
    fun _ ↦ ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hδ_prob : P.real {ω | leftCensoredIndicator Y C ω = 1} = 3 / 4 := by
    rw [← integral_leftCensoredWeight_eq_measureReal measurable_fst (fun _ ↦ measurable_snd) hindep]
    have hw : leftCensoredWeight P C = cdf (discretePowerLaw μ₀ 1) := funext fun y ↦ by
      rw [leftCensoredWeight_eq_prod_cdf, Fin.prod_univ_one, (hlawC 0).map_eq]
    rw [hw, ← integral_map measurable_fst.aemeasurable
      (monotone_cdf (discretePowerLaw μ₀ 1)).measurable.aestronglyMeasurable, hlawY.map_eq]
    nth_rw 1 [hlaw_eq]
    have hint0 : Integrable (cdf (discretePowerLaw μ₀ 1)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (lt_top_iff_ne_top.mpr (by norm_num))).smul_measure (by simp)
    have hint1 : Integrable (cdf (discretePowerLaw μ₀ 1)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (lt_top_iff_ne_top.mpr (by norm_num))).smul_measure (by simp)
    rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, cdf_discretePowerLaw μ₀ zero_lt_one 0,
      cdf_discretePowerLaw μ₀ zero_lt_one 1, ite_eq_left le_rfl, ite_eq_left zero_le_one,
      Nat.floor_zero, Nat.floor_one, hμ₀_zero, hμ₀_one, Real.rpow_one, Real.rpow_one,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hmin := (cdf_leftReweightedMeasure_discretePowerLaw_minSupport (θC := fun _ : Fin 1 ↦ 1)
    measurable_fst (fun _ ↦ measurable_snd) zero_lt_one (fun _ ↦ zero_lt_one) hindep hlawY hlawC
    (by rw [show ({j : ℕ | j < 0} : Set ℕ) = ∅ from by ext j; simp, measure_empty])
    (by rw [hμ₀_zero]; norm_num)).2
  rw [Nat.cast_zero, Fin.sum_univ_one, hrpow_quarter, hδ_prob] at hmin
  have hcdf_zero : cdf (leftReweightedMeasure P Y C) 0 = 1 / 3 := by linarith
  have hnot_indep : ¬ IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
    intro hInd
    have hnn_law : ∀ᵐ x ∂(discretePowerLaw μ₀ 1), 0 ≤ x :=
      (measure_eq_zero_iff_ae_notMem.mp (discretePowerLaw_Iio_zero μ₀ 1)).mono fun _ h ↦ not_lt.mp h
    have hcdf_eq := (cdf_leftReweightedMeasure_eq_iff_indepFun measurable_fst
      (fun _ ↦ measurable_snd) hindep
      (ae_of_ae_map measurable_fst.aemeasurable (hlawY.map_eq.symm ▸ hnn_law))
      (fun _ ↦ ae_of_ae_map measurable_snd.aemeasurable ((hlawC 0).map_eq.symm ▸ hnn_law))
      (by rw [integral_leftCensoredWeight_eq_measureReal measurable_fst (fun _ ↦ measurable_snd)
        hindep, hδ_prob]; norm_num)).mpr hInd 0 le_rfl
    rw [hcdf_zero, Fin.prod_univ_one, hlawY.map_eq, (hlawC 0).map_eq,
      cdf_discretePowerLaw μ₀ zero_lt_one 0, ite_eq_left le_rfl, Nat.floor_zero, hμ₀_zero,
      Real.rpow_one] at hcdf_eq
    linarith
  exact ⟨hprob_μ₀, hcdf_zero, hrpow_quarter, hnot_indep⟩

/-- Sharp characterization for the discrete power-CDF family with `1 ≤ n`: for mutually independent
`Y ~ discretePowerLaw μ₀ θY` and `C j ~ discretePowerLaw μ₀ (θC j)` (`θY > 0`, `θC j > 0`),
`leftCensoredTime Y C` and `leftCensoredIndicator Y C` are independent if and only if `μ₀` is a
single Dirac point mass on `ℕ`. -/
theorem indepFun_leftCensored_discretePowerLaw_iff_exists_dirac {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] {θY : ℝ} {θC : Fin n → ℝ}
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hn : 1 ≤ n) (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlawY : HasLaw Y (discretePowerLaw μ₀ θY) P)
    (hlawC : ∀ j, HasLaw (C j) (discretePowerLaw μ₀ (θC j)) P) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P ↔
      ∃ k₀ : ℕ, μ₀ = Measure.dirac k₀ := by
  constructor
  · intro hInd
    classical
    have hex : ∃ k : ℕ, 0 < μ₀.real {j | j ≤ k} :=
      Measure.exists_nat_lt_measureReal_Iic μ₀ (u := 0) zero_lt_one
    let k₀ : ℕ := Nat.find hex
    have hk₀_pos : 0 < μ₀.real {j | j ≤ k₀} := Nat.find_spec hex
    have hk₀_lt : μ₀ {j | j < k₀} = 0 := by
      cases hk0 : k₀ with
      | zero => simp
      | succ m =>
        have heq_zero : μ₀.real {j | j ≤ m} = 0 :=
          le_antisymm (not_lt.mp (Nat.find_min hex (by omega : m < k₀))) measureReal_nonneg
        rw [show ({j : ℕ | j < m + 1} : Set ℕ) = {j | j ≤ m} from by
          ext j; change j < m + 1 ↔ j ≤ m; omega]
        exact (measureReal_eq_zero_iff (μ := μ₀)).mp heq_zero
    obtain ⟨hδ_pos, hcdf_min⟩ := cdf_leftReweightedMeasure_discretePowerLaw_minSupport hmeasY
      hmeasC hθY hθC hindep hlawY hlawC hk₀_lt hk₀_pos
    have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
      ae_of_ae_map hmeasY.aemeasurable (hlawY.map_eq.symm ▸
        ((measure_eq_zero_iff_ae_notMem.mp (discretePowerLaw_Iio_zero μ₀ θY)).mono fun _ h ↦
          not_lt.mp h))
    have hnnC : ∀ j : Fin n, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
      ae_of_ae_map (hmeasC j).aemeasurable ((hlawC j).map_eq.symm ▸
        ((measure_eq_zero_iff_ae_notMem.mp (discretePowerLaw_Iio_zero μ₀ (θC j))).mono fun _ h ↦
          not_lt.mp h))
    have hpos_int : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P := by
      rwa [integral_leftCensoredWeight_eq_measureReal hmeasY hmeasC hindep]
    have hcdf_ind := (cdf_leftReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC
      hpos_int).mpr hInd (k₀ : ℝ) (Nat.cast_nonneg k₀)
    have hprod_eq : cdf (P.map Y) (k₀ : ℝ) * ∏ j : Fin n, cdf (P.map (C j)) (k₀ : ℝ) =
        (μ₀.real {j | j ≤ k₀}) ^ (θY + ∑ j : Fin n, θC j) := by
      rw [hlawY.map_eq, show (∏ j : Fin n, cdf (P.map (C j)) (k₀ : ℝ)) =
        ∏ j : Fin n, cdf (discretePowerLaw μ₀ (θC j)) (k₀ : ℝ) from
        Finset.prod_congr rfl fun j _ ↦ by rw [(hlawC j).map_eq],
        cdf_discretePowerLaw_mul_prod μ₀ hθY hθC k₀,
        Measure.cdf_map_natCast μ₀ (Nat.cast_nonneg k₀), Nat.floor_natCast]; rfl
    rw [hprod_eq, hcdf_min] at hcdf_ind
    have hrpow_pos := Real.rpow_pos_of_pos hk₀_pos (θY + ∑ j : Fin n, θC j)
    have hδ_one : P.real {ω | leftCensoredIndicator Y C ω = 1} = 1 := by
      rw [div_eq_iff hδ_pos.ne'] at hcdf_ind; nlinarith
    let j₀ : Fin n := ⟨0, hn⟩
    have hYC_ind : IndepFun Y (C j₀) P := by simpa using hindep.indepFun (Fin.succ_ne_zero j₀).symm
    have hcompl_zero : P.real {ω | leftCensoredIndicator Y C ω = 1}ᶜ = 0 := by
      have hm1 : MeasurableSet {ω | leftCensoredIndicator Y C ω = 1} :=
        measurable_leftCensoredIndicator hmeasY hmeasC (measurableSet_singleton 1)
      rw [probReal_compl_eq_one_sub hm1, hδ_one, sub_self]
    have hbad_zero : P.real (Y ⁻¹' Set.Iic (k₀ : ℝ) ∩ C j₀ ⁻¹' Set.Ioi (k₀ : ℝ)) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      rw [← hcompl_zero]
      refine measureReal_mono fun ω ⟨hYle, hCgt⟩ hδ1 ↦ ?_
      linarith [leftCensoredIndicator_eq_one_iff.mp hδ1 j₀, Set.mem_Iic.mp hYle,
        Set.mem_Ioi.mp hCgt]
    have hprod_bad : P.real (Y ⁻¹' Set.Iic (k₀ : ℝ) ∩ C j₀ ⁻¹' Set.Ioi (k₀ : ℝ)) =
        P.real (Y ⁻¹' Set.Iic (k₀ : ℝ)) * P.real (C j₀ ⁻¹' Set.Ioi (k₀ : ℝ)) := by
      rw [measureReal_def, hYC_ind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
        measurableSet_Ioi, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hY_k0 : P.real (Y ⁻¹' Set.Iic (k₀ : ℝ)) = (μ₀.real {j | j ≤ k₀}) ^ θY := by
      rw [← map_measureReal_apply hmeasY measurableSet_Iic, ← cdf_eq_real, hlawY.map_eq,
        cdf_discretePowerLaw μ₀ hθY (k₀ : ℝ), ite_eq_left (Nat.cast_nonneg k₀), Nat.floor_natCast]
    have hC_k0 : P.real (C j₀ ⁻¹' Set.Ioi (k₀ : ℝ)) =
        1 - (μ₀.real {j | j ≤ k₀}) ^ (θC j₀) := by
      rw [← map_measureReal_apply (hmeasC j₀) measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf, (hlawC j₀).map_eq,
        cdf_discretePowerLaw μ₀ (hθC j₀) (k₀ : ℝ), ite_eq_left (Nat.cast_nonneg k₀),
        Nat.floor_natCast]
    rw [hprod_bad, hY_k0, hC_k0, mul_eq_zero] at hbad_zero
    have hrpowY_pos := Real.rpow_pos_of_pos hk₀_pos θY
    have hrpowC_one : (μ₀.real {j | j ≤ k₀}) ^ (θC j₀) = 1 := by
      rcases hbad_zero with h1 | h2 <;> linarith
    have hp0_one : μ₀.real {j | j ≤ k₀} = 1 := by
      have h := congrArg (fun u : ℝ ↦ u ^ (θC j₀)⁻¹) hrpowC_one
      rwa [← Real.rpow_mul measureReal_nonneg, mul_inv_cancel₀ (hθC j₀).ne', Real.rpow_one,
        Real.one_rpow] at h
    have hsing_one : μ₀ {k₀} = 1 := by
      have hsub : ({j : ℕ | j < k₀} : Set ℕ) ⊆ {j | j ≤ k₀} := fun _ hj ↦ Nat.le_of_lt hj
      have hreal : μ₀.real {k₀} = 1 := by
        rw [show ({k₀} : Set ℕ) = {j | j ≤ k₀} \ {j | j < k₀} from by
          ext j; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]; omega,
          measureReal_sdiff hsub trivial, hp0_one,
          measureReal_def, hk₀_lt, ENNReal.toReal_zero, sub_zero]
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_one_iff _).mp hreal
    have hcompl_k0 : μ₀ ({k₀}ᶜ) = 0 := by
      have hprob := prob_compl_eq_one_sub (μ := μ₀) (s := {k₀}) trivial
      rwa [hsing_one, tsub_self] at hprob
    refine ⟨k₀, Measure.ext fun s _ ↦ ?_⟩
    by_cases hk : k₀ ∈ s
    · have hs' : s ∩ {k₀} = {k₀} := by ext j; simp [hk]
      rw [(measure_inter_add_sdiff s trivial).symm, hs', hsing_one,
        measure_mono_null (Set.sdiff_subset_compl s {k₀}) hcompl_k0, add_zero,
        Measure.dirac_apply_of_mem hk]
    · have hsub : s ⊆ {k₀}ᶜ := fun j hj hjk ↦ hk (hjk ▸ hj)
      rw [measure_mono_null hsub hcompl_k0,
        Measure.dirac_apply' (k₀ : ℕ) trivial, Set.indicator_of_notMem hk]
  · rintro ⟨k₀, rfl⟩
    have hae_dirac : ∀ {X : Ω → ℝ} {θ : ℝ}, Measurable X → 0 < θ →
        HasLaw X (discretePowerLaw (Measure.dirac k₀) θ) P → X =ᵐ[P] fun _ ↦ (k₀ : ℝ) :=
      fun {X θ} hmX hθ hlawX ↦ by
        have hnull : P {ω | X ω ≠ (k₀ : ℝ)} = 0 := by
          change P (X ⁻¹' ({(k₀ : ℝ)}ᶜ)) = 0
          rw [← Measure.map_apply hmX (measurableSet_singleton _).compl, hlawX.map_eq,
            discretePowerLaw_dirac k₀ hθ, Measure.dirac_apply' _ (measurableSet_singleton _).compl,
            Set.indicator_of_notMem (by simp)]
        exact eventuallyEq_iff_exists_mem.mpr ⟨{ω | X ω = (k₀ : ℝ)},
          mem_ae_iff.mpr hnull, fun _ h ↦ h⟩
    have haeδ : leftCensoredIndicator Y C =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_dirac hmeasY hθY hlawY,
        ae_all_iff.mpr fun j ↦ hae_dirac (hmeasC j) (hθC j) (hlawC j)] with ω hY hC
      exact leftCensoredIndicator_eq_one_iff.mpr fun j ↦ by rw [hC j, hY]
    exact (indepFun_const_right (leftCensoredTime Y C) (1 : ℝ)).congr
      Filter.EventuallyEq.rfl haeδ.symm

end DiscretePowerFamily

end Papers.arxiv_2608_05428

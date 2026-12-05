module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_31455.Renewal
public import TauCeti.Probability.Renewal.ElementaryTheorem

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Renewal.Measure

/-!
# Continuous-Time Bivariate Renewal Approximation (`arXiv:2606.31455`, Section 6.4)

Formalizes Section 6.4 (`\label{subsec:cont-approx}`, lines 2390--2612) of Leonidas Kordalis and
Samis Trevezas, *"Discrete time-multidimensional renewal theory and applications"*
(`arXiv:2606.31455`, `main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `contRenewalEpoch`, `contMultiCountENNReal`, `contMultiCount`, `contCDF`, `contRenewalFunc`,
  `bivStieltjesConv`, `integrable_contMultiCount`, `hasSum_contCDF_contRenewalFunc`,
  `contRenewalFunc_eq_renewalIntegral`: continuous-time bivariate renewal model, series
  $M = \sum_{n \ge 1} F^{\star n}$ (`\eqref{eq:renewal-series}`), and Hunter's integral equation
  $M = F + M \star F$ (`\eqref{eq:renewal-integral}`).
- `gridPoint`, `discretizeVec`, `gridCDF`, `gridCellPMF`, `gridRenewalFunc`,
  `gridRenewalFunc_eq_renewalEq`, `gridRenewalFunc_eq_convInv_mul`,
  `gridRenewalFunc_le_contRenewalFunc`: grid discretization at step sizes $h_1, h_2 > 0$,
  rectangle-increment pmf (`\eqref{eq:fh-cell}`), discrete renewal equation
  (`\eqref{eq:renewal-discrete-approx}`), solution (`\eqref{eq:Mh-solution}`), and upper bound.
- `ae_tendsto_contMultiCount_diag_div`, `min_inv_eq_inv_max`, `tendsto_contRenewalFunc_diag_div`:
  diagonal strong law $\lim_{t \to \infty} N(t, t)/t = \lim_{t \to \infty} M(t, t)/t =
  \min\{1/\mu_1, 1/\mu_2\} = 1/\max\{\mu_1, \mu_2\}$.
- `contCycleDur`, `contOperationalEvent`, `pairwise_disjoint_contOperationalEvent`,
  `contPointAvailability`, `hasSum_contPointAvailability`, `contUpSurvival`,
  `contPointAvailability_eq_renewalIntegral`, `gridUpSurvival`, `gridCyclePMF`,
  `gridAvailabilityApprox`, `existsUnique_gridAvailabilityApprox`: continuous-time bivariate
  alternating-renewal availability $A = S_U + A \star F_C$ (`\eqref{eq:avail-cont}`) and its grid
  discretization.

## Source correspondence

- `\label{subsec:cont-approx}` (L2392--2440), `\eqref{eq:renewal-integral}`,
  `\eqref{eq:renewal-series}`: `contRenewalEpoch`, `contMultiCountENNReal`, `contMultiCount`,
  `contCDF`, `contRenewalFunc`, `bivStieltjesConv`, `integrable_contMultiCount`,
  `hasSum_contCDF_contRenewalFunc`, `contRenewalFunc_eq_renewalIntegral`.
- `\eqref{eq:fh-cell}`, `\eqref{eq:renewal-discrete-approx}`, `\eqref{eq:Mh-solution}`
  (L2441--2488): `gridPoint`, `discretizeVec`, `gridCDF`, `gridCellPMF`,
  `gridCellPMF_eq_pmfSeq_discretize`, `gridCDF_eq_convConstOne_mul_gridCellPMF`,
  `gridCellPMF_apply_eq_rect_diff`, `gridRenewalFunc`, `gridRenewalFunc_eq_renewalEq`,
  `gridRenewalFunc_eq_convInv_mul`, `gridRenewalFunc_le_contRenewalFunc`.
- Diagonal renewal limit (L2497--2507): `ae_tendsto_contMultiCount_diag_div`,
  `min_inv_eq_inv_max`, `tendsto_contRenewalFunc_diag_div`.
- `\eqref{eq:avail-cont}` & discrete availability approximation (L2534--2579): `contCycleDur`,
  `contOperationalEvent`, `pairwise_disjoint_contOperationalEvent`, `contPointAvailability`,
  `hasSum_contPointAvailability`, `contUpSurvival`, `contPointAvailability_eq_renewalIntegral`,
  `gridUpSurvival`, `gridCyclePMF`, `gridAvailabilityApprox`,
  `existsUnique_gridAvailabilityApprox`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

section ContinuousRenewalModel

/-- Continuous-time bivariate renewal epoch $S_n(\omega) = \sum_{i=0}^{n-1} X_i(\omega)$ on
$\mathbb{R}_+^2$ with $S_0 = 0_2$ (`\label{subsec:cont-approx}`, L2397--2402). -/
def contRenewalEpoch {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (n : ℕ) (ω : Ω) : Fin 2 → ℝ≥0 :=
  ∑ i ∈ Finset.range n, X i ω

/-- Definitional formula for `contRenewalEpoch`. -/
theorem contRenewalEpoch_def {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (n : ℕ) (ω : Ω) :
    contRenewalEpoch X n ω = ∑ i ∈ Finset.range n, X i ω := (rfl)

@[simp] theorem contRenewalEpoch_zero {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (ω : Ω) :
    contRenewalEpoch X 0 ω = 0 := by simp [contRenewalEpoch_def]

@[simp] theorem contRenewalEpoch_one {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (ω : Ω) :
    contRenewalEpoch X 1 ω = X 0 ω := by simp [contRenewalEpoch_def]

theorem contRenewalEpoch_succ {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (n : ℕ) (ω : Ω) :
    contRenewalEpoch X (n + 1) ω = contRenewalEpoch X n ω + X n ω := by
  simp [contRenewalEpoch_def, Finset.sum_range_succ]

theorem contRenewalEpoch_add {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (m n : ℕ) (ω : Ω) :
    contRenewalEpoch X (m + n) ω =
      contRenewalEpoch X m ω + contRenewalEpoch (fun i ↦ X (m + i)) n ω := by
  simp [contRenewalEpoch_def, Finset.sum_range_add]

theorem monotone_contRenewalEpoch {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (ω : Ω) :
    Monotone fun n ↦ contRenewalEpoch X n ω :=
  monotone_nat_of_le_succ fun n ↦ by rw [contRenewalEpoch_succ]; exact le_self_add

theorem contRenewalEpoch_apply_eq_arrival {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (u : Fin 2) (n : ℕ) (ω : Ω) :
    contRenewalEpoch X n ω u = TauCeti.Probability.arrival (fun i ω' ↦ X i ω' u) n ω := by
  simp [contRenewalEpoch_def, TauCeti.Probability.arrival_def, Finset.sum_apply]

@[fun_prop] theorem measurable_contRenewalEpoch {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (contRenewalEpoch X n) := by
  simp only [funext (contRenewalEpoch_def X n)]
  exact Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ hX i

private lemma measurableSet_Iic_fin2 (x : Fin 2 → ℝ≥0) : MeasurableSet (Set.Iic x) := by
  rw [show Set.Iic x = {y : Fin 2 → ℝ≥0 | y 0 ≤ x 0} ∩ {y : Fin 2 → ℝ≥0 | y 1 ≤ x 1} by
    ext y; simp [Pi.le_def, Fin.forall_fin_two]]
  exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1) measurable_const)

private lemma measurable_sub_fin2 :
    Measurable (fun p : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ p.1 - p.2) :=
  measurable_fst.sub measurable_snd

/-- Extended-valued continuous-time bivariate counting process
$N_\infty(x) = \#\{n \ge 1 : S_n \le_2 x\}$. -/
noncomputable def contMultiCountENNReal {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, if contRenewalEpoch X (n + 1) ω ≤ x then 1 else 0

/-- Definitional formula for `contMultiCountENNReal`. -/
theorem contMultiCountENNReal_def {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) :
    contMultiCountENNReal X x ω =
      ∑' n : ℕ, if contRenewalEpoch X (n + 1) ω ≤ x then 1 else 0 := (rfl)

@[fun_prop] theorem measurable_contMultiCountENNReal {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hX : ∀ n, Measurable (X n)) (x : Fin 2 → ℝ≥0) :
    Measurable (contMultiCountENNReal X x) := by
  simp only [funext (contMultiCountENNReal_def X x)]
  refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_contRenewalEpoch hX (n + 1)) (measurableSet_Iic_fin2 x)

private lemma contMultiCountENNReal_eq_sum_range {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} {n : ℕ} (h : ¬ contRenewalEpoch X (n + 1) ω ≤ x) :
    contMultiCountENNReal X x ω =
      ∑ j ∈ Finset.range n, if contRenewalEpoch X (j + 1) ω ≤ x then 1 else 0 := by
  rw [contMultiCountENNReal_def]
  refine tsum_eq_sum fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦ False.elim <| h ?_
  rw [Finset.mem_range, not_lt] at hj
  exact (monotone_contRenewalEpoch X ω (Nat.succ_le_succ hj)).trans hle

@[simp] theorem natCast_le_contMultiCountENNReal_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} {n : ℕ} :
    (n : ℝ≥0∞) ≤ contMultiCountENNReal X x ω ↔ contRenewalEpoch X n ω ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | n
    · simp
    by_contra hnot
    have hle : contMultiCountENNReal X x ω ≤ n := by
      rw [contMultiCountENNReal_eq_sum_range hnot]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    exact absurd (h.trans hle) (by rw [Nat.cast_le]; omega)
  · calc (n : ℝ≥0∞) = ∑ j ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
      _ = ∑ j ∈ Finset.range n, if contRenewalEpoch X (j + 1) ω ≤ x then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦
          (ite_eq_left_iff.mpr fun h' ↦ False.elim <| h' <|
            (monotone_contRenewalEpoch X ω (Finset.mem_range.1 hj)).trans h).symm
      _ ≤ contMultiCountENNReal X x ω := sum_le_tsum _

theorem contMultiCountENNReal_eq_natCast_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} {n : ℕ} :
    contMultiCountENNReal X x ω = n ↔
      contRenewalEpoch X n ω ≤ x ∧ ¬ contRenewalEpoch X (n + 1) ω ≤ x := by
  refine ⟨fun h ↦ ⟨natCast_le_contMultiCountENNReal_iff.1 h.ge, fun h' ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hle := natCast_le_contMultiCountENNReal_iff.2 h'
    rw [h, Nat.cast_le] at hle; omega
  · rw [contMultiCountENNReal_eq_sum_range h₂]
    calc ∑ j ∈ Finset.range n, (if contRenewalEpoch X (j + 1) ω ≤ x then 1 else 0 : ℝ≥0∞)
        = ∑ j ∈ Finset.range n, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_left_iff.mpr fun h' ↦ False.elim <| h' <|
              (monotone_contRenewalEpoch X ω (Finset.mem_range.1 hj)).trans h₁
      _ = n := by simp

@[simp] theorem contMultiCountENNReal_eq_top_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} :
    contMultiCountENNReal X x ω = ⊤ ↔ ∀ n, contRenewalEpoch X n ω ≤ x := by
  refine ⟨fun h n ↦ natCast_le_contMultiCountENNReal_iff.1 (h ▸ le_top), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  exact (natCast_le_contMultiCountENNReal_iff.2 (h n)).not_gt hn

@[simp] theorem contMultiCountENNReal_lt_top_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} :
    contMultiCountENNReal X x ω < ⊤ ↔ ∃ n, ¬ contRenewalEpoch X n ω ≤ x := by
  simp [lt_top_iff_ne_top, contMultiCountENNReal_eq_top_iff]

theorem exists_contMultiCountENNReal_eq_natCast {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} (h : contMultiCountENNReal X x ω ≠ ⊤) :
    ∃ n : ℕ, contMultiCountENNReal X x ω = n := by
  classical
  have hex := contMultiCountENNReal_lt_top_iff.1 (lt_top_iff_ne_top.2 h)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_add_one.2 <| Nat.pos_of_ne_zero fun h0 ↦ by simpa [h0] using Nat.find_spec hex
  refine ⟨m, contMultiCountENNReal_eq_natCast_iff.2 ⟨not_not.mp (Nat.find_min hex (by omega)), ?_⟩⟩
  simpa [hm] using Nat.find_spec hex

theorem contMultiCountENNReal_le_l1RenewalCount {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) :
    contMultiCountENNReal X x ω ≤
      TauCeti.Probability.renewalCount (fun i ω' ↦ X i ω' 0 + X i ω' 1) (x 0 + x 1) ω := by
  rw [contMultiCountENNReal_def, TauCeti.Probability.renewalCount_def]
  refine tsum_le_tsum fun n ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    simpa [TauCeti.Probability.arrival_def, contRenewalEpoch_def, Finset.sum_apply,
      Finset.sum_add_distrib] using add_le_add (h1 0) (h1 1)
  · exact zero_le
  · exact le_rfl

/-- Natural-valued continuous-time bivariate counting process
$N(x_1, x_2) = \sup\{n \in \mathbb{N} : S_n \le_2 (x_1, x_2)\}$ (`\label{subsec:cont-approx}`,
L2407), taking value `0` on explosive paths. -/
noncomputable def contMultiCount {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) : ℕ :=
  by classical exact if h : ∃ n, ¬ contRenewalEpoch X n ω ≤ x then Nat.find h - 1 else 0

/-- Definitional formula for `contMultiCount`. -/
theorem contMultiCount_def {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) (ω : Ω) :
    contMultiCount X x ω =
      by classical exact if h : ∃ n, ¬ contRenewalEpoch X n ω ≤ x then Nat.find h - 1 else 0 :=
  (rfl)

theorem contMultiCount_eq_floor_toReal {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) :
    contMultiCount X x ω = ⌊(contMultiCountENNReal X x ω).toReal⌋₊ := by
  classical
  rw [contMultiCount_def]
  split_ifs with hex
  · obtain ⟨m, hm⟩ :=
      exists_contMultiCountENNReal_eq_natCast (contMultiCountENNReal_lt_top_iff.mpr hex).ne
    obtain ⟨hle, hgt⟩ := contMultiCountENNReal_eq_natCast_iff.mp hm
    have hfind : Nat.find hex = m + 1 := by
      refine le_antisymm (Nat.find_le hgt) ?_
      by_contra hlt
      exact Nat.find_spec hex ((monotone_contRenewalEpoch X ω (by omega)).trans hle)
    simp [hm, hfind]
  · push Not at hex
    simp [contMultiCountENNReal_eq_top_iff.mpr hex]

theorem natCast_contMultiCount_eq {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} (h : ∃ n : ℕ, ¬ contRenewalEpoch X n ω ≤ x) :
    (contMultiCount X x ω : ℝ≥0∞) = contMultiCountENNReal X x ω := by
  obtain ⟨m, hm⟩ :=
    exists_contMultiCountENNReal_eq_natCast (contMultiCountENNReal_lt_top_iff.mpr h).ne
  simp [contMultiCount_eq_floor_toReal, hm]

theorem natCast_contMultiCount_le {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (ω : Ω) :
    (contMultiCount X x ω : ℝ≥0∞) ≤ contMultiCountENNReal X x ω := by
  by_cases h : ∃ n : ℕ, ¬ contRenewalEpoch X n ω ≤ x
  · exact (natCast_contMultiCount_eq h).le
  · push Not at h; rw [contMultiCountENNReal_eq_top_iff.mpr h]; exact le_top

@[fun_prop] theorem measurable_contMultiCount {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hX : ∀ n, Measurable (X n)) (x : Fin 2 → ℝ≥0) :
    Measurable (contMultiCount X x) := by
  simp only [funext (contMultiCount_eq_floor_toReal X x)]
  exact (measurable_contMultiCountENNReal hX x).ennreal_toReal.nat_floor

theorem le_contMultiCount_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} (h : ∃ m : ℕ, ¬ contRenewalEpoch X m ω ≤ x) {n : ℕ} :
    n ≤ contMultiCount X x ω ↔ contRenewalEpoch X n ω ≤ x := by
  rw [← Nat.cast_le (α := ℝ≥0∞), natCast_contMultiCount_eq h, natCast_le_contMultiCountENNReal_iff]

theorem contMultiCount_eq_iff {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {ω : Ω} (h : ∃ m : ℕ, ¬ contRenewalEpoch X m ω ≤ x) {n : ℕ} :
    contMultiCount X x ω = n ↔
      contRenewalEpoch X n ω ≤ x ∧ ¬ contRenewalEpoch X (n + 1) ω ≤ x := by
  rw [← Nat.cast_inj (R := ℝ≥0∞), natCast_contMultiCount_eq h, contMultiCountENNReal_eq_natCast_iff]

theorem monotone_contMultiCount {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0} {ω : Ω}
    (hω : ∀ x : Fin 2 → ℝ≥0, ∃ n : ℕ, ¬ contRenewalEpoch X n ω ≤ x) :
    Monotone fun x ↦ contMultiCount X x ω := fun x₁ x₂ hxl ↦ by
  rw [le_contMultiCount_iff (hω x₂)]
  exact ((le_contMultiCount_iff (hω x₁)).mp le_rfl).trans hxl

theorem contMultiCount_eq_min_renewalCountNat {Ω : Type*} {X : ℕ → Ω → Fin 2 → ℝ≥0} {ω : Ω}
    (hdiv0 : Tendsto (fun n ↦ TauCeti.Probability.arrival (fun i ω' ↦ X i ω' 0) n ω) atTop atTop)
    (hdiv1 : Tendsto (fun n ↦ TauCeti.Probability.arrival (fun i ω' ↦ X i ω' 1) n ω) atTop atTop)
    (x : Fin 2 → ℝ≥0) :
    contMultiCount X x ω =
      min (TauCeti.Probability.renewalCountNat (fun i ω' ↦ X i ω' 0) (x 0) ω)
        (TauCeti.Probability.renewalCountNat (fun i ω' ↦ X i ω' 1) (x 1) ω) := by
  have hfin : ∃ m : ℕ, ¬ contRenewalEpoch X m ω ≤ x := by
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp hdiv0) (x 0 + 1)
    refine ⟨m, fun hle ↦ ?_⟩
    have h1 := hm m le_rfl; rw [← contRenewalEpoch_apply_eq_arrival] at h1
    exact not_lt_of_ge h1 (lt_of_le_of_lt (hle 0) (lt_add_one (x 0)))
  have hiff : ∀ n : ℕ, n ≤ contMultiCount X x ω ↔
      n ≤ min (TauCeti.Probability.renewalCountNat (fun i ω' ↦ X i ω' 0) (x 0) ω)
        (TauCeti.Probability.renewalCountNat (fun i ω' ↦ X i ω' 1) (x 1) ω) := by
    intro n
    rw [le_contMultiCount_iff hfin, le_min_iff,
      TauCeti.Probability.le_renewalCountNat_iff hdiv0,
      TauCeti.Probability.le_renewalCountNat_iff hdiv1,
      ← contRenewalEpoch_apply_eq_arrival X 0, ← contRenewalEpoch_apply_eq_arrival X 1]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma l1Step_renewal_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P.real {ω | X 0 ω = 0} < 1) :
    iIndepFun (fun n ω ↦ X n ω 0 + X n ω 1) P ∧
      (∀ n, IdentDistrib (fun ω ↦ X n ω 0 + X n ω 1) (fun ω ↦ X 0 ω 0 + X 0 ω 1) P P) ∧
      P {ω | X 0 ω 0 + X 0 ω 1 = 0} < 1 := by
  have := hindep.isProbabilityMeasure
  have hmT : Measurable (fun v : Fin 2 → ℝ≥0 ↦ v 0 + v 1) :=
    (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hT0_set : ({ω | X 0 ω 0 + X 0 ω 1 = 0} : Set Ω) = {ω | X 0 ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, add_eq_zero, funext_iff, Fin.forall_fin_two, Pi.zero_apply]
  refine ⟨hindep.comp (fun _ v ↦ v 0 + v 1) (fun _ ↦ hmT), fun n ↦ (hid n).comp hmT, ?_⟩
  rw [hT0_set]
  rw [measureReal_def] at hzero
  exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mp hzero

/-- Almost sure non-explosion of `contRenewalEpoch` under $\mathbb{P}(X_0 = 0_2) < 1$. -/
theorem ae_exists_not_contRenewalEpoch_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P.real {ω | X 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ x : Fin 2 → ℝ≥0, ∃ n : ℕ, ¬ contRenewalEpoch X n ω ≤ x := by
  obtain ⟨hT_ind, hT_id, hT0_lt⟩ := l1Step_renewal_setup hindep hid hzero
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hT_ind hT_id hT0_lt] with ω hω x
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hω) (x 0 + x 1 + 1)
  refine ⟨n, fun hle ↦ ?_⟩
  have h1 : x 0 + x 1 + 1 ≤ contRenewalEpoch X n ω 0 + contRenewalEpoch X n ω 1 := by
    simpa [TauCeti.Probability.arrival_def, contRenewalEpoch_def, Finset.sum_apply,
      Finset.sum_add_distrib] using hn n le_rfl
  exact not_lt_of_ge (h1.trans (add_le_add (hle 0) (hle 1))) (lt_add_one (x 0 + x 1))

theorem ae_natCast_contMultiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P.real {ω | X 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ x : Fin 2 → ℝ≥0,
      (contMultiCount X x ω : ℝ≥0∞) = contMultiCountENNReal X x ω := by
  filter_upwards [ae_exists_not_contRenewalEpoch_le hindep hid hzero] with ω hω x
  exact natCast_contMultiCount_eq (hω x)

/-- Joint cumulative distribution function $F(x_1, x_2) = \mathbb{P}(X_0 \le_2 (x_1, x_2))$ on
$\mathbb{R}_+^2$ (`\label{subsec:cont-approx}`, L2394). -/
noncomputable def contCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) : ℝ :=
  P.real {ω | X₀ ω ≤ x}

/-- Definitional formula for `contCDF`. -/
theorem contCDF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contCDF P X₀ x = P.real {ω | X₀ ω ≤ x} := (rfl)

@[simp] theorem contCDF_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contCDF P X₀ x = P.real {ω | X₀ ω ≤ x} := (rfl)

theorem contCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    0 ≤ contCDF P X₀ x := measureReal_nonneg

theorem contCDF_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₀ : Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contCDF P X₀ x ≤ 1 := by simp [contCDF_apply]

theorem monotone_contCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X₀ : Ω → Fin 2 → ℝ≥0) :
    Monotone (contCDF P X₀) := fun _ _ hxy ↦
  measureReal_mono fun _ hω ↦ hω.trans hxy

/-- Continuous-time bivariate renewal function $M(x_1, x_2) = \mathbb{E}[N(x_1, x_2)]$ on
$\mathbb{R}_+^2$ (`\label{subsec:cont-approx}`, L2410). -/
noncomputable def contRenewalFunc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) : ℝ :=
  ∫ ω, (contMultiCount X x ω : ℝ) ∂P

/-- Definitional formula for `contRenewalFunc`. -/
theorem contRenewalFunc_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contRenewalFunc P X x = ∫ ω, (contMultiCount X x ω : ℝ) ∂P := (rfl)

@[simp] theorem contRenewalFunc_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contRenewalFunc P X x = ∫ ω, (contMultiCount X x ω : ℝ) ∂P := (rfl)

theorem contRenewalFunc_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    0 ≤ contRenewalFunc P X x := integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Bivariate Riemann--Stieltjes convolution
$[G \star F](x_1, x_2) = \int_{[0, x]} G(x_1 - t_1, x_2 - t_2)\,dF(t_1, t_2)$ on $\mathbb{R}_+^2$
(`\label{subsec:cont-approx}`, L2426--2430). -/
noncomputable def bivStieltjesConv (G : (Fin 2 → ℝ≥0) → ℝ) (μ : Measure (Fin 2 → ℝ≥0))
    (x : Fin 2 → ℝ≥0) : ℝ :=
  ∫ t in Set.Iic x, G (x - t) ∂μ

/-- Definitional formula for `bivStieltjesConv`. -/
theorem bivStieltjesConv_def (G : (Fin 2 → ℝ≥0) → ℝ) (μ : Measure (Fin 2 → ℝ≥0))
    (x : Fin 2 → ℝ≥0) :
    bivStieltjesConv G μ x = ∫ t in Set.Iic x, G (x - t) ∂μ := (rfl)

/-- Integrability of `contMultiCount X x` under $\mathbb{P}(X_0 = 0_2) < 1$
(`\label{subsec:cont-approx}`). -/
theorem integrable_contMultiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) (x : Fin 2 → ℝ≥0) :
    Integrable (fun ω ↦ (contMultiCount X x ω : ℝ)) P := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hT_ind, hT_id, hT0_lt⟩ := l1Step_renewal_setup hindep hid hzero
  let T : ℕ → Ω → ℝ≥0 := fun n ω ↦ X n ω 0 + X n ω 1
  have hmT : Measurable (fun v : Fin 2 → ℝ≥0 ↦ v 0 + v 1) :=
    (measurable_pi_apply 0).add (measurable_pi_apply 1)
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_contMultiCount hX x)).aestronglyMeasurable, ?_⟩
  have hfin_lt : ∫⁻ ω, (contMultiCount X x ω : ℝ≥0∞) ∂P < ∞ := by
    calc ∫⁻ ω, (contMultiCount X x ω : ℝ≥0∞) ∂P
        ≤ ∫⁻ ω, TauCeti.Probability.renewalCount T (x 0 + x 1) ω ∂P :=
          lintegral_mono fun ω ↦
            (natCast_contMultiCount_le X x ω).trans (contMultiCountENNReal_le_l1RenewalCount X x ω)
      _ = (P.map (T 0)).renewalFunction (x 0 + x 1) :=
          TauCeti.Probability.lintegral_renewalCount hT_ind hT_id _
      _ < ∞ := by
          have hprob : IsProbabilityMeasure (P.map (T 0)) :=
            (Measure.isProbabilityMeasure_map_iff (hmT.comp (hX 0)).aemeasurable).mpr ‹_›
          refine Measure.renewalFunction_lt_top (P.map (T 0)) ?_ _
          rw [show T 0 = (fun v : Fin 2 → ℝ≥0 ↦ v 0 + v 1) ∘ X 0 from rfl,
            Measure.map_apply (hmT.comp (hX 0)) (measurableSet_singleton 0)]
          exact hT0_lt
  have hen : (fun ω ↦ ‖(contMultiCount X x ω : ℝ)‖ₑ) = fun ω ↦ (contMultiCount X x ω : ℝ≥0∞) := by
    ext ω; simp
  simpa [HasFiniteIntegral, hen] using hfin_lt

theorem monotone_contRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) :
    Monotone (contRenewalFunc P X) := fun x₁ x₂ hle ↦ by
  rw [contRenewalFunc_apply, contRenewalFunc_apply]
  refine integral_mono_ae (integrable_contMultiCount hindep hid hX hzero x₁)
    (integrable_contMultiCount hindep hid hX hzero x₂) ?_
  filter_upwards [ae_exists_not_contRenewalEpoch_le hindep hid hzero] with ω hω
  exact Nat.cast_le.mpr (monotone_contMultiCount hω hle)

/-- Equation `\eqref{eq:renewal-series}`: series representation
$M(x) = \sum_{n=0}^{\infty} F^{\star(n+1)}(x) = \sum_{n=0}^{\infty} \mathbb{P}(S_{n+1} \le_2 x)$. -/
theorem hasSum_contCDF_contRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) (x : Fin 2 → ℝ≥0) :
    HasSum (fun n : ℕ ↦ contCDF P (contRenewalEpoch X (n + 1)) x) (contRenewalFunc P X x) := by
  have := hindep.isProbabilityMeasure
  have hmeas_set : ∀ n : ℕ, MeasurableSet {ω | contRenewalEpoch X (n + 1) ω ≤ x} := fun n ↦
    (measurable_contRenewalEpoch hX (n + 1)) (measurableSet_Iic_fin2 x)
  have hterm : ∀ n ω, (if contRenewalEpoch X (n + 1) ω ≤ x then (1 : ℝ≥0∞) else 0) =
      ({ω | contRenewalEpoch X (n + 1) ω ≤ x}).indicator (fun _ ↦ 1) ω := fun n ω ↦ by
    by_cases h : contRenewalEpoch X (n + 1) ω ≤ x <;> simp [h]
  have hlin : ∫⁻ ω, contMultiCountENNReal X x ω ∂P =
      ∑' n : ℕ, P {ω | contRenewalEpoch X (n + 1) ω ≤ x} := by
    simp only [contMultiCountENNReal_def, hterm]
    rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator (hmeas_set n)]
    exact tsum_congr fun n ↦ by rw [lintegral_indicator_const (hmeas_set n), one_mul]
  have heq_ae : ∫⁻ ω, (contMultiCount X x ω : ℝ≥0∞) ∂P = ∫⁻ ω, contMultiCountENNReal X x ω ∂P :=
    lintegral_congr_ae <| (ae_natCast_contMultiCount hindep hid hzero).mono fun _ hω ↦ hω x
  have hlt : ∫⁻ ω, (contMultiCount X x ω : ℝ≥0∞) ∂P < ∞ := by
    have hen : (fun ω ↦ ‖(contMultiCount X x ω : ℝ)‖ₑ) = fun ω ↦ (contMultiCount X x ω : ℝ≥0∞) := by
      ext ω; simp
    simpa [HasFiniteIntegral, hen] using (integrable_contMultiCount hindep hid hX hzero x).2
  have hs : Summable fun n : ℕ ↦ contCDF P (contRenewalEpoch X (n + 1)) x := by
    simpa [contCDF_apply, measureReal_def] using
      ENNReal.summable_toReal (by rw [← hlin, ← heq_ae]; exact hlt.ne)
  have hval : ∑' n : ℕ, contCDF P (contRenewalEpoch X (n + 1)) x = contRenewalFunc P X x := by
    calc ∑' n : ℕ, contCDF P (contRenewalEpoch X (n + 1)) x
        = (∑' n : ℕ, P {ω | contRenewalEpoch X (n + 1) ω ≤ x}).toReal :=
          (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P _).symm
      _ = (∫⁻ ω, (contMultiCount X x ω : ℝ≥0∞) ∂P).toReal := by rw [← hlin, ← heq_ae]
      _ = contRenewalFunc P X x := by
          rw [contRenewalFunc_apply, integral_eq_lintegral_of_nonneg_ae
            (f := fun ω ↦ (contMultiCount X x ω : ℝ))
            (Eventually.of_forall fun _ ↦ by positivity)
            ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
              (measurable_contMultiCount hX x)).aestronglyMeasurable]
          congr 1; exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_natCast]
  exact hval ▸ hs.hasSum

private lemma measurable_contCDF_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → Fin 2 → ℝ≥0} (hY : Measurable Y) (x : Fin 2 → ℝ≥0) :
    Measurable (fun t : Fin 2 → ℝ≥0 ↦ contCDF P Y (x - t)) := by
  let ν := P.map Y
  have : IsFiniteMeasure ν := inferInstance
  let B : Set ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) := {p | p.2 ≤ p.1}
  have hB : MeasurableSet B := by
    rw [show B = {p : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) | p.2 0 ≤ p.1 0} ∩
        {p | p.2 1 ≤ p.1 1} by ext p; simp [B, Pi.le_def, Fin.forall_fin_two]]
    exact (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd)
      ((measurable_pi_apply 0).comp measurable_fst)).inter
      (measurableSet_le ((measurable_pi_apply 1).comp measurable_snd)
        ((measurable_pi_apply 1).comp measurable_fst))
  have hcomp : (fun t : Fin 2 → ℝ≥0 ↦ contCDF P Y (x - t)) =
      (fun y : Fin 2 → ℝ≥0 ↦ (ν (Prod.mk y ⁻¹' B)).toReal) ∘ (fun t ↦ x - t) := by
    ext t
    rw [Function.comp_apply, contCDF_apply, measureReal_def,
      show Prod.mk (x - t) ⁻¹' B = Set.Iic (x - t) from rfl,
      Measure.map_apply hY (measurableSet_Iic_fin2 (x - t))]
    rfl
  rw [hcomp]
  exact (measurable_measure_prodMk_left hB).ennreal_toReal.comp
    (measurable_sub_fin2.comp (measurable_const.prodMk measurable_id))

private lemma contCDF_epoch_succ_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (n : ℕ) (x : Fin 2 → ℝ≥0) :
    contCDF P (contRenewalEpoch X (n + 1)) x =
      bivStieltjesConv (contCDF P (contRenewalEpoch X n)) (P.map (X 0)) x := by
  have := hindep.isProbabilityMeasure
  let X' : ℕ → Ω → Fin 2 → ℝ≥0 := fun m ω ↦ X (m + 1) ω
  have hS' : Measurable (contRenewalEpoch X' n) :=
    measurable_contRenewalEpoch (fun m ↦ hX (m + 1)) n
  have hind_0_rest : IndepFun (X 0) (contRenewalEpoch X' n) P := by
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hX
      (by simp [Set.disjoint_singleton_left] : Disjoint ({0} : Set ℕ) (Set.Ici 1))
    have hm0 : Measurable[TauCeti.Probability.blockSigma X {0}] (X 0) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton 0)
    have hmS' :
        Measurable[TauCeti.Probability.blockSigma X (Set.Ici 1)] (contRenewalEpoch X' n) := by
      change Measurable[TauCeti.Probability.blockSigma X (Set.Ici 1)]
        (fun ω ↦ ∑ i ∈ Finset.range n, X (i + 1) ω)
      exact Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
    exact ProbabilityTheory.indep_of_indep_of_le hblk hm0.comap_le hmS'.comap_le
  have hid_S' : IdentDistrib (contRenewalEpoch X' n) (contRenewalEpoch X n) P P := by
    have hpi : IdentDistrib (fun ω (j : Fin n) ↦ X (j.1 + 1) ω)
        (fun ω (j : Fin n) ↦ X j.1 ω) P P :=
      ProbabilityTheory.IdentDistrib.pi (fun j ↦ (hid (j.1 + 1)).trans (hid j.1).symm)
        (hindep.precomp fun i j hij ↦ Fin.ext (Nat.succ.inj hij))
        (hindep.precomp Fin.val_injective)
    have hcomp1 : (fun w : Fin n → Fin 2 → ℝ≥0 ↦ ∑ j : Fin n, w j) ∘
        (fun ω (j : Fin n) ↦ X (j.1 + 1) ω) = contRenewalEpoch X' n := by
      ext ω; simp [contRenewalEpoch_def, X', ← Fin.sum_univ_eq_sum_range]
    have hcomp0 : (fun w : Fin n → Fin 2 → ℝ≥0 ↦ ∑ j : Fin n, w j) ∘
        (fun ω (j : Fin n) ↦ X j.1 ω) = contRenewalEpoch X n := by
      ext ω; simp [contRenewalEpoch_def, ← Fin.sum_univ_eq_sum_range]
    rw [← hcomp1, ← hcomp0]
    exact hpi.comp (Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  let E : Set ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) := {p | p.1 + p.2 ≤ x}
  have hE_meas : MeasurableSet E := (measurable_fst.add measurable_snd) (measurableSet_Iic_fin2 x)
  have hsplit : {ω | contRenewalEpoch X (n + 1) ω ≤ x} =
      (fun ω ↦ (X 0 ω, contRenewalEpoch X' n ω)) ⁻¹' E := by
    ext ω; simp [E, show contRenewalEpoch X (n + 1) ω = X 0 ω + contRenewalEpoch X' n ω by
      simpa [add_comm, X'] using contRenewalEpoch_add X 1 n ω]
  have hmap_prod : P.map (fun ω ↦ (X 0 ω, contRenewalEpoch X' n ω)) =
      (P.map (X 0)).prod (P.map (contRenewalEpoch X n)) := by
    rw [hind_0_rest.map_prod_eq_prod_map_map (hX 0).aemeasurable hS'.aemeasurable, hid_S'.map_eq]
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr ‹_›
  have hprobS : IsProbabilityMeasure (P.map (contRenewalEpoch X n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_contRenewalEpoch hX n).aemeasurable).mpr ‹_›
  have hP_eq : P {ω | contRenewalEpoch X (n + 1) ω ≤ x} =
      ∫⁻ t in Set.Iic x, (P.map (contRenewalEpoch X n)) (Set.Iic (x - t)) ∂(P.map (X 0)) := by
    rw [hsplit, ← Measure.map_apply ((hX 0).prodMk hS') hE_meas, hmap_prod,
      Measure.prod_apply hE_meas]
    have hsec : ∀ t : Fin 2 → ℝ≥0,
        (P.map (contRenewalEpoch X n)) (Prod.mk t ⁻¹' E) =
          (Set.Iic x).indicator (fun t' ↦ (P.map (contRenewalEpoch X n)) (Set.Iic (x - t'))) t := by
      intro t
      by_cases ht : t ≤ x
      · rw [Set.indicator_of_mem ht]; congr 1; ext s
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_Iic, Pi.le_def,
          Pi.add_apply, Pi.sub_apply, Fin.forall_fin_two]
        exact ⟨fun ⟨h0, h1⟩ ↦ ⟨le_tsub_of_add_le_left h0, le_tsub_of_add_le_left h1⟩,
          fun ⟨h0, h1⟩ ↦ ⟨(le_tsub_iff_left (ht 0)).mp h0, (le_tsub_iff_left (ht 1)).mp h1⟩⟩
      · rw [Set.indicator_of_notMem ht]
        have hemp : Prod.mk t ⁻¹' E = ∅ := by
          ext s; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          exact fun hle ↦ ht (le_self_add.trans hle)
        simp [hemp]
    simp_rw [hsec]; rw [lintegral_indicator (measurableSet_Iic_fin2 x)]
  rw [contCDF_apply, measureReal_def, hP_eq, bivStieltjesConv_def,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ contCDF_nonneg _ _ _)
      (measurable_contCDF_sub (measurable_contRenewalEpoch hX n) x).aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_Iic_fin2 x) fun t _ ↦ ?_
  rw [contCDF_apply, measureReal_def,
    Measure.map_apply (measurable_contRenewalEpoch hX n) (measurableSet_Iic_fin2 (x - t)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- Equation `\eqref{eq:renewal-integral}`: Hunter's continuous-time bivariate renewal integral
equation $M(x) = F(x) + [M \star F](x) = F(x) + \int_{[0, x]} M(x - t)\,dF(t)$. -/
theorem contRenewalFunc_eq_renewalIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) (x : Fin 2 → ℝ≥0) :
    contRenewalFunc P X x =
      contCDF P (X 0) x + bivStieltjesConv (contRenewalFunc P X) (P.map (X 0)) x := by
  have := hindep.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr ‹_›
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_contCDF_contRenewalFunc hindep hid hX hzero x)
  simp only [Finset.sum_range_one, zero_add] at hshift
  rw [show contRenewalEpoch X 1 = X 0 from funext (contRenewalEpoch_one X)] at hshift
  let μ := (P.map (X 0)).restrict (Set.Iic x)
  have : IsFiniteMeasure μ := inferInstance
  let f : ℕ → (Fin 2 → ℝ≥0) → ℝ := fun n t ↦ contCDF P (contRenewalEpoch X (n + 1)) (x - t)
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_contCDF_sub (measurable_contRenewalEpoch hX (n + 1)) x).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (contCDF_nonneg _ _ _)]; exact contCDF_le_one P _ _)
  have hEq : (fun n ↦ ∫ t, f n t ∂μ) = fun n ↦ contCDF P (contRenewalEpoch X (n + 1 + 1)) x := by
    ext n; exact (contCDF_epoch_succ_eq_stieltjes hindep hid hX (n + 1) x).symm
  have hsum_norm : Summable fun n ↦ ∫ t, ‖f n t‖ ∂μ := by
    have hEq' : (fun n ↦ ∫ t, ‖f n t‖ ∂μ) = fun n ↦ ∫ t, f n t ∂μ := funext fun n ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (contCDF_nonneg _ _ _))
    rw [hEq', hEq]; exact hshift.summable
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hsum_norm
  have hae_sum : (fun t ↦ ∑' n, f n t) =ᵐ[μ] fun t ↦ contRenewalFunc P X (x - t) :=
    Eventually.of_forall fun t ↦
      (hasSum_contCDF_contRenewalFunc hindep hid hX hzero (x - t)).tsum_eq
  rw [bivStieltjesConv_def, ← integral_congr_ae hae_sum, ← htsum, hEq, hshift.tsum_eq]
  ring

end ContinuousRenewalModel

section GridDiscretization

/-- Grid point $(h_1 k_1, h_2 k_2) \in \mathbb{R}_+^2$ for step sizes $h_1, h_2 \ge 0$ and
multi-index $k \in \mathbb{N}^2$ (`\label{subsec:cont-approx}`, L2442). -/
def gridPoint (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) : Fin 2 → ℝ≥0 :=
  ![h₁ * k 0, h₂ * k 1]

/-- Definitional formula for `gridPoint`. -/
theorem gridPoint_def (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridPoint h₁ h₂ k = ![h₁ * k 0, h₂ * k 1] := (rfl)

@[simp] theorem gridPoint_apply_zero (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridPoint h₁ h₂ k 0 = h₁ * k 0 := by simp [gridPoint_def]

@[simp] theorem gridPoint_apply_one (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridPoint h₁ h₂ k 1 = h₂ * k 1 := by simp [gridPoint_def]

theorem monotone_gridPoint (h₁ h₂ : ℝ≥0) : Monotone (gridPoint h₁ h₂) := by
  intro k₁ k₂ hk i
  fin_cases i
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk 0)) zero_le
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk 1)) zero_le

/-- Ceiling grid discretization
$x^{h_{1:2}} = (\lceil x_1 / h_1 \rceil, \lceil x_2 / h_2 \rceil) \in \mathbb{N}^2$
(`\label{subsec:cont-approx}`, L2459). -/
noncomputable def discretizeVec (h₁ h₂ : ℝ≥0) (x : Fin 2 → ℝ≥0) : Fin 2 → ℕ :=
  ![⌈(x 0 : ℝ) / h₁⌉₊, ⌈(x 1 : ℝ) / h₂⌉₊]

/-- Definitional formula for `discretizeVec`. -/
theorem discretizeVec_def (h₁ h₂ : ℝ≥0) (x : Fin 2 → ℝ≥0) :
    discretizeVec h₁ h₂ x = ![⌈(x 0 : ℝ) / h₁⌉₊, ⌈(x 1 : ℝ) / h₂⌉₊] := (rfl)

@[simp] theorem discretizeVec_apply_zero (h₁ h₂ : ℝ≥0) (x : Fin 2 → ℝ≥0) :
    discretizeVec h₁ h₂ x 0 = ⌈(x 0 : ℝ) / h₁⌉₊ := by simp [discretizeVec_def]

@[simp] theorem discretizeVec_apply_one (h₁ h₂ : ℝ≥0) (x : Fin 2 → ℝ≥0) :
    discretizeVec h₁ h₂ x 1 = ⌈(x 1 : ℝ) / h₂⌉₊ := by simp [discretizeVec_def]

private lemma nat_ceil_div_le_iff {a h : ℝ≥0} (hh : 0 < h) (n : ℕ) :
    ⌈(a : ℝ) / h⌉₊ ≤ n ↔ a ≤ h * n := by
  rw [Nat.ceil_le, div_le_iff₀ (show (0 : ℝ) < h from hh)]
  exact ⟨fun hle ↦ NNReal.coe_le_coe.mp (by simpa [mul_comm] using hle),
    fun hle ↦ by simpa [mul_comm] using (NNReal.coe_le_coe.mpr hle : (a : ℝ) ≤ ((h * n : ℝ≥0) : ℝ))⟩

theorem discretizeVec_le_iff {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (x : Fin 2 → ℝ≥0) (k : Fin 2 → ℕ) :
    discretizeVec h₁ h₂ x ≤ k ↔ x ≤ gridPoint h₁ h₂ k := by
  simp only [Pi.le_def, Fin.forall_fin_two, discretizeVec_apply_zero, discretizeVec_apply_one,
    gridPoint_apply_zero, gridPoint_apply_one, nat_ceil_div_le_iff hh₁, nat_ceil_div_le_iff hh₂]

theorem le_gridPoint_discretizeVec {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (x : Fin 2 → ℝ≥0) :
    x ≤ gridPoint h₁ h₂ (discretizeVec h₁ h₂ x) :=
  (discretizeVec_le_iff hh₁ hh₂ x (discretizeVec h₁ h₂ x)).mp le_rfl

theorem discretizeVec_eq_zero_iff {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (x : Fin 2 → ℝ≥0) :
    discretizeVec h₁ h₂ x = 0 ↔ x = 0 := by
  rw [← le_zero_iff, discretizeVec_le_iff hh₁ hh₂]
  simp only [Pi.le_def, Fin.forall_fin_two, gridPoint_apply_zero, gridPoint_apply_one,
    Pi.zero_apply, Nat.cast_zero, mul_zero, le_zero_iff, funext_iff]

@[fun_prop] theorem measurable_discretizeVec (h₁ h₂ : ℝ≥0) :
    Measurable (discretizeVec h₁ h₂) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · exact ((measurable_coe_nnreal_real.comp (measurable_pi_apply 0)).div_const _).nat_ceil
  · exact ((measurable_coe_nnreal_real.comp (measurable_pi_apply 1)).div_const _).nat_ceil

/-- Sampled cumulative distribution sequence $F_{h_{1:2}}(k_1, k_2) = F(h_1 k_1, h_2 k_2)$ on
$\mathbb{N}^2$ (`\label{subsec:cont-approx}`, L2463). -/
noncomputable def gridCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 where
  toFun k := contCDF P X₀ (gridPoint h₁ h₂ k)

/-- Definitional formula for `gridCDF`. -/
theorem gridCDF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridCDF P X₀ h₁ h₂ = ⟨fun k ↦ contCDF P X₀ (gridPoint h₁ h₂ k)⟩ := (rfl)

@[simp] theorem gridCDF_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridCDF P X₀ h₁ h₂ k = contCDF P X₀ (gridPoint h₁ h₂ k) := (rfl)

theorem gridCDF_eq_cdfSeq_discretize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    gridCDF P X₀ h₁ h₂ = cdfSeq P (fun ω ↦ discretizeVec h₁ h₂ (X₀ ω)) := by
  ext k
  rw [gridCDF_apply, contCDF_apply, cdfSeq_apply]
  congr 1; ext ω
  exact (discretizeVec_le_iff hh₁ hh₂ (X₀ ω) k).symm

/-- Discretized cell probability mass sequence
$f_{h_{1:2}} = \delta_2 * F_{h_{1:2}}$ on $\mathbb{N}^2$ (`\eqref{eq:fh-cell}`). -/
noncomputable def gridCellPMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 :=
  convDiff 2 * gridCDF P X₀ h₁ h₂

/-- Definitional formula for `gridCellPMF`. -/
theorem gridCellPMF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridCellPMF P X₀ h₁ h₂ = convDiff 2 * gridCDF P X₀ h₁ h₂ := (rfl)

theorem gridCellPMF_eq_pmfSeq_discretize {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ : Ω → Fin 2 → ℝ≥0} (hX₀ : Measurable X₀)
    {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    gridCellPMF P X₀ h₁ h₂ = pmfSeq P (fun ω ↦ discretizeVec h₁ h₂ (X₀ ω)) := by
  rw [gridCellPMF_def, gridCDF_eq_cdfSeq_discretize P X₀ hh₁ hh₂]
  exact (pmfSeq_eq_convDiff_mul_cdfSeq
    ((measurable_discretizeVec h₁ h₂).comp hX₀).aemeasurable).symm

theorem gridCDF_eq_convConstOne_mul_gridCellPMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridCDF P X₀ h₁ h₂ = convConstOne 2 * gridCellPMF P X₀ h₁ h₂ := by
  rw [gridCellPMF_def, ← mul_assoc, convConstOne_mul_convDiff, one_mul]

/-- Equation `\eqref{eq:fh-cell}`: explicit four-corner rectangle increment representation of
$f_{h_{1:2}}(k_1, k_2)$ for all $k \in \mathbb{N}^2$, including boundary indices $k_1 = 0$ or
$k_2 = 0$ under the convention $F(x_1, x_2) = 0$ whenever $x_1 < 0$ or $x_2 < 0$. -/
theorem gridCellPMF_apply_eq_rect_diff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin 2 → ℝ≥0) {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k : Fin 2 → ℕ) :
    let extCDF : ℝ → ℝ → ℝ := fun x₁ x₂ ↦
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then contCDF P X₀ ![x₁.toNNReal, x₂.toNNReal] else 0
    gridCellPMF P X₀ h₁ h₂ k =
      extCDF (h₁ * k 0) (h₂ * k 1) -
        extCDF (h₁ * ((k 0 : ℤ) - 1)) (h₂ * k 1) -
        extCDF (h₁ * k 0) (h₂ * ((k 1 : ℤ) - 1)) +
        extCDF (h₁ * ((k 0 : ℤ) - 1)) (h₂ * ((k 1 : ℤ) - 1)) := by
  intro extCDF
  have hext_nat : ∀ a b : ℕ,
      extCDF (h₁ * a) (h₂ * b) = gridCDF P X₀ h₁ h₂ ![a, b] := fun a b ↦ by
    have h0 : 0 ≤ (h₁ : ℝ) * a := by positivity
    have h1 : 0 ≤ (h₂ : ℝ) * b := by positivity
    have hv : ![((h₁ : ℝ) * a).toNNReal, ((h₂ : ℝ) * b).toNNReal] = gridPoint h₁ h₂ ![a, b] := by
      ext j; fin_cases j <;> simp [Real.toNNReal_mul (NNReal.coe_nonneg _)]
    simp only [extCDF, h0, h1, and_self, ↓reduceIte, gridCDF_apply, hv]
  have hneg_l : ∀ (n : ℕ) (y : ℝ), n = 0 → extCDF (h₁ * ((n : ℤ) - 1)) y = 0 := by
    rintro _ y rfl
    have hlt : (h₁ : ℝ) * ((0 : ℤ) - 1) < 0 := by
      have hp : (0 : ℝ) < h₁ := hh₁
      simp only [Int.cast_zero, zero_sub, mul_neg, mul_one]; exact neg_lt_zero.mpr hp
    exact ite_eq_right_iff.mpr fun hcond ↦ False.elim (not_le_of_gt hlt hcond.1)
  have hneg_r : ∀ (x : ℝ) (n : ℕ), n = 0 → extCDF x (h₂ * ((n : ℤ) - 1)) = 0 := by
    rintro x _ rfl
    have hlt : (h₂ : ℝ) * ((0 : ℤ) - 1) < 0 := by
      have hp : (0 : ℝ) < h₂ := hh₂
      simp only [Int.cast_zero, zero_sub, mul_neg, mul_one]; exact neg_lt_zero.mpr hp
    exact ite_eq_right_iff.mpr fun hcond ↦ False.elim (not_le_of_gt hlt hcond.2)
  have hcast : ∀ {n : ℕ}, 0 < n → ((n : ℤ) : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := fun hn ↦ by
    rw [Int.cast_natCast, Nat.cast_sub hn, Nat.cast_one]
  have hs0 : k - ![0, 0] = ![k 0, k 1] := by ext j; fin_cases j <;> simp
  rw [gridCellPMF_def, convDiff_mul_apply]
  rcases Nat.eq_zero_or_pos (k 0) with h0 | h0 <;> rcases Nat.eq_zero_or_pos (k 1) with h1 | h1
  · have hbox : boxIic (fun _ : Fin 2 ↦ 1) ∩ boxIic k = {![0, 0]} := by
      ext ℓ; simp only [Finset.mem_inter, mem_boxIic, Pi.le_def, Fin.forall_fin_two,
        Finset.mem_singleton, h0, h1, Nat.le_zero]
      exact ⟨fun ⟨_, hℓ0, hℓ1⟩ ↦ by ext j; fin_cases j <;> simp [hℓ0, hℓ1], by rintro rfl; simp⟩
    rw [hbox, Finset.sum_singleton, hneg_l _ _ h0, hneg_r _ _ h1, hneg_l _ _ h0,
      show l1Norm (![0, 0] : Fin 2 → ℕ) = 0 by simp [l1Norm_def],
      pow_zero, one_mul, hs0, ← hext_nat (k 0) (k 1)]
    ring
  · have hbox : boxIic (fun _ : Fin 2 ↦ 1) ∩ boxIic k = {![0, 0], ![0, 1]} := by
      ext ℓ; simp only [Finset.mem_inter, mem_boxIic, Pi.le_def, Fin.forall_fin_two,
        Finset.mem_insert, Finset.mem_singleton, h0, Nat.le_zero]
      refine ⟨fun ⟨⟨_, hℓ1⟩, hℓ0, _⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp; omega⟩
      rcases (by omega : ℓ 1 = 0 ∨ ℓ 1 = 1) with h1' | h1'
      · left; ext j; fin_cases j <;> simp [hℓ0, h1']
      · right; ext j; fin_cases j <;> simp [hℓ0, h1']
    rw [hbox, Finset.sum_insert (by simp [show (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] by decide]),
      Finset.sum_singleton, hneg_l _ _ h0, hneg_l _ _ h0,
      show l1Norm (![0, 0] : Fin 2 → ℕ) = 0 by simp [l1Norm_def],
      show l1Norm (![0, 1] : Fin 2 → ℕ) = 1 by simp [l1Norm_def],
      pow_zero, pow_one, one_mul, neg_one_mul, hs0,
      show k - ![0, 1] = ![k 0, k 1 - 1] by ext j; fin_cases j <;> simp,
      ← hext_nat (k 0) (k 1), hcast h1, ← hext_nat (k 0) (k 1 - 1)]
    ring
  · have hbox : boxIic (fun _ : Fin 2 ↦ 1) ∩ boxIic k = {![0, 0], ![1, 0]} := by
      ext ℓ; simp only [Finset.mem_inter, mem_boxIic, Pi.le_def, Fin.forall_fin_two,
        Finset.mem_insert, Finset.mem_singleton, h1, Nat.le_zero]
      refine ⟨fun ⟨⟨hℓ0, _⟩, _, hℓ1⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp; omega⟩
      rcases (by omega : ℓ 0 = 0 ∨ ℓ 0 = 1) with h0' | h0'
      · left; ext j; fin_cases j <;> simp [h0', hℓ1]
      · right; ext j; fin_cases j <;> simp [h0', hℓ1]
    rw [hbox, Finset.sum_insert (by simp [show (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] by decide]),
      Finset.sum_singleton, hneg_r _ _ h1, hneg_r _ _ h1,
      show l1Norm (![0, 0] : Fin 2 → ℕ) = 0 by simp [l1Norm_def],
      show l1Norm (![1, 0] : Fin 2 → ℕ) = 1 by simp [l1Norm_def],
      pow_zero, pow_one, one_mul, neg_one_mul, hs0,
      show k - ![1, 0] = ![k 0 - 1, k 1] by ext j; fin_cases j <;> simp,
      ← hext_nat (k 0) (k 1), hcast h0, ← hext_nat (k 0 - 1) (k 1)]
    ring
  · rw [← convDiff_mul_apply, show k = ![k 0, k 1] by ext j; fin_cases j <;> rfl,
      convDiff_mul_apply_two (gridCDF P X₀ h₁ h₂) h0 h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hcast h0, hcast h1, hext_nat]

private lemma iIndepFun_discretizeVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P) (h₁ h₂ : ℝ≥0) :
    iIndepFun (fun n ω ↦ discretizeVec h₁ h₂ (X n ω)) P :=
  hindep.comp (fun _ ↦ discretizeVec h₁ h₂) (fun _ ↦ measurable_discretizeVec h₁ h₂)

private lemma probReal_discretizeVec_eq_zero_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → Fin 2 → ℝ≥0} (hzero : P.real {ω | X₀ ω = 0} < 1)
    {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    P.real {ω | discretizeVec h₁ h₂ (X₀ ω) = 0} < 1 := by
  have hset : ({ω | discretizeVec h₁ h₂ (X₀ ω) = 0} : Set Ω) = {ω | X₀ ω = 0} := by
    ext ω; simp [discretizeVec_eq_zero_iff hh₁ hh₂]
  rwa [hset]

private lemma prob_discretizeVec_eq_zero_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ : Ω → Fin 2 → ℝ≥0} (hzero : P.real {ω | X₀ ω = 0} < 1)
    {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    P {ω | discretizeVec h₁ h₂ (X₀ ω) = 0} < 1 := by
  have hr := probReal_discretizeVec_eq_zero_lt_one hzero hh₁ hh₂
  rw [measureReal_def] at hr
  exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mp hr

/-- Discretized renewal function $M_{h_{1:2}}$ associated with the ceiling-discretized chain
$X_n^{h_{1:2}} = (\lceil X_n^{[1]}/h_1 \rceil, \lceil X_n^{[2]}/h_2 \rceil)$
(`\label{subsec:cont-approx}`, L2474). -/
noncomputable def gridRenewalFunc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 :=
  renewalFunc P (fun n ω ↦ discretizeVec h₁ h₂ (X n ω))

/-- Definitional formula for `gridRenewalFunc`. -/
theorem gridRenewalFunc_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridRenewalFunc P X h₁ h₂ = renewalFunc P (fun n ω ↦ discretizeVec h₁ h₂ (X n ω)) := (rfl)

@[simp] theorem gridRenewalFunc_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridRenewalFunc P X h₁ h₂ k =
      ∫ ω, (multiCount (fun n ω' ↦ discretizeVec h₁ h₂ (X n ω')) k ω : ℝ) ∂P := by
  rw [gridRenewalFunc_def, renewalFunc_apply]

/-- Equation `\eqref{eq:renewal-discrete-approx}`:
$M_{h_{1:2}} = F_{h_{1:2}} + f_{h_{1:2}} * M_{h_{1:2}}$. -/
theorem gridRenewalFunc_eq_renewalEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    gridRenewalFunc P X h₁ h₂ =
      gridCDF P (X 0) h₁ h₂ + gridCellPMF P (X 0) h₁ h₂ * gridRenewalFunc P X h₁ h₂ := by
  have := hindep.isProbabilityMeasure
  have heq := renewalFunc_eq_renewalEq (iIndepFun_discretizeVec hindep h₁ h₂)
    (fun n ↦ (hid n).comp (measurable_discretizeVec h₁ h₂))
    (prob_discretizeVec_eq_zero_lt_one hzero hh₁ hh₂)
  rwa [← gridRenewalFunc_def, ← gridCDF_eq_cdfSeq_discretize P (X 0) hh₁ hh₂,
    ← gridCellPMF_eq_pmfSeq_discretize (hX 0) hh₁ hh₂] at heq

/-- Equation `\eqref{eq:Mh-solution}`: explicit convolutional-inverse formula
$M_{h_{1:2}} = (e_0 - f_{h_{1:2}})^{(-1)} * F_{h_{1:2}}$. -/
theorem gridRenewalFunc_eq_convInv_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    gridRenewalFunc P X h₁ h₂ =
      convInv (1 - gridCellPMF P (X 0) h₁ h₂) * gridCDF P (X 0) h₁ h₂ := by
  have := hindep.isProbabilityMeasure
  have h0 : gridCellPMF P (X 0) h₁ h₂ 0 < 1 := by
    rw [gridCellPMF_eq_pmfSeq_discretize (hX 0) hh₁ hh₂, pmfSeq_apply]
    exact probReal_discretizeVec_eq_zero_lt_one hzero hh₁ hh₂
  exact (isRenewalEq_iff_eq_convInv_mul h0.ne).mp
    ((isRenewalEq_iff _ _ _).mpr (gridRenewalFunc_eq_renewalEq hindep hid hX hzero hh₁ hh₂))

/-- Ceiling discretization rounds increments upward, so the discrete renewal function at `(k₁, k₂)`
never exceeds the continuous-time renewal function at `(h₁ k₁, h₂ k₂)`. -/
theorem gridRenewalFunc_le_contRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hzero : P.real {ω | X 0 ω = 0} < 1) {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k : Fin 2 → ℕ) :
    gridRenewalFunc P X h₁ h₂ k ≤ contRenewalFunc P X (gridPoint h₁ h₂ k) := by
  have := hindep.isProbabilityMeasure
  let Y : ℕ → Ω → Fin 2 → ℕ := fun n ω ↦ discretizeVec h₁ h₂ (X n ω)
  have hY_ind : iIndepFun Y P := iIndepFun_discretizeVec hindep h₁ h₂
  have hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦
    (hid n).comp (measurable_discretizeVec h₁ h₂)
  have hY0 : P {ω | Y 0 ω = 0} < 1 := prob_discretizeVec_eq_zero_lt_one hzero hh₁ hh₂
  rw [gridRenewalFunc_apply, contRenewalFunc_apply]
  refine integral_mono_ae (integrable_multiCount hY_ind hY_id hY0 k)
    (integrable_contMultiCount hindep hid hX hzero (gridPoint h₁ h₂ k)) ?_
  filter_upwards [ae_exists_not_renewalEpoch_le hY_ind hY_id hY0,
    ae_exists_not_contRenewalEpoch_le hindep hid hzero] with ω hYω hXω
  rw [Nat.cast_le, le_contMultiCount_iff (hXω (gridPoint h₁ h₂ k))]
  set m := multiCount Y k ω
  have hleY : renewalEpoch Y m ω ≤ k := (le_multiCount_iff (hYω k)).mp le_rfl
  intro u
  have hsum_le : contRenewalEpoch X m ω u ≤ gridPoint h₁ h₂ (renewalEpoch Y m ω) u := by
    fin_cases u
    · change contRenewalEpoch X m ω 0 ≤ gridPoint h₁ h₂ (renewalEpoch Y m ω) 0
      rw [gridPoint_apply_zero, contRenewalEpoch_def, renewalEpoch_def, Finset.sum_apply,
        Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ le_gridPoint_discretizeVec hh₁ hh₂ (X i ω) 0
    · change contRenewalEpoch X m ω 1 ≤ gridPoint h₁ h₂ (renewalEpoch Y m ω) 1
      rw [gridPoint_apply_one, contRenewalEpoch_def, renewalEpoch_def, Finset.sum_apply,
        Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ le_gridPoint_discretizeVec hh₁ hh₂ (X i ω) 1
  exact hsum_le.trans (monotone_gridPoint h₁ h₂ hleY u)

end GridDiscretization

section DiagonalStrongLaw

private lemma measure_coord_zero_lt_one_of_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ≥0} (hZ : Measurable Z)
    (hpos : 0 < ∫ ω, (Z ω : ℝ) ∂P) :
    P {ω | Z ω = 0} < 1 := by
  by_contra hge
  rw [not_lt] at hge
  have hmem : ∀ᵐ ω ∂P, ω ∈ {ω | Z ω = 0} :=
    (mem_ae_iff_prob_eq_one (hZ (measurableSet_singleton 0))).2 (le_antisymm prob_le_one hge)
  have hint0 : ∫ ω, (Z ω : ℝ) ∂P = 0 := by
    rw [integral_congr_ae (hmem.mono fun ω hω ↦ by rw [Set.mem_ofPred_eq.mp hω, NNReal.coe_zero]),
      integral_zero]
  linarith

private lemma lintegral_nnreal_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ≥0} (hZ : Measurable Z)
    (hint : Integrable (fun ω ↦ (Z ω : ℝ)) P) :
    ∫⁻ ω, (Z ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (Z ω : ℝ) ∂P) := by
  have hle : ∫⁻ ω, (Z ω : ℝ≥0∞) ∂P < ∞ := by
    have hen : (fun ω ↦ ‖(Z ω : ℝ)‖ₑ) = fun ω ↦ (Z ω : ℝ≥0∞) := by ext ω; simp
    simpa [HasFiniteIntegral, hen] using hint.2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
    (measurable_coe_nnreal_real.comp hZ).aestronglyMeasurable,
    lintegral_congr (fun _ ↦ ENNReal.ofReal_coe_nnreal), ENNReal.ofReal_toReal hle.ne]

/-- Diagonal strong law of large numbers for the continuous-time bivariate renewal counting
process: $\lim_{t \to \infty} N(t, t)/t = \min\{1/\mu_1, 1/\mu_2\}$ almost surely
(`\label{subsec:cont-approx}`, L2497--2507). -/
theorem ae_tendsto_contMultiCount_diag_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hint : ∀ i : Fin 2, Integrable (fun ω ↦ (X 0 ω i : ℝ)) P)
    (hpos : ∀ i : Fin 2, 0 < ∫ ω, (X 0 ω i : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (contMultiCount X ![t, t] ω : ℝ) / (t : ℝ)) atTop
      (𝓝 (min (∫ ω, (X 0 ω 0 : ℝ) ∂P)⁻¹ (∫ ω, (X 0 ω 1 : ℝ) ∂P)⁻¹)) := by
  have := hindep.isProbabilityMeasure
  let T : Fin 2 → ℕ → Ω → ℝ≥0 := fun i n ω ↦ X n ω i
  have hT : ∀ i n, Measurable (T i n) := fun i n ↦ (measurable_pi_apply i).comp (hX n)
  have hT_ind : ∀ i, iIndepFun (T i) P := fun i ↦
    hindep.comp (fun _ v ↦ v i) (fun _ ↦ measurable_pi_apply i)
  have hT_id : ∀ i n, IdentDistrib (T i n) (T i 0) P P := fun i n ↦
    (hid n).comp (measurable_pi_apply i)
  have hz : ∀ i, P {ω | T i 0 ω = 0} < 1 := fun i ↦
    measure_coord_zero_lt_one_of_integral_pos (hT i 0) (hpos i)
  have hr : ∀ i, (∫⁻ ω, (T i 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (X 0 ω i : ℝ) ∂P)⁻¹ := fun i ↦ by
    rw [lintegral_nnreal_eq_ofReal_integral (hT i 0) (hint i), ← ENNReal.ofReal_inv_of_pos (hpos i),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos i).le)]
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop (hT_ind 0) (hT_id 0) (hz 0),
    TauCeti.Probability.ae_tendsto_arrival_atTop (hT_ind 1) (hT_id 1) (hz 1),
    TauCeti.Probability.ae_tendsto_renewalCountNat_div (fun _ _ hij ↦ (hT_ind 0).indepFun hij)
      (hT_id 0),
    TauCeti.Probability.ae_tendsto_renewalCountNat_div (fun _ _ hij ↦ (hT_ind 1).indepFun hij)
      (hT_id 1)] with ω hdiv₀ hdiv₁ hlim₀ hlim₁
  rw [hr 0] at hlim₀; rw [hr 1] at hlim₁
  refine (hlim₀.min hlim₁).congr fun t ↦ ?_
  rw [contMultiCount_eq_min_renewalCountNat hdiv₀ hdiv₁ ![t, t]]
  simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_min, min_div_div_right (NNReal.coe_nonneg t)]

/-- Reciprocal identity $\min\{1/\mu_1, 1/\mu_2\} = 1/\max\{\mu_1, \mu_2\}$ for $\mu_1, \mu_2 > 0$
(`\label{subsec:cont-approx}`, L2502--2504). -/
theorem min_inv_eq_inv_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a⁻¹ b⁻¹ = (max a b)⁻¹ := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (inv_anti₀ ha hab)]
  · rw [max_eq_left hba, min_eq_left (inv_anti₀ hb hba)]

/-- Diagonal elementary renewal limit $\lim_{t \to \infty} M(t, t)/t = \min\{1/\mu_1, 1/\mu_2\}$
(`\label{subsec:cont-approx}`, L2500--2504). -/
theorem tendsto_contRenewalFunc_diag_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin 2 → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hX : ∀ n, Measurable (X n))
    (hint : ∀ i : Fin 2, Integrable (fun ω ↦ (X 0 ω i : ℝ)) P)
    (hpos : ∀ i : Fin 2, 0 < ∫ ω, (X 0 ω i : ℝ) ∂P) :
    Tendsto (fun t : ℝ≥0 ↦ contRenewalFunc P X ![t, t] / (t : ℝ)) atTop
      (𝓝 (min (∫ ω, (X 0 ω 0 : ℝ) ∂P)⁻¹ (∫ ω, (X 0 ω 1 : ℝ) ∂P)⁻¹)) := by
  have := hindep.isProbabilityMeasure
  let T₀ : ℕ → Ω → ℝ≥0 := fun n ω ↦ X n ω 0
  have hT₀ : ∀ n, Measurable (T₀ n) := fun n ↦ (measurable_pi_apply 0).comp (hX n)
  have hT₀_ind : iIndepFun T₀ P := hindep.comp (fun _ v ↦ v 0) (fun _ ↦ measurable_pi_apply 0)
  have hT₀_id : ∀ n, IdentDistrib (T₀ n) (T₀ 0) P P := fun n ↦ (hid n).comp (measurable_pi_apply 0)
  have hz₀ : P {ω | T₀ 0 ω = 0} < 1 := measure_coord_zero_lt_one_of_integral_pos (hT₀ 0) (hpos 0)
  have hzero_vec : P.real {ω | X 0 ω = 0} < 1 := by
    have hsub : ({ω | X 0 ω = 0} : Set Ω) ⊆ {ω | T₀ 0 ω = 0} := fun ω hω ↦ by
      change X 0 ω 0 = 0; rw [hω]; rfl
    rw [measureReal_def]
    exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))
      (by simpa [measureReal_def] using (ENNReal.toReal_lt_toReal (measure_ne_top P _)
        ENNReal.one_ne_top).mpr hz₀)
  have hui₀ := TauCeti.Probability.uniformIntegrable_renewalCountNat_div hT₀ hT₀_ind hT₀_id hz₀
  have hae_bound : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      ‖(contMultiCount X ![t, t] ω : ℝ) / (t : ℝ)‖ₑ ≤
        ‖(TauCeti.Probability.renewalCountNat T₀ t ω : ℝ) / (t : ℝ)‖ₑ := fun t ↦ by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hT₀_ind hT₀_id hz₀] with ω hdiv
    have hle_nat : contMultiCount X ![t, t] ω ≤ TauCeti.Probability.renewalCountNat T₀ t ω := by
      rw [← Nat.cast_le (α := ℝ≥0∞), TauCeti.Probability.natCast_renewalCountNat hdiv]
      refine (natCast_contMultiCount_le X ![t, t] ω).trans ?_
      rw [contMultiCountENNReal_def, TauCeti.Probability.renewalCount_def]
      refine tsum_le_tsum fun n ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; simpa [T₀, contRenewalEpoch_apply_eq_arrival] using h1 0
      · exact zero_le
      · exact le_rfl
    have hle_real : (contMultiCount X ![t, t] ω : ℝ) / (t : ℝ) ≤
        (TauCeti.Probability.renewalCountNat T₀ t ω : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_nat) (NNReal.coe_nonneg t)
    have hnn1 : 0 ≤ (contMultiCount X ![t, t] ω : ℝ) / (t : ℝ) := by positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn1, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hnn1.trans hle_real)]
    exact ENNReal.ofReal_le_ofReal hle_real
  set r := min (∫ ω, (X 0 ω 0 : ℝ) ∂P)⁻¹ (∫ ω, (X 0 ω 1 : ℝ) ∂P)⁻¹
  have hlim := ae_tendsto_contMultiCount_diag_div hindep hid hX hint hpos
  have hL1 : Tendsto (fun t : ℝ≥0 ↦
      eLpNorm (fun ω ↦ (contMultiCount X ![t, t] ω : ℝ) / (t : ℝ) - r) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun x hx ↦ ?_
    let y (n : ℕ) : Set.Ici (1 : ℝ≥0) := ⟨max (x n) 1, le_max_right _ _⟩
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω ↦ (contMultiCount X ![(y n : ℝ≥0), (y n : ℝ≥0)] ω : ℝ) / (y n : ℝ≥0)) P :=
      fun n ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_contMultiCount hX ![(y n : ℝ≥0), (y n : ℝ≥0)])).div_const
          _).aestronglyMeasurable
    have hvitali := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf_meas
      (memLp_const r) ((hui₀.1.comp y).ae_mono hf_meas fun n ↦ hae_bound (y n : ℝ≥0))
      (hlim.mono fun ω hω ↦ hω.comp (tendsto_atTop_mono (fun n ↦ le_max_left _ _) hx))
    refine hvitali.congr' ?_
    filter_upwards [hx.eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, y, max_eq_left hn, Pi.sub_def]
  have h := tendsto_integral_of_L1' (fun _ ↦ r) (Eventually.of_forall fun t ↦
    (integrable_contMultiCount hindep hid hX hzero_vec ![t, t]).div_const _) hL1
  simpa only [integral_div, contRenewalFunc_apply, integral_const, probReal_univ, one_smul] using h

end DiagonalStrongLaw

section ContinuousAlternatingRenewal

/-- Completed cycle duration $C_n(\omega) = U_n(\omega) + D_n(\omega)$ on $\mathbb{R}_+^2$
(`\label{subsec:cont-approx}`, L2537). -/
def contCycleDur {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0) : ℕ → Ω → Fin 2 → ℝ≥0 :=
  fun n ω ↦ U n ω + D n ω

/-- Definitional formula for `contCycleDur`. -/
theorem contCycleDur_def {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0) :
    contCycleDur U D = fun n ω ↦ U n ω + D n ω := (rfl)

@[simp] theorem contCycleDur_apply {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0) (n : ℕ) (ω : Ω) :
    contCycleDur U D n ω = U n ω + D n ω := (rfl)

@[fun_prop] theorem measurable_contCycleDur {Ω : Type*} [MeasurableSpace Ω]
    {U D : ℕ → Ω → Fin 2 → ℝ≥0} (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (n : ℕ) : Measurable (contCycleDur U D n) :=
  (hU n).add (hD n)

/-- Operational event $\{S_n \le_2 x <_2 S_n + U_n\}$ in cycle $n$ for a continuous-time
bivariate alternating renewal system (`\label{subsec:cont-approx}`, L2543). -/
def contOperationalEvent {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | contRenewalEpoch (contCycleDur U D) n ω ≤ x ∧
    ∀ i : Fin 2, x i < contRenewalEpoch (contCycleDur U D) n ω i + U n ω i}

/-- Definitional formula for `contOperationalEvent`. -/
theorem contOperationalEvent_def {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) (n : ℕ) :
    contOperationalEvent U D x n =
      {ω | contRenewalEpoch (contCycleDur U D) n ω ≤ x ∧
        ∀ i : Fin 2, x i < contRenewalEpoch (contCycleDur U D) n ω i + U n ω i} := (rfl)

@[simp] theorem mem_contOperationalEvent {Ω : Type*} {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    {x : Fin 2 → ℝ≥0} {n : ℕ} {ω : Ω} :
    ω ∈ contOperationalEvent U D x n ↔
      contRenewalEpoch (contCycleDur U D) n ω ≤ x ∧
        ∀ i : Fin 2, x i < contRenewalEpoch (contCycleDur U D) n ω i + U n ω i := Iff.rfl

@[simp] theorem contOperationalEvent_zero {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) :
    contOperationalEvent U D x 0 = {ω | ∀ i : Fin 2, x i < U 0 ω i} := by
  have h0 : (0 : Fin 2 → ℝ≥0) ≤ x := fun _ ↦ zero_le
  ext ω; simp [mem_contOperationalEvent, h0]

theorem measurableSet_contOperationalEvent {Ω : Type*} [MeasurableSpace Ω]
    {U D : ℕ → Ω → Fin 2 → ℝ≥0} (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (x : Fin 2 → ℝ≥0) (n : ℕ) :
    MeasurableSet (contOperationalEvent U D x n) := by
  have hS : Measurable (contRenewalEpoch (contCycleDur U D) n) :=
    measurable_contRenewalEpoch (measurable_contCycleDur hU hD) n
  have h2 : ∀ i : Fin 2, MeasurableSet
      {ω | x i < contRenewalEpoch (contCycleDur U D) n ω i + U n ω i} := fun i ↦
    measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp hS).add ((measurable_pi_apply i).comp (hU n)))
  have heq : contOperationalEvent U D x n =
      {ω | contRenewalEpoch (contCycleDur U D) n ω ≤ x} ∩
        ({ω | x 0 < contRenewalEpoch (contCycleDur U D) n ω 0 + U n ω 0} ∩
         {ω | x 1 < contRenewalEpoch (contCycleDur U D) n ω 1 + U n ω 1}) := by
    ext ω; simp [mem_contOperationalEvent, Fin.forall_fin_two]
  rw [heq]
  exact (hS (measurableSet_Iic_fin2 x)).inter ((h2 0).inter (h2 1))

/-- Operational events across distinct cycles are pairwise disjoint
(`\label{subsec:cont-approx}`, L2543--2545). -/
theorem pairwise_disjoint_contOperationalEvent {Ω : Type*} (U D : ℕ → Ω → Fin 2 → ℝ≥0)
    (x : Fin 2 → ℝ≥0) :
    Pairwise (fun m n ↦
      Disjoint (contOperationalEvent U D x m) (contOperationalEvent U D x n)) := by
  have hlt : ∀ {n m : ℕ}, n < m →
      Disjoint (contOperationalEvent U D x n) (contOperationalEvent U D x m) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun ω hn hm ↦ ?_
    have hsucc : contRenewalEpoch (contCycleDur U D) (n + 1) ω 0 =
        contRenewalEpoch (contCycleDur U D) n ω 0 + (U n ω 0 + D n ω 0) := by
      simpa [contCycleDur_apply] using congr_fun (contRenewalEpoch_succ (contCycleDur U D) n ω) 0
    have hle : contRenewalEpoch (contCycleDur U D) n ω 0 + U n ω 0 ≤ x 0 := by
      calc contRenewalEpoch (contCycleDur U D) n ω 0 + U n ω 0
          ≤ contRenewalEpoch (contCycleDur U D) n ω 0 + (U n ω 0 + D n ω 0) :=
            add_le_add_right le_self_add _
        _ = contRenewalEpoch (contCycleDur U D) (n + 1) ω 0 := hsucc.symm
        _ ≤ x 0 :=
            (monotone_contRenewalEpoch (contCycleDur U D) ω (Nat.succ_le_of_lt hnm) 0).trans
              (hm.1 0)
    exact not_lt_of_ge hle (hn.2 0)
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Continuous-time bivariate point availability
$A(x) = \mathbb{P}\bigl(\bigcup_{n=0}^{\infty} \{S_n \le_2 x <_2 S_n + U_{n+1}\}\bigr)$ on
$\mathbb{R}_+^2$ (`\label{subsec:cont-approx}`, L2541--2545). -/
noncomputable def contPointAvailability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) : ℝ :=
  P.real (⋃ n : ℕ, contOperationalEvent U D x n)

/-- Definitional formula for `contPointAvailability`. -/
theorem contPointAvailability_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contPointAvailability P U D x = P.real (⋃ n : ℕ, contOperationalEvent U D x n) := (rfl)

@[simp] theorem contPointAvailability_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contPointAvailability P U D x = P.real (⋃ n : ℕ, contOperationalEvent U D x n) := (rfl)

/-- Unconditional series expansion
$A(x) = \sum_{n=0}^{\infty} \mathbb{P}(S_n \le_2 x <_2 S_n + U_{n+1})$
(`\label{subsec:cont-approx}`, L2545). -/
theorem hasSum_contPointAvailability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) (x : Fin 2 → ℝ≥0) :
    HasSum (fun n : ℕ ↦ P.real (contOperationalEvent U D x n)) (contPointAvailability P U D x) := by
  have hunion : P (⋃ n : ℕ, contOperationalEvent U D x n) =
      ∑' n : ℕ, P (contOperationalEvent U D x n) :=
    measure_iUnion (pairwise_disjoint_contOperationalEvent U D x)
      (measurableSet_contOperationalEvent hU hD x)
  have hs : Summable fun n : ℕ ↦ P.real (contOperationalEvent U D x n) := by
    simpa [measureReal_def] using ENNReal.summable_toReal (hunion ▸ measure_ne_top P _)
  have hval : ∑' n : ℕ, P.real (contOperationalEvent U D x n) = contPointAvailability P U D x := by
    simp only [measureReal_def, contPointAvailability_apply, hunion]
    exact (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P _).symm
  exact hval ▸ hs.hasSum

/-- Joint survival function $S_U(x_1, x_2) = \mathbb{P}(U_1 >_2 (x_1, x_2))$ on
$\mathbb{R}_+^2$ (`\label{subsec:cont-approx}`, L2558). -/
noncomputable def contUpSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) : ℝ :=
  P.real {ω | ∀ i : Fin 2, x i < U 0 ω i}

/-- Definitional formula for `contUpSurvival`. -/
theorem contUpSurvival_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contUpSurvival P U x = P.real {ω | ∀ i : Fin 2, x i < U 0 ω i} := (rfl)

@[simp] theorem contUpSurvival_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (x : Fin 2 → ℝ≥0) :
    contUpSurvival P U x = P.real {ω | ∀ i : Fin 2, x i < U 0 ω i} := (rfl)

private lemma measurable_real_contOperationalEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) (n : ℕ) (x : Fin 2 → ℝ≥0) :
    Measurable (fun t : Fin 2 → ℝ≥0 ↦ P.real (contOperationalEvent U D (x - t) n)) := by
  let ν := P.map (fun ω ↦ (contRenewalEpoch (contCycleDur U D) n ω, U n ω))
  have : IsFiniteMeasure ν := inferInstance
  let B : Set ((Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0))) :=
    {p | p.2.1 ≤ p.1 ∧ ∀ i : Fin 2, p.1 i < p.2.1 i + p.2.2 i}
  have hB : MeasurableSet B := by
    have hA : MeasurableSet
        {p : (Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) | p.2.1 ≤ p.1} := by
      rw [show {p : (Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) | p.2.1 ≤ p.1} =
          {p | p.2.1 0 ≤ p.1 0} ∩ {p | p.2.1 1 ≤ p.1 1} by
        ext p; simp [Pi.le_def, Fin.forall_fin_two]]
      exact (measurableSet_le ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
        ((measurable_pi_apply 0).comp measurable_fst)).inter
        (measurableSet_le ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_snd))
          ((measurable_pi_apply 1).comp measurable_fst))
    have h2 : ∀ i : Fin 2, MeasurableSet
        {p : (Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) | p.1 i < p.2.1 i + p.2.2 i} :=
      fun i ↦ measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).add
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    rw [show B = {p | p.2.1 ≤ p.1} ∩
        ({p | p.1 0 < p.2.1 0 + p.2.2 0} ∩ {p | p.1 1 < p.2.1 1 + p.2.2 1}) by
      ext p; simp [B, Fin.forall_fin_two]]
    exact hA.inter ((h2 0).inter (h2 1))
  have hcomp : (fun t : Fin 2 → ℝ≥0 ↦ P.real (contOperationalEvent U D (x - t) n)) =
      (fun y : Fin 2 → ℝ≥0 ↦ (ν (Prod.mk y ⁻¹' B)).toReal) ∘ (fun t ↦ x - t) := by
    ext t
    rw [Function.comp_apply, measureReal_def, Measure.map_apply
      ((measurable_contRenewalEpoch (measurable_contCycleDur hU hD) n).prodMk (hU n))
      (measurable_prodMk_left hB)]
    rfl
  rw [hcomp]
  exact (measurable_measure_prodMk_left hB).ennreal_toReal.comp
    (measurable_sub_fin2.comp (measurable_const.prodMk measurable_id))

private lemma contOperationalEvent_succ_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n))
    (n : ℕ) (x : Fin 2 → ℝ≥0) :
    P.real (contOperationalEvent U D x (n + 1)) =
      bivStieltjesConv (fun y ↦ P.real (contOperationalEvent U D y n))
        (P.map (contCycleDur U D 0)) x := by
  have := hindep.isProbabilityMeasure
  let Z : ℕ → Ω → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) := fun m ω ↦ (U m ω, D m ω)
  have hZ : ∀ m, Measurable (Z m) := fun m ↦ (hU m).prodMk (hD m)
  let U' : ℕ → Ω → Fin 2 → ℝ≥0 := fun m ω ↦ U (m + 1) ω
  let D' : ℕ → Ω → Fin 2 → ℝ≥0 := fun m ω ↦ D (m + 1) ω
  let rest : Ω → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) :=
    fun ω ↦ (contRenewalEpoch (contCycleDur U' D') n ω, U' n ω)
  have hrest_meas : Measurable rest :=
    (measurable_contRenewalEpoch
      (measurable_contCycleDur (fun m ↦ hU (m + 1)) (fun m ↦ hD (m + 1))) n).prodMk (hU (n + 1))
  have hind_pair : IndepFun (contCycleDur U D 0) rest P := by
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hZ
      (by simp [Set.disjoint_singleton_left] : Disjoint ({0} : Set ℕ) (Set.Ici 1))
    have hm0 : Measurable[TauCeti.Probability.blockSigma Z {0}] (contCycleDur U D 0) :=
      (measurable_fst.add measurable_snd).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0))
    have hm_rest : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)] rest :=
      Measurable.prodMk
        (by change Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)]
              (fun ω ↦ ∑ i ∈ Finset.range n, ((Z (i + 1) ω).1 + (Z (i + 1) ω).2))
            exact Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
              (measurable_fst.add measurable_snd).comp
                (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
                  (Set.mem_Ici.2 (by omega))))
        (measurable_fst.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_Ici.2 (by omega))))
    exact ProbabilityTheory.indep_of_indep_of_le hblk hm0.comap_le hm_rest.comap_le
  have hid_rest : IdentDistrib rest
      (fun ω ↦ (contRenewalEpoch (contCycleDur U D) n ω, U n ω)) P P := by
    have hpi : IdentDistrib (fun ω (j : Fin (n + 1)) ↦ Z (j.1 + 1) ω)
        (fun ω (j : Fin (n + 1)) ↦ Z j.1 ω) P P :=
      ProbabilityTheory.IdentDistrib.pi (fun j ↦ (hid (j.1 + 1)).trans (hid j.1).symm)
        (hindep.precomp fun i j hij ↦ Fin.ext (Nat.succ.inj hij))
        (hindep.precomp Fin.val_injective)
    let evalTuple : (Fin (n + 1) → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) →
        (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) :=
      fun w ↦ (∑ j : Fin n, ((w j.castSucc).1 + (w j.castSucc).2), (w (Fin.last n)).1)
    have heval_meas : Measurable evalTuple :=
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (measurable_fst.comp (measurable_pi_apply j.castSucc)).add
          (measurable_snd.comp (measurable_pi_apply j.castSucc))).prodMk
        (measurable_fst.comp (measurable_pi_apply (Fin.last n)))
    have hev1 : evalTuple ∘ (fun ω (j : Fin (n + 1)) ↦ Z (j.1 + 1) ω) = rest := by
      funext ω; simp only [Function.comp_apply, evalTuple, rest, contRenewalEpoch_def,
        contCycleDur_apply, Fin.val_castSucc, Fin.last, Z, U', D', ← Fin.sum_univ_eq_sum_range]
    have hev0 : evalTuple ∘ (fun ω (j : Fin (n + 1)) ↦ Z j.1 ω) =
        fun ω ↦ (contRenewalEpoch (contCycleDur U D) n ω, U n ω) := by
      funext ω; simp only [Function.comp_apply, evalTuple, contRenewalEpoch_def,
        contCycleDur_apply, Fin.val_castSucc, Fin.last, Z, ← Fin.sum_univ_eq_sum_range]
    rw [← hev1, ← hev0]
    exact hpi.comp heval_meas
  let F : Set ((Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0))) :=
    {p | p.1 + p.2.1 ≤ x ∧ ∀ i : Fin 2, x i < (p.1 + p.2.1) i + p.2.2 i}
  have hF_meas : MeasurableSet F := by
    have h1 : MeasurableSet
        {p : (Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) | p.1 + p.2.1 ≤ x} :=
      (measurable_fst.add (measurable_fst.comp measurable_snd)) (measurableSet_Iic_fin2 x)
    have h2 : ∀ i : Fin 2, MeasurableSet
        {p : (Fin 2 → ℝ≥0) × ((Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) | x i < (p.1 + p.2.1) i + p.2.2 i} :=
      fun i ↦ measurableSet_lt measurable_const
        (((measurable_pi_apply i).comp
          (measurable_fst.add (measurable_fst.comp measurable_snd))).add
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    rw [show F = {p | p.1 + p.2.1 ≤ x} ∩
        ({p | x 0 < (p.1 + p.2.1) 0 + p.2.2 0} ∩ {p | x 1 < (p.1 + p.2.1) 1 + p.2.2 1}) by
      ext p; simp [F, Fin.forall_fin_two]]
    exact h1.inter ((h2 0).inter (h2 1))
  have hpre : contOperationalEvent U D x (n + 1) =
      (fun ω ↦ (contCycleDur U D 0 ω, rest ω)) ⁻¹' F := by
    ext ω
    have hS : contRenewalEpoch (contCycleDur U D) (n + 1) ω =
        contCycleDur U D 0 ω + contRenewalEpoch (contCycleDur U' D') n ω := by
      have hshift : (fun i ↦ contCycleDur U D (1 + i)) = contCycleDur U' D' := by
        ext i ω'; simp [Nat.add_comm 1 i, U', D']
      simpa [Nat.add_comm 1 n, hshift] using contRenewalEpoch_add (contCycleDur U D) 1 n ω
    simp only [mem_contOperationalEvent, Set.mem_preimage, F, Set.mem_ofPred_eq, hS, rest, U']
  let ν := P.map (fun ω ↦ (contRenewalEpoch (contCycleDur U D) n ω, U n ω))
  have hprobC : IsProbabilityMeasure (P.map (contCycleDur U D 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_contCycleDur hU hD 0).aemeasurable).mpr ‹_›
  have hprob_nu : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_contRenewalEpoch (measurable_contCycleDur hU hD) n).prodMk
        (hU n)).aemeasurable).mpr ‹_›
  have hmap_prod : P.map (fun ω ↦ (contCycleDur U D 0 ω, rest ω)) =
      (P.map (contCycleDur U D 0)).prod ν := by
    rw [hind_pair.map_prod_eq_prod_map_map (measurable_contCycleDur hU hD 0).aemeasurable
      hrest_meas.aemeasurable, hid_rest.map_eq]
  have hP_eq : P (contOperationalEvent U D x (n + 1)) =
      ∫⁻ t in Set.Iic x, P (contOperationalEvent U D (x - t) n) ∂(P.map (contCycleDur U D 0)) := by
    rw [hpre, ← Measure.map_apply ((measurable_contCycleDur hU hD 0).prodMk hrest_meas) hF_meas,
      hmap_prod, Measure.prod_apply hF_meas]
    have hsec : ∀ t : Fin 2 → ℝ≥0,
        ν (Prod.mk t ⁻¹' F) =
          (Set.Iic x).indicator (fun t' ↦ P (contOperationalEvent U D (x - t') n)) t := by
      intro t
      by_cases ht : t ≤ x
      · rw [Set.indicator_of_mem ht, Measure.map_apply
          ((measurable_contRenewalEpoch (measurable_contCycleDur hU hD) n).prodMk (hU n))
          (measurable_prodMk_left hF_meas)]
        congr 1; ext ω
        simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, mem_contOperationalEvent,
          Pi.le_def, Pi.add_apply, Pi.sub_apply, Fin.forall_fin_two]
        refine ⟨fun ⟨⟨h0, h1⟩, hu0, hu1⟩ ↦
            ⟨⟨le_tsub_of_add_le_left h0, le_tsub_of_add_le_left h1⟩,
              (tsub_lt_iff_left (ht 0)).mpr (by simpa [add_assoc] using hu0),
              (tsub_lt_iff_left (ht 1)).mpr (by simpa [add_assoc] using hu1)⟩,
          fun ⟨⟨h0, h1⟩, hu0, hu1⟩ ↦
            ⟨⟨(le_tsub_iff_left (ht 0)).mp h0, (le_tsub_iff_left (ht 1)).mp h1⟩,
              by simpa [add_assoc] using (tsub_lt_iff_left (ht 0)).mp hu0,
              by simpa [add_assoc] using (tsub_lt_iff_left (ht 1)).mp hu1⟩⟩
      · rw [Set.indicator_of_notMem ht]
        have hemp : Prod.mk t ⁻¹' F = ∅ := by
          ext q; simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨hle, _⟩; exact ht (le_self_add.trans hle)
        simp [hemp]
    simp_rw [hsec]; rw [lintegral_indicator (measurableSet_Iic_fin2 x)]
  rw [measureReal_def, hP_eq, bivStieltjesConv_def,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (measurable_real_contOperationalEvent (P := P) hU hD n x).aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_Iic_fin2 x) fun t _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Equation `\eqref{eq:avail-cont}`: continuous-time bivariate alternating-renewal integral
equation $A(x) = S_U(x) + [A \star F_C](x)$ (`\label{subsec:cont-approx}`, L2550--2556). -/
theorem contPointAvailability_eq_renewalIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    (hindep : iIndepFun (fun n ω ↦ (U n ω, D n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (U n ω, D n ω)) (fun ω ↦ (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, Measurable (U n)) (hD : ∀ n, Measurable (D n)) (x : Fin 2 → ℝ≥0) :
    contPointAvailability P U D x =
      contUpSurvival P U x +
        bivStieltjesConv (contPointAvailability P U D) (P.map (contCycleDur U D 0)) x := by
  have := hindep.isProbabilityMeasure
  have hprobC : IsProbabilityMeasure (P.map (contCycleDur U D 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_contCycleDur hU hD 0).aemeasurable).mpr ‹_›
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_contPointAvailability (P := P) hU hD x)
  simp only [Finset.sum_range_one, contOperationalEvent_zero] at hshift
  let μ := (P.map (contCycleDur U D 0)).restrict (Set.Iic x)
  have : IsFiniteMeasure μ := inferInstance
  let f : ℕ → (Fin 2 → ℝ≥0) → ℝ := fun n t ↦ P.real (contOperationalEvent U D (x - t) n)
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_real_contOperationalEvent (P := P) hU hD n x).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; simp)
  have hEq : (fun n ↦ ∫ t, f n t ∂μ) = fun n ↦ P.real (contOperationalEvent U D x (n + 1)) := by
    ext n; exact (contOperationalEvent_succ_eq_stieltjes hindep hid hU hD n x).symm
  have hsum_norm : Summable fun n ↦ ∫ t, ‖f n t‖ ∂μ := by
    have hEq' : (fun n ↦ ∫ t, ‖f n t‖ ∂μ) = fun n ↦ ∫ t, f n t ∂μ := funext fun n ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg measureReal_nonneg)
    rw [hEq', hEq]; exact hshift.summable
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hsum_norm
  have hae_sum : (fun t ↦ ∑' n, f n t) =ᵐ[μ] fun t ↦ contPointAvailability P U D (x - t) :=
    Eventually.of_forall fun t ↦ (hasSum_contPointAvailability (P := P) hU hD (x - t)).tsum_eq
  rw [bivStieltjesConv_def, ← integral_congr_ae hae_sum, ← htsum, hEq, hshift.tsum_eq,
    contUpSurvival_apply]
  ring

/-- Grid-sampled up-time survival sequence $S_{U, h_{1:2}}(k_1, k_2) = S_U(h_1 k_1, h_2 k_2)$
(`\label{subsec:cont-approx}`, L2563--2567). -/
noncomputable def gridUpSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 where
  toFun k := contUpSurvival P U (gridPoint h₁ h₂ k)

/-- Definitional formula for `gridUpSurvival`. -/
theorem gridUpSurvival_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridUpSurvival P U h₁ h₂ = ⟨fun k ↦ contUpSurvival P U (gridPoint h₁ h₂ k)⟩ := (rfl)

@[simp] theorem gridUpSurvival_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) (k : Fin 2 → ℕ) :
    gridUpSurvival P U h₁ h₂ k = contUpSurvival P U (gridPoint h₁ h₂ k) := (rfl)

/-- Discretized cycle-duration cell pmf $f_{h_{1:2}, C}$ (`\label{subsec:cont-approx}`, L2569). -/
noncomputable def gridCyclePMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 :=
  gridCellPMF P (contCycleDur U D 0) h₁ h₂

/-- Definitional formula for `gridCyclePMF`. -/
theorem gridCyclePMF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridCyclePMF P U D h₁ h₂ = gridCellPMF P (contCycleDur U D 0) h₁ h₂ := (rfl)

/-- Grid-discretized availability approximation
$A_{h_{1:2}} = (e_0 - f_{h_{1:2}, C})^{(-1)} * S_{U, h_{1:2}}$
(`\label{subsec:cont-approx}`, L2572--2578). -/
noncomputable def gridAvailabilityApprox {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) : MultiSeq 2 :=
  convInv (1 - gridCyclePMF P U D h₁ h₂) * gridUpSurvival P U h₁ h₂

/-- Definitional formula for `gridAvailabilityApprox`. -/
theorem gridAvailabilityApprox_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → Fin 2 → ℝ≥0) (h₁ h₂ : ℝ≥0) :
    gridAvailabilityApprox P U D h₁ h₂ =
      convInv (1 - gridCyclePMF P U D h₁ h₂) * gridUpSurvival P U h₁ h₂ := (rfl)

/-- Uniqueness and explicit convolutional solution of the discretized availability renewal
equation $A_{h_{1:2}} = S_{U, h_{1:2}} + f_{h_{1:2}, C} * A_{h_{1:2}}$
(`\label{subsec:cont-approx}`, L2573--2578). -/
theorem existsUnique_gridAvailabilityApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U D : ℕ → Ω → Fin 2 → ℝ≥0}
    (hU₀ : Measurable (U 0)) (hD₀ : Measurable (D 0))
    (hzero : P.real {ω | contCycleDur U D 0 ω = 0} < 1)
    {h₁ h₂ : ℝ≥0} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (g : MultiSeq 2) :
    IsRenewalEq (gridCyclePMF P U D h₁ h₂) (gridUpSurvival P U h₁ h₂) g ↔
      g = gridAvailabilityApprox P U D h₁ h₂ := by
  have hC₀ : Measurable (contCycleDur U D 0) := (hU₀.add hD₀)
  have h0 : gridCyclePMF P U D h₁ h₂ 0 < 1 := by
    rw [gridCyclePMF_def, gridCellPMF_eq_pmfSeq_discretize hC₀ hh₁ hh₂, pmfSeq_apply]
    exact probReal_discretizeVec_eq_zero_lt_one hzero hh₁ hh₂
  exact isRenewalEq_iff_eq_convInv_mul h0.ne

end ContinuousAlternatingRenewal

end Papers.arxiv_2606_31455

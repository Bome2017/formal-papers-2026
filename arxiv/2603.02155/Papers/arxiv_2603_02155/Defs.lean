module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v2), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# KL-Regularized Multi-Armed Bandits: Objective, Gibbs Policy, and Suboptimality Identities

This module formalizes the KL-regularized bandit objective, closed-form Gibbs optimal policy,
suboptimality decomposition, optimistic Taylor expansion bound, and sharp bounded-reward
suboptimality bounds from `arXiv:2603.02155v2`.

## Main declarations

- `Papers.arxiv_2603_02155.clampUnit`: projection $[x]_{[0,1]} = \min(\max(x, 0), 1)$.
- `Papers.arxiv_2603_02155.gibbsPartition`, `Papers.arxiv_2603_02155.gibbsPolicy`:
  exponentially tilted reference policy $\pi^*(a) \propto \pi^{\mathrm{ref}}(a) \exp(\eta r(a))$.
- `Papers.arxiv_2603_02155.klObjective`, `Papers.arxiv_2603_02155.klObjectiveEReal`,
  `Papers.arxiv_2603_02155.subOptGap`: KL-regularized objective and policy suboptimality gap.
- `Papers.arxiv_2603_02155.subOptGap_eq_inv_eta_mul_klDiv`: KL suboptimality identity
  $\mathrm{SubOpt}_r(\pi, \pi^*_r) = \eta^{-1} \mathrm{KL}(\pi \| \pi^*_r)$.
- `Papers.arxiv_2603_02155.subOptGap_gibbsPolicy_le_of_optimistic`: quadratic upper bound on
  suboptimality for optimistic reward estimators.
- `Papers.arxiv_2603_02155.subOptGap_gibbsPolicy_le_two`,
  `Papers.arxiv_2603_02155.subOptGap_gibbsPolicy_le_one_of_optimistic`,
  `Papers.arxiv_2603_02155.subOptGap_self_ref_le_eta_div_eight`,
  `Papers.arxiv_2603_02155.exists_counterexample_subOptGap_gibbsPolicy_gt_one`: sharp bounded
  suboptimality bounds (universal bound $2$, optimistic bound $1$) and a two-arm witness showing
  the unguarded bound $1$ fails for non-uniform $\pi^{\mathrm{ref}}$.

## Source correspondence

- Problem setup (Section 3, Equations (1)–(2)):
  `klObjective`, `klObjectiveEReal`, `gibbsPartition`, `gibbsPolicy`, `subOptGap`,
  `klObjective_le_gibbsPolicy`, `klObjectiveEReal_le_gibbsPolicy`.
- Optimistic Taylor regret decomposition (Lemma B.1):
  `subOptGap_gibbsPolicy_le_of_optimistic`.
- Auxiliary bounded-reward suboptimality bounds (see `README.md#formalization-notes`):
  `subOptGap_gibbsPolicy_le_two`, `subOptGap_gibbsPolicy_le_one_of_optimistic`,
  `exists_counterexample_subOptGap_gibbsPolicy_gt_one`.
- KL suboptimality identity (Lemma D.4):
  `subOptGap_eq_inv_eta_mul_klDiv`, `klObjectiveEReal_gibbsPolicy_sub_eq`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Unit-interval clamping -/

/-- Clamping $[x]_{[0,1]} = \min(\max(x, 0), 1)$ of a real scalar onto $[0, 1]$. -/
def clampUnit (x : ℝ) : ℝ := min (max x 0) 1

lemma clampUnit_def (x : ℝ) : clampUnit x = min (max x 0) 1 := by rfl

/-- For every real $x$, $\mathrm{clampUnit}(x) \in [0, 1]$. -/
theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩

@[simp]
lemma clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := (clampUnit_mem_Icc x).1

@[simp]
lemma clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 := (clampUnit_mem_Icc x).2

@[simp]
lemma clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit, max_eq_left hx.1, min_eq_left hx.2]

/-- If $y \in [0, 1]$ and $y \le x$, then $y \le \mathrm{clampUnit}(x)$. -/
theorem le_clampUnit_of_mem_Icc {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hyx : y ≤ x) :
    y ≤ clampUnit x :=
  le_min (hyx.trans (le_max_left x 0)) hy.2

/-- If $y \in [0, 1]$ and $y \le x$, then $\mathrm{clampUnit}(x) - y \le x - y$. -/
theorem clampUnit_sub_le_of_mem_Icc {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hyx : y ≤ x) :
    clampUnit x - y ≤ x - y := by
  have hmax : max x 0 = x := max_eq_left (hy.1.trans hyx)
  have hle : clampUnit x ≤ x := by rw [clampUnit, hmax]; exact min_le_left x 1
  linarith

/-! ### Finite PMF KL divergence helpers -/

/-- Sum of real probabilities `(p a).toReal` over a finite type equals $1$. -/
theorem sum_toReal_pmf {A : Type*} [Fintype A] (p : PMF A) :
    ∑ a : A, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  have h1 : (∑ a : A, p a).toReal = 1 := by rw [htsum]; simp
  rwa [ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)] at h1

private lemma measureReal_toMeasure_singleton {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (a : A) :
    p.toMeasure.real {a} = (p a).toReal := by
  rw [Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a)]

private lemma toMeasure_ac_iff_support_subset {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p q : PMF A) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  constructor
  · intro hac a ha
    rw [PMF.mem_support_iff] at ha ⊢
    intro hqa
    apply ha
    have hq0 : q.toMeasure {a} = 0 := by
      rwa [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at hp0
  · intro hsub
    refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
    rw [p.toMeasure_apply hs]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases has : a ∈ s
    · simp only [Set.indicator_of_mem has]
      by_contra hpa
      have hqa : q a ≠ 0 := hsub hpa
      have hle : q a ≤ q.toMeasure s := by
        rw [← q.toMeasure_apply_singleton a (measurableSet_singleton a)]
        exact measure_mono (Set.singleton_subset_iff.mpr has)
      exact hqa (le_antisymm (hle.trans_eq hqs) zero_le)
    · simp [has]

/-- For finite probability mass functions $p, q$, $\mathrm{KL}(p \| q) < \infty$ if and only if
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem klDiv_pmf_ne_top_iff {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p q : PMF A) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ↔ p.support ⊆ q.support := by
  rw [klDiv_ne_top_iff, toMeasure_ac_iff_support_subset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Integrable.of_finite⟩⟩

/-- Explicit finite-sum formula for $\mathrm{KL}(p \| q)$ when $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$. -/
theorem klDiv_pmf_eq_ofReal_sum {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p q : PMF A} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := (toMeasure_ac_iff_support_subset p q).mpr hsub
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [measureReal_toMeasure_singleton]
  by_cases hpa : p a = 0
  · simp [hpa]
  · have hqa : q a ≠ 0 := hsub hpa
    have hq_meas : q.toMeasure {a} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
    simp only [llr]
    rw [Measure.rnDeriv_eq_measure_singleton_div hq_meas (measure_ne_top _ _),
      ENNReal.toReal_div, p.toMeasure_apply_singleton a (measurableSet_singleton a),
      q.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Real-valued finite-sum formula for $(\mathrm{KL}(p \| q)).\mathrm{toReal}$ when
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem toReal_klDiv_pmf_eq_sum {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p q : PMF A} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hkl := klDiv_pmf_eq_ofReal_sum hsub
  have hnn : 0 ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
    have h := InformationTheory.discreteKLDiv_nonneg
      (p := fun a ↦ (p a).toReal) (q := fun a ↦ (q a).toReal)
      (fun a ↦ ENNReal.toReal_nonneg) (fun a ↦ ENNReal.toReal_nonneg)
      (sum_toReal_pmf p) (sum_toReal_pmf q) ?_
    · rwa [InformationTheory.discreteKLDiv_eq_sum] at h
    · intro a hqa0
      have hqa : q a = 0 :=
        (ENNReal.toReal_eq_zero_iff (q a)).mp hqa0 |>.resolve_right (q.apply_ne_top a)
      by_contra hpa0
      have hpa : p a ≠ 0 := fun h ↦ hpa0 (by simp [h])
      exact hsub hpa hqa
  rw [hkl, ENNReal.toReal_ofReal hnn]

/-! ### Gibbs optimal policy and KL-regularized objective -/

section GibbsPolicy

variable {A : Type*} [Fintype A]

/-- Partition function $Z_r = \sum_{a \in A} \pi^{\mathrm{ref}}(a) \exp(\eta r(a))$ of the
KL-regularized bandit objective. -/
noncomputable def gibbsPartition (πref : PMF A) (η : ℝ) (r : A → ℝ) : ℝ :=
  ∑ a : A, (πref a).toReal * Real.exp (η * r a)

lemma gibbsPartition_def (πref : PMF A) (η : ℝ) (r : A → ℝ) :
    gibbsPartition πref η r = ∑ a : A, (πref a).toReal * Real.exp (η * r a) := by rfl

/-- The Gibbs partition function is strictly positive for every reference policy
$\pi^{\mathrm{ref}} \in \Delta(A)$. -/
theorem gibbsPartition_pos (πref : PMF A) (η : ℝ) (r : A → ℝ) :
    0 < gibbsPartition πref η r := by
  obtain ⟨a₀, ha₀⟩ := πref.support_nonempty
  rw [PMF.mem_support_iff] at ha₀
  have ha₀_pos : 0 < (πref a₀).toReal :=
    ENNReal.toReal_pos ha₀ (πref.apply_ne_top a₀)
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
    ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀_pos (Real.exp_pos _)⟩

lemma gibbsPartition_ne_zero (πref : PMF A) (η : ℝ) (r : A → ℝ) :
    gibbsPartition πref η r ≠ 0 :=
  (gibbsPartition_pos πref η r).ne'

/-- Exponentially tilted Gibbs policy $\pi^*(a) = \pi^{\mathrm{ref}}(a) \exp(\eta r(a)) / Z_r$,
the unique maximizer of the KL-regularized objective. -/
noncomputable def gibbsPolicy (πref : PMF A) (η : ℝ) (r : A → ℝ) : PMF A :=
  PMF.ofFintype
    (fun a ↦ ENNReal.ofReal ((πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r))
    (by
      have hZ : 0 < gibbsPartition πref η r := gibbsPartition_pos πref η r
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun a _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) hZ.le)]
      simp_rw [← Finset.sum_div, ← gibbsPartition_def, div_self hZ.ne', ENNReal.ofReal_one])

lemma gibbsPolicy_apply (πref : PMF A) (η : ℝ) (r : A → ℝ) (a : A) :
    gibbsPolicy πref η r a =
      ENNReal.ofReal ((πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r) := by
  simp [gibbsPolicy]

@[simp]
lemma toReal_gibbsPolicy_apply (πref : PMF A) (η : ℝ) (r : A → ℝ) (a : A) :
    (gibbsPolicy πref η r a).toReal =
      (πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r := by
  rw [gibbsPolicy_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
    (gibbsPartition_pos πref η r).le

@[simp]
lemma support_gibbsPolicy (πref : PMF A) (η : ℝ) (r : A → ℝ) :
    (gibbsPolicy πref η r).support = πref.support := by
  ext a
  simp only [PMF.mem_support_iff, gibbsPolicy_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  rw [div_pos_iff_of_pos_right (gibbsPartition_pos πref η r),
    mul_pos_iff_of_pos_right (Real.exp_pos _)]
  exact ⟨fun h ↦ fun h0 ↦ by simp [h0] at h,
    fun h ↦ ENNReal.toReal_pos h (πref.apply_ne_top a)⟩

@[simp]
lemma gibbsPolicy_const (πref : PMF A) (η c : ℝ) :
    gibbsPolicy πref η (fun _ ↦ c) = πref := by
  ext a
  have hZ : gibbsPartition πref η (fun _ ↦ c) = Real.exp (η * c) := by
    rw [gibbsPartition_def, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
  rw [gibbsPolicy_apply, hZ, mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
    ENNReal.ofReal_toReal (πref.apply_ne_top a)]

end GibbsPolicy

section ObjectiveDefs

variable {A : Type*} [Fintype A] [MeasurableSpace A]

/-- Real-valued KL-regularized objective
$J(\pi) = \mathbb{E}_{a \sim \pi}[r(a)] - \eta^{-1} \mathrm{KL}(\pi \| \pi^{\mathrm{ref}})$
on policies with $\mathrm{supp}(\pi) \subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$. -/
noncomputable def klObjective (r : A → ℝ) (η : ℝ) (πref π : PMF A) : ℝ :=
  (∑ a : A, (π a).toReal * r a) - η⁻¹ * (klDiv π.toMeasure πref.toMeasure).toReal

lemma klObjective_def (r : A → ℝ) (η : ℝ) (πref π : PMF A) :
    klObjective r η πref π =
      (∑ a : A, (π a).toReal * r a) - η⁻¹ * (klDiv π.toMeasure πref.toMeasure).toReal := by rfl

/-- Extended-real KL-regularized objective $J(\pi) \in [-\infty, +\infty]$, taking value $-\infty$
whenever $\pi \not\ll \pi^{\mathrm{ref}}$ ($\eta > 0$) without any `toReal` totalization. -/
noncomputable def klObjectiveEReal (r : A → ℝ) (η : ℝ) (πref π : PMF A) : EReal :=
  ((∑ a : A, (π a).toReal * r a : ℝ) : EReal) -
    ((ENNReal.ofReal η⁻¹ * klDiv π.toMeasure πref.toMeasure : ℝ≥0∞) : EReal)

lemma klObjectiveEReal_def (r : A → ℝ) (η : ℝ) (πref π : PMF A) :
    klObjectiveEReal r η πref π =
      ((∑ a : A, (π a).toReal * r a : ℝ) : EReal) -
        ((ENNReal.ofReal η⁻¹ * klDiv π.toMeasure πref.toMeasure : ℝ≥0∞) : EReal) := by rfl

/-- Suboptimality gap $\mathrm{SubOpt}_r(\pi, \pi^*_r) = J_r(\pi^*_r) - J_r(\pi)$ relative to the
Gibbs optimal policy $\pi^*_r$. -/
noncomputable def subOptGap (r : A → ℝ) (η : ℝ) (πref π : PMF A) : ℝ :=
  klObjective r η πref (gibbsPolicy πref η r) - klObjective r η πref π

lemma subOptGap_def (r : A → ℝ) (η : ℝ) (πref π : PMF A) :
    subOptGap r η πref π =
      klObjective r η πref (gibbsPolicy πref η r) - klObjective r η πref π := by rfl

@[simp]
lemma subOptGap_gibbsPolicy_self (r : A → ℝ) (η : ℝ) (πref : PMF A) :
    subOptGap r η πref (gibbsPolicy πref η r) = 0 := sub_self _

end ObjectiveDefs

section ObjectiveIdentities

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- When $\eta > 0$ and $\mathrm{supp}(\pi) \subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$,
`klObjectiveEReal` coincides with the finite real value `klObjective`. -/
theorem klObjectiveEReal_eq_coe {r : A → ℝ} {η : ℝ} {πref π : PMF A}
    (hη : 0 < η) (hsub : π.support ⊆ πref.support) :
    klObjectiveEReal r η πref π = (klObjective r η πref π : EReal) := by
  have hfin : klDiv π.toMeasure πref.toMeasure ≠ ⊤ := (klDiv_pmf_ne_top_iff π πref).mpr hsub
  have hmul_ne_top : ENNReal.ofReal η⁻¹ * klDiv π.toMeasure πref.toMeasure ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htoReal : (ENNReal.ofReal η⁻¹ * klDiv π.toMeasure πref.toMeasure).toReal =
      η⁻¹ * (klDiv π.toMeasure πref.toMeasure).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hη.le)]
  rw [klObjectiveEReal_def, klObjective_def,
    ← ENNReal.ofReal_toReal hmul_ne_top, htoReal]
  have hnn : 0 ≤ η⁻¹ * (klDiv π.toMeasure πref.toMeasure).toReal :=
    mul_nonneg (inv_nonneg.mpr hη.le) ENNReal.toReal_nonneg
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnn, EReal.coe_sub]

/-- Closed-form optimal value $J(\pi^*_r) = \eta^{-1} \log \sum_a \pi^{\mathrm{ref}}(a)
\exp(\eta r(a))$ of the KL-regularized objective. -/
theorem klObjective_gibbsPolicy (r : A → ℝ) {η : ℝ} (hη : 0 < η) (πref : PMF A) :
    klObjective r η πref (gibbsPolicy πref η r) =
      η⁻¹ * Real.log (gibbsPartition πref η r) := by
  have hsub : (gibbsPolicy πref η r).support ⊆ πref.support := by simp
  rw [klObjective_def, toReal_klDiv_pmf_eq_sum hsub]
  have hZ : 0 < gibbsPartition πref η r := gibbsPartition_pos πref η r
  have hterm : ∀ a : A,
      (gibbsPolicy πref η r a).toReal *
          Real.log ((gibbsPolicy πref η r a).toReal / (πref a).toReal) =
        (gibbsPolicy πref η r a).toReal * (η * r a - Real.log (gibbsPartition πref η r)) := by
    intro a
    by_cases hpa : πref a = 0
    · simp [hpa]
    · have hpa_pos : 0 < (πref a).toReal :=
        ENNReal.toReal_pos hpa (πref.apply_ne_top a)
      rw [toReal_gibbsPolicy_apply]
      have hdiv : (πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r /
          (πref a).toReal = Real.exp (η * r a) / gibbsPartition πref η r := by
        field_simp [hpa_pos.ne', hZ.ne']
      rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  have hsum1 : ∑ a : A, (gibbsPolicy πref η r a).toReal = 1 := sum_toReal_pmf _
  have hrew : ∑ a : A, (gibbsPolicy πref η r a).toReal * η * r a =
      η * ∑ a : A, (gibbsPolicy πref η r a).toReal * r a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrew, ← Finset.sum_mul, hsum1, one_mul]
  field_simp [hη.ne']
  ring

/-- KL suboptimality decomposition: for every policy $\pi$ with $\mathrm{supp}(\pi) \subseteq
\mathrm{supp}(\pi^{\mathrm{ref}})$ and $\eta > 0$,
$\mathrm{SubOpt}_r(\pi, \pi^*_r) = \eta^{-1} \mathrm{KL}(\pi \| \pi^*_r)$. -/
theorem subOptGap_eq_inv_eta_mul_klDiv (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    {πref π : PMF A} (hsub : π.support ⊆ πref.support) :
    subOptGap r η πref π =
      η⁻¹ * (klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure).toReal := by
  have hsub_star : π.support ⊆ (gibbsPolicy πref η r).support := by rwa [support_gibbsPolicy]
  rw [subOptGap_def, klObjective_gibbsPolicy r hη πref, klObjective_def,
    toReal_klDiv_pmf_eq_sum hsub, toReal_klDiv_pmf_eq_sum hsub_star]
  have hZ : 0 < gibbsPartition πref η r := gibbsPartition_pos πref η r
  have hsum1 : ∑ a : A, (π a).toReal = 1 := sum_toReal_pmf π
  have hterm : ∀ a : A,
      (π a).toReal * Real.log ((π a).toReal / (gibbsPolicy πref η r a).toReal) =
        (π a).toReal * Real.log ((π a).toReal / (πref a).toReal) -
          η * ((π a).toReal * r a) +
          (π a).toReal * Real.log (gibbsPartition πref η r) := by
    intro a
    by_cases hpa : π a = 0
    · simp [hpa]
    · have hpa_pos : 0 < (π a).toReal := ENNReal.toReal_pos hpa (π.apply_ne_top a)
      have href_ne : πref a ≠ 0 := hsub hpa
      have href_pos : 0 < (πref a).toReal := ENNReal.toReal_pos href_ne (πref.apply_ne_top a)
      rw [toReal_gibbsPolicy_apply]
      have hdiv : (π a).toReal /
          ((πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r) =
          ((π a).toReal / (πref a).toReal) * gibbsPartition πref η r / Real.exp (η * r a) := by
        field_simp [href_pos.ne', hZ.ne', (Real.exp_pos _).ne']
      rw [hdiv, Real.log_div (mul_pos (div_pos hpa_pos href_pos) hZ).ne' (Real.exp_pos _).ne',
        Real.log_mul (div_pos hpa_pos href_pos).ne' hZ.ne', Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hsum1, one_mul]
  field_simp [hη.ne']
  ring

/-- Unconditional extended-real KL suboptimality identity over all policies $\pi \in \Delta(A)$,
without any support assumption on $\pi$ or $\pi^{\mathrm{ref}}$. -/
theorem klObjectiveEReal_gibbsPolicy_sub_eq (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    (πref π : PMF A) :
    klObjectiveEReal r η πref (gibbsPolicy πref η r) - klObjectiveEReal r η πref π =
      ((ENNReal.ofReal η⁻¹ *
        klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure : ℝ≥0∞) : EReal) := by
  have hgibbs : klObjectiveEReal r η πref (gibbsPolicy πref η r) =
      (klObjective r η πref (gibbsPolicy πref η r) : EReal) :=
    klObjectiveEReal_eq_coe hη (by simp)
  by_cases hsub : π.support ⊆ πref.support
  · have hsub_star : π.support ⊆ (gibbsPolicy πref η r).support := by rwa [support_gibbsPolicy]
    have hfin : klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure ≠ ⊤ :=
      (klDiv_pmf_ne_top_iff π _).mpr hsub_star
    rw [hgibbs, klObjectiveEReal_eq_coe hη hsub, ← EReal.coe_sub, ← subOptGap_def,
      subOptGap_eq_inv_eta_mul_klDiv r hη hsub]
    have hmul_ne_top :
        ENNReal.ofReal η⁻¹ * klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    rw [← ENNReal.ofReal_toReal hmul_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hη.le), EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (inv_nonneg.mpr hη.le) ENNReal.toReal_nonneg)]
  · have hsub_star : ¬ (π.support ⊆ (gibbsPolicy πref η r).support) := by rwa [support_gibbsPolicy]
    have htop1 : klDiv π.toMeasure πref.toMeasure = ⊤ :=
      not_ne_iff.mp ((klDiv_pmf_ne_top_iff π πref).not.mpr hsub)
    have htop2 : klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure = ⊤ :=
      not_ne_iff.mp ((klDiv_pmf_ne_top_iff π _).not.mpr hsub_star)
    have hpos : ENNReal.ofReal η⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hη)).ne'
    rw [hgibbs, klObjectiveEReal_def, htop1, htop2, ENNReal.mul_top hpos]
    simp

/-- Global optimality of `gibbsPolicy` over all policies $\pi \in \Delta(A)$ in `EReal`. -/
theorem klObjectiveEReal_le_gibbsPolicy (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    (πref π : PMF A) :
    klObjectiveEReal r η πref π ≤ klObjectiveEReal r η πref (gibbsPolicy πref η r) := by
  by_cases hsub : π.support ⊆ πref.support
  · rw [klObjectiveEReal_eq_coe hη hsub, klObjectiveEReal_eq_coe hη (by simp), EReal.coe_le_coe_iff]
    have hgap := subOptGap_eq_inv_eta_mul_klDiv r hη hsub
    have hnn : 0 ≤ subOptGap r η πref π := by
      rw [hgap]
      exact mul_nonneg (inv_nonneg.mpr hη.le) ENNReal.toReal_nonneg
    rw [subOptGap_def] at hnn
    linarith
  · have htop : klDiv π.toMeasure πref.toMeasure = ⊤ :=
      not_ne_iff.mp ((klDiv_pmf_ne_top_iff π πref).not.mpr hsub)
    have hpos : ENNReal.ofReal η⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hη)).ne'
    rw [klObjectiveEReal_def, htop, ENNReal.mul_top hpos]
    simp

/-- Nonnegativity of $\mathrm{SubOpt}_r(\pi, \pi^*_r)$ for every $\pi$ with $\mathrm{supp}(\pi)
\subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$. -/
theorem subOptGap_nonneg (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    {πref π : PMF A} (hsub : π.support ⊆ πref.support) :
    0 ≤ subOptGap r η πref π := by
  rw [subOptGap_eq_inv_eta_mul_klDiv r hη hsub]
  exact mul_nonneg (inv_nonneg.mpr hη.le) ENNReal.toReal_nonneg

/-- Real-valued optimality $J_r(\pi) \le J_r(\pi^*_r)$ for every $\pi$ with $\mathrm{supp}(\pi)
\subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$. -/
theorem klObjective_le_gibbsPolicy (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    {πref π : PMF A} (hsub : π.support ⊆ πref.support) :
    klObjective r η πref π ≤ klObjective r η πref (gibbsPolicy πref η r) := by
  have h := subOptGap_nonneg r hη hsub
  rw [subOptGap_def] at h
  linarith

/-- Uniqueness of the Gibbs optimal policy: $\mathrm{SubOpt}_r(\pi, \pi^*_r) = 0$ (with
$\mathrm{supp}(\pi) \subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$) iff $\pi = \pi^*_r$. -/
theorem subOptGap_eq_zero_iff (r : A → ℝ) {η : ℝ} (hη : 0 < η)
    {πref π : PMF A} (hsub : π.support ⊆ πref.support) :
    subOptGap r η πref π = 0 ↔ π = gibbsPolicy πref η r := by
  have hsub_star : π.support ⊆ (gibbsPolicy πref η r).support := by rwa [support_gibbsPolicy]
  have hfin : klDiv π.toMeasure (gibbsPolicy πref η r).toMeasure ≠ ⊤ :=
    (klDiv_pmf_ne_top_iff π _).mpr hsub_star
  rw [subOptGap_eq_inv_eta_mul_klDiv r hη hsub, mul_eq_zero, inv_eq_zero]
  simp only [hη.ne', false_or, ENNReal.toReal_eq_zero_iff, hfin, or_false, klDiv_eq_zero_iff]
  constructor
  · intro hmeas
    ext a
    have h := congr_arg (fun μ : Measure A ↦ μ {a}) hmeas
    simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] using h
  · rintro rfl; rfl

/-! ### Optimistic Taylor expansion and bounded-reward suboptimality bounds -/

/-- Optimistic quadratic suboptimality bound: if $\hat{r}(a) \ge r(a)$ for all $a \in A$, then
for $\hat{\pi} = \mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, \hat{r})$ and $\pi^* =
\mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, r)$,
$J_r(\pi^*) - J_r(\hat{\pi}) \le \eta \mathbb{E}_{a \sim \hat{\pi}}[(\hat{r}(a) - r(a))^2]$. -/
theorem subOptGap_gibbsPolicy_le_of_optimistic {r rHat : A → ℝ} {η : ℝ} (hη : 0 < η)
    (πref : PMF A) (hopt : ∀ a : A, r a ≤ rHat a) :
    subOptGap r η πref (gibbsPolicy πref η rHat) ≤
      η * ∑ a : A, (gibbsPolicy πref η rHat a).toReal * (rHat a - r a) ^ 2 := by
  let πhat := gibbsPolicy πref η rHat
  let πstar := gibbsPolicy πref η r
  have hsub : πhat.support ⊆ πref.support := by simp [πhat]
  have hsub_star : πhat.support ⊆ πstar.support := by simp [πhat, πstar]
  rw [subOptGap_eq_inv_eta_mul_klDiv r hη hsub, toReal_klDiv_pmf_eq_sum hsub_star]
  have hZ : 0 < gibbsPartition πref η r := gibbsPartition_pos πref η r
  have hZhat : 0 < gibbsPartition πref η rHat := gibbsPartition_pos πref η rHat
  have hsum_pihat : ∑ a : A, (πhat a).toReal = 1 := sum_toReal_pmf πhat
  have hinv_ratio : ∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a))) =
      gibbsPartition πref η r / gibbsPartition πref η rHat := by
    have hcongr : ∀ a : A,
        (πhat a).toReal * Real.exp (-(η * (rHat a - r a))) =
          (πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η rHat := by
      intro a
      rw [toReal_gibbsPolicy_apply, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; congr 2; ring_nf
    simp_rw [hcongr, ← Finset.sum_div, ← gibbsPartition_def]
  have hpos_sum : 0 < ∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a))) := by
    rw [hinv_ratio]; exact div_pos hZ hZhat
  have hkl_id : ∑ a : A, (πhat a).toReal * Real.log ((πhat a).toReal / (πstar a).toReal) =
      η * (∑ a : A, (πhat a).toReal * (rHat a - r a)) +
        Real.log (∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a)))) := by
    have hterm : ∀ a : A,
        (πhat a).toReal * Real.log ((πhat a).toReal / (πstar a).toReal) =
          (πhat a).toReal * (η * (rHat a - r a)) +
            (πhat a).toReal * Real.log (gibbsPartition πref η r / gibbsPartition πref η rHat) := by
      intro a
      by_cases href : πref a = 0
      · simp [πhat, πstar, href]
      · have href_pos : 0 < (πref a).toReal := ENNReal.toReal_pos href (πref.apply_ne_top a)
        simp only [πhat, πstar, toReal_gibbsPolicy_apply]
        have hdiv :
            ((πref a).toReal * Real.exp (η * rHat a) / gibbsPartition πref η rHat) /
              ((πref a).toReal * Real.exp (η * r a) / gibbsPartition πref η r) =
              Real.exp (η * (rHat a - r a)) *
                (gibbsPartition πref η r / gibbsPartition πref η rHat) := by
          have hexp_sub : Real.exp (η * (rHat a - r a)) =
              Real.exp (η * rHat a) / Real.exp (η * r a) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [hexp_sub]; field_simp [href_pos.ne', hZ.ne', hZhat.ne', (Real.exp_pos _).ne']
        rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZ hZhat).ne', Real.log_exp]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pihat, one_mul, hinv_ratio]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hexp_bound :
      ∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a))) ≤
        1 - η * (∑ a : A, (πhat a).toReal * (rHat a - r a)) +
          (η ^ 2 / 2) * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 := by
    calc ∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a)))
        ≤ ∑ a : A, (πhat a).toReal *
            (1 - η * (rHat a - r a) + (η * (rHat a - r a)) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hle0 : -(η * (rHat a - r a)) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg hη.le (sub_nonneg.mpr (hopt a)))
          have hq := Real.exp_le_one_add_add_sq_div_two_of_nonpos hle0
          linarith [show (-(η * (rHat a - r a))) ^ 2 = (η * (rHat a - r a)) ^ 2 by ring]
      _ = 1 - η * (∑ a : A, (πhat a).toReal * (rHat a - r a)) +
            (η ^ 2 / 2) * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 := by
          have hlin : ∀ a : A,
              (πhat a).toReal * (1 - η * (rHat a - r a) + (η * (rHat a - r a)) ^ 2 / 2) =
                (πhat a).toReal - η * ((πhat a).toReal * (rHat a - r a)) +
                  (η ^ 2 / 2) * ((πhat a).toReal * (rHat a - r a) ^ 2) := fun a ↦ by ring
          simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum_pihat]
  have hlog_le : Real.log (∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a)))) ≤
      (∑ a : A, (πhat a).toReal * Real.exp (-(η * (rHat a - r a)))) - 1 :=
    Real.log_le_sub_one_of_pos hpos_sum
  have hkl_le : ∑ a : A, (πhat a).toReal * Real.log ((πhat a).toReal / (πstar a).toReal) ≤
      (η ^ 2 / 2) * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 := by linarith
  have hsq_nn : 0 ≤ ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  calc η⁻¹ * ∑ a : A, (πhat a).toReal * Real.log ((πhat a).toReal / (πstar a).toReal)
      ≤ η⁻¹ * ((η ^ 2 / 2) * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2) :=
        mul_le_mul_of_nonneg_left hkl_le (inv_nonneg.mpr hη.le)
    _ = (η / 2) * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 := by field_simp [hη.ne']
    _ ≤ η * ∑ a : A, (πhat a).toReal * (rHat a - r a) ^ 2 := by nlinarith

/-- First-order optimistic suboptimality bound (used in the low-regularization regime): if
$\hat{r}(a) \ge r(a)$ for all $a \in A$, then for
$\hat{\pi} = \mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, \hat{r})$,
$J_r(\pi^*) - J_r(\hat{\pi}) \le \mathbb{E}_{a \sim \hat{\pi}}[\hat{r}(a) - r(a)]$. -/
theorem subOptGap_gibbsPolicy_le_expected_diff_of_optimistic {r rHat : A → ℝ} {η : ℝ}
    (hη : 0 < η) (πref : PMF A) (hopt : ∀ a : A, r a ≤ rHat a) :
    subOptGap r η πref (gibbsPolicy πref η rHat) ≤
      ∑ a : A, (gibbsPolicy πref η rHat a).toReal * (rHat a - r a) := by
  let πstar := gibbsPolicy πref η r
  let πhat := gibbsPolicy πref η rHat
  have h1 : klObjective r η πref πstar ≤ klObjective rHat η πref πstar := by
    rw [klObjective_def, klObjective_def]
    have hle : ∑ a : A, (πstar a).toReal * r a ≤ ∑ a : A, (πstar a).toReal * rHat a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hopt a) ENNReal.toReal_nonneg
    linarith
  have h2 : klObjective rHat η πref πstar ≤ klObjective rHat η πref πhat :=
    klObjective_le_gibbsPolicy rHat hη (by simp [πstar])
  have h3 : klObjective rHat η πref πhat - klObjective r η πref πhat =
      ∑ a : A, (πhat a).toReal * (rHat a - r a) := by
    rw [klObjective_def, klObjective_def]
    have hlin : (∑ a : A, (πhat a).toReal * rHat a) - (∑ a : A, (πhat a).toReal * r a) =
        ∑ a : A, (πhat a).toReal * (rHat a - r a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  rw [subOptGap_def]
  linarith

/-- Sharp universal bounded-reward suboptimality bound: for any $r^*, r : A \to [0, 1]$ and
$\eta > 0$, $J_{r^*}(\pi^*) - J_{r^*}(\mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, r)) \le 2$. -/
theorem subOptGap_gibbsPolicy_le_two {rStar r : A → ℝ} {η : ℝ} (hη : 0 < η) (πref : PMF A)
    (hrStar : ∀ a : A, rStar a ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) :
    subOptGap rStar η πref (gibbsPolicy πref η r) ≤ 2 := by
  let πstar := gibbsPolicy πref η rStar
  let π := gibbsPolicy πref η r
  have hopt_r : klObjective r η πref πstar ≤ klObjective r η πref π :=
    klObjective_le_gibbsPolicy r hη (by simp [πstar])
  have hdiff : ∀ (p : PMF A) (u v : A → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, v a ∈ Set.Icc (0 : ℝ) 1) → klObjective u η πref p - klObjective v η πref p ≤ 1 := by
    intro p u v hu hv
    rw [klObjective_def, klObjective_def]
    have hle : ∑ a : A, (p a).toReal * (u a - v a) ≤ ∑ a : A, (p a).toReal * 1 :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by linarith [(hu a).2, (hv a).1])
        ENNReal.toReal_nonneg
    have h1 : ∑ a : A, (p a).toReal * 1 = 1 := by simp [sum_toReal_pmf]
    have h2 : (∑ a : A, (p a).toReal * u a) - (∑ a : A, (p a).toReal * v a) =
        ∑ a : A, (p a).toReal * (u a - v a) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have h1 := hdiff πstar rStar r hrStar hr
  have h2 := hdiff π r rStar hr hrStar
  rw [subOptGap_def]; linarith

/-- Optimistic bounded-reward suboptimality bound: if $r^*, r : A \to [0, 1]$ and $r^* \le r$, then
$J_{r^*}(\pi^*) - J_{r^*}(\mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, r)) \le 1$. -/
theorem subOptGap_gibbsPolicy_le_one_of_optimistic {rStar r : A → ℝ} {η : ℝ} (hη : 0 < η)
    (πref : PMF A) (hrStar : ∀ a : A, rStar a ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) (hopt : ∀ a : A, rStar a ≤ r a) :
    subOptGap rStar η πref (gibbsPolicy πref η r) ≤ 1 := by
  refine (subOptGap_gibbsPolicy_le_expected_diff_of_optimistic hη πref hopt).trans ?_
  calc ∑ a : A, (gibbsPolicy πref η r a).toReal * (r a - rStar a)
      ≤ ∑ a : A, (gibbsPolicy πref η r a).toReal * 1 :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by linarith [(hr a).2, (hrStar a).1])
          ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one]; exact sum_toReal_pmf _

/-- Reference-policy suboptimality bound: for any $r : A \to [0, 1]$ and $\eta > 0$,
$J_r(\pi^*_r) - J_r(\pi^{\mathrm{ref}}) \le 1$. -/
theorem subOptGap_self_ref_le_one {r : A → ℝ} {η : ℝ} (hη : 0 < η) (πref : PMF A)
    (hr : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) :
    subOptGap r η πref πref ≤ 1 := by
  rw [subOptGap_def, klObjective_gibbsPolicy r hη πref, klObjective_def, klDiv_self]
  simp only [ENNReal.toReal_zero, mul_zero, sub_zero]
  have hZ_le : gibbsPartition πref η r ≤ Real.exp η := by
    calc gibbsPartition πref η r
        ≤ ∑ a : A, (πref a).toReal * Real.exp η :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [(hr a).2])) ENNReal.toReal_nonneg
      _ = Real.exp η := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
  have hlog_le : Real.log (gibbsPartition πref η r) ≤ η :=
    (Real.log_le_log (gibbsPartition_pos πref η r) hZ_le).trans_eq (Real.log_exp η)
  have hnn : 0 ≤ ∑ a : A, (πref a).toReal * r a :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hr a).1
  have h1 : η⁻¹ * Real.log (gibbsPartition πref η r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hη.le)).trans_eq (inv_mul_cancel₀ hη.ne')
  linarith

/-- Sharp Hoeffding suboptimality bound for the reference policy: for any $r : A \to [0, 1]$ and
$\eta > 0$, $J_r(\pi^*_r) - J_r(\pi^{\mathrm{ref}}) \le \eta / 8$. -/
theorem subOptGap_self_ref_le_eta_div_eight {r : A → ℝ} {η : ℝ} (hη : 0 < η) (πref : PMF A)
    (hr : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) :
    subOptGap r η πref πref ≤ η / 8 := by
  have : IsProbabilityMeasure πref.toMeasure := PMF.toMeasure.isProbabilityMeasure πref
  have hsubG : HasSubgaussianMGF (fun a : A ↦ r a - πref.toMeasure[r])
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) πref.toMeasure :=
    hasSubgaussianMGF_of_mem_Icc
      (SimpleFunc.aemeasurable (SimpleFunc.ofFinite r)) (ae_of_all _ hr)
  have hmgf := hsubG.mgf_le η
  have hint_eq : πref.toMeasure[r] = ∑ a : A, (πref a).toReal * r a := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [measureReal_toMeasure_singleton, smul_eq_mul]
  let m : ℝ := ∑ a : A, (πref a).toReal * r a
  have hmgf_eq : mgf (fun a : A ↦ r a - πref.toMeasure[r]) πref.toMeasure η =
      gibbsPartition πref η r * Real.exp (-η * m) := by
    rw [mgf, integral_fintype (hsubG.integrable_exp_mul η), hint_eq]
    simp_rw [measureReal_toMeasure_singleton, smul_eq_mul, gibbsPartition_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hnorm : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * η ^ 2 / 2 = η ^ 2 / 8 := by
    push_cast; norm_num; ring
  rw [hmgf_eq, hnorm] at hmgf
  have hpart_le : gibbsPartition πref η r ≤ Real.exp (η * m + η ^ 2 / 8) := by
    calc gibbsPartition πref η r
        = gibbsPartition πref η r * Real.exp (-η * m) * Real.exp (η * m) := by
          rw [mul_assoc, ← Real.exp_add, show -η * m + η * m = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ Real.exp (η ^ 2 / 8) * Real.exp (η * m) :=
          mul_le_mul_of_nonneg_right hmgf (Real.exp_nonneg _)
      _ = Real.exp (η * m + η ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hlog : Real.log (gibbsPartition πref η r) ≤ η * m + η ^ 2 / 8 :=
    (Real.log_le_log (gibbsPartition_pos πref η r) hpart_le).trans_eq (Real.log_exp _)
  rw [subOptGap_def, klObjective_gibbsPolicy r hη πref, klObjective_def, klDiv_self]
  simp only [ENNReal.toReal_zero, mul_zero, sub_zero]
  have hdiv : η⁻¹ * Real.log (gibbsPartition πref η r) ≤ m + η / 8 :=
    (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hη.le)).trans_eq (by field_simp [hη.ne'])
  dsimp [m] at hdiv; linarith

end ObjectiveIdentities

/-! ### Counterexample to the unguarded bound $J(\pi^*) - J(\pi) \le 1$ -/

/-- Explicit two-arm counterexample showing that for $r^*, r : \mathrm{Fin}\,2 \to [0, 1]$,
$\eta = 4 > 0$, and non-uniform $\pi^{\mathrm{ref}} \in \Delta(\mathrm{Fin}\,2)$, the Gibbs policy
$\pi = \mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, r)$ satisfies
$J_{r^*}(\pi^*) - J_{r^*}(\pi) > 1$. -/
theorem exists_counterexample_subOptGap_gibbsPolicy_gt_one :
    ∃ (πref : PMF (Fin 2)) (η : ℝ) (rStar r : Fin 2 → ℝ),
      0 < η ∧ (∀ a, rStar a ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ a, r a ∈ Set.Icc (0 : ℝ) 1) ∧
        1 < subOptGap rStar η πref (gibbsPolicy πref η r) := by
  let D : ℝ := 1 + Real.exp 2
  have hD : 0 < D := by positivity
  let πref : PMF (Fin 2) := PMF.ofFintype
    (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (1 / D) else ENNReal.ofReal (Real.exp 2 / D))
    (by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self hD.ne',
        ENNReal.ofReal_one])
  let rStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨πref, 4, rStar, r, by norm_num, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [rStar]
  · intro i; fin_cases i <;> simp [r]
  · have href0 : (πref 0).toReal = 1 / D := by
      simp only [πref, PMF.ofFintype_apply, ↓reduceIte]
      exact ENNReal.toReal_ofReal (div_nonneg zero_le_one hD.le)
    have href1 : (πref 1).toReal = Real.exp 2 / D := by
      simp only [πref, PMF.ofFintype_apply, h10, ↓reduceIte]
      exact ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hD.le)
    have hZr : gibbsPartition πref 4 r = Real.exp 2 := by
      rw [gibbsPartition_def, Fin.sum_univ_two, href0, href1]
      simp only [r, ↓reduceIte, h10, mul_one, mul_zero, Real.exp_zero]
      have h : (1 / D) * Real.exp 4 + Real.exp 2 / D = Real.exp 2 * D / D := by
        dsimp [D]; rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; ring
      rw [h, mul_div_cancel_right₀ _ hD.ne']
    have hZstar : gibbsPartition πref 4 rStar = (1 + Real.exp 6) / D := by
      rw [gibbsPartition_def, Fin.sum_univ_two, href0, href1]
      simp only [rStar, ↓reduceIte, h10, mul_zero, Real.exp_zero, mul_one]
      rw [div_mul_eq_mul_div, ← Real.exp_add, show (2 : ℝ) + 4 = 6 by norm_num, add_div]
    have hpi0 : (gibbsPolicy πref 4 r 0).toReal = Real.exp 2 / D := by
      rw [toReal_gibbsPolicy_apply, href0, hZr]
      simp only [r, ↓reduceIte, mul_one]
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      field_simp [hD.ne', (Real.exp_pos 2).ne']
    have hpi1 : (gibbsPolicy πref 4 r 1).toReal = 1 / D := by
      rw [toReal_gibbsPolicy_apply, href1, hZr]
      simp only [r, h10, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      field_simp [hD.ne', (Real.exp_pos 2).ne']
    have hsub : (gibbsPolicy πref 4 r).support ⊆ πref.support := by simp
    have hkl : (klDiv (gibbsPolicy πref 4 r).toMeasure πref.toMeasure).toReal =
        ((Real.exp 2 - 1) / D) * 2 := by
      rw [toReal_klDiv_pmf_eq_sum hsub, Fin.sum_univ_two, hpi0, hpi1, href0, href1]
      have hdiv0 : Real.exp 2 / D / (1 / D) = Real.exp 2 := by field_simp [hD.ne']
      have hdiv1 : 1 / D / (Real.exp 2 / D) = Real.exp (-2) := by
        rw [Real.exp_neg]; field_simp [hD.ne', (Real.exp_pos 2).ne']
      rw [hdiv0, hdiv1, Real.log_exp, Real.log_exp]; ring
    rw [subOptGap_def, klObjective_gibbsPolicy rStar (by norm_num) πref, klObjective_def,
      Fin.sum_univ_two, hpi0, hpi1, hZstar, hkl]
    simp only [rStar, ↓reduceIte, h10, mul_zero, mul_one, zero_add]
    have heq : (41 / 32 : ℝ) ≤ Real.exp (1 / 4) := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4); linarith
    have heh : (1681 / 1024 : ℝ) ≤ Real.exp (1 / 2) := by
      have h : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have he1 : (2825761 / 1048576 : ℝ) ≤ Real.exp 1 := by
      have h : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have he2 : (72 / 10 : ℝ) ≤ Real.exp 2 := by
      have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hquot : Real.exp 3 < (1 + Real.exp 6) / D := by
      rw [lt_div_iff₀ hD]; dsimp [D]
      have he6 : Real.exp 6 = Real.exp 3 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
      have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos3 : 0 < Real.exp 3 := Real.exp_pos 3
      have hdiff : Real.exp 2 + 1 < Real.exp 3 := by nlinarith
      nlinarith
    have hlog_gt : 3 < Real.log ((1 + Real.exp 6) / D) :=
      (Real.log_exp 3).symm.trans_lt (Real.log_lt_log (Real.exp_pos 3) hquot)
    have hrem : 1 / D - 4⁻¹ * ((Real.exp 2 - 1) / D * 2) < -1 / 4 := by
      have hrew : 1 / D - 4⁻¹ * ((Real.exp 2 - 1) / D * 2) = (3 - Real.exp 2) / (2 * D) := by
        field_simp [hD.ne']; ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      change 3 - Real.exp 2 < -1 / 4 * (2 * (1 + Real.exp 2))
      linarith
    linarith

end Papers.arxiv_2603_02155

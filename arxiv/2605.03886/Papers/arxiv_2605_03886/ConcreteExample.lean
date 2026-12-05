module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Cha, Seongchan Lee, Antonin Schrab,
   Ilmun Kim, "More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo
   Permutation Tests", arXiv:2605.03886 (v1), https://arxiv.org/abs/2605.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03886.Nonmonotonicity
public import Papers.arxiv_2605_03886.Setup

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Concrete Two-Group Binary Experiment and Convergence to Exact Permutation Power

Formalizes Section 4 (`\label{sec: concrete example}`) and Appendix C (`\label{sec: convergence}`)
from Suman Cha, Seongchan Lee, Antonin Schrab, and Ilmun Kim,
*More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo Permutation Tests*
(`arXiv:2605.03886v1`).

## Main declarations

- `treatmentLabelings`, `origTreatmentGroup`, `treatedCount`, `treatedSuccessSum`,
  `treatedSuccessStat`, `twoGroupMeasure`, `ae_control_eq_zero`, `hasLaw_treatedSuccessSum`:
  two-group binary experiment model with $S \sim \mathrm{Binomial}(n, p_1)$.
- `twoGroupExceedanceReal`, `twoGroupExceedanceProb`, `card_treatmentLabelings_superset`,
  `card_treatmentLabelings_exceedance_eq`, `exactPValue_twoGroup_eq`,
  `strictAntiOn_twoGroupExceedanceReal`: closed-form exceedance probability
  $q(s) = \binom{2n - s}{n - s} / \binom{2n}{n}$ and strict antitonicity on $\{0, \dots, n\}$.
- `twoGroupCondPower`, `twoGroupUncondPower`, `uncondPower_twoGroup_eq_sum`,
  `nonDegenerateExceedance_twoGroup`: closed-form unconditional power
  (`eq:bernoulli_unconditional_power`) and Assumption 1 for $n \ge 1, p_1 > 0$.
- `twoGroupExactPower`, `case1_exact_reject_iff`, `case1_twoGroupExactPower_eq`,
  `case1_twoGroupExactPower_bounds`, `case1_twoGroupUncondPower_nineteen_lt_exact`,
  `case2_exact_reject_iff`, `case2_twoGroupExactPower_eq`, `case2_twoGroupExactPower_bounds`,
  `case2_twoGroupExactPower_lt_nineteen`, `exists_twoGroupExactPower_lt_uncondPower`: Case 1
  ($n = 15, \alpha = 0.05$) and Case 2 ($n = 25, \alpha = 0.05$) exact rejection thresholds,
  exact power bounds, and finite-$B$ ($B = 19$) exact-vs-Monte-Carlo power comparisons.
- `tendsto_binomial_real_criticalCount`, `tendsto_condPower_of_ne`,
  `tendsto_uncondPower_exactPower`, `tendsto_twoGroupUncondPower_exactPower`: convergence of
  Monte Carlo power to exact permutation test power as $B \to \infty$ (`sec: convergence`).
-/

@[expose] public section

namespace Papers.arxiv_2605_03886
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
/-- Discrete measurable space on `DomMulAct M`. -/
scoped instance instMeasurableSpaceDomMulAct {M : Type*} : MeasurableSpace (DomMulAct M) := ⊤
/-- Discrete measurable space structure on `DomMulAct M`. -/
scoped instance instDiscreteMeasurableSpaceDomMulAct {M : Type*} :
    DiscreteMeasurableSpace (DomMulAct M) := ⟨fun _ ↦ trivial⟩

/-! ### Section 4: Two-group binary experiment model -/
section TwoGroupModel
/-- Collection $\mathcal{I}_n = \{I \subseteq [2n] : |I| = n\}$ of size-$n$ treatment labelings. -/
def treatmentLabelings (n : ℕ) : Finset (Finset (Fin (2 * n))) := Finset.univ.powersetCard n
/-- Definitional equation for `treatmentLabelings`. -/
theorem treatmentLabelings_def (n : ℕ) : treatmentLabelings n = Finset.univ.powersetCard n := rfl
/-- Membership in `treatmentLabelings n` is equivalent to having cardinality $n$. -/
@[simp, grind =] theorem mem_treatmentLabelings_iff {n : ℕ} {I : Finset (Fin (2 * n))} :
    I ∈ treatmentLabelings n ↔ I.card = n := by simp [treatmentLabelings_def]
/-- The number of size-$n$ treatment labelings is $|\mathcal{I}_n| = \binom{2n}{n}$. -/
@[simp]
theorem card_treatmentLabelings (n : ℕ) : (treatmentLabelings n).card = (2 * n).choose n := by
  simp [treatmentLabelings_def]
/-- Original treatment group $I_0 = \{i \in \mathrm{Fin}(2n) : i < n\}$. -/
def origTreatmentGroup (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < n
/-- Definitional equation for `origTreatmentGroup`. -/
theorem origTreatmentGroup_def (n : ℕ) :
    origTreatmentGroup n = Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < n := rfl
/-- Membership characterization for `origTreatmentGroup n`. -/
@[simp, grind =] theorem mem_origTreatmentGroup_iff {n : ℕ} {i : Fin (2 * n)} :
    i ∈ origTreatmentGroup n ↔ i.1 < n := by simp [origTreatmentGroup_def]
/-- The original treatment group $I_0$ has cardinality $n$. -/
@[simp] theorem card_origTreatmentGroup (n : ℕ) : (origTreatmentGroup n).card = n := by
  trans (Finset.univ : Finset (Fin n)).card
  · symm
    refine Finset.card_bij (fun (i : Fin n) _ ↦ (⟨i.1, by omega⟩ : Fin (2 * n)))
      (fun i _ ↦ by simp) (fun i _ j _ h ↦ Fin.ext (Fin.mk.inj_iff.1 h))
      (fun j hj ↦ ⟨⟨j.1, mem_origTreatmentGroup_iff.1 hj⟩, Finset.mem_univ _, rfl⟩)
  · simp
/-- The original treatment group $I_0$ belongs to $\mathcal{I}_n$. -/
theorem origTreatmentGroup_mem_treatmentLabelings (n : ℕ) :
    origTreatmentGroup n ∈ treatmentLabelings n := by
  rw [mem_treatmentLabelings_iff, card_origTreatmentGroup]
/-- Treated success count $T_I(Z) = \sum_{i \in I} Z_i$ assigned to labeling $I \subseteq [2n]$. -/
def treatedCount {n : ℕ} (I : Finset (Fin (2 * n))) (Z : Fin (2 * n) → ℕ) : ℝ :=
  ∑ i ∈ I, (Z i : ℝ)
/-- Definitional equation for `treatedCount`. -/
theorem treatedCount_def {n : ℕ} (I : Finset (Fin (2 * n))) (Z : Fin (2 * n) → ℕ) :
    treatedCount I Z = ∑ i ∈ I, (Z i : ℝ) := rfl
/-- Natural-valued observed number of treated successes $S(Z) = \sum_{i \in I_0} Z_i$. -/
def treatedSuccessSum (n : ℕ) (Z : Fin (2 * n) → ℕ) : ℕ := ∑ i ∈ origTreatmentGroup n, Z i
/-- Definitional equation for `treatedSuccessSum`. -/
theorem treatedSuccessSum_def (n : ℕ) (Z : Fin (2 * n) → ℕ) :
    treatedSuccessSum n Z = ∑ i ∈ origTreatmentGroup n, Z i := rfl
/-- Real-valued test statistic $T(Z) = T_{I_0}(Z) = \sum_{i \in I_0} Z_i$ on the pooled sample. -/
def treatedSuccessStat (n : ℕ) (Z : Fin (2 * n) → ℕ) : ℝ := treatedCount (origTreatmentGroup n) Z
/-- Definitional equation for `treatedSuccessStat`. -/
theorem treatedSuccessStat_def (n : ℕ) (Z : Fin (2 * n) → ℕ) :
    treatedSuccessStat n Z = treatedCount (origTreatmentGroup n) Z := rfl
/-- The real-valued test statistic $T(Z)$ is the real cast of the natural sum $S(Z)$. -/
theorem treatedSuccessStat_eq_cast_sum (n : ℕ) (Z : Fin (2 * n) → ℕ) :
    treatedSuccessStat n Z = (treatedSuccessSum n Z : ℝ) := by
  simp [treatedSuccessStat_def, treatedCount_def, treatedSuccessSum_def]
/-- Measurability of `treatedSuccessSum n`. -/
theorem measurable_treatedSuccessSum (n : ℕ) : Measurable (treatedSuccessSum n) :=
  Finset.measurable_sum (origTreatmentGroup n) fun i _ ↦ measurable_pi_apply i
/-- Measurability of `treatedSuccessStat n`. -/
theorem measurable_treatedSuccessStat (n : ℕ) : Measurable (treatedSuccessStat n) := by
  rw [show treatedSuccessStat n = fun Z ↦ (treatedSuccessSum n Z : ℝ) by
    ext Z; exact treatedSuccessStat_eq_cast_sum n Z]
  exact (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_treatedSuccessSum n)
/-- Permuting the pooled sample $Z$ by $g \in \mathrm{DomMulAct}(\mathrm{Perm}(\mathrm{Fin}(2n)))$
transforms $T_{I_0}(g \cdot Z)$ into $T_{\sigma(I_0)}(Z)$. -/
theorem treatedSuccessStat_smul (n : ℕ) (g : DomMulAct (Equiv.Perm (Fin (2 * n))))
    (Z : Fin (2 * n) → ℕ) : treatedSuccessStat n (g • Z) =
      treatedCount ((origTreatmentGroup n).map (DomMulAct.mk.symm g).toEmbedding) Z := by
  rw [treatedSuccessStat_def, treatedCount_def, treatedCount_def, Finset.sum_map]; rfl
/-- Alternative data-generating distribution on $\{0, 1\}^{2n}$ with treated coordinates i.i.d.
$\mathrm{Bernoulli}(p_1)$ and control coordinates i.i.d. $\mathrm{Bernoulli}(0)$. -/
noncomputable def twoGroupMeasure (n : ℕ) (p₁ : unitInterval) : Measure (Fin (2 * n) → ℕ) :=
  Measure.pi fun i : Fin (2 * n) ↦ if i.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)
/-- Definitional equation for `twoGroupMeasure`. -/
theorem twoGroupMeasure_def (n : ℕ) (p₁ : unitInterval) :
    twoGroupMeasure n p₁ = Measure.pi fun i : Fin (2 * n) ↦
      if i.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0) := rfl
instance instIsProbabilityMeasureTwoGroupMeasure (n : ℕ) (p₁ : unitInterval) :
    IsProbabilityMeasure (twoGroupMeasure n p₁) := by
  have : ∀ i : Fin (2 * n), IsProbabilityMeasure
      (if i.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)) := fun i ↦ by
    split_ifs <;> infer_instance
  rw [twoGroupMeasure_def]; infer_instance
/-- Marginal law of coordinate $Z_i$ under `twoGroupMeasure n p₁`. -/
theorem hasLaw_eval_twoGroupMeasure (n : ℕ) (p₁ : unitInterval) (i : Fin (2 * n)) :
    HasLaw (fun Z : Fin (2 * n) → ℕ ↦ Z i)
      (if i.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)) (twoGroupMeasure n p₁) := by
  have : ∀ j : Fin (2 * n), IsProbabilityMeasure
      (if j.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)) := fun j ↦ by
    split_ifs <;> infer_instance
  exact (measurePreserving_eval
    (fun j : Fin (2 * n) ↦ if j.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)) i).hasLaw
/-- Under `twoGroupMeasure n p₁`, all coordinates take binary values in $\{0, 1\}$ almost surely. -/
theorem ae_binary_of_twoGroupMeasure (n : ℕ) (p₁ : unitInterval) :
    ∀ᵐ Z ∂twoGroupMeasure n p₁, ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1 := by
  rw [ae_all_iff]; intro i
  have hber : ∀ p : unitInterval, ∀ᵐ k : ℕ ∂Ber((1 : ℕ), 0, p), k = 0 ∨ k = 1 := fun p ↦ by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete (by simp) (by simp)
  rw [(hasLaw_eval_twoGroupMeasure n p₁ i).ae_iff
    (p := fun k : ℕ ↦ k = 0 ∨ k = 1) Measurable.of_discrete]
  split_ifs <;> exact hber _
/-- Under `twoGroupMeasure n p₁`, the control coordinates ($i \ge n$) vanish almost surely. -/
theorem ae_control_eq_zero (n : ℕ) (p₁ : unitInterval) :
    ∀ᵐ Z ∂twoGroupMeasure n p₁, ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0 := by
  rw [ae_all_iff]; intro i
  by_cases hi : n ≤ i.1
  · have hlaw := hasLaw_eval_twoGroupMeasure n p₁ i
    rw [ite_eq_right (not_lt.2 hi), bernoulliMeasure_zero] at hlaw
    have hae := (hlaw.ae_iff (p := fun k : ℕ ↦ k = 0) Measurable.of_discrete).2
      (by rw [ae_dirac_iff MeasurableSet.of_discrete])
    filter_upwards [hae] with Z hZ _ using hZ
  · exact Eventually.of_forall fun _ hle ↦ (hi hle).elim
/-- Under `twoGroupMeasure n p₁`, the observed number of treated successes $S(Z) = \sum_{i \in I_0}
Z_i$ has distribution $\mathrm{Binomial}(n, p_1)$. -/
theorem hasLaw_treatedSuccessSum (n : ℕ) (p₁ : unitInterval) :
    HasLaw (treatedSuccessSum n) Bin(n, p₁) (twoGroupMeasure n p₁) := by
  let μ : Fin (2 * n) → Measure ℕ := fun i ↦
    if i.1 < n then Ber((1 : ℕ), 0, p₁) else Ber((1 : ℕ), 0, 0)
  have : ∀ i : Fin (2 * n), IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp [μ]; split_ifs <;> infer_instance
  have hindep : iIndepFun (fun (i : origTreatmentGroup n) (Z : Fin (2 * n) → ℕ) ↦ Z i.1)
      (twoGroupMeasure n p₁) :=
    (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).precomp Subtype.val_injective
  have hcoord : ∀ i : origTreatmentGroup n,
      HasLaw (fun Z : Fin (2 * n) → ℕ ↦ Z i.1) Ber((1 : ℕ), 0, p₁) (twoGroupMeasure n p₁) :=
    fun i ↦ by simpa [mem_origTreatmentGroup_iff.1 i.2] using hasLaw_eval_twoGroupMeasure n p₁ i.1
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord
  rw [Fintype.card_coe, card_origTreatmentGroup] at hsum
  refine hsum.congr (Eventually.of_forall fun Z ↦ ?_)
  rw [treatedSuccessSum_def, ← Finset.sum_coe_sort (origTreatmentGroup n)]
end TwoGroupModel

/-! ### Conditional exceedance probability $q(s) = \binom{2n - s}{n - s} / \binom{2n}{n}$ -/
section ConditionalExceedance
/-- Closed-form conditional exceedance probability $q(s) = \binom{2n - s}{n - s} / \binom{2n}{n}$
given $S = s$ treated successes. -/
noncomputable def twoGroupExceedanceReal (n s : ℕ) : ℝ :=
  (((2 * n - s).choose (n - s) : ℕ) : ℝ) / (((2 * n).choose n : ℕ) : ℝ)
/-- Definitional equation for `twoGroupExceedanceReal`. -/
theorem twoGroupExceedanceReal_def (n s : ℕ) : twoGroupExceedanceReal n s =
      (((2 * n - s).choose (n - s) : ℕ) : ℝ) / (((2 * n).choose n : ℕ) : ℝ) := rfl
/-- Step recurrence $q(s + 1) = q(s) \cdot \frac{n - s}{2n - s}$ for $s < n$. -/
theorem twoGroupExceedanceReal_succ {n s : ℕ} (hs : s < n) : twoGroupExceedanceReal n (s + 1) =
      twoGroupExceedanceReal n s * (((n - s : ℕ) : ℝ) / ((2 * n - s : ℕ) : ℝ)) := by
  have hstep := Nat.add_one_mul_choose_eq (2 * n - (s + 1)) (n - (s + 1))
  rw [show 2 * n - (s + 1) + 1 = 2 * n - s by omega, show n - (s + 1) + 1 = n - s by omega] at hstep
  have hstepR : ((2 * n - s : ℕ) : ℝ) * (((2 * n - (s + 1)).choose (n - (s + 1)) : ℕ) : ℝ) =
      (((2 * n - s).choose (n - s) : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) := by exact_mod_cast hstep
  have hden : ((2 * n - s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * n - s ≠ 0 by omega)
  rw [twoGroupExceedanceReal_def, twoGroupExceedanceReal_def, div_mul_div_comm,
    ← mul_div_mul_left (((2 * n - (s + 1)).choose (n - (s + 1)) : ℕ) : ℝ) _ hden, hstepR,
    mul_comm ((2 * n - s : ℕ) : ℝ)]
/-- At $s = 0$ treated successes, $q(0) = 1$. -/
@[simp] theorem twoGroupExceedanceReal_zero (n : ℕ) : twoGroupExceedanceReal n 0 = 1 := by
  have hpos : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  rw [twoGroupExceedanceReal_def, Nat.sub_zero, Nat.sub_zero, div_self hpos.ne']
/-- Nonnegativity of `twoGroupExceedanceReal n s`. -/
theorem twoGroupExceedanceReal_nonneg (n s : ℕ) : 0 ≤ twoGroupExceedanceReal n s := by
  rw [twoGroupExceedanceReal_def]; positivity
/-- For $s \le n$, `twoGroupExceedanceReal n s` is strictly positive. -/
theorem twoGroupExceedanceReal_pos {n s : ℕ} (hs : s ≤ n) : 0 < twoGroupExceedanceReal n s := by
  rw [twoGroupExceedanceReal_def]
  exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : n - s ≤ 2 * n - s))
    (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n))
/-- On $\{0, \dots, n\}$, $q(s)$ is strictly decreasing in $s$: $q(s + 1) < q(s)$ for $s < n$. -/
theorem twoGroupExceedanceReal_succ_lt {n s : ℕ} (hs : s < n) :
    twoGroupExceedanceReal n (s + 1) < twoGroupExceedanceReal n s := by
  have hdiv : (((n - s : ℕ) : ℝ) / ((2 * n - s : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by exact_mod_cast (show 0 < 2 * n - s by omega))]
    exact_mod_cast (show n - s < 2 * n - s by omega)
  rw [twoGroupExceedanceReal_succ hs]
  exact mul_lt_of_lt_one_right (twoGroupExceedanceReal_pos hs.le) hdiv
/-- Strict antitonicity of $s \mapsto q(s)$ on $\{0, \dots, n\}$. -/
theorem strictAntiOn_twoGroupExceedanceReal (n : ℕ) :
    StrictAntiOn (twoGroupExceedanceReal n) (Set.Iic n) := by
  intro a ha b hb hab; simp only [Set.mem_Iic] at ha hb
  obtain ⟨k, hk, rfl⟩ := Nat.exists_eq_add_of_lt hab; clear ha
  induction k with
  | zero => simpa using twoGroupExceedanceReal_succ_lt (by omega : a < n)
  | succ k ih =>
    exact (twoGroupExceedanceReal_succ_lt (by omega : a + k + 1 < n)).trans
      (ih (by omega) (by omega))
/-- For $1 \le s \le n$, the conditional exceedance probability satisfies $q(s) < 1$. -/
theorem twoGroupExceedanceReal_lt_one {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    twoGroupExceedanceReal n s < 1 := by
  rw [← twoGroupExceedanceReal_zero n]
  exact strictAntiOn_twoGroupExceedanceReal n (by simp) hsn hs1
/-- Upper bound `twoGroupExceedanceReal n s ≤ 1` for all $n, s \in \mathbb{N}$. -/
theorem twoGroupExceedanceReal_le_one (n s : ℕ) : twoGroupExceedanceReal n s ≤ 1 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · rcases le_or_gt s n with hsn | hgt
    · exact (twoGroupExceedanceReal_lt_one (Nat.one_le_iff_ne_zero.2 hs0) hsn).le
    · rw [twoGroupExceedanceReal_def, Nat.sub_eq_zero_of_le hgt.le, Nat.choose_zero_right,
        Nat.cast_one]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n))
        (by positivity)
/-- Closed-form conditional exceedance probability $q(s) \in [0, 1]$ bundled in `unitInterval`. -/
noncomputable def twoGroupExceedanceProb (n s : ℕ) : unitInterval :=
  ⟨twoGroupExceedanceReal n s, twoGroupExceedanceReal_nonneg n s, twoGroupExceedanceReal_le_one n s⟩
/-- Coercion of `twoGroupExceedanceProb n s` to `ℝ` is `twoGroupExceedanceReal n s`. -/
@[simp, grind =] theorem coe_twoGroupExceedanceProb (n s : ℕ) :
    ((twoGroupExceedanceProb n s : unitInterval) : ℝ) = twoGroupExceedanceReal n s := rfl
/-- Number of treatment labelings $I \in \mathcal{I}_n$ containing a fixed subset $A \subseteq [2n]$
of size $|A| \le n$: $|\{I \in \mathcal{I}_n : A \subseteq I\}| = \binom{2n - |A|}{n - |A|}$. -/
theorem card_treatmentLabelings_superset {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card ≤ n) :
    ((treatmentLabelings n).filter fun I ↦ A ⊆ I).card = (2 * n - A.card).choose (n - A.card) := by
  have hcompl : (Finset.univ \ A).card = 2 * n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  rw [← hcompl, ← Finset.card_powersetCard (n - A.card) (Finset.univ \ A)]
  refine Finset.card_bij (fun I _ ↦ I \ A) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ h ↦ ?_)
    (fun J hJ ↦ ?_)
  · simp only [Finset.mem_filter, mem_treatmentLabelings_iff] at hI
    rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset hI.2, hI.1]
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ I) Subset.rfl, rfl⟩
  · simp only [Finset.mem_filter] at hI₁ hI₂
    rw [← Finset.union_sdiff_of_subset hI₁.2, ← Finset.union_sdiff_of_subset hI₂.2, h]
  · rw [Finset.mem_powersetCard] at hJ
    have hdisj : Disjoint A J := Disjoint.mono_right hJ.1 disjoint_sdiff_self_right
    refine ⟨A ∪ J, ?_, Finset.union_sdiff_cancel_left hdisj⟩
    simp only [Finset.mem_filter, mem_treatmentLabelings_iff]
    rw [Finset.card_union_of_disjoint hdisj, hJ.2, Nat.add_sub_of_le hA]
    exact ⟨rfl, Finset.subset_union_left⟩
private lemma exists_perm_map_origTreatmentGroup {n : ℕ} {I : Finset (Fin (2 * n))}
    (hI : I ∈ treatmentLabelings n) :
    ∃ τ : Equiv.Perm (Fin (2 * n)), (origTreatmentGroup n).map τ.toEmbedding = I := by
  have h1 : Fintype.card (origTreatmentGroup n) = Fintype.card I := by
    rw [Fintype.card_coe, Fintype.card_coe, card_origTreatmentGroup,
      mem_treatmentLabelings_iff.1 hI]
  let e1 : origTreatmentGroup n ≃ I := Fintype.equivOfCardEq h1
  let e2 : {x : Fin (2 * n) // x ∉ origTreatmentGroup n} ≃ {x : Fin (2 * n) // x ∉ I} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1])
  refine ⟨(Equiv.sumCompl (· ∈ origTreatmentGroup n)).symm.trans
    ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ I))),
    Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [mem_treatmentLabelings_iff.1 hI])⟩
  rcases Finset.mem_map.1 hx with ⟨a, ha, rfl⟩
  change (Equiv.sumCompl (· ∈ I) ((e1.sumCongr e2) ((Equiv.sumCompl (· ∈ origTreatmentGroup n)).symm
      (Equiv.sumCompl (· ∈ origTreatmentGroup n) (Sum.inl ⟨a, ha⟩))))) ∈ I
  rw [Equiv.symm_apply_apply]; exact (e1 ⟨a, ha⟩).2
private lemma card_perm_map_origTreatmentGroup_eq {n : ℕ} {I : Finset (Fin (2 * n))}
    (hI : I ∈ treatmentLabelings n) : (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
      (origTreatmentGroup n).map σ.toEmbedding = I).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
      (origTreatmentGroup n).map σ.toEmbedding = origTreatmentGroup n).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_origTreatmentGroup hI
  have hmap_mul : ∀ (α β : Equiv.Perm (Fin (2 * n))) (S : Finset (Fin (2 * n))),
      S.map (α * β).toEmbedding = (S.map β.toEmbedding).map α.toEmbedding := fun α β S ↦ by
    rw [Finset.map_map]; rfl
  symm; refine Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun ρ hρ ↦ ⟨τ⁻¹ * ρ, ?_, mul_inv_cancel_left τ ρ⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rw [hmap_mul, hσ, hτ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [hmap_mul, hρ, ← hτ, ← hmap_mul, inv_mul_cancel]; ext x; simp [Equiv.Perm.one_def]
private lemma card_perm_filter_origTreatmentGroup {n : ℕ}
    (P : Finset (Fin (2 * n)) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
      P ((origTreatmentGroup n).map σ.toEmbedding)).card = ((treatmentLabelings n).filter P).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
        (origTreatmentGroup n).map σ.toEmbedding = origTreatmentGroup n).card := by
  let f : Equiv.Perm (Fin (2 * n)) → Finset (Fin (2 * n)) :=
    fun σ ↦ (origTreatmentGroup n).map σ.toEmbedding
  trans ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ P (f σ)), 1
  · exact Finset.card_eq_sum_ones _
  · rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (treatmentLabelings n).filter P)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact ⟨by simp [f], hσ⟩)]
    have hcongr : ∀ I ∈ (treatmentLabelings n).filter P,
        (∑ x ∈ (Finset.univ.filter fun σ ↦ P (f σ)).filter (fun σ ↦ f σ = I), 1) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
            f σ = origTreatmentGroup n).card := by
      intro I hI; simp only [Finset.mem_filter] at hI
      have hfilt : ((Finset.univ.filter fun σ ↦ P (f σ)).filter fun σ ↦ f σ = I) =
          Finset.univ.filter (fun σ ↦ f σ = I) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hEq ↦ hEq.symm ▸ hI.2
      rw [hfilt, ← Finset.card_eq_sum_ones]; exact card_perm_map_origTreatmentGroup_eq hI.1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
private lemma sum_eq_card_inter_filter_one {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1) (J : Finset (Fin (2 * n))) :
    ∑ i ∈ J, Z i = (J ∩ Finset.univ.filter (fun i : Fin (2 * n) ↦ Z i = 1)).card := by
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i ↦ Z i = 1) Z,
    Finset.sum_eq_zero (fun i hi ↦ (hbin i).resolve_right (Finset.mem_filter.1 hi).2), add_zero,
    show J.filter (fun i ↦ Z i = 1) = J ∩ Finset.univ.filter (fun i ↦ Z i = 1) by ext i; simp,
    Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2
private lemma treatedSuccessStat_le_smul_iff {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1) (hctrl : ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0)
    (g : DomMulAct (Equiv.Perm (Fin (2 * n)))) :
    treatedSuccessStat n Z ≤ treatedSuccessStat n (g • Z) ↔
      (Finset.univ.filter fun i : Fin (2 * n) ↦ Z i = 1) ⊆
        (origTreatmentGroup n).map (DomMulAct.mk.symm g).toEmbedding := by
  let A : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ Z i = 1
  let I : Finset (Fin (2 * n)) := (origTreatmentGroup n).map (DomMulAct.mk.symm g).toEmbedding
  have hA_sub : A ⊆ origTreatmentGroup n := fun i hi ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_origTreatmentGroup_iff]; by_contra hge; have := hctrl i (not_lt.1 hge); omega
  have hsum_eq : ∀ J : Finset (Fin (2 * n)), treatedCount J Z = ((J ∩ A).card : ℝ) := fun J ↦ by
    rw [treatedCount_def, ← Nat.cast_sum, sum_eq_card_inter_filter_one hbin]
  rw [treatedSuccessStat_smul, treatedSuccessStat_def, hsum_eq (origTreatmentGroup n),
    hsum_eq I, Finset.inter_eq_right.2 hA_sub, Nat.cast_le]
  change A.card ≤ (I ∩ A).card ↔ A ⊆ I; exact ⟨fun hle ↦ by
      have heq : I ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
      rw [← heq]; exact Finset.inter_subset_left, fun hsub ↦ by rw [Finset.inter_eq_right.2 hsub]⟩
/-- For any binary pooled outcome vector $Z \in \{0, 1\}^{2n}$ with zero control outcomes ($Z_i = 0$
for $i \ge n$), the exact permutation $p$-value under
$\mathrm{DomMulAct}(\mathrm{Perm}(\mathrm{Fin}(2n)))$ equals the closed-form exceedance probability
$q(S(Z)) = \binom{2n - S(Z)}{n - S(Z)} / \binom{2n}{n}$. -/
theorem exactPValue_twoGroup_eq {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1) (hctrl : ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0) :
    exactPValue (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) Z =
      twoGroupExceedanceReal n (treatedSuccessSum n Z) := by
  classical
  let A : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ Z i = 1
  have hA_sub : A ⊆ origTreatmentGroup n := fun i hi ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_origTreatmentGroup_iff]; by_contra hge; have := hctrl i (not_lt.1 hge); omega
  have hA_card : A.card = treatedSuccessSum n Z := by
    rw [treatedSuccessSum_def, sum_eq_card_inter_filter_one hbin, Finset.inter_eq_right.2 hA_sub]
  have hA_le : A.card ≤ n := (Finset.card_le_card hA_sub).trans (card_origTreatmentGroup n).le
  let K : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
    (origTreatmentGroup n).map σ.toEmbedding = origTreatmentGroup n).card
  have hK_pos : 0 < K := Finset.card_pos.2 ⟨Equiv.refl _, by simp⟩
  have hnum_dom : (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (2 * n))) ↦
        treatedSuccessStat n Z ≤ treatedSuccessStat n (g • Z)).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
        A ⊆ (origTreatmentGroup n).map σ.toEmbedding).card := by
    refine Finset.card_bij (fun g _ ↦ DomMulAct.mk.symm g)
      (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ DomMulAct.mk.symm.injective h)
      (fun σ hσ ↦ ⟨DomMulAct.mk σ, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (treatedSuccessStat_le_smul_iff hbin hctrl g).1 hg
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact (treatedSuccessStat_le_smul_iff hbin hctrl (DomMulAct.mk σ)).2 (by simpa using hσ)
  have hden_fib :
      Fintype.card (DomMulAct (Equiv.Perm (Fin (2 * n)))) = (treatmentLabelings n).card * K := by
    rw [← Fintype.card_of_bijective DomMulAct.mk.bijective, ← Finset.card_univ]
    simpa [K] using card_perm_filter_origTreatmentGroup (n := n) (fun _ ↦ True)
  rw [exactPValue_def, ProbabilityTheory.randomizationPValue_def,
    ProbabilityTheory.orbitGeCount_def, hnum_dom,
    card_perm_filter_origTreatmentGroup (fun I ↦ A ⊆ I), hden_fib,
    card_treatmentLabelings_superset A hA_le, card_treatmentLabelings, hA_card,
    Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast hK_pos.ne'), twoGroupExceedanceReal_def]
/-- Equality of `exceedanceProb` and `twoGroupExceedanceProb` on binary pooled vectors with zero
control outcomes. -/
theorem exceedanceProb_twoGroup_eq {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1) (hctrl : ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0) :
    exceedanceProb (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) Z =
      twoGroupExceedanceProb n (treatedSuccessSum n Z) := by
  ext; exact exactPValue_twoGroup_eq hbin hctrl
/-- Direct uniform-labeling exceedance identity (Section 4): for any binary pooled outcome vector
$Z \in \{0, 1\}^{2n}$ with zero control outcomes, a labeling $I \in \mathcal{I}_n$ satisfies
$T_I(Z) \ge T_{I_0}(Z)$ if and only if $T_I(Z) = S(Z)$, and the proportion of such labelings in
$\mathcal{I}_n$ equals $q(S(Z)) = \binom{2n - S(Z)}{n - S(Z)} / \binom{2n}{n}$. -/
theorem card_treatmentLabelings_exceedance_eq {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1) (hctrl : ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0) :
    ((treatmentLabelings n).filter fun I ↦ treatedSuccessStat n Z ≤ treatedCount I Z).card =
      ((treatmentLabelings n).filter fun I ↦
        treatedCount I Z = (treatedSuccessSum n Z : ℝ)).card ∧
    (((treatmentLabelings n).filter fun I ↦ treatedSuccessStat n Z ≤ treatedCount I Z).card : ℝ) /
      ((treatmentLabelings n).card : ℝ) = twoGroupExceedanceReal n (treatedSuccessSum n Z) := by
  let A : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ Z i = 1
  have hA_sub : A ⊆ origTreatmentGroup n := fun i hi ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_origTreatmentGroup_iff]; by_contra hge; have := hctrl i (not_lt.1 hge); omega
  have hA_card : A.card = treatedSuccessSum n Z := by
    rw [treatedSuccessSum_def, sum_eq_card_inter_filter_one hbin, Finset.inter_eq_right.2 hA_sub]
  have hA_le : A.card ≤ n := (Finset.card_le_card hA_sub).trans (card_origTreatmentGroup n).le
  have hsum_eq : ∀ J : Finset (Fin (2 * n)), treatedCount J Z = ((J ∩ A).card : ℝ) := fun J ↦ by
    rw [treatedCount_def, ← Nat.cast_sum, sum_eq_card_inter_filter_one hbin]
  have hstat : treatedSuccessStat n Z = (treatedSuccessSum n Z : ℝ) := by
    rw [treatedSuccessStat_def, hsum_eq, Finset.inter_eq_right.2 hA_sub, hA_card]
  have hle_sum : ∀ I : Finset (Fin (2 * n)), treatedCount I Z ≤ (treatedSuccessSum n Z : ℝ) := by
    intro I; rw [hsum_eq, ← hA_card, Nat.cast_le]
    exact Finset.card_le_card Finset.inter_subset_right
  have hiff_eq : ∀ I : Finset (Fin (2 * n)),
      treatedSuccessStat n Z ≤ treatedCount I Z ↔ treatedCount I Z = (treatedSuccessSum n Z : ℝ) :=
    fun I ↦ by rw [hstat]; exact ⟨fun h ↦ le_antisymm (hle_sum I) h, fun h ↦ h.ge⟩
  have hiff_sub : ∀ I : Finset (Fin (2 * n)),
      treatedSuccessStat n Z ≤ treatedCount I Z ↔ A ⊆ I := fun I ↦ by
    rw [hstat, hsum_eq, ← hA_card, Nat.cast_le]
    exact ⟨fun hle ↦ by
      have heq : I ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
      rw [← heq]; exact Finset.inter_subset_left,
      fun hsub ↦ by rw [Finset.inter_eq_right.2 hsub]⟩
  refine ⟨?_, ?_⟩
  · congr 1; ext I; simp [hiff_eq I]
  · have hfilt : ((treatmentLabelings n).filter fun I ↦ treatedSuccessStat n Z ≤ treatedCount I Z) =
        ((treatmentLabelings n).filter fun I ↦ A ⊆ I) := by
      ext I; simp [hiff_sub I]
    rw [hfilt, card_treatmentLabelings_superset A hA_le, card_treatmentLabelings, hA_card,
      twoGroupExceedanceReal_def]
end ConditionalExceedance

/-! ### Closed-form unconditional power expression (`\label{eq:bernoulli_unconditional_power}`) -/
section ClosedFormPower
/-- Conditional rejection probability given $S = s$ treated successes: $\phi_B(s) =
\mathbb{P}(\mathrm{Binomial}(B, q(s)) \le k_B) = F_{B, q(s)}(k_B)$. -/
noncomputable def twoGroupCondPower (n : ℕ) (α : ℝ) (B s : ℕ) : ℝ :=
  Bin(B, twoGroupExceedanceProb n s).real {r : ℕ | (r : ℤ) ≤ criticalCount α B}
/-- Definitional equation for `twoGroupCondPower`. -/
theorem twoGroupCondPower_def (n : ℕ) (α : ℝ) (B s : ℕ) : twoGroupCondPower n α B s =
      Bin(B, twoGroupExceedanceProb n s).real {r : ℕ | (r : ℤ) ≤ criticalCount α B} := rfl
/-- On any binary pooled outcome vector $Z$ with zero control outcomes, the general conditional
power $\phi_B(Z)$ coincides with `twoGroupCondPower n α B (treatedSuccessSum n Z)`. -/
theorem condPower_twoGroup_eq {n : ℕ} {Z : Fin (2 * n) → ℕ}
    (hbin : ∀ i : Fin (2 * n), Z i = 0 ∨ Z i = 1)
    (hctrl : ∀ i : Fin (2 * n), n ≤ i.1 → Z i = 0) (α : ℝ) (B : ℕ) :
    condPower (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) α B Z =
      twoGroupCondPower n α B (treatedSuccessSum n Z) := by
  rw [condPower_eq_binomial, exceedanceProb_twoGroup_eq hbin hctrl, twoGroupCondPower_def]
/-- Closed-form unconditional power expression (`eq:bernoulli_unconditional_power`):
$\mathrm{Pow}(B) = \sum_{s=0}^n \binom{n}{s} p_1^s (1 - p_1)^{n - s} F_{B, q(s)}(k_B)$. -/
noncomputable def twoGroupUncondPower (n : ℕ) (p₁ : unitInterval) (α : ℝ) (B : ℕ) : ℝ :=
  ∑ s ∈ Finset.Iic n,
    (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) * twoGroupCondPower n α B s
/-- Definitional equation for `twoGroupUncondPower`. -/
theorem twoGroupUncondPower_def (n : ℕ) (p₁ : unitInterval) (α : ℝ) (B : ℕ) :
    twoGroupUncondPower n p₁ α B = ∑ s ∈ Finset.Iic n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
          twoGroupCondPower n α B s := rfl
/-- **Closed-form unconditional power (`\label{eq:bernoulli_unconditional_power}`)**: the general
unconditional power `uncondPower` of the two-group binary permutation test equals the closed-form
binomial sum `twoGroupUncondPower n p₁ α B`. -/
theorem uncondPower_twoGroup_eq_sum (n : ℕ) (p₁ : unitInterval) (α : ℝ) (B : ℕ) :
    uncondPower (DomMulAct (Equiv.Perm (Fin (2 * n)))) (twoGroupMeasure n p₁)
      (treatedSuccessStat n) α B = twoGroupUncondPower n p₁ α B := by
  rw [uncondPower_def]
  have hae : (fun Z ↦ condPower (DomMulAct (Equiv.Perm (Fin (2 * n))))
      (treatedSuccessStat n) α B Z) =ᵐ[twoGroupMeasure n p₁]
      fun Z ↦ twoGroupCondPower n α B (treatedSuccessSum n Z) := by
    filter_upwards [ae_binary_of_twoGroupMeasure n p₁, ae_control_eq_zero n p₁] with Z hbin hctrl
    exact condPower_twoGroup_eq hbin hctrl α B
  have hlaw := hasLaw_treatedSuccessSum n p₁
  rw [integral_congr_ae hae,
    ← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hlaw.map_eq,
    integral_binomial, twoGroupUncondPower_def]
  simp [smul_eq_mul]
/-- Probability of observing at least one treated success: $\mathbb{P}(S \ge 1) = 1 - (1 - p_1)^n$.
-/
theorem prob_treatedSuccessSum_ge_one (n : ℕ) (p₁ : unitInterval) :
    (twoGroupMeasure n p₁).real {Z : Fin (2 * n) → ℕ | 1 ≤ treatedSuccessSum n Z} =
      1 - (1 - (p₁ : ℝ)) ^ n := by
  rw [(hasLaw_treatedSuccessSum n p₁).measureReal_eq (p := fun s : ℕ ↦ 1 ≤ s)
    MeasurableSet.of_discrete,
    show {s : ℕ | 1 ≤ s} = ({0} : Set ℕ)ᶜ by ext s; simp [Nat.one_le_iff_ne_zero],
    probReal_compl_eq_one_sub MeasurableSet.of_discrete, binomial_real_zero]
/-- For $n \ge 1$ and $p_1 > 0$, $\mathbb{P}(S \ge 1) = 1 - (1 - p_1)^n > 0$. -/
theorem prob_treatedSuccessSum_ge_one_pos {n : ℕ} {p₁ : unitInterval}
    (hn : 1 ≤ n) (hp₁ : 0 < (p₁ : ℝ)) :
    0 < (twoGroupMeasure n p₁).real {Z : Fin (2 * n) → ℕ | 1 ≤ treatedSuccessSum n Z} := by
  rw [prob_treatedSuccessSum_ge_one, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.2 (unitInterval.le_one p₁)) (sub_lt_self 1 hp₁) (by omega)
/-- **Verification of Assumption 1 in the two-group binary model**: whenever $n \ge 1$ and $p_1 >
0$, `NonDegenerateExceedance` ($\mathbb{P}(q(\mathcal{X}) < 1) > 0$) holds. -/
theorem nonDegenerateExceedance_twoGroup {n : ℕ} {p₁ : unitInterval}
    (hn : 1 ≤ n) (hp₁ : 0 < (p₁ : ℝ)) :
    NonDegenerateExceedance (DomMulAct (Equiv.Perm (Fin (2 * n))))
      (twoGroupMeasure n p₁) (treatedSuccessStat n) := by
  rw [nonDegenerateExceedance_iff]
  have hsub : {Z : Fin (2 * n) → ℕ | 1 ≤ treatedSuccessSum n Z} ≤ᵐ[twoGroupMeasure n p₁]
      {Z : Fin (2 * n) → ℕ |
        (exceedanceProb (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) Z : ℝ) <
          1} := by
    filter_upwards [ae_binary_of_twoGroupMeasure n p₁, ae_control_eq_zero n p₁,
      ae_le_of_hasLaw_binomial (hasLaw_treatedSuccessSum n p₁)] with Z hbin hctrl hsn hs1
    rw [coe_exceedanceProb, exactPValue_twoGroup_eq hbin hctrl]
    exact twoGroupExceedanceReal_lt_one hs1 hsn
  exact (prob_treatedSuccessSum_ge_one_pos hn hp₁).trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
/-- **Infinitely many strict local maxima in the two-group Bernoulli example** (Section 4): for
$n \ge 1$, $p_1 \in (0, 1]$, and $\alpha \in (0, 1)$, the closed-form unconditional power curve
`twoGroupUncondPower n p₁ α` has infinitely many strict local maxima $B \ge 2$. -/
theorem infinite_strict_local_max_twoGroupUncondPower {n : ℕ} {p₁ : unitInterval} {α : ℝ}
    (hn : 1 ≤ n) (hp₁ : 0 < (p₁ : ℝ)) (hα₀ : 0 < α) (hα₁ : α < 1) :
    {B : ℕ | 2 ≤ B ∧ twoGroupUncondPower n p₁ α (B - 1) < twoGroupUncondPower n p₁ α B ∧
      twoGroupUncondPower n p₁ α (B + 1) < twoGroupUncondPower n p₁ α B}.Infinite := by
  simpa only [← uncondPower_twoGroup_eq_sum] using
    infinite_strict_local_max_uncondPower (DomMulAct (Equiv.Perm (Fin (2 * n))))
      (twoGroupMeasure n p₁) (measurable_treatedSuccessStat n)
      (nonDegenerateExceedance_twoGroup hn hp₁) hα₀ hα₁
/-- **Strict local maxima at aligned budgets $(B + 1)\alpha \in \mathbb{N}$ in the two-group
Bernoulli example** (Section 4): for $n \ge 1$, $p_1 \in (0, 1]$, and $\alpha \in (0, 1)$, every
budget $B \in \mathbb{N}$ satisfying $(B + 1)\alpha = j$ ($j \in \mathbb{N}$) is a strict local
maximum of `twoGroupUncondPower n p₁ α`. -/
theorem twoGroupUncondPower_strict_local_max_of_mul_eq_natCast {n : ℕ} {p₁ : unitInterval}
    {α : ℝ} (hn : 1 ≤ n) (hp₁ : 0 < (p₁ : ℝ)) (hα₀ : 0 < α) (hα₁ : α < 1) {B j : ℕ}
    (hBj : ((B + 1 : ℕ) : ℝ) * α = (j : ℝ)) :
    twoGroupUncondPower n p₁ α (B - 1) < twoGroupUncondPower n p₁ α B ∧
      twoGroupUncondPower n p₁ α (B + 1) < twoGroupUncondPower n p₁ α B := by
  simpa only [← uncondPower_twoGroup_eq_sum] using
    uncondPower_strict_local_max_of_mul_eq_natCast (DomMulAct (Equiv.Perm (Fin (2 * n))))
      (twoGroupMeasure n p₁) (measurable_treatedSuccessStat n)
      (nonDegenerateExceedance_twoGroup hn hp₁) hα₀ hα₁ hBj
end ClosedFormPower

/-! ### Case 1 ($n = 15, \alpha = 0.05$) and Case 2 ($n = 25, \alpha = 0.05$) -/
section ConcreteCases
/-- Exact permutation test power in the two-group binary model: $\mathrm{Pow}_{\mathrm{exact}} =
\mathbb{P}_{S \sim \mathrm{Binomial}(n, p_1)}(q(S) \le \alpha)$. -/
noncomputable def twoGroupExactPower (n : ℕ) (p₁ : unitInterval) (α : ℝ) : ℝ :=
  Bin(n, p₁).real {s : ℕ | s ≤ n ∧ twoGroupExceedanceReal n s ≤ α}
/-- Definitional equation for `twoGroupExactPower`. -/
theorem twoGroupExactPower_def (n : ℕ) (p₁ : unitInterval) (α : ℝ) : twoGroupExactPower n p₁ α =
      Bin(n, p₁).real {s : ℕ | s ≤ n ∧ twoGroupExceedanceReal n s ≤ α} := rfl
/-- The exact test rejection probability $\mathbb{P}(p_{\mathrm{exact}}(Z) \le \alpha)$ under
`twoGroupMeasure n p₁` equals `twoGroupExactPower n p₁ α`. -/
theorem exactRejectProb_twoGroup_eq (n : ℕ) (p₁ : unitInterval) (α : ℝ) :
    (twoGroupMeasure n p₁).real {Z : Fin (2 * n) → ℕ |
        exactPValue (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) Z ≤ α} =
    twoGroupExactPower n p₁ α := by
  have hlaw := hasLaw_treatedSuccessSum n p₁
  have hae : {Z : Fin (2 * n) → ℕ |
        exactPValue (DomMulAct (Equiv.Perm (Fin (2 * n)))) (treatedSuccessStat n) Z ≤ α}
      =ᵐ[twoGroupMeasure n p₁] {Z : Fin (2 * n) → ℕ | treatedSuccessSum n Z ≤ n ∧
          twoGroupExceedanceReal n (treatedSuccessSum n Z) ≤ α} := by
    filter_upwards [ae_binary_of_twoGroupMeasure n p₁, ae_control_eq_zero n p₁,
      ae_le_of_hasLaw_binomial hlaw] with Z hbin hctrl hsn
    simp [exactPValue_twoGroup_eq hbin hctrl, hsn]
  rw [measureReal_congr hae, twoGroupExactPower_def,
    hlaw.measureReal_eq (p := fun s : ℕ ↦ s ≤ n ∧ twoGroupExceedanceReal n s ≤ α)
      MeasurableSet.of_discrete]
/-- **Case 1 ($n = 15$)**: $q_{15}(3) = \frac{13}{116} \approx 0.1121$. -/
theorem case1_exceedance_three_eq : twoGroupExceedanceReal 15 3 = 13 / 116 := by
  rw [twoGroupExceedanceReal_succ (n := 15) (s := 2) (by decide),
    twoGroupExceedanceReal_succ (n := 15) (s := 1) (by decide),
    twoGroupExceedanceReal_succ (n := 15) (s := 0) (by decide), twoGroupExceedanceReal_zero]
  norm_num
/-- **Case 1 ($n = 15$)**: $q_{15}(3) > 0.05$. -/
theorem case1_exceedance_three_gt : (0.05 : ℝ) < twoGroupExceedanceReal 15 3 := by
  rw [case1_exceedance_three_eq]; norm_num
/-- **Case 1 ($n = 15$)**: $q_{15}(4) = \frac{13}{261} \approx 0.0498$. -/
theorem case1_exceedance_four_eq : twoGroupExceedanceReal 15 4 = 13 / 261 := by
  rw [twoGroupExceedanceReal_succ (n := 15) (s := 3) (by decide), case1_exceedance_three_eq]
  norm_num
/-- **Case 1 ($n = 15$)**: $q_{15}(4) < 0.05$. -/
theorem case1_exceedance_four_lt : twoGroupExceedanceReal 15 4 < (0.05 : ℝ) := by
  rw [case1_exceedance_four_eq]; norm_num
/-- **Case 1 ($n = 15, \alpha = 0.05$)**: for $s \le 15$, $q_{15}(s) \le 0.05 \iff 4 \le s$. -/
theorem case1_exact_reject_iff {s : ℕ} (hs : s ≤ 15) :
    twoGroupExceedanceReal 15 s ≤ (0.05 : ℝ) ↔ 4 ≤ s := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt
    have := (strictAntiOn_twoGroupExceedanceReal 15).antitoneOn hs (by decide : 3 ≤ 15) (by omega)
    linarith [case1_exceedance_three_gt]
  · have := (strictAntiOn_twoGroupExceedanceReal 15).antitoneOn (by decide : 4 ≤ 15) hs hge
    linarith [case1_exceedance_four_lt]
/-- **Case 1 ($n = 15, \alpha = 0.05$)**: $\mathrm{Pow}_{\mathrm{exact}} = \mathbb{P}(S \ge 4)$ for
$S \sim \mathrm{Binomial}(15, p_1)$. -/
theorem case1_twoGroupExactPower_eq (p₁ : unitInterval) :
    twoGroupExactPower 15 p₁ (0.05 : ℝ) = Bin(15, p₁).real {s : ℕ | 4 ≤ s} := by
  rw [twoGroupExactPower_def]; refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(15, p₁)))] with s hs
  exact ⟨fun h ↦ (case1_exact_reject_iff h.1).1 h.2,
    fun h ↦ ⟨hs, (case1_exact_reject_iff hs).2 h⟩⟩
/-- **Case 2 ($n = 25$)**: $q_{25}(4) = \frac{253}{4606} \approx 0.0549$. -/
theorem case2_exceedance_four_eq : twoGroupExceedanceReal 25 4 = 253 / 4606 := by
  rw [twoGroupExceedanceReal_succ (n := 25) (s := 3) (by decide),
    twoGroupExceedanceReal_succ (n := 25) (s := 2) (by decide),
    twoGroupExceedanceReal_succ (n := 25) (s := 1) (by decide),
    twoGroupExceedanceReal_succ (n := 25) (s := 0) (by decide), twoGroupExceedanceReal_zero]
  norm_num
/-- **Case 2 ($n = 25$)**: $q_{25}(4) > 0.05$. -/
theorem case2_exceedance_four_gt : (0.05 : ℝ) < twoGroupExceedanceReal 25 4 := by
  rw [case2_exceedance_four_eq]; norm_num
/-- **Case 2 ($n = 25$)**: $q_{25}(5) = \frac{33}{1316} \approx 0.0251$. -/
theorem case2_exceedance_five_eq : twoGroupExceedanceReal 25 5 = 33 / 1316 := by
  rw [twoGroupExceedanceReal_succ (n := 25) (s := 4) (by decide), case2_exceedance_four_eq]
  norm_num
/-- **Case 2 ($n = 25$)**: $q_{25}(5) < 0.05$. -/
theorem case2_exceedance_five_lt : twoGroupExceedanceReal 25 5 < (0.05 : ℝ) := by
  rw [case2_exceedance_five_eq]; norm_num
/-- **Case 2 ($n = 25, \alpha = 0.05$)**: for $s \le 25$, $q_{25}(s) \le 0.05 \iff 5 \le s$. -/
theorem case2_exact_reject_iff {s : ℕ} (hs : s ≤ 25) :
    twoGroupExceedanceReal 25 s ≤ (0.05 : ℝ) ↔ 5 ≤ s := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt
    have := (strictAntiOn_twoGroupExceedanceReal 25).antitoneOn hs (by decide : 4 ≤ 25) (by omega)
    linarith [case2_exceedance_four_gt]
  · have := (strictAntiOn_twoGroupExceedanceReal 25).antitoneOn (by decide : 5 ≤ 25) hs hge
    linarith [case2_exceedance_five_lt]
/-- **Case 2 ($n = 25, \alpha = 0.05$)**: $\mathrm{Pow}_{\mathrm{exact}} = \mathbb{P}(S \ge 5)$ for
$S \sim \mathrm{Binomial}(25, p_1)$. -/
theorem case2_twoGroupExactPower_eq (p₁ : unitInterval) :
    twoGroupExactPower 25 p₁ (0.05 : ℝ) = Bin(25, p₁).real {s : ℕ | 5 ≤ s} := by
  rw [twoGroupExactPower_def]; refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(25, p₁)))] with s hs
  exact ⟨fun h ↦ (case2_exact_reject_iff h.1).1 h.2,
    fun h ↦ ⟨hs, (case2_exact_reject_iff hs).2 h⟩⟩

private lemma binomial_real_Ici_eq_one_sub_sum {n k : ℕ} (hk : k ≤ n + 1) (p : unitInterval) :
    Bin(n, p).real {s : ℕ | k ≤ s} =
      1 - ∑ s ∈ Finset.range k, (n.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (n - s) := by
  have hcompl : {s : ℕ | k ≤ s} = ({s : ℕ | s < k})ᶜ := by ext s; simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    ← integral_indicator_one (s := {s : ℕ | s < k}) MeasurableSet.of_discrete, integral_binomial]
  congr 1
  trans ∑ s ∈ Finset.range k,
      ((n.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (n - s)) •
        Set.indicator {s : ℕ | s < k} (1 : ℕ → ℝ) s
  · symm
    refine Finset.sum_subset
      (fun s hs ↦ Finset.mem_Iic.2 (by have := Finset.mem_range.1 hs; omega)) fun s _ hs ↦ ?_
    have hnot : s ∉ {s : ℕ | s < k} := fun h ↦ hs (Finset.mem_range.2 h)
    rw [Set.indicator_of_notMem hnot, smul_zero]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hmem : s ∈ {s : ℕ | s < k} := Finset.mem_range.1 hs
    rw [Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one]

private lemma binomial_real_Ici_eq_sum_Icc {n k : ℕ} (p : unitInterval) :
    Bin(n, p).real {s : ℕ | k ≤ s} =
      ∑ s ∈ Finset.Icc k n, (n.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (n - s) := by
  rw [← integral_indicator_one (s := {s : ℕ | k ≤ s}) MeasurableSet.of_discrete, integral_binomial]
  trans ∑ s ∈ Finset.Icc k n,
      ((n.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (n - s)) •
        Set.indicator {s : ℕ | k ≤ s} (1 : ℕ → ℝ) s
  · symm
    refine Finset.sum_subset
      (fun s hs ↦ Finset.mem_Iic.2 (Finset.mem_Icc.1 hs).2) fun s hs hnot ↦ ?_
    have hlt : s ∉ {s : ℕ | k ≤ s} := fun h ↦
      hnot (Finset.mem_Icc.2 ⟨h, Finset.mem_Iic.1 hs⟩)
    rw [Set.indicator_of_notMem hlt, smul_zero]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_Icc.1 hs).1, Pi.one_apply, smul_eq_mul, mul_one]

/-- When the Monte Carlo critical count satisfies $k_B = 0$, the conditional power given $S = s$
equals $(1 - q(s))^B$. -/
theorem twoGroupCondPower_of_criticalCount_zero (n : ℕ) {α : ℝ} {B : ℕ}
    (hk : criticalCount α B = 0) (s : ℕ) :
    twoGroupCondPower n α B s = (1 - twoGroupExceedanceReal n s) ^ B := by
  rw [twoGroupCondPower_def, hk,
    show {r : ℕ | (r : ℤ) ≤ 0} = {0} by ext r; simp,
    ← integral_indicator_one (s := ({0} : Set ℕ)) MeasurableSet.of_discrete, integral_binomial]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hr), smul_zero]
  · intro h0; exact (h0 (Finset.mem_Iic.2 (Nat.zero_le B))).elim

/-- At $\alpha = 0.05$ and $B = 19$ ($k_{19} = 0$), the closed-form unconditional Monte Carlo power
is $\sum_{s = 0}^{n} \binom{n}{s} p_1^s (1 - p_1)^{n - s} (1 - q_n(s))^{19}$. -/
theorem twoGroupUncondPower_nineteen_eq (n : ℕ) (p₁ : unitInterval) :
    twoGroupUncondPower n p₁ (0.05 : ℝ) 19 =
      ∑ s ∈ Finset.Iic n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
          (1 - twoGroupExceedanceReal n s) ^ 19 := by
  have hk0 : criticalCount (0.05 : ℝ) 19 = 0 := by
    rw [criticalCount_def]
    have hval : (((19 + 1 : ℕ) : ℝ) * (0.05 : ℝ)) = ((1 : ℤ) : ℝ) := by norm_num
    rw [hval, Int.floor_intCast]; norm_num
  rw [twoGroupUncondPower_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [twoGroupCondPower_of_criticalCount_zero n hk0 s]

private lemma twoGroupUncondPower_nineteen_sub_exact {n k : ℕ} (hk : k ≤ n + 1)
    (p₁ : unitInterval) (hiff : ∀ s ≤ n, twoGroupExceedanceReal n s ≤ (0.05 : ℝ) ↔ k ≤ s) :
    twoGroupUncondPower n p₁ (0.05 : ℝ) 19 - twoGroupExactPower n p₁ (0.05 : ℝ) =
      (∑ s ∈ Finset.range k,
          (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
            (1 - twoGroupExceedanceReal n s) ^ 19) -
      (∑ s ∈ Finset.Icc k n,
          (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
            (1 - (1 - twoGroupExceedanceReal n s) ^ 19)) := by
  have hexact : twoGroupExactPower n p₁ (0.05 : ℝ) =
      ∑ s ∈ Finset.Icc k n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) := by
    rw [twoGroupExactPower_def, ← binomial_real_Ici_eq_sum_Icc p₁]
    refine measureReal_congr ?_
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p₁)))] with s hs
    exact ⟨fun h ↦ (hiff s h.1).1 h.2, fun h ↦ ⟨hs, (hiff s hs).2 h⟩⟩
  have hpart : Finset.Iic n = Finset.range k ∪ Finset.Icc k n := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := Finset.mem_range.1 hs1
    have h2 := (Finset.mem_Icc.1 hs2).1
    omega
  rw [twoGroupUncondPower_nineteen_eq, hexact, hpart, Finset.sum_union hdisj]
  have hsub : (∑ s ∈ Finset.Icc k n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
          (1 - twoGroupExceedanceReal n s) ^ 19) -
      (∑ s ∈ Finset.Icc k n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s)) =
      -(∑ s ∈ Finset.Icc k n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
          (1 - (1 - twoGroupExceedanceReal n s) ^ 19)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  linarith

/-- **Case 1 ($n = 15, p_1 = 0.16, \alpha = 0.05$)**: the exact permutation test power satisfies
$\mathrm{Pow}_{\mathrm{exact}} \in (0.2092, 0.2093)$ (matching $\approx 0.209$ in Section 4). -/
theorem case1_twoGroupExactPower_bounds :
    (0.2092 : ℝ) < twoGroupExactPower 15 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) ∧
    twoGroupExactPower 15 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) < (0.2093 : ℝ) := by
  rw [case1_twoGroupExactPower_eq, binomial_real_Ici_eq_one_sub_sum (by decide : 4 ≤ 15 + 1)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]

/-- **Case 1 ($n = 15, p_1 = 0.16, \alpha = 0.05$)**: at $B = 19$, the Monte Carlo permutation test
power is strictly below the exact permutation test power ($\mathrm{Pow}(19) <
\mathrm{Pow}_{\mathrm{exact}}$). -/
theorem case1_twoGroupUncondPower_nineteen_lt_exact :
    twoGroupUncondPower 15 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) 19 <
      twoGroupExactPower 15 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) := by
  set p₁ : unitInterval := ⟨(4 : ℝ) / 25, by norm_num⟩
  have hdiff := twoGroupUncondPower_nineteen_sub_exact (n := 15) (k := 4) (by decide) p₁
    (fun s hs ↦ case1_exact_reject_iff hs)
  have hq0 : twoGroupExceedanceReal 15 0 = 1 := twoGroupExceedanceReal_zero 15
  have hq1 : twoGroupExceedanceReal 15 1 = 1 / 2 := by
    rw [twoGroupExceedanceReal_succ (n := 15) (s := 0) (by decide), hq0]; norm_num
  have hq2 : twoGroupExceedanceReal 15 2 = 7 / 29 := by
    rw [twoGroupExceedanceReal_succ (n := 15) (s := 1) (by decide), hq1]; norm_num
  have hq3 : twoGroupExceedanceReal 15 3 = 13 / 116 := case1_exceedance_three_eq
  have hq4 : twoGroupExceedanceReal 15 4 = 13 / 261 := case1_exceedance_four_eq
  have hterm_nonneg : ∀ s ∈ Finset.Icc 4 15,
      0 ≤ ((15 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (15 - s) *
        (1 - (1 - twoGroupExceedanceReal 15 s) ^ 19) := fun s _ ↦ by
    have hq_lo : 0 ≤ twoGroupExceedanceReal 15 s := twoGroupExceedanceReal_nonneg 15 s
    have hq_hi : twoGroupExceedanceReal 15 s ≤ 1 := twoGroupExceedanceReal_le_one 15 s
    have hpow : (1 - twoGroupExceedanceReal 15 s) ^ 19 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hp0 : 0 ≤ (p₁ : ℝ) := unitInterval.nonneg p₁
    have hp1 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.2 (unitInterval.le_one p₁)
    positivity
  have hneg_ge : ((15 : ℕ).choose 4 : ℝ) * (p₁ : ℝ) ^ 4 * (1 - (p₁ : ℝ)) ^ (15 - 4) *
        (1 - (1 - twoGroupExceedanceReal 15 4) ^ 19) ≤
      ∑ s ∈ Finset.Icc 4 15,
        ((15 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (15 - s) *
          (1 - (1 - twoGroupExceedanceReal 15 s) ^ 19) :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_Icc.2 ⟨le_rfl, by decide⟩)
  have hnum : (∑ s ∈ Finset.range 4,
        ((15 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (15 - s) *
          (1 - twoGroupExceedanceReal 15 s) ^ 19) <
      ((15 : ℕ).choose 4 : ℝ) * (p₁ : ℝ) ^ 4 * (1 - (p₁ : ℝ)) ^ (15 - 4) *
        (1 - (1 - twoGroupExceedanceReal 15 4) ^ 19) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hq0, hq1, hq2, hq3, hq4,
      p₁]
    norm_num [Nat.choose]
  exact sub_neg.1 (hdiff.symm ▸ sub_neg.2 (hnum.trans_le hneg_ge))

/-- **Case 2 ($n = 25, p_1 = 0.16, \alpha = 0.05$)**: the exact permutation test power satisfies
$\mathrm{Pow}_{\mathrm{exact}} \in (0.3706, 0.3707)$ (matching $\approx 0.371$ in Section 4). -/
theorem case2_twoGroupExactPower_bounds :
    (0.3706 : ℝ) < twoGroupExactPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) ∧
    twoGroupExactPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) < (0.3707 : ℝ) := by
  rw [case2_twoGroupExactPower_eq, binomial_real_Ici_eq_one_sub_sum (by decide : 5 ≤ 25 + 1)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]

/-- **Case 2 ($n = 25, p_1 = 0.16, \alpha = 0.05$)**: at $B = 19$, the Monte Carlo permutation test
is strictly more powerful than the exact permutation test
($\mathrm{Pow}_{\mathrm{exact}} < \mathrm{Pow}(19)$), formalizing Section 4's concrete
demonstration that finite-$B$ Monte Carlo power can exceed exact permutation power. -/
theorem case2_twoGroupExactPower_lt_nineteen :
    twoGroupExactPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) <
      twoGroupUncondPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) 19 := by
  set p₁ : unitInterval := ⟨(4 : ℝ) / 25, by norm_num⟩
  have hdiff := twoGroupUncondPower_nineteen_sub_exact (n := 25) (k := 5) (by decide) p₁
    (fun s hs ↦ case2_exact_reject_iff hs)
  have hq0 : twoGroupExceedanceReal 25 0 = 1 := twoGroupExceedanceReal_zero 25
  have hq1 : twoGroupExceedanceReal 25 1 = 1 / 2 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 0) (by decide), hq0]; norm_num
  have hq2 : twoGroupExceedanceReal 25 2 = 12 / 49 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 1) (by decide), hq1]; norm_num
  have hq3 : twoGroupExceedanceReal 25 3 = 23 / 196 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 2) (by decide), hq2]; norm_num
  have hq4 : twoGroupExceedanceReal 25 4 = 253 / 4606 := case2_exceedance_four_eq
  have hq5 : twoGroupExceedanceReal 25 5 = 33 / 1316 := case2_exceedance_five_eq
  have hq6 : twoGroupExceedanceReal 25 6 = 11 / 987 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 5) (by decide), hq5]; norm_num
  have hq7 : twoGroupExceedanceReal 25 7 = 19 / 3948 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 6) (by decide), hq6]; norm_num
  have hq8 : twoGroupExceedanceReal 25 8 = 57 / 28294 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 7) (by decide), hq7]; norm_num
  have hq9 : twoGroupExceedanceReal 25 9 = 323 / 396116 := by
    rw [twoGroupExceedanceReal_succ (n := 25) (s := 8) (by decide), hq8]; norm_num
  have hbern : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - (1 - x) ^ 19 ≤ 19 * x := fun x _ hx1 ↦ by
    have h1 := one_add_mul_le_pow (a := -x) (by linarith : -2 ≤ -x) 19
    push_cast at h1
    rw [show 1 + -x = 1 - x by ring] at h1
    linarith
  have hsplit : Finset.Icc 5 25 = Finset.Icc 5 8 ∪ Finset.Icc 9 25 := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 5 8) (Finset.Icc 9 25) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    have := (Finset.mem_Icc.1 hs1).2; have := (Finset.mem_Icc.1 hs2).1; omega
  have htail_le : ∑ s ∈ Finset.Icc 9 25,
        ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) *
          (1 - (1 - twoGroupExceedanceReal 25 s) ^ 19) ≤
      (19 * (1 / 1000 : ℝ)) *
        (1 - ∑ s ∈ Finset.range 9,
          ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s)) := by
    have hsum9 : ∑ s ∈ Finset.Icc 9 25,
          ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) =
        1 - ∑ s ∈ Finset.range 9,
          ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) := by
      rw [← binomial_real_Ici_eq_sum_Icc p₁,
        binomial_real_Ici_eq_one_sub_sum (by decide : 9 ≤ 25 + 1) p₁]
    rw [← hsum9, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs9 : 9 ≤ s := (Finset.mem_Icc.1 hs).1
    have hs25 : s ≤ 25 := (Finset.mem_Icc.1 hs).2
    have hqs_le : twoGroupExceedanceReal 25 s ≤ 1 / 1000 := by
      have hanti := (strictAntiOn_twoGroupExceedanceReal 25).antitoneOn
        (by decide : 9 ≤ 25) hs25 hs9
      linarith [hq9]
    have h19 : 1 - (1 - twoGroupExceedanceReal 25 s) ^ 19 ≤ 19 * (1 / 1000 : ℝ) :=
      (hbern _ (twoGroupExceedanceReal_nonneg 25 s) (twoGroupExceedanceReal_le_one 25 s)).trans
        (by linarith)
    have hw_nonneg : 0 ≤ ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) := by
      have hp0 : 0 ≤ (p₁ : ℝ) := unitInterval.nonneg p₁
      have hp1 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.2 (unitInterval.le_one p₁)
      positivity
    calc ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) *
            (1 - (1 - twoGroupExceedanceReal 25 s) ^ 19)
        ≤ ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) *
            (19 * (1 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left h19 hw_nonneg
      _ = (19 * (1 / 1000 : ℝ)) *
            (((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s)) :=
          mul_comm _ _
  have h8_le : 1 - (1 - twoGroupExceedanceReal 25 8) ^ 19 ≤ 19 * (57 / 28294 : ℝ) := by
    have := hbern (twoGroupExceedanceReal 25 8)
      (twoGroupExceedanceReal_nonneg 25 8) (twoGroupExceedanceReal_le_one 25 8)
    linarith [hq8]
  have hIcc58_sum : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.Icc 5 8, f s = f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    rw [show Finset.Icc 5 8 = {5, 6, 7, 8} by decide]
    simp [add_assoc]
  have hneg_le : ∑ s ∈ Finset.Icc 5 25,
        ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) *
          (1 - (1 - twoGroupExceedanceReal 25 s) ^ 19) ≤
      ((25 : ℕ).choose 5 : ℝ) * (p₁ : ℝ) ^ 5 * (1 - (p₁ : ℝ)) ^ 20 * (1 - (1 - 33 / 1316) ^ 19) +
      ((25 : ℕ).choose 6 : ℝ) * (p₁ : ℝ) ^ 6 * (1 - (p₁ : ℝ)) ^ 19 * (1 - (1 - 11 / 987) ^ 19) +
      ((25 : ℕ).choose 7 : ℝ) * (p₁ : ℝ) ^ 7 * (1 - (p₁ : ℝ)) ^ 18 * (1 - (1 - 19 / 3948) ^ 19) +
      ((25 : ℕ).choose 8 : ℝ) * (p₁ : ℝ) ^ 8 * (1 - (p₁ : ℝ)) ^ 17 * (19 * (57 / 28294)) +
      (19 * (1 / 1000 : ℝ)) *
        (1 - ∑ s ∈ Finset.range 9,
          ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s)) := by
    rw [hsplit, Finset.sum_union hdisj, hIcc58_sum, hq5, hq6, hq7]
    have hw8 : 0 ≤ ((25 : ℕ).choose 8 : ℝ) * (p₁ : ℝ) ^ 8 * (1 - (p₁ : ℝ)) ^ (25 - 8) := by
      have hp0 : 0 ≤ (p₁ : ℝ) := unitInterval.nonneg p₁
      have hp1 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.2 (unitInterval.le_one p₁)
      positivity
    have h8_mul : ((25 : ℕ).choose 8 : ℝ) * (p₁ : ℝ) ^ 8 * (1 - (p₁ : ℝ)) ^ (25 - 8) *
          (1 - (1 - twoGroupExceedanceReal 25 8) ^ 19) ≤
        ((25 : ℕ).choose 8 : ℝ) * (p₁ : ℝ) ^ 8 * (1 - (p₁ : ℝ)) ^ 17 * (19 * (57 / 28294)) := by
      simpa only [show (25 : ℕ) - 8 = 17 by decide] using mul_le_mul_of_nonneg_left h8_le hw8
    linarith
  have hnum : ((25 : ℕ).choose 5 : ℝ) * (p₁ : ℝ) ^ 5 * (1 - (p₁ : ℝ)) ^ 20 *
          (1 - (1 - 33 / 1316) ^ 19) +
        ((25 : ℕ).choose 6 : ℝ) * (p₁ : ℝ) ^ 6 * (1 - (p₁ : ℝ)) ^ 19 *
          (1 - (1 - 11 / 987) ^ 19) +
        ((25 : ℕ).choose 7 : ℝ) * (p₁ : ℝ) ^ 7 * (1 - (p₁ : ℝ)) ^ 18 *
          (1 - (1 - 19 / 3948) ^ 19) +
        ((25 : ℕ).choose 8 : ℝ) * (p₁ : ℝ) ^ 8 * (1 - (p₁ : ℝ)) ^ 17 * (19 * (57 / 28294)) +
        (19 * (1 / 1000 : ℝ)) *
          (1 - ∑ s ∈ Finset.range 9,
            ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s)) <
      ∑ s ∈ Finset.range 5,
        ((25 : ℕ).choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (25 - s) *
          (1 - twoGroupExceedanceReal 25 s) ^ 19 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hq0, hq1, hq2, hq3, hq4,
      p₁]
    norm_num [Nat.choose]
  exact sub_pos.1 (hdiff.symm ▸ sub_pos.2 (hneg_le.trans_lt hnum))

/-- **Existence of a finite-$B$ Monte Carlo test strictly more powerful than the exact permutation
test** (Section 4, Case 2): for $n = 25, p_1 = 0.16, \alpha = 0.05$, there exists $B \in \mathbb{N}$
such that $\mathrm{Pow}_{\mathrm{exact}} < \mathrm{Pow}(B)$. -/
theorem exists_twoGroupExactPower_lt_uncondPower :
    ∃ B : ℕ, twoGroupExactPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) <
      twoGroupUncondPower 25 ⟨(4 : ℝ) / 25, by norm_num⟩ (0.05 : ℝ) B :=
  ⟨19, case2_twoGroupExactPower_lt_nineteen⟩
end ConcreteCases

/-! ### Appendix C: Convergence of Monte Carlo power to exact-test power (`sec: convergence`) -/
section ConvergenceToExactPower
private lemma binomial_real_abs_sub_ge_le (B : ℕ) (q : unitInterval) {c : ℝ} (hc : 0 < c) :
    Bin(B, q).real {r : ℕ | c ≤ |(r : ℝ) - (q : ℝ) * B|} ≤ (B : ℝ) / c ^ 2 := by
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, B, q) Bin(B, q) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 Bin(B, q) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_binomial _)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [integral_of_hasLaw_binomial hlaw, TauCeti.Probability.variance_of_hasLaw_binomial hlaw]
    at hcheb
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hnum : (q : ℝ) * (1 - (q : ℝ)) * B ≤ B := mul_le_of_le_one_left (Nat.cast_nonneg B)
      ((mul_le_of_le_one_right hq0 (sub_le_self 1 hq0)).trans hq1)
  rw [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal.trans (div_le_div_of_nonneg_right hnum (by positivity))
private lemma tendsto_binomial_real_zero_of_subset {q : unitInterval} {S : ℕ → Set ℕ}
    {δ C : ℝ} (hδ : 0 < δ) (hsub : ∀ B : ℕ, |C| < (B : ℝ) * δ →
      S B ⊆ {r : ℕ | δ * (B : ℝ) ≤ |(r : ℝ) - (q : ℝ) * B|}) :
    Tendsto (fun B : ℕ ↦ Bin(B, q).real (S B)) atTop (nhds 0) := by
  have hinv : Tendsto (fun B : ℕ ↦ (1 / δ ^ 2) / (B : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (|C| / δ))
  filter_upwards [eventually_ge_atTop N] with B hBN
  have hB_gt : max (1 : ℝ) (|C| / δ) < (B : ℝ) := hN.trans_le (Nat.cast_le.2 hBN)
  have hB_pos : (0 : ℝ) < B := zero_lt_one.trans ((le_max_left _ _).trans_lt hB_gt)
  have hB_abs : |C| < (B : ℝ) * δ := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hB_gt)
  refine (measureReal_mono (hsub B hB_abs)).trans
    ((binomial_real_abs_sub_ge_le B q (mul_pos hδ hB_pos)).trans ?_)
  exact le_of_eq (by field_simp [hδ.ne', hB_pos.ne'])
/-- If $q > \alpha$, the binomial rejection probability $\mathbb{P}(\mathrm{Binomial}(B, q) \le
k_B)$ converges to $0$ as $B \to \infty$. -/
theorem tendsto_binomial_real_criticalCount_of_gt {q : unitInterval} {α : ℝ} (hq : α < (q : ℝ)) :
    Tendsto (fun B : ℕ ↦ Bin(B, q).real {r : ℕ | (r : ℤ) ≤ criticalCount α B}) atTop (nhds 0) := by
  set δ : ℝ := ((q : ℝ) - α) / 2
  refine tendsto_binomial_real_zero_of_subset (δ := δ) (C := 1 - α) (by dsimp [δ]; linarith)
    fun B hB_abs r hr ↦ ?_
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hr_real : (r : ℝ) ≤ (criticalCount α B : ℝ) := by exact_mod_cast hr
  have hcrit_le : (criticalCount α B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * α - 1 := by
    rw [criticalCount_def, Int.cast_sub, Int.cast_one]
    linarith [Int.floor_le (((B + 1 : ℕ) : ℝ) * α)]
  have h1α : -((B : ℝ) * δ) < 1 - α := (abs_lt.1 hB_abs).1
  have hcast : ((B + 1 : ℕ) : ℝ) * α = (B : ℝ) * α + α := by push_cast; ring
  have h2δ : (q : ℝ) * (B : ℝ) - (B : ℝ) * α = 2 * ((B : ℝ) * δ) := by dsimp [δ]; ring
  exact (by linarith : δ * (B : ℝ) ≤ -((r : ℝ) - (q : ℝ) * B)).trans (neg_le_abs _)
/-- If $q < \alpha$, the binomial rejection probability $\mathbb{P}(\mathrm{Binomial}(B, q) \le
k_B)$ converges to $1$ as $B \to \infty$. -/
theorem tendsto_binomial_real_criticalCount_of_lt {q : unitInterval} {α : ℝ} (hq : (q : ℝ) < α) :
    Tendsto (fun B : ℕ ↦ Bin(B, q).real {r : ℕ | (r : ℤ) ≤ criticalCount α B}) atTop (nhds 1) := by
  set δ : ℝ := (α - (q : ℝ)) / 2
  have hcompl_eq : ∀ B : ℕ, Bin(B, q).real {r : ℕ | (r : ℤ) ≤ criticalCount α B} =
        1 - Bin(B, q).real {r : ℕ | criticalCount α B < (r : ℤ)} := fun B ↦ by
    rw [show {r : ℕ | (r : ℤ) ≤ criticalCount α B} =
      ({r : ℕ | criticalCount α B < (r : ℤ)})ᶜ by ext r; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  simp_rw [hcompl_eq]
  suffices h0 : Tendsto (fun B : ℕ ↦ Bin(B, q).real {r : ℕ | criticalCount α B < (r : ℤ)})
      atTop (nhds 0) by simpa using tendsto_const_nhds.sub h0
  refine tendsto_binomial_real_zero_of_subset (δ := δ) (C := α - 2) (by dsimp [δ]; linarith)
    fun B hB_abs r hr ↦ ?_
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hr_real : (criticalCount α B : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hcrit_gt : ((B + 1 : ℕ) : ℝ) * α - 2 < (criticalCount α B : ℝ) := by
    rw [criticalCount_def, Int.cast_sub, Int.cast_one]
    linarith [Int.sub_one_lt_floor (((B + 1 : ℕ) : ℝ) * α)]
  have hα2 : -((B : ℝ) * δ) < α - 2 := (abs_lt.1 hB_abs).1
  have hcast : ((B + 1 : ℕ) : ℝ) * α = (B : ℝ) * α + α := by push_cast; ring
  have h2δ : (B : ℝ) * α - (q : ℝ) * (B : ℝ) = 2 * ((B : ℝ) * δ) := by dsimp [δ]; ring
  exact (by linarith : δ * (B : ℝ) ≤ (r : ℝ) - (q : ℝ) * B).trans (le_abs_self _)
/-- Unified binomial tail convergence at the Monte Carlo critical count $k_B$: for any $q \in [0,
1]$ with $q \ne \alpha$, $\mathbb{P}(\mathrm{Binomial}(B, q) \le k_B) \to \mathds{1}\{q \le
\alpha\}$ as $B \to \infty$. -/
theorem tendsto_binomial_real_criticalCount {q : unitInterval} {α : ℝ} (hq : (q : ℝ) ≠ α) :
    Tendsto (fun B : ℕ ↦ Bin(B, q).real {r : ℕ | (r : ℤ) ≤ criticalCount α B})
      atTop (nhds (if (q : ℝ) ≤ α then 1 else 0)) := by
  rcases hq.lt_or_gt with hlt | hgt
  · rw [ite_eq_left hlt.le]; exact tendsto_binomial_real_criticalCount_of_lt hlt
  · rw [ite_eq_right (not_le.2 hgt)]; exact tendsto_binomial_real_criticalCount_of_gt hgt
/-- **Pointwise convergence of conditional Monte Carlo power**: for any dataset $x$ whose exact
permutation $p$-value satisfies $p_{\mathrm{exact}}(x) \ne \alpha$, $\phi_B(x) \to
\mathds{1}\{p_{\mathrm{exact}}(x) \le \alpha\}$ as $B \to \infty$. -/
theorem tendsto_condPower_of_ne (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MulAction G 𝒳]
    (T : 𝒳 → ℝ) {α : ℝ} {x : 𝒳} (hx : exactPValue G T x ≠ α) :
    Tendsto (fun B : ℕ ↦ condPower G T α B x)
      atTop (nhds (if exactPValue G T x ≤ α then 1 else 0)) := by
  simp_rw [condPower_eq_binomial]
  exact tendsto_binomial_real_criticalCount (q := exceedanceProb G T x) hx
/-- **Convergence of unconditional Monte Carlo power to exact permutation test power (`sec:
convergence`)**: if $\mathbb{P}(p_{\mathrm{exact}}(\mathcal{X}) = \alpha) = 0$ under $P$, then
$\mathrm{Pow}(B) \to \mathbb{P}(p_{\mathrm{exact}}(\mathcal{X}) \le \alpha)$ as $B \to \infty$. -/
theorem tendsto_uncondPower_exactPower (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : P {x : 𝒳 | exactPValue G T x = α} = 0) :
    Tendsto (uncondPower G P T α) atTop (nhds (P.real {x : 𝒳 | exactPValue G T x ≤ α})) := by
  let E : Set 𝒳 := {x : 𝒳 | exactPValue G T x ≤ α}
  have hE : MeasurableSet E :=
    measurableSet_le (ProbabilityTheory.measurable_randomizationPValue G hT) measurable_const
  rw [← integral_indicator_one hE, show uncondPower G P T α = fun B ↦ ∫ x, condPower G T α B x ∂P by
    ext B; exact uncondPower_def G P T α B]
  refine tendsto_integral_of_dominated_convergence (fun _ : 𝒳 ↦ (1 : ℝ))
    (fun B ↦ (measurable_condPower G hT α B).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun B ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (condPower_nonneg G T α B x)]
    exact condPower_le_one G T α B x
  · have hae : ∀ᵐ x ∂P, exactPValue G T x ≠ α := by
      rwa [ae_iff, show {x : 𝒳 | ¬exactPValue G T x ≠ α} = {x : 𝒳 | exactPValue G T x = α} by
        ext x; simp]
    filter_upwards [hae] with x hx
    have hlim := tendsto_condPower_of_ne G T hx
    by_cases hle : exactPValue G T x ≤ α
    · rw [ite_eq_left hle] at hlim; rwa [Set.indicator_of_mem hle, Pi.one_apply]
    · rw [ite_eq_right hle] at hlim; rwa [Set.indicator_of_notMem hle]
/-- **Convergence of the two-group closed-form Monte Carlo power to exact test power (`sec:
convergence`)**: whenever $q(s) \ne \alpha$ for all $s \in \{0, \dots, n\}$, $\mathrm{Pow}(B) \to
\mathrm{Pow}_{\mathrm{exact}}$ as $B \to \infty$. -/
theorem tendsto_twoGroupUncondPower_exactPower (n : ℕ) (p₁ : unitInterval) {α : ℝ}
    (hα : ∀ s ≤ n, twoGroupExceedanceReal n s ≠ α) :
    Tendsto (twoGroupUncondPower n p₁ α) atTop (nhds (twoGroupExactPower n p₁ α)) := by
  let S : Set ℕ := {s : ℕ | s ≤ n ∧ twoGroupExceedanceReal n s ≤ α}
  have hexact : twoGroupExactPower n p₁ α = ∑ s ∈ Finset.Iic n,
        (n.choose s : ℝ) * (p₁ : ℝ) ^ s * (1 - (p₁ : ℝ)) ^ (n - s) *
          (if twoGroupExceedanceReal n s ≤ α then 1 else 0) := by
    rw [twoGroupExactPower_def, ← integral_indicator_one (s := S) MeasurableSet.of_discrete,
      integral_binomial]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Finset.mem_Iic.1 hs
    by_cases hle : twoGroupExceedanceReal n s ≤ α
    · have hmem : s ∈ S := ⟨hsn, hle⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, ite_eq_left hle]
    · have hnot : s ∉ S := fun h ↦ hle h.2
      rw [Set.indicator_of_notMem hnot, smul_zero, ite_eq_right hle, mul_zero]
  rw [hexact, funext (twoGroupUncondPower_def n p₁ α)]
  refine tendsto_finsetSum (Finset.Iic n) fun s hs ↦ ?_
  simp only [twoGroupCondPower_def]; exact tendsto_const_nhds.mul
    (tendsto_binomial_real_criticalCount (q := twoGroupExceedanceProb n s)
      (hα s (Finset.mem_Iic.1 hs)))
/-- **Case 1 convergence ($n = 15, \alpha = 0.05$)**: `twoGroupUncondPower 15 p₁ 0.05 B` converges
to `twoGroupExactPower 15 p₁ 0.05` as $B \to \infty$. -/
theorem tendsto_case1_twoGroupUncondPower (p₁ : unitInterval) :
    Tendsto (twoGroupUncondPower 15 p₁ (0.05 : ℝ))
      atTop (nhds (twoGroupExactPower 15 p₁ (0.05 : ℝ))) := by
  refine tendsto_twoGroupUncondPower_exactPower 15 p₁ fun s hs ↦ ?_
  rcases le_or_gt 4 s with h4 | h3
  · exact (((strictAntiOn_twoGroupExceedanceReal 15).antitoneOn
      (by decide : 4 ≤ 15) hs h4).trans_lt case1_exceedance_four_lt).ne
  · exact (case1_exceedance_three_gt.trans_le ((strictAntiOn_twoGroupExceedanceReal 15).antitoneOn
        hs (by decide : 3 ≤ 15) (by omega))).ne'
/-- **Case 2 convergence ($n = 25, \alpha = 0.05$)**: `twoGroupUncondPower 25 p₁ 0.05 B` converges
to `twoGroupExactPower 25 p₁ 0.05` as $B \to \infty$. -/
theorem tendsto_case2_twoGroupUncondPower (p₁ : unitInterval) :
    Tendsto (twoGroupUncondPower 25 p₁ (0.05 : ℝ))
      atTop (nhds (twoGroupExactPower 25 p₁ (0.05 : ℝ))) := by
  refine tendsto_twoGroupUncondPower_exactPower 25 p₁ fun s hs ↦ ?_
  rcases le_or_gt 5 s with h5 | h4
  · exact (((strictAntiOn_twoGroupExceedanceReal 25).antitoneOn
      (by decide : 5 ≤ 25) hs h5).trans_lt case2_exceedance_five_lt).ne
  · exact (case2_exceedance_four_gt.trans_le ((strictAntiOn_twoGroupExceedanceReal 25).antitoneOn
        hs (by decide : 4 ≤ 25) (by omega))).ne'
end ConvergenceToExactPower

end Papers.arxiv_2605_03886

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Mathlib.Data.List.Lex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Choose.Factorization

/-!
# Bernard–Letac Sampling and Kummer Carry Algorithms

Formalization of Section 2 (Algorithms 1–2, `prop:alg1-complexity`, `thm:alg2-correct`) of
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel), plus DP box and value bounds for `prop:per-step`.

## Main declarations

- `algKummerBound`, `algKummerRun`, `algKummer`, `algKummerSteps`, `algKummer_eq_padicValNat`,
  `prop_alg1_complexity`: Algorithm 1 (`alg:kummer`), carry invariant, complexity, stability.
- `algFairsampleStops`, `dpAvoidingCount`, `avoidingRankFrom`, `avoidingRank`,
  `avoidingOrderIso`, `avoidingPath_of_hittingTime_coe`, `algFairsampleOutcome`,
  `thm_alg2_correct`: Algorithm 2 (`alg:fairsample`), backward DP, box/value bounds
  (`prop:per-step`), lexicographical rank, and `m`-way fairness.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):
- L268–299 (`prop:alg1-complexity`, `alg:kummer`), L305–340 & L656–663 (`thm:alg2-correct`,
  `alg:fairsample`, `prop:per-step`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

section FinsuppHelpers
variable {I : Type*}

private lemma unitVec_le_iff_mem_support {x : I →₀ ℕ} {i : I} :
    unitVec i ≤ x ↔ i ∈ x.support := by
  classical
  refine ⟨fun h ↦ Finsupp.mem_support_iff.mpr (by have := h i; simp at this; omega), fun hi j ↦ ?_⟩
  rw [unitVec_apply]; split_ifs with hij
  · subst hij; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  · exact Nat.zero_le _

private lemma sub_add_eq_sub_sub_finsupp (a b c : I →₀ ℕ) : a - (b + c) = a - b - c := by
  ext j; simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply]; omega

private lemma add_unitVec_le {S v : I →₀ ℕ} {i : I} (hle : v ≤ S) (hi : i ∈ (S - v).support) :
    v + unitVec i ≤ S := fun j ↦ by
  have := (unitVec_le_iff_mem_support.mpr hi) j; have := hle j
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply] at *; omega

private lemma padicValNat_eq_factorization' {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp.out]

end FinsuppHelpers

/-! ### Algorithm 1: Kummer-carry computation of `v_p(c(x))` -/

section Algorithm1
variable {I : Type*}

/-- Horizon `D = Nat.log p (x.support.sup x) + 1` in Algorithm 1 (`alg:kummer`). -/
def algKummerBound (p : ℕ) (x : I →₀ ℕ) : ℕ := Nat.log p (x.support.sup x) + 1
/-- Definitional unfolding of `algKummerBound`. -/
lemma algKummerBound_def (p : ℕ) (x : I →₀ ℕ) :
    algKummerBound p x = Nat.log p (x.support.sup x) + 1 := by rfl

private def algKummerLoopAux (p : ℕ) (x : I →₀ ℕ) (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, val, steps => (val, steps)
  | fuel + 1, α, carry, val, steps => if α ≤ D ∨ 0 < carry then
      let q := (carry + ∑ i ∈ x.support, baseDigit p α (x i)) / p
      algKummerLoopAux p x D fuel (α + 1) q (val + q) (steps + 1)
    else (val, steps)

/-- Executable runner of Algorithm 1 (`alg:kummer`), returning `(val, steps)`. -/
def algKummerRun (p : ℕ) (x : I →₀ ℕ) : ℕ × ℕ :=
  let D := algKummerBound p x
  algKummerLoopAux p x D (D + Nat.log p x.support.card + 3) 0 0 0 0
/-- Output valuation computed by Algorithm 1 (`alg:kummer`). -/
def algKummer (p : ℕ) (x : I →₀ ℕ) : ℕ := (algKummerRun p x).1
/-- Number of loop iterations executed by Algorithm 1 (`alg:kummer`). -/
def algKummerSteps (p : ℕ) (x : I →₀ ℕ) : ℕ := (algKummerRun p x).2
/-- Projection identity `algKummerRun p x = (algKummer p x, algKummerSteps p x)`. -/
lemma algKummerRun_def (p : ℕ) (x : I →₀ ℕ) :
    algKummerRun p x = (algKummer p x, algKummerSteps p x) := by rfl
/-- Definitional unfolding of `algKummer`. -/
lemma algKummer_def (p : ℕ) (x : I →₀ ℕ) : algKummer p x = (algKummerRun p x).1 := by rfl
/-- Definitional unfolding of `algKummerSteps`. -/
lemma algKummerSteps_def (p : ℕ) (x : I →₀ ℕ) :
    algKummerSteps p x = (algKummerRun p x).2 := by rfl

/-- Carry invariant: for `2 ≤ p`, every incoming carry satisfies `carry ≤ x.support.card`. -/
lemma kummerCarryIn_le_card_support {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) :
    ∀ α : ℕ, kummerCarryIn p x α ≤ x.support.card
  | 0 => by simp
  | α + 1 => by
    rw [kummerCarryIn_succ]
    have hsum : ∑ i ∈ x.support, baseDigit p α (x i) ≤ x.support.card * (p - 1) :=
      (Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (baseDigit_lt (by omega) α (x i))).trans_eq
        (by simp)
    exact Nat.div_le_of_le_mul ((Nat.add_le_add (kummerCarryIn_le_card_support hp x α)
      hsum).trans_eq (by nlinarith [show 1 + (p - 1) = p by omega]))

/-- Past `algKummerBound p x`, every coordinate has `baseDigit p α (x i) = 0`. -/
lemma baseDigit_eq_zero_of_ge_algKummerBound {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ)
    {α : ℕ} (hα : algKummerBound p x ≤ α) (i : I) : baseDigit p α (x i) = 0 := by
  classical
  have hle : x i ≤ x.support.sup x := if hi : i ∈ x.support then Finset.le_sup hi
    else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  have hlt : x i < p ^ α := hle.trans_lt
    ((Nat.lt_pow_succ_log_self (by omega) _).trans_le (Nat.pow_le_pow_right (by omega) hα))
  rw [baseDigit_def, Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma kummerCarryIn_add_of_ge_bound {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (k : ℕ) :
    kummerCarryIn p x (algKummerBound p x + 1 + k) =
      kummerCarryIn p x (algKummerBound p x + 1) / p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show algKummerBound p x + 1 + (k + 1) = (algKummerBound p x + 1 + k) + 1 by omega,
      kummerCarryIn_succ, Finset.sum_eq_zero fun i _ ↦
        baseDigit_eq_zero_of_ge_algKummerBound hp x (by omega) i,
      add_zero, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- Zero carry survives at or past `algKummerBound p x + 1 + Nat.log p x.support.card + 1`. -/
lemma kummerCarryIn_eq_zero_past_bound {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ)
    {α : ℕ} (hα : algKummerBound p x + 1 + (Nat.log p x.support.card + 1) ≤ α) :
    kummerCarryIn p x α = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hα
  have h0 : kummerCarryIn p x (algKummerBound p x + 1 + (Nat.log p x.support.card + 1)) = 0 := by
    rw [kummerCarryIn_add_of_ge_bound hp]
    exact Nat.div_eq_of_lt ((kummerCarryIn_le_card_support hp x _).trans_lt
      (Nat.lt_pow_succ_log_self (by omega) _))
  clear hα; induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [← add_assoc, kummerCarryIn_succ, ih, zero_add, Finset.sum_eq_zero fun i _ ↦
      baseDigit_eq_zero_of_ge_algKummerBound hp x (by omega) i, Nat.zero_div]

private lemma algKummerLoopAux_spec (p : ℕ) (x : I →₀ ℕ) (D s : ℕ)
    (hs_gt : D < s) (hs_zero : kummerCarryIn p x s = 0)
    (hs_min : ∀ m < s, m ≤ D ∨ 0 < kummerCarryIn p x m) :
    ∀ k fuel m, m + k = s → k + 1 ≤ fuel →
      algKummerLoopAux p x D fuel m (kummerCarryIn p x m)
          (∑ β ∈ Finset.range m, kummerCarry p x β) m =
        (∑ β ∈ Finset.range s, kummerCarry p x β, s)
  | 0, fuel, m, hm, hfuel => by
    obtain rfl : m = s := by omega
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    rw [show f + (0 + 1) = f.succ by omega, algKummerLoopAux.eq_2]
    simp [show ¬ (m ≤ D ∨ 0 < kummerCarryIn p x m) by omega]
  | k + 1, fuel, m, hm, hfuel => by
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    rw [show f + (k + 1 + 1) = (f + (k + 1)).succ by omega, algKummerLoopAux.eq_2]
    simp only [hs_min m (by omega), ↓reduceIte]
    have ih := algKummerLoopAux_spec p x D s hs_gt hs_zero hs_min k (f + (k + 1)) (m + 1)
      (by omega) (by omega)
    have hcol : (kummerCarryIn p x m + ∑ i ∈ x.support, baseDigit p m (x i)) / p =
        kummerCarry p x m := by rw [kummerCarry_def, kummerCarryIn_succ]
    rw [Finset.sum_range_succ, ← kummerCarry_def] at ih; rwa [hcol]

/-- Exact output and step-count characterization of `algKummerRun`. -/
theorem algKummerRun_eq {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) :
    ∃ s ≤ algKummerBound p x + 1 + (Nat.log p x.support.card + 1),
      algKummerRun p x = (∑ β ∈ Finset.range s, kummerCarry p x β, s) ∧
        ∀ β ≥ s, kummerCarry p x β = 0 := by
  classical
  let D := algKummerBound p x
  have hbd := kummerCarryIn_eq_zero_past_bound hp x
    (α := D + 1 + (Nat.log p x.support.card + 1)) le_rfl
  have hex : ∃ m : ℕ, D < m ∧ kummerCarryIn p x m = 0 := ⟨_, by omega, hbd⟩
  let s := Nat.find hex; have hs_spec := Nat.find_spec hex
  have hs_le : s ≤ D + 1 + (Nat.log p x.support.card + 1) := Nat.find_le ⟨by omega, hbd⟩
  have hs_min : ∀ m < s, m ≤ D ∨ 0 < kummerCarryIn p x m := fun m hm ↦ by
    by_contra hnot; push Not at hnot
    exact Nat.find_min hex hm ⟨hnot.1, Nat.eq_zero_of_le_zero (by omega)⟩
  refine ⟨s, hs_le, ?_, fun β hβ ↦ ?_⟩
  · rw [algKummerRun]; simpa using algKummerLoopAux_spec p x D s hs_spec.1 hs_spec.2 hs_min s
      (D + Nat.log p x.support.card + 3) 0 (zero_add s) (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hβ; rw [kummerCarry_def]
    suffices ∀ m, kummerCarryIn p x (s + m) = 0 from this (k + 1)
    intro m; induction m with
    | zero => simpa using hs_spec.2
    | succ m ih =>
      rw [← add_assoc, kummerCarryIn_succ, ih, zero_add, Finset.sum_eq_zero fun i _ ↦
        baseDigit_eq_zero_of_ge_algKummerBound hp x (by have := hs_spec.1; omega) i, Nat.zero_div]

/-- Step count bound for Algorithm 1 (`alg:kummer`). -/
theorem algKummerSteps_le {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) :
    algKummerSteps p x ≤ algKummerBound p x + 2 + Nat.log p x.support.card := by
  obtain ⟨s, hs_le, hrun, _⟩ := algKummerRun_eq hp x; rw [algKummerSteps_def, hrun]; dsimp; omega

/-- Correctness of Algorithm 1 (`alg:kummer`): `algKummer p x = padicValNat p (c(x))`. -/
theorem algKummer_eq_padicValNat {p : ℕ} [hp : Fact p.Prime] (x : I →₀ ℕ) :
    algKummer p x = padicValNat p (multinomialCoeff x) := by
  obtain ⟨s, _, hrun, hzero⟩ := algKummerRun_eq hp.out.two_le x
  rw [algKummer_def, hrun]; dsimp; rw [thm_kummer, tsum_eq_sum]
  exact fun β hβ ↦ hzero β (not_lt.mp (Finset.mem_range.not.mp hβ))

/-- Complexity and correctness of Algorithm 1 (`prop:alg1-complexity`). -/
theorem prop_alg1_complexity {p : ℕ} [hp : Fact p.Prime] [Fintype I] (x : I →₀ ℕ) :
    algKummer p x = padicValNat p (multinomialCoeff x) ∧
      algKummerSteps p x * Fintype.card I ≤
        Fintype.card I * (Nat.log p (Finset.univ.sup x) + Nat.log p (Fintype.card I) + 3) := by
  refine ⟨algKummer_eq_padicValNat x, ?_⟩
  have hsteps := algKummerSteps_le hp.out.two_le x
  have hlog1 := Nat.log_mono_right (b := p)
    (Finset.sup_mono (f := x) (Finset.subset_univ x.support))
  have hlog2 := Nat.log_mono_right (b := p) (Finset.card_le_univ x.support)
  rw [algKummerBound_def] at hsteps; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

/-- Incremental carry-update stability: once incoming carries for `x + unitVec a` and `x` match at
`α₀` past `x a + 1`, all outgoing carries from `α₀` onward coincide. -/
theorem kummerCarry_add_unitVec_eq_of_carryIn_eq {p : ℕ} (x : I →₀ ℕ) (a : I) {α₀ : ℕ}
    (hdig : x a + 1 < p ^ α₀)
    (hmatch : kummerCarryIn p (x + unitVec a) α₀ = kummerCarryIn p x α₀) :
    ∀ β ≥ α₀, kummerCarry p (x + unitVec a) β = kummerCarry p x β := by
  classical
  have hcol : ∀ α ≥ α₀, ∑ i ∈ (x + unitVec a).support, baseDigit p α ((x + unitVec a) i) =
      ∑ i ∈ x.support, baseDigit p α (x i) := fun α hα ↦ by
    have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · rcases Nat.eq_zero_or_pos α₀ with rfl | _ <;> simp_all
      · exact hpos
    have hlt : x a + 1 < p ^ α := hdig.trans_le (Nat.pow_le_pow_right hp_pos hα)
    have hsub' : (x + unitVec a).support ⊆ insert a x.support := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, unitVec_apply] at hi
      by_cases hia : a = i
      · subst hia; exact Finset.mem_insert_self _ _
      · simp only [hia, ↓reduceIte, add_zero] at hi
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hi)
    rw [Finset.sum_subset hsub' fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi],
      Finset.sum_subset (Finset.subset_insert a x.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hia : a = i
    · subst hia; simp [baseDigit_def, Nat.div_eq_of_lt hlt,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.le_succ _) hlt)]
    · simp [hia]
  suffices h : ∀ k : ℕ, kummerCarryIn p (x + unitVec a) (α₀ + k) = kummerCarryIn p x (α₀ + k) by
    intro β hβ; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hβ
    rw [kummerCarry_def, kummerCarry_def, show α₀ + k + 1 = α₀ + (k + 1) by omega]; exact h (k + 1)
  intro k; induction k with
  | zero => simpa using hmatch
  | succ k ih => rw [← add_assoc, kummerCarryIn_succ, kummerCarryIn_succ, ih, hcol _ (by omega)]

/-- Carries for `x` and `x + unitVec a` vanish past `Nat.log p (monWeight x + 1)`. -/
theorem kummerCarry_add_unitVec_eq_zero_of_le {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (a : I)
    {α : ℕ} (hα : Nat.log p (monWeight x + 1) ≤ α) :
    kummerCarry p (x + unitVec a) α = 0 ∧ kummerCarry p x α = 0 := by
  have hlt : monWeight (x + unitVec a) < p ^ (α + 1) := by
    rw [monWeight_add, monWeight_unitVec]
    exact (Nat.lt_pow_succ_log_self (by omega) _).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨kummerCarry_eq_zero_of_lt hp hlt,
    kummerCarry_eq_zero_of_lt hp (by rw [monWeight_add, monWeight_unitVec] at hlt; omega)⟩

/-- Valuation after incrementing by `unitVec a` sums carries over `≤ log_p(|x| + 1) + 1`
columns. -/
theorem padicValNat_add_unitVec_eq_sum_range {p : ℕ} [hp : Fact p.Prime] (x : I →₀ ℕ) (a : I) :
    padicValNat p (multinomialCoeff (x + unitVec a)) =
      ∑ α ∈ Finset.range (Nat.log p (monWeight x + 1) + 1), kummerCarry p (x + unitVec a) α := by
  rw [thm_kummer, tsum_eq_sum]; intro α hα; rw [Finset.mem_range, not_lt] at hα
  exact (kummerCarry_add_unitVec_eq_zero_of_le hp.out.two_le x a (by omega)).1

end Algorithm1

/-! ### Algorithm 2, dynamic program, box bounds, and fairness -/

section Algorithm2
variable {I : Type*}

/-- Stopping condition in Algorithm 2 (`alg:fairsample`). -/
def algFairsampleStops (m : ℕ) (x : I →₀ ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, m.factorization p ≤ algKummer p x
/-- Definitional unfolding of `algFairsampleStops`. -/
lemma algFairsampleStops_def (m : ℕ) (x : I →₀ ℕ) :
    algFairsampleStops m x ↔ ∀ p ∈ m.primeFactors, m.factorization p ≤ algKummer p x := by rfl

/-- For `1 ≤ m`, `algFairsampleStops m x ↔ x ∈ Hm I m`. -/
@[simp, grind =] theorem algFairsampleStops_iff_mem_Hm {m : ℕ} (hm : 1 ≤ m) (x : I →₀ ℕ) :
    algFairsampleStops m x ↔ x ∈ Hm I m := by
  rw [algFairsampleStops_def, mem_Hm, ← Nat.factorization_le_iff_dvd (by omega)
    (multinomialCoeff_pos x).ne']
  refine ⟨fun h p ↦ ?_, fun h p hp ↦ ?_⟩
  · by_cases hp0 : m.factorization p = 0
    · simp [hp0]
    · have hm_mem := Finsupp.mem_support_iff.mpr hp0
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hm_mem⟩
      simpa [algKummer_eq_padicValNat, padicValNat_eq_factorization'] using h p hm_mem
  · have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [algKummer_eq_padicValNat, padicValNat_eq_factorization']; exact h p

private noncomputable def dpAvoidingCountAux (E : Set (I →₀ ℕ)) (S : I →₀ ℕ) :
    ℕ → (I →₀ ℕ) → ℕ
  | 0, v => by classical exact if v = S then 1 else 0
  | rem + 1, v => by
    classical exact if ¬ v ≤ S then 0 else if v = S then 1 else if v ∈ E then 0 else
      ∑ i ∈ (S - v).support, dpAvoidingCountAux E S rem (v + unitVec i)

/-- Backward dynamic program `A(v)` in Algorithm 2 (`alg:fairsample`), counting paths from `v`
to `S` avoiding `E \ {S}` (`0` outside `[0, S]`). -/
noncomputable def dpAvoidingCount (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ) : ℕ :=
  dpAvoidingCountAux E S (monWeight S - monWeight v) v

/-- Outside `[0, S]`, `dpAvoidingCount E S v = 0`. -/
lemma dpAvoidingCount_of_not_le (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ} (hle : ¬ v ≤ S) :
    dpAvoidingCount E S v = 0 := by
  classical
  rw [dpAvoidingCount]; cases h : monWeight S - monWeight v with
  | zero => rw [dpAvoidingCountAux.eq_1]; simp [show v ≠ S from fun heq ↦ hle (heq ▸ le_rfl)]
  | succ _ => rw [dpAvoidingCountAux.eq_2]; simp [hle]

/-- At `v = S`, `dpAvoidingCount E S S = 1`. -/
@[simp, grind =] lemma dpAvoidingCount_self (E : Set (I →₀ ℕ)) (S : I →₀ ℕ) :
    dpAvoidingCount E S S = 1 := by
  classical
  rw [dpAvoidingCount, Nat.sub_self, dpAvoidingCountAux.eq_1]; simp

/-- At `v < S` with `v ∈ E`, `dpAvoidingCount E S v = 0`. -/
lemma dpAvoidingCount_of_mem {E : Set (I →₀ ℕ)} {S v : I →₀ ℕ} (hlt : v < S) (hvE : v ∈ E) :
    dpAvoidingCount E S v = 0 := by
  classical
  have hw := monWeight_lt_of_lt hlt
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : monWeight S - monWeight v ≠ 0)
  rw [dpAvoidingCount, hr, dpAvoidingCountAux.eq_2]; simp [hlt.le, hlt.ne, hvE]

private lemma monWeight_sub_add_unitVec {S v : I →₀ ℕ} {i : I} {n : ℕ}
    (hi : i ∈ (S - v).support) (hn : monWeight (S - v) = n + 1) :
    monWeight (S - (v + unitVec i)) = n := by
  have hwt := congrArg monWeight (tsub_add_cancel_of_le (unitVec_le_iff_mem_support.mpr hi))
  rw [monWeight_add, monWeight_unitVec, hn] at hwt; rw [sub_add_eq_sub_sub_finsupp]; omega

/-- Backward DP recurrence for `dpAvoidingCount` on `[0, S]`. -/
lemma dpAvoidingCount_rec (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ} (hle : v ≤ S) :
    dpAvoidingCount E S v = by
      classical exact if v = S then 1 else if v ∈ E then 0 else
        ∑ i ∈ (S - v).support, dpAvoidingCount E S (v + unitVec i) := by
  classical
  by_cases hv : v = S
  · subst hv; simp
  · have hw := monWeight_lt_of_lt (lt_of_le_of_ne hle hv)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : monWeight S - monWeight v ≠ 0)
    rw [dpAvoidingCount, hr, dpAvoidingCountAux.eq_2]
    simp only [hle, not_true_eq_false, ↓reduceIte, hv]; split_ifs with hvE
    · rfl
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := add_unitVec_le hle hi
      rw [dpAvoidingCount, show monWeight S - monWeight (v + unitVec i) = r by
        rw [monWeight_add, monWeight_unitVec]; omega]

/-- Definitional recurrence of `dpAvoidingCount` on `I →₀ ℕ`. -/
lemma dpAvoidingCount_def (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ) :
    dpAvoidingCount E S v = by
      classical exact if ¬ v ≤ S then 0 else if v = S then 1 else if v ∈ E then 0 else
        ∑ i ∈ (S - v).support, dpAvoidingCount E S (v + unitVec i) := by
  classical
  by_cases hle : v ≤ S <;> simp [hle, dpAvoidingCount_rec, dpAvoidingCount_of_not_le]

/-- Equivalence of `dpAvoidingCount` recurrence with summing over `S.support`. -/
lemma dpAvoidingCount_eq_sum_support (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ} (hle : v ≤ S) :
    dpAvoidingCount E S v = by
      classical exact if v = S then 1 else if v ∈ E then 0 else
        ∑ i ∈ S.support,
          if v + unitVec i ≤ S then dpAvoidingCount E S (v + unitVec i) else 0 := by
  classical
  rw [dpAvoidingCount_rec E hle]; split_ifs with hv hvE <;> try rfl
  have hsub : (S - v).support ⊆ S.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; rw [Finsupp.mem_support_iff]; omega
  have hc : ∑ i ∈ (S - v).support, dpAvoidingCount E S (v + unitVec i) =
      ∑ i ∈ (S - v).support,
        if v + unitVec i ≤ S then dpAvoidingCount E S (v + unitVec i) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [add_unitVec_le hle hi]
  rw [hc]; refine Finset.sum_subset hsub fun i _ hi ↦ ?_
  have hnot : ¬ v + unitVec i ≤ S := fun hli ↦ hi <| by
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]; have := hli i; simp [unitVec_apply] at this
    omega
  simp [hnot]

private def PathFrom (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ) : Type _ :=
  {u : List I // wordCounts u = S - v ∧ ∀ k < u.length, v + wordCounts (u.take k) ∉ E \ {S}}

private lemma finite_pathFrom (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ) : Finite (PathFrom E S v) :=
  have := finite_wordCounts_eq (S - v)
  Finite.of_injective (fun u : PathFrom E S v ↦ (⟨u.1, u.2.1⟩ : {u // wordCounts u = S - v}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {u // wordCounts u = S - v} → List I) h)

/-- `dpAvoidingCount E S v` equals the number of paths from `v` to `S` avoiding `E \ {S}`. -/
theorem dpAvoidingCount_eq_card (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ} (hle : v ≤ S) :
    dpAvoidingCount E S v =
      Nat.card {u : List I //
        wordCounts u = S - v ∧ ∀ k < u.length, v + wordCounts (u.take k) ∉ E \ {S}} := by
  classical
  change dpAvoidingCount E S v = Nat.card (PathFrom E S v)
  suffices h : ∀ n v, v ≤ S → monWeight (S - v) = n →
      dpAvoidingCount E S v = Nat.card (PathFrom E S v) from h (monWeight (S - v)) v hle rfl
  intro n; induction n with
  | zero =>
    intro v hv hn; obtain rfl : v = S :=
      le_antisymm hv (tsub_eq_zero_iff_le.mp ((monWeight_eq_zero_iff _).mp hn))
    have : Unique (PathFrom E v v) :=
      { default := ⟨[], by simp, fun k hk ↦ by simp at hk⟩
        uniq := fun ⟨u, hu, _⟩ ↦ Subtype.ext (List.eq_nil_of_length_eq_zero
          (by rw [← monWeight_wordCounts u, hu, tsub_self, monWeight_zero])) }
    rw [dpAvoidingCount_self, Nat.card_unique]
  | succ n ih =>
    intro v hv hn; have hv_ne : v ≠ S := by rintro rfl; simp at hn
    rw [dpAvoidingCount_rec E hv]; simp only [hv_ne, ↓reduceIte]; split_ifs with hvE
    · have : IsEmpty (PathFrom E S v) := ⟨fun ⟨u, hu, hav⟩ ↦ by
        have h0 := hav 0 (by rw [← monWeight_wordCounts u, hu, hn]; exact Nat.succ_pos n)
        rw [List.take_zero, wordCounts_nil, add_zero] at h0; exact h0 ⟨hvE, hv_ne⟩⟩
      rw [Nat.card_congr (Equiv.equivEmpty _), Nat.card_eq_fintype_card, Fintype.card_empty]
    · have := finite_pathFrom E S v
      have : ∀ i : (S - v).support, Finite (PathFrom E S (v + unitVec i.1)) :=
        fun _ ↦ finite_pathFrom E S _
      let _ := Fintype.ofFinite (PathFrom E S v)
      let _ := fun i : (S - v).support ↦ Fintype.ofFinite (PathFrom E S (v + unitVec i.1))
      have heqv : PathFrom E S v ≃ Σ i : (S - v).support, PathFrom E S (v + unitVec i.1) :=
        { toFun := fun ⟨u, hu, hav⟩ ↦
            have hune : u ≠ [] := by rintro rfl; have h := congrArg monWeight hu; simp [hn] at h
            have hcons : u.head hune :: u.tail = u := List.cons_head_tail hune
            have hadd : unitVec (u.head hune) + wordCounts u.tail = S - v := by
              rw [← wordCounts_cons, hcons, hu]
            ⟨⟨u.head hune, unitVec_le_iff_mem_support.mp (by rw [← hadd]; exact le_self_add)⟩,
              ⟨u.tail, by dsimp only; rw [sub_add_eq_sub_sub_finsupp, ← hadd, add_tsub_cancel_left],
              fun k hk ↦ by
                have htake : u.take (k + 1) = u.head hune :: u.tail.take k := by
                  conv_lhs => rw [← hcons]; exact List.take_succ_cons
                have hbad := hav (k + 1) (by rw [← hcons, List.length_cons]; omega)
                rwa [htake, wordCounts_cons, ← add_assoc] at hbad⟩⟩
          invFun := fun ⟨⟨i, hi⟩, ⟨t, ht, hav⟩⟩ ↦
            ⟨i :: t, by rw [wordCounts_cons, ht, sub_add_eq_sub_sub_finsupp]
                        exact add_tsub_cancel_of_le (unitVec_le_iff_mem_support.mpr hi),
            fun k hk ↦ match k with
              | 0 => by rw [List.take_zero, wordCounts_nil, add_zero]; exact fun hm ↦ hvE hm.1
              | k + 1 => by rw [List.take_succ_cons, wordCounts_cons, ← add_assoc]
                            exact hav k (Nat.lt_of_succ_lt_succ (by simpa using hk))⟩
          left_inv := fun ⟨u, hu, _⟩ ↦ Subtype.ext (List.cons_head_tail (by
            rintro rfl; have h := congrArg monWeight hu; simp [hn] at h))
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
      rw [Finset.sum_coe_sort (S - v).support (fun i ↦ Nat.card (PathFrom E S (v + unitVec i)))]
      exact Finset.sum_congr rfl fun i hi ↦
        ih _ (add_unitVec_le hv hi) (monWeight_sub_add_unitVec hi hn)

/-- At `v = 0`, `dpAvoidingCount E S 0 = avoidingCount E S`. -/
@[simp, grind =] theorem dpAvoidingCount_zero_eq_avoidingCount (E : Set (I →₀ ℕ)) (S : I →₀ ℕ) :
    dpAvoidingCount E S 0 = avoidingCount E S := by
  rw [dpAvoidingCount_eq_card E (zero_le (a := S)), avoidingCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by simp [isAvoidingPath_def])

/-- When no state in `[v, S)` lies in `E`, `dpAvoidingCount E S v = multinomialCoeff (S - v)`. -/
theorem dpAvoidingCount_eq_multinomialCoeff_of_avoiding {E : Set (I →₀ ℕ)} {S v : I →₀ ℕ}
    (hle : v ≤ S) (havoid : ∀ u, v ≤ u → u < S → u ∉ E) :
    dpAvoidingCount E S v = multinomialCoeff (S - v) := by
  rw [dpAvoidingCount_eq_card E hle, ← card_wordCounts_eq_multinomialCoeff (S - v)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦
    ⟨And.left, fun hu ↦ ⟨hu, fun k hk ⟨hkE, _⟩ ↦ ?_⟩⟩)
  have htake : wordCounts (u.take k) + wordCounts (u.drop k) = S - v := by
    rw [← wordCounts_append, List.take_append_drop, hu]
  have hle_S : v + wordCounts (u.take k) ≤ S := fun j ↦ by
    have h1 := congrArg (fun f : I →₀ ℕ ↦ f j) htake; have h2 := hle j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply] at *; omega
  refine havoid (v + wordCounts (u.take k)) le_self_add (lt_of_le_of_ne hle_S fun heq ↦ ?_) hkE
  have hwt := congrArg monWeight heq; have hwtS := congrArg monWeight (add_tsub_cancel_of_le hle)
  rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hk.le] at hwt
  have hwt_u : monWeight (S - v) = u.length := by rw [← hu, monWeight_wordCounts]
  rw [monWeight_add] at hwtS; omega

/-- Cardinality of the DP box `[0, S]`: `Nat.card {v // v ≤ S} = ∏ i ∈ S.support, (S i + 1)`. -/
theorem card_box_eq (S : I →₀ ℕ) :
    Nat.card {v : I →₀ ℕ // v ≤ S} = ∏ i ∈ S.support, (S i + 1) := by
  classical
  have heqv : {v : I →₀ ℕ // v ≤ S} ≃ ∀ i : S.support, Fin (S i.1 + 1) :=
    { toFun := fun ⟨v, hv⟩ i ↦ ⟨v i.1, Nat.lt_succ_of_le (hv i.1)⟩
      invFun := fun g ↦ ⟨Finsupp.onFinset S.support
        (fun i ↦ if hi : i ∈ S.support then (g ⟨i, hi⟩).1 else 0)
        (fun i hi ↦ by by_contra hnot; simp [hnot] at hi), fun i ↦ by
          rw [Finsupp.onFinset_apply]; split_ifs with hi
          · exact Nat.le_of_lt_succ (g ⟨i, hi⟩).isLt
          · exact Nat.zero_le _⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext i; rw [Finsupp.onFinset_apply]; split_ifs with hi
        · rfl
        · exact (Nat.eq_zero_of_le_zero ((Finsupp.notMem_support_iff.mp hi) ▸ hv i)).symm
      right_inv := fun g ↦ by ext ⟨i, hi⟩; simp only [Finsupp.onFinset_apply, hi, ↓reduceDIte] }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]; exact Finset.prod_coe_sort S.support (fun i ↦ S i + 1)

/-- DP cell value bound (`prop:per-step`): `dpAvoidingCount E S v ≤ S.support.card ^ |S - v|`. -/
theorem dpAvoidingCount_le_pow (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ} (hle : v ≤ S) :
    dpAvoidingCount E S v ≤ S.support.card ^ monWeight (S - v) := by
  classical
  suffices h : ∀ n v, v ≤ S → monWeight (S - v) = n →
      dpAvoidingCount E S v ≤ S.support.card ^ n from h (monWeight (S - v)) v hle rfl
  intro n; induction n with
  | zero => intro v hv hn; obtain rfl : v = S :=
      le_antisymm hv (tsub_eq_zero_iff_le.mp ((monWeight_eq_zero_iff _).mp hn)); simp
  | succ n ih =>
    intro v hv hn; have hv_ne : v ≠ S := by rintro rfl; simp at hn
    rw [dpAvoidingCount_rec E hv]; simp only [hv_ne, ↓reduceIte]; split_ifs with hvE
    · exact Nat.zero_le _
    · have hsub : (S - v).support ⊆ S.support := fun i hi ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; rw [Finsupp.mem_support_iff]; omega
      calc ∑ i ∈ (S - v).support, dpAvoidingCount E S (v + unitVec i)
          ≤ ∑ _i ∈ (S - v).support, S.support.card ^ n := Finset.sum_le_sum fun i hi ↦
            ih _ (add_unitVec_le hv hi) (monWeight_sub_add_unitVec hi hn)
        _ ≤ S.support.card * S.support.card ^ n := by
            simpa using Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = S.support.card ^ (n + 1) := by rw [pow_succ']

/-- On finite `I`, every DP value satisfies `dpAvoidingCount E S v ≤ (Fintype.card I) ^ |S|`. -/
theorem dpAvoidingCount_le_fintype_pow [Fintype I] (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ}
    (hle : v ≤ S) : dpAvoidingCount E S v ≤ Fintype.card I ^ monWeight S := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with h0 | hpos
  · have := Fintype.card_eq_zero_iff.mp h0; have hS0 : S = 0 := by ext i; exact isEmptyElim i
    have hv0 : v = 0 := le_antisymm (hS0 ▸ hle) (zero_le (a := v)); subst hS0 hv0; simp
  · exact (dpAvoidingCount_le_pow E hle).trans
      ((Nat.pow_le_pow_left (Finset.card_le_univ _) _).trans
      (Nat.pow_le_pow_right hpos (monWeight_le_of_le tsub_le_self)))

/-- Auxiliary lexicographical rank starting from state `v` toward `S` (line 11 of
`alg:fairsample`). -/
noncomputable def avoidingRankFrom [LinearOrder I] (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ) :
    List I → ℕ
  | [] => 0
  | a :: u =>
    (by classical exact ∑ b ∈ (S - v).support with b < a, dpAvoidingCount E S (v + unitVec b)) +
      avoidingRankFrom E S (v + unitVec a) u
/-- `avoidingRankFrom` on `[]` is `0`. -/
@[simp, grind =] lemma avoidingRankFrom_nil [LinearOrder I] (E : Set (I →₀ ℕ))
    (S v : I →₀ ℕ) : avoidingRankFrom E S v [] = 0 := by rfl
/-- Step recurrence for `avoidingRankFrom`. -/
@[simp] lemma avoidingRankFrom_cons [LinearOrder I] (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ)
    (a : I) (u : List I) : avoidingRankFrom E S v (a :: u) =
      (by classical
        exact ∑ b ∈ (S - v).support with b < a, dpAvoidingCount E S (v + unitVec b)) +
        avoidingRankFrom E S (v + unitVec a) u := by rfl
/-- Lexicographical rank `r` of `w : List I` among `E`-avoiding paths to `wordCounts w`. -/
noncomputable def avoidingRank [LinearOrder I] (E : Set (I →₀ ℕ)) (w : List I) : ℕ :=
  avoidingRankFrom E (wordCounts w) 0 w
/-- Definitional unfolding of `avoidingRank`. -/
lemma avoidingRank_def [LinearOrder I] (E : Set (I →₀ ℕ)) (w : List I) :
    avoidingRank E w = avoidingRankFrom E (wordCounts w) 0 w := by rfl

private lemma avoidingRankFrom_eq_sum [LinearOrder I] (E : Set (I →₀ ℕ)) (S v : I →₀ ℕ)
    (u : List I) :
    avoidingRankFrom E S v u = by
      classical exact ∑ t : Fin u.length,
        ∑ b ∈ (S - (v + wordCounts (u.take t.1))).support with b < u[t.1],
          dpAvoidingCount E S (v + wordCounts (u.take t.1) + unitVec b) := by
  classical
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    let g : Fin (u.length + 1) → ℕ := fun t ↦
      ∑ b ∈ (S - (v + wordCounts ((a :: u).take t.1))).support with b < (a :: u)[t.1],
        dpAvoidingCount E S (v + wordCounts ((a :: u).take t.1) + unitVec b)
    change avoidingRankFrom E S v (a :: u) = ∑ t : Fin (u.length + 1), g t
    rw [avoidingRankFrom_cons, Fin.sum_univ_succ g]
    simp only [g, Fin.val_zero, List.take_zero, wordCounts_nil, add_zero, List.getElem_cons_zero,
      Fin.val_succ, List.take_succ_cons, wordCounts_cons, List.getElem_cons_succ]
    congr 1; rw [ih (v + unitVec a)]; exact Finset.sum_congr rfl fun t _ ↦ by simp [add_assoc]

/-- Exact sum formula matching line 11 of Algorithm 2 (`alg:fairsample`). -/
theorem avoidingRank_eq_sum [LinearOrder I] (E : Set (I →₀ ℕ)) (w : List I) :
    avoidingRank E w = by
      classical exact ∑ t : Fin w.length,
        ∑ b ∈ (wordCounts w - wordCounts (w.take t.1)).support with b < w[t.1],
          dpAvoidingCount E (wordCounts w) (wordCounts (w.take t.1) + unitVec b) := by
  rw [avoidingRank_def, avoidingRankFrom_eq_sum]; simp only [zero_add]

private lemma sum_filter_lt_add_self_le [LinearOrder I] (s : Finset I) (f : I → ℕ)
    {a : I} (ha : a ∈ s) : (∑ b ∈ s with b < a, f b) + f a ≤ ∑ b ∈ s, f b := by
  have hsub : insert a (s.filter (· < a)) ⊆ s := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb' <;> [exact ha; exact (Finset.mem_filter.mp hb').1]
  have hsum := Finset.sum_le_sum_of_subset (f := f) hsub
  rwa [Finset.sum_insert (by simp), add_comm] at hsum

private lemma avoidingRankFrom_lt [LinearOrder I] (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ}
    (hle : v ≤ S) {u : List I} (hu : wordCounts u = S - v)
    (hav : ∀ k < u.length, v + wordCounts (u.take k) ∉ E \ {S}) :
    avoidingRankFrom E S v u < dpAvoidingCount E S v := by
  classical
  induction u generalizing v with
  | nil =>
    obtain rfl : v = S := le_antisymm hle (tsub_eq_zero_iff_le.mp (by simpa using hu.symm)); simp
  | cons a u ih =>
    have hv_ne : v ≠ S := by rintro rfl; simp at hu
    have hvE : v ∉ E := fun hm ↦ by
      have h0 := hav 0 (by simp); rw [List.take_zero, wordCounts_nil, add_zero] at h0
      exact h0 ⟨hm, hv_ne⟩
    have ha : a ∈ (S - v).support := unitVec_le_iff_mem_support.mp
      (by rw [← hu, wordCounts_cons]; exact le_self_add)
    have hih := ih (add_unitVec_le hle ha)
      (by rw [sub_add_eq_sub_sub_finsupp, ← hu, wordCounts_cons, add_tsub_cancel_left])
      fun k hk ↦ by
        have h1 := hav (k + 1) (by simp [hk])
        rwa [List.take_succ_cons, wordCounts_cons, ← add_assoc] at h1
    rw [avoidingRankFrom_cons, dpAvoidingCount_rec E hle]; simp only [hv_ne, ↓reduceIte, hvE]
    have := sum_filter_lt_add_self_le (S - v).support
      (fun b ↦ dpAvoidingCount E S (v + unitVec b)) ha; omega

private lemma avoidingRankFrom_strictMono_lex [LinearOrder I] (E : Set (I →₀ ℕ)) {S v : I →₀ ℕ}
    (hle : v ≤ S) {u₁ u₂ : List I} (hu₁ : wordCounts u₁ = S - v) (hu₂ : wordCounts u₂ = S - v)
    (hav₁ : ∀ k < u₁.length, v + wordCounts (u₁.take k) ∉ E \ {S})
    (hav₂ : ∀ k < u₂.length, v + wordCounts (u₂.take k) ∉ E \ {S})
    (hlex : List.Lex (· < ·) u₁ u₂) :
    avoidingRankFrom E S v u₁ < avoidingRankFrom E S v u₂ := by
  classical
  induction u₁ generalizing v u₂ with
  | nil => cases u₂ with
    | nil => cases hlex
    | cons _ _ => rw [← hu₁] at hu₂; have hwt := congrArg monWeight hu₂; simp at hwt
  | cons a₁ u₁ ih => cases u₂ with
    | nil => cases hlex
    | cons a₂ u₂ =>
      have ha₁ : a₁ ∈ (S - v).support := unitVec_le_iff_mem_support.mp
        (by rw [← hu₁, wordCounts_cons]; exact le_self_add)
      have h_wc : ∀ a u, wordCounts (a :: u) = S - v → wordCounts u = S - (v + unitVec a) :=
        fun a u hu ↦ by rw [sub_add_eq_sub_sub_finsupp, ← hu, wordCounts_cons, add_tsub_cancel_left]
      have h_av : ∀ a u, (∀ k < (a :: u).length, v + wordCounts ((a :: u).take k) ∉ E \ {S}) →
          ∀ k < u.length, (v + unitVec a) + wordCounts (u.take k) ∉ E \ {S} :=
        fun a u hav k hk ↦ by
          have h1 := hav (k + 1) (by simp [hk])
          rwa [List.take_succ_cons, wordCounts_cons, ← add_assoc] at h1
      cases hlex with
      | cons htail =>
        rw [avoidingRankFrom_cons, avoidingRankFrom_cons]
        exact Nat.add_lt_add_left (ih (add_unitVec_le hle ha₁) (h_wc a₁ u₁ hu₁)
          (h_wc a₁ u₂ hu₂) (h_av a₁ u₁ hav₁) (h_av a₁ u₂ hav₂) htail) _
      | rel ha_lt =>
        have hlt₁ := avoidingRankFrom_lt E (add_unitVec_le hle ha₁)
          (h_wc a₁ u₁ hu₁) (h_av a₁ u₁ hav₁)
        have hsub : insert a₁ ((S - v).support.filter (· < a₁)) ⊆
            (S - v).support.filter (· < a₂) := fun b hb ↦ by
          simp only [Finset.mem_insert, Finset.mem_filter] at hb ⊢
          rcases hb with rfl | ⟨hb_s, hb_lt⟩
          · exact ⟨ha₁, ha_lt⟩
          · exact ⟨hb_s, hb_lt.trans ha_lt⟩
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun b ↦ dpAvoidingCount E S (v + unitVec b)) hsub
        rw [Finset.sum_insert (by simp), add_comm] at hsum
        rw [avoidingRankFrom_cons, avoidingRankFrom_cons]; omega

/-- For any `E`-avoiding path `w` to `S`, `avoidingRank E w < avoidingCount E S`. -/
theorem avoidingRank_lt_avoidingCount [LinearOrder I] {E : Set (I →₀ ℕ)} {S : I →₀ ℕ}
    {w : List I} (hw : IsAvoidingPath E S w) : avoidingRank E w < avoidingCount E S := by
  rw [isAvoidingPath_def] at hw
  rw [avoidingRank_def, hw.1, ← dpAvoidingCount_zero_eq_avoidingCount]
  exact avoidingRankFrom_lt E (zero_le (a := S)) (by simp [hw.1]) fun k hk ↦ by
    simpa using hw.2 k hk

/-- `avoidingRank E` is strictly monotone wrt lexicographical order on `E`-avoiding paths to `S`.
-/
theorem avoidingRank_strictMono_lex [LinearOrder I] {E : Set (I →₀ ℕ)} {S : I →₀ ℕ}
    {w₁ w₂ : List I} (hw₁ : IsAvoidingPath E S w₁) (hw₂ : IsAvoidingPath E S w₂)
    (hlex : List.Lex (· < ·) w₁ w₂) : avoidingRank E w₁ < avoidingRank E w₂ := by
  rw [isAvoidingPath_def] at hw₁ hw₂; rw [avoidingRank_def, avoidingRank_def, hw₁.1, hw₂.1]
  exact avoidingRankFrom_strictMono_lex E (zero_le (a := S)) (by simp [hw₁.1]) (by simp [hw₂.1])
    (fun k hk ↦ by simpa using hw₁.2 k hk) (fun k hk ↦ by simpa using hw₂.2 k hk) hlex

/-- Lexicographical order-preserving equivalence `{w : List I // IsAvoidingPath E S w} ≃o
Fin (avoidingCount E S)`. -/
noncomputable def avoidingOrderIso [LinearOrder I] (E : Set (I →₀ ℕ)) (S : I →₀ ℕ) :
    {w : List I // IsAvoidingPath E S w} ≃o Fin (avoidingCount E S) := by
  classical
  have := finite_isAvoidingPath E S
  let _ := Fintype.ofFinite {w : List I // IsAvoidingPath E S w}
  let f : {w : List I // IsAvoidingPath E S w} → Fin (avoidingCount E S) :=
    fun w ↦ ⟨avoidingRank E w.1, avoidingRank_lt_avoidingCount w.2⟩
  have hmono : StrictMono f := fun w₁ w₂ hlt ↦ avoidingRank_strictMono_lex w₁.2 w₂.2 hlt
  have hcard : Fintype.card {w : List I // IsAvoidingPath E S w} =
      Fintype.card (Fin (avoidingCount E S)) := by
    rw [Fintype.card_fin, avoidingCount_def, Nat.card_eq_fintype_card]
  exact { toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hmono.injective, hcard⟩), map_rel_iff' := fun {_ _} ↦ hmono.le_iff_le }

/-- `avoidingOrderIso` sends `w` to `⟨avoidingRank E w.1, ...⟩`. -/
@[simp] lemma avoidingOrderIso_apply [LinearOrder I] (E : Set (I →₀ ℕ)) (S : I →₀ ℕ)
    (w : {w : List I // IsAvoidingPath E S w}) :
    (avoidingOrderIso E S w).1 = avoidingRank E w.1 := by rfl

private lemma prefixWord_take_eq {r t : ℕ} (h : r ≤ t) (ω : ℕ → I) :
    (prefixWord t ω).take r = prefixWord r ω :=
  List.ext_getElem (by simp [h]) fun i _ _ ↦ by simp [prefixWord_def]

/-- If `hittingTime (Hm I m) ω = t` with `2 ≤ m` and `1 ≤ t`, then `prefixWord t ω`
is an `Hm I m`-avoiding path to `walkState t ω ∈ Hm I m`. -/
lemma avoidingPath_of_hittingTime_coe {m t : ℕ} (hm : 2 ≤ m) {ω : ℕ → I}
    (ht : hittingTime (Hm I m) ω = (t : WithTop ℕ)) (ht1 : 1 ≤ t) :
    walkState t ω ∈ Hm I m ∧ IsAvoidingPath (Hm I m) (walkState t ω) (prefixWord t ω) := by
  have hspec := (hittingTime_eq_coe_iff (Hm I m) ω ht1).mp ht
  refine ⟨hspec.1, (isAvoidingPath_def _ _ _).mpr ⟨wordCounts_prefixWord t ω, ?_⟩⟩
  intro k hk ⟨hkE, _⟩; rw [length_prefixWord] at hk
  rw [prefixWord_take_eq hk.le, wordCounts_prefixWord] at hkE
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [walkState_zero, mem_Hm, multinomialCoeff_zero] at hkE
    exact absurd (Nat.le_of_dvd Nat.one_pos hkE) (by omega)
  · exact hspec.2 k hk1 hk hkE

private lemma hittingTime_Hm_one_eq (ω : ℕ → I) : hittingTime (Hm I 1) ω = 1 := by
  refine le_antisymm ?_ (one_le_hittingTime _ _)
  rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, hittingTime_le_coe_iff]
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [mem_Hm]⟩

/-- Fair `m`-way outcome computed by Algorithm 2 (`alg:fairsample`), returning
`⟨(r * m) / A(0), ...⟩` on `{hittingTime (Hm I m) ω < ⊤}` and `0` on `{hittingTime = ⊤}`. -/
noncomputable def algFairsampleOutcome [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → I) :
    Fin m := by
  classical
  exact if htop : hittingTime (Hm I m) ω = ⊤ then ⟨0, hm⟩
    else let t := (hittingTime (Hm I m) ω).untop htop
      ⟨(avoidingRank (Hm I m) (prefixWord t ω) * m) /
          dpAvoidingCount (Hm I m) (walkState t ω) 0, by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · have ht1 : t = 1 := WithTop.coe_inj.mp
            ((WithTop.coe_untop _ htop).trans (hittingTime_Hm_one_eq ω))
          have h0 : avoidingRank (Hm I 1) (prefixWord 1 ω) = 0 := by
            simp [avoidingRank_def, prefixWord_def, List.ofFn_succ]
          simp [t, ht1, h0]
        · have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp
            ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime (Hm I m) ω)
          have hlt := avoidingRank_lt_avoidingCount
            (avoidingPath_of_hittingTime_coe hm2 (WithTop.coe_untop _ htop).symm ht1).2
          rw [← dpAvoidingCount_zero_eq_avoidingCount] at hlt
          exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hlt (by omega))⟩

/-- Definitional unfolding of `algFairsampleOutcome`. -/
lemma algFairsampleOutcome_def [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → I) :
    (algFairsampleOutcome m hm ω).1 =
      if htop : hittingTime (Hm I m) ω = ⊤ then 0
      else (avoidingRank (Hm I m) (prefixWord ((hittingTime (Hm I m) ω).untop htop) ω) * m) /
        dpAvoidingCount (Hm I m) (walkState ((hittingTime (Hm I m) ω).untop htop) ω) 0 := by
  classical
  rw [algFairsampleOutcome]; split_ifs <;> rfl

private lemma hittingTime_eq_of_cyl_avoiding {E : Set (I →₀ ℕ)} {x : I →₀ ℕ}
    (hx : x ∈ E) {w : List I} (hw : IsAvoidingPath E x w) (hw_ne : w ≠ []) {ω : ℕ → I}
    (hω : ω ∈ wordCylinder w) : hittingTime E ω = (w.length : WithTop ℕ) := by
  rw [hittingTime_eq_coe_iff E ω (List.length_pos_iff.mpr hw_ne)]
  have hpfx : prefixWord w.length ω = w := (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω
  refine ⟨by rw [← wordCounts_prefixWord, hpfx, ((isAvoidingPath_def E x w).mp hw).1]; exact hx,
    fun k hk1 hkl hkE ↦ ?_⟩
  rw [← wordCounts_prefixWord, ← prefixWord_take_eq hkl.le, hpfx] at hkE
  refine ((isAvoidingPath_def E x w).mp hw).2 k hkl ⟨hkE, fun hxeq ↦ ?_⟩
  have hwt := congrArg monWeight hxeq
  rw [monWeight_wordCounts, List.length_take_of_le hkl.le,
    ← ((isAvoidingPath_def E x w).mp hw).1, monWeight_wordCounts] at hwt; omega

private def modBlockEquiv' (m q : ℕ) (j : Fin m) : {r : Fin (q * m) // r.1 / q = j.1} ≃ Fin q :=
  { toFun := fun ⟨r, _⟩ ↦
      ⟨r.1 % q, Nat.mod_lt r.1 (Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at r; exact r.elim0)⟩
    invFun := fun ⟨k, hk⟩ ↦ ⟨⟨j.1 * q + k, by nlinarith [j.isLt]⟩, by
      dsimp only; rw [mul_comm j.1 q, Nat.mul_add_div (Nat.zero_lt_of_lt hk),
        Nat.div_eq_of_lt hk, add_zero]⟩
    left_inv := fun ⟨⟨r, _⟩, hdiv⟩ ↦ by
      ext; dsimp only at hdiv ⊢; have hd := Nat.div_add_mod r q; rw [hdiv] at hd; nlinarith
    right_inv := fun ⟨k, hk⟩ ↦ by
      ext; dsimp only; rw [mul_comm j.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hk] }

/-- Correctness and fairness of Algorithm 2 (`thm:alg2-correct`): for `1 ≤ m`,
(a) `hittingTime (Hm I m)` is almost surely finite for every non-degenerate `π`,
(b) every output event `{ω | algFairsampleOutcome m hm ω = j}` is `ℱ_T`-measurable, and
(c) `P_π(J = j) = 1 / m` for every non-degenerate `π` and every `j : Fin m`. -/
theorem thm_alg2_correct [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [LinearOrder I] {m : ℕ} (hm : 1 ≤ m) :
    (∀ π : PMF I, IsNonDegenerate π → ∀ᵐ ω ∂(sourceMeasure π), hittingTime (Hm I m) ω ≠ ⊤) ∧
    (∀ j : Fin m,
      MeasurableSet[(isStoppingTime_hittingTime (I := I) (Hm I m)).measurableSpace]
        {ω | algFairsampleOutcome m hm ω = j}) ∧
    (∀ π : PMF I, IsNonDegenerate π → ∀ j : Fin m,
      sourceMeasure π {ω | algFairsampleOutcome m hm ω = j} = (m : ℝ≥0∞)⁻¹) := by
  classical
  have hτ := isStoppingTime_hittingTime (I := I) (Hm I m)
  refine ⟨fun _ hπ ↦ hittingTime_Hm_ae_ne_top hm hπ, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have huniv : ∀ j : Fin 1, {ω : ℕ → I | algFairsampleOutcome 1 hm ω = j} = Set.univ :=
      fun j ↦ Set.eq_univ_of_forall fun ω ↦ Subsingleton.elim _ _
    exact ⟨fun j ↦ huniv j ▸ ⟨MeasurableSet.univ, fun n ↦ (Set.univ_inter _).symm ▸ hτ n⟩,
      fun π _ j ↦ by simp [huniv j]⟩
  · have hm_pos : 0 < m := by omega
    let q : (I →₀ ℕ) → ℕ := fun x ↦ avoidingCount (Hm I m) x / m
    have hq_mul : ∀ x ∈ Hm I m, q x * m = avoidingCount (Hm I m) x := fun x hx ↦
      Nat.div_mul_cancel (((avoidingCount_modEq_multinomialCoeff_of_dvd (Hm I m) m
        (fun y hy ↦ (mem_Hm I m y).mp hy) x).dvd_iff dvd_rfl).mpr ((mem_Hm I m x).mp hx))
    let B : Fin m → Set (List I) := fun j ↦
      {w | ∃ x ∈ Hm I m, IsAvoidingPath (Hm I m) x w ∧ avoidingRank (Hm I m) w / q x = j.1}
    let A : Fin m → Set (ℕ → I) := fun j ↦
      (if j.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) ∪ ⋃ w : B j, wordCylinder w.1
    have hw_ne : ∀ x ∈ Hm I m, ∀ w, IsAvoidingPath (Hm I m) x w → w ≠ [] := by
      rintro x hx w hw rfl
      have hx0 : x = 0 := by simpa using ((isAvoidingPath_def (Hm I m) x []).mp hw).1.symm
      subst hx0; rw [mem_Hm, multinomialCoeff_zero] at hx
      exact absurd (Nat.le_of_dvd Nat.one_pos hx) (by omega)
    have hA_eq : ∀ j : Fin m, {ω | algFairsampleOutcome m hm ω = j} = A j := fun j ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, A, Set.mem_union, Set.mem_iUnion, Subtype.exists]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · by_cases htop : hittingTime (Hm I m) ω = ⊤
        · exact Or.inl (by simp [show j.1 = 0 by rw [← hj, algFairsampleOutcome_def]; simp [htop],
            htop])
        · set t := (hittingTime (Hm I m) ω).untop htop
          have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp
            ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime (Hm I m) ω)
          obtain ⟨hx_mem, hw_av⟩ := avoidingPath_of_hittingTime_coe hm2
            (WithTop.coe_untop _ htop).symm ht1
          refine Or.inr ⟨prefixWord t ω, ⟨walkState t ω, hx_mem, hw_av, ?_⟩,
            (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl⟩
          rw [← hj, algFairsampleOutcome_def]
          simp only [htop, ↓reduceDIte, dpAvoidingCount_zero_eq_avoidingCount]
          rw [← hq_mul (walkState t ω) hx_mem, Nat.mul_div_mul_right _ _ hm_pos]
      · rintro (htop | ⟨w, ⟨x, hx_mem, hw_av, hdiv⟩, hcyl⟩)
        · split_ifs at htop with hj0
          · ext; rw [algFairsampleOutcome_def]; simp [Set.mem_ofPred_eq.mp htop, hj0]
          · exact False.elim htop
        · have ht_eq := hittingTime_eq_of_cyl_avoiding hx_mem hw_av (hw_ne x hx_mem w hw_av) hcyl
          have htop : hittingTime (Hm I m) ω ≠ ⊤ := by rw [ht_eq]; exact WithTop.coe_ne_top
          have ht_untop : (hittingTime (Hm I m) ω).untop htop = w.length :=
            WithTop.coe_inj.mp ((WithTop.coe_untop _ htop).trans ht_eq)
          have hpfx : prefixWord w.length ω = w :=
            (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hcyl
          have hst : walkState w.length ω = x := by
            rw [← wordCounts_prefixWord, hpfx, ((isAvoidingPath_def (Hm I m) x w).mp hw_av).1]
          ext; rw [algFairsampleOutcome_def]
          simp only [htop, ↓reduceDIte, ht_untop, hpfx, hst, dpAvoidingCount_zero_eq_avoidingCount]
          rw [← hq_mul x hx_mem, Nat.mul_div_mul_right _ _ hm_pos, hdiv]
    have hdisj_cyl : ∀ {w₁ w₂}, w₁ ∈ (⋃ j, B j) → w₂ ∈ (⋃ j, B j) → w₁ ≠ w₂ →
        Disjoint (wordCylinder w₁) (wordCylinder w₂) := fun {w₁ w₂} hw₁ hw₂ hne_w ↦
      Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ by
        rcases Set.mem_iUnion.mp hw₁ with ⟨_, x₁, hx₁, hP₁, _⟩
        rcases Set.mem_iUnion.mp hw₂ with ⟨_, x₂, hx₂, hP₂, _⟩
        have hlen : w₁.length = w₂.length := WithTop.coe_inj.mp
          ((hittingTime_eq_of_cyl_avoiding hx₁ hP₁ (hw_ne x₁ hx₁ w₁ hP₁) hω₁).symm.trans
           (hittingTime_eq_of_cyl_avoiding hx₂ hP₂ (hw_ne x₂ hx₂ w₂ hP₂) hω₂))
        exact hne_w (((mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω₁).symm.trans
          ((mem_wordCylinder_iff_prefixWord_eq hlen.symm ω).mp hω₂))
    have hdisj_A : Pairwise (Function.onFun Disjoint A) := fun j₁ j₂ hij ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        rw [← hA_eq j₁] at h₁; rw [← hA_eq j₂] at h₂; exact hij (h₁.symm.trans h₂)
    have hmSup_le : ∀ n : ℕ, drawFiltration I n ≤ ⨆ t, drawFiltration I t := fun n ↦
      le_iSup (fun t : ℕ ↦ (drawFiltration I t : MeasurableSpace (ℕ → I))) n
    have hmeas_top_sup :
        MeasurableSet[⨆ t, drawFiltration I t] {ω | hittingTime (Hm I m) ω = ⊤} := by
      have heq : {ω : ℕ → I | hittingTime (Hm I m) ω = ⊤} =
          (⋃ n : ℕ, {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})ᶜ := by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        exact ⟨fun ht n hle ↦ not_le_of_gt (WithTop.coe_lt_top n) (ht ▸ hle), fun hnot ↦
          by_contra fun hne ↦ hnot _ (WithTop.coe_untop _ hne).symm.le⟩
      rw [heq]
      exact (MeasurableSet.iUnion (m := ⨆ t, drawFiltration I t) fun n ↦ hmSup_le n _ (hτ n)).compl
    have hmeas_A_sup : ∀ j : Fin m, MeasurableSet[⨆ t, drawFiltration I t] (A j) := fun j ↦ by
      refine MeasurableSet.union (m := ⨆ t, drawFiltration I t) ?_
        (MeasurableSet.iUnion (m := ⨆ t, drawFiltration I t) fun w ↦
          hmSup_le w.1.length _ (measurableSet_wordCylinder_drawFiltration le_rfl))
      split_ifs; exacts [hmeas_top_sup, @MeasurableSet.empty _ (⨆ t, drawFiltration I t)]
    refine ⟨fun j ↦ ?_, fun π hπ j ↦ ?_⟩
    · rw [hA_eq j]; refine ⟨hmeas_A_sup j, fun n ↦ ?_⟩
      change MeasurableSet[drawFiltration I n]
        (A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})
      have hsplit : A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)} =
          ⋃ w : {w : B j // w.1.length ≤ n}, wordCylinder w.1.1 := by
        ext ω; simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
          Subtype.exists]
        refine ⟨?_, fun ⟨w, ⟨x, hx, hwP, hdiv⟩, hwlen, hcyl⟩ ↦
          ⟨Or.inr ⟨w, ⟨x, hx, hwP, hdiv⟩, hcyl⟩, (hittingTime_eq_of_cyl_avoiding hx hwP
            (hw_ne x hx w hwP) hcyl) ▸ WithTop.coe_le_coe.mpr hwlen⟩⟩
        rintro ⟨htop | ⟨w, ⟨x, hx, hwP, hdiv⟩, hcyl⟩, hle⟩
        · split_ifs at htop
          · exact absurd (WithTop.coe_lt_top n) (not_lt_of_ge (htop ▸ hle))
          · exact False.elim htop
        · have ht := hittingTime_eq_of_cyl_avoiding hx hwP (hw_ne x hx w hwP) hcyl
          rw [ht] at hle; exact ⟨w, ⟨x, hx, hwP, hdiv⟩, WithTop.coe_le_coe.mp hle, hcyl⟩
      rw [hsplit]; exact MeasurableSet.iUnion fun w ↦ measurableSet_wordCylinder_drawFiltration w.2
    · rw [hA_eq j]; let C : ℝ≥0∞ := ∑' x : Hm I m, (q x.1 : ℝ≥0∞) * pmfMonomial π x.1
      have htop_zero : sourceMeasure π {ω | hittingTime (Hm I m) ω = ⊤} = 0 := by
        simpa using ae_iff.mp (hittingTime_Hm_ae_ne_top hm hπ)
      have hA_eq_C : ∀ j' : Fin m, sourceMeasure π (A j') = C := fun j' ↦ by
        have hleft : sourceMeasure π
            (if j'.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) = 0 := by
          split_ifs <;> simp [htop_zero]
        have hdrop : sourceMeasure π (A j') = sourceMeasure π (⋃ w : B j', wordCylinder w.1) :=
          le_antisymm ((measure_union_le _ _).trans (by rw [hleft, zero_add]))
            (measure_mono Set.subset_union_right)
        have hdisj_Bj : Pairwise (Function.onFun Disjoint fun w : B j' ↦ wordCylinder w.1) :=
          fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne ↦ hdisj_cyl (Set.mem_iUnion.mpr ⟨j', hw₁⟩)
            (Set.mem_iUnion.mpr ⟨j', hw₂⟩) (fun h ↦ hne (Subtype.ext h))
        rw [hdrop, measure_iUnion hdisj_Bj (fun w ↦ measurableSet_wordCylinder w.1)]
        simp_rw [sourceMeasure_wordCylinder]
        let Bfib (x : Hm I m) :=
          {w : List I // IsAvoidingPath (Hm I m) x.1 w ∧ avoidingRank (Hm I m) w / q x.1 = j'.1}
        let heq_sig : B j' ≃ Σ x : Hm I m, Bfib x :=
          { toFun := fun ⟨w, hwB⟩ ↦
              ⟨⟨wordCounts w, by rcases hwB with ⟨x, hx, hw, _⟩
                                 rwa [((isAvoidingPath_def (Hm I m) x w).mp hw).1]⟩,
               ⟨w, by rcases hwB with ⟨x, _, hw, hdiv⟩
                      obtain rfl : x = wordCounts w := ((isAvoidingPath_def _ x w).mp hw).1.symm
                      exact ⟨hw, hdiv⟩⟩⟩
            invFun := fun ⟨⟨x, hx⟩, ⟨w, h⟩⟩ ↦ ⟨w, ⟨x, hx, h⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨x, _⟩, ⟨w, hw, _⟩⟩ ↦ by
              obtain rfl : wordCounts w = x := ((isAvoidingPath_def (Hm I m) x w).mp hw).1; rfl }
        rw [← heq_sig.symm.tsum_eq (fun i : B j' ↦ pmfMonomial π (wordCounts i.1)), tsum_sigma']
        refine tsum_congr fun x ↦ ?_
        simp_rw [show ∀ w : Bfib x, pmfMonomial π (wordCounts (heq_sig.symm ⟨x, w⟩).1) =
          pmfMonomial π x.1 from fun ⟨w, hw, _⟩ ↦
            congrArg (pmfMonomial π) ((isAvoidingPath_def (Hm I m) x.1 w).mp hw).1]
        have heq_sub : Bfib x ≃ {r : Fin (avoidingCount (Hm I m) x.1) // r.1 / q x.1 = j'.1} :=
          { toFun := fun w ↦ ⟨avoidingOrderIso (Hm I m) x.1 ⟨w.1, w.2.1⟩, w.2.2⟩
            invFun := fun r ↦ ⟨((avoidingOrderIso (Hm I m) x.1).symm r.1).1,
              ((avoidingOrderIso (Hm I m) x.1).symm r.1).2, by
              have h := congrArg Fin.val ((avoidingOrderIso (Hm I m) x.1).apply_symm_apply r.1)
              rw [avoidingOrderIso_apply] at h; rw [h]; exact r.2⟩
            left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp)
            right_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp)) }
        have heq_fin : Bfib x ≃ Fin (q x.1) := (heq_sub.trans (Equiv.subtypeEquiv
          (Fin.castOrderIso (hq_mul x.1 x.2).symm).toEquiv (fun _ ↦ Iff.rfl))).trans
          (modBlockEquiv' m (q x.1) j')
        rw [heq_fin.tsum_eq (fun _ : Fin (q x.1) ↦ pmfMonomial π x.1),
          tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hunion_A : (⋃ j' : Fin m, A j') = Set.univ := Set.eq_univ_of_forall fun ω ↦
        Set.mem_iUnion.mpr ⟨algFairsampleOutcome m hm ω, (hA_eq _).subset rfl⟩
      have htot : (m : ℝ≥0∞) * C = 1 := calc
        (m : ℝ≥0∞) * C = ∑ j' : Fin m, sourceMeasure π (A j') := by
          rw [Finset.sum_congr rfl fun j' _ ↦ hA_eq_C j', Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        _ = ∑' j' : Fin m, sourceMeasure π (A j') := (tsum_fintype _).symm
        _ = sourceMeasure π (⋃ j' : Fin m, A j') := (measure_iUnion hdisj_A fun j' ↦
            (iSup_le fun t ↦ (drawFiltration I).le t) _ (hmeas_A_sup j')).symm
        _ = 1 := by rw [hunion_A, measure_univ]
      rw [hA_eq_C j]; exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end Algorithm2

end Papers.arxiv_2608_20234

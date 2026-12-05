module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.DeadlineDP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 5: State Count Bounds and Exponential Base Analysis

This module formalizes Section 5 of Keigo Oka, *"Counting Linear Extensions Faster than $2^n$"*
(`arXiv:2608.19505`, `main.tex`, lines 204–281):

* **Equation (6) (`eq:state-one`):** reachable-state bound for a single consistent pattern
  (`card_reachableStates_le`).
* **Weak compositions & Stars-and-bars identity:** exact count of weak compositions
  (`card_weakCompositions`) and the paired-box identity
  $\sum_{m_0 + \dots + m_s = N} \prod_{i=0}^s (m_i + 1) = \binom{N + 2s + 1}{2s + 1}$
  (`sum_weakCompositions_prod_add_one`).
* **Equation (7) (`eq:state-sum`):** total reachable states summed across all consistent patterns
  (`sum_card_reachableStates_le`).
* **Equation (8) (`eq:binom-bound`) and candidate profile count:** upper bounds in terms of
  $\binom{n}{k}$ when $2k < n$ and $2s \le k$ (`choose_deadline_bound`,
  `sum_card_reachableStates_le_binom`, `candidate_profiles_le_choose`).
* **Exact numerical bounds for Theorem 1:**
  - Branch 1 ($k \ge \frac{99}{500} n$): $2 (3/4)^{99/500} < 1.8893 < 1.89$
    (`branch1_base_lt`, `branch1_bound_le`).
  - Branch 2 ($k < \frac{99}{500} n$): $\frac{500}{401} (\frac{802}{99})^{99/500} < 1.887 < 1.89$
    (`branch2_base_lt`, `branch2_bound_le`).

## Main definitions

* `weakCompositions`: the finite set of weak compositions of $N$ into $d$ nonnegative parts.

## Main results

* `card_reachableStates_le`: Equation (6).
* `sum_card_reachableStates_le`: Equation (7).
* `choose_deadline_bound`, `sum_card_reachableStates_le_binom`,
  `candidate_profiles_le_choose`: Equation (8) and candidate profile enumeration bound.
* `branch1_base_lt`, `branch1_bound_le`, `branch2_base_lt`, `branch2_bound_le`: exact
  numerical bounds for the $1.89^n$ base in Theorem 1.
-/

public section

namespace Papers.arxiv_2608_19505

/-! ## Weak compositions and the paired-box identity -/

section WeakCompositions

/-- Weak compositions of $N$ into $d$ nonnegative integer parts $(m_0, \dots, m_{d-1})$ with
$\sum_i m_i = N$, represented as functions `Fin d → Fin (N + 1)`. -/
def weakCompositions (d N : ℕ) : Finset (Fin d → Fin (N + 1)) :=
  Finset.univ.filter fun m => ∑ i : Fin d, (m i).val = N

theorem mem_weakCompositions {d N : ℕ} {m : Fin d → Fin (N + 1)} :
    m ∈ weakCompositions d N ↔ ∑ i : Fin d, (m i).val = N := by
  simp [weakCompositions]

/-- Stars-and-bars formula: the number of weak compositions of $N$ into $r + 1$ nonnegative parts
is $\binom{N + r}{r}$. -/
theorem card_weakCompositions : ∀ (r N : ℕ),
    (weakCompositions (r + 1) N).card = (N + r).choose r := by
  intro r
  induction r with
  | zero =>
    intro N
    simp only [Nat.add_zero, Nat.choose_zero_right]
    rw [Finset.card_eq_one]
    refine ⟨fun _ => ⟨N, Nat.lt_succ_self N⟩, ?_⟩
    ext m
    simp only [mem_weakCompositions, Finset.mem_singleton]
    rw [Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact Fin.ext h
    · rintro rfl; rfl
  | succ r ihr =>
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_add, Nat.choose_self]
      rw [Finset.card_eq_one]
      refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext m
      simp only [mem_weakCompositions, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        exact Fin.ext (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j => (m j).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h))
      · rintro rfl; simp
    | succ N ihN =>
      have hsplit : (weakCompositions (r + 2) (N + 1)).card =
          ((weakCompositions (r + 2) (N + 1)).filter fun m => (m 0).val = 0).card +
          ((weakCompositions (r + 2) (N + 1)).filter fun m => (m 0).val ≠ 0).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hzero : ((weakCompositions (r + 2) (N + 1)).filter fun m => (m 0).val = 0).card =
          (weakCompositions (r + 1) (N + 1)).card := by
        refine Finset.card_bij
          (fun m _ i => m i.succ)
          (fun m hm => ?_)
          (fun m₁ hm₁ m₂ hm₂ h => ?_)
          (fun m' hm' => ?_)
        · simp only [Finset.mem_filter, mem_weakCompositions, Fin.sum_univ_succ] at hm ⊢
          omega
        · simp only [Finset.mem_filter] at hm₁ hm₂
          funext i
          refine Fin.cases ?_ (fun j => congrFun h j) i
          exact Fin.ext (hm₁.2.trans hm₂.2.symm)
        · refine ⟨Fin.cons ⟨0, Nat.zero_lt_succ _⟩ m', ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_weakCompositions, Fin.sum_univ_succ,
              Fin.cons_zero, Fin.cons_succ] at hm' ⊢
            exact ⟨by omega, trivial⟩
          · funext i
            simp
      have hpos : ((weakCompositions (r + 2) (N + 1)).filter fun m => (m 0).val ≠ 0).card =
          (weakCompositions (r + 2) N).card := by
        refine Finset.card_bij
          (fun m hm => Fin.cons
            ⟨(m 0).val - 1, by
              have hlt := (m 0).isLt
              have hne := (Finset.mem_filter.mp hm).2
              omega⟩
            fun i => ⟨(m i.succ).val, by
              have hsum := mem_weakCompositions.mp (Finset.mem_filter.mp hm).1
              have hne := (Finset.mem_filter.mp hm).2
              rw [Fin.sum_univ_succ] at hsum
              have hle := Finset.single_le_sum (f := fun j : Fin (r + 1) => (m j.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩)
          (fun m hm => ?_)
          (fun m₁ hm₁ m₂ hm₂ h => ?_)
          (fun m' hm' => ?_)
        · simp only [Finset.mem_filter, mem_weakCompositions, Fin.sum_univ_succ,
            Fin.cons_zero, Fin.cons_succ] at hm ⊢
          omega
        · simp only [Finset.mem_filter] at hm₁ hm₂
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrArg Fin.val (congrFun h 0)
            simp only [Fin.cons_zero] at h0
            exact Fin.ext (by omega)
          · have hj := congrArg Fin.val (congrFun h j.succ)
            simp only [Fin.cons_succ] at hj
            exact Fin.ext hj
        · refine ⟨Fin.cons ⟨(m' 0).val + 1, Nat.succ_lt_succ (m' 0).isLt⟩
            (fun i => ⟨(m' i.succ).val, Nat.lt_succ_of_lt (m' i.succ).isLt⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_weakCompositions, Fin.sum_univ_succ,
              Fin.cons_zero, Fin.cons_succ] at hm' ⊢
            exact ⟨by omega, by omega⟩
          · funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · ext; simp
            · ext; simp
      rw [hsplit, hzero, hpos, ihr (N + 1), ihN]
      have h1 : N + 1 + r = N + r + 1 := by omega
      have h2 : N + 1 + (r + 1) = (N + r + 1) + 1 := by omega
      have h3 : N + (r + 1) = N + r + 1 := by omega
      rw [h1, h2, h3, ← Nat.choose_succ_succ]

/-- **Paired-box stars-and-bars identity (`main.tex`, lines 222–226):**
$$\sum_{m_0 + \dots + m_s = N} \prod_{i=0}^s (m_i + 1) = \binom{N + 2s + 1}{2s + 1}.$$ -/
theorem sum_weakCompositions_prod_add_one (s N : ℕ) :
    ∑ m ∈ weakCompositions (s + 1) N, ∏ i : Fin (s + 1), ((m i).val + 1) =
      (N + 2 * s + 1).choose (2 * s + 1) := by
  classical
  have hcard := card_weakCompositions (2 * s + 1) N
  have h2s : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
  have hN : N + (2 * s + 1) = N + 2 * s + 1 := by omega
  rw [hN] at hcard
  rw [← hcard]
  -- Pair adjacent coordinates `(2i, 2i + 1)` of a weak composition of `N` into `2s + 2` parts.
  let idx0 : Fin (s + 1) → Fin (2 * s + 2) := fun i => ⟨2 * i.val, by omega⟩
  let idx1 : Fin (s + 1) → Fin (2 * s + 2) := fun i => ⟨2 * i.val + 1, by omega⟩
  have hsumPair : ∀ b : Fin (2 * s + 2) → Fin (N + 1),
      ∑ i : Fin (s + 1), ((b (idx0 i)).val + (b (idx1 i)).val) =
        ∑ j : Fin (2 * s + 2), (b j).val := by
    intro b
    have hsplit : ∑ i : Fin (s + 1), ((b (idx0 i)).val + (b (idx1 i)).val) =
        (∑ i : Fin (s + 1), (b (idx0 i)).val) + (∑ i : Fin (s + 1), (b (idx1 i)).val) :=
      Finset.sum_add_distrib
    rw [hsplit]
    let evens := (Finset.univ : Finset (Fin (2 * s + 2))).filter fun j => j.val % 2 = 0
    let odds := (Finset.univ : Finset (Fin (2 * s + 2))).filter fun j => j.val % 2 ≠ 0
    have heven : ∑ i : Fin (s + 1), (b (idx0 i)).val = ∑ j ∈ evens, (b j).val := by
      refine Finset.sum_bij (fun i _ => idx0 i) (fun i _ => ?_)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [idx0] at this; omega))
        (fun j hj => ?_) (fun _ _ => rfl)
      · simp [evens, idx0]
      · simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [idx0]; omega)⟩
    have hodd : ∑ i : Fin (s + 1), (b (idx1 i)).val = ∑ j ∈ odds, (b j).val := by
      refine Finset.sum_bij (fun i _ => idx1 i) (fun i _ => ?_)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [idx1] at this; omega))
        (fun j hj => ?_) (fun _ _ => rfl)
      · simp [odds, idx1]
      · simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [idx1]; omega)⟩
    rw [heven, hodd]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (2 * s + 2) => j.val % 2 = 0) (fun j => (b j).val)
  let pairMap : (Fin (2 * s + 2) → Fin (N + 1)) → (Fin (s + 1) → Fin (N + 1)) := fun b i =>
    ⟨min N ((b (idx0 i)).val + (b (idx1 i)).val), by omega⟩
  have hmaps : ∀ b ∈ weakCompositions (2 * s + 2) N, pairMap b ∈ weakCompositions (s + 1) N := by
    intro b hb
    rw [mem_weakCompositions] at hb ⊢
    have hle : ∀ i : Fin (s + 1), (b (idx0 i)).val + (b (idx1 i)).val ≤ N := fun i => by
      have h1 := Finset.single_le_sum
        (f := fun k : Fin (s + 1) => (b (idx0 k)).val + (b (idx1 k)).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hsumPair b, hb] at h1
      exact h1
    calc ∑ i : Fin (s + 1), (pairMap b i).val
        = ∑ i : Fin (s + 1), ((b (idx0 i)).val + (b (idx1 i)).val) := by
          refine Finset.sum_congr rfl fun i _ => Nat.min_eq_right (hle i)
      _ = ∑ j : Fin (2 * s + 2), (b j).val := hsumPair b
      _ = N := hb
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mem_weakCompositions] at hm
  -- Bijection between the fiber over `m` and `∀ i : Fin (s + 1), Fin ((m i).val + 1)`.
  have hcardPi : Fintype.card (∀ i : Fin (s + 1), Fin ((m i).val + 1)) =
      ∏ i : Fin (s + 1), ((m i).val + 1) := by
    simp [Fintype.card_pi]
  rw [← hcardPi, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun b hb i => ⟨(b (idx0 i)).val, by
      have hEq := congrFun (Finset.mem_filter.mp hb).2 i
      have hval := congrArg Fin.val hEq
      dsimp only [pairMap] at hval
      have hsum := mem_weakCompositions.mp (Finset.mem_filter.mp hb).1
      have hle : (b (idx0 i)).val + (b (idx1 i)).val ≤ N := by
        have h1 := Finset.single_le_sum
          (f := fun k : Fin (s + 1) => (b (idx0 k)).val + (b (idx1 k)).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hsumPair b, hsum] at h1
        exact h1
      rw [Nat.min_eq_right hle] at hval
      omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ h => ?_)
    (fun x _ => ?_)
  · have hEq₁ := (Finset.mem_filter.mp hb₁).2
    have hEq₂ := (Finset.mem_filter.mp hb₂).2
    have hsum₁ := mem_weakCompositions.mp (Finset.mem_filter.mp hb₁).1
    have hsum₂ := mem_weakCompositions.mp (Finset.mem_filter.mp hb₂).1
    funext j
    have hle1 : ∀ i : Fin (s + 1), (b₁ (idx0 i)).val + (b₁ (idx1 i)).val = (m i).val := fun i => by
      have hv := congrArg Fin.val (congrFun hEq₁ i)
      dsimp only [pairMap] at hv
      have h1 := Finset.single_le_sum
        (f := fun k : Fin (s + 1) => (b₁ (idx0 k)).val + (b₁ (idx1 k)).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hsumPair b₁, hsum₁] at h1
      rwa [Nat.min_eq_right h1] at hv
    have hle2 : ∀ i : Fin (s + 1), (b₂ (idx0 i)).val + (b₂ (idx1 i)).val = (m i).val := fun i => by
      have hv := congrArg Fin.val (congrFun hEq₂ i)
      dsimp only [pairMap] at hv
      have h1 := Finset.single_le_sum
        (f := fun k : Fin (s + 1) => (b₂ (idx0 k)).val + (b₂ (idx1 k)).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hsumPair b₂, hsum₂] at h1
      rwa [Nat.min_eq_right h1] at hv
    let i : Fin (s + 1) := ⟨j.val / 2, by omega⟩
    have h0 : (b₁ (idx0 i)).val = (b₂ (idx0 i)).val :=
      congrArg (fun z : Fin ((m i).val + 1) => z.val) (congrFun h i)
    by_cases heven : j.val % 2 = 0
    · have hj : j = idx0 i := Fin.ext (by dsimp [idx0, i]; omega)
      rw [hj]
      exact Fin.ext h0
    · have hj : j = idx1 i := Fin.ext (by dsimp [idx1, i]; omega)
      rw [hj]
      have s1 := hle1 i
      have s2 := hle2 i
      exact Fin.ext (by omega)
  · let b : Fin (2 * s + 2) → Fin (N + 1) := fun j =>
      let i : Fin (s + 1) := ⟨j.val / 2, by omega⟩
      if j.val % 2 = 0 then
        ⟨(x i).val, by have := (x i).isLt; have := (m i).isLt; omega⟩
      else
        ⟨(m i).val - (x i).val, by have := (m i).isLt; omega⟩
    have hb0 : ∀ i : Fin (s + 1), (b (idx0 i)).val = (x i).val := fun i => by
      have hev : (idx0 i).val % 2 = 0 := by simp [idx0]
      have hdiv : (⟨(idx0 i).val / 2, by omega⟩ : Fin (s + 1)) = i := Fin.ext (by simp [idx0])
      dsimp only [b]
      rw [ite_eq_left hev]
      exact congrArg (fun k : Fin (s + 1) => (x k).val) hdiv
    have hb1 : ∀ i : Fin (s + 1), (b (idx1 i)).val = (m i).val - (x i).val := fun i => by
      have hodd : (idx1 i).val % 2 ≠ 0 := by simp [idx1]
      have hdiv : (⟨(idx1 i).val / 2, by omega⟩ : Fin (s + 1)) = i :=
        Fin.ext (by dsimp only [idx1]; omega)
      dsimp only [b]
      rw [ite_eq_right hodd]
      exact congrArg (fun k : Fin (s + 1) => (m k).val - (x k).val) hdiv
    have hbPair : ∀ i : Fin (s + 1), (b (idx0 i)).val + (b (idx1 i)).val = (m i).val := fun i => by
      rw [hb0 i, hb1 i]
      have := (x i).isLt
      omega
    refine ⟨b, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_weakCompositions, ← hsumPair b]
        calc ∑ i : Fin (s + 1), ((b (idx0 i)).val + (b (idx1 i)).val)
            = ∑ i : Fin (s + 1), (m i).val := Finset.sum_congr rfl fun i _ => hbPair i
          _ = N := hm
      · funext i
        apply Fin.ext
        dsimp only [pairMap]
        rw [hbPair i]
        exact Nat.min_eq_right (Nat.le_of_lt_succ (m i).isLt)
    · funext i
      exact Fin.ext (hb0 i)

end WeakCompositions

/-! ## Equations (6), (7), (8) and candidate profile count -/

section StateBounds

variable {V : Type*} [Fintype V] [PartialOrder V] [DecidableEq V]

/-- **Equation (6) (`eq:state-one`, `main.tex`, lines 212–216):** for a maximum antichain $B$ and
any consistent pattern $R$, the deadline dynamic program has at most
$$2^{|X^-|} (M_\infty + 1) \prod_{u \in X^+} (M_u + 2)$$
reachable states. -/
theorem card_reachableStates_le {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V)
    {R : Pattern B} (hR : R.IsConsistent B) :
    (reachableStates B R).card ≤
      2 ^ (coreMinus B).card * (inactiveAntichainCard B + 1) *
        ∏ u ∈ corePlus B, (patternProfile B R u + 2) := by
  classical
  let T := Finset { x : V // x ∈ coreMinus B } ×
    Fin (inactiveAntichainCard B + 1) ×
    (∀ u : { u : V // u ∈ corePlus B }, Fin (patternProfile B R u.1 + 2))
  have hcardT : Fintype.card T =
      2 ^ (coreMinus B).card * (inactiveAntichainCard B + 1) *
        ∏ u ∈ corePlus B, (patternProfile B R u + 2) := by
    simp only [T, Fintype.card_prod, Fintype.card_finset, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_pi, mul_assoc]
    congr 2
    exact (Finset.prod_coe_sort (corePlus B) (fun u => patternProfile B R u + 2))
  have hmemBounds : ∀ s ∈ reachableStates B R,
      s.ideal ⊆ core B ∧
      s.queue none ≤ inactiveAntichainCard B ∧
      (∀ u : { u : V // u ∈ corePlus B }, s.queue (some u) ≤ patternProfile B R u.1) ∧
      (∀ u : { u : V // u ∈ corePlus B }, u.1 ∈ s.ideal → s.queue (some u) = 0) := by
    intro s hs
    obtain ⟨m, _, hsm⟩ := mem_reachableStates.mp hs
    exact mem_reachableLayer_bounds hB hR hsm
  let encode : ∀ s : DeadlineState B, s ∈ reachableStates B R → T := fun s hs =>
    let hb := hmemBounds s hs
    (Finset.univ.filter (fun x : { x : V // x ∈ coreMinus B } => x.1 ∈ s.ideal),
      ⟨s.queue none, Nat.lt_succ_of_le hb.2.1⟩,
      fun u =>
        if u.1 ∈ s.ideal then ⟨patternProfile B R u.1 + 1, Nat.lt_succ_self _⟩
        else ⟨s.queue (some u), Nat.lt_succ_of_lt (Nat.lt_succ_of_le (hb.2.2.1 u))⟩)
  rw [← hcardT, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun s => if hs : s ∈ reachableStates B R then encode s hs else
      (∅, ⟨0, Nat.zero_lt_succ _⟩, fun _ => ⟨0, Nat.zero_lt_succ _⟩))
    (fun _ _ => Finset.mem_univ _) ?_
  intro s₁ hs₁ s₂ hs₂ hEq
  rw [Finset.mem_coe] at hs₁ hs₂
  simp only [hs₁, hs₂, ↓reduceDIte] at hEq
  have h1 := congrArg Prod.fst hEq
  have h2 := congrArg (fun t : T => t.2.1) hEq
  have h3 := congrArg (fun t : T => t.2.2) hEq
  have hb₁ := hmemBounds s₁ hs₁
  have hb₂ := hmemBounds s₂ hs₂
  have hIdealEq : s₁.ideal = s₂.ideal := by
    ext x
    by_cases hxC : x ∈ core B
    · rw [core_eq_union_minus_plus hB hmax, Finset.mem_union] at hxC
      rcases hxC with hxM | hxP
      · have hx1 := Finset.ext_iff.mp h1 ⟨x, hxM⟩
        simpa [encode] using hx1
      · have hx3 := congrArg Fin.val (congrFun h3 ⟨x, hxP⟩)
        dsimp only [encode] at hx3
        have hle₁ := hb₁.2.2.1 ⟨x, hxP⟩
        have hle₂ := hb₂.2.2.1 ⟨x, hxP⟩
        by_cases h₁ : x ∈ s₁.ideal <;> by_cases h₂ : x ∈ s₂.ideal
        · simp [h₁, h₂]
        · rw [ite_eq_left h₁, ite_eq_right h₂] at hx3; dsimp only at hx3 hle₁ hle₂; omega
        · rw [ite_eq_right h₁, ite_eq_left h₂] at hx3; dsimp only at hx3 hle₁ hle₂; omega
        · simp [h₁, h₂]
    · exact ⟨fun h => (hxC (hb₁.1 h)).elim, fun h => (hxC (hb₂.1 h)).elim⟩
  apply DeadlineState.ext hIdealEq
  funext c
  cases c with
  | none =>
    exact congrArg Fin.val h2
  | some u =>
    by_cases hu : u.1 ∈ s₁.ideal
    · have hu₂ : u.1 ∈ s₂.ideal := hIdealEq ▸ hu
      rw [hb₁.2.2.2 u hu, hb₂.2.2.2 u hu₂]
    · have hu₂ : u.1 ∉ s₂.ideal := hIdealEq ▸ hu
      have hx3 := congrArg Fin.val (congrFun h3 u)
      dsimp only [encode] at hx3
      rwa [ite_eq_right hu, ite_eq_right hu₂] at hx3

/-- **Equation (7) (`eq:state-sum`, `main.tex`, lines 219–225):** summing reachable states over
all consistent patterns yields at most $2^k \binom{N + 2s + 1}{2s + 1}$, where $k = |X|$,
$N = |B|$, and $s = |X^+|$. -/
theorem sum_card_reachableStates_le {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V) :
    let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
    ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card ≤
      2 ^ (core B).card *
        (B.card + 2 * (corePlus B).card + 1).choose (2 * (corePlus B).card + 1) := by
  classical
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  set N := B.card
  set s := (corePlus B).card
  set k := (core B).card
  let ePlus : Fin s ≃ { u : V // u ∈ corePlus B } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (corePlus B))).symm
  -- Map each consistent pattern `R` to its weak composition `(M_∞, M_{u_1}, ..., M_{u_s})` of `N`.
  have hsumProf : ∀ R : Pattern B,
      inactiveAntichainCard B + ∑ i : Fin s, patternProfile B R (ePlus i).1 = N := by
    intro R
    have hsum1 : ∑ i : Fin s, patternProfile B R (ePlus i).1 = (activeAntichain B).card := by
      have heq : ∑ i : Fin s, patternProfile B R (ePlus i).1 =
          ∑ u : { u : V // u ∈ corePlus B },
            ((activeAntichain B).attach.filter fun b => R.choice b.1 b.2 = u.1).card := by
        rw [← Equiv.sum_comp ePlus]
        refine Finset.sum_congr rfl fun i _ => patternProfile_eq B R (ePlus i).1
      rw [heq]
      have hmaps : ∀ b ∈ (activeAntichain B).attach,
          (⟨R.choice b.1 b.2, mem_corePlus_of_mem_upperCore
            (mem_activeAntichain.mp b.2).1 (R.mem_upper b.1 b.2)⟩ :
            { u : V // u ∈ corePlus B }) ∈ Finset.univ := fun _ _ => Finset.mem_univ _
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_attach] at hfib
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      ext b
      simp [Subtype.ext_iff]
    rw [hsum1]
    have hsplit : B.card =
        (B.filter fun b => upperCore B b = ∅).card +
        (B.filter fun b => upperCore B b ≠ ∅).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hact : (B.filter fun b => upperCore B b ≠ ∅).card = (activeAntichain B).card := by
      congr 1
      ext b
      simp [mem_activeAntichain, Finset.nonempty_iff_ne_empty]
    have hinact : (B.filter fun b => upperCore B b = ∅).card = inactiveAntichainCard B := by
      rw [← card_filter_deadline_none B R]
      congr 1
      ext b
      simp only [Finset.mem_filter, deadline_eq_none_iff, mem_activeAntichain,
        Finset.nonempty_iff_ne_empty]
      tauto
    omega
  let toComp : { R : Pattern B // R.IsConsistent B } → (Fin (s + 1) → Fin (N + 1)) := fun R =>
    Fin.cons ⟨inactiveAntichainCard B, by
      have := hsumProf R.1; omega⟩
      fun i => ⟨patternProfile B R.1 (ePlus i).1, by
        have hle := Finset.single_le_sum (f := fun j => patternProfile B R.1 (ePlus j).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := hsumProf R.1; omega⟩
  have htoComp_mem : ∀ R : { R : Pattern B // R.IsConsistent B },
      toComp R ∈ weakCompositions (s + 1) N := fun R => by
    rw [mem_weakCompositions, Fin.sum_univ_succ]
    exact hsumProf R.1
  have htoComp_inj : Function.Injective toComp := fun R₁ R₂ hEq => by
    apply Subtype.ext
    refine consistent_pattern_profile_injective R₁.2 R₂.2 fun u hu => ?_
    let i := ePlus.symm ⟨u, hu⟩
    have hv := congrArg Fin.val (congrFun hEq i.succ)
    simpa [toComp, i] using hv
  have hstep1 : ∀ R : { R : Pattern B // R.IsConsistent B },
      (reachableStates B R.1).card ≤
        2 ^ k * ∏ i : Fin (s + 1), ((toComp R i).val + 1) := fun R => by
    have h1 := card_reachableStates_le hB hmax R.2
    have hprod : ∏ u ∈ corePlus B, (patternProfile B R.1 u + 2) =
        ∏ i : Fin s, ((toComp R i.succ).val + 2) := by
      rw [← Finset.prod_coe_sort (corePlus B), ← Equiv.prod_comp ePlus]
      rfl
    have hprod2 : ∏ i : Fin s, ((toComp R i.succ).val + 2) ≤
        2 ^ s * ∏ i : Fin s, ((toComp R i.succ).val + 1) := by
      have hle : ∏ i : Fin s, ((toComp R i.succ).val + 2) ≤
          ∏ i : Fin s, (2 * ((toComp R i.succ).val + 1)) :=
        Finset.prod_le_prod fun i _ => by omega
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hpow : 2 ^ (coreMinus B).card * 2 ^ s = 2 ^ k := by
      rw [← pow_add, card_coreMinus_add_card_corePlus hB hmax]
    calc (reachableStates B R.1).card
        ≤ 2 ^ (coreMinus B).card * (inactiveAntichainCard B + 1) *
            ∏ u ∈ corePlus B, (patternProfile B R.1 u + 2) := h1
      _ = 2 ^ (coreMinus B).card * ((toComp R 0).val + 1) *
            ∏ i : Fin s, ((toComp R i.succ).val + 2) := by rw [hprod]; rfl
      _ ≤ 2 ^ (coreMinus B).card * ((toComp R 0).val + 1) *
            (2 ^ s * ∏ i : Fin s, ((toComp R i.succ).val + 1)) :=
          Nat.mul_le_mul_left _ hprod2
      _ = (2 ^ (coreMinus B).card * 2 ^ s) *
            (((toComp R 0).val + 1) * ∏ i : Fin s, ((toComp R i.succ).val + 1)) := by ring
      _ = 2 ^ k * ∏ i : Fin (s + 1), ((toComp R i).val + 1) := by
          rw [hpow, Fin.prod_univ_succ]
  calc ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card
      ≤ ∑ R : { R : Pattern B // R.IsConsistent B },
          2 ^ k * ∏ i : Fin (s + 1), ((toComp R i).val + 1) :=
        Finset.sum_le_sum fun R _ => hstep1 R
    _ = 2 ^ k * ∑ R : { R : Pattern B // R.IsConsistent B },
          ∏ i : Fin (s + 1), ((toComp R i).val + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ k * ∑ m ∈ weakCompositions (s + 1) N, ∏ i : Fin (s + 1), ((m i).val + 1) := by
        refine Nat.mul_le_mul_left _ ?_
        have himg : ∑ R : { R : Pattern B // R.IsConsistent B },
              ∏ i : Fin (s + 1), ((toComp R i).val + 1) =
            ∑ m ∈ (Finset.univ : Finset { R : Pattern B // R.IsConsistent B }).image toComp,
              ∏ i : Fin (s + 1), ((m i).val + 1) :=
          (Finset.sum_image (f := fun m : Fin (s + 1) → Fin (N + 1) =>
            ∏ i : Fin (s + 1), ((m i).val + 1)) (g := toComp)
            fun _ _ _ _ h => htoComp_inj h).symm
        rw [himg]
        exact Finset.sum_le_sum_of_subset fun m hm => by
          obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hm
          exact htoComp_mem R
    _ = 2 ^ k * (N + 2 * s + 1).choose (2 * s + 1) := by
        rw [sum_weakCompositions_prod_add_one s N]

/-- Monotonicity of binomial coefficients in the lower argument up to the midpoint:
if $a \le b$ and $2 b \le M$, then $\binom{M}{a} \le \binom{M}{b}$. -/
theorem choose_le_choose_of_le_half {M a b : ℕ} (hab : a ≤ b) (hM : 2 * b ≤ M) :
    M.choose a ≤ M.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hEq := Nat.choose_succ_right_eq M (a + d)
    have hmul : M.choose (a + d) * (a + d + 1) ≤ M.choose (a + d) * (M - (a + d)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : M.choose (a + d) ≤ M.choose (a + d + 1) :=
      Nat.le_of_mul_le_mul_right (hmul.trans_eq hEq.symm) (Nat.succ_pos _)
    exact h1.trans h2

/-- **Equation (8) (`eq:binom-bound`, `main.tex`, lines 228–240):** when $2k < n$ and $2s \le k$
(with $N = n - k$),
$$\binom{N + 2s + 1}{2s + 1} \le \binom{n + 1}{2s + 1} \le \binom{n + 1}{k + 1}
  \le (n + 1)\binom{n}{k},$$
and $(k + 1) \binom{n + 1}{k + 1} = (n + 1) \binom{n}{k}$. -/
theorem choose_deadline_bound {n k s : ℕ} (hk : 2 * k < n) (hs : 2 * s ≤ k) :
    ((n - k) + 2 * s + 1).choose (2 * s + 1) ≤ (n + 1).choose (k + 1) ∧
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  have h1 : ((n - k) + 2 * s + 1).choose (2 * s + 1) ≤ (n + 1).choose (2 * s + 1) :=
    Nat.choose_le_choose (2 * s + 1) (by omega)
  have h2 : (n + 1).choose (2 * s + 1) ≤ (n + 1).choose (k + 1) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  refine ⟨h1.trans h2, ?_⟩
  rw [mul_comm (k + 1)]
  exact (Nat.add_one_mul_choose_eq n k).symm

/-- Combined state-count bound (Equations (7) and (8)): when $2k < n$ and $2s \le k$, the total
number of reachable states across all consistent patterns is at most $(n + 1) \cdot 2^k
\binom{n}{k}$. -/
theorem sum_card_reachableStates_le_binom {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V)
    (hk : 2 * (core B).card < Fintype.card V) (hs : 2 * (corePlus B).card ≤ (core B).card) :
    let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
    ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card ≤
      (Fintype.card V + 1) * (2 ^ (core B).card * (Fintype.card V).choose (core B).card) := by
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  have hBcard : B.card = Fintype.card V - (core B).card := by
    have hcore := card_core hmax
    have hle : posetWidth V ≤ Fintype.card V := posetWidth_le_card V
    omega
  have hsum := sum_card_reachableStates_le hB hmax
  obtain ⟨hch, hmul⟩ := choose_deadline_bound hk hs
  have hch' : (Fintype.card V + 1).choose ((core B).card + 1) ≤
      (Fintype.card V + 1) * (Fintype.card V).choose (core B).card := by
    have hle : (Fintype.card V + 1).choose ((core B).card + 1) ≤
        ((core B).card + 1) * (Fintype.card V + 1).choose ((core B).card + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact hle.trans_eq hmul
  rw [hBcard] at hsum
  calc ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card
      ≤ 2 ^ (core B).card *
          ((Fintype.card V - (core B).card) + 2 * (corePlus B).card + 1).choose
            (2 * (corePlus B).card + 1) := hsum
    _ ≤ 2 ^ (core B).card * (Fintype.card V + 1).choose ((core B).card + 1) :=
        Nat.mul_le_mul_left _ hch
    _ ≤ 2 ^ (core B).card * ((Fintype.card V + 1) * (Fintype.card V).choose (core B).card) :=
        Nat.mul_le_mul_left _ hch'
    _ = (Fintype.card V + 1) * (2 ^ (core B).card * (Fintype.card V).choose (core B).card) := by
        ring

/-- **Candidate profile count bound (`main.tex`, lines 243–248):** if $s \ge 1$, $t \le n - k$,
$2s \le k$, and $2k < n$, then the number of weak compositions of $t$ into $s$ parts satisfies
$\binom{t + s - 1}{s - 1} \le \binom{n}{s - 1} \le \binom{n}{k}$. -/
theorem candidate_profiles_le_choose {n k s t : ℕ}
    (hs1 : 1 ≤ s) (ht : t ≤ n - k) (hs : 2 * s ≤ k) (hk : 2 * k < n) :
    (t + s - 1).choose (s - 1) ≤ n.choose k := by
  have h1 : (t + s - 1).choose (s - 1) ≤ n.choose (s - 1) :=
    Nat.choose_le_choose (s - 1) (by omega)
  have h2 : n.choose (s - 1) ≤ n.choose k :=
    choose_le_choose_of_le_half (by omega) (by omega)
  exact h1.trans h2

end StateBounds

/-! ## Exact numerical bounds for the $1.89^n$ base (Theorem 1) -/

section NumericalBounds

/-- **Branch 1 base bound (`main.tex`, line 261):**
$2 (3/4)^{99/500} < 1.8893 < 1.89$. -/
theorem branch1_base_lt :
    (2 : ℝ) * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500) < (18893 : ℝ) / 10000 := by
  have h1 : ((3 : ℝ) / 4) * (10029 / 10000) ≤ ((18893 : ℝ) / 20000) ^ 5 := by norm_num
  have h2 : (10293 : ℝ) / 10000 ≤ ((10029 : ℝ) / 10000) ^ 10 := by norm_num
  have h3 : (4 : ℝ) / 3 < ((10293 : ℝ) / 10000) ^ 10 := by norm_num
  have h4 : (4 : ℝ) / 3 < ((10029 : ℝ) / 10000) ^ 100 := by
    calc (4 : ℝ) / 3 < ((10293 : ℝ) / 10000) ^ 10 := h3
      _ ≤ (((10029 : ℝ) / 10000) ^ 10) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
      _ = ((10029 : ℝ) / 10000) ^ 100 := by rw [← pow_mul]
  have hpow : ((3 : ℝ) / 4) ^ 99 < ((18893 : ℝ) / 20000) ^ 500 := by
    calc ((3 : ℝ) / 4) ^ 99
        = ((3 : ℝ) / 4) ^ 100 * ((4 : ℝ) / 3) := by ring
      _ < ((3 : ℝ) / 4) ^ 100 * ((10029 : ℝ) / 10000) ^ 100 := by
          exact mul_lt_mul_of_pos_left h4 (by positivity)
      _ = (((3 : ℝ) / 4) * (10029 / 10000)) ^ 100 := (mul_pow _ _ 100).symm
      _ ≤ (((18893 : ℝ) / 20000) ^ 5) ^ 100 := pow_le_pow_left₀ (by norm_num) h1 100
      _ = ((18893 : ℝ) / 20000) ^ 500 := by rw [← pow_mul]
  have hrpow : (((3 : ℝ) / 4) ^ (99 : ℕ)) ^ ((1 : ℝ) / 500) <
      (((18893 : ℝ) / 20000) ^ (500 : ℕ)) ^ ((1 : ℝ) / 500) :=
    Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hrpow
  norm_num at hrpow
  linarith

/-- **Branch 1 asymptotic bound (`main.tex`, lines 256–261):** when $500 k \ge 99 n$,
$2^n (3/4)^k \le (189/100)^n$. -/
theorem branch1_bound_le {n k : ℕ} (hk : 99 * n ≤ 500 * k) :
    (2 : ℝ) ^ n * ((3 : ℝ) / 4) ^ k ≤ ((189 : ℝ) / 100) ^ n := by
  have hkReal : (99 : ℝ) / 500 * (n : ℝ) ≤ (k : ℝ) := by
    have hk' : ((99 * n : ℕ) : ℝ) ≤ ((500 * k : ℕ) : ℝ) := Nat.cast_le.mpr hk
    push_cast at hk'
    linarith
  have h1 : ((3 : ℝ) / 4) ^ k ≤ ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hkReal
  have h2 : (2 : ℝ) ^ n * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500 * (n : ℝ)) =
      ((2 : ℝ) * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500)) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast (((3 : ℝ) / 4) ^ ((99 : ℝ) / 500)),
      ← Real.rpow_mul (by norm_num)]
  have hbase : (2 : ℝ) * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500) ≤ (189 : ℝ) / 100 := by
    linarith [branch1_base_lt]
  calc (2 : ℝ) ^ n * ((3 : ℝ) / 4) ^ k
      ≤ (2 : ℝ) ^ n * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2 : ℝ) * ((3 : ℝ) / 4) ^ ((99 : ℝ) / 500)) ^ n := h2
    _ ≤ ((189 : ℝ) / 100) ^ n := pow_le_pow_left₀ (by positivity) hbase n

/-- **Branch 2 base bound (`main.tex`, lines 277–278):**
$\frac{500}{401} (\frac{802}{99})^{99/500} < 1.887 < 1.89$. -/
theorem branch2_base_lt :
    ((500 : ℝ) / 401) * ((802 : ℝ) / 99) ^ ((99 : ℝ) / 500) < (1887 : ℝ) / 1000 := by
  set A : ℝ := (756687 : ℝ) / 500000
  have hApos : 0 < A := by norm_num [A]
  have h1 : (802 : ℝ) / 99 < (10205 / 10000) * A ^ 5 := by norm_num [A]
  have h2 : ((10205 : ℝ) / 10000) ^ 10 < 1225 / 1000 := by norm_num
  have h3 : ((1225 : ℝ) / 1000) ^ 10 < A ^ 5 := by norm_num [A]
  have h4 : ((10205 : ℝ) / 10000) ^ 99 < A ^ 5 := by
    calc ((10205 : ℝ) / 10000) ^ 99
        ≤ ((10205 : ℝ) / 10000) ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (((10205 : ℝ) / 10000) ^ 10) ^ 10 := by rw [← pow_mul]
      _ ≤ ((1225 : ℝ) / 1000) ^ 10 := pow_le_pow_left₀ (by positivity) h2.le 10
      _ < A ^ 5 := h3
  have hpow : ((802 : ℝ) / 99) ^ 99 < A ^ 500 := by
    calc ((802 : ℝ) / 99) ^ 99
        ≤ ((10205 / 10000) * A ^ 5) ^ 99 := pow_le_pow_left₀ (by norm_num) h1.le 99
      _ = ((10205 : ℝ) / 10000) ^ 99 * (A ^ 5) ^ 99 := mul_pow _ _ 99
      _ < A ^ 5 * (A ^ 5) ^ 99 := mul_lt_mul_of_pos_right h4 (by positivity)
      _ = A ^ 500 := by rw [← pow_mul, ← pow_add]
  have hrpow : (((802 : ℝ) / 99) ^ (99 : ℕ)) ^ ((1 : ℝ) / 500) <
      (A ^ (500 : ℕ)) ^ ((1 : ℝ) / 500) :=
    Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul hApos.le] at hrpow
  norm_num at hrpow
  have hmul := mul_lt_mul_of_pos_left hrpow (show (0 : ℝ) < 500 / 401 by norm_num)
  have hval : ((500 : ℝ) / 401) * A = 1887 / 1000 := by norm_num [A]
  linarith

/-- **Branch 2 asymptotic bound (`main.tex`, lines 263–279):** when $500 k < 99 n$,
$2^k \binom{n}{k} \le (1887/1000)^n \le (189/100)^n$. -/
theorem branch2_bound_le {n k : ℕ} (hk : 500 * k < 99 * n) :
    (2 : ℝ) ^ k * (n.choose k : ℝ) ≤ ((189 : ℝ) / 100) ^ n := by
  set x : ℝ := (99 : ℝ) / 802
  have hxpos : 0 < x := by norm_num [x]
  have hxle1 : x ≤ 1 := by norm_num [x]
  have hkn : k ≤ n := by omega
  have hbinom : (2 : ℝ) ^ k * (n.choose k : ℝ) * x ^ k ≤ (1 + 2 * x) ^ n := by
    have hpow := add_pow (2 * x) (1 : ℝ) n
    rw [add_comm (2 * x) 1] at hpow
    rw [hpow]
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun j => (2 * x) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ => by positivity) hmem
    calc (2 : ℝ) ^ k * (n.choose k : ℝ) * x ^ k
        = (2 * x) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
          rw [mul_pow, one_pow, mul_one]; ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), (2 * x) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) :=
          hsingle
  have hkReal : (k : ℝ) ≤ (99 : ℝ) / 500 * (n : ℝ) := by
    have hk' : ((500 * k : ℕ) : ℝ) ≤ ((99 * n : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hk)
    push_cast at hk'
    linarith
  have hxpow : x ^ ((99 : ℝ) / 500 * (n : ℝ)) ≤ x ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hxpos hxle1 hkReal
  have hmul : (2 : ℝ) ^ k * (n.choose k : ℝ) * x ^ ((99 : ℝ) / 500 * (n : ℝ)) ≤
      (1 + 2 * x) ^ n :=
    (mul_le_mul_of_nonneg_left hxpow (by positivity)).trans hbinom
  have hdiv : (2 : ℝ) ^ k * (n.choose k : ℝ) ≤
      ((500 : ℝ) / 401 * ((802 : ℝ) / 99) ^ ((99 : ℝ) / 500)) ^ n := by
    have h12x : 1 + 2 * x = (500 : ℝ) / 401 := by norm_num [x]
    have hinv : x⁻¹ = (802 : ℝ) / 99 := by norm_num [x]
    have hposPow : 0 < x ^ ((99 : ℝ) / 500 * (n : ℝ)) := Real.rpow_pos_of_pos hxpos _
    have hinvMul : (x ^ ((99 : ℝ) / 500 * (n : ℝ)))⁻¹ =
        (((802 : ℝ) / 99) ^ ((99 : ℝ) / 500)) ^ n := by
      rw [← Real.inv_rpow hxpos.le, hinv, ← Real.rpow_natCast (((802 : ℝ) / 99) ^ _),
        ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ k * (n.choose k : ℝ)
        = ((2 : ℝ) ^ k * (n.choose k : ℝ) * x ^ ((99 : ℝ) / 500 * (n : ℝ))) *
            (x ^ ((99 : ℝ) / 500 * (n : ℝ)))⁻¹ := by field_simp
      _ ≤ (1 + 2 * x) ^ n * (x ^ ((99 : ℝ) / 500 * (n : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hposPow.le)
      _ = ((500 : ℝ) / 401) ^ n * (((802 : ℝ) / 99) ^ ((99 : ℝ) / 500)) ^ n := by
          rw [h12x, hinvMul]
      _ = ((500 : ℝ) / 401 * ((802 : ℝ) / 99) ^ ((99 : ℝ) / 500)) ^ n := (mul_pow _ _ n).symm
  have hbase : ((500 : ℝ) / 401) * ((802 : ℝ) / 99) ^ ((99 : ℝ) / 500) ≤ (189 : ℝ) / 100 := by
    linarith [branch2_base_lt]
  exact hdiv.trans (pow_le_pow_left₀ (by positivity) hbase n)

end NumericalBounds

end Papers.arxiv_2608_19505

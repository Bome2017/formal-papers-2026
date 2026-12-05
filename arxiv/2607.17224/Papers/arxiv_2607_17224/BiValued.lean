module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17224.Defs
public import Papers.arxiv_2607_17224.IdenticalValuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bi-Valued Goods: Tight `(a / b)`-TEFX Round-Robin Algorithm and TMMS Impossibility

Formalization of Section 6 (`\label{sec:bival}`, `main.tex:615-633`) and Appendix A.6
(`main.tex:918-968`) of Kui-Wang Choi and Minming Li, *Temporal Fair Division of Indivisible
Goods with Structured Constraints* (`arXiv:2607.17224`).

**Algorithm 6 (`\label{alg:atefxbivalued}`, `main.tex:919-936`)** directly reuses
`Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation.bestGood` from `CslibFrontier`
for each agent's greedy item selection within each arriving round.

## Main definitions

* `biValuedRoundAux`, `biValuedSteps`, `biValuedRoundRobinAlloc`: **Algorithm 6
  (`\label{alg:atefxbivalued}`, `main.tex:919-936`)**, cross-round cyclic round-robin where
  each agent picks their highest-valued available item in `O_t` and the turn counter advances
  modulo `n`.

## Main results

* `isComplete_biValuedRoundRobinAlloc`: Algorithm 6 allocates all `m` goods.
* `card_prefixAlloc_biValuedRoundRobinAlloc_le`: at every round `t`, bundle sizes differ by at
  most `1` (`|A^t_j| ≤ |A^t_i| + 1`).
* `isAlphaTEFX_biValuedRoundRobinAlloc`, `thm_atefxbivalued`, `thm_atefxbivalued_tight`:
  **Theorem 7 (`\label{thm:atefxbivalued}`, `main.tex:624-627`)** and its tightness
  (`main.tex:960-966`).
* `cor_tmmsbival`: **Corollary 2 (`\label{cor:tmmsbival}`, `main.tex:630-632`)**, TMMS may not
  exist under bi-valued valuations.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Algorithm 6 (`\label{alg:atefxbivalued}`, `main.tex:919-936`) -/

section Algorithm6

variable {n m T : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Inner loop of **Algorithm 6 (`\label{alg:atefxbivalued}`, `main.tex:928-933`)**: while goods
remain in the current round `rem`, assigns agent `i = c % n` their most valuable remaining good
`W.bestGood i rem hrem` and advances `c ↦ c + 1` (so the next agent is `(c + 1) % n`). -/
@[expose] def biValuedRoundAux (W : AdditiveValuation n m R) (hn : 0 < n) :
    ℕ → Finset (Fin m) → BundleAllocation n m → ℕ → BundleAllocation n m × ℕ
  | 0, _, A, c => (A, c)
  | fuel + 1, rem, A, c =>
    if hrem : rem.Nonempty then
      let i : Fin n := ⟨c % n, Nat.mod_lt c hn⟩
      let g := W.bestGood i rem hrem
      if hg : g ∉ A.allocatedGoods then
        biValuedRoundAux W hn fuel (rem.erase g) (A.giveGood i g hg) (c + 1)
      else
        (A, c)
    else
      (A, c)

/-- Outer loop of **Algorithm 6 (`\label{alg:atefxbivalued}`, `main.tex:926-934`)**: processes
the first `k` rounds (`0, …, k - 1`) carrying the round-robin counter `c` across rounds. -/
@[expose] def biValuedSteps (I : TemporalInstance n m T R) (hn : 0 < n) :
    ∀ k ≤ T, BundleAllocation n m × ℕ
  | 0, _ => (BundleAllocation.empty, 0)
  | k + 1, hk =>
    let prev := biValuedSteps I hn k (Nat.le_of_succ_le hk)
    let O := I.roundGoods ⟨k, hk⟩
    biValuedRoundAux I.val hn O.card O prev.1 prev.2

/-- Full allocation produced by **Algorithm 6**: processes all `T`
rounds via cyclic cross-round greedy selection (`W.bestGood`). -/
@[expose] def biValuedRoundRobinAlloc (I : TemporalInstance n m T R) (hn : 0 < n) :
    BundleAllocation n m :=
  (biValuedSteps I hn T le_rfl).1

private theorem biValuedRoundAux_spec (W : AdditiveValuation n m R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (rem : Finset (Fin m)) (A : BundleAllocation n m) (c : ℕ),
      rem.card = fuel →
      Disjoint A.allocatedGoods rem →
      (∀ k : Fin n, (A.bundle k).card = ((Finset.range c).filter fun r => r % n = k.val).card) →
      let res := biValuedRoundAux W hn fuel rem A c
      res.1.allocatedGoods = A.allocatedGoods ∪ rem ∧
      res.2 = c + rem.card ∧
      (∀ k : Fin n,
        (res.1.bundle k).card = ((Finset.range res.2).filter fun r => r % n = k.val).card) ∧
      (∀ (k : Fin n) (x : Fin m), x ∈ A.allocatedGoods →
        (x ∈ res.1.bundle k ↔ x ∈ A.bundle k))
  | 0, rem, A, c, hcard, _, hbal => by
    have hrem : rem = ∅ := Finset.card_eq_zero.1 hcard
    subst hrem
    refine ⟨by simp [biValuedRoundAux], by simp [biValuedRoundAux], hbal, fun _ _ _ => Iff.rfl⟩
  | fuel + 1, rem, A, c, hcard, hdisj, hbal => by
    have hrem : rem.Nonempty := Finset.card_pos.1 (by omega)
    set i : Fin n := ⟨c % n, Nat.mod_lt c hn⟩
    set g : Fin m := W.bestGood i rem hrem
    have hg_rem : g ∈ rem := W.bestGood_mem i rem hrem
    have hg : g ∉ A.allocatedGoods := Finset.disjoint_right.1 hdisj hg_rem
    have hcard_er : (rem.erase g).card = fuel := by
      rw [Finset.card_erase_of_mem hg_rem, hcard]
      omega
    have hdisj' : Disjoint (A.giveGood i g hg).allocatedGoods (rem.erase g) := by
      rw [BundleAllocation.allocatedGoods_giveGood, Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase g rem, hdisj.mono_right (Finset.erase_subset g rem)⟩
    have hbal' : ∀ k : Fin n,
        ((A.giveGood i g hg).bundle k).card =
          ((Finset.range (c + 1)).filter fun r => r % n = k.val).card := by
      intro k
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : c ∉ (Finset.range c).filter fun r => r % n = k.val := fun h =>
        Finset.notMem_range_self (Finset.mem_filter.1 h).1
      rcases eq_or_ne k i with rfl | hki
      · have hmod : c % n = i.val := rfl
        rw [ite_eq_left hmod, Finset.card_insert_of_notMem hnot,
          BundleAllocation.giveGood_bundle_self,
          Finset.card_insert_of_notMem
            (fun hm => hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hm⟩)),
          hbal i]
      · have hmod : c % n ≠ k.val := fun h => hki (Fin.ext h.symm)
        rw [ite_eq_right hmod, BundleAllocation.giveGood_bundle_of_ne _ _ hg hki, hbal k]
    have ih := biValuedRoundAux_spec W hn fuel (rem.erase g) (A.giveGood i g hg) (c + 1)
      hcard_er hdisj' hbal'
    dsimp only [biValuedRoundAux]
    rw [dite_eq_left hrem, dite_eq_left hg]
    obtain ⟨halloc_ih, hcnt_ih, hbal_ih, hpres_ih⟩ := ih
    refine ⟨?_, ?_, hbal_ih, ?_⟩
    · rw [halloc_ih, BundleAllocation.allocatedGoods_giveGood]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hxg : x = g
      · subst hxg; simp [hg_rem]
      · tauto
    · rw [hcnt_ih, hcard_er, hcard]; omega
    · intro k x hx
      have hx_in' : x ∈ (A.giveGood i g hg).allocatedGoods := by
        rw [BundleAllocation.allocatedGoods_giveGood]
        exact Finset.mem_insert_of_mem hx
      rw [hpres_ih k x hx_in']
      have hxg : x ≠ g := fun e => hg (e ▸ hx)
      rcases eq_or_ne k i with rfl | hki
      · rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert, or_iff_right hxg]
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hki]

private theorem biValuedSteps_spec (I : TemporalInstance n m T R) (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k ≤ T),
      let res := biValuedSteps I hn k hk
      res.1.allocatedGoods = (Finset.univ.filter fun g : Fin m => (I.arrival g).val < k) ∧
      (∀ i : Fin n,
        (res.1.bundle i).card = ((Finset.range res.2).filter fun r => r % n = i.val).card)
  | 0, _ => ⟨by ext g; simp [biValuedSteps], fun i => by simp [biValuedSteps]⟩
  | k + 1, hk => by
    obtain ⟨halloc_p, hbal_p⟩ := biValuedSteps_spec I hn k (Nat.le_of_succ_le hk)
    set prev := biValuedSteps I hn k (Nat.le_of_succ_le hk)
    set O := I.roundGoods ⟨k, hk⟩
    have hdisj : Disjoint prev.1.allocatedGoods O := by
      rw [halloc_p, Finset.disjoint_left]
      intro g hg1 hg2
      have h1 : (I.arrival g).val < k := (Finset.mem_filter.1 hg1).2
      have h2 : I.arrival g = ⟨k, hk⟩ := (I.mem_roundGoods ⟨k, hk⟩ g).1 hg2
      have h2' : (I.arrival g).val = k := congrArg Fin.val h2
      omega
    obtain ⟨halloc_r, _, hbal_r, _⟩ :=
      biValuedRoundAux_spec I.val hn O.card O prev.1 prev.2 rfl hdisj hbal_p
    dsimp only [biValuedSteps]
    refine ⟨?_, hbal_r⟩
    rw [halloc_r, halloc_p]
    ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, O,
      TemporalInstance.mem_roundGoods, Fin.ext_iff]
    omega

private theorem biValuedSteps_prefix_stable (I : TemporalInstance n m T R) (hn : 0 < n)
    (k : ℕ) (hk : k ≤ T) (j : ℕ) (hj : j ≤ T) (hkj : k ≤ j) (i : Fin n) (g : Fin m)
    (hg : (I.arrival g).val < k) :
    g ∈ (biValuedSteps I hn j hj).1.bundle i ↔ g ∈ (biValuedSteps I hn k hk).1.bundle i := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; omega
  | succ j ih =>
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · rfl
    · have hle : k ≤ j := by omega
      have hjt : j ≤ T := Nat.le_of_succ_le hj
      obtain ⟨halloc_p, hbal_p⟩ := biValuedSteps_spec I hn j hjt
      set prev := biValuedSteps I hn j hjt
      set O := I.roundGoods ⟨j, hj⟩
      have hdisj : Disjoint prev.1.allocatedGoods O := by
        rw [halloc_p, Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : (I.arrival x).val < j := (Finset.mem_filter.1 hx1).2
        have h2 : (I.arrival x).val = j := congrArg Fin.val ((I.mem_roundGoods ⟨j, hj⟩ x).1 hx2)
        omega
      obtain ⟨_, _, _, hpres⟩ :=
        biValuedRoundAux_spec I.val hn O.card O prev.1 prev.2 rfl hdisj hbal_p
      have hg_in : g ∈ prev.1.allocatedGoods := by
        rw [halloc_p, Finset.mem_filter]
        exact ⟨Finset.mem_univ g, lt_of_lt_of_le hg hle⟩
      dsimp only [biValuedSteps]
      rw [hpres i g hg_in]
      exact ih hjt hle

/-- **Algorithm 6**: allocates all `m` goods (`IsComplete`). -/
theorem isComplete_biValuedRoundRobinAlloc (I : TemporalInstance n m T R) (hn : 0 < n) :
    (biValuedRoundRobinAlloc I hn).IsComplete := by
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
  have h := (biValuedSteps_spec I hn T le_rfl).1
  rw [biValuedRoundRobinAlloc, h]
  ext g
  simp

private theorem prefixAlloc_biValuedRoundRobinAlloc_eq (I : TemporalInstance n m T R) (hn : 0 < n)
    (t : Fin T) :
    I.prefixAlloc (biValuedRoundRobinAlloc I hn) t =
      (biValuedSteps I hn (t.val + 1) t.isLt).1 := by
  ext i g
  simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
    TemporalInstance.mem_prefixGoods, Fin.le_iff_val_le_val, biValuedRoundRobinAlloc]
  constructor
  · rintro ⟨hgA, hle⟩
    exact (biValuedSteps_prefix_stable I hn (t.val + 1) t.isLt T le_rfl t.isLt i g
      (Nat.lt_succ_of_le hle)).1 hgA
  · intro hgA
    have halloc := (biValuedSteps_spec I hn (t.val + 1) t.isLt).1
    have hg_lt : (I.arrival g).val < t.val + 1 := by
      have hm : g ∈ (biValuedSteps I hn (t.val + 1) t.isLt).1.allocatedGoods :=
        BundleAllocation.mem_allocatedGoods.2 ⟨i, hgA⟩
      rw [halloc, Finset.mem_filter] at hm
      exact hm.2
    exact ⟨(biValuedSteps_prefix_stable I hn (t.val + 1) t.isLt T le_rfl t.isLt i g hg_lt).2 hgA,
      Nat.le_of_lt_succ hg_lt⟩

/-- Key size-balance invariant of **Algorithm 6 (`main.tex:944`)**: at every round `t`, any two
agents' prefix bundles differ in cardinality by at most `1`. -/
theorem card_prefixAlloc_biValuedRoundRobinAlloc_le (I : TemporalInstance n m T R) (hn : 0 < n)
    (t : Fin T) (i j : Fin n) :
    ((I.prefixAlloc (biValuedRoundRobinAlloc I hn) t).bundle j).card ≤
      ((I.prefixAlloc (biValuedRoundRobinAlloc I hn) t).bundle i).card + 1 := by
  rw [prefixAlloc_biValuedRoundRobinAlloc_eq I hn t]
  have hbal := (biValuedSteps_spec I hn (t.val + 1) t.isLt).2
  rw [hbal j, hbal i, card_range_filter_mod_eq hn j.isLt, card_range_filter_mod_eq hn i.isLt]
  split_ifs <;> omega

end Algorithm6

/-! ### Part 2: Theorem 7 & Tightness -/

section Theorem7

variable {n m T : ℕ}

/-- Correctness of **Algorithm 6**: for every bi-valued instance
with tiers `0 < a ≤ b`, `biValuedRoundRobinAlloc` yields an `(a / b)`-TEFX allocation. -/
theorem isAlphaTEFX_biValuedRoundRobinAlloc {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    {a b : ℝ} (hbi : I.IsBiValued a b) :
    I.IsAlphaTEFX (a / b) (biValuedRoundRobinAlloc I hn) := by
  obtain ⟨ha, hab, hvals⟩ := (TemporalInstance.isBiValued_iff I a b).1 hbi
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [TemporalInstance.isAlphaTEFX_iff]
  intro t
  rw [isAlphaEFX_iff]
  intro i j g hg
  set A := biValuedRoundRobinAlloc I hn
  have hcard_le : ((I.prefixAlloc A t).bundle j \ {g}).card ≤
      ((I.prefixAlloc A t).bundle i).card := by
    have h1 : ((I.prefixAlloc A t).bundle j).card ≤ ((I.prefixAlloc A t).bundle i).card + 1 :=
      card_prefixAlloc_biValuedRoundRobinAlloc_le I hn t i j
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
    omega
  have hwt_lb (x : Fin m) : a ≤ I.val.weight i x := by
    rcases hvals i x with h | h
    · exact le_of_eq h.symm
    · exact h ▸ hab
  have hwt_ub (x : Fin m) : I.val.weight i x ≤ b := by
    rcases hvals i x with h | h
    · exact h ▸ hab
    · exact le_of_eq h
  have hvi_lb : (((I.prefixAlloc A t).bundle i).card : ℝ) * a ≤
      I.val.bundleVal i ((I.prefixAlloc A t).bundle i) := by
    calc (((I.prefixAlloc A t).bundle i).card : ℝ) * a
        = ∑ _x ∈ (I.prefixAlloc A t).bundle i, a := by simp
      _ ≤ ∑ x ∈ (I.prefixAlloc A t).bundle i, I.val.weight i x :=
          Finset.sum_le_sum fun x _ => hwt_lb x
  have hvj_ub : I.val.bundleVal i ((I.prefixAlloc A t).bundle j \ {g}) ≤
      (((I.prefixAlloc A t).bundle i).card : ℝ) * b := by
    calc I.val.bundleVal i ((I.prefixAlloc A t).bundle j \ {g})
        ≤ ∑ _x ∈ (I.prefixAlloc A t).bundle j \ {g}, b :=
          Finset.sum_le_sum fun x _ => hwt_ub x
      _ = (((I.prefixAlloc A t).bundle j \ {g}).card : ℝ) * b := by simp
      _ ≤ (((I.prefixAlloc A t).bundle i).card : ℝ) * b := by
          have hle_r : (((I.prefixAlloc A t).bundle j \ {g}).card : ℝ) ≤
              (((I.prefixAlloc A t).bundle i).card : ℝ) := by exact_mod_cast hcard_le
          exact mul_le_mul_of_nonneg_right hle_r (le_of_lt hb)
  calc (a / b) * I.val.bundleVal i ((I.prefixAlloc A t).bundle j \ {g})
      ≤ (a / b) * ((((I.prefixAlloc A t).bundle i).card : ℝ) * b) :=
        mul_le_mul_of_nonneg_left hvj_ub (div_nonneg (le_of_lt ha) (le_of_lt hb))
    _ = (((I.prefixAlloc A t).bundle i).card : ℝ) * a := by
        rw [mul_left_comm, div_mul_cancel₀ _ (ne_of_gt hb)]
    _ ≤ I.val.bundleVal i ((I.prefixAlloc A t).bundle i) := hvi_lb

/-- **Theorem 7 (`\label{thm:atefxbivalued}`, `main.tex:624-627`)**: for every bi-valued
temporal fair division instance with positive tiers `b ≥ a > 0`, a complete `(a / b)`-TEFX
allocation exists and is computed in polynomial time by Algorithm 6 (`biValuedRoundRobinAlloc`). -/
theorem thm_atefxbivalued {I : TemporalInstance n m T ℝ} (hn : 0 < n) {a b : ℝ}
    (hbi : I.IsBiValued a b) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsAlphaTEFX (a / b) A :=
  ⟨biValuedRoundRobinAlloc I hn, isComplete_biValuedRoundRobinAlloc I hn,
    isAlphaTEFX_biValuedRoundRobinAlloc hn hbi⟩

/-- **Tightness of Theorem 7 (`\label{thm:atefxbivalued}`, `main.tex:960-966`)**: for any
`0 < a ≤ b` and any `α > a / b`, the 2-agent, 3-good, 2-round bi-valued instance
`O_0 = {g₀, g₁}` (value `a`), `O_1 = {g₂}` (value `b`) admits no complete `α`-TEFX allocation. -/
theorem thm_atefxbivalued_tight {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : a / b < α) :
    ∃ I : TemporalInstance 2 3 2 ℝ,
      I.IsBiValued a b ∧ I.IsIdenticalValuation ∧
        ¬ ∃ A : BundleAllocation 2 3, A.IsComplete ∧ I.IsAlphaTEFX α A := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let I : TemporalInstance 2 3 2 ℝ :=
    { val :=
        { weight := fun _ g => if g.val < 2 then a else b
          weight_nonneg := fun _ g => by split_ifs <;> linarith }
      arrival := fun g => if g.val < 2 then 0 else 1 }
  have hbi : I.IsBiValued a b := by
    rw [TemporalInstance.isBiValued_iff]
    refine ⟨ha, hab, fun _ g => ?_⟩
    fin_cases g <;> simp [I]
  have hid : I.IsIdenticalValuation := by
    rw [TemporalInstance.isIdenticalValuation_iff]
    intro _ _ _; rfl
  refine ⟨I, hbi, hid, ?_⟩
  rintro ⟨A, hcomp, hTEFX⟩
  rw [TemporalInstance.isAlphaTEFX_iff] at hTEFX
  have hα_pos : 0 < α := lt_trans (div_pos ha hb) hα
  have hmem (g : Fin 3) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨k, hk⟩ := hcomp g
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have hdisj {g : Fin 3} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have hp0 : I.prefixGoods 0 = {0, 1} := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_insert, Finset.mem_singleton, I]
    fin_cases g <;> decide
  have hp1 : I.prefixGoods 1 = Finset.univ := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_univ, iff_true, I]
    fin_cases g <;> decide
  have hdiff_01 : (0 ∈ A.bundle 0 ∧ 1 ∈ A.bundle 1) ∨ (0 ∈ A.bundle 1 ∧ 1 ∈ A.bundle 0) := by
    rcases hmem 0 with h00 | h01 <;> rcases hmem 1 with h10 | h11
    · exfalso
      have h0_in : (0 : Fin 3) ∈ (I.prefixAlloc A 0).bundle 0 := by
        rw [TemporalInstance.prefixAlloc_bundle, hp0]; exact Finset.mem_inter.2 ⟨h00, by decide⟩
      have h1_in : (1 : Fin 3) ∈ (I.prefixAlloc A 0).bundle 0 \ {0} := by
        rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp0]
        exact ⟨Finset.mem_inter.2 ⟨h10, by decide⟩, by decide⟩
      have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 0) 1 0 0 h0_in
      have hb1_empty : (I.prefixAlloc A 0).bundle 1 = ∅ := by
        ext x
        simp only [TemporalInstance.prefixAlloc_bundle, hp0, Finset.mem_inter,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hx h01x
        rcases h01x with rfl | rfl
        · exact hdisj h00 hx
        · exact hdisj h10 hx
      rw [hb1_empty, AdditiveValuation.bundleVal_empty] at hle
      have hge : a ≤ I.val.bundleVal 1 ((I.prefixAlloc A 0).bundle 0 \ {0}) :=
        Finset.single_le_sum (fun x _ => I.val.weight_nonneg 1 x) h1_in
      have hpos_prod : 0 < α * I.val.bundleVal 1 ((I.prefixAlloc A 0).bundle 0 \ {0}) :=
        mul_pos hα_pos (lt_of_lt_of_le ha hge)
      linarith
    · exact Or.inl ⟨h00, h11⟩
    · exact Or.inr ⟨h01, h10⟩
    · exfalso
      have h0_in : (0 : Fin 3) ∈ (I.prefixAlloc A 0).bundle 1 := by
        rw [TemporalInstance.prefixAlloc_bundle, hp0]; exact Finset.mem_inter.2 ⟨h01, by decide⟩
      have h1_in : (1 : Fin 3) ∈ (I.prefixAlloc A 0).bundle 1 \ {0} := by
        rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp0]
        exact ⟨Finset.mem_inter.2 ⟨h11, by decide⟩, by decide⟩
      have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 0) 0 1 0 h0_in
      have hb0_empty : (I.prefixAlloc A 0).bundle 0 = ∅ := by
        ext x
        simp only [TemporalInstance.prefixAlloc_bundle, hp0, Finset.mem_inter,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hx h01x
        rcases h01x with rfl | rfl
        · exact hdisj hx h01
        · exact hdisj hx h11
      rw [hb0_empty, AdditiveValuation.bundleVal_empty] at hle
      have hge : a ≤ I.val.bundleVal 0 ((I.prefixAlloc A 0).bundle 1 \ {0}) :=
        Finset.single_le_sum (fun x _ => I.val.weight_nonneg 0 x) h1_in
      have hpos_prod : 0 < α * I.val.bundleVal 0 ((I.prefixAlloc A 0).bundle 1 \ {0}) :=
        mul_pos hα_pos (lt_of_lt_of_le ha hge)
      linarith
  have hcontra : ∀ (i j : Fin 2) (g₀ g₁ : Fin 3),
      g₀ ≠ g₁ → g₀ ≠ 2 → g₁ ≠ 2 → g₀.val < 2 → g₁.val < 2 →
      g₀ ∈ A.bundle j → g₁ ∈ A.bundle i → (2 : Fin 3) ∈ A.bundle j → i ≠ j → False := by
    intro i j g₀ g₁ hne01 hne02 hne12 hg0_lt hg1_lt hg0j hg1i h2j hij
    have hg0_in : g₀ ∈ (I.prefixAlloc A 1).bundle j := by
      rw [TemporalInstance.prefixAlloc_bundle, hp1, Finset.inter_univ]; exact hg0j
    have h2_in : (2 : Fin 3) ∈ (I.prefixAlloc A 1).bundle j \ {g₀} := by
      rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp1, Finset.inter_univ]
      exact ⟨h2j, by simpa using hne02.symm⟩
    have hbi_eq : (I.prefixAlloc A 1).bundle i = {g₁} := by
      ext x
      rw [TemporalInstance.prefixAlloc_bundle, hp1, Finset.inter_univ, Finset.mem_singleton]
      refine ⟨fun hx => ?_, fun h => h ▸ hg1i⟩
      have hx_ne : ∀ y ∈ A.bundle j, x ≠ y := fun y hy e =>
        hij (A.eq_of_mem_bundle (e ▸ hx) hy)
      have hx0 : x ≠ g₀ := hx_ne g₀ hg0j
      have hx2 : x ≠ 2 := hx_ne 2 h2j
      fin_cases x <;> fin_cases g₀ <;> fin_cases g₁ <;> simp_all
    have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 1) i j g₀ hg0_in
    have hvi : I.val.bundleVal i ((I.prefixAlloc A 1).bundle i) = a := by
      rw [hbi_eq, AdditiveValuation.bundleVal, Finset.sum_singleton]
      simp [I, hg1_lt]
    have hvj : b ≤ I.val.bundleVal i ((I.prefixAlloc A 1).bundle j \ {g₀}) := by
      have hw2 : I.val.weight i 2 = b := by simp [I]
      rw [← hw2]
      exact Finset.single_le_sum (fun x _ => I.val.weight_nonneg i x) h2_in
    have hαb_gt : a < α * b := (div_lt_iff₀ hb).1 hα
    have hmul : α * b ≤ α * I.val.bundleVal i ((I.prefixAlloc A 1).bundle j \ {g₀}) :=
      mul_le_mul_of_nonneg_left hvj (le_of_lt hα_pos)
    linarith
  rcases hdiff_01 with ⟨h00, h11⟩ | ⟨h01, h10⟩ <;> rcases hmem 2 with h20 | h21
  · exact hcontra 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) h00 h11 h20
      (by decide)
  · exact hcontra 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) h11 h00 h21
      (by decide)
  · exact hcontra 1 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) h10 h01 h20
      (by decide)
  · exact hcontra 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) h01 h10 h21
      (by decide)

end Theorem7

/-! ### Part 3: Corollary 2 (`\label{cor:tmmsbival}`, `main.tex:630-632`) -/

section Corollary2

/-- **Corollary 2 (`\label{cor:tmmsbival}`, `main.tex:630-632`)**: for every `T ≥ 2`, there
exists a 2-agent bi-valued (`{1, 2}`) temporal fair division instance admitting no complete TMMS
allocation (immediately reusing the instance from Theorem 6). -/
theorem cor_tmmsbival (T : ℕ) (hT : 2 ≤ T) :
    ∃ (m : ℕ) (I : TemporalInstance 2 m T ℝ),
      I.IsBiValuedInstance ∧
        ¬ ∃ A : BundleAllocation 2 m, A.IsComplete ∧ I.IsTMMS (by decide) A :=
  ⟨3, tmmsIdenticalValInstance T hT,
    (TemporalInstance.isBiValuedInstance_iff _).2 ⟨1, 2, tmmsIdenticalValInstance_isBiValued T hT⟩,
    not_exists_tmms_tmmsIdenticalValInstance T hT⟩

end Corollary2

end Papers.arxiv_2607_17224

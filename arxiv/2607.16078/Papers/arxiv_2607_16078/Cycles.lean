module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.LCATrees
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith

/-!
# Solving Paths and Cycles (Section 3.1 Remark & Section 4)

This module formalizes:
1. The Section 3.1 remark (line 852 of `arXiv:2607.16078`) that every path graph `pathGraph k`
   has visibility at most `2` and is therefore an LCA tree (solvable in linear time `O(k)` via
   `solveLCATreeGeneral`).
2. Section 4 (lines 868–873):
   * General cycle decomposition (`optRev_eq_max_commitAll_or_singletonNo`): on any graph (in
     particular `cycleGraph n`), the optimum is the maximum of buying all vertices in `P` and
     leaving some `u ∈ P` unbought (`Commitment.singletonNo u`).
   * Unrolling a cycle `cycleGraph n` (`n ≥ 3`) at a No-committed priceable vertex `p ∈ P` into a
     path `pathGraph (n + 1)` with endpoints committed to No (`optRev_cycle_singletonNo_eq_path`),
     and when `p` has no priceable neighbors (`n ≥ 4`), into `pathGraph (n - 3)` with no
     commitments (`optRev_cycle_singletonNo_eq_shortPath`).
   * Even-cycle split and join (`isBipartite_cycleGraph_even`,
     `optRev_evenCycle_singletonYes_eq_path`, `optRev_evenCycle_eq_max_paths`): since
     `cycleGraph (2 * m)` (`m ≥ 2`) is bipartite, LP duality (`exists_optimal_dual_real`,
     `complementary_slackness_vc`) splits a Yes-committed priceable vertex `p` into two
     Yes-committed endpoints `0` and `2 * m` of `pathGraph (2 * m + 1)`, reducing an even cycle to
     two path subproblems.

## Main definitions

* `Papers.arxiv_2607_16078.cycleUnroll`: unrolling map `Fin (n + 1) → Fin n` splitting `p` into
  endpoints `0` and `Fin.last n`.

## Main results

* `Papers.arxiv_2607_16078.visibilityNum_pathGraph_le_two`,
  `Papers.arxiv_2607_16078.isLCATree_pathGraph`,
  `Papers.arxiv_2607_16078.pathGraph_linear_time_solvable`.
* `Papers.arxiv_2607_16078.optRev_eq_max_commitAll_or_singletonNo`.
* `Papers.arxiv_2607_16078.optRev_cycle_singletonNo_eq_path`,
  `Papers.arxiv_2607_16078.optRev_cycle_singletonNo_eq_shortPath`.
* `Papers.arxiv_2607_16078.isBipartite_cycleGraph_even`,
  `Papers.arxiv_2607_16078.optRev_evenCycle_singletonYes_eq_path`,
  `Papers.arxiv_2607_16078.optRev_evenCycle_eq_max_paths`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph

/-! ### Paths Are LCA Trees of Visibility at Most 2 -/

section PathLCA

/-- Discrete intermediate value property on `pathGraph k`: any walk from `a` to `c` hits every
vertex `b` strictly between `a` and `c`. -/
private lemma mem_support_of_between_pathGraph {k : ℕ} :
    ∀ {a c : Fin k} (q : (pathGraph k).Walk a c) {b : Fin k},
      (a < b ∧ b < c) ∨ (c < b ∧ b < a) → b ∈ q.support
  | _, _, .nil, _, h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | a, c, .cons (v := d) had q', b, h => by
    rw [Walk.support_cons, List.mem_cons]
    have hstep := pathGraph_adj.mp had
    by_cases hdb : d = b
    · right; subst hdb; exact Walk.start_mem_support q'
    · right
      refine mem_support_of_between_pathGraph q' ?_
      rcases h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
      · left; exact ⟨by omega, hbc⟩
      · right; exact ⟨hcb, by omega⟩

/-- Every path graph `pathGraph k` has visibility number at most `2` for any priceable set `P`. -/
theorem visibilityNum_pathGraph_le_two (k : ℕ) (P : Finset (Fin k)) :
    visibilityNum (pathGraph k) P ≤ 2 := by
  classical
  rw [visibilityNum_le_iff]
  intro u huF
  let leftP := (visiblePriceable (pathGraph k) P u).filter (fun p => p < u)
  let rightP := (visiblePriceable (pathGraph k) P u).filter (fun p => u < p)
  have hsub : visiblePriceable (pathGraph k) P u ⊆ leftP ∪ rightP := by
    intro p hp
    have hpP : p ∈ P := (mem_visiblePriceable.mp hp).1
    have hne : p ≠ u := fun h => huF (h ▸ hpP)
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hlt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hgt⟩)
  have hleft_card : leftP.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hvis₁ : CanSee (pathGraph k) P u p₁ := (mem_visiblePriceable.mp hp₁'.1).2
    have hvis₂ : CanSee (pathGraph k) P u p₂ := (mem_visiblePriceable.mp hp₂'.1).2
    have hp₁P : p₁ ∈ P := (mem_visiblePriceable.mp hp₁'.1).1
    have hp₂P : p₂ ∈ P := (mem_visiblePriceable.mp hp₂'.1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, _, hq⟩ := canSee_iff.mp hvis₁
      exact hq p₂ (mem_support_of_between_pathGraph q (Or.inr ⟨hlt, hp₂'.2⟩))
        (ne_of_lt hp₂'.2) (ne_of_gt hlt) hp₂P
    · obtain ⟨q, _, hq⟩ := canSee_iff.mp hvis₂
      exact hq p₁ (mem_support_of_between_pathGraph q (Or.inr ⟨hgt, hp₁'.2⟩))
        (ne_of_lt hp₁'.2) (ne_of_gt hgt) hp₁P
  have hright_card : rightP.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hvis₁ : CanSee (pathGraph k) P u p₁ := (mem_visiblePriceable.mp hp₁'.1).2
    have hvis₂ : CanSee (pathGraph k) P u p₂ := (mem_visiblePriceable.mp hp₂'.1).2
    have hp₁P : p₁ ∈ P := (mem_visiblePriceable.mp hp₁'.1).1
    have hp₂P : p₂ ∈ P := (mem_visiblePriceable.mp hp₂'.1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, _, hq⟩ := canSee_iff.mp hvis₂
      exact hq p₁ (mem_support_of_between_pathGraph q (Or.inl ⟨hp₁'.2, hlt⟩))
        (ne_of_gt hp₁'.2) (ne_of_lt hlt) hp₁P
    · obtain ⟨q, _, hq⟩ := canSee_iff.mp hvis₁
      exact hq p₂ (mem_support_of_between_pathGraph q (Or.inl ⟨hp₂'.2, hgt⟩))
        (ne_of_gt hp₂'.2) (ne_of_lt hgt) hp₂P
  calc
    (visiblePriceable (pathGraph k) P u).card ≤ (leftP ∪ rightP).card := Finset.card_le_card hsub
    _ ≤ leftP.card + rightP.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add hleft_card hright_card

/-- **Section 3.1 Remark (line 852 of `arXiv:2607.16078`)**: every nonempty path graph with a
priceable root `r ∈ P` is an LCA tree, hence solvable in linear time by `solveLCATreeGeneral`. -/
theorem isLCATree_pathGraph {k : ℕ} (hk : k ≠ 0) {P : Finset (Fin k)} {r : Fin k} (hr : r ∈ P) :
    IsLCATree (pathGraph k) P r :=
  (isLCATree_iff_visibilityNum_le_two (isTree_pathGraph.mpr hk) hr).mpr
    (visibilityNum_pathGraph_le_two k P)

/-- Linear-time exact solvability on any path graph with a priceable vertex `r ∈ P` via
`solveLCATreeGeneral` (Section 3.1, line 852). -/
theorem pathGraph_linear_time_solvable {k : ℕ} (hk : k ≠ 0) {P : Finset (Fin k)} {r : Fin k}
    (hr : r ∈ P) (w : Fin k → ℝ≥0) :
    ∃ t : RootedTree (Fin k), t.IsRootingOf (pathGraph k) ∧ t.size = k ∧
      let res := solveLCATreeGeneral P w t
      res.time ≤ 6 * k ∧
      match res.ret with
      | ⊤ => optRev (pathGraph k) P w Commitment.empty = WithBot.some ⊤
      | some (val, ls) =>
        WithBot.some (val : ℝ≥0∞) = optRev (pathGraph k) P w Commitment.empty ∧
        IsFeasiblePricing (pathGraph k) P w Commitment.empty (priceLookup ls) ∧
        revenue P (priceLookup ls) = val := by
  have hTree : (pathGraph k).IsTree := isTree_pathGraph.mpr hk
  let t := RootedTree.ofIsTree hTree r
  have ht : t.IsRootingOf (pathGraph k) := RootedTree.isRootingOf_ofIsTree hTree r
  have hrt : t.root = r := RootedTree.root_ofIsTree hTree r
  have hsz : t.size = k := by
    have hcard : t.verts.toFinset = Finset.univ := by ext v; simp [ht.mem_all v]
    have hlen : t.verts.length = k := by
      rw [← List.toFinset_card_of_nodup ht.nodup, hcard, Finset.card_univ, Fintype.card_fin]
    rw [← RootedTree.length_verts, hlen]
  have hLCA : IsLCATree (pathGraph k) P t.root := hrt ▸ isLCATree_pathGraph hk hr
  have hspec := solveLCATreeGeneral_spec ht hLCA w
  have htime : (solveLCATreeGeneral P w t).time ≤ 6 * k :=
    hspec.1.trans (Nat.mul_le_mul_left 6 hsz.le)
  refine ⟨t, ht, hsz, htime, ?_⟩
  cases hret : (solveLCATreeGeneral P w t).ret with
  | top => simpa [hret] using hspec.2
  | coe x => simpa [hret] using hspec.2

end PathLCA

/-! ### General Cycle Decomposition and Unrolling (Section 4, lines 868–873) -/

section Cycles

/-- **Section 4 Dichotomy (line 870 of `arXiv:2607.16078`)**: on any finite graph `G` (in particular
any cycle `cycleGraph n`), the optimal revenue is the maximum of buying all priceable vertices
(`Commitment.commitAll P`) and leaving at least one priceable vertex `u ∈ P` unbought
(`Commitment.singletonNo u`). -/
theorem optRev_eq_max_commitAll_or_singletonNo {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Finset V) (w : V → ℝ≥0) :
    optRev G P w Commitment.empty =
      max (optRev G P w (Commitment.commitAll P))
        (⨆ u ∈ P, optRev G P w (Commitment.singletonNo u)) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, _⟩ := hp.exists_witness
    by_cases hAll : P ⊆ X
    · have hpAll : IsFeasiblePricing G P w (Commitment.commitAll P) p :=
        isFeasiblePricing_of_witness hMin hFin hSell (by
          rw [Commitment.satisfies_iff]; simp [hAll])
      exact (le_optRev_of_isFeasible hpAll).trans (le_max_left _ _)
    · rw [Finset.not_subset] at hAll
      obtain ⟨u, huP, huNotX⟩ := hAll
      have hpNo : IsFeasiblePricing G P w (Commitment.singletonNo u) p :=
        isFeasiblePricing_of_witness hMin hFin hSell (by
          rw [Commitment.satisfies_iff]; simp [huNotX])
      have hle : optRev G P w (Commitment.singletonNo u) ≤
          ⨆ v ∈ P, optRev G P w (Commitment.singletonNo v) := le_iSup₂_of_le u huP le_rfl
      exact (le_optRev_of_isFeasible hpNo).trans (hle.trans (le_max_right _ _))
  · refine max_le ?_ (iSup₂_le fun u _ => ?_)
    · rw [optRev_le_iff]; intro p hp
      obtain ⟨X, h1, h2, h3, _⟩ := hp.exists_witness
      exact le_optRev_of_isFeasible (isFeasiblePricing_of_witness h1 h2 h3
        (Commitment.satisfies_empty X))
    · rw [optRev_le_iff]; intro p hp
      obtain ⟨X, h1, h2, h3, _⟩ := hp.exists_witness
      exact le_optRev_of_isFeasible (isFeasiblePricing_of_witness h1 h2 h3
        (Commitment.satisfies_empty X))

/-- Unrolling map `Fin (n + 1) → Fin n` that splits a cycle vertex `p : Fin n` into the two
endpoints `0` and `Fin.last n` of `pathGraph (n + 1)`. -/
def cycleUnroll {n : ℕ} (hn : 0 < n) (p : Fin n) (i : Fin (n + 1)) : Fin n :=
  ⟨(p.val + i.val) % n, Nat.mod_lt _ hn⟩

private lemma cycleGraph_adj_val {n : ℕ} {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      (u.val + (n - v.val)) % n = 1 ∨ (v.val + (n - u.val)) % n = 1 := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, Nat.add_comm (n - v.val), Nat.add_comm (n - u.val)]

private lemma add_mod_eq_add_mod_iff {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (a + b) % n = (a + c) % n ↔ b = c := by
  constructor
  · intro h
    by_cases h1 : a + b < n <;> by_cases h2 : a + c < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl; rfl

private lemma cycleUnroll_zero {n : ℕ} (hn : 0 < n) (p : Fin n) :
    cycleUnroll hn p 0 = p := by
  ext; simp [cycleUnroll, Nat.mod_eq_of_lt p.isLt]

private lemma cycleUnroll_last {n : ℕ} (hn : 0 < n) (p : Fin n) :
    cycleUnroll hn p (Fin.last n) = p := by
  ext; simp [cycleUnroll, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

private def cycleUnrollInv {n : ℕ} (hn : 0 < n) (p v : Fin n) : Fin (n + 1) :=
  ⟨(v.val + n - p.val) % n, Nat.lt_succ_of_lt (Nat.mod_lt _ hn)⟩

private lemma cycleUnroll_inv {n : ℕ} (hn : 0 < n) (p v : Fin n) :
    cycleUnroll hn p (cycleUnrollInv hn p v) = v := by
  ext
  dsimp only [cycleUnroll, cycleUnrollInv]
  rw [Nat.add_mod_mod]
  have hp := p.isLt; have hv := v.isLt
  have hsum : p.val + (v.val + n - p.val) = v.val + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private lemma cycleUnrollInv_unroll {n : ℕ} (hn : 0 < n) (p : Fin n) {i : Fin (n + 1)}
    (hi : i.val < n) : cycleUnrollInv hn p (cycleUnroll hn p i) = i := by
  ext
  dsimp only [cycleUnroll, cycleUnrollInv]
  have hp := p.isLt
  by_cases h : p.val + i.val < n
  · rw [Nat.mod_eq_of_lt h]
    have hsum : p.val + i.val + n - p.val = i.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (p.val + i.val) % n = p.val + i.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsum : p.val + i.val - n + n - p.val = i.val := by omega
    rw [hsum, Nat.mod_eq_of_lt hi]

private lemma cycleUnroll_eq_iff {n : ℕ} (hn : 0 < n) (p : Fin n) {i j : Fin (n + 1)} :
    cycleUnroll hn p i = cycleUnroll hn p j ↔
      i = j ∨ (i = 0 ∧ j = Fin.last n) ∨ (i = Fin.last n ∧ j = 0) := by
  constructor
  · intro h
    have hv : (p.val + i.val) % n = (p.val + j.val) % n := congrArg Fin.val h
    have hi := i.isLt; have hj := j.isLt; have hp := p.isLt
    by_cases hiL : i.val = n <;> by_cases hjL : j.val = n
    · exact Or.inl (Fin.ext (by omega))
    · rw [hiL, Nat.add_mod_right, ← Nat.add_zero p.val] at hv
      have := (add_mod_eq_add_mod_iff hp hn (by omega)).mp hv
      exact Or.inr (Or.inr ⟨Fin.ext hiL, Fin.ext this.symm⟩)
    · rw [hjL, Nat.add_mod_right, ← Nat.add_zero p.val] at hv
      have := (add_mod_eq_add_mod_iff hp (by omega) hn).mp hv
      exact Or.inr (Or.inl ⟨Fin.ext this, Fin.ext hjL⟩)
    · exact Or.inl (Fin.ext ((add_mod_eq_add_mod_iff hp (by omega) (by omega)).mp hv))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [cycleUnroll_zero, cycleUnroll_last]
    · rw [cycleUnroll_last, cycleUnroll_zero]

private lemma cycleUnroll_surj {n : ℕ} (hn : 0 < n) (p : Fin n) (v : Fin n) :
    ∃ i : Fin (n + 1), i.val < n ∧ cycleUnroll hn p i = v :=
  ⟨cycleUnrollInv hn p v, Nat.mod_lt _ hn, cycleUnroll_inv hn p v⟩

private lemma mod_diff_step {n a b : ℕ} (hn : 3 ≤ n) :
    ((a + b) % n + (n - (a + (b + 1)) % n)) % n = n - 1 ∧
    ((a + (b + 1)) % n + (n - (a + b) % n)) % n = 1 := by
  have hstep : ∀ x y : ℕ, x < n → y < n → (x + 1) % n = y →
      (y + (n - x)) % n = 1 := by
    intro x y hx hy hxy
    by_cases h1 : x + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hxy; subst hxy
      have : x + 1 + (n - x) = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hxn : x = n - 1 := by omega
      rw [hxn, Nat.sub_add_cancel (by omega), Nat.mod_self] at hxy; subst hxy
      have hnx : n - x = 1 := by omega
      rw [zero_add, hnx, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hstep ((a + b) % n) ((a + (b + 1)) % n) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (by rw [← Nat.add_assoc, Nat.mod_add_mod])⟩
  have h1 : (a + (b + 1)) % n = ((a + b) % n + 1) % n := by
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  set x := (a + b) % n
  have hx : x < n := Nat.mod_lt _ (by omega)
  rw [h1]
  by_cases hlt : x + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have : x + (n - (x + 1)) = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hxn : x = n - 1 := by omega
    rw [hxn, Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycleUnroll_adj_path_to_cycle {n : ℕ} (hn : 3 ≤ n) (p : Fin n)
    {i j : Fin (n + 1)} (hij : (pathGraph (n + 1)).Adj i j) :
    (cycleGraph n).Adj (cycleUnroll (by omega) p i) (cycleUnroll (by omega) p j) := by
  rw [cycleGraph_adj_val]
  have hstep := pathGraph_adj.mp hij
  dsimp only [cycleUnroll]
  rcases hstep with h | h
  · right; rw [← h]; exact (mod_diff_step hn).2
  · left; rw [← h]; exact (mod_diff_step hn).2

private lemma cycleGraph_adj_sub_eq_one_iff {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (u.val + (n - v.val)) % n = 1 ↔ u.val = (v.val + 1) % n := by
  have hu := u.isLt; have hv := v.isLt
  constructor
  · intro h
    by_cases h1 : u.val + (n - v.val) < n
    · rw [Nat.mod_eq_of_lt h1] at h
      have hvL : v.val = n - 1 := by omega
      have hu0 : u.val = 0 := by omega
      rw [hvL, Nat.sub_add_cancel (by omega), Nat.mod_self, hu0]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      have huv : u.val = v.val + 1 := by omega
      rw [huv, Nat.mod_eq_of_lt (by omega)]
  · intro h; rw [h]
    by_cases hlt : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : v.val + 1 + (n - v.val) = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hvL : v.val = n - 1 := by omega
      rw [hvL, Nat.sub_add_cancel (by omega), Nat.mod_self, zero_add,
        Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cycleUnroll_adj_cycle_to_path {n : ℕ} (hn : 3 ≤ n) (p : Fin n)
    {u v : Fin n} (huv : (cycleGraph n).Adj u v) :
    ∃ i j : Fin (n + 1), (pathGraph (n + 1)).Adj i j ∧
      cycleUnroll (by omega) p i = u ∧ cycleUnroll (by omega) p j = v := by
  have hn0 : 0 < n := by omega
  obtain ⟨i, hi, rfl⟩ := cycleUnroll_surj hn0 p u
  obtain ⟨j, hj, rfl⟩ := cycleUnroll_surj hn0 p v
  rw [cycleGraph_adj_val, cycleGraph_adj_sub_eq_one_iff hn,
    cycleGraph_adj_sub_eq_one_iff hn] at huv
  dsimp only [cycleUnroll] at huv
  have hp := p.isLt
  rcases huv with h | h
  · rw [Nat.mod_add_mod, Nat.add_assoc] at h
    by_cases hjn : j.val + 1 < n
    · have hij : i.val = j.val + 1 := (add_mod_eq_add_mod_iff hp hi hjn).mp h
      exact ⟨i, j, pathGraph_adj.mpr (Or.inr hij.symm), rfl, rfl⟩
    · have hjL : j.val = n - 1 := by omega
      rw [hjL, Nat.sub_add_cancel (by omega), Nat.add_mod_right, ← Nat.add_zero p.val] at h
      have hi0 : i.val = 0 := (add_mod_eq_add_mod_iff hp hi hn0).mp h
      refine ⟨Fin.last n, j, pathGraph_adj.mpr (Or.inr (by simp [hjL]; omega)), ?_, rfl⟩
      have hi' : i = 0 := Fin.ext hi0
      rw [hi', cycleUnroll_zero, cycleUnroll_last]
  · rw [Nat.mod_add_mod, Nat.add_assoc] at h
    by_cases hin : i.val + 1 < n
    · have hji : j.val = i.val + 1 := (add_mod_eq_add_mod_iff hp hj hin).mp h
      exact ⟨i, j, pathGraph_adj.mpr (Or.inl hji.symm), rfl, rfl⟩
    · have hiL : i.val = n - 1 := by omega
      rw [hiL, Nat.sub_add_cancel (by omega), Nat.add_mod_right, ← Nat.add_zero p.val] at h
      have hj0 : j.val = 0 := (add_mod_eq_add_mod_iff hp hj hn0).mp h
      refine ⟨i, Fin.last n, pathGraph_adj.mpr (Or.inl (by simp [hiL]; omega)), rfl, ?_⟩
      have hj' : j = 0 := Fin.ext hj0
      rw [hj', cycleUnroll_zero, cycleUnroll_last]

private lemma cycleGraph_adj_p_mem {n : ℕ} (hn : 3 ≤ n) (p v : Fin n)
    (h : (cycleGraph n).Adj p v) :
    v = cycleUnroll (by omega) p ⟨1, by omega⟩ ∨
    v = cycleUnroll (by omega) p ⟨n - 1, by omega⟩ := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, b, hab, ha, hb⟩ := cycleUnroll_adj_cycle_to_path hn p h
  have ha' : cycleUnroll hn0 p a = cycleUnroll hn0 p 0 := ha.trans (cycleUnroll_zero hn0 p).symm
  rw [cycleUnroll_eq_iff] at ha'
  have hab' := pathGraph_adj.mp hab
  have hbLt := b.isLt
  rcases ha' with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · left; rw [← hb]; exact congrArg (cycleUnroll hn0 p)
      (Fin.ext (by dsimp only; rcases hab' with h | h <;> simp only [Fin.val_zero] at h <;> omega))
  · left; rw [← hb]; exact congrArg (cycleUnroll hn0 p)
      (Fin.ext (by dsimp only; rcases hab' with h | h <;> simp only [Fin.val_zero] at h <;> omega))
  · right; rw [← hb]; exact congrArg (cycleUnroll hn0 p)
      (Fin.ext (by dsimp only; rcases hab' with h | h <;> simp only [Fin.val_last] at h <;> omega))

/-- **Cycle-to-path reduction under a No-commitment (Section 4, lines 870–872)**: committing a
priceable vertex `p ∈ P` in `cycleGraph n` (`n ≥ 3`) to No yields the exact same optimal revenue as
unrolling `p` into the two No-committed endpoints `0` and `Fin.last n` of `pathGraph (n + 1)`. -/
theorem optRev_cycle_singletonNo_eq_path {n : ℕ} (hn : 3 ≤ n) (P : Finset (Fin n))
    (w : Fin n → ℝ≥0) {p : Fin n} (hpP : p ∈ P) :
    let hn0 : 0 < n := by omega
    let f := cycleUnroll hn0 p
    let P' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => f i ∈ P)
    let w' : Fin (n + 1) → ℝ≥0 := fun i => w (f i)
    let C' : Commitment (Fin (n + 1)) := ⟨∅, {0, Fin.last n}, by simp⟩
    optRev (cycleGraph n) P w (Commitment.singletonNo p) = optRev (pathGraph (n + 1)) P' w' C' := by
  intro hn0 f P' w' C'
  have hf0 : f 0 = p := cycleUnroll_zero hn0 p
  have hfl : f (Fin.last n) = p := cycleUnroll_last hn0 p
  have h0P' : (0 : Fin (n + 1)) ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hpP⟩
  have hlP' : Fin.last n ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl ▸ hpP⟩
  have hcov_bij : ∀ (q : Pricing (Fin n)) (q' : Pricing (Fin (n + 1))),
      (∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → q' i = q (f i)) →
      ∀ (X : Finset (Fin n)), p ∉ X →
        let X' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => f i ∈ X)
        (0 ∉ X' ∧ Fin.last n ∉ X') ∧
        ((cycleGraph n).IsVertexCover (X : Set _) ↔
          (pathGraph (n + 1)).IsVertexCover (X' : Set _)) ∧
        vcWeight (combinedWeight P w q) X = vcWeight (combinedWeight P' w' q') X' := by
    intro q q' hqeq X hpNotX
    set X' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => f i ∈ X)
    have h0Not : (0 : Fin (n + 1)) ∉ X' := by simp [X', hf0, hpNotX]
    have hlNot : Fin.last n ∉ X' := by simp [X', hfl, hpNotX]
    refine ⟨⟨h0Not, hlNot⟩, ⟨fun hX i j hij => ?_, fun hX' u v huv => ?_⟩, ?_⟩
    · rcases hX (cycleUnroll_adj_path_to_cycle hn p hij) with h1 | h2
      · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · obtain ⟨i, j, hij, rfl, rfl⟩ := cycleUnroll_adj_cycle_to_path hn p huv
      rcases hX' hij with h1 | h2
      · left; exact (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      · right; exact (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    · rw [vcWeight_eq_sum, vcWeight_eq_sum]
      refine Finset.sum_bij (fun v _ => cycleUnrollInv hn0 p v) ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [f]; rwa [cycleUnroll_inv]⟩
      · intro v₁ _ v₂ _ heq
        have hv1 := cycleUnroll_inv hn0 p v₁
        have hv2 := cycleUnroll_inv hn0 p v₂
        rw [← hv1, ← hv2, heq]
      · intro i hi
        have hfi : f i ∈ X := (Finset.mem_filter.mp hi).2
        have hil : i ≠ Fin.last n := fun h => hlNot (h ▸ hi)
        have hiLt : i.val < n := by
          have := i.isLt; have : i.val ≠ n := fun h => hil (Fin.ext h); omega
        exact ⟨f i, hfi, cycleUnrollInv_unroll hn0 p hiLt⟩
      · intro v hv
        have hvp : v ≠ p := fun h => hpNotX (h ▸ hv)
        let idx := cycleUnrollInv hn0 p v
        have hfeq : f idx = v := cycleUnroll_inv hn0 p v
        have hi0 : idx ≠ 0 := fun h => hvp (by rw [← hfeq, h, hf0])
        have hil : idx ≠ Fin.last n := fun h => hvp (by rw [← hfeq, h, hfl])
        by_cases hvP : v ∈ P
        · have hiP' : idx ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ hvP⟩
          rw [combinedWeight_of_mem hvP, combinedWeight_of_mem hiP', hqeq idx hi0 hil, hfeq]
        · have hiNotP' : idx ∉ P' := fun h => hvP (hfeq ▸ (Finset.mem_filter.mp h).2)
          rw [combinedWeight_of_notMem hvP, combinedWeight_of_notMem hiNotP']; simp [w', hfeq]
  have hrev_bij : ∀ (q : Pricing (Fin n)) (q' : Pricing (Fin (n + 1))),
      (∀ i, i ≠ 0 → i ≠ Fin.last n → q' i = q (f i)) →
      q p = ⊤ → q' 0 = ⊤ → q' (Fin.last n) = ⊤ →
      revenue P q = revenue P' q' := by
    intro q q' hqeq hqp hq0 hql
    rw [revenue_eq_sum, revenue_eq_sum]
    have hsum_zero : ∑ i ∈ P'.filter (fun i => i = 0 ∨ i = Fin.last n), (q' i).toNNReal = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with rfl | rfl <;> simp [hq0, hql]
    rw [← Finset.sum_filter_add_sum_filter_not P' (fun i => i = 0 ∨ i = Fin.last n),
      hsum_zero, zero_add]
    have hp_zero : (q p).toNNReal = 0 := by simp [hqp]
    rw [← Finset.add_sum_erase P (fun v => (q v).toNNReal) hpP, hp_zero, zero_add]
    refine Finset.sum_bij (fun v _ => cycleUnrollInv hn0 p v) ?_ ?_ ?_ ?_
    · intro v hv
      have hvne : v ≠ p := (Finset.mem_erase.mp hv).1
      have hvP : v ∈ P := (Finset.mem_erase.mp hv).2
      have hfeq : f (cycleUnrollInv hn0 p v) = v := cycleUnroll_inv hn0 p v
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hfeq]⟩, ?_⟩
      rintro (h0 | hl)
      · exact hvne (by rw [← hfeq, h0, hf0])
      · exact hvne (by rw [← hfeq, hl, hfl])
    · intro v₁ _ v₂ _ heq
      have hv1 := cycleUnroll_inv hn0 p v₁
      have hv2 := cycleUnroll_inv hn0 p v₂
      rw [← hv1, ← hv2, heq]
    · intro i hi
      have hiP' := (Finset.mem_filter.mp hi).1
      have hnot := (Finset.mem_filter.mp hi).2
      rw [not_or] at hnot
      have hfp : f i ≠ p := by
        intro h; rw [← hf0, cycleUnroll_eq_iff] at h
        rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hnot.1 rfl
        · exact hnot.1 rfl
        · exact hnot.2 rfl
      have hiLt : i.val < n := by
        have := i.isLt; have : i.val ≠ n := fun h => hnot.2 (Fin.ext h); omega
      exact ⟨f i, Finset.mem_erase.mpr ⟨hfp, (Finset.mem_filter.mp hiP').2⟩,
        cycleUnrollInv_unroll hn0 p hiLt⟩
    · intro v hv
      have hvne : v ≠ p := (Finset.mem_erase.mp hv).1
      let idx := cycleUnrollInv hn0 p v
      have hfeq : f idx = v := cycleUnroll_inv hn0 p v
      have hi0 : idx ≠ 0 := fun h => hvne (by rw [← hfeq, h, hf0])
      have hil : idx ≠ Fin.last n := fun h => hvne (by rw [← hfeq, h, hfl])
      rw [hqeq idx hi0 hil, hfeq]
  apply le_antisymm
  · rw [optRev_le_iff]
    intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    have hpNotX : p ∉ X := by
      rw [Commitment.satisfies_iff] at hSat
      exact Finset.disjoint_left.mp hSat.2 (by simp)
    have hqp_top : q p = ⊤ := by
      by_contra hlt; exact hpNotX (hSell p hpP (lt_top_iff_ne_top.mpr hlt))
    let q' : Pricing (Fin (n + 1)) := fun i =>
      if i = 0 ∨ i = Fin.last n then ⊤ else q (f i)
    have hq'eq : ∀ i, i ≠ 0 → i ≠ Fin.last n → q' i = q (f i) := fun i hi0 hil => by
      simp [q', hi0, hil]
    have hbij := hcov_bij q q' hq'eq X hpNotX
    set X' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => f i ∈ X)
    have hq'_feas : IsFeasiblePricing (pathGraph (n + 1)) P' w' C' q' := by
      refine isFeasiblePricing_of_witness (X := X') ⟨hbij.2.1.mp hMin.isCover, fun Y' hY' => ?_⟩
        (hbij.2.2 ▸ hFin) (fun i hiP' hqi => ?_) (by
          rw [Commitment.satisfies_iff]
          exact ⟨Finset.empty_subset _, Finset.disjoint_left.mpr fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hbij.1.1
            · rw [Finset.mem_singleton.mp hi']; exact hbij.1.2⟩)
      · by_cases h0l : (0 : Fin (n + 1)) ∈ Y' ∨ Fin.last n ∈ Y'
        · rcases h0l with h0 | hl
          · have htop : combinedWeight P' w' q' 0 = ⊤ := by
              rw [combinedWeight_of_mem h0P']; simp [q']
            have hYtop : vcWeight (combinedWeight P' w' q') Y' = ⊤ := by
              rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨0, h0, htop⟩
            rw [hYtop]; exact le_top
          · have htop : combinedWeight P' w' q' (Fin.last n) = ⊤ := by
              rw [combinedWeight_of_mem hlP']; simp [q']
            have hYtop : vcWeight (combinedWeight P' w' q') Y' = ⊤ := by
              rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨Fin.last n, hl, htop⟩
            rw [hYtop]; exact le_top
        · rw [not_or] at h0l
          let Y := Y'.image f
          have hpNotY : p ∉ Y := by
            intro h; obtain ⟨i, hiY', hfi⟩ := Finset.mem_image.mp h
            rw [← hf0, cycleUnroll_eq_iff] at hfi
            rcases hfi with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h0l.1 hiY'
            · exact h0l.1 hiY'
            · exact h0l.2 hiY'
          have hY'_eq : Y' = Finset.univ.filter (fun i => f i ∈ Y) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, Finset.mem_image]
            constructor
            · intro hi; exact ⟨i, hi, rfl⟩
            · rintro ⟨j, hj, hfj⟩
              rw [cycleUnroll_eq_iff] at hfj
              rcases hfj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hj
              · exact absurd hj h0l.1
              · exact absurd hj h0l.2
          have hbijY := hcov_bij q q' hq'eq Y hpNotY
          rw [← hbij.2.2, hY'_eq, ← hbijY.2.2]
          exact hMin.min_le Y (hbijY.2.1.mpr (hY'_eq ▸ hY'))
      · have hnot0l : ¬(i = 0 ∨ i = Fin.last n) := by intro h; simp [q', h] at hqi
        rw [not_or] at hnot0l
        have hqfi : q (f i) < ⊤ := by simpa [q', hnot0l.1, hnot0l.2] using hqi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hSell (f i) (Finset.mem_filter.mp hiP').2 hqfi⟩
    rw [hrev_bij q q' hq'eq hqp_top (by simp [q']) (by simp [q'])]
    exact le_optRev_of_isFeasible hq'_feas
  · rw [optRev_le_iff]
    intro q' hq'
    obtain ⟨X', hMin', hFin', hSell', hSat'⟩ := hq'.exists_witness
    have h0NotX' : (0 : Fin (n + 1)) ∉ X' := by
      rw [Commitment.satisfies_iff] at hSat'
      exact Finset.disjoint_left.mp hSat'.2 (by simp [C'])
    have hlNotX' : Fin.last n ∉ X' := by
      rw [Commitment.satisfies_iff] at hSat'
      exact Finset.disjoint_left.mp hSat'.2 (by simp [C'])
    have hq'0_top : q' 0 = ⊤ := by
      by_contra hlt; exact h0NotX' (hSell' 0 h0P' (lt_top_iff_ne_top.mpr hlt))
    have hq'l_top : q' (Fin.last n) = ⊤ := by
      by_contra hlt; exact hlNotX' (hSell' (Fin.last n) hlP' (lt_top_iff_ne_top.mpr hlt))
    let q : Pricing (Fin n) := fun v =>
      if v = p then ⊤ else q' (cycleUnrollInv hn0 p v)
    have hqeq : ∀ i, i ≠ 0 → i ≠ Fin.last n → q' i = q (f i) := fun i hi0 hil => by
      have hfp : f i ≠ p := by
        intro h; rw [← hf0, cycleUnroll_eq_iff] at h
        rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      have hiLt : i.val < n := by
        have := i.isLt; have : i.val ≠ n := fun h => hil (Fin.ext h); omega
      simp only [q, hfp, ↓reduceIte]
      dsimp only [f]; rw [cycleUnrollInv_unroll hn0 p hiLt]
    let X : Finset (Fin n) := X'.image f
    have hpNotX : p ∉ X := by
      intro h; obtain ⟨i, hiX', hfi⟩ := Finset.mem_image.mp h
      rw [← hf0, cycleUnroll_eq_iff] at hfi
      rcases hfi with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h0NotX' hiX'
      · exact h0NotX' hiX'
      · exact hlNotX' hiX'
    have hX'_eq : X' = Finset.univ.filter (fun i => f i ∈ X) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, Finset.mem_image]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hfj⟩
        rw [cycleUnroll_eq_iff] at hfj
        rcases hfj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hj
        · exact absurd hj h0NotX'
        · exact absurd hj hlNotX'
    have hbij := hcov_bij q q' hqeq X hpNotX
    have hq_feas : IsFeasiblePricing (cycleGraph n) P w (Commitment.singletonNo p) q := by
      refine isFeasiblePricing_of_witness (X := X)
        ⟨hbij.2.1.mpr (hX'_eq ▸ hMin'.isCover), fun Y hY => ?_⟩
        (by rw [hbij.2.2, ← hX'_eq]; exact hFin') (fun v hvP hqv => ?_) (by
          rw [Commitment.satisfies_iff]; simp [hpNotX])
      · by_cases hpY : p ∈ Y
        · have htop : combinedWeight P w q p = ⊤ := by rw [combinedWeight_of_mem hpP]; simp [q]
          have hYtop : vcWeight (combinedWeight P w q) Y = ⊤ := by
            rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨p, hpY, htop⟩
          rw [hYtop]; exact le_top
        · have hbijY := hcov_bij q q' hqeq Y hpY
          rw [hbij.2.2, ← hX'_eq, hbijY.2.2]
          exact hMin'.min_le _ (hbijY.2.1.mp hY)
      · have hvp : v ≠ p := by intro h; subst h; simp [q] at hqv
        let idx := cycleUnrollInv hn0 p v
        have hfeq : f idx = v := cycleUnroll_inv hn0 p v
        have hidxP' : idx ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ hvP⟩
        have hq'i : q' idx < ⊤ := by simpa [q, hvp] using hqv
        exact Finset.mem_image.mpr ⟨idx, hSell' idx hidxP' hq'i, hfeq⟩
    rw [← hrev_bij q q' hqeq (by simp [q]) hq'0_top hq'l_top]
    exact le_optRev_of_isFeasible hq_feas

/-- **Uncommitted path reduction for No-committed `p ∈ P` with fixed-price neighbors (Section 4,
line 870)**: when `n ≥ 4`, `p ∈ P`, and neither neighbor of `p` is priceable, committing `p` to No
forces both neighbors into every minimum cover and reduces the cycle directly to the uncommitted
path `pathGraph (n - 3)` (an LCA tree solvable in linear time by `solveLCATreeGeneral`). -/
theorem optRev_cycle_singletonNo_eq_shortPath {n : ℕ} (hn : 4 ≤ n) (P : Finset (Fin n))
    (w : Fin n → ℝ≥0) {p : Fin n} (hpP : p ∈ P)
    (hnbF : ∀ v : Fin n, (cycleGraph n).Adj p v → v ∉ P) :
    let hn0 : 0 < n := by omega
    let g : Fin (n - 3) → Fin n := fun i => ⟨(p.val + i.val + 2) % n, Nat.mod_lt _ hn0⟩
    let P'' : Finset (Fin (n - 3)) := Finset.univ.filter (fun i => g i ∈ P)
    let w'' : Fin (n - 3) → ℝ≥0 := fun i => w (g i)
    optRev (cycleGraph n) P w (Commitment.singletonNo p) =
      optRev (pathGraph (n - 3)) P'' w'' Commitment.empty := by
  intro hn0 g P'' w''
  have hn3 : 3 ≤ n := by omega
  let vR : Fin n := cycleUnroll hn0 p ⟨1, by omega⟩
  let vL : Fin n := cycleUnroll hn0 p ⟨n - 1, by omega⟩
  have hadjR : (cycleGraph n).Adj p vR := by
    have h01 : (pathGraph (n + 1)).Adj 0 ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl (by simp))
    simpa [vR, cycleUnroll_zero] using cycleUnroll_adj_path_to_cycle hn3 p h01
  have hadjL : (cycleGraph n).Adj p vL := by
    have hll : (pathGraph (n + 1)).Adj (Fin.last n) ⟨n - 1, by omega⟩ :=
      pathGraph_adj.mpr (Or.inr (by simp; omega))
    simpa [vL, cycleUnroll_last] using cycleUnroll_adj_path_to_cycle hn3 p hll
  have hvRF : vR ∉ P := hnbF vR hadjR
  have hvLF : vL ∉ P := hnbF vL hadjL
  have hneRL : vR ≠ vL := by
    intro h; rw [cycleUnroll_eq_iff] at h
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
      (have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega)
  have hneRp : vR ≠ p := hadjR.ne.symm
  have hneLp : vL ≠ p := hadjL.ne.symm
  have hg_eq_unroll : ∀ i : Fin (n - 3), g i = cycleUnroll hn0 p ⟨i.val + 2, by omega⟩ :=
    fun i => by ext; dsimp only [g, cycleUnroll]; ac_rfl
  have hg_inj : Function.Injective g := by
    intro i j h; rw [hg_eq_unroll, hg_eq_unroll, cycleUnroll_eq_iff] at h
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
    · have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val h; simp at this
    · have := congrArg Fin.val h; simp at this; omega
  have hg_ne : ∀ i : Fin (n - 3), g i ≠ p ∧ g i ≠ vR ∧ g i ≠ vL := fun i => by
    rw [hg_eq_unroll i]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h' : cycleUnroll hn0 p ⟨i.val + 2, by omega⟩ = cycleUnroll hn0 p 0 :=
        h.trans (cycleUnroll_zero hn0 p).symm
      rw [cycleUnroll_eq_iff] at h'
      rcases h' with h' | ⟨h', _⟩ | ⟨h', _⟩ <;>
        (have := congrArg Fin.val h'; simp only [Fin.val_zero, Fin.val_last] at this; omega)
    · intro h; rw [cycleUnroll_eq_iff] at h
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega)
    · intro h; rw [cycleUnroll_eq_iff] at h
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega)
  have hg_cover_all : ∀ v : Fin n, v ≠ p → v ≠ vR → v ≠ vL → ∃ i : Fin (n - 3), g i = v := by
    intro v hvp hvR hvL
    let d := cycleUnrollInv hn0 p v
    have hd_lt : d.val < n := Nat.mod_lt _ hn0
    have hfeq : cycleUnroll hn0 p d = v := cycleUnroll_inv hn0 p v
    have hd_ne0 : d.val ≠ 0 := fun h =>
      hvp (by rw [← hfeq, show d = 0 from Fin.ext h, cycleUnroll_zero])
    have hd_ne1 : d.val ≠ 1 := fun h =>
      hvR (by rw [← hfeq]; exact congrArg (cycleUnroll hn0 p) (Fin.ext h))
    have hd_neL : d.val ≠ n - 1 := fun h =>
      hvL (by rw [← hfeq]; exact congrArg (cycleUnroll hn0 p) (Fin.ext h))
    refine ⟨⟨d.val - 2, by omega⟩, ?_⟩
    rw [hg_eq_unroll]
    have hsub : (⟨(⟨d.val - 2, by omega⟩ : Fin (n - 3)).val + 2, by omega⟩ : Fin (n + 1)) = d :=
      Fin.ext (by dsimp only; omega)
    rw [hsub, hfeq]
  have hg_adj : ∀ i j : Fin (n - 3), (pathGraph (n - 3)).Adj i j ↔
      (cycleGraph n).Adj (g i) (g j) := by
    intro i j
    rw [hg_eq_unroll, hg_eq_unroll]
    constructor
    · intro hij
      refine cycleUnroll_adj_path_to_cycle hn3 p ?_
      rw [pathGraph_adj] at hij ⊢; dsimp only; omega
    · intro hij
      obtain ⟨a, b, hab, ha, hb⟩ := cycleUnroll_adj_cycle_to_path hn3 p hij
      rw [cycleUnroll_eq_iff] at ha hb
      have ha' : a = ⟨i.val + 2, by omega⟩ := by
        rcases ha with rfl | ⟨_, h⟩ | ⟨_, h⟩
        · rfl
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this
      have hb' : b = ⟨j.val + 2, by omega⟩ := by
        rcases hb with rfl | ⟨_, h⟩ | ⟨_, h⟩
        · rfl
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this
      subst ha' hb'
      rw [pathGraph_adj] at hab ⊢; dsimp only at hab; omega
  have hshift_wt : ∀ (q : Pricing (Fin n)) (q'' : Pricing (Fin (n - 3))),
      (∀ i, q'' i = q (g i)) →
      ∀ (X'' : Finset (Fin (n - 3))),
        let X := {vR, vL} ∪ X''.image g
        (p ∉ X ∧ vR ∈ X ∧ vL ∈ X) ∧
        ((cycleGraph n).IsVertexCover (X : Set _) ↔
          (pathGraph (n - 3)).IsVertexCover (X'' : Set _)) ∧
        vcWeight (combinedWeight P w q) X =
          (w vR : ℝ≥0∞) + (w vL : ℝ≥0∞) + vcWeight (combinedWeight P'' w'' q'') X'' := by
    intro q q'' hqeq X''
    set X := {vR, vL} ∪ X''.image g
    have hpNot : p ∉ X := by
      simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        not_or, not_exists, not_and]
      exact ⟨⟨hneRp.symm, hneLp.symm⟩, fun i _ h => (hg_ne i).1 h⟩
    have hvRIn : vR ∈ X := by simp [X]
    have hvLIn : vL ∈ X := by simp [X]
    refine ⟨⟨hpNot, hvRIn, hvLIn⟩, ⟨fun hX i j hij => ?_, fun hX'' u v huv => ?_⟩, ?_⟩
    · rcases hX ((hg_adj i j).mp hij) with h1 | h2
      · left
        have h1' : g i ∈ X := Finset.mem_coe.mp h1
        simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at h1'
        rcases h1' with (hR | hL) | ⟨i', hi', heq⟩
        · exact absurd hR (hg_ne i).2.1
        · exact absurd hL (hg_ne i).2.2
        · exact Finset.mem_coe.mpr (hg_inj heq ▸ hi')
      · right
        have h2' : g j ∈ X := Finset.mem_coe.mp h2
        simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at h2'
        rcases h2' with (hR | hL) | ⟨j', hj', heq⟩
        · exact absurd hR (hg_ne j).2.1
        · exact absurd hL (hg_ne j).2.2
        · exact Finset.mem_coe.mpr (hg_inj heq ▸ hj')
    · by_cases hu : u = vR ∨ u = vL
      · left; rcases hu with rfl | rfl <;> exact Finset.mem_coe.mpr (by assumption)
      · by_cases hv : v = vR ∨ v = vL
        · right; rcases hv with rfl | rfl <;> exact Finset.mem_coe.mpr (by assumption)
        · rw [not_or] at hu hv
          have hup : u ≠ p := fun hup_eq =>
            (cycleGraph_adj_p_mem hn3 p v (hup_eq ▸ huv)).elim hv.1 hv.2
          have hvp : v ≠ p := fun hvp_eq =>
            (cycleGraph_adj_p_mem hn3 p u (hvp_eq ▸ huv.symm)).elim hu.1 hu.2
          obtain ⟨i, rfl⟩ := hg_cover_all u hup hu.1 hu.2
          obtain ⟨j, rfl⟩ := hg_cover_all v hvp hv.1 hv.2
          rcases hX'' ((hg_adj i j).mpr huv) with h1 | h2
          · left; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem g h1))
          · right
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem g h2))
    · have hdisj : Disjoint ({vR, vL} : Finset (Fin n)) (X''.image g) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
        rcases Finset.mem_insert.mp hv1 with hR | hL
        · exact (hg_ne i).2.1 hR
        · exact (hg_ne i).2.2 (Finset.mem_singleton.mp hL)
      rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_union hdisj,
        Finset.sum_pair hneRL, combinedWeight_of_notMem hvRF, combinedWeight_of_notMem hvLF,
        Finset.sum_image (fun _ _ _ _ h => hg_inj h)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : g i ∈ P
      · have hi'' : i ∈ P'' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [combinedWeight_of_mem hi, combinedWeight_of_mem hi'', hqeq i]
      · have hi'' : i ∉ P'' := fun h => hi (Finset.mem_filter.mp h).2
        rw [combinedWeight_of_notMem hi, combinedWeight_of_notMem hi'']
  have hrev_eq : ∀ (q : Pricing (Fin n)) (q'' : Pricing (Fin (n - 3))),
      (∀ i, q'' i = q (g i)) → q p = ⊤ → revenue P q = revenue P'' q'' := by
    intro q q'' hqeq hqp
    rw [revenue_eq_sum, revenue_eq_sum]
    have hp0 : (q p).toNNReal = 0 := by simp [hqp]
    rw [← Finset.add_sum_erase P (fun v => (q v).toNNReal) hpP, hp0, zero_add]
    symm
    refine Finset.sum_bij (fun i _ => g i) ?_ (fun _ _ _ _ h => hg_inj h) ?_
      (fun i _ => by rw [hqeq i])
    · intro i hi; exact Finset.mem_erase.mpr ⟨(hg_ne i).1, (Finset.mem_filter.mp hi).2⟩
    · intro v hv
      have hvne : v ≠ p := (Finset.mem_erase.mp hv).1
      have hvP : v ∈ P := (Finset.mem_erase.mp hv).2
      have hvR : v ≠ vR := fun h => hvRF (h ▸ hvP)
      have hvL : v ≠ vL := fun h => hvLF (h ▸ hvP)
      obtain ⟨i, rfl⟩ := hg_cover_all v hvne hvR hvL
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP⟩, rfl⟩
  apply le_antisymm
  · rw [optRev_le_iff]; intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    have hpNotX : p ∉ X := by
      rw [Commitment.satisfies_iff] at hSat; exact Finset.disjoint_left.mp hSat.2 (by simp)
    have hqp_top : q p = ⊤ := by
      by_contra hlt; exact hpNotX (hSell p hpP (lt_top_iff_ne_top.mpr hlt))
    have hvRX : vR ∈ X := (hMin.isCover hadjR).resolve_left hpNotX
    have hvLX : vL ∈ X := (hMin.isCover hadjL).resolve_left hpNotX
    let q'' : Pricing (Fin (n - 3)) := fun i => q (g i)
    let X'' : Finset (Fin (n - 3)) := Finset.univ.filter (fun i => g i ∈ X)
    have hX_eq : X = {vR, vL} ∪ X''.image g := by
      ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        X'', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvX
        by_cases h1 : v = vR
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : v = vL
          · exact Or.inl (Or.inr h2)
          · obtain ⟨i, rfl⟩ := hg_cover_all v (fun h => hpNotX (h ▸ hvX)) h1 h2
            exact Or.inr ⟨i, hvX, rfl⟩
      · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
        · exact hvRX
        · exact hvLX
        · exact hi
    have hsh := hshift_wt q q'' (fun _ => rfl) X''
    have hFin'' : vcWeight (combinedWeight P'' w'' q'') X'' < ⊤ := by
      have h1 : vcWeight (combinedWeight P w q) X < ⊤ := hFin
      rw [hX_eq, hsh.2.2] at h1
      exact lt_of_le_of_lt le_add_self h1
    have hq''_feas : IsFeasiblePricing (pathGraph (n - 3)) P'' w'' Commitment.empty q'' := by
      refine isFeasiblePricing_of_witness (X := X'')
        ⟨hsh.2.1.mp (hX_eq ▸ hMin.isCover), fun Y'' hY'' => ?_⟩ hFin''
        (fun i hiP'' hqi => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hSell (g i) (Finset.mem_filter.mp hiP'').2 hqi⟩)
        (Commitment.satisfies_empty X'')
      have hshY := hshift_wt q q'' (fun _ => rfl) Y''
      have hle := hMin.min_le _ (hshY.2.1.mpr hY'')
      rw [hX_eq, hsh.2.2, hshY.2.2] at hle
      exact ENNReal.le_of_add_le_add_left (by simp) hle
    rw [hrev_eq q q'' (fun _ => rfl) hqp_top]
    exact le_optRev_of_isFeasible hq''_feas
  · rw [optRev_le_iff]; intro q'' hq''
    obtain ⟨X'', hMin'', hFin'', hSell'', _⟩ := hq''.exists_witness
    classical
    let q : Pricing (Fin n) := fun v =>
      if h : ∃ i : Fin (n - 3), g i = v then q'' h.choose else ⊤
    have hqeq : ∀ i, q'' i = q (g i) := fun i => by
      have hex : ∃ j : Fin (n - 3), g j = g i := ⟨i, rfl⟩
      simp only [q, hex, ↓reduceDIte]
      exact congrArg q'' (hg_inj hex.choose_spec).symm
    have hqp : q p = ⊤ := by
      have hnot : ¬∃ i : Fin (n - 3), g i = p := fun ⟨i, hi⟩ => (hg_ne i).1 hi
      simp [q, hnot]
    let X : Finset (Fin n) := {vR, vL} ∪ X''.image g
    have hsh := hshift_wt q q'' hqeq X''
    have hFinX : vcWeight (combinedWeight P w q) X < ⊤ := by
      rw [hsh.2.2]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩,
        hFin''⟩
    have hq_feas : IsFeasiblePricing (cycleGraph n) P w (Commitment.singletonNo p) q := by
      refine isFeasiblePricing_of_witness (X := X)
        ⟨hsh.2.1.mpr hMin''.isCover, fun Y hY => ?_⟩ hFinX
        (fun v hvP hqv => ?_) (by
          rw [Commitment.satisfies_iff]
          exact ⟨by simp, by
            simpa only [Commitment.singletonNo_no, Finset.disjoint_singleton_left] using hsh.1.1⟩)
      · by_cases hpY : p ∈ Y
        · have htop : combinedWeight P w q p = ⊤ := by rw [combinedWeight_of_mem hpP, hqp]
          have hYtop : vcWeight (combinedWeight P w q) Y = ⊤ := by
            rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨p, hpY, htop⟩
          rw [hYtop]; exact le_top
        · have hvRY : vR ∈ Y := (hY hadjR).resolve_left hpY
          have hvLY : vL ∈ Y := (hY hadjL).resolve_left hpY
          let Y'' : Finset (Fin (n - 3)) := Finset.univ.filter (fun i => g i ∈ Y)
          have hY_eq : Y = {vR, vL} ∪ Y''.image g := by
            ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Y'', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hvY
              by_cases h1 : v = vR
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : v = vL
                · exact Or.inl (Or.inr h2)
                · obtain ⟨i, rfl⟩ := hg_cover_all v (fun h => hpY (h ▸ hvY)) h1 h2
                  exact Or.inr ⟨i, hvY, rfl⟩
            · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
              · exact hvRY
              · exact hvLY
              · exact hi
          have hshY := hshift_wt q q'' hqeq Y''
          rw [hsh.2.2, hY_eq, hshY.2.2]
          exact add_le_add le_rfl (hMin''.min_le _ (hshY.2.1.mp (hY_eq ▸ hY)))
      · have hex : ∃ i : Fin (n - 3), g i = v := by
          by_contra hnot; simp [q, hnot] at hqv
        obtain ⟨i, rfl⟩ := hex
        have hqi : q'' i < ⊤ := by rwa [hqeq i]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem g (hSell'' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hvP⟩) hqi))
    rw [← hrev_eq q q'' hqeq hqp]
    exact le_optRev_of_isFeasible hq_feas

/-! ### Even Cycles: Bipartite Split-and-Join at a Priceable Vertex (Section 4, line 872) -/

/-- Every even cycle `cycleGraph (2 * m)` (`m ≥ 2`) is bipartite (2-colorable by parity). -/
theorem isBipartite_cycleGraph_even {m : ℕ} (hm : 2 ≤ m) :
    (cycleGraph (2 * m)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin (2 * m) => (⟨v.val % 2,
    Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro u v huv heq
  rw [cycleGraph_adj_val, cycleGraph_adj_sub_eq_one_iff (by omega),
    cycleGraph_adj_sub_eq_one_iff (by omega)] at huv
  have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
  have hu := u.isLt; have hv := v.isLt
  rcases huv with h | h
  · by_cases h1 : v.val + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have hvL : v.val = 2 * m - 1 := by omega
      rw [hvL, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
  · by_cases h1 : u.val + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have huL : u.val = 2 * m - 1 := by omega
      rw [huL, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega

/-- **Even-Cycle Split and Join (Section 4, line 872 of `arXiv:2607.16078`)**: on an even cycle
`cycleGraph (2 * m)` (`m ≥ 2`) with priceable vertex `p ∈ P`, committing `p` to Yes equals
unrolling `p` into two Yes-committed endpoints `0` and `Fin.last (2 * m)` of
`pathGraph (2 * m + 1)`.
The split direction uses bipartite LP duality (`exists_optimal_dual_real`,
`complementary_slackness_vc`) to split `p`'s price across its two incident edges. -/
theorem optRev_evenCycle_singletonYes_eq_path {m : ℕ} (hm : 2 ≤ m) (P : Finset (Fin (2 * m)))
    (w : Fin (2 * m) → ℝ≥0) {p : Fin (2 * m)} (hpP : p ∈ P) :
    let hn0 : 0 < 2 * m := by omega
    let f := cycleUnroll hn0 p
    let P' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => f i ∈ P)
    let w' : Fin (2 * m + 1) → ℝ≥0 := fun i => w (f i)
    let C' : Commitment (Fin (2 * m + 1)) := Commitment.commitAll {0, Fin.last (2 * m)}
    optRev (cycleGraph (2 * m)) P w (Commitment.singletonYes p) =
      optRev (pathGraph (2 * m + 1)) P' w' C' := by
  intro hn0 f P' w' C'
  have hn3 : 3 ≤ 2 * m := by omega
  have hf0 : f 0 = p := cycleUnroll_zero hn0 p
  have hfl : f (Fin.last (2 * m)) = p := cycleUnroll_last hn0 p
  have h0P' : (0 : Fin (2 * m + 1)) ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hpP⟩
  have hlP' : Fin.last (2 * m) ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl ▸ hpP⟩
  have hne0l : (0 : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  -- Helper: weight equality between `Y` on cycle and its preimage `Y'` on path when `q p = q' 0 +
  -- q' (2m)`.
  have hlift_wt : ∀ (q : Pricing (Fin (2 * m))) (q' : Pricing (Fin (2 * m + 1))),
      q p = q' 0 + q' (Fin.last (2 * m)) →
      (∀ i, i ≠ 0 → i ≠ Fin.last (2 * m) → q' i = q (f i)) →
      ∀ Y : Finset (Fin (2 * m)),
        let Y' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => f i ∈ Y)
        ((cycleGraph (2 * m)).IsVertexCover (Y : Set _) ↔
          (pathGraph (2 * m + 1)).IsVertexCover (Y' : Set _)) ∧
        vcWeight (combinedWeight P w q) Y = vcWeight (combinedWeight P' w' q') Y' := by
    intro q q' hqp hqeq Y
    set Y' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => f i ∈ Y)
    refine ⟨⟨fun hY i j hij => ?_, fun hY' u v huv => ?_⟩, ?_⟩
    · rcases hY (cycleUnroll_adj_path_to_cycle hn3 p hij) with h1 | h2
      · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · obtain ⟨i, j, hij, rfl, rfl⟩ := cycleUnroll_adj_cycle_to_path hn3 p huv
      rcases hY' hij with h1 | h2
      · left; exact (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      · right; exact (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    · rw [vcWeight_eq_sum, vcWeight_eq_sum]
      have hfib : ∑ i ∈ Y', combinedWeight P' w' q' i =
          ∑ v ∈ Y, ∑ i ∈ Y'.filter (fun i => f i = v), combinedWeight P' w' q' i := by
        rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun i hi => (Finset.mem_filter.mp hi).2)]
      rw [hfib]
      refine Finset.sum_congr rfl fun v hvY => ?_
      by_cases hvp : v = p
      · subst hvp
        have hfilt : Y'.filter (fun i => f i = v) = {0, Fin.last (2 * m)} := by
          ext i; simp only [Finset.mem_filter, Y', Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hfi⟩
            rw [← hf0, cycleUnroll_eq_iff] at hfi
            rcases hfi with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hf0 ▸ hvY, hf0⟩
            · exact ⟨hfl ▸ hvY, hfl⟩
        rw [hfilt, Finset.sum_pair hne0l, combinedWeight_of_mem hpP,
          combinedWeight_of_mem h0P', combinedWeight_of_mem hlP', hqp]
      · let idx := cycleUnrollInv hn0 p v
        have hfeq : f idx = v := cycleUnroll_inv hn0 p v
        have hi0 : idx ≠ 0 := fun h => hvp (by rw [← hfeq, h, hf0])
        have hil : idx ≠ Fin.last (2 * m) := fun h => hvp (by rw [← hfeq, h, hfl])
        have hfilt : Y'.filter (fun i => f i = v) = {idx} := by
          ext i; simp only [Finset.mem_filter, Y', Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hfi⟩
            rw [← hfeq, cycleUnroll_eq_iff] at hfi
            rcases hfi with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · rfl
            · exact absurd h hil
            · exact absurd h hi0
          · rintro rfl; exact ⟨hfeq ▸ hvY, hfeq⟩
        rw [hfilt, Finset.sum_singleton]
        by_cases hvP : v ∈ P
        · have hiP' : idx ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ hvP⟩
          rw [combinedWeight_of_mem hvP, combinedWeight_of_mem hiP', hqeq idx hi0 hil, hfeq]
        · have hiNotP' : idx ∉ P' := fun h => hvP (hfeq ▸ (Finset.mem_filter.mp h).2)
          rw [combinedWeight_of_notMem hvP, combinedWeight_of_notMem hiNotP']; simp [w', hfeq]
  have hrev_eq : ∀ (q : Pricing (Fin (2 * m))) (q' : Pricing (Fin (2 * m + 1))),
      q' 0 < ⊤ → q' (Fin.last (2 * m)) < ⊤ →
      q p = q' 0 + q' (Fin.last (2 * m)) →
      (∀ i, i ≠ 0 → i ≠ Fin.last (2 * m) → q' i = q (f i)) →
      revenue P q = revenue P' q' := by
    intro q q' h0lt hllt hqp hqeq
    rw [revenue_eq_sum, revenue_eq_sum]
    have hfib : ∑ i ∈ P', (q' i).toNNReal =
        ∑ v ∈ P, ∑ i ∈ P'.filter (fun i => f i = v), (q' i).toNNReal := by
      rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun i hi => (Finset.mem_filter.mp hi).2)]
    rw [hfib]
    refine Finset.sum_congr rfl fun v hvP => ?_
    by_cases hvp : v = p
    · subst hvp
      have hfilt : P'.filter (fun i => f i = v) = {0, Fin.last (2 * m)} := by
        ext i; simp only [Finset.mem_filter, P', Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hfi⟩
          rw [← hf0, cycleUnroll_eq_iff] at hfi
          rcases hfi with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hf0 ▸ hvP, hf0⟩
          · exact ⟨hfl ▸ hvP, hfl⟩
      rw [hfilt, Finset.sum_pair hne0l, hqp, ENNReal.toNNReal_add h0lt.ne hllt.ne]
    · let idx := cycleUnrollInv hn0 p v
      have hfeq : f idx = v := cycleUnroll_inv hn0 p v
      have hi0 : idx ≠ 0 := fun h => hvp (by rw [← hfeq, h, hf0])
      have hil : idx ≠ Fin.last (2 * m) := fun h => hvp (by rw [← hfeq, h, hfl])
      have hfilt : P'.filter (fun i => f i = v) = {idx} := by
        ext i; simp only [Finset.mem_filter, P', Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hfi⟩
          rw [← hfeq, cycleUnroll_eq_iff] at hfi
          rcases hfi with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · rfl
          · exact absurd h hil
          · exact absurd h hi0
        · rintro rfl; exact ⟨hfeq ▸ hvP, hfeq⟩
      rw [hfilt, Finset.sum_singleton, hqeq idx hi0 hil, hfeq]
  apply le_antisymm
  · -- Split direction (`≤`): use bipartite LP duality on `cycleGraph (2 * m)`.
    rw [optRev_le_iff]
    intro q hq
    classical
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    have hpX : p ∈ X := by
      rw [Commitment.satisfies_iff] at hSat
      exact hSat.1 (by simp)
    -- Cap infinite combined weights at `M := (vcWeight c X).toNNReal + 1` to obtain a finite
    -- `c_fin`.
    let c := combinedWeight P w q
    let optNN : ℝ≥0 := (vcWeight c X).toNNReal
    let M : ℝ≥0 := optNN + 1
    let c_fin : Fin (2 * m) → ℝ≥0 := fun v => if c v = ⊤ then M else (c v).toNNReal
    have hcv_fin : ∀ v ∈ X, c v < ⊤ := fun v hv => by
      by_contra htop; push Not at htop
      have : vcWeight c X = ⊤ := by
        rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨v, hv, top_le_iff.mp htop⟩
      exact hFin.ne this
    have hc_fin_le : ∀ v, (c_fin v : ℝ≥0∞) ≤ c v := fun v => by
      dsimp only [c_fin]; split_ifs with h
      · rw [h]; exact le_top
      · rw [ENNReal.coe_toNNReal h]
    have hc_fin_X : ∑ v ∈ X, c_fin v = optNN := by
      rw [← ENNReal.coe_inj]
      push_cast
      have hsum : ∑ v ∈ X, (c_fin v : ℝ≥0∞) = vcWeight c X := by
        rw [vcWeight_eq_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt := hcv_fin v hv
        simp only [c_fin, hlt.ne, ↓reduceIte, ENNReal.coe_toNNReal hlt.ne]
      rw [hsum, ENNReal.coe_toNNReal hFin.ne]
    have hvcOpt_fin : vcOptNNReal (cycleGraph (2 * m)) c_fin = optNN := by
      have hMinFin : IsMinVertexCover (cycleGraph (2 * m)) (fun v => (c_fin v : ℝ≥0∞)) X := by
        refine ⟨hMin.isCover, fun Y hY => ?_⟩
        rw [vcWeight_coe_eq_sum, hc_fin_X]
        by_cases htop : ∃ v ∈ Y, c v = ⊤
        · obtain ⟨v, hvY, hvtop⟩ := htop
          have h1 : optNN ≤ M := le_self_add
          have h2 : M = c_fin v := by simp [c_fin, hvtop]
          rw [vcWeight_coe_eq_sum]
          exact ENNReal.coe_le_coe.mpr (h1.trans (h2 ▸
            Finset.single_le_sum (fun _ _ => bot_le) hvY))
        · push Not at htop
          rw [ENNReal.coe_toNNReal hFin.ne]
          have hYeq : vcWeight (fun v => (c_fin v : ℝ≥0∞)) Y = vcWeight c Y := by
            rw [vcWeight_eq_sum, vcWeight_eq_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [c_fin, htop v hv, ↓reduceIte, ENNReal.coe_toNNReal (htop v hv)]
          rw [hYeq]; exact hMin.min_le Y hY
      rw [← ENNReal.coe_inj, coe_vcOptNNReal, ← hMinFin.vcWeight_eq_vcOpt,
        vcWeight_coe_eq_sum, hc_fin_X]
    obtain ⟨y, hyFeas, hyOpt⟩ := exists_optimal_dual_real (isBipartite_cycleGraph_even hm) c_fin
    rw [hvcOpt_fin, ← hc_fin_X] at hyOpt
    have hcs := (complementary_slackness_vc hyFeas hMin.isCover hyOpt).1 p hpX
    -- The two edges incident to `p` in `cycleGraph (2 * m)` are `s(p, f 1)` and `s(p, f (2m - 1))`.
    let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let iLastPred : Fin (2 * m + 1) := ⟨2 * m - 1, by omega⟩
    let eR : Sym2 (Fin (2 * m)) := s(p, f i1)
    let eL : Sym2 (Fin (2 * m)) := s(p, f iLastPred)
    have heR_ne_eL : eR ≠ eL := by
      intro h
      have h1 : f i1 = f iLastPred ∨ p = f iLastPred := by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h2
        · exact Or.inr h1
      rcases h1 with h2 | h2
      · rw [cycleUnroll_eq_iff] at h2
        rcases h2 with h2 | ⟨h2, _⟩ | ⟨h2, _⟩ <;>
          (have := congrArg Fin.val h2
           simp only [i1, iLastPred, Fin.val_zero, Fin.val_last] at this
           omega)
      · rw [← hf0, cycleUnroll_eq_iff] at h2
        rcases h2 with h2 | ⟨_, h2⟩ | ⟨h2, _⟩ <;>
          (have := congrArg Fin.val h2
           simp only [iLastPred, Fin.val_zero, Fin.val_last] at this
           omega)
    have hinc_p : (cycleGraph (2 * m)).incidenceFinset p = {eR, eL} := by
      ext e
      simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heEdge, hpMem⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : (cycleGraph (2 * m)).Adj u v := heEdge
          rcases Sym2.mem_iff.mp hpMem with rfl | rfl
          · exact (cycleGraph_adj_p_mem hn3 p v huv).imp (fun h => by rw [h]) (fun h => by rw [h])
          · exact (cycleGraph_adj_p_mem hn3 p u huv.symm).imp
              (fun h => by rw [h, Sym2.eq_swap]) (fun h => by rw [h, Sym2.eq_swap])
      · rintro (rfl | rfl)
        · refine ⟨?_, Sym2.mem_mk_left _ _⟩
          change (cycleGraph (2 * m)).Adj p (f i1)
          rw [← hf0]
          exact cycleUnroll_adj_path_to_cycle hn3 p (pathGraph_adj.mpr (Or.inl (by simp [i1])))
        · refine ⟨?_, Sym2.mem_mk_left _ _⟩
          change (cycleGraph (2 * m)).Adj p (f iLastPred)
          rw [← hfl]
          exact cycleUnroll_adj_path_to_cycle hn3 p
            (pathGraph_adj.mpr (Or.inr (by simp [iLastPred]; omega)))
    have hsplit_p : y eR + y eL = c_fin p := by
      rw [← Finset.sum_pair heR_ne_eL, ← hinc_p]; exact hcs
    have hcp_lt : c p < ⊤ := hcv_fin p hpX
    have hqp_val : q p = ((c_fin p : ℝ≥0) : ℝ≥0∞) := by
      have hc_eq : c p = q p := combinedWeight_of_mem hpP
      rw [← hc_eq]; simp only [c_fin, hcp_lt.ne, ↓reduceIte, ENNReal.coe_toNNReal hcp_lt.ne]
    -- Define the split pricing `q'` on `pathGraph (2 * m + 1)` and lifted dual `y'`.
    let q' : Pricing (Fin (2 * m + 1)) := fun i =>
      if i = 0 then (y eR : ℝ≥0∞)
      else if i = Fin.last (2 * m) then (y eL : ℝ≥0∞)
      else q (f i)
    have hqp_sum : q p = q' 0 + q' (Fin.last (2 * m)) := by
      rw [hqp_val, ← hsplit_p, ENNReal.coe_add]
      simp [q', hne0l.symm]
    have hq'eq : ∀ i, i ≠ 0 → i ≠ Fin.last (2 * m) → q' i = q (f i) := fun i hi0 hil => by
      simp [q', hi0, hil]
    let c' := combinedWeight P' w' q'
    let c'_fin : Fin (2 * m + 1) → ℝ≥0 := fun i =>
      if i = 0 then y eR else if i = Fin.last (2 * m) then y eL else c_fin (f i)
    have hc'_fin_le : ∀ i, (c'_fin i : ℝ≥0∞) ≤ c' i := fun i => by
      by_cases hi0 : i = 0
      · subst hi0; dsimp only [c']; rw [combinedWeight_of_mem h0P']; simp [c'_fin, q']
      · by_cases hil : i = Fin.last (2 * m)
        · subst hil; dsimp only [c']
          rw [combinedWeight_of_mem hlP']; simp [c'_fin, q', hne0l.symm]
        · simp only [c'_fin, hi0, hil, ↓reduceIte]
          have hceq : c' i = c (f i) := by
            dsimp only [c', c]
            by_cases hfiP : f i ∈ P
            · have hiP' : i ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfiP⟩
              rw [combinedWeight_of_mem hiP', combinedWeight_of_mem hfiP, hq'eq i hi0 hil]
            · have hiNotP' : i ∉ P' := fun h => hfiP (Finset.mem_filter.mp h).2
              rw [combinedWeight_of_notMem hiNotP', combinedWeight_of_notMem hfiP]
          rw [hceq]; exact hc_fin_le (f i)
    -- Map `Sym2.map f` bijects `(pathGraph (2 * m + 1)).edgeFinset` onto `(cycleGraph (2 *
    -- m)).edgeFinset`.
    let y' : Sym2 (Fin (2 * m + 1)) → ℝ≥0 := fun e =>
      if e ∈ (pathGraph (2 * m + 1)).edgeFinset then y (e.map f) else 0
    have hy'_edge : ∀ e ∈ (pathGraph (2 * m + 1)).edgeFinset, y' e = y (e.map f) := fun e he => by
      simp only [y', he, ↓reduceIte]
    have hmap_edge : ∀ e ∈ (pathGraph (2 * m + 1)).edgeFinset,
        e.map f ∈ (cycleGraph (2 * m)).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact cycleUnroll_adj_path_to_cycle hn3 p he
    have hmap_inj : Set.InjOn (Sym2.map f) ((pathGraph (2 * m + 1)).edgeFinset : Set _) := by
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ i₁ j₁ =>
        induction e₂ using Sym2.ind with
        | _ i₂ j₂ =>
          have h1 := pathGraph_adj.mp (SimpleGraph.mem_edgeFinset.mp he₁)
          have h2 := pathGraph_adj.mp (SimpleGraph.mem_edgeFinset.mp he₂)
          change s(f i₁, f j₁) = s(f i₂, f j₂) at heq
          rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [cycleUnroll_eq_iff] at ha hb
            left; constructor <;> (
              rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | rfl | (exfalso; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
                simp at h1 h2 <;> omega))
          · rw [cycleUnroll_eq_iff] at ha hb
            right; constructor <;> (
              rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | rfl | (exfalso; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
                simp at h1 h2 <;> omega))
    have hmap_surj : ∀ e ∈ (cycleGraph (2 * m)).edgeFinset,
        ∃ e' ∈ (pathGraph (2 * m + 1)).edgeFinset, e'.map f = e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨i, j, hij, rfl, rfl⟩ :=
          cycleUnroll_adj_cycle_to_path hn3 p (SimpleGraph.mem_edgeFinset.mp he)
        exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hij, rfl⟩
    have hsum_y' : ∑ e' ∈ (pathGraph (2 * m + 1)).edgeFinset, y' e' =
        ∑ e ∈ (cycleGraph (2 * m)).edgeFinset, y e :=
      Finset.sum_bij (fun e' _ => e'.map f) hmap_edge
        (fun _ h1 _ h2 h => hmap_inj h1 h2 h)
        (fun e he => by obtain ⟨e', he', h⟩ := hmap_surj e he; exact ⟨e', he', h⟩)
        (fun e' he' => hy'_edge e' he')
    have hy'_feas : IsDualFeasible (pathGraph (2 * m + 1)) c'_fin y' := by
      refine ⟨fun e he => ?_, fun i => ?_⟩
      · by_contra hnot
        have hnotF : e ∉ (pathGraph (2 * m + 1)).edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset] using hnot
        simp only [y', hnotF, ↓reduceIte] at he
        exact he rfl
      · by_cases hi0 : i = 0
        · subst hi0
          have h01 : (pathGraph (2 * m + 1)).Adj 0 i1 := pathGraph_adj.mpr (Or.inl (by simp [i1]))
          have hinc0 : (pathGraph (2 * m + 1)).incidenceFinset 0 = {s(0, i1)} := by
            ext e; simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨he, h0⟩
              induction e using Sym2.ind with
              | _ a b =>
                have hab := pathGraph_adj.mp he
                rcases Sym2.mem_iff.mp h0 with rfl | rfl
                · have hb : b = i1 := Fin.ext (by
                    dsimp only [i1]; rcases hab with h | h <;> simp only [Fin.val_zero] at h <;>
                      omega)
                  rw [hb]
                · have ha : a = i1 := Fin.ext (by
                    dsimp only [i1]; rcases hab with h | h <;> simp only [Fin.val_zero] at h <;>
                      omega)
                  rw [ha, Sym2.eq_swap]
            · rintro rfl; exact ⟨h01, Sym2.mem_mk_left _ _⟩
          rw [hinc0, Finset.sum_singleton, hy'_edge _ (SimpleGraph.mem_edgeFinset.mpr h01)]
          change y s(f 0, f i1) ≤ c'_fin 0
          simp [c'_fin, eR, hf0]
        · by_cases hil : i = Fin.last (2 * m)
          · subst hil
            have hll : (pathGraph (2 * m + 1)).Adj (Fin.last (2 * m)) iLastPred :=
              pathGraph_adj.mpr (Or.inr (by simp [iLastPred]; omega))
            have hincl : (pathGraph (2 * m + 1)).incidenceFinset (Fin.last (2 * m)) =
                {s(Fin.last (2 * m), iLastPred)} := by
              ext e; simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨he, hl⟩
                induction e using Sym2.ind with
                | _ a b =>
                  have hab := pathGraph_adj.mp he
                  rcases Sym2.mem_iff.mp hl with rfl | rfl
                  · have hb : b = iLastPred := Fin.ext (by
                      simp only [iLastPred, Fin.val_last] at hab ⊢
                      have := b.isLt; rcases hab with h | h <;> omega)
                    rw [hb]
                  · have ha : a = iLastPred := Fin.ext (by
                      simp only [iLastPred, Fin.val_last] at hab ⊢
                      have := a.isLt; rcases hab with h | h <;> omega)
                    rw [ha, Sym2.eq_swap]
              · rintro rfl; exact ⟨hll, Sym2.mem_mk_left _ _⟩
            rw [hincl, Finset.sum_singleton, hy'_edge _ (SimpleGraph.mem_edgeFinset.mpr hll)]
            change y s(f (Fin.last (2 * m)), f iLastPred) ≤ c'_fin (Fin.last (2 * m))
            simp [c'_fin, eL, hfl, hne0l.symm]
          · -- Interior `0 < i < 2m`: `Sym2.map f` injects `incidenceFinset i` into `f i`.
            have hsub_inc : ((pathGraph (2 * m + 1)).incidenceFinset i).image (Sym2.map f) ⊆
                (cycleGraph (2 * m)).incidenceFinset (f i) := by
              intro e he
              obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
              rw [SimpleGraph.mem_incidenceFinset] at he' ⊢
              exact ⟨SimpleGraph.mem_edgeFinset.mp
                  (hmap_edge e' (SimpleGraph.mem_edgeFinset.mpr he'.1)),
                Sym2.mem_map.mpr ⟨i, he'.2, rfl⟩⟩
            have hsum_le : ∑ e' ∈ (pathGraph (2 * m + 1)).incidenceFinset i, y' e' ≤
                ∑ e ∈ (cycleGraph (2 * m)).incidenceFinset (f i), y e := by
              have hcongr : ∑ e' ∈ (pathGraph (2 * m + 1)).incidenceFinset i, y' e' =
                  ∑ e' ∈ (pathGraph (2 * m + 1)).incidenceFinset i, y (e'.map f) :=
                Finset.sum_congr rfl fun e' he' =>
                  hy'_edge e' (SimpleGraph.mem_edgeFinset.mpr
                    (SimpleGraph.mem_incidenceFinset.mp he').1)
              have hinj' : Set.InjOn (Sym2.map f)
                  ((pathGraph (2 * m + 1)).incidenceFinset i : Set _) :=
                fun e₁ h1 e₂ h2 h => hmap_inj
                  (SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp h1).1)
                  (SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp h2).1) h
              rw [hcongr, ← Finset.sum_image hinj']
              exact Finset.sum_le_sum_of_subset hsub_inc
            simp only [c'_fin, hi0, hil, ↓reduceIte]
            exact hsum_le.trans (hyFeas.vertex_le (f i))
    -- Now prove `q'` is feasible with witness `X' = univ.filter (fun i => f i ∈ X)`.
    set X' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => f i ∈ X)
    have hliftX := hlift_wt q q' hqp_sum hq'eq X
    have hq'_feas : IsFeasiblePricing (pathGraph (2 * m + 1)) P' w' C' q' := by
      refine isFeasiblePricing_of_witness (X := X') ⟨hliftX.1.mp hMin.isCover, fun Y' hY' => ?_⟩
        (hliftX.2 ▸ hFin) (fun i hiP' hqi => ?_) (by
          rw [Commitment.satisfies_commitAll_iff]
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hpX⟩
          · rw [Finset.mem_singleton.mp hi']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl ▸ hpX⟩)
      · calc
          vcWeight c' X' = vcWeight c X := hliftX.2.symm
          _ = (optNN : ℝ≥0∞) := (ENNReal.coe_toNNReal hFin.ne).symm
          _ = ((∑ e ∈ (cycleGraph (2 * m)).edgeFinset, y e : ℝ≥0) : ℝ≥0∞) := by
            rw [hyOpt, hc_fin_X]
          _ = ((∑ e' ∈ (pathGraph (2 * m + 1)).edgeFinset, y' e' : ℝ≥0) : ℝ≥0∞) := by
            rw [hsum_y']
          _ ≤ ((∑ i ∈ Y', c'_fin i : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr (weak_duality_vc hy'_feas hY')
          _ = ∑ i ∈ Y', (c'_fin i : ℝ≥0∞) := by push_cast; rfl
          _ ≤ vcWeight c' Y' := by
            rw [vcWeight_eq_sum]; exact Finset.sum_le_sum fun i _ => hc'_fin_le i
      · by_cases hi0 : i = 0
        · subst hi0; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hpX⟩
        · by_cases hil : i = Fin.last (2 * m)
          · subst hil; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl ▸ hpX⟩
          · have hqfi : q (f i) < ⊤ := by rwa [← hq'eq i hi0 hil]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hSell (f i) (Finset.mem_filter.mp hiP').2 hqfi⟩
    rw [hrev_eq q q' (by simp [q']) (by simp [q', hne0l.symm]) hqp_sum hq'eq]
    exact le_optRev_of_isFeasible hq'_feas
  · -- Join direction (`≥`): combine endpoint prices `q' 0 + q' (2m)` back into `q p`.
    rw [optRev_le_iff]
    intro q' hq'
    obtain ⟨X', hMin', hFin', hSell', hSat'⟩ := hq'.exists_witness
    have h0X' : (0 : Fin (2 * m + 1)) ∈ X' := by
      rw [Commitment.satisfies_iff] at hSat'; exact hSat'.1 (by simp [C'])
    have hlX' : Fin.last (2 * m) ∈ X' := by
      rw [Commitment.satisfies_iff] at hSat'; exact hSat'.1 (by simp [C'])
    have hq'0_lt : q' 0 < ⊤ := by
      by_contra htop; push Not at htop
      have : vcWeight (combinedWeight P' w' q') X' = ⊤ := by
        rw [vcWeight_eq_sum]
        exact ENNReal.sum_eq_top.mpr ⟨0, h0X',
          by rw [combinedWeight_of_mem h0P']; exact top_le_iff.mp htop⟩
      exact hFin'.ne this
    have hq'l_lt : q' (Fin.last (2 * m)) < ⊤ := by
      by_contra htop; push Not at htop
      have : vcWeight (combinedWeight P' w' q') X' = ⊤ := by
        rw [vcWeight_eq_sum]
        exact ENNReal.sum_eq_top.mpr
          ⟨Fin.last (2 * m), hlX', by rw [combinedWeight_of_mem hlP']; exact top_le_iff.mp htop⟩
      exact hFin'.ne this
    let q : Pricing (Fin (2 * m)) := fun v =>
      if v = p then q' 0 + q' (Fin.last (2 * m))
      else q' (cycleUnrollInv hn0 p v)
    have hqp_sum : q p = q' 0 + q' (Fin.last (2 * m)) := by simp [q]
    have hqeq : ∀ i, i ≠ 0 → i ≠ Fin.last (2 * m) → q' i = q (f i) := fun i hi0 hil => by
      have hfp : f i ≠ p := by
        intro h; rw [← hf0, cycleUnroll_eq_iff] at h
        rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      have hiLt : i.val < 2 * m := by
        have := i.isLt; have : i.val ≠ 2 * m := fun h => hil (Fin.ext h); omega
      simp only [q, hfp, ↓reduceIte]
      dsimp only [f]; rw [cycleUnrollInv_unroll hn0 p hiLt]
    let X : Finset (Fin (2 * m)) := X'.image f
    have hpX : p ∈ X := Finset.mem_image.mpr ⟨0, h0X', hf0⟩
    have hX'_eq : X' = Finset.univ.filter (fun i => f i ∈ X) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, Finset.mem_image]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hfj⟩
        rw [cycleUnroll_eq_iff] at hfj
        rcases hfj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hj
        · exact hlX'
        · exact h0X'
    have hliftX := hlift_wt q q' hqp_sum hqeq X
    have hq_feas : IsFeasiblePricing (cycleGraph (2 * m)) P w (Commitment.singletonYes p) q := by
      refine isFeasiblePricing_of_witness (X := X)
        ⟨hliftX.1.mpr (hX'_eq ▸ hMin'.isCover), fun Y hY => ?_⟩
        (by rw [hliftX.2, ← hX'_eq]; exact hFin') (fun v hvP hqv => ?_) (by
          rw [Commitment.satisfies_iff]; simp [hpX])
      · have hliftY := hlift_wt q q' hqp_sum hqeq Y
        rw [hliftX.2, ← hX'_eq, hliftY.2]
        exact hMin'.min_le _ (hliftY.1.mp hY)
      · by_cases hvp : v = p
        · exact hvp ▸ hpX
        · let idx := cycleUnrollInv hn0 p v
          have hfeq : f idx = v := cycleUnroll_inv hn0 p v
          have hiP' : idx ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ hvP⟩
          have hq'i : q' idx < ⊤ := by simpa [q, hvp] using hqv
          exact Finset.mem_image.mpr ⟨idx, hSell' idx hiP' hq'i, hfeq⟩
    rw [← hrev_eq q q' hq'0_lt hq'l_lt hqp_sum hqeq]
    exact le_optRev_of_isFeasible hq_feas

/-- **Full Even-Cycle Reduction to Two Paths (Section 4, line 872 of `arXiv:2607.16078`)**:
combining Option 1 (`singletonNo p`) and Option 2 (`singletonYes p`), any even cycle
`cycleGraph (2 * m)` (`m ≥ 2`) with a priceable vertex `p ∈ P` reduces to the maximum of two
committed path instances on `pathGraph (2 * m + 1)`. -/
theorem optRev_evenCycle_eq_max_paths {m : ℕ} (hm : 2 ≤ m) (P : Finset (Fin (2 * m)))
    (w : Fin (2 * m) → ℝ≥0) {p : Fin (2 * m)} (hpP : p ∈ P) :
    let hn0 : 0 < 2 * m := by omega
    let f := cycleUnroll hn0 p
    let P' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => f i ∈ P)
    let w' : Fin (2 * m + 1) → ℝ≥0 := fun i => w (f i)
    optRev (cycleGraph (2 * m)) P w Commitment.empty =
      max (optRev (pathGraph (2 * m + 1)) P' w' (Commitment.commitAll {0, Fin.last (2 * m)}))
          (optRev (pathGraph (2 * m + 1)) P' w' ⟨∅, {0, Fin.last (2 * m)}, by simp⟩) := by
  intro hn0 f P' w'
  rw [optRev_root_eq_max (cycleGraph (2 * m)) P w p,
    optRev_evenCycle_singletonYes_eq_path hm P w hpP,
    optRev_cycle_singletonNo_eq_path (by omega) P w hpP]

end Cycles

end Papers.arxiv_2607_16078

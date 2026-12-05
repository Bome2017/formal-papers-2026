module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic

/-!
# Enumeration of Full Steiner Topologies

This module proves Lemma `lemfullcount` (`main.tex` lines 260–267) of
Eungyu Woo and Donghoon Shin, *Exact Algorithms for Minimum Steiner Point Trees with Bounded
Edge Length* (`arXiv:2608.00795`):

- `isTree_of_connected_ncard_edgeSet_le`: helper showing a connected finite graph with at most
  `|V| - 1` edges is a tree.
- `fullSteinerTopologyTwo` and `fullSteinerTopologyThree`: explicit unique full Steiner
  topologies for `n = 2` and `n = 3`.
- `FullSteinerTopology.aut_eq_one_of_fix_terminals`: every terminal-fixing automorphism of a
  full Steiner topology is trivial (so `Perm (Fin (n - 2))` acts freely on concrete topologies).
- `card_fullTopologyClass` (`lemfullcount`): for all `n ≥ 3`, the number of isomorphism classes
  of full Steiner topologies on `n` labeled terminals is
  `F_n = (2n - 5)!! = (2n - 4)! / (2^(n - 2) * (n - 2)!)`.
-/

public section

namespace Papers.arxiv_2608_00795

open scoped Nat

/-! ## General Finite Tree Helpers -/

/-- A connected finite simple graph with at most `|V| - 1` edges is a tree. -/
theorem isTree_of_connected_ncard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hle : G.edgeSet.ncard + 1 ≤ Nat.card V) : G.IsTree := by
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  have hTcard := hTtree.ncard_edgeSet_add_one
  have hTeq : T.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hTle) (by omega) (Set.toFinite _)
  have hGeqT : G = T := SimpleGraph.edgeSet_inj.mp hTeq.symm
  rwa [hGeqT]

private theorem ncard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by simp)

private theorem isTree_path_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  ((SimpleGraph.isTree_iff_existsUnique_path.mp hG).2 u v).unique hp hq

/-! ## Algebraic Double Factorial Identity -/

/-- Exact divisibility `2^k * k! ∣ (2k)!` for every `k : ℕ`. -/
theorem two_pow_mul_factorial_dvd_two_mul_factorial :
    ∀ k : ℕ, 2 ^ k * k ! ∣ (2 * k)!
  | 0 => by simp
  | k + 1 => by
    obtain ⟨m, hm⟩ := two_pow_mul_factorial_dvd_two_mul_factorial k
    refine ⟨(2 * k + 1) * m, ?_⟩
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, hm, pow_succ, Nat.factorial_succ]
    ring

/-- The double factorial identity `(2n - 5)‼ = (2n - 4)! / (2^(n - 2) * (n - 2)!)` for `n ≥ 3`
(`main.tex`, Lemma `lemfullcount`, line 262). -/
theorem doubleFactorial_eq_factorial_div {n : ℕ} (hn : 3 ≤ n) :
    (2 * n - 5)‼ = (2 * n - 4)! / (2 ^ (n - 2) * (n - 2)!) := by
  have hgen : ∀ k : ℕ, 1 ≤ k → (2 * k - 1)‼ * (2 ^ k * k !) = (2 * k)! := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have hstep := ih hm1
        have h1 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
        have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, Nat.doubleFactorial_add_two, h2, Nat.factorial_succ, Nat.factorial_succ,
          pow_succ, Nat.factorial_succ]
        have h3 : (2 * m - 1) + 2 = 2 * m + 1 := by omega
        rw [h3]
        calc (2 * m + 1) * (2 * m - 1)‼ * (2 ^ m * 2 * ((m + 1) * m !))
            = (2 * m + 2) * (2 * m + 1) * ((2 * m - 1)‼ * (2 ^ m * m !)) := by ring
          _ = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by rw [hstep]
          _ = ((2 * m + 1) + 1) * ((2 * m + 1) * (2 * m)!) := by ring
  have hk : 1 ≤ n - 2 := by omega
  have hmul := hgen (n - 2) hk
  have h1 : 2 * (n - 2) - 1 = 2 * n - 5 := by omega
  have h2 : 2 * (n - 2) = 2 * n - 4 := by omega
  rw [h1, h2] at hmul
  have hpos : 0 < 2 ^ (n - 2) * (n - 2)! :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.factorial_pos _)
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-! ## Concrete Topologies for `n = 2` and `n = 3` -/

private def graphTwo : SimpleGraph (Fin 2 ⊕ Fin 0) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- The unique full Steiner topology on `2` terminals (a single edge between `inl 0` and
`inl 1`). -/
def fullSteinerTopologyTwo : FullSteinerTopology 2 where
  graph := graphTwo
  isTree := by
    have hconn : graphTwo.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    refine isTree_of_connected_ncard_edgeSet_le hconn ?_
    have hsub : graphTwo.edgeSet ⊆ {s(Sum.inl 0, Sum.inl 1)} := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with i | s <;> rcases v with j | s'
        · fin_cases i <;> fin_cases j <;> simp_all [graphTwo, Sym2.eq_swap]
        · exact Fin.elim0 s'
        · exact Fin.elim0 s
        · exact Fin.elim0 s
    have hcard : ({s(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2))} :
        Set (Sym2 (Fin 2 ⊕ Fin 0))).ncard = 1 := Set.ncard_singleton _
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  terminal_deg := by
    intro i
    fin_cases i
    · have h : graphTwo.neighborSet (Sum.inl 0) = {Sum.inl 1} := by
        ext v; rcases v with j | s
        · fin_cases j <;> simp [graphTwo]
        · exact Fin.elim0 s
      change (graphTwo.neighborSet (Sum.inl 0)).ncard = 1
      rw [h, Set.ncard_singleton]
    · have h : graphTwo.neighborSet (Sum.inl 1) = {Sum.inl 0} := by
        ext v; rcases v with j | s
        · fin_cases j <;> simp [graphTwo]
        · exact Fin.elim0 s
      change (graphTwo.neighborSet (Sum.inl 1)).ncard = 1
      rw [h, Set.ncard_singleton]
  internal_deg := fun s ↦ Fin.elim0 s

private def graphThree : SimpleGraph (Fin 3 ⊕ Fin 1) where
  Adj u v := (u = Sum.inr 0 ∧ v.isLeft) ∨ (v = Sum.inr 0 ∧ u.isLeft)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> simp at hl⟩

/-- The unique full Steiner topology on `3` terminals (star centered at `inr 0`). -/
def fullSteinerTopologyThree : FullSteinerTopology 3 where
  graph := graphThree
  isTree := by
    let root : Fin 3 ⊕ Fin 1 := Sum.inr 0
    let parent : Fin 3 ⊕ Fin 1 → Fin 3 ⊕ Fin 1 := fun _ ↦ root
    let depth : Fin 3 ⊕ Fin 1 → ℕ := fun v ↦ if v = root then 0 else 1
    have hne : ∀ v : Fin 3 ⊕ Fin 1, v ≠ root → parent v ≠ v := fun _ hv ↦ hv.symm
    have htree := isTree_parentGraph root parent depth
      (fun v hv ↦ by simp [depth, hv]) (fun v hv ↦ by simp [depth, parent, hv]) hne
    have hEq : parentGraph root parent hne = graphThree := by
      ext u v
      simp only [parentGraph_adj_iff, graphThree, parent, root]
      rcases u with i | s <;> rcases v with j | s'
      · simp
      · fin_cases s'; simp
      · fin_cases s; simp
      · fin_cases s; fin_cases s'; simp
    rwa [← hEq]
  terminal_deg := by
    intro i
    have h : graphThree.neighborSet (Sum.inl i) = {Sum.inr 0} := by
      ext v; rcases v with j | s
      · simp [graphThree]
      · fin_cases s; simp [graphThree]
    rw [h, Set.ncard_singleton]
  internal_deg := by
    intro s
    fin_cases s
    have h : graphThree.neighborSet (Sum.inr 0) =
        Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1) := by
      ext v; rcases v with j | s'
      · simp [graphThree]
      · fin_cases s'; simp [graphThree]
    change (graphThree.neighborSet (Sum.inr 0)).ncard = 3
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Uniqueness of `FullSteinerTopology 3`. -/
theorem eq_fullSteinerTopologyThree (H : FullSteinerTopology 3) :
    H = fullSteinerTopologyThree := by
  classical
  ext u v
  have hdeg_s : (H.graph.neighborSet (Sum.inr 0)).ncard = 3 := H.internal_deg 0
  have hsub : H.graph.neighborSet (Sum.inr 0) ⊆ Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1) := by
    intro w hw
    rcases w with j | s'
    · exact ⟨j, rfl⟩
    · fin_cases s'
      exact False.elim (H.graph.loopless.irrefl _ hw)
  have hrange_card : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1)).ncard = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hneigh_s : H.graph.neighborSet (Sum.inr 0) =
      Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1) :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hadj_si : ∀ i : Fin 3, H.graph.Adj (Sum.inr 0) (Sum.inl i) := by
    intro i
    have hi : Sum.inl i ∈ H.graph.neighborSet (Sum.inr 0) := by
      rw [hneigh_s]; exact ⟨i, rfl⟩
    exact hi
  have hnot_ll : ∀ i j : Fin 3, ¬ H.graph.Adj (Sum.inl i) (Sum.inl j) := by
    intro i j hij
    have hi1 := H.terminal_deg i
    have hmem1 : Sum.inr 0 ∈ H.graph.neighborSet (Sum.inl i) := (hadj_si i).symm
    have hmem2 : Sum.inl j ∈ H.graph.neighborSet (Sum.inl i) := hij
    have hsub2 : ({Sum.inr 0, Sum.inl j} : Set (Fin 3 ⊕ Fin 1)) ⊆
        H.graph.neighborSet (Sum.inl i) := by
      intro w hw; rcases hw with rfl | rfl <;> assumption
    have h2 : ({Sum.inr 0, Sum.inl j} : Set (Fin 3 ⊕ Fin 1)).ncard = 2 :=
      Set.ncard_pair (by simp)
    have := Set.ncard_le_ncard hsub2 (Set.toFinite _)
    omega
  rcases u with i | s <;> rcases v with j | s'
  · simp [fullSteinerTopologyThree, graphThree, hnot_ll i j]
  · fin_cases s'
    simp [fullSteinerTopologyThree, graphThree, (hadj_si i).symm]
  · fin_cases s
    simp [fullSteinerTopologyThree, graphThree, hadj_si j]
  · fin_cases s; fin_cases s'
    simp [fullSteinerTopologyThree, graphThree]

/-! ## Triviality of Terminal-Fixing Automorphisms -/

private theorem exists_terminal_in_branch {n : ℕ} (H : FullSteinerTopology n)
    {u v : Fin n ⊕ Fin (n - 2)} (huv : H.graph.Adj u v) :
    ∃ i : Fin n, ∃ p : H.graph.Walk v (Sum.inl i), p.IsPath ∧ u ∉ p.support := by
  classical
  let P : Set ℕ := {len : ℕ | ∃ w : Fin n ⊕ Fin (n - 2),
    ∃ p : H.graph.Walk v w, p.IsPath ∧ u ∉ p.support ∧ p.length = len}
  have hPne : P.Nonempty := ⟨0, v, .nil, SimpleGraph.Walk.IsPath.nil, by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact huv.ne, rfl⟩
  have hPbdd : BddAbove P := by
    refine ⟨Fintype.card (Fin n ⊕ Fin (n - 2)), ?_⟩
    rintro len ⟨w, p, hp, _, rfl⟩
    have hnd := hp.support_nodup
    have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    have hcard : p.support.length ≤ Fintype.card (Fin n ⊕ Fin (n - 2)) :=
      hnd.length_le_card
    omega
  let maxLen := sSup P
  have hmem : maxLen ∈ P := Nat.sSup_mem hPne hPbdd
  obtain ⟨w, p, hp, hu_not, hplen⟩ := hmem
  cases w with
  | inl i => exact ⟨i, p, hp, hu_not⟩
  | inr s =>
    exfalso
    have hdeg3 : (H.graph.neighborSet (Sum.inr s)).ncard = 3 := H.internal_deg s
    have hbad_le : ({z : Fin n ⊕ Fin (n - 2) |
        H.graph.Adj (Sum.inr s) z ∧ (z ∈ p.support ∨ z = u)}).ncard ≤ 2 := by
      have hsub : {z : Fin n ⊕ Fin (n - 2) |
          H.graph.Adj (Sum.inr s) z ∧ (z ∈ p.support ∨ z = u)} ⊆ {p.penultimate, u} := by
        intro z ⟨hadj, hz⟩
        rcases hz with hsupp | rfl
        · exact Or.inl (H.isTree.isAcyclic.eq_penultimate_of_adj_end hp hadj hsupp)
        · exact Or.inr rfl
      calc ({z | H.graph.Adj (Sum.inr s) z ∧ (z ∈ p.support ∨ z = u)}).ncard
          ≤ ({p.penultimate, u} : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := ncard_pair_le_two _ _
    have hex : ∃ z ∈ H.graph.neighborSet (Sum.inr s), ¬ (z ∈ p.support ∨ z = u) := by
      by_contra hno
      push Not at hno
      have hsub : H.graph.neighborSet (Sum.inr s) ⊆
          {z | H.graph.Adj (Sum.inr s) z ∧ (z ∈ p.support ∨ z = u)} :=
        fun z hz ↦ ⟨hz, hno z hz⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    obtain ⟨z, hz_mem, hz_not⟩ := hex
    have hz_adj : H.graph.Adj (Sum.inr s) z := hz_mem
    push Not at hz_not
    let p' : H.graph.Walk v z := p.concat hz_adj
    have hp'_path : p'.IsPath := SimpleGraph.Walk.IsPath.concat hp hz_not.1 hz_adj
    have hu_not' : u ∉ p'.support := by
      change u ∉ (p.concat hz_adj).support
      rw [SimpleGraph.Walk.support_concat]
      simp [hu_not, hz_not.2.symm]
    have hmem' : p.length + 1 ∈ P :=
      ⟨z, p', hp'_path, hu_not', SimpleGraph.Walk.length_concat p hz_adj⟩
    have hle := le_csSup hPbdd hmem'
    omega

/-- In a full Steiner topology, every terminal-fixing automorphism of `H` is the identity. -/
theorem FullSteinerTopology.aut_eq_one_of_fix_terminals {n : ℕ} (H : FullSteinerTopology n)
    (σ : Equiv.Perm (Fin (n - 2)))
    (hσ : ∀ u v : Fin n ⊕ Fin (n - 2),
      H.graph.Adj u v ↔
        H.graph.Adj (Equiv.sumCongr (Equiv.refl (Fin n)) σ u)
          (Equiv.sumCongr (Equiv.refl (Fin n)) σ v)) :
    σ = 1 := by
  classical
  let auto : H.graph ≃g H.graph :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin n)) σ
      map_rel_iff' := fun {a b} ↦ (hσ a b).symm }
  have hfix_term : ∀ i : Fin n, auto (Sum.inl i) = Sum.inl i := fun _ ↦ rfl
  have hfix_on_path : ∀ (i j : Fin n) (p : H.graph.Walk (Sum.inl i) (Sum.inl j)),
      p.IsPath → ∀ w ∈ p.support, auto w = w := by
    intro i j p hp w hw
    let p' : H.graph.Walk (Sum.inl i) (Sum.inl j) :=
      (p.map auto.toHom).copy (hfix_term i) (hfix_term j)
    have hp' : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_copy]
      exact hp.map auto.injective
    have heq : p' = p := isTree_path_unique H.isTree hp' hp
    have hsupp : p'.support = p.support := congrArg SimpleGraph.Walk.support heq
    have hmap_supp : p'.support = p.support.map auto := by
      simp [p', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    have hlist : p.support.map auto = p.support := hmap_supp.symm.trans hsupp
    have hfix_list : ∀ (L : List (Fin n ⊕ Fin (n - 2))),
        L.map auto = L → ∀ x ∈ L, auto x = x := by
      intro L
      induction L with
      | nil => intro _ _ hx; exact False.elim (List.not_mem_nil hx)
      | cons a t ih =>
        intro hL x hx
        simp only [List.map_cons, List.cons.injEq] at hL
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hL.1
        · exact ih hL.2 x hxt
    exact hfix_list p.support hlist w hw
  ext s
  have hdeg3 : (H.graph.neighborSet (Sum.inr s)).ncard = 3 := H.internal_deg s
  have hne1 : (H.graph.neighborSet (Sum.inr s)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨u₁, hu₁_mem⟩ := hne1
  have hu₁ : H.graph.Adj (Sum.inr s) u₁ := hu₁_mem
  have hne2 : (H.graph.neighborSet (Sum.inr s) \ {u₁}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [Set.ncard_sdiff_singleton_of_mem hu₁_mem]
    omega
  obtain ⟨u₂, hu₂_mem, hu₂_ne⟩ := hne2
  have hu₂ : H.graph.Adj (Sum.inr s) u₂ := hu₂_mem
  obtain ⟨i₁, p₁, hp₁, hs_not₁⟩ := exists_terminal_in_branch H hu₁
  obtain ⟨i₂, p₂, hp₂, hs_not₂⟩ := exists_terminal_in_branch H hu₂
  let q₁ : H.graph.Walk (Sum.inl i₁) (Sum.inr s) := p₁.reverse.concat hu₁.symm
  let q₂ : H.graph.Walk (Sum.inr s) (Sum.inl i₂) := .cons hu₂ p₂
  have hdisj : Disjoint p₁.support.toFinset p₂.support.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [List.mem_toFinset] at hx₁ hx₂
    let r₁ : H.graph.Walk u₁ x := p₁.takeUntil x hx₁
    let r₂ : H.graph.Walk x u₂ := (p₂.takeUntil x hx₂).reverse
    let r : H.graph.Walk u₁ u₂ := (r₁.append r₂).bypass
    have hr_path : r.IsPath := SimpleGraph.Walk.bypass_isPath _
    have hs_not_r : Sum.inr s ∉ r.support := by
      intro hs_r
      have hs_app := SimpleGraph.Walk.support_bypass_subset_support _ hs_r
      rw [SimpleGraph.Walk.support_append] at hs_app
      rcases List.mem_append.mp hs_app with hs₁ | hs₂
      · exact hs_not₁ (SimpleGraph.Walk.support_takeUntil_subset_support p₁ hx₁ hs₁)
      · have hs₂' : Sum.inr s ∈ (p₂.takeUntil x hx₂).support := by
          have hsub : r₂.support.tail ⊆ r₂.support := List.tail_subset _
          have hmem := hsub hs₂
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        exact hs_not₂ (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hx₂ hs₂')
    let r_direct : H.graph.Walk u₁ u₂ := .cons hu₁.symm (.cons hu₂ .nil)
    have hr_direct_path : r_direct.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsup : r_direct.support = [u₁, Sum.inr s, u₂] := rfl
      rw [hsup]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨hu₁.ne', Ne.symm hu₂_ne⟩, hu₂.ne, not_false⟩
    have heq := isTree_path_unique H.isTree hr_path hr_direct_path
    have hs_in : Sum.inr s ∈ r_direct.support := by simp [r_direct]
    rw [← heq] at hs_in
    exact hs_not_r hs_in
  let fullPath : H.graph.Walk (Sum.inl i₁) (Sum.inl i₂) := q₁.append q₂
  have hfullPath : fullPath.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hq2_supp : q₂.support = Sum.inr s :: p₂.support := rfl
    have hq1_supp : q₁.support = p₁.reverse.support ++ [Sum.inr s] :=
      SimpleGraph.Walk.support_concat _ _
    have hsupp : fullPath.support = p₁.reverse.support ++ (Sum.inr s :: p₂.support) := by
      change (q₁.append q₂).support = _
      rw [SimpleGraph.Walk.support_append, hq1_supp, hq2_supp]
      simp [List.append_assoc]
    rw [hsupp, List.nodup_append]
    refine ⟨hp₁.reverse.support_nodup, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨hs_not₂, hp₂.support_nodup⟩
    · intro x hx₁ y hy₂ hxy
      subst hxy
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx₁
      rcases List.mem_cons.mp hy₂ with rfl | hx₂
      · exact hs_not₁ hx₁
      · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx₂)
  have hs_mem : Sum.inr s ∈ fullPath.support := by
    change Sum.inr s ∈ (q₁.append q₂).support
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
    simp
  have hfix_s := hfix_on_path i₁ i₂ fullPath hfullPath (Sum.inr s) hs_mem
  have hσs : σ s = s := Sum.inr.inj hfix_s
  exact congrArg Fin.val hσs

/-! ## Leaf-Insertion / Leaf-Deletion Bijection (`n → n + 1`) -/

/-- For `n ≥ 3`, the unique neighbor of a terminal leaf `inl i` in a `FullSteinerTopology n`
is an internal vertex `inr s`. -/
theorem FullSteinerTopology.existsUnique_internal_neighbor {n : ℕ} (hn : 3 ≤ n)
    (H : FullSteinerTopology n) (i : Fin n) :
    ∃! s : Fin (n - 2), H.graph.Adj (Sum.inl i) (Sum.inr s) := by
  classical
  have hdeg1 : (H.graph.neighborSet (Sum.inl i)).ncard = 1 := H.terminal_deg i
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdeg1
  have hmem : w ∈ H.graph.neighborSet (Sum.inl i) := by rw [hw]; exact Set.mem_singleton w
  rcases w with j | s
  · exfalso
    have hj1 : (H.graph.neighborSet (Sum.inl j)).ncard = 1 := H.terminal_deg j
    have hj_eq : H.graph.neighborSet (Sum.inl j) = {Sum.inl i} := by
      refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [hj1, Set.ncard_singleton])
        (Set.toFinite _)).symm
      exact Set.singleton_subset_iff.mpr hmem.symm
    have hex_k : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
        intro k _
        by_cases hki : k = i
        · simp [hki]
        · simp [hno k hki]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc
      have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨k, hki, hkj⟩ := hex_k
    obtain ⟨p⟩ := H.isTree.connected (Sum.inl i) (Sum.inl k)
    obtain ⟨q, hq_path⟩ : ∃ q : H.graph.Walk (Sum.inl i) (Sum.inl k), q.IsPath :=
      ⟨p.bypass, SimpleGraph.Walk.bypass_isPath p⟩
    cases q with
    | nil => exact hki rfl
    | @cons _ v₁ _ h₁ rest =>
      have hv₁ : v₁ = Sum.inl j := by
        have hv₁_mem : v₁ ∈ H.graph.neighborSet (Sum.inl i) := h₁
        rw [hw] at hv₁_mem
        exact hv₁_mem
      subst hv₁
      cases rest with
      | nil => exact hkj rfl
      | @cons _ v₂ _ h₂ rest2 =>
        have hv₂ : v₂ = Sum.inl i := by
          have hv₂_mem : v₂ ∈ H.graph.neighborSet (Sum.inl j) := h₂
          rw [hj_eq] at hv₂_mem
          exact hv₂_mem
        subst hv₂
        have hnd := hq_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support rest2))
  · refine ⟨s, hmem, ?_⟩
    intro s' hs'
    have hmem' : Sum.inr s' ∈ H.graph.neighborSet (Sum.inl i) := hs'
    rw [hw] at hmem'
    exact Sum.inr.inj hmem'

private def skipInternalEmb {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1)) :
    Fin (n - 2) ↪ Fin (n + 1 - 2) where
  toFun j :=
    (Fin.succAbove (s.cast (by omega : n - 1 = (n - 2) + 1)) j).cast
      (by omega : (n - 2) + 1 = n + 1 - 2)
  inj' j₁ j₂ h := by
    have hv : (Fin.succAbove (s.cast (by omega : n - 1 = (n - 2) + 1)) j₁).val =
        (Fin.succAbove (s.cast (by omega : n - 1 = (n - 2) + 1)) j₂).val := by
      simpa using congrArg Fin.val h
    exact Fin.succAbove_right_injective (Fin.ext hv)

private theorem skipInternalEmb_val {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1)) (j : Fin (n - 2)) :
    (skipInternalEmb hn s j).val =
      (Fin.succAbove (s.cast (by omega : n - 1 = (n - 2) + 1)) j).val := rfl

private def skipVertexEmb {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1)) :
    (Fin n ⊕ Fin (n - 2)) ↪ (Fin (n + 1) ⊕ Fin (n + 1 - 2)) where
  toFun := Sum.map Fin.castSucc (skipInternalEmb hn s)
  inj' := Sum.map_injective.mpr ⟨Fin.castSucc_injective n, (skipInternalEmb hn s).injective⟩

private theorem skipVertexEmb_ne_last {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1))
    (x : Fin n ⊕ Fin (n - 2)) :
    skipVertexEmb hn s x ≠ Sum.inl (Fin.last n) := by
  intro hx
  rcases x with i | j
  · exact Fin.castSucc_ne_last i (Sum.inl.inj hx)
  · simp [skipVertexEmb] at hx

private theorem skipVertexEmb_ne_internal {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1))
    (x : Fin n ⊕ Fin (n - 2)) :
    skipVertexEmb hn s x ≠ Sum.inr (s.cast (by omega : n - 1 = n + 1 - 2)) := by
  intro hx
  rcases x with i | j
  · simp [skipVertexEmb] at hx
  · simp only [skipVertexEmb, Function.Embedding.coeFn_mk, Sum.map_inr, Sum.inr.injEq] at hx
    have hv : (Fin.succAbove (s.cast (by omega : n - 1 = (n - 2) + 1)) j).val = s.val := by
      rw [← skipInternalEmb_val hn s j, hx]; rfl
    exact Fin.succAbove_ne (s.cast (by omega : n - 1 = (n - 2) + 1)) j (Fin.ext hv)

private theorem skipVertexEmb_surj_compl {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1))
    (w : Fin (n + 1) ⊕ Fin (n + 1 - 2))
    (hwt : w ≠ Sum.inl (Fin.last n))
    (hws : w ≠ Sum.inr (s.cast (by omega : n - 1 = n + 1 - 2))) :
    ∃ x : Fin n ⊕ Fin (n - 2), skipVertexEmb hn s x = w := by
  rcases w with i | j
  · have hi : i ≠ Fin.last n := fun h ↦ hwt (by rw [h])
    exact ⟨Sum.inl (i.castPred hi), by simp [skipVertexEmb]⟩
  · have hj : j.cast (by omega : n + 1 - 2 = (n - 2) + 1) ≠
        s.cast (by omega : n - 1 = (n - 2) + 1) := by
      intro h
      apply hws
      congr 1
      apply Fin.ext
      simpa using congrArg Fin.val h
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
    refine ⟨Sum.inr j', ?_⟩
    simp only [skipVertexEmb, Function.Embedding.coeFn_mk, Sum.map_inr, Sum.inr.injEq]
    apply Fin.ext
    rw [skipInternalEmb_val]
    exact congrArg Fin.val hj'

/-- Concrete subdivision graph: insert internal vertex `s` on edge `e` of `H'` and attach the
new leaf `Fin.last n` to `s`. Defined directly on `e : Sym2 _` without choosing endpoint order. -/
private def subdivideGraph {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 1))
    (H' : FullSteinerTopology n) (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    SimpleGraph (Fin (n + 1) ⊕ Fin (n + 1 - 2)) where
  Adj a b :=
    let ι := skipVertexEmb hn s
    let t : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inl (Fin.last n)
    let s₀ : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inr (s.cast (by omega : n - 1 = n + 1 - 2))
    (∃ x y, ι x = a ∧ ι y = b ∧ H'.graph.Adj x y ∧ s(x, y) ≠ e) ∨
    (a = t ∧ b = s₀) ∨ (a = s₀ ∧ b = t) ∨
    (a = s₀ ∧ ∃ x, x ∈ e ∧ ι x = b) ∨
    (b = s₀ ∧ ∃ x, x ∈ e ∧ ι x = a)
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨x, y, rfl, rfl, hxy, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨x, y, rfl, hy, hxy, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, x, _, hx⟩ | ⟨rfl, x, _, hx⟩
    · exact H'.graph.loopless.irrefl x (by rwa [(skipVertexEmb hn s).injective hy] at hxy)
    · simp at h
    · simp at h
    · exact skipVertexEmb_ne_internal hn s x hx
    · exact skipVertexEmb_ne_internal hn s x hx⟩

private theorem exists_endpoints_of_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ u v : V, e = s(u, v) ∧ G.Adj u v := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl, he⟩

/-- Concrete leaf-insertion map sending `(s, H', e)` to a `FullSteinerTopology (n + 1)`. -/
private def insertLastTerminal {n : ℕ} (hn : 3 ≤ n)
    (data : Fin (n - 1) × (Σ H' : FullSteinerTopology n, {e // e ∈ H'.edgeFinset})) :
    FullSteinerTopology (n + 1) :=
  let s := data.1
  let H' := data.2.1
  let e := data.2.2.1
  let he_mem := data.2.2.2
  let ι := skipVertexEmb hn s
  let t : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inl (Fin.last n)
  let s₀ : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inr (s.cast (by omega : n - 1 = n + 1 - 2))
  let G := subdivideGraph hn s H' e
  have he_set : e ∈ H'.graph.edgeSet := (FullSteinerTopology.mem_edgeFinset H' e).mp he_mem
  have hex_uv : ∃ u v : Fin n ⊕ Fin (n - 2), e = s(u, v) ∧ H'.graph.Adj u v :=
    exists_endpoints_of_mem_edgeSet he_set
  have hisTree : G.IsTree := by
    classical
    obtain ⟨u₀, v₀, huv_eq, huv_adj⟩ := hex_uv
    have hmem_e : ∀ x, x ∈ e ↔ x = u₀ ∨ x = v₀ := fun x ↦ by rw [huv_eq, Sym2.mem_iff]
    have hconn : G.Connected := by
      have : Nonempty (Fin (n + 1) ⊕ Fin (n + 1 - 2)) := ⟨t⟩
      have hreach_ι : ∀ x y : Fin n ⊕ Fin (n - 2), G.Reachable (ι x) (ι y) := by
        intro x y
        obtain ⟨p⟩ := H'.isTree.connected x y
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : G.Reachable (ι a) (ι b) := by
            by_cases hse : s(a, b) = e
            · have hae : a ∈ e := by rw [← hse]; simp
              have hbe : b ∈ e := by rw [← hse]; simp
              have h1 : G.Adj (ι a) s₀ := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a, hae, rfl⟩)))
              have h2 : G.Adj s₀ (ι b) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, b, hbe, rfl⟩)))
              exact h1.reachable.trans h2.reachable
            · have h1 : G.Adj (ι a) (ι b) := Or.inl ⟨a, b, rfl, rfl, hab, hse⟩
              exact h1.reachable
          exact hstep.trans ih
      have hreach_u₀ : ∀ w, G.Reachable w (ι u₀) := by
        intro w
        have hu₀_e : u₀ ∈ e := (hmem_e u₀).mpr (Or.inl rfl)
        have hs_u₀ : G.Adj s₀ (ι u₀) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u₀, hu₀_e, rfl⟩)))
        by_cases hwt : w = t
        · subst hwt
          have hts : G.Adj t s₀ := Or.inr (Or.inl ⟨rfl, rfl⟩)
          exact hts.reachable.trans hs_u₀.reachable
        · by_cases hws : w = s₀
          · subst hws; exact hs_u₀.reachable
          · obtain ⟨x, rfl⟩ := skipVertexEmb_surj_compl hn s w hwt hws
            exact hreach_ι x u₀
      exact ⟨fun a b ↦ (hreach_u₀ a).trans (hreach_u₀ b).symm⟩
    have hedge_le : G.edgeSet.ncard + 1 ≤ Nat.card (Fin (n + 1) ⊕ Fin (n + 1 - 2)) := by
      let mapE := Sym2.map ι
      have hsub : G.edgeSet ⊆ (mapE '' (H'.graph.edgeSet \ {e})) ∪
          {s(t, s₀), s(s₀, ι u₀), s(s₀, ι v₀)} := by
        intro ed hed
        induction ed using Sym2.ind with
        | _ a b =>
          rcases hed with ⟨x, y, rfl, rfl, hxy, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, x, hxe, rfl⟩ | ⟨rfl, x, hxe, rfl⟩
          · exact Or.inl ⟨s(x, y), ⟨hxy, hne⟩, rfl⟩
          · exact Or.inr (Set.mem_insert _ _)
          · exact Or.inr (by rw [Sym2.eq_swap]; exact Set.mem_insert _ _)
          · rcases (hmem_e x).mp hxe with rfl | rfl
            · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
          · rcases (hmem_e x).mp hxe with rfl | rfl
            · exact Or.inr (by simp [s₀, ι])
            · exact Or.inr (by simp [s₀, ι])
      have h1 : (mapE '' (H'.graph.edgeSet \ {e})).ncard = H'.graph.edgeSet.ncard - 1 := by
        rw [Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective),
          Set.ncard_sdiff_singleton_of_mem he_set]
      have h2 : ({s(t, s₀), s(s₀, ι u₀), s(s₀, ι v₀)} :
          Set (Sym2 (Fin (n + 1) ⊕ Fin (n + 1 - 2)))).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_pair_le_two _ _) 1)
      have hG_le : G.edgeSet.ncard ≤ (H'.graph.edgeSet.ncard - 1) + 3 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (by rw [h1]; omega))
      have hH'_card := H'.card_edgeSet (by omega)
      rw [Nat.card_eq_fintype_card, FullSteinerTopology.card_vertices (by omega)]
      omega
    exact isTree_of_connected_ncard_edgeSet_le hconn hedge_le
  have hdeg_ι : ∀ x : Fin n ⊕ Fin (n - 2),
      (G.neighborSet (ι x)).ncard = (H'.graph.neighborSet x).ncard := by
    classical
    obtain ⟨u₀, v₀, huv_eq, huv_adj⟩ := hex_uv
    have hmem_e : ∀ x, x ∈ e ↔ x = u₀ ∨ x = v₀ := fun x ↦ by rw [huv_eq, Sym2.mem_iff]
    intro x
    by_cases hxe : x ∈ e
    · rcases (hmem_e x).mp hxe with hx_eq | hx_eq
      · rw [hx_eq]
        have hmap : ι '' (H'.graph.neighborSet u₀ \ {v₀}) = G.neighborSet (ι u₀) \ {s₀} := by
          ext z
          constructor
          · rintro ⟨y, ⟨hyH, hyv⟩, rfl⟩
            refine ⟨Or.inl ⟨u₀, y, rfl, rfl, hyH, ?_⟩, skipVertexEmb_ne_internal hn s y⟩
            intro hse; rw [huv_eq, Sym2.eq_iff] at hse
            rcases hse with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact hyv rfl
            · exact huv_adj.ne h1
          · rintro ⟨hzG, hzs⟩
            rcases hzG with ⟨a, b, ha, rfl, hab, hne⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨rfl, _⟩
            · have hau := ι.injective ha; subst hau
              refine ⟨b, ⟨hab, ?_⟩, rfl⟩
              rintro rfl; exact hne huv_eq.symm
            · exact False.elim (skipVertexEmb_ne_last hn s u₀ h)
            · exact False.elim (skipVertexEmb_ne_internal hn s u₀ h)
            · exact False.elim (skipVertexEmb_ne_internal hn s u₀ h)
            · exact False.elim (hzs rfl)
        have h1 : (H'.graph.neighborSet u₀ \ {v₀}).ncard + 1 = (H'.graph.neighborSet u₀).ncard :=
          Set.ncard_sdiff_singleton_add_one huv_adj (Set.toFinite _)
        have h2 : (G.neighborSet (ι u₀) \ {s₀}).ncard + 1 = (G.neighborSet (ι u₀)).ncard :=
          Set.ncard_sdiff_singleton_add_one
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u₀, (hmem_e u₀).mpr (Or.inl rfl), rfl⟩))) :
              s₀ ∈ G.neighborSet (ι u₀)) (Set.toFinite _)
        have h3 : (H'.graph.neighborSet u₀ \ {v₀}).ncard = (G.neighborSet (ι u₀) \ {s₀}).ncard := by
          rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
        omega
      · rw [hx_eq]
        have hmap : ι '' (H'.graph.neighborSet v₀ \ {u₀}) = G.neighborSet (ι v₀) \ {s₀} := by
          ext z
          constructor
          · rintro ⟨y, ⟨hyH, hyu⟩, rfl⟩
            refine ⟨Or.inl ⟨v₀, y, rfl, rfl, hyH, ?_⟩, skipVertexEmb_ne_internal hn s y⟩
            intro hse; rw [huv_eq, Sym2.eq_iff] at hse
            rcases hse with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact huv_adj.ne h1.symm
            · exact hyu rfl
          · rintro ⟨hzG, hzs⟩
            rcases hzG with ⟨a, b, ha, rfl, hab, hne⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨rfl, _⟩
            · have hav := ι.injective ha; subst hav
              refine ⟨b, ⟨hab, ?_⟩, rfl⟩
              rintro rfl; exact hne (by rw [Sym2.eq_swap, huv_eq])
            · exact False.elim (skipVertexEmb_ne_last hn s v₀ h)
            · exact False.elim (skipVertexEmb_ne_internal hn s v₀ h)
            · exact False.elim (skipVertexEmb_ne_internal hn s v₀ h)
            · exact False.elim (hzs rfl)
        have h1 : (H'.graph.neighborSet v₀ \ {u₀}).ncard + 1 = (H'.graph.neighborSet v₀).ncard :=
          Set.ncard_sdiff_singleton_add_one huv_adj.symm (Set.toFinite _)
        have h2 : (G.neighborSet (ι v₀) \ {s₀}).ncard + 1 = (G.neighborSet (ι v₀)).ncard :=
          Set.ncard_sdiff_singleton_add_one
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, v₀, (hmem_e v₀).mpr (Or.inr rfl), rfl⟩))) :
              s₀ ∈ G.neighborSet (ι v₀)) (Set.toFinite _)
        have h3 : (H'.graph.neighborSet v₀ \ {u₀}).ncard = (G.neighborSet (ι v₀) \ {s₀}).ncard := by
          rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
        omega
    · have hmap : ι '' (H'.graph.neighborSet x) = G.neighborSet (ι x) := by
        ext z
        constructor
        · rintro ⟨y, hyH, rfl⟩
          refine Or.inl ⟨x, y, rfl, rfl, hyH, ?_⟩
          intro hse; exact hxe (by rw [← hse]; simp)
        · intro hzG
          rcases hzG with ⟨a, b, ha, rfl, hab, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨_, a, hae, ha⟩
          · exact ⟨b, by rwa [← ι.injective ha], rfl⟩
          · exact False.elim (skipVertexEmb_ne_last hn s x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s x h)
          · exact False.elim (hxe (by rwa [← ι.injective ha]))
      rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
  { graph := G
    isTree := hisTree
    terminal_deg := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi
        have h : G.neighborSet t = {s₀} := by
          ext w
          constructor
          · intro hw
            rcases hw with ⟨x, _, hx, _, _, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, x, _, hx⟩
            · exact False.elim (skipVertexEmb_ne_last hn s x hx)
            · rfl
            · simp [t] at h
            · simp [t] at h
            · exact False.elim (skipVertexEmb_ne_last hn s x hx)
          · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        change (G.neighborSet t).ncard = 1
        rw [h, Set.ncard_singleton]
      · have heq : Sum.inl i = ι (Sum.inl (i.castPred hi)) := by simp [ι, skipVertexEmb]
        rw [heq, hdeg_ι]
        exact H'.terminal_deg (i.castPred hi)
    internal_deg := by
      intro j
      by_cases hj : j = s.cast (by omega : n - 1 = n + 1 - 2)
      · subst hj
        obtain ⟨u₀, v₀, huv_eq, huv_adj⟩ := hex_uv
        have hmem_e : ∀ x, x ∈ e ↔ x = u₀ ∨ x = v₀ := fun x ↦ by rw [huv_eq, Sym2.mem_iff]
        have h : G.neighborSet s₀ = {t, ι u₀, ι v₀} := by
          ext w
          constructor
          · intro hw
            rcases hw with ⟨x, _, hx, _, _, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ |
              ⟨_, x, hxe, rfl⟩ | ⟨_, x, _, hx⟩
            · exact False.elim (skipVertexEmb_ne_internal hn s x hx)
            · simp [s₀] at h
            · exact Set.mem_insert _ _
            · rcases (hmem_e x).mp hxe with rfl | rfl
              · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
              · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
            · exact False.elim (skipVertexEmb_ne_internal hn s x hx)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u₀, (hmem_e u₀).mpr (Or.inl rfl), rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v₀, (hmem_e v₀).mpr (Or.inr rfl), rfl⟩)))
        change (G.neighborSet s₀).ncard = 3
        rw [h, Set.ncard_insert_of_notMem (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨(skipVertexEmb_ne_last hn s u₀).symm, (skipVertexEmb_ne_last hn s v₀).symm⟩),
          Set.ncard_insert_of_notMem (by
            simp only [Set.mem_singleton_iff]
            exact fun h ↦ huv_adj.ne (ι.injective h)),
          Set.ncard_singleton]
      · obtain ⟨x, hx⟩ := skipVertexEmb_surj_compl hn s (Sum.inr j) (by simp)
            (fun h ↦ hj (Sum.inr.inj h))
        rcases x with i | j'
        · simp [skipVertexEmb] at hx
        · rw [← hx, hdeg_ι]
          exact H'.internal_deg j' }

/-- Every `H : FullSteinerTopology (n + 1)` (`n ≥ 3`) is in the image of `insertLastTerminal`. -/
private theorem insertLastTerminal_surjective {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (insertLastTerminal hn) := by
  classical
  intro H
  have hn1 : 3 ≤ n + 1 := by omega
  let t : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inl (Fin.last n)
  let s_raw : Fin (n + 1 - 2) := (H.existsUnique_internal_neighbor hn1 (Fin.last n)).choose
  have hs_adj : H.graph.Adj t (Sum.inr s_raw) :=
    (H.existsUnique_internal_neighbor hn1 (Fin.last n)).choose_spec.1
  let s : Fin (n - 1) := s_raw.cast (by omega : n + 1 - 2 = n - 1)
  let ι := skipVertexEmb hn s
  have hs_cast : s.cast (by omega : n - 1 = n + 1 - 2) = s_raw := Fin.ext rfl
  let s₀ : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inr (s.cast (by omega : n - 1 = n + 1 - 2))
  have hs₀_eq : s₀ = Sum.inr s_raw := congrArg Sum.inr hs_cast
  have hs₀_adj : H.graph.Adj t s₀ := by rwa [hs₀_eq]
  have ht_neigh : H.graph.neighborSet t = {s₀} := by
    have hdeg_t : (H.graph.neighborSet t).ncard = 1 := H.terminal_deg (Fin.last n)
    refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [hdeg_t, Set.ncard_singleton])
      (Set.toFinite _)).symm
    exact Set.singleton_subset_iff.mpr hs₀_adj
  have hother_card : (H.graph.neighborSet s₀ \ {t}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem hs₀_adj.symm, hs₀_eq, H.internal_deg s_raw]
  obtain ⟨w₁, w₂, hw_ne, hpair⟩ := Set.ncard_eq_two.mp hother_card
  have hw₁_mem : w₁ ∈ H.graph.neighborSet s₀ \ {t} := by rw [hpair]; simp
  have hw₂_mem : w₂ ∈ H.graph.neighborSet s₀ \ {t} := by rw [hpair]; simp
  obtain ⟨x₁, hx₁⟩ := skipVertexEmb_surj_compl hn s w₁ hw₁_mem.2 hw₁_mem.1.ne'
  obtain ⟨x₂, hx₂⟩ := skipVertexEmb_surj_compl hn s w₂ hw₂_mem.2 hw₂_mem.1.ne'
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hw_ne (by rw [← hx₁, ← hx₂, h])
  have hnot_adj_12 : ¬ H.graph.Adj w₁ w₂ := by
    intro hadj
    exact H.isTree.isAcyclic.cliqueFree_three {s₀, w₁, w₂} ⟨by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact hw₁_mem.1
      · exact hw₂_mem.1
      · exact hw₁_mem.1.symm
      · exact False.elim (hab rfl)
      · exact hadj
      · exact hw₂_mem.1.symm
      · exact hadj.symm
      · exact False.elim (hab rfl), by
      rw [Finset.card_insert_of_notMem (by simp [hw₁_mem.1.ne, hw₂_mem.1.ne]),
        Finset.card_insert_of_notMem (by simp [hw_ne]), Finset.card_singleton]⟩
  let G' : SimpleGraph (Fin n ⊕ Fin (n - 2)) :=
    { Adj a b := H.graph.Adj (ι a) (ι b) ∨ (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)
      symm := ⟨fun a b h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact H.graph.loopless.irrefl _ h
        · exact hx_ne h
        · exact hx_ne h.symm⟩ }
  have hconn' : G'.Connected := by
    have : Nonempty (Fin n ⊕ Fin (n - 2)) := ⟨Sum.inl ⟨0, by omega⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := H.isTree.connected (ι a) (ι b)
    suffices ∀ m : ℕ, ∀ {u v : Fin n ⊕ Fin (n - 2)} (r : H.graph.Walk (ι u) (ι v)),
        r.length ≤ m → r.IsPath → G'.Reachable u v from
      this p.bypass.length p.bypass le_rfl (SimpleGraph.Walk.bypass_isPath p)
    intro m
    induction m with
    | zero =>
      intro u v r hlen _
      have heq : ι u = ι v := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [ι.injective heq]
    | succ m ih =>
      intro u v r hlen hr
      generalize ha : ι u = a at r hlen hr
      generalize hb : ι v = b at r hlen hr
      cases r with
      | nil =>
        rw [ι.injective (ha.trans hb.symm)]
      | @cons _ mid _ h1 rest =>
        subst ha
        have hmid_ne_t : mid ≠ t := by
          intro hmt; subst hmt
          have : ι u ∈ H.graph.neighborSet t := h1.symm
          rw [ht_neigh] at this
          exact skipVertexEmb_ne_internal hn s u this
        by_cases hmid_s : mid = s₀
        · subst hmid_s
          cases rest with
          | nil => exact False.elim (skipVertexEmb_ne_internal hn s v hb)
          | @cons _ mid2 _ h2 rest2 =>
            have hmid2_ne_t : mid2 ≠ t := by
              intro hmt; subst hmt
              cases rest2 with
              | nil => exact skipVertexEmb_ne_last hn s v hb
              | @cons _ mid3 _ h3 _ =>
                have : mid3 ∈ H.graph.neighborSet t := h3
                rw [ht_neigh] at this
                have hnd := hr.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.2.1 (Or.inr (by
                  rw [← this]; exact SimpleGraph.Walk.start_mem_support _))
            obtain ⟨u2, hu2⟩ := skipVertexEmb_surj_compl hn s mid2 hmid2_ne_t h2.ne'
            have hu_mem : ι u ∈ H.graph.neighborSet s₀ \ {t} :=
              ⟨h1.symm, skipVertexEmb_ne_last hn s u⟩
            have hu2_mem : ι u2 ∈ H.graph.neighborSet s₀ \ {t} :=
              ⟨by rw [hu2]; exact h2, skipVertexEmb_ne_last hn s u2⟩
            rw [hpair] at hu_mem hu2_mem
            have hu_ne_u2 : u ≠ u2 := by
              intro heq
              have hnd := hr.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr (by
                rw [heq, hu2]; exact SimpleGraph.Walk.start_mem_support rest2))
            have hadj_G' : G'.Adj u u2 := by
              rcases hu_mem with h1' | h1' <;> rcases hu2_mem with h2' | h2'
              · exact False.elim (hu_ne_u2 (ι.injective (h1'.trans h2'.symm)))
              · exact Or.inr (Or.inl ⟨ι.injective (h1'.trans hx₁.symm),
                  ι.injective (h2'.trans hx₂.symm)⟩)
              · exact Or.inr (Or.inr ⟨ι.injective (h1'.trans hx₂.symm),
                  ι.injective (h2'.trans hx₁.symm)⟩)
              · exact False.elim (hu_ne_u2 (ι.injective (h1'.trans h2'.symm)))
            have hrest2_path : (rest2.copy hu2.symm hb.symm).IsPath := by
              rw [SimpleGraph.Walk.isPath_copy]; exact hr.of_cons.of_cons
            have hlen2 : (rest2.copy hu2.symm hb.symm).length ≤ m := by
              simp only [SimpleGraph.Walk.length_copy]
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            exact hadj_G'.reachable.trans (ih (rest2.copy hu2.symm hb.symm) hlen2 hrest2_path)
        · obtain ⟨u1, hu1⟩ := skipVertexEmb_surj_compl hn s mid hmid_ne_t hmid_s
          have hadj_G' : G'.Adj u u1 := Or.inl (by rw [hu1]; exact h1)
          have hrest_path : (rest.copy hu1.symm hb.symm).IsPath := by
            rw [SimpleGraph.Walk.isPath_copy]; exact hr.of_cons
          have hlen1 : (rest.copy hu1.symm hb.symm).length ≤ m := by
            simp only [SimpleGraph.Walk.length_copy]
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          exact hadj_G'.reachable.trans (ih (rest.copy hu1.symm hb.symm) hlen1 hrest_path)
  have hedge_le : G'.edgeSet.ncard + 1 ≤ Nat.card (Fin n ⊕ Fin (n - 2)) := by
    let mapE := Sym2.map ι
    let E_keep := G'.edgeSet \ {s(x₁, x₂)}
    have hE_sub : mapE '' E_keep ⊆ H.graph.edgeSet \ {s(t, s₀), s(s₀, w₁), s(s₀, w₂)} := by
      rintro e ⟨e', ⟨he'G, he'ne⟩, rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hadjH : H.graph.Adj (ι a) (ι b) := by
          rcases he'G with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (he'ne rfl)
          · exact False.elim (he'ne Sym2.eq_swap)
        refine ⟨hadjH, ?_⟩
        have hs0_not : s₀ ∉ s(ι a, ι b) := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨(skipVertexEmb_ne_internal hn s a).symm, (skipVertexEmb_ne_internal hn s b).symm⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun heq ↦ hs0_not (by change s₀ ∈ mapE s(a, b); rw [heq]; simp),
          fun heq ↦ hs0_not (by change s₀ ∈ mapE s(a, b); rw [heq]; simp),
          fun heq ↦ hs0_not (by change s₀ ∈ mapE s(a, b); rw [heq]; simp)⟩
    have h3_sub : ({s(t, s₀), s(s₀, w₁), s(s₀, w₂)} :
        Set (Sym2 (Fin (n + 1) ⊕ Fin (n + 1 - 2)))) ⊆ H.graph.edgeSet := by
      rintro e (rfl | rfl | rfl)
      · exact hs₀_adj
      · exact hw₁_mem.1
      · exact hw₂_mem.1
    have h3_card : ({s(t, s₀), s(s₀, w₁), s(s₀, w₂)} :
        Set (Sym2 (Fin (n + 1) ⊕ Fin (n + 1 - 2)))).ncard = 3 := by
      have h12 : s(t, s₀) ≠ s(s₀, w₁) := fun h ↦ by
        have hm : t ∈ s(s₀, w₁) := by rw [← h]; simp
        rw [Sym2.mem_iff] at hm; rcases hm with h' | h'
        · exact hs₀_adj.ne h'
        · exact hw₁_mem.2 h'.symm
      have h13 : s(t, s₀) ≠ s(s₀, w₂) := fun h ↦ by
        have hm : t ∈ s(s₀, w₂) := by rw [← h]; simp
        rw [Sym2.mem_iff] at hm; rcases hm with h' | h'
        · exact hs₀_adj.ne h'
        · exact hw₂_mem.2 h'.symm
      have h23 : s(s₀, w₁) ≠ s(s₀, w₂) := fun h ↦ by
        have hm : w₁ ∈ s(s₀, w₂) := by rw [← h]; simp
        rw [Sym2.mem_iff] at hm; rcases hm with h' | h'
        · exact hw₁_mem.1.ne' h'
        · exact hw_ne h'
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
        Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
    have hkeep_card : E_keep.ncard ≤ H.graph.edgeSet.ncard - 3 := by
      calc E_keep.ncard
          = (mapE '' E_keep).ncard :=
            (Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective)).symm
        _ ≤ (H.graph.edgeSet \ {s(t, s₀), s(s₀, w₁), s(s₀, w₂)}).ncard :=
          Set.ncard_le_ncard hE_sub (Set.toFinite _)
        _ = H.graph.edgeSet.ncard - 3 := by
          rw [Set.ncard_sdiff h3_sub (Set.toFinite _), h3_card]
    have hx_edge : s(x₁, x₂) ∈ G'.edgeSet := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hG'_card : E_keep.ncard + 1 = G'.edgeSet.ncard :=
      Set.ncard_sdiff_singleton_add_one hx_edge (Set.toFinite _)
    have hH_card := H.card_edgeSet (by omega)
    rw [Nat.card_eq_fintype_card, FullSteinerTopology.card_vertices (by omega)]
    omega
  have hisTree' : G'.IsTree := isTree_of_connected_ncard_edgeSet_le hconn' hedge_le
  have hdeg_eq : ∀ x : Fin n ⊕ Fin (n - 2),
      (G'.neighborSet x).ncard = (H.graph.neighborSet (ι x)).ncard := by
    intro x
    by_cases hx1 : x = x₁
    · rw [hx1]
      have hmap : ι '' (G'.neighborSet x₁ \ {x₂}) = H.graph.neighborSet w₁ \ {s₀} := by
        ext z
        constructor
        · rintro ⟨y, ⟨hyG, hyne⟩, rfl⟩
          have hadjH : H.graph.Adj w₁ (ι y) := by
            rcases hyG with h | ⟨_, rfl⟩ | ⟨h, _⟩
            · rwa [hx₁] at h
            · exact False.elim (hyne rfl)
            · exact False.elim (hx_ne h)
          exact ⟨hadjH, skipVertexEmb_ne_internal hn s y⟩
        · rintro ⟨hzH, hzne⟩
          have hzt : z ≠ t := fun h ↦ by
            subst h; have : w₁ ∈ H.graph.neighborSet t := hzH.symm
            rw [ht_neigh] at this; exact hw₁_mem.1.ne' this
          obtain ⟨y, hy⟩ := skipVertexEmb_surj_compl hn s z hzt hzne
          refine ⟨y, ⟨Or.inl (by rw [hx₁, hy]; exact hzH), ?_⟩, hy⟩
          rintro rfl; rw [hx₂] at hy; subst hy; exact hnot_adj_12 hzH
      have hx12 : x₂ ∈ G'.neighborSet x₁ := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have h1 := Set.ncard_sdiff_singleton_add_one hx12 (Set.toFinite _)
      have hs₀_w₁ : s₀ ∈ H.graph.neighborSet w₁ := hw₁_mem.1.symm
      have h2 := Set.ncard_sdiff_singleton_add_one hs₀_w₁ (Set.toFinite _)
      have h3 : (G'.neighborSet x₁ \ {x₂}).ncard = (H.graph.neighborSet w₁ \ {s₀}).ncard := by
        rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
      rw [hx₁]; omega
    · by_cases hx2 : x = x₂
      · rw [hx2]
        have hmap : ι '' (G'.neighborSet x₂ \ {x₁}) = H.graph.neighborSet w₂ \ {s₀} := by
          ext z
          constructor
          · rintro ⟨y, ⟨hyG, hyne⟩, rfl⟩
            have hadjH : H.graph.Adj w₂ (ι y) := by
              rcases hyG with h | ⟨h, _⟩ | ⟨_, rfl⟩
              · rwa [hx₂] at h
              · exact False.elim (hx_ne h.symm)
              · exact False.elim (hyne rfl)
            exact ⟨hadjH, skipVertexEmb_ne_internal hn s y⟩
          · rintro ⟨hzH, hzne⟩
            have hzt : z ≠ t := fun h ↦ by
              subst h; have : w₂ ∈ H.graph.neighborSet t := hzH.symm
              rw [ht_neigh] at this; exact hw₂_mem.1.ne' this
            obtain ⟨y, hy⟩ := skipVertexEmb_surj_compl hn s z hzt hzne
            refine ⟨y, ⟨Or.inl (by rw [hx₂, hy]; exact hzH), ?_⟩, hy⟩
            rintro rfl; rw [hx₁] at hy; subst hy; exact hnot_adj_12 hzH.symm
        have hx21 : x₁ ∈ G'.neighborSet x₂ := Or.inr (Or.inr ⟨rfl, rfl⟩)
        have h1 := Set.ncard_sdiff_singleton_add_one hx21 (Set.toFinite _)
        have hs₀_w₂ : s₀ ∈ H.graph.neighborSet w₂ := hw₂_mem.1.symm
        have h2 := Set.ncard_sdiff_singleton_add_one hs₀_w₂ (Set.toFinite _)
        have h3 : (G'.neighborSet x₂ \ {x₁}).ncard = (H.graph.neighborSet w₂ \ {s₀}).ncard := by
          rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
        rw [hx₂]; omega
      · have hmap : ι '' (G'.neighborSet x) = H.graph.neighborSet (ι x) := by
          ext z
          constructor
          · rintro ⟨y, hyG, rfl⟩
            rcases hyG with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact False.elim (hx1 h)
            · exact False.elim (hx2 h)
          · intro hzH
            have hzs : z ≠ s₀ := fun h ↦ by
              subst h
              have hm : ι x ∈ H.graph.neighborSet s₀ \ {t} :=
                ⟨hzH.symm, skipVertexEmb_ne_last hn s x⟩
              rw [hpair] at hm
              rcases hm with h1' | h2'
              · exact hx1 (ι.injective (h1'.trans hx₁.symm))
              · exact hx2 (ι.injective (h2'.trans hx₂.symm))
            have hzt : z ≠ t := fun h ↦ by
              subst h; have : ι x ∈ H.graph.neighborSet t := hzH.symm
              rw [ht_neigh] at this; exact skipVertexEmb_ne_internal hn s x this
            obtain ⟨y, hy⟩ := skipVertexEmb_surj_compl hn s z hzt hzs
            exact ⟨y, Or.inl (by rw [hy]; exact hzH), hy⟩
        rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
  let H' : FullSteinerTopology n :=
    { graph := G'
      isTree := hisTree'
      terminal_deg := fun i ↦ by rw [hdeg_eq (Sum.inl i)]; exact H.terminal_deg i.castSucc
      internal_deg := fun j ↦ by
        rw [hdeg_eq (Sum.inr j)]
        exact H.internal_deg (skipInternalEmb hn s j) }
  have he_mem : s(x₁, x₂) ∈ H'.edgeFinset := by
    rw [FullSteinerTopology.mem_edgeFinset]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨(s, ⟨H', ⟨s(x₁, x₂), he_mem⟩⟩), ?_⟩
  ext a b
  change (subdivideGraph hn s H' s(x₁, x₂)).Adj a b ↔ H.graph.Adj a b
  simp only [subdivideGraph]
  constructor
  · rintro (⟨x, y, rfl, rfl, hxy, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, x, hxe, rfl⟩ | ⟨rfl, x, hxe, rfl⟩)
    · rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact False.elim (hne rfl)
      · exact False.elim (hne Sym2.eq_swap)
    · exact hs₀_adj
    · exact hs₀_adj.symm
    · rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · rw [hx₁]; exact hw₁_mem.1
      · rw [hx₂]; exact hw₂_mem.1
    · rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · rw [hx₁]; exact hw₁_mem.1.symm
      · rw [hx₂]; exact hw₂_mem.1.symm
  · intro hab
    by_cases hat : a = t
    · subst hat
      have hb : b ∈ H.graph.neighborSet t := hab
      rw [ht_neigh] at hb; subst hb
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hbt : b = t
      · subst hbt
        have ha : a ∈ H.graph.neighborSet t := hab.symm
        rw [ht_neigh] at ha; subst ha
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · by_cases has : a = s₀
        · subst has
          have hb : b ∈ H.graph.neighborSet s₀ \ {t} := ⟨hab, hbt⟩
          rw [hpair] at hb
          rcases hb with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, x₁, by simp, hx₁⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, x₂, by simp, hx₂⟩)))
        · by_cases hbs : b = s₀
          · subst hbs
            have ha : a ∈ H.graph.neighborSet s₀ \ {t} := ⟨hab.symm, hat⟩
            rw [hpair] at ha
            rcases ha with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, x₁, by simp, hx₁⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, x₂, by simp, hx₂⟩)))
          · obtain ⟨x, rfl⟩ := skipVertexEmb_surj_compl hn s a hat has
            obtain ⟨y, rfl⟩ := skipVertexEmb_surj_compl hn s b hbt hbs
            refine Or.inl ⟨x, y, rfl, rfl, Or.inl hab, ?_⟩
            intro hse
            rw [Sym2.eq_iff] at hse
            rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at hab
              exact hnot_adj_12 (by rwa [← hx₁, ← hx₂])
            · rw [h1, h2] at hab
              exact hnot_adj_12 (by rw [← hx₁, ← hx₂]; exact hab.symm)

/-- `insertLastTerminal` is injective. -/
private theorem insertLastTerminal_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (insertLastTerminal hn) := by
  rintro ⟨s₁, ⟨H₁, ⟨e₁, he₁⟩⟩⟩ ⟨s₂, ⟨H₂, ⟨e₂, he₂⟩⟩⟩ heq
  have hadj : ∀ a b, (subdivideGraph hn s₁ H₁ e₁).Adj a b ↔
      (subdivideGraph hn s₂ H₂ e₂).Adj a b := fun a b ↦ by
    have h := congrArg (fun H : FullSteinerTopology (n + 1) ↦ H.graph.Adj a b) heq
    simpa [insertLastTerminal] using h
  have hs_eq : s₁ = s₂ := by
    let t : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inl (Fin.last n)
    have h1 : (subdivideGraph hn s₁ H₁ e₁).Adj t (Sum.inr (s₁.cast (by omega))) :=
      Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h2 := (hadj _ _).mp h1
    rcases h2 with ⟨x, _, hx, _, _, _⟩ | ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, x, _, hx⟩
    · exact False.elim (skipVertexEmb_ne_last hn s₂ x hx)
    · exact Fin.ext (congrArg Fin.val (Sum.inr.inj hs))
    · simp [t] at h
    · simp [t] at h
    · exact False.elim (skipVertexEmb_ne_last hn s₂ x hx)
  subst hs_eq
  let ι := skipVertexEmb hn s₁
  let s₀ : Fin (n + 1) ⊕ Fin (n + 1 - 2) := Sum.inr (s₁.cast (by omega : n - 1 = n + 1 - 2))
  have hmem_e_eq : ∀ x, x ∈ e₁ ↔ x ∈ e₂ := by
    intro x
    have h1 : (subdivideGraph hn s₁ H₁ e₁).Adj s₀ (ι x) ↔ x ∈ e₁ := by
      constructor
      · rintro (⟨a, _, ha, _, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, y, hye, hy⟩ | ⟨h, _⟩)
        · exact False.elim (skipVertexEmb_ne_internal hn s₁ a ha)
        · simp [s₀] at h
        · exact False.elim (skipVertexEmb_ne_last hn s₁ x h)
        · rwa [← ι.injective hy]
        · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
      · intro hxe; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, x, hxe, rfl⟩)))
    have h2 : (subdivideGraph hn s₁ H₂ e₂).Adj s₀ (ι x) ↔ x ∈ e₂ := by
      constructor
      · rintro (⟨a, _, ha, _, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, y, hye, hy⟩ | ⟨h, _⟩)
        · exact False.elim (skipVertexEmb_ne_internal hn s₁ a ha)
        · simp [s₀] at h
        · exact False.elim (skipVertexEmb_ne_last hn s₁ x h)
        · rwa [← ι.injective hy]
        · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
      · intro hxe; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, x, hxe, rfl⟩)))
    rw [← h1, hadj, h2]
  have he_eq : e₁ = e₂ := by
    have he1_set : e₁ ∈ H₁.graph.edgeSet := (FullSteinerTopology.mem_edgeFinset H₁ e₁).mp he₁
    obtain ⟨u₁, v₁, he1_eq, huv₁⟩ := exists_endpoints_of_mem_edgeSet he1_set
    have he2_set : e₂ ∈ H₂.graph.edgeSet := (FullSteinerTopology.mem_edgeFinset H₂ e₂).mp he₂
    obtain ⟨u₂, v₂, he2_eq, _⟩ := exists_endpoints_of_mem_edgeSet he2_set
    rw [he1_eq, he2_eq, Sym2.eq_iff]
    have hu1 : u₁ ∈ e₂ := (hmem_e_eq u₁).mp (by rw [he1_eq]; simp)
    have hv1 : v₁ ∈ e₂ := (hmem_e_eq v₁).mp (by rw [he1_eq]; simp)
    rw [he2_eq, Sym2.mem_iff] at hu1 hv1
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
    · exact False.elim (huv₁.ne rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (huv₁.ne rfl)
  have hH_eq : H₁ = H₂ := by
    ext x y
    by_cases hse : s(x, y) = e₁
    · have h1 : H₁.graph.Adj x y := by
        have hm : s(x, y) ∈ H₁.graph.edgeSet := by
          rw [hse]; exact (FullSteinerTopology.mem_edgeFinset H₁ e₁).mp he₁
        exact hm
      have h2 : H₂.graph.Adj x y := by
        have hm : s(x, y) ∈ H₂.graph.edgeSet := by
          rw [hse, he_eq]; exact (FullSteinerTopology.mem_edgeFinset H₂ e₂).mp he₂
        exact hm
      exact iff_of_true h1 h2
    · have h1 : (subdivideGraph hn s₁ H₁ e₁).Adj (ι x) (ι y) ↔ H₁.graph.Adj x y := by
        constructor
        · rintro (⟨a, b, ha, hb, hab, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rwa [← ι.injective ha, ← ι.injective hb]
          · exact False.elim (skipVertexEmb_ne_last hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ y h)
        · intro hxy; exact Or.inl ⟨x, y, rfl, rfl, hxy, hse⟩
      have h2 : (subdivideGraph hn s₁ H₂ e₂).Adj (ι x) (ι y) ↔ H₂.graph.Adj x y := by
        constructor
        · rintro (⟨a, b, ha, hb, hab, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rwa [← ι.injective ha, ← ι.injective hb]
          · exact False.elim (skipVertexEmb_ne_last hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ x h)
          · exact False.elim (skipVertexEmb_ne_internal hn s₁ y h)
        · intro hxy; exact Or.inl ⟨x, y, rfl, rfl, hxy, by rwa [← he_eq]⟩
      rw [← h1, hadj, h2]
  subst hH_eq
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext he_eq))

/-- Concrete cardinality recurrence for labeled-internal full Steiner topologies:
`|FullSteinerTopology (n + 1)| = (n - 1) * (2n - 3) * |FullSteinerTopology n|` for `n ≥ 3`. -/
theorem card_fullSteinerTopology_succ {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (FullSteinerTopology (n + 1)) =
      (n - 1) * (2 * n - 3) * Nat.card (FullSteinerTopology n) := by
  classical
  let _ : Fintype (FullSteinerTopology n) := Fintype.ofFinite _
  let _ : Fintype (FullSteinerTopology (n + 1)) := Fintype.ofFinite _
  let e : (Fin (n - 1) × (Σ H' : FullSteinerTopology n, {e // e ∈ H'.edgeFinset})) ≃
      FullSteinerTopology (n + 1) :=
    Equiv.ofBijective (insertLastTerminal hn)
      ⟨insertLastTerminal_injective hn, insertLastTerminal_surjective hn⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have hsum : ∑ H' : FullSteinerTopology n, Fintype.card {e // e ∈ H'.edgeFinset} =
      Fintype.card (FullSteinerTopology n) * (2 * n - 3) := by
    calc ∑ H' : FullSteinerTopology n, Fintype.card {e // e ∈ H'.edgeFinset}
        = ∑ H' : FullSteinerTopology n, (2 * n - 3) := by
          refine Finset.sum_congr rfl fun H' _ ↦ ?_
          rw [Fintype.card_coe, H'.card_edgeFinset (by omega)]
      _ = Fintype.card (FullSteinerTopology n) * (2 * n - 3) := by simp
  rw [hsum]
  ring

/-- Concrete cardinality `|FullSteinerTopology n| = (n - 2)! * (2n - 5)‼` for all `n ≥ 3`. -/
theorem card_fullSteinerTopology {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (FullSteinerTopology n) = (n - 2)! * (2 * n - 5)‼ := by
  induction n, hn using Nat.le_induction with
  | base =>
    classical
    let _ : Fintype (FullSteinerTopology 3) := Fintype.ofFinite _
    let _ : Unique (FullSteinerTopology 3) :=
      ⟨⟨fullSteinerTopologyThree⟩, eq_fullSteinerTopologyThree⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    simp
  | succ m hm ih =>
    rw [card_fullSteinerTopology_succ hm, ih]
    have h1 : m + 1 - 2 = (m - 2) + 1 := by omega
    have h2 : 2 * (m + 1) - 5 = (2 * m - 5) + 2 := by omega
    have h3 : (2 * m - 5) + 2 = 2 * m - 3 := by omega
    have h4 : (m - 2) + 1 = m - 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.doubleFactorial_add_two, h3, h4]
    ring

private theorem isTree_comap_equiv {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.IsTree) (e : W ≃ V) : (G.comap e).IsTree := by
  have hconn : (G.comap e).Connected := by
    have : Nonempty W := ⟨e.symm hG.connected.nonempty.some⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := hG.connected (e u) (e v)
    have hmap : (G.comap e).Reachable (e.symm (e u)) (e.symm (e v)) := by
      let iso : G ≃g G.comap e :=
        { toEquiv := e.symm
          map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj] }
      exact (p.map iso.toHom).reachable
    simpa using hmap
  refine isTree_of_connected_ncard_edgeSet_le hconn ?_
  have himg : Sym2.map e '' (G.comap e).edgeSet = G.edgeSet := by
    ext ed
    induction ed using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨ed', hed', heq⟩
        induction ed' using Sym2.ind with
        | _ u v =>
          have h1 : s(e u, e v) = s(a, b) := heq
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hed'
          · exact hed'.symm
      · intro hab
        exact ⟨s(e.symm a, e.symm b), by simpa [SimpleGraph.comap_adj] using hab, by simp⟩
  have hcardE : (G.comap e).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective e.injective), himg]
  have hcardV : Nat.card W = Nat.card V := Nat.card_congr e
  rw [hcardE, hcardV, hG.ncard_edgeSet_add_one]

/-- Free action of `Perm (Fin (n - 2))` on `FullSteinerTopology n`: each isomorphism class in
`FullTopologyClass n` has cardinality `(n - 2)!`, so
`|FullSteinerTopology n| = (n - 2)! * |FullTopologyClass n|`. -/
theorem card_fullSteinerTopology_eq_factorial_mul_card_class (n : ℕ) :
    Nat.card (FullSteinerTopology n) = (n - 2)! * Nat.card (FullTopologyClass n) := by
  classical
  let _ : Fintype (FullSteinerTopology n) := Fintype.ofFinite _
  let _ : Fintype (FullTopologyClass n) := Fintype.ofFinite _
  let act (σ : Equiv.Perm (Fin (n - 2))) (H : FullSteinerTopology n) : FullSteinerTopology n :=
    let e := Equiv.sumCongr (Equiv.refl (Fin n)) σ
    { graph := H.graph.comap e.symm
      isTree := isTree_comap_equiv H.isTree e.symm
      terminal_deg := fun i ↦ by
        have h : (H.graph.comap e.symm).neighborSet (Sum.inl i) =
            e '' H.graph.neighborSet (Sum.inl i) := by
          ext w
          constructor
          · intro hw
            refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
            simpa [SimpleGraph.comap_adj, e] using hw
          · rintro ⟨v, hv, rfl⟩
            simpa [SimpleGraph.comap_adj, e] using hv
        rw [h, Set.ncard_image_of_injective _ e.injective]
        exact H.terminal_deg i
      internal_deg := fun s ↦ by
        have h : (H.graph.comap e.symm).neighborSet (Sum.inr s) =
            e '' H.graph.neighborSet (Sum.inr (σ.symm s)) := by
          ext w
          constructor
          · intro hw
            refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
            simpa [SimpleGraph.comap_adj, e] using hw
          · rintro ⟨v, hv, rfl⟩
            simpa [SimpleGraph.comap_adj, e] using hv
        rw [h, Set.ncard_image_of_injective _ e.injective]
        exact H.internal_deg (σ.symm s) }
  let f : FullTopologyClass n × Equiv.Perm (Fin (n - 2)) → FullSteinerTopology n :=
    fun p ↦ act p.2 (Quotient.out p.1)
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨c₁, σ₁⟩ ⟨c₂, σ₂⟩ h
      have hsame_class : c₁ = c₂ := by
        have h1 : (⟦f (c₁, σ₁)⟧ : FullTopologyClass n) = c₁ := by
          have hiso : (FullSteinerTopology.setoid n).r
              (act σ₁ (Quotient.out c₁)) (Quotient.out c₁) := by
            rw [FullSteinerTopology.setoid_r_iff, FullSteinerTopology.isIso_iff]
            refine ⟨σ₁.symm, fun u v ↦ ?_⟩
            simp [act, SimpleGraph.comap_adj]
          exact (Quotient.sound hiso).trans (Quotient.out_eq c₁)
        have h2 : (⟦f (c₂, σ₂)⟧ : FullTopologyClass n) = c₂ := by
          have hiso : (FullSteinerTopology.setoid n).r
              (act σ₂ (Quotient.out c₂)) (Quotient.out c₂) := by
            rw [FullSteinerTopology.setoid_r_iff, FullSteinerTopology.isIso_iff]
            refine ⟨σ₂.symm, fun u v ↦ ?_⟩
            simp [act, SimpleGraph.comap_adj]
          exact (Quotient.sound hiso).trans (Quotient.out_eq c₂)
        rw [← h1, h, h2]
      subst hsame_class
      congr 1
      let H := Quotient.out c₁
      have hone : σ₂⁻¹ * σ₁ = 1 := H.aut_eq_one_of_fix_terminals (σ₂⁻¹ * σ₁) (by
        intro a b
        have ha := congrArg (fun K : FullSteinerTopology n ↦
          K.graph.Adj (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ a)
            (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ b)) h
        simp only [f, act, SimpleGraph.comap_adj, Equiv.sumCongr_symm, Equiv.refl_symm] at ha
        have ha1 : Equiv.sumCongr (Equiv.refl (Fin n)) σ₁.symm
            (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ a) = a := by cases a <;> simp
        have hb1 : Equiv.sumCongr (Equiv.refl (Fin n)) σ₁.symm
            (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ b) = b := by cases b <;> simp
        have ha2 : Equiv.sumCongr (Equiv.refl (Fin n)) σ₂.symm
            (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ a) =
            Equiv.sumCongr (Equiv.refl (Fin n)) (σ₂⁻¹ * σ₁) a := by
          cases a <;> simp
        have hb2 : Equiv.sumCongr (Equiv.refl (Fin n)) σ₂.symm
            (Equiv.sumCongr (Equiv.refl (Fin n)) σ₁ b) =
            Equiv.sumCongr (Equiv.refl (Fin n)) (σ₂⁻¹ * σ₁) b := by
          cases b <;> simp
        simpa [ha1, hb1, ha2, hb2] using ha)
      exact (eq_of_inv_mul_eq_one hone).symm
    · intro H
      let c : FullTopologyClass n := ⟦H⟧
      have hiso : FullSteinerTopology.IsIso (Quotient.out c) H :=
        (FullSteinerTopology.setoid_r_iff _ _).mp (Quotient.exact (Quotient.out_eq c))
      obtain ⟨σ, hσ⟩ := (FullSteinerTopology.isIso_iff _ _).mp hiso
      refine ⟨(c, σ), ?_⟩
      ext u v
      simp only [f, act, SimpleGraph.comap_adj, Equiv.sumCongr_symm, Equiv.refl_symm]
      have h := hσ (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm u)
        (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm v)
      have hu : Equiv.sumCongr (Equiv.refl (Fin n)) σ
          (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm u) = u := by cases u <;> simp
      have hv : Equiv.sumCongr (Equiv.refl (Fin n)) σ
          (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm v) = v := by cases v <;> simp
      rwa [hu, hv] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.ofBijective f hf_bij), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, mul_comm]

/-- **Lemma `lemfullcount` (`main.tex` lines 260–267)**:
The number of full Steiner topologies (isomorphism classes `ℱ_n`) on `n ≥ 3` labeled terminals
is `F_n = (2n - 5)!! = (2n - 4)! / (2^(n - 2) * (n - 2)!)`. -/
theorem card_fullTopologyClass {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (FullTopologyClass n) = (2 * n - 5)‼ ∧
      Nat.card (FullTopologyClass n) = (2 * n - 4)! / (2 ^ (n - 2) * (n - 2)!) := by
  have h1 := card_fullSteinerTopology hn
  have h2 := card_fullSteinerTopology_eq_factorial_mul_card_class n
  have hpos : 0 < (n - 2)! := Nat.factorial_pos _
  have hcard : Nat.card (FullTopologyClass n) = (2 * n - 5)‼ :=
    Nat.eq_of_mul_eq_mul_left hpos (h2.symm.trans h1)
  exact ⟨hcard, hcard.trans (doubleFactorial_eq_factorial_div hn)⟩

/-- For every `n ≥ 2`, the type `FullSteinerTopology n` (and hence `ℱ_n`) is nonempty. -/
theorem nonempty_fullSteinerTopology {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (FullSteinerTopology n) := by
  by_cases h2 : n = 2
  · subst h2; exact ⟨fullSteinerTopologyTwo⟩
  · have hn3 : 3 ≤ n := by omega
    have hcard := card_fullSteinerTopology hn3
    have hpos : 0 < Nat.card (FullSteinerTopology n) := by
      rw [hcard]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.doubleFactorial_pos _)
    exact (Nat.card_pos_iff.mp hpos).1

/-- Asymptotic upper bound `(2n - 5)‼ ≤ (2n) ^ n` (for `n ≥ 3`), used in Theorem `thmdetcomplexity`
and Theorem `thmdualebstdirect`. -/
theorem doubleFactorial_le_pow {n : ℕ} (hn : 3 ≤ n) :
    (2 * n - 5)‼ ≤ (2 * n) ^ n := by
  have hgen : ∀ k : ℕ, (2 * k + 1)‼ ≤ (2 * k + 1) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      calc ((2 * m + 1) + 2) * (2 * m + 1)‼
          ≤ ((2 * m + 1) + 2) * (2 * m + 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
        _ ≤ ((2 * m + 1) + 2) * ((2 * m + 1) + 2) ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = ((2 * m + 1) + 2) ^ (m + 2) := by rw [← pow_succ']
  have hk : 2 * (n - 3) + 1 = 2 * n - 5 := by omega
  calc (2 * n - 5)‼
      = (2 * (n - 3) + 1)‼ := by rw [hk]
    _ ≤ (2 * (n - 3) + 1) ^ (n - 3 + 1) := hgen (n - 3)
    _ ≤ (2 * n) ^ (n - 3 + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * n) ^ n := Nat.pow_le_pow_right (by omega) (by omega)

end Papers.arxiv_2608_00795

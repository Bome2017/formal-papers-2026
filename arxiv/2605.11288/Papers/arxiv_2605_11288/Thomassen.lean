module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_11288.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Chain
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Thomassen's Second Hamilton Cycle Lemma

Formalization of Section 4.2 (`sec:Thomassen`, Lemma 3 `lem:thomassen`) of Alberto Espuny Díaz,
António Girão, Bertille Granet, and Gal Kronenberg, *"On $2$-factors of Hamiltonian graphs"*
(`arXiv:2605.11288`), inside `namespace Papers.arxiv_2605_11288` under standard Lean axioms:

1. **Counterexample for $S = \varnothing$** (`thomassen_empty_counterexample`):
   on $K_3 \cong C_3$ (`Fin 3`, $G = C = \mathrm{cycleGraph}\;3$) with $S = \varnothing$, all
   hypotheses of unguarded `lem:thomassen` hold vacuously, whereas $C$ is the unique Hamilton
   cycle of $G$.
2. **Thomassen's second Hamilton cycle lemma** (`thomassen_second_hamilton_cycle`,
   `thomassen_second_hamilton_cycle_adj`):
   given a Hamilton cycle $C \le G$ and a nonempty $C$-independent set $S \subseteq V(G)$ that
   dominates $N_C(S)$ in $G \setminus C$, there exists a second Hamilton cycle $C' \le G$ with
   $C' \ne C$ and $C' - S = C - S$; moreover, for any $B' \subseteq V(G)$ with
   $S \subseteq (B' \cup N_C(B'))^c$, all edges incident to $B'$ are preserved
   ($\forall v \in B', \forall u, C'.\mathrm{Adj}\;v\;u \leftrightarrow C.\mathrm{Adj}\;v\;u$).

## Main declarations

- `Papers.arxiv_2605_11288.thomassen_empty_counterexample`
- `Papers.arxiv_2605_11288.thomassen_second_hamilton_cycle`
- `Papers.arxiv_2605_11288.thomassen_second_hamilton_cycle_adj`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 4.2, Lemma 3 (`lem:thomassen`, `main.tex:654-658`).
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Section 1: Cycle Graph Helpers and Counterexample for $S = \varnothing$ -/

section Counterexample

private def finAddEquiv (n : ℕ) [NeZero n] (c : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun k := k + c
  invFun k := k - c
  left_inv k := add_sub_cancel_right k c
  right_inv k := sub_add_cancel k c
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk]
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m =>
      cases m with
      | zero =>
        have ha : a = 0 := Fin.ext (by omega)
        have hb : b = 0 := Fin.ext (by omega)
        subst ha hb
        simp
      | succ k =>
        simp only [SimpleGraph.cycleGraph_adj]
        have h1 : (a + c) - (b + c) = a - b := by abel
        have h2 : (b + c) - (a + c) = b - a := by abel
        rw [h1, h2]

private theorem isHamiltonCycleOn_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsHamiltonCycleOn (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  have hham : (cycleGraph n).IsHamiltonian := SimpleGraph.isHamiltonian_cycleGraph hn
  rw [isHamiltonCycleOn_iff_isRegularOfDegree]
  refine ⟨hham.connected, fun v ↦ ?_⟩
  have hnb : (cycleGraph n).neighborFinset v = {v - 1, v + 1} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact .inr rfl
      · exact .inl (add_sub_cancel_right w 1).symm
    · rintro (rfl | rfl)
      · simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hn (v - 1)).symm
      · exact TauCeti.cycleGraph_adj_add_one hn v
  have hne : v - 1 ≠ v + 1 := by
    intro heq
    have h2 : (1 : Fin n) + 1 = 0 := by
      calc (1 : Fin n) + 1 = (v + 1) - (v - 1) := by abel
        _ = (v + 1) - (v + 1) := by rw [heq]
        _ = 0 := sub_self _
    have hval := congrArg Fin.val h2
    have h1val : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private theorem isHamiltonCycleOn_of_iso_cycleGraph {V : Type*} {H : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (e : cycleGraph n ≃g H) :
    IsHamiltonCycleOn H := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin n) e.toEquiv
  have hcyc := isHamiltonCycleOn_iff_isRegularOfDegree.mp (isHamiltonCycleOn_cycleGraph hn)
  rw [isHamiltonCycleOn_iff_isRegularOfDegree]
  refine ⟨e.connected_iff.mp hcyc.1, fun v ↦ ?_⟩
  rw [← e.symm.degree_eq v]
  exact hcyc.2 (e.symm v)

/-- Counterexample showing that the nonemptiness hypothesis $S \ne \varnothing$ cannot be omitted
from Thomassen's second Hamilton cycle lemma: on $G = C = \mathrm{cycleGraph}\;3$ (`Fin 3`) with
$S = \varnothing$, all other hypotheses hold vacuously, yet $C$ is the unique Hamilton cycle of
$G$. -/
theorem thomassen_empty_counterexample :
    IsHamiltonCycle (cycleGraph 3) (cycleGraph 3) ∧
      (cycleGraph 3).IsIndepSet (∅ : Set (Fin 3)) ∧
      DominatesIn ((cycleGraph 3) \ (cycleGraph 3)) (∅ : Set (Fin 3))
        (setNeighborSet (cycleGraph 3) (∅ : Set (Fin 3))) ∧
      ¬ ∃ C' : SimpleGraph (Fin 3),
        IsHamiltonCycle (cycleGraph 3) C' ∧ C' ≠ cycleGraph 3 ∧
          C'.induce (∅ : Set (Fin 3))ᶜ = (cycleGraph 3).induce (∅ : Set (Fin 3))ᶜ := by
  refine ⟨⟨le_rfl, isHamiltonCycleOn_cycleGraph (by decide)⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact False.elim hx
  · rw [setNeighborSet_empty]
    exact dominatesIn_empty_right _ _
  · rintro ⟨C', hC', hne, _⟩
    classical
    have hreg : C'.IsRegularOfDegree 2 :=
      (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC'.2).2
    apply hne
    ext u v
    constructor
    · intro hadj
      exact hC'.1 hadj
    · intro hadj
      have hsub : C'.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rw [Finset.mem_erase]
        exact ⟨hw.ne', Finset.mem_univ w⟩
      have hcard : (Finset.univ.erase u).card ≤ (C'.neighborFinset u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
          SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      rw [← mem_neighborFinset, heq, Finset.mem_erase]
      exact ⟨hadj.ne', Finset.mem_univ v⟩

end Counterexample

/-! ### Section 2: Thomassen's Second Hamilton Cycle Lemma -/

section SecondHamiltonCycle

private theorem isChain_iff_getElem {α : Type*} {R : α → α → Prop} {l : List α} :
    l.IsChain R ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, htu⟩ i hi
        cases i with
        | zero => exact hab
        | succ k =>
          have hk : k + 1 < (b :: u).length := by
            simp only [List.length_cons] at hi ⊢
            omega
          exact htu k hk
      · intro h
        refine ⟨h 0 (by simp), fun k hk ↦ ?_⟩
        simp only [List.length_cons] at hk
        exact h (k + 1) (by simp only [List.length_cons]; omega)

private def pathGraph {V : Type*} (p : List V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    { e : Sym2 V | ∃ (i : ℕ) (hi : i + 1 < p.length), e = s(p[i], p[i + 1]) }

private theorem pathGraph_adj_iff {V : Type*} {p : List V} (hp : p.Nodup) {x y : V} :
    (pathGraph p).Adj x y ↔ ∃ (i : ℕ) (hi : i + 1 < p.length), s(x, y) = s(p[i], p[i + 1]) := by
  rw [pathGraph, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨i, hi, heq⟩ rfl
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact absurd (hp.getElem_inj_iff.mp h2) (by omega)
  · exact absurd (hp.getElem_inj_iff.mp h2) (by omega)

private theorem pathGraph_le_of_isChain {V : Type*} {G : SimpleGraph V} {p : List V}
    (hc : p.IsChain G.Adj) : pathGraph p ≤ G := by
  intro x y hadj
  rw [pathGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  rcases hadj.1 with ⟨i, hi, heq⟩
  have hadj_i := isChain_iff_getElem.mp hc i hi
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj_i
  · exact hadj_i.symm

private theorem pathGraph_adj_getElem_iff {V : Type*} {p : List V} (hp : p.Nodup)
    {k : ℕ} (hk : k < p.length) {y : V} :
    (pathGraph p).Adj p[k] y ↔
      (∃ hk1 : k + 1 < p.length, y = p[k + 1]) ∨ (∃ hk0 : 0 < k, y = p[k - 1]) := by
  rw [pathGraph_adj_iff hp]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have hik : i = k := hp.getElem_inj_iff.mp h1.symm
      subst hik
      exact .inl ⟨hi, rfl⟩
    · have hik : i + 1 = k := hp.getElem_inj_iff.mp h1.symm
      subst hik
      exact .inr ⟨Nat.zero_lt_succ i, rfl⟩
  · rintro (⟨hk1, rfl⟩ | ⟨hk0, rfl⟩)
    · exact ⟨k, hk1, rfl⟩
    · refine ⟨k - 1, by omega, ?_⟩
      have hk' : k - 1 + 1 = k := by omega
      simp [hk']

private theorem pathGraph_neighborFinset_zero {V : Type*}
    {p : List V} [(pathGraph p).LocallyFinite] (hp : p.Nodup) (h3 : 3 ≤ p.length) :
    (pathGraph p).neighborFinset (p[0]'(by omega)) = {p[1]'(by omega)} := by
  ext y
  rw [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj_getElem_iff hp (by omega)]
  simp only [Nat.not_lt_zero, IsEmpty.exists_iff, or_false]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

private theorem pathGraph_degree_zero {V : Type*}
    {p : List V} [(pathGraph p).LocallyFinite] (hp : p.Nodup) (h3 : 3 ≤ p.length) :
    (pathGraph p).degree (p[0]'(by omega)) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_zero hp h3,
    Finset.card_singleton]

private theorem pathGraph_neighborFinset_last {V : Type*}
    {p : List V} [(pathGraph p).LocallyFinite] (hp : p.Nodup) (h3 : 3 ≤ p.length) :
    (pathGraph p).neighborFinset (p[p.length - 1]'(by omega)) = {p[p.length - 2]'(by omega)} := by
  ext y
  rw [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj_getElem_iff hp (by omega)]
  constructor
  · rintro (⟨hk1, _⟩ | ⟨_, rfl⟩)
    · omega
    · have hsub : p.length - 1 - 1 = p.length - 2 := by omega
      simp [hsub]
  · rintro rfl
    refine .inr ⟨by omega, ?_⟩
    have hsub : p.length - 1 - 1 = p.length - 2 := by omega
    simp [hsub]

private theorem pathGraph_degree_last {V : Type*}
    {p : List V} [(pathGraph p).LocallyFinite] (hp : p.Nodup) (h3 : 3 ≤ p.length) :
    (pathGraph p).degree (p[p.length - 1]'(by omega)) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_last hp h3,
    Finset.card_singleton]

private theorem pathGraph_degree_mid {V : Type*}
    {p : List V} [(pathGraph p).LocallyFinite] (hp : p.Nodup)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < p.length) :
    (pathGraph p).degree (p[k]'(by omega)) = 2 := by
  classical
  have hnb : (pathGraph p).neighborFinset (p[k]'(by omega)) =
      {p[k + 1]'hk1, p[k - 1]'(by omega)} := by
    ext y
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      pathGraph_adj_getElem_iff hp (by omega)]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hy⟩ ↦ .inl hy) (fun ⟨_, hy⟩ ↦ .inr hy),
      fun h ↦ h.elim (fun hy ↦ .inl ⟨hk1, hy⟩) (fun hy ↦ .inr ⟨hk0, hy⟩)⟩
  have hne : p[k + 1]'hk1 ≠ p[k - 1]'(by omega) := by
    intro heq
    have := hp.getElem_inj_iff.mp heq
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private theorem mem_list_of_nodup_length {V : Type*} [Fintype V]
    {p : List V} (hp : p.Nodup) (hlen : p.length = Fintype.card V) (v : V) : v ∈ p := by
  classical
  have hcard : p.toFinset.card = (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup hp, hlen, Finset.card_univ]
  have huniv : p.toFinset = Finset.univ := Finset.eq_univ_of_card p.toFinset hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)

private theorem sum_degrees_pathGraph {V : Type*} [Fintype V]
    {p : List V} [(pathGraph p).LocallyFinite]
    (hp : p.Nodup) (hlen : p.length = Fintype.card V) (h3 : 3 ≤ Fintype.card V) :
    ∑ v : V, (pathGraph p).degree v = 2 * (Fintype.card V - 1) := by
  classical
  have hbij : ∑ v : V, (pathGraph p).degree v =
      ∑ i : Fin p.length, (pathGraph p).degree p[i.val] := by
    refine (Finset.sum_bij (fun (i : Fin p.length) _ ↦ p[i.val])
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (hp.getElem_inj_iff.mp heq)
    · intro v _
      rcases List.mem_iff_getElem.mp (mem_list_of_nodup_length hp hlen v) with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  rw [hbij]
  let i₀ : Fin p.length := ⟨0, by omega⟩
  let ilast : Fin p.length := ⟨p.length - 1, by omega⟩
  have hne : ilast ≠ i₀ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [i₀, ilast] at this
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hilast_mem : ilast ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hilast_mem]
  have hd0 : (pathGraph p).degree p[i₀.val] = 1 := pathGraph_degree_zero hp (by omega)
  have hdlast : (pathGraph p).degree p[ilast.val] = 1 := pathGraph_degree_last hp (by omega)
  have hmid : ∑ i ∈ (Finset.univ.erase i₀).erase ilast, (pathGraph p).degree p[i.val] =
      ∑ _i ∈ (Finset.univ.erase i₀).erase ilast, 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    have hi0 : 0 < i.val := by
      have : i.val ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
      omega
    have hi1 : i.val + 1 < p.length := by
      have : i.val ≠ p.length - 1 := fun h ↦ hi.1 (Fin.ext h)
      omega
    exact pathGraph_degree_mid hp hi0 hi1
  rw [hd0, hdlast, hmid, Finset.sum_const, Finset.card_erase_of_mem hilast_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hlen,
    smul_eq_mul]
  omega

private theorem sum_degrees_eq_internal_add_two_mul_indep {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (hind : H.IsIndepSet (S : Set V)) :
    ∑ v : V, H.degree v =
      (∑ v ∈ Finset.univ \ S, ((Finset.univ \ S).filter (fun u ↦ H.Adj v u)).card) +
        2 * ∑ s ∈ S, H.degree s := by
  have hpart : ∑ v : V, H.degree v =
      ∑ v ∈ Finset.univ \ S, H.degree v + ∑ s ∈ S, H.degree s := by
    have hunion : Finset.univ \ S ∪ S = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
    calc
      ∑ v : V, H.degree v = ∑ v ∈ Finset.univ \ S ∪ S, H.degree v := by rw [hunion]
      _ = ∑ v ∈ Finset.univ \ S, H.degree v + ∑ s ∈ S, H.degree s := Finset.sum_union hdisj
  have hdeg_split : ∀ v : V,
      H.degree v = ((Finset.univ \ S).filter (fun u ↦ H.Adj v u)).card +
        (S.filter (fun s ↦ H.Adj v s)).card := by
    intro v
    have h1 : (H.neighborFinset v).filter (fun u ↦ u ∉ S) =
        (Finset.univ \ S).filter (fun u ↦ H.Adj v u) := by
      ext u
      simp [and_comm]
    have h2 : (H.neighborFinset v).filter (fun u ↦ u ∈ S) =
        S.filter (fun s ↦ H.Adj v s) := by
      ext u
      simp [and_comm]
    rw [← h1, ← h2, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    calc
      (H.neighborFinset v).card = ∑ _x ∈ H.neighborFinset v, 1 := by simp
      _ = ∑ x ∈ H.neighborFinset v, ((if x ∉ S then 1 else 0) + (if x ∈ S then 1 else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ S <;> simp [hx]
  have hcross : ∑ v ∈ Finset.univ \ S, (S.filter (fun s ↦ H.Adj v s)).card =
      ∑ s ∈ S, H.degree s := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have heq : (Finset.univ \ S).filter (fun v ↦ H.Adj s v) = H.neighborFinset s := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hvS ↦ hind hs hvS h.ne h, h⟩⟩
    calc
      ∑ v ∈ Finset.univ \ S, (if H.Adj v s then 1 else 0) =
          ∑ v ∈ Finset.univ \ S, (if H.Adj s v then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [H.adj_comm]
      _ = ((Finset.univ \ S).filter (fun v ↦ H.Adj s v)).card := (Finset.card_filter _ _).symm
      _ = (H.neighborFinset s).card := by rw [heq]
      _ = H.degree s := H.card_neighborFinset_eq_degree s
  calc
    ∑ v : V, H.degree v = ∑ v ∈ Finset.univ \ S, H.degree v + ∑ s ∈ S, H.degree s := hpart
    _ = ∑ v ∈ Finset.univ \ S, (((Finset.univ \ S).filter (fun u ↦ H.Adj v u)).card +
          (S.filter (fun s ↦ H.Adj v s)).card) + ∑ s ∈ S, H.degree s := by
      rw [Finset.sum_congr rfl fun v _ ↦ hdeg_split v]
    _ = (∑ v ∈ Finset.univ \ S, ((Finset.univ \ S).filter (fun u ↦ H.Adj v u)).card) +
          (∑ v ∈ Finset.univ \ S, (S.filter (fun s ↦ H.Adj v s)).card) +
          ∑ s ∈ S, H.degree s := by
      rw [Finset.sum_add_distrib]
    _ = (∑ v ∈ Finset.univ \ S, ((Finset.univ \ S).filter (fun u ↦ H.Adj v u)).card) +
          2 * ∑ s ∈ S, H.degree s := by
      rw [hcross]
      omega

private noncomputable def domVert {V : Type*} {G C : SimpleGraph V} {S : Set V}
    (hdom : DominatesIn (G \ C) S (setNeighborSet C S)) (v : V) : V := by
  classical
  exact if hv : v ∈ setNeighborSet C S then (hdom v hv).choose else v

private theorem domVert_mem_and_adj {V : Type*} {G C : SimpleGraph V} {S : Set V}
    (hdom : DominatesIn (G \ C) S (setNeighborSet C S)) {v : V} (hv : v ∈ setNeighborSet C S) :
    domVert hdom v ∈ S ∧ (G \ C).Adj v (domVert hdom v) := by
  classical
  dsimp only [domVert]
  split_ifs
  exact (hdom v hv).choose_spec

private def sparseSubgraph {V : Type*} {G C : SimpleGraph V} {S : Set V}
    (hdom : DominatesIn (G \ C) S (setNeighborSet C S)) : SimpleGraph V :=
  C ⊔ SimpleGraph.fromEdgeSet
    { e : Sym2 V | ∃ v ∈ setNeighborSet C S, e = s(v, domVert hdom v) }

private theorem sparseSubgraph_le {V : Type*} {G C : SimpleGraph V} {S : Set V}
    (hCG : C ≤ G) (hdom : DominatesIn (G \ C) S (setNeighborSet C S)) :
    sparseSubgraph hdom ≤ G := by
  intro x y hadj
  rcases hadj with hC | hE
  · exact hCG hC
  · rw [SimpleGraph.fromEdgeSet_adj] at hE
    rcases hE.1 with ⟨v, hv, heq⟩
    have hadj' : G.Adj v (domVert hdom v) := (domVert_mem_and_adj hdom hv).2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj'
    · exact hadj'.symm

private theorem sparseSubgraph_adj_of_mem_setNeighborSet {V : Type*} {G C : SimpleGraph V}
    {S : Set V} (hind : C.IsIndepSet S) (hdom : DominatesIn (G \ C) S (setNeighborSet C S))
    {v : V} (hv : v ∈ setNeighborSet C S) (w : V) :
    (sparseSubgraph hdom).Adj v w ↔ C.Adj v w ∨ w = domVert hdom v := by
  have hdisj : Disjoint S (setNeighborSet C S) := disjoint_of_isIndepSet_setNeighborSet hind
  have hdv := domVert_mem_and_adj hdom hv
  constructor
  · intro hadj
    rcases hadj with hC | hE
    · exact .inl hC
    · rw [SimpleGraph.fromEdgeSet_adj] at hE
      rcases hE.1 with ⟨z, hz, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr rfl
      · exact False.elim (Set.disjoint_left.mp hdisj (domVert_mem_and_adj hdom hz).1 hv)
  · rintro (hC | rfl)
    · exact .inl hC
    · refine .inr ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨v, hv, rfl⟩, hdv.2.ne⟩

private theorem sparseSubgraph_degree_of_mem_setNeighborSet {V : Type*}
    {G C : SimpleGraph V} [C.LocallyFinite] {S : Set V} (hreg : C.IsRegularOfDegree 2)
    (hind : C.IsIndepSet S) (hdom : DominatesIn (G \ C) S (setNeighborSet C S))
    [(sparseSubgraph hdom).LocallyFinite] {v : V} (hv : v ∈ setNeighborSet C S) :
    (sparseSubgraph hdom).degree v = 3 := by
  classical
  have hdv := domVert_mem_and_adj hdom hv
  have hnb : (sparseSubgraph hdom).neighborFinset v =
      insert (domVert hdom v) (C.neighborFinset v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset,
      sparseSubgraph_adj_of_mem_setNeighborSet hind hdom hv w, or_comm]
  have hnotmem : domVert hdom v ∉ C.neighborFinset v := by
    rw [mem_neighborFinset]
    exact hdv.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnotmem,
    SimpleGraph.card_neighborFinset_eq_degree, hreg v]

private def rotateList {V : Type*} (p : List V) (j : ℕ) : List V :=
  p.take (j + 1) ++ (p.drop (j + 1)).reverse

private theorem rotateList_perm {V : Type*} (p : List V) (j : ℕ) :
    (rotateList p j).Perm p := by
  rw [rotateList]
  exact ((List.reverse_perm _).append_left (p.take (j + 1))).trans
    (List.Perm.of_eq (List.take_append_drop (j + 1) p))

private theorem rotateList_length {V : Type*} (p : List V) (j : ℕ) :
    (rotateList p j).length = p.length :=
  (rotateList_perm p j).length_eq

private theorem rotateList_nodup {V : Type*} {p : List V} (hp : p.Nodup) (j : ℕ) :
    (rotateList p j).Nodup :=
  (rotateList_perm p j).nodup_iff.mpr hp

private theorem rotateList_getElem_of_le {V : Type*} {p : List V} {j k : ℕ}
    (hkj : k ≤ j) (hj : j + 1 ≤ p.length) (hk : k < (rotateList p j).length) :
    (rotateList p j)[k]'hk = p[k]'(by omega) := by
  simp only [rotateList]
  have hlen : (p.take (j + 1)).length = j + 1 := List.length_take_of_le hj
  rw [List.getElem_append_left (by omega), List.getElem_take]

private theorem rotateList_getElem_of_gt {V : Type*} {p : List V} {j k : ℕ}
    (hjk : j < k) (hk : k < (rotateList p j).length) :
    (rotateList p j)[k]'hk = p[p.length + j - k]'(by
      have := rotateList_length p j; omega) := by
  have hplen : k < p.length := by have := rotateList_length p j; omega
  simp only [rotateList]
  have hlen1 : (p.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
  rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_drop]
  simp only [List.length_drop]
  congr 1
  omega

private theorem rotateList_involutive {V : Type*} {p : List V} {j : ℕ} (hj : j + 1 ≤ p.length) :
    rotateList (rotateList p j) j = p := by
  apply List.ext_getElem
  · rw [rotateList_length, rotateList_length]
  · intro k hk1 hk2
    have hlen1 : (rotateList p j).length = p.length := rotateList_length p j
    by_cases hkj : k ≤ j
    · rw [rotateList_getElem_of_le hkj (by omega) hk1,
        rotateList_getElem_of_le hkj hj (by omega)]
    · push Not at hkj
      rw [rotateList_getElem_of_gt hkj hk1]
      have hgt2 : j < (rotateList p j).length + j - k := by omega
      rw [rotateList_getElem_of_gt hgt2]
      congr 1
      omega

private theorem rotateList_isChain {V : Type*} {R : V → V → Prop} (hsym : ∀ x y, R x y → R y x)
    {p : List V} (hc : p.IsChain R) {j : ℕ} (hj : j + 1 < p.length)
    (hadj : R (p[j]'(by omega)) (p[p.length - 1]'(by omega))) :
    (rotateList p j).IsChain R := by
  rw [isChain_iff_getElem]
  intro k hk
  have hlen : (rotateList p j).length = p.length := rotateList_length p j
  by_cases h1 : k + 1 ≤ j
  · rw [rotateList_getElem_of_le (by omega) (by omega),
      rotateList_getElem_of_le h1 (by omega)]
    exact isChain_iff_getElem.mp hc k (by omega)
  · by_cases h2 : k = j
    · subst h2
      rw [rotateList_getElem_of_le le_rfl (by omega),
        rotateList_getElem_of_gt (Nat.lt_succ_self k)]
      have hidx : p.length + k - (k + 1) = p.length - 1 := by omega
      simp only [hidx]
      exact hadj
    · have hgt : j < k := by omega
      rw [rotateList_getElem_of_gt hgt, rotateList_getElem_of_gt (by omega)]
      have hstep := isChain_iff_getElem.mp hc (p.length + j - k - 1) (by omega)
      have hidx : p.length + j - k - 1 + 1 = p.length + j - k := by omega
      simp only [hidx] at hstep
      exact hsym _ _ hstep

private theorem pathGraph_rotateList_adj_iff {V : Type*} {p : List V} (hp : p.Nodup)
    {j : ℕ} (hj : j + 1 < p.length) {x y : V}
    (hx : x ≠ p[j]'(by omega)) (hy : y ≠ p[j]'(by omega)) :
    (pathGraph (rotateList p j)).Adj x y ↔ (pathGraph p).Adj x y := by
  have hp' : (rotateList p j).Nodup := rotateList_nodup hp j
  have hlen : (rotateList p j).length = p.length := rotateList_length p j
  rw [pathGraph_adj_iff hp', pathGraph_adj_iff hp]
  constructor
  · rintro ⟨k, hk, heq⟩
    by_cases h1 : k + 1 ≤ j
    · rw [rotateList_getElem_of_le (by omega) (by omega),
        rotateList_getElem_of_le h1 (by omega)] at heq
      exact ⟨k, by omega, heq⟩
    · by_cases h2 : k = j
      · subst h2
        rw [rotateList_getElem_of_le le_rfl (by omega)] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hx
        · exact absurd rfl hy
      · have hgt : j < k := by omega
        rw [rotateList_getElem_of_gt hgt, rotateList_getElem_of_gt (by omega)] at heq
        refine ⟨p.length + j - k - 1, by omega, ?_⟩
        have hidx : p.length + j - k - 1 + 1 = p.length + j - k := by omega
        simp only [hidx]
        exact heq.trans Sym2.eq_swap
  · rintro ⟨m, hm, heq⟩
    by_cases h1 : m < j
    · refine ⟨m, by omega, ?_⟩
      rw [rotateList_getElem_of_le (by omega) (by omega),
        rotateList_getElem_of_le (by omega) (by omega)]
      exact heq
    · by_cases h2 : m = j
      · subst h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hx
        · exact absurd rfl hy
      · have hgt : j < m := by omega
        refine ⟨p.length + j - m - 1, by omega, ?_⟩
        rw [rotateList_getElem_of_gt (by omega), rotateList_getElem_of_gt (by omega)]
        have hidx1 : p.length + j - (p.length + j - m - 1) = m + 1 := by omega
        have hidx2 : p.length + j - (p.length + j - m - 1 + 1) = m := by omega
        simp only [hidx1, hidx2]
        exact heq.trans Sym2.eq_swap

private instance instFintypeListLen (V : Type*) [Fintype V] (n : ℕ) :
    Fintype { l : List V // l.length = n } :=
  Fintype.ofEquiv (Fin n → V)
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun p i ↦ p.1[i.val]'(by omega)
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun p ↦ by
        apply Subtype.ext
        apply List.ext_getElem
        · simp [p.2]
        · intro k hk1 hk2; simp }

private theorem fin_val_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : ((-1 : Fin n)).val = n - 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_neg]
  split_ifs with h0
  · have := congrArg Fin.val h0
    rw [h1, Fin.val_zero] at this
    omega
  · rw [h1]

private theorem fin_val_add_one_of_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i : Fin n}
    (hi : i.val ≠ n - 1) : (i + 1).val = i.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private theorem fin_add_one_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i : Fin n}
    (hi : i.val = n - 1) : i + 1 = 0 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  rw [Fin.val_add, h1, hi, Fin.val_zero]
  have hsum : n - 1 + 1 = n := by omega
  rw [hsum, Nat.mod_self]

/-- Thomassen's second Hamilton cycle theorem (with $S \ne \varnothing$): if $C \le G$ is a Hamilton
cycle and $S \subseteq V(G)$ is a nonempty $C$-independent set dominating $N_C(S)$ in
$G \setminus C$, then $G$ contains a second Hamilton cycle $C' \ne C$ such that
$C' - S = C - S$. -/
theorem thomassen_second_hamilton_cycle {V : Type*} [Finite V] {G C : SimpleGraph V}
    (hC : IsHamiltonCycle G C) {S : Set V} (hSne : S.Nonempty) (hind : C.IsIndepSet S)
    (hdom : DominatesIn (G \ C) S (setNeighborSet C S)) :
    ∃ C' : SimpleGraph V, IsHamiltonCycle G C' ∧ C' ≠ C ∧ C'.induce Sᶜ = C.induce Sᶜ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Fintype.card V
  have hn_iso := hC.2.iso_cycleGraph
  have hn : 3 ≤ n := hn_iso.1
  have : NeZero n := ⟨by omega⟩
  rcases hn_iso.2 with ⟨e₀⟩
  rcases hSne with ⟨s₀, hs₀⟩
  let φ : cycleGraph n ≃g C := (finAddEquiv n (e₀ s₀)).trans e₀.symm
  have hφ0 : φ 0 = s₀ := by
    simp [φ, finAddEquiv]
  let x₁ : V := φ 1
  let x₀ : V := φ (-1)
  have hregC : C.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC.2).2
  have hdisj : Disjoint S (setNeighborSet C S) := disjoint_of_isIndepSet_setNeighborSet hind
  have hadj_s₀_x₁ : C.Adj s₀ x₁ := by
    rw [← hφ0]
    exact φ.map_rel_iff.mpr (by simpa using TauCeti.cycleGraph_adj_add_one hn 0)
  have hadj_s₀_x₀ : C.Adj s₀ x₀ := by
    rw [← hφ0]
    exact φ.map_rel_iff.mpr (by simpa [sub_add_cancel] using
      (TauCeti.cycleGraph_adj_add_one hn (-1)).symm)
  have hx₁_nb : x₁ ∈ setNeighborSet C S := mem_setNeighborSet_iff.mpr ⟨s₀, hs₀, hadj_s₀_x₁⟩
  have hx₀_nb : x₀ ∈ setNeighborSet C S := mem_setNeighborSet_iff.mpr ⟨s₀, hs₀, hadj_s₀_x₀⟩
  have hx₁_notS : x₁ ∉ S := Set.disjoint_right.mp hdisj hx₁_nb
  let G₀ : SimpleGraph V := sparseSubgraph hdom
  have hCG₀ : C ≤ G₀ := le_sup_left
  have hG₀G : G₀ ≤ G := sparseSubgraph_le hC.1 hdom
  let Valid : { l : List V // l.length = n } → Prop := fun p ↦
    p.1.Nodup ∧ p.1.IsChain G₀.Adj ∧
      p.1[0]'(by omega) = s₀ ∧ p.1[1]'(by omega) = x₁ ∧
      (pathGraph p.1).induce Sᶜ = C.induce Sᶜ ∧ (pathGraph p.1).IsIndepSet S
  let lastV : { l : List V // l.length = n } → V := fun p ↦ p.1[n - 1]'(by omega)
  let candSet : { l : List V // l.length = n } → Finset V := fun p ↦
    G₀.neighborFinset (lastV p) \ (pathGraph p.1).neighborFinset (lastV p)
  have hlast_props : ∀ p : { l : List V // l.length = n }, Valid p →
      lastV p ∉ S ∧ lastV p ∈ setNeighborSet C S ∧
        (candSet p).card = 2 ∧ ∀ w ∈ candSet p, w ∈ S := by
    intro p ⟨hp_nodup, hp_chain, hp0, _, hp_ind_eq, hp_indep⟩
    have hp_len : p.1.length = n := p.2
    have hlast_eq : lastV p = p.1[p.1.length - 1]'(by omega) := by
      simp only [lastV, hp_len]
    let Sfin : Finset V := S.toFinset
    have hsumC : ∑ v : V, C.degree v = 2 * n := by
      rw [C.sum_degrees_eq_twice_card_edges]
      have hcard : C.edgeFinset.card = n := by
        rw [← ncard_coe_finset, C.coe_edgeFinset]
        exact hC.2.ncard_edgeSet
      omega
    have hsumP : ∑ v : V, (pathGraph p.1).degree v = 2 * (n - 1) :=
      sum_degrees_pathGraph hp_nodup hp_len hn
    have hdegC_S : ∑ s ∈ Sfin, C.degree s = 2 * Sfin.card := by
      calc
        ∑ s ∈ Sfin, C.degree s = ∑ _s ∈ Sfin, 2 := Finset.sum_congr rfl fun s _ ↦ hregC s
        _ = 2 * Sfin.card := by simp [Nat.mul_comm]
    have hindC_fin : C.IsIndepSet (Sfin : Set V) := by simpa [Sfin] using hind
    have hindP_fin : (pathGraph p.1).IsIndepSet (Sfin : Set V) := by simpa [Sfin] using hp_indep
    have hidC := sum_degrees_eq_internal_add_two_mul_indep C Sfin hindC_fin
    have hidP := sum_degrees_eq_internal_add_two_mul_indep (pathGraph p.1) Sfin hindP_fin
    have hcomp_eq : (∑ v ∈ Finset.univ \ Sfin,
          ((Finset.univ \ Sfin).filter (fun u ↦ (pathGraph p.1).Adj v u)).card) =
        ∑ v ∈ Finset.univ \ Sfin,
          ((Finset.univ \ Sfin).filter (fun u ↦ C.Adj v u)).card := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      refine and_congr_right fun hu ↦ ?_
      have hv' : v ∈ Sᶜ := fun h ↦ hv (mem_toFinset.mpr h)
      have hu' : u ∈ Sᶜ := fun h ↦ hu (mem_toFinset.mpr h)
      have heq := congrFun (congrFun (congrArg SimpleGraph.Adj hp_ind_eq) ⟨v, hv'⟩) ⟨u, hu'⟩
      simpa using heq
    have hdegP_S : ∑ s ∈ Sfin, (pathGraph p.1).degree s + 1 = 2 * Sfin.card := by
      omega
    have hlast_notS : lastV p ∉ S := by
      intro hlastS
      have hs₀_mem : s₀ ∈ Sfin := mem_toFinset.mpr hs₀
      have hlast_mem : lastV p ∈ Sfin := mem_toFinset.mpr hlastS
      have hne_last : lastV p ≠ s₀ := by
        rw [← hp0]
        intro heq
        have := hp_nodup.getElem_inj_iff.mp heq
        omega
      let Srem := (Sfin.erase s₀).erase (lastV p)
      have hlast_mem' : lastV p ∈ Sfin.erase s₀ := Finset.mem_erase.mpr ⟨hne_last, hlast_mem⟩
      rw [← Finset.add_sum_erase Sfin _ hs₀_mem,
        ← Finset.add_sum_erase (Sfin.erase s₀) _ hlast_mem'] at hdegP_S
      have hd0 : (pathGraph p.1).degree s₀ = 1 := by
        rw [← hp0]
        exact pathGraph_degree_zero hp_nodup (by omega)
      have hdlast : (pathGraph p.1).degree (lastV p) = 1 := by
        rw [hlast_eq]
        exact pathGraph_degree_last hp_nodup (by omega)
      have hmid : ∑ s ∈ Srem, (pathGraph p.1).degree s = ∑ _s ∈ Srem, 2 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s ∈ (Sfin.erase s₀).erase (lastV p) := hs
        rw [Finset.mem_erase, Finset.mem_erase] at hs'
        rcases List.mem_iff_getElem.mp (mem_list_of_nodup_length hp_nodup hp_len s) with
          ⟨k, hk, rfl⟩
        have hk0 : 0 < k := by
          have : k ≠ 0 := fun h ↦ hs'.2.1 (by subst h; exact hp0)
          omega
        have hk1 : k + 1 < p.1.length := by
          have : k ≠ n - 1 := fun h ↦ hs'.1 (by subst h; rfl)
          omega
        exact pathGraph_degree_mid hp_nodup hk0 hk1
      rw [hd0, hdlast, hmid, Finset.sum_const, Finset.card_erase_of_mem hlast_mem',
        Finset.card_erase_of_mem hs₀_mem, smul_eq_mul] at hdegP_S
      have hcard_ge : 2 ≤ Sfin.card := by
        have : 1 ≤ (Sfin.erase s₀).card := Finset.card_pos.mpr ⟨lastV p, hlast_mem'⟩
        rw [Finset.card_erase_of_mem hs₀_mem] at this
        omega
      omega
    have hlast_nb : lastV p ∈ setNeighborSet C S := by
      by_contra hnotnb
      have hsub : C.neighborFinset (lastV p) ⊆ (pathGraph p.1).neighborFinset (lastV p) := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        have hw_notS : w ∉ S := fun hwS ↦
          hnotnb (mem_setNeighborSet_iff.mpr ⟨w, hwS, hw.symm⟩)
        have heq := congrFun (congrFun (congrArg SimpleGraph.Adj hp_ind_eq)
          ⟨lastV p, hlast_notS⟩) ⟨w, hw_notS⟩
        simpa using heq.mpr hw
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hregC (lastV p), hlast_eq, pathGraph_degree_last hp_nodup (by omega)] at hle
      omega
    have hP_le_G₀ : pathGraph p.1 ≤ G₀ := pathGraph_le_of_isChain hp_chain
    have hsub_nb : (pathGraph p.1).neighborFinset (lastV p) ⊆ G₀.neighborFinset (lastV p) := by
      intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hP_le_G₀ hw
    have hcand_card : (candSet p).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_nb, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree,
        sparseSubgraph_degree_of_mem_setNeighborSet hregC hind hdom hlast_nb,
        hlast_eq, pathGraph_degree_last hp_nodup (by omega)]
    have hcand_S : ∀ w ∈ candSet p, w ∈ S := by
      intro w hw
      rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hw
      rcases (sparseSubgraph_adj_of_mem_setNeighborSet hind hdom hlast_nb w).mp hw.1 with
        hCw | rfl
      · by_contra hw_notS
        have heq := congrFun (congrFun (congrArg SimpleGraph.Adj hp_ind_eq)
          ⟨lastV p, hlast_notS⟩) ⟨w, hw_notS⟩
        exact hw.2 ((by simpa using heq.mpr hCw))
      · exact (domVert_mem_and_adj hdom hlast_nb).1
    exact ⟨hlast_notS, hlast_nb, hcand_card, hcand_S⟩
  let p₀ : { l : List V // l.length = n } :=
    ⟨List.ofFn (fun i : Fin n ↦ φ i), List.length_ofFn⟩
  have hp₀_nodup : p₀.1.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    simp only [p₀, List.getElem_ofFn] at heq
    have hij := φ.injective heq
    exact Fin.ext (congrArg (Fin.val (n := n)) hij)
  have hp₀_chainC : p₀.1.IsChain C.Adj := by
    rw [isChain_iff_getElem]
    intro k hk
    simp only [p₀, List.getElem_ofFn]
    refine φ.map_rel_iff.mpr ?_
    have hk' : k + 1 < n := by simpa [p₀] using hk
    have hfin : (⟨k + 1, hk'⟩ : Fin n) = ⟨k, by omega⟩ + 1 := by
      apply Fin.ext
      exact (fin_val_add_one_of_ne hn (i := ⟨k, by omega⟩) (by simp; omega)).symm
    rw [hfin]
    exact TauCeti.cycleGraph_adj_add_one hn ⟨k, by omega⟩
  have hp₀_le_C : pathGraph p₀.1 ≤ C := pathGraph_le_of_isChain hp₀_chainC
  have hadj_step_p₀ : ∀ {a b : V}, a ∉ S → b ∉ S → φ.symm b = φ.symm a + 1 →
      (pathGraph p₀.1).Adj a b := by
    intro a b _ hb hstep
    have hne : (φ.symm a).val ≠ n - 1 := by
      intro hv
      have : b = s₀ := by
        rw [← hφ0, ← φ.apply_symm_apply b, hstep, fin_add_one_eq_zero hn hv]
      exact hb (this ▸ hs₀)
    have hlt : (φ.symm a).val + 1 < n := by omega
    rw [pathGraph_adj_iff hp₀_nodup]
    refine ⟨(φ.symm a).val, by simpa [p₀] using hlt, ?_⟩
    simp only [p₀, List.getElem_ofFn]
    have ha : φ ⟨(φ.symm a).val, (φ.symm a).isLt⟩ = a := by simp
    have hb' : φ ⟨(φ.symm a).val + 1, hlt⟩ = b := by
      have : (⟨(φ.symm a).val + 1, hlt⟩ : Fin n) = φ.symm b :=
        Fin.ext (by rw [hstep, fin_val_add_one_of_ne hn hne])
      rw [this, φ.apply_symm_apply]
    rw [ha, hb']
  have hp₀_valid : Valid p₀ := by
    refine ⟨hp₀_nodup, hp₀_chainC.imp (fun _ _ h ↦ hCG₀ h), ?_, ?_, ?_, ?_⟩
    · simp only [p₀, List.getElem_ofFn]
      exact hφ0
    · simp only [p₀, List.getElem_ofFn, x₁]
      congr 1
      apply Fin.ext
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    · ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.comap_adj]
      refine ⟨fun h ↦ hp₀_le_C h, fun h ↦ ?_⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (φ.symm.map_rel_iff.mpr h) with heq | heq
      · exact hadj_step_p₀ hx hy heq
      · exact (hadj_step_p₀ hy hx heq).symm
    · exact fun x hx y hy hxy hadj ↦ hind hx hy hxy (hp₀_le_C hadj)
  by_cases hclose : ∃ p : { l : List V // l.length = n }, Valid p ∧ p ≠ p₀ ∧ s₀ ∈ candSet p
  · rcases hclose with ⟨p, hp_val, hp_ne, hs₀_cand⟩
    rcases hp_val with ⟨hp_nodup, hp_chain, hp0, hp1, hp_ind_eq, hp_indep⟩
    have hp_len : p.1.length = n := p.2
    rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hs₀_cand
    let C' : SimpleGraph V := pathGraph p.1 ⊔ SimpleGraph.fromEdgeSet {s(lastV p, s₀)}
    let ψ : Fin n ≃ V :=
      { toFun := fun i ↦ p.1[i.val]'(by omega)
        invFun := fun v ↦ ⟨p.1.idxOf v, by
          have := List.idxOf_lt_length_of_mem (mem_list_of_nodup_length hp_nodup hp_len v)
          omega⟩
        left_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hp_nodup i.val (by omega))
        right_inv := fun v ↦ List.getElem_idxOf
          (List.idxOf_lt_length_of_mem (mem_list_of_nodup_length hp_nodup hp_len v)) }
    have hψ_step : ∀ {i j : Fin n}, j = i + 1 → C'.Adj (ψ i) (ψ j) := by
      rintro i j rfl
      simp only [Equiv.coe_fn_mk, ψ]
      by_cases hi : i.val = n - 1
      · refine .inr ?_
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        have h0 : (i + 1).val = 0 := by rw [fin_add_one_eq_zero hn hi, Fin.val_zero]
        have hlast_i : p.1[i.val]'(by omega) = lastV p := by simp only [lastV, hi]
        have hp_zero : p.1[(i + 1).val]'(by omega) = s₀ := by simp only [h0, hp0]
        refine ⟨?_, ?_⟩
        · rw [hlast_i, hp_zero]
        · rw [hlast_i, hp_zero]; exact hs₀_cand.1.ne
      · refine .inl ?_
        rw [pathGraph_adj_iff hp_nodup]
        refine ⟨i.val, by omega, ?_⟩
        simp only [fin_val_add_one_of_ne hn hi]
    have hψ_iso : cycleGraph n ≃g C' :=
      { toEquiv := ψ
        map_rel_iff' := by
          intro i j
          constructor
          · intro hadj
            rcases hadj with hP | hE
            · rw [pathGraph_adj_iff hp_nodup] at hP
              rcases hP with ⟨k, hk, heq⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hik : i.val = k := hp_nodup.getElem_inj_iff.mp h1
                have hjk : j.val = k + 1 := hp_nodup.getElem_inj_iff.mp h2
                have hj_eq : j = i + 1 := Fin.ext (by
                  rw [fin_val_add_one_of_ne hn (by omega), hik, hjk])
                rw [hj_eq]
                exact TauCeti.cycleGraph_adj_add_one hn i
              · have hik : i.val = k + 1 := hp_nodup.getElem_inj_iff.mp h1
                have hjk : j.val = k := hp_nodup.getElem_inj_iff.mp h2
                have hi_eq : i = j + 1 := Fin.ext (by
                  rw [fin_val_add_one_of_ne hn (by omega), hik, hjk])
                rw [hi_eq]
                exact (TauCeti.cycleGraph_adj_add_one hn j).symm
            · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
              rcases hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hi_eq : i.val = n - 1 := hp_nodup.getElem_inj_iff.mp h1
                have hj_eq : j = 0 := Fin.ext (hp_nodup.getElem_inj_iff.mp (h2.trans hp0.symm))
                rw [hj_eq, ← fin_add_one_eq_zero hn hi_eq]
                exact TauCeti.cycleGraph_adj_add_one hn i
              · have hi_eq : i = 0 := Fin.ext (hp_nodup.getElem_inj_iff.mp (h1.trans hp0.symm))
                have hj_eq : j.val = n - 1 := hp_nodup.getElem_inj_iff.mp h2
                rw [hi_eq, ← fin_add_one_eq_zero hn hj_eq]
                exact (TauCeti.cycleGraph_adj_add_one hn j).symm
          · intro hcy
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcy with heq | heq
            · exact hψ_step heq
            · exact (hψ_step heq).symm }
    refine ⟨C', ⟨?_, isHamiltonCycleOn_of_iso_cycleGraph hn hψ_iso⟩, ?_, ?_⟩
    · intro x y hadj
      rcases hadj with hP | hE
      · exact hG₀G (pathGraph_le_of_isChain hp_chain hP)
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hG₀G hs₀_cand.1
        · exact hG₀G hs₀_cand.1.symm
    · intro hCC'
      apply hp_ne
      apply Subtype.ext
      have hP_le_C : pathGraph p.1 ≤ C := by
        rw [← hCC']
        exact le_sup_left
      have hp_chainC : p.1.IsChain C.Adj := by
        rw [isChain_iff_getElem]
        intro k hk
        apply hP_le_C
        rw [pathGraph_adj_iff hp_nodup]
        exact ⟨k, hk, rfl⟩
      have hget_eq : ∀ (k : ℕ) (hk : k < n), p.1[k]'(by omega) = φ ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          cases k with
          | zero =>
            rw [hp0, ← hφ0]
            rfl
          | succ m =>
            cases m with
            | zero =>
              rw [hp1]
              dsimp only [x₁]
              congr 1
              apply Fin.ext
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            | succ r =>
              have hr_eq := ih r (by omega) (by omega)
              have hr1_eq := ih (r + 1) (by omega) (by omega)
              have hadj_r := isChain_iff_getElem.mp hp_chainC (r + 1) (by omega)
              rw [hr1_eq] at hadj_r
              have hcy := φ.map_rel_iff.mp
                (by simpa using hadj_r : C.Adj (φ ⟨r + 1, by omega⟩)
                  (φ (φ.symm (p.1[r + 2]'(by omega)))))
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcy with heq | heq
              · have hfin : (⟨r + 1, by omega⟩ : Fin n) + 1 = ⟨r + 2, hk⟩ :=
                  Fin.ext (fin_val_add_one_of_ne hn (i := ⟨r + 1, by omega⟩) (by simp; omega))
                rw [← hfin, ← heq, φ.apply_symm_apply]
              · have hfin : (⟨r, by omega⟩ : Fin n) + 1 = ⟨r + 1, by omega⟩ :=
                  Fin.ext (fin_val_add_one_of_ne hn (i := ⟨r, by omega⟩) (by simp; omega))
                have hsym_eq : φ.symm (p.1[r + 2]'(by omega)) = ⟨r, by omega⟩ := by
                  calc
                    φ.symm (p.1[r + 2]'(by omega)) =
                        (φ.symm (p.1[r + 2]'(by omega)) + 1) - 1 := (add_sub_cancel_right _ 1).symm
                    _ = ⟨r + 1, by omega⟩ - 1 := by rw [← heq]
                    _ = ⟨r, by omega⟩ := by rw [← hfin, add_sub_cancel_right]
                have hdup : p.1[r + 2]'(by omega) = p.1[r]'(by omega) := by
                  calc
                    p.1[r + 2]'(by omega) = φ (φ.symm (p.1[r + 2]'(by omega))) :=
                      (φ.apply_symm_apply _).symm
                    _ = φ ⟨r, by omega⟩ := by rw [hsym_eq]
                    _ = p.1[r]'(by omega) := hr_eq.symm
                exact absurd (hp_nodup.getElem_inj_iff.mp hdup) (by omega)
      apply List.ext_getElem
      · rw [hp_len, p₀.2]
      · intro k hk1 hk2
        rw [hget_eq k (by omega)]
        simp only [p₀, List.getElem_ofFn]
    · ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.comap_adj]
      have hnotE : ¬ (SimpleGraph.fromEdgeSet {s(lastV p, s₀)}).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        rintro ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩
        · exact hy hs₀
        · exact hx hs₀
      have hP_eq := congrFun (congrFun (congrArg SimpleGraph.Adj hp_ind_eq) ⟨x, hx⟩) ⟨y, hy⟩
      simp only [SimpleGraph.comap_adj] at hP_eq
      constructor
      · rintro (hP | hE)
        · exact hP_eq.mp hP
        · exact absurd hE hnotE
      · intro hCxy
        exact .inl (hP_eq.mpr hCxy)
  · push Not at hclose
    let LVert := { p : { l : List V // l.length = n } // Valid p }
    have hrot_valid : ∀ (P : LVert) (w : V), w ∈ candSet P.1 → w ≠ s₀ →
        let j := P.1.1.idxOf w
        ∃ (hj : j + 1 < n), 2 ≤ j ∧ j + 2 < n ∧
          Valid ⟨rotateList P.1.1 j, (rotateList_length P.1.1 j).trans P.1.2⟩ := by
      intro P w hw_cand hw_ne
      dsimp only
      rcases P with ⟨p, hp_val⟩
      have hp_val' := hp_val
      rcases hp_val with ⟨hp_nodup, hp_chain, hp0, hp1, hp_ind_eq, hp_indep⟩
      have hp_len : p.1.length = n := p.2
      have hlast_prop := hlast_props p hp_val'
      have hwS : w ∈ S := hlast_prop.2.2.2 w hw_cand
      rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hw_cand
      have hw_mem : w ∈ p.1 := mem_list_of_nodup_length hp_nodup hp_len w
      let j := p.1.idxOf w
      change ∃ (hj : j + 1 < n), 2 ≤ j ∧ j + 2 < n ∧
        Valid ⟨rotateList p.1 j, (rotateList_length p.1 j).trans p.2⟩
      have hj_lt : j < p.1.length := List.idxOf_lt_length_of_mem hw_mem
      have hj_get : p.1[j]'hj_lt = w := List.getElem_idxOf hj_lt
      have hj_ne0 : j ≠ 0 := fun h0 ↦ hw_ne (by rw [← hj_get]; simp only [h0, hp0])
      have hj_ne1 : j ≠ 1 := fun h1 ↦ hx₁_notS (by
        have : w = x₁ := by rw [← hj_get]; simp only [h1, hp1]
        rwa [← this])
      have hj_ne_last : j ≠ n - 1 := fun hlast ↦ hw_cand.1.ne (by
        have : w = lastV p := by rw [← hj_get]; simp only [hlast, lastV]
        exact this ▸ rfl)
      have hj_ne_prev : j ≠ n - 2 := by
        intro hprev
        apply hw_cand.2
        have hnb := pathGraph_neighborFinset_last hp_nodup (by omega)
        have hw_eq : w = p.1[p.1.length - 2]'(by omega) := by
          rw [← hj_get]; congr 1; omega
        have hmem : w ∈ (pathGraph p.1).neighborFinset (lastV p) := by
          have hlast_eq : lastV p = p.1[p.1.length - 1]'(by omega) := by simp only [lastV, hp_len]
          rw [hlast_eq, hnb, Finset.mem_singleton]
          exact hw_eq
        exact (mem_neighborFinset (pathGraph p.1) (lastV p) w).mp hmem
      have hj2 : 2 ≤ j := by omega
      have hj_end : j + 2 < n := by omega
      have hnot_adj_rot : ∀ z ∈ S, ¬ (pathGraph (rotateList p.1 j)).Adj (p.1[j]'(by omega)) z := by
        intro z hz hadj
        have hget_rot : (rotateList p.1 j)[j]'(by rw [rotateList_length]; omega) =
            p.1[j]'(by omega) := rotateList_getElem_of_le le_rfl (by omega) _
        have hadj' : (pathGraph (rotateList p.1 j)).Adj
            ((rotateList p.1 j)[j]'(by rw [rotateList_length]; omega)) z := by
          rw [hget_rot]; exact hadj
        rcases (pathGraph_adj_getElem_iff (rotateList_nodup hp_nodup j)
          (by rw [rotateList_length]; omega)).mp hadj' with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [rotateList_getElem_of_gt (Nat.lt_succ_self j)] at hz
          have hidx : p.1.length + j - (j + 1) = n - 1 := by omega
          simp only [hidx] at hz
          exact hlast_prop.1 hz
        · rw [rotateList_getElem_of_le (by omega) (by omega)] at hz
          have hadj_prev : (pathGraph p.1).Adj (p.1[j - 1]'(by omega)) (p.1[j]'(by omega)) := by
            rw [pathGraph_adj_iff hp_nodup]
            refine ⟨j - 1, by omega, ?_⟩
            have hidx : j - 1 + 1 = j := by omega
            simp only [hidx]
          have hne_prev : p.1[j - 1]'(by omega) ≠ p.1[j]'(by omega) := fun h ↦
            absurd (hp_nodup.getElem_inj_iff.mp h) (by omega)
          exact hp_indep hz (hj_get ▸ hwS) hne_prev hadj_prev
      refine ⟨by omega, hj2, hj_end, rotateList_nodup hp_nodup j, ?_, ?_, ?_, ?_, ?_⟩
      · refine rotateList_isChain (fun _ _ h ↦ h.symm) hp_chain (by omega) ?_
        rw [hj_get]
        have hlast_eq : p.1[p.1.length - 1]'(by omega) = lastV p := by simp only [lastV, hp_len]
        rw [hlast_eq]
        exact hw_cand.1.symm
      · rw [rotateList_getElem_of_le (by omega) (by omega)]; exact hp0
      · rw [rotateList_getElem_of_le (by omega) (by omega)]; exact hp1
      · ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [SimpleGraph.comap_adj]
        have hx_ne : x ≠ p.1[j]'(by omega) := fun h ↦ hx (h ▸ hj_get ▸ hwS)
        have hy_ne : y ≠ p.1[j]'(by omega) := fun h ↦ hy (h ▸ hj_get ▸ hwS)
        have hrot_adj := pathGraph_rotateList_adj_iff hp_nodup (j := j) (by omega) hx_ne hy_ne
        have heq := congrFun (congrFun (congrArg SimpleGraph.Adj hp_ind_eq) ⟨x, hx⟩) ⟨y, hy⟩
        simp only [SimpleGraph.comap_adj] at heq
        exact hrot_adj.trans (iff_of_eq heq)
      · intro x hx y hy hxy hadj
        by_cases hxp : x = p.1[j]'(by omega)
        · exact hnot_adj_rot y hy (hxp ▸ hadj)
        · by_cases hyp : y = p.1[j]'(by omega)
          · exact hnot_adj_rot x hx (hyp ▸ hadj.symm)
          · rw [pathGraph_rotateList_adj_iff hp_nodup (j := j) (by omega) hxp hyp] at hadj
            exact hp_indep hx hy hxy hadj
    let lollipop : SimpleGraph LVert :=
      { Adj := fun P Q ↦ P ≠ Q ∧ ∃ w ∈ candSet P.1, w ≠ s₀ ∧
          ∃ (j : ℕ) (hj : j < n), P.1.1[j]'(by rw [P.1.2]; exact hj) = w ∧
            Q.1.1 = rotateList P.1.1 j
        symm := ⟨by
          intro P Q ⟨hPQ, w, hw_cand, hw_ne, j, hj, hj_get, hQ_eq⟩
          have hp_nodup := P.2.1
          have hp_len : P.1.1.length = n := P.1.2
          have hj_idx : P.1.1.idxOf w = j := by
            rw [← hj_get]
            exact List.Nodup.idxOf_getElem hp_nodup j (by omega)
          rcases hrot_valid P w hw_cand hw_ne with ⟨_, hj2, hj_end, _⟩
          rw [hj_idx] at hj2 hj_end
          have hP_eq : P.1.1 = rotateList Q.1.1 j := by
            rw [hQ_eq, rotateList_involutive (by omega)]
          have hQj : Q.1.1[j]'(by rw [Q.1.2]; exact hj) = w := by
            simp only [hQ_eq]
            rw [rotateList_getElem_of_le le_rfl (by omega), hj_get]
          have hlastQ : lastV Q.1 = P.1.1[j + 1]'(by omega) := by
            simp only [lastV, hQ_eq]
            rw [rotateList_getElem_of_gt (by omega)]
            congr 1; omega
          have hw_candQ : w ∈ candSet Q.1 := by
            rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset]
            refine ⟨?_, ?_⟩
            · have h_adj0 : G₀.Adj (P.1.1[j]'(by omega)) (P.1.1[j + 1]'(by omega)) :=
                pathGraph_le_of_isChain P.2.2.1
                  (by rw [pathGraph_adj_iff hp_nodup]; exact ⟨j, by omega, rfl⟩)
              have h_adj : G₀.Adj w (P.1.1[j + 1]'(by omega)) := by
                convert h_adj0 using 2
                exact hj_get.symm
              rw [hlastQ]
              exact h_adj.symm
            · intro hadjQ
              have hq_nodup := Q.2.1
              have hq_len : Q.1.1.length = n := Q.1.2
              have hnbQ := pathGraph_neighborFinset_last hq_nodup (by omega)
              have hlastQ_eq : lastV Q.1 = Q.1.1[Q.1.1.length - 1]'(by omega) := by
                simp only [lastV, hq_len]
              have hw_in : w ∈ (pathGraph Q.1.1).neighborFinset (lastV Q.1) :=
                (mem_neighborFinset (pathGraph Q.1.1) (lastV Q.1) w).mpr hadjQ
              rw [hlastQ_eq, hnbQ, Finset.mem_singleton] at hw_in
              have hrot_len : (rotateList P.1.1 j).length = n :=
                (rotateList_length P.1.1 j).trans hp_len
              have hq_prev : Q.1.1[Q.1.1.length - 2]'(by omega) =
                  P.1.1[j + 2]'(by rw [hp_len]; omega) := by
                have hget_rot : (rotateList P.1.1 j)[n - 2]'(by rw [hrot_len]; omega) =
                    P.1.1[j + 2]'(by rw [hp_len]; omega) := by
                  rw [rotateList_getElem_of_gt (by omega)]
                  congr 1; omega
                have hQ_get : Q.1.1[Q.1.1.length - 2]'(by omega) =
                    (rotateList P.1.1 j)[n - 2]'(by rw [hrot_len]; omega) := by
                  have hidx_eq : Q.1.1.length - 2 = n - 2 := by rw [hq_len]
                  simp only [hQ_eq]
                  congr 1
                  rw [hrot_len]
                exact hQ_get.trans hget_rot
              have hw_eq : P.1.1[j]'(by rw [hp_len]; exact hj) =
                  P.1.1[j + 2]'(by rw [hp_len]; omega) :=
                hj_get.trans (hw_in.trans hq_prev)
              exact absurd (hp_nodup.getElem_inj_iff.mp hw_eq) (by omega)
          exact ⟨hPQ.symm, w, hw_candQ, hw_ne, j, hj, hQj, hP_eq⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hdeg_lollipop : ∀ P : LVert, lollipop.degree P = ((candSet P.1).erase s₀).card := by
      intro P
      have hlenP : P.1.1.length = n := P.1.2
      let step : V → LVert := fun w ↦
        if hw : w ∈ candSet P.1 ∧ w ≠ s₀ then
          ⟨⟨rotateList P.1.1 (P.1.1.idxOf w),
            (rotateList_length P.1.1 _).trans P.1.2⟩,
            (hrot_valid P w hw.1 hw.2).2.2.2⟩
        else P
      have hstep_val : ∀ w (hw1 : w ∈ candSet P.1) (hw2 : w ≠ s₀),
          (step w).1.1 = rotateList P.1.1 (P.1.1.idxOf w) := by
        intro w hw1 hw2
        dsimp only [step]
        by_cases hw : w ∈ candSet P.1 ∧ w ≠ s₀
        · simp [hw]
        · exact False.elim (hw ⟨hw1, hw2⟩)
      have hnb_eq : lollipop.neighborFinset P = ((candSet P.1).erase s₀).image step := by
        ext Q
        rw [mem_neighborFinset, Finset.mem_image]
        constructor
        · rintro ⟨hPQ, w, hw_cand, hw_ne, j, hj, hj_get, hQ_eq⟩
          refine ⟨w, Finset.mem_erase.mpr ⟨hw_ne, hw_cand⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          rw [hstep_val w hw_cand hw_ne]
          have hj_idx : P.1.1.idxOf w = j := by
            rw [← hj_get]; exact List.Nodup.idxOf_getElem P.2.1 j (by omega)
          rw [hj_idx, ← hQ_eq]
        · rintro ⟨w, hw_er, rfl⟩
          rw [Finset.mem_erase] at hw_er
          rcases hw_er with ⟨hw_ne, hw_cand⟩
          rcases hrot_valid P w hw_cand hw_ne with ⟨hj_lt, _, hj_end, _⟩
          have hw_mem : w ∈ P.1.1 := mem_list_of_nodup_length P.2.1 hlenP w
          have hidx_lt : P.1.1.idxOf w < P.1.1.length := List.idxOf_lt_length_of_mem hw_mem
          have hidx_get : P.1.1[P.1.1.idxOf w]'hidx_lt = w := List.getElem_idxOf hidx_lt
          have hne_step : P ≠ step w := by
            intro heq
            have hlist := congrArg (fun X : LVert ↦ X.1.1[n - 1]'(by rw [X.1.2]; omega)) heq
            simp only [hstep_val w hw_cand hw_ne] at hlist
            rw [rotateList_getElem_of_gt (by omega)] at hlist
            have hidx_last : P.1.1.length + P.1.1.idxOf w - (n - 1) =
                P.1.1.idxOf w + 1 := by omega
            simp only [hidx_last] at hlist
            exact absurd (P.2.1.getElem_inj_iff.mp hlist) (by omega)
          exact ⟨hne_step, w, hw_cand, hw_ne, P.1.1.idxOf w, by omega, hidx_get,
            hstep_val w hw_cand hw_ne⟩
      have hinj : Set.InjOn step ↑((candSet P.1).erase s₀) := by
        intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe, Finset.mem_erase] at hw₁ hw₂
        rcases hrot_valid P w₁ hw₁.2 hw₁.1 with ⟨_, _, hj1_end, _⟩
        rcases hrot_valid P w₂ hw₂.2 hw₂.1 with ⟨_, _, hj2_end, _⟩
        have hlast := congrArg (fun X : LVert ↦ X.1.1[n - 1]'(by rw [X.1.2]; omega)) heq
        simp only [hstep_val w₁ hw₁.2 hw₁.1, hstep_val w₂ hw₂.2 hw₂.1] at hlast
        rw [rotateList_getElem_of_gt (by omega), rotateList_getElem_of_gt (by omega)] at hlast
        have hidx1 : P.1.1.length + P.1.1.idxOf w₁ - (n - 1) = P.1.1.idxOf w₁ + 1 := by omega
        have hidx2 : P.1.1.length + P.1.1.idxOf w₂ - (n - 1) = P.1.1.idxOf w₂ + 1 := by omega
        simp only [hidx1, hidx2] at hlast
        have hidx_eq : P.1.1.idxOf w₁ = P.1.1.idxOf w₂ := by
          have := P.2.1.getElem_inj_iff.mp hlast; omega
        have hw₁_mem := mem_list_of_nodup_length P.2.1 hlenP w₁
        have hw₂_mem := mem_list_of_nodup_length P.2.1 hlenP w₂
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hw₁_mem),
          ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hw₂_mem)]
        simp only [hidx_eq]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_image_of_injOn hinj]
    let P₀ : LVert := ⟨p₀, hp₀_valid⟩
    have hP₀_cand : s₀ ∈ candSet p₀ := by
      rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset]
      refine ⟨?_, ?_⟩
      · have hlast₀ : lastV p₀ = x₀ := by
          simp only [lastV, p₀, List.getElem_ofFn, x₀]
          congr 1
          exact Fin.ext (fin_val_neg_one hn).symm
        rw [hlast₀]
        exact hCG₀ hadj_s₀_x₀.symm
      · intro hadj
        have hlast_eq : lastV p₀ = p₀.1[p₀.1.length - 1]'(by omega) := by simp only [lastV, p₀.2]
        have hnb := pathGraph_neighborFinset_last hp₀_nodup (by omega)
        have hmem : s₀ ∈ (pathGraph p₀.1).neighborFinset (lastV p₀) :=
          (mem_neighborFinset (pathGraph p₀.1) (lastV p₀) s₀).mpr hadj
        rw [hlast_eq, hnb, Finset.mem_singleton] at hmem
        simp only [p₀, List.getElem_ofFn] at hmem
        have hmem' : φ 0 = φ ⟨p₀.1.length - 2, by omega⟩ := hφ0.trans hmem
        have hval := congrArg Fin.val (φ.injective hmem')
        simp only [p₀.2, Fin.val_zero] at hval
        omega
    have hdeg_P₀ : lollipop.degree P₀ = 1 := by
      rw [hdeg_lollipop P₀]
      have hcard := (hlast_props p₀ hp₀_valid).2.2.1
      rw [Finset.card_erase_of_mem hP₀_cand, hcard]
    have hdeg_other : ∀ P : LVert, P ≠ P₀ → lollipop.degree P = 2 := by
      intro P hne
      rw [hdeg_lollipop P]
      have hnot_s₀ : s₀ ∉ candSet P.1 := hclose P.1 P.2 (fun h ↦ hne (Subtype.ext h))
      rw [Finset.erase_eq_of_notMem hnot_s₀]
      exact (hlast_props P.1 P.2).2.2.1
    have hsum_even : ∑ P : LVert, lollipop.degree P = 2 * lollipop.edgeFinset.card :=
      lollipop.sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ P₀)] at hsum_even
    have hsum_rest : ∑ P ∈ Finset.univ.erase P₀, lollipop.degree P =
        ∑ _P ∈ Finset.univ.erase P₀, 2 :=
      Finset.sum_congr rfl fun P hP ↦ hdeg_other P (Finset.ne_of_mem_erase hP)
    rw [hdeg_P₀, hsum_rest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ, smul_eq_mul] at hsum_even
    omega

/-- **Neighborhood preservation for Lemma 3**: if in addition
$S \subseteq (B' \cup N_C(B'))^c$, then the second Hamilton cycle $C'$ satisfies
$C'.\mathrm{Adj}\;v\;u \leftrightarrow C.\mathrm{Adj}\;v\;u$ for every $v \in B'$ and every
$u \in V(G)$. -/
theorem thomassen_second_hamilton_cycle_adj {V : Type*} [Finite V] {G C : SimpleGraph V}
    (hC : IsHamiltonCycle G C) {S B' : Set V} (hSne : S.Nonempty) (hind : C.IsIndepSet S)
    (hdom : DominatesIn (G \ C) S (setNeighborSet C S))
    (hsub : S ⊆ (B' ∪ setNeighborSet C B')ᶜ) :
    ∃ C' : SimpleGraph V, IsHamiltonCycle G C' ∧ C' ≠ C ∧ C'.induce Sᶜ = C.induce Sᶜ ∧
      ∀ v ∈ B', ∀ u : V, C'.Adj v u ↔ C.Adj v u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases thomassen_second_hamilton_cycle hC hSne hind hdom with ⟨C', hC', hne, hind_eq⟩
  refine ⟨C', hC', hne, hind_eq, fun v hv u ↦ ?_⟩
  have hv_notS : v ∉ S := fun hvS ↦ (hsub hvS) (.inl hv)
  have hregC : C.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC.2).2
  have hregC' : C'.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC'.2).2
  have hnb_sub : C.neighborFinset v ⊆ C'.neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    have hw_notS : w ∉ S := fun hwS ↦
      (hsub hwS) (.inr (mem_setNeighborSet_iff.mpr ⟨v, hv, hw⟩))
    have heq := congrFun (congrFun (congrArg SimpleGraph.Adj hind_eq)
      ⟨v, hv_notS⟩) ⟨w, hw_notS⟩
    exact (by simpa using heq.mpr hw)
  have hnb_eq : C.neighborFinset v = C'.neighborFinset v := by
    refine Finset.eq_of_subset_of_card_le hnb_sub ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hregC v, hregC' v]
  rw [← mem_neighborFinset, ← mem_neighborFinset, hnb_eq]

end SecondHamiltonCycle

end Papers.arxiv_2605_11288

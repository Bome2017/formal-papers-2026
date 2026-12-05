module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorted Degree Sequences and Chvátal's Six-Vertex Hamilton Path Criterion

This module formalizes Lemma A.1 from Appendix A of
Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`) under standard Lean axioms, stated directly on
Mathlib's canonical Hamiltonian walk predicate `SimpleGraph.Walk.IsHamiltonian` and proved via
`SimpleGraph.isHamiltonian_of_chvatal` (`PaperLib.Combinatorics.SimpleGraph.Hamiltonian`):

1. **Canonical Hamiltonian walk equivalence**: `exists_isHamiltonian_walk_iff_equiv_fin`,
   relating `∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian` to vertex enumerations
   `Fin (Fintype.card V) ≃ V` on nonempty finite vertex types.
2. **Sorted degree sequence**: `sortedDegrees`, `length_sortedDegrees`, `sorted_sortedDegrees`,
   and `sum_sortedDegrees`.
3. **Six-vertex Chvátal criterion for Hamilton paths**: `hasHamiltonPath_of_chvatal_six`,
   deducing a canonical Hamiltonian walk in `G` by applying `SimpleGraph.isHamiltonian_of_chvatal`
   to the cone graph `Option V` over `G`.

## Main declarations

- `Papers.arxiv_2606_22828.exists_isHamiltonian_walk_iff_equiv_fin`
- `Papers.arxiv_2606_22828.sortedDegrees`, `Papers.arxiv_2606_22828.length_sortedDegrees`,
  `Papers.arxiv_2606_22828.sorted_sortedDegrees`, `Papers.arxiv_2606_22828.sum_sortedDegrees`
- `Papers.arxiv_2606_22828.hasHamiltonPath_of_chvatal_six`

## Source correspondence

- `main.tex` (`\label{LEM:appendix-path-chvatal}`, L1631–1658):
  `sortedDegrees` and `hasHamiltonPath_of_chvatal_six`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

/-! ### 1. Equivalence between `SimpleGraph.Walk.IsHamiltonian` and vertex enumerations -/

private lemma exists_walk_of_adj_seq {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (φ : Fin N → V)
    (hφ : ∀ i : ℕ, (hi : i + 1 < N) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩)) :
    ∀ k : ℕ, (hk : k < N) →
      ∃ p : G.Walk (φ ⟨0, by omega⟩) (φ ⟨k, hk⟩),
        p.length = k ∧
        p.support = (List.finRange (k + 1)).map (fun j ↦ φ ⟨j.1, by omega⟩)
  | 0, hk => ⟨.nil, rfl, by simp [List.finRange_succ]⟩
  | k + 1, hk => by
    obtain ⟨p, hlen, hsupp⟩ := exists_walk_of_adj_seq φ hφ k (by omega)
    have hadj : G.Adj (φ ⟨k, by omega⟩) (φ ⟨k + 1, hk⟩) := hφ k hk
    refine ⟨p.concat hadj, by simp [hlen], ?_⟩
    rw [SimpleGraph.Walk.support_concat, hsupp, List.finRange_succ_last (n := k + 1),
      List.map_append, List.map_map, List.map_singleton]
    rfl

/-- On any nonempty finite vertex type (`1 ≤ Fintype.card V`), existence of a canonical Mathlib
Hamiltonian walk (`SimpleGraph.Walk.IsHamiltonian`) is equivalent to existence of a bijection
`φ : Fin (Fintype.card V) ≃ V` with consecutive vertices adjacent in `G`. -/
theorem exists_isHamiltonian_walk_iff_equiv_fin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 1 ≤ Fintype.card V) :
    (∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) ↔
      ∃ φ : Fin (Fintype.card V) ≃ V,
        ∀ i : ℕ, (hi : i + 1 < Fintype.card V) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩) := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hplen : p.length = Fintype.card V - 1 :=
      (SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp hp).2
    have hsupp_len : p.support.length = Fintype.card V := by
      rw [SimpleGraph.Walk.length_support, hplen]; omega
    let f : Fin (Fintype.card V) → V := fun i ↦ p.support[i.1]'(by omega)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hnd := hp.isPath.support_nodup
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hf_bij, fun i hi ↦ ?_⟩
    have hi_lt : i < p.length := by omega
    have hadj := p.adj_getVert_succ hi_lt
    rwa [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
      SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hadj
  · rintro ⟨φ, hφ⟩
    let N := Fintype.card V
    obtain ⟨p, hlen, hsupp⟩ := exists_walk_of_adj_seq (G := G) (N := N) φ hφ (N - 1) (by omega)
    have hnd : p.support.Nodup := by
      rw [hsupp]
      refine (List.nodup_finRange _).map fun i j hij ↦ ?_
      have hval := congrArg Fin.val (φ.injective hij)
      exact Fin.ext hval
    have hpath : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr hnd
    exact ⟨φ ⟨0, by omega⟩, φ ⟨N - 1, by omega⟩, p,
      SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hpath, hlen⟩⟩

/-! ### 2. Sorted degree sequence -/

/-- The nondecreasing degree sequence of a finite simple graph `G`. -/
def sortedDegrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List ℕ :=
  ((Finset.univ : Finset V).val.map (fun v ↦ G.degree v)).sort (· ≤ ·)

/-- Definitional unfolding of `sortedDegrees G`. -/
lemma sortedDegrees_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    sortedDegrees G = ((Finset.univ : Finset V).val.map (fun v ↦ G.degree v)).sort (· ≤ ·) := by
  rfl

/-- The length of `sortedDegrees G` equals the number of vertices `Fintype.card V`. -/
@[simp, grind =] theorem length_sortedDegrees {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sortedDegrees G).length = Fintype.card V := by
  rw [sortedDegrees_def, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- The list `sortedDegrees G` is sorted in nondecreasing order. -/
theorem sorted_sortedDegrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (sortedDegrees G).Pairwise (· ≤ ·) := by
  rw [sortedDegrees_def]
  exact Multiset.pairwise_sort _ _

/-- Handshaking identity for `sortedDegrees G`: its sum is twice the number of edges of `G`. -/
theorem sum_sortedDegrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (sortedDegrees G).sum = 2 * #G.edgeFinset := by
  have hcoe : (↑(sortedDegrees G) : Multiset ℕ) =
      (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) := by
    rw [sortedDegrees_def]
    exact Multiset.sort_eq _ _
  have hsum : (sortedDegrees G).sum = ∑ v : V, G.degree v := by
    rw [← Multiset.sum_coe, hcoe, Finset.sum_eq_multiset_sum]
  rw [hsum, G.sum_degrees_eq_twice_card_edges]

private lemma exists_degreeSortEquiv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : Fin (Fintype.card V) ≃ V,
      Monotone (fun i ↦ G.degree (π i)) ∧
        sortedDegrees G = List.ofFn (fun i ↦ G.degree (π i)) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree (e₀ i)
  let π : Fin (Fintype.card V) ≃ V := (Tuple.sort f).trans e₀
  have hmono : Monotone (fun i ↦ G.degree (π i)) := Tuple.monotone_sort f
  refine ⟨π, hmono, ?_⟩
  have hperm : (sortedDegrees G).Perm (List.ofFn (fun i ↦ G.degree (π i))) := by
    rw [← Multiset.coe_eq_coe, sortedDegrees_def, Multiset.sort_eq]
    have h1 : (↑(List.ofFn (fun i ↦ G.degree (π i))) : Multiset ℕ) =
        (Finset.univ : Finset (Fin (Fintype.card V))).val.map (fun i ↦ G.degree (π i)) := by
      have hfin : (Finset.univ : Finset (Fin (Fintype.card V))).val =
          ↑(List.finRange (Fintype.card V)) := rfl
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    rw [h1]
    have hmap : (Finset.univ : Finset (Fin (Fintype.card V))).map π.toEmbedding = Finset.univ := by
      ext x; simp
    rw [← hmap, Finset.map_val, Multiset.map_map]
    rfl
  exact hperm.eq_of_pairwise' (sorted_sortedDegrees G) hmono.sortedLE_ofFn.pairwise

private lemma sortedDegrees_getD_le_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {idx : ℕ} (hidx : idx < Fintype.card V) (d : ℕ) :
    (sortedDegrees G).getD idx 0 ≤ d ↔
      idx + 1 ≤ #((Finset.univ : Finset V).filter fun v ↦ G.degree v ≤ d) := by
  obtain ⟨π, hmono, hsort⟩ := exists_degreeSortEquiv G
  have hget : (sortedDegrees G).getD idx 0 = G.degree (π ⟨idx, hidx⟩) := by
    rw [hsort, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some, List.getElem_ofFn]
  rw [hget, ← Tuple.lt_card_le_iff_apply_le_of_monotone hmono]
  have hcard : #{i : Fin (Fintype.card V) | G.degree (π i) ≤ d} =
      #((Finset.univ : Finset V).filter fun v ↦ G.degree v ≤ d) := by
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ π.injective h)
      (fun v hv ↦ ⟨π.symm v, ?_, π.apply_symm_apply v⟩)
    · simpa using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [π.apply_symm_apply]
      exact hv
  rw [hcard]
  change idx < _ ↔ idx + 1 ≤ _
  omega

/-! ### 3. Cone graph and six-vertex Chvátal criterion -/

private def coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := Option.casesOn a (Option.casesOn b False fun _ ↦ True)
    fun x ↦ Option.casesOn b True fun y ↦ G.Adj x y
  symm.symm a b := by cases a <;> cases b <;> simp [G.adj_comm]
  loopless.irrefl a := by cases a <;> simp

private instance instDecidableRelConeGraph {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (coneGraph G).Adj := fun a b ↦
  Option.casesOn a (Option.casesOn b (isFalse not_false) fun _ ↦ isTrue trivial)
    fun x ↦ Option.casesOn b (isTrue trivial) fun y ↦ inferInstanceAs (Decidable (G.Adj x y))

private lemma degree_coneGraph_none {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (coneGraph G).degree none = Fintype.card V := by
  classical
  have heq : (coneGraph G).neighborFinset none =
      (Finset.univ : Finset V).map ⟨Option.some, Option.some_injective V⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [coneGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ]

private lemma degree_coneGraph_some {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (coneGraph G).degree (some v) = G.degree v + 1 := by
  classical
  have heq : (coneGraph G).neighborFinset (some v) =
      insert none ((G.neighborFinset v).map ⟨Option.some, Option.some_injective V⟩) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [coneGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
    Finset.card_insert_of_notMem (by simp), Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma lift_coneGraph_walk {V : Type*} {G : SimpleGraph V} {a b : Option V}
    (w : (coneGraph G).Walk a b) (hw : none ∉ w.support) :
    ∃ (u v : V) (_ : a = some u) (_ : b = some v) (p : G.Walk u v),
      p.support.map Option.some = w.support := by
  induction w with
  | @nil a =>
    cases a with
    | none => exact (hw (by simp)).elim
    | some u => exact ⟨u, u, rfl, rfl, .nil, rfl⟩
  | @cons a _ _ hadj w' ih =>
    have ha_ne : a ≠ none := fun h ↦ hw (by simp [h])
    obtain ⟨u₀, v, rfl, rfl, p', hp'⟩ := ih fun h ↦ hw (by simp [h])
    cases a with
    | none => exact (ha_ne rfl).elim
    | some u =>
      have hadj' : G.Adj u u₀ := hadj
      exact ⟨u, v, rfl, rfl, .cons hadj' p', by
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hp']⟩

private lemma exists_isHamiltonian_walk_of_isHamiltonian_coneGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V)
    (hH : (coneGraph G).IsHamiltonian) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  have : Nontrivial (Option V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_option]; omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle none
  have hpath_tail := hc.isCycle.isPath_tail
  have hlen_c : c.length = Fintype.card V + 1 := by rw [hc.length_eq, Fintype.card_option]
  let q := c.tail.dropLast
  have hlen_q : q.length = Fintype.card V - 1 := by
    simp only [q, SimpleGraph.Walk.length_dropLast, SimpleGraph.Walk.length_tail, hlen_c]; omega
  have hnone_not_mem : none ∉ q.support := fun hmem ↦ by
    have h1 : ¬ c.tail.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail, hlen_c]; omega
    have hnd := hpath_tail.support_nodup
    rw [← c.tail.support_dropLast_concat h1, List.nodup_append'] at hnd
    exact hnd.2.2 hmem (List.mem_singleton_self none)
  obtain ⟨u, v, _, _, p, hp_supp⟩ := lift_coneGraph_walk q hnone_not_mem
  have hp_path := (SimpleGraph.Walk.isPath_def p).mpr
    (List.Nodup.of_map Option.some (hp_supp.symm ▸ hpath_tail.dropLast.support_nodup))
  have hp_len : p.length = Fintype.card V - 1 := by
    have hls := congrArg List.length hp_supp
    rw [List.length_map, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hls
    omega
  exact ⟨u, v, p, SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

/-- **Lemma A.1**: if `G` is a simple graph on `6` vertices
and for each `k ∈ {1, 2, 3}` either `d_k ≥ k` or `d_{7 - k} ≥ 6 - k` in the nondecreasing degree
sequence `sortedDegrees G`, then `G` admits a Hamiltonian path
(`∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`). -/
theorem hasHamiltonPath_of_chvatal_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hdeg : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk3 : k ≤ 3) →
      (sortedDegrees G)[k - 1]'(by rw [length_sortedDegrees, hV]; omega) ≥ k ∨
        (sortedDegrees G)[6 - k]'(by rw [length_sortedDegrees, hV]; omega) ≥ 6 - k) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  have hcard : Fintype.card (Option V) = 7 := by rw [Fintype.card_option, hV]
  have hcone_le : ∀ idx c : ℕ, (hidx : idx < 6) → c ≤ 5 →
      ((sortedDegrees (coneGraph G)).getD idx 0 ≤ c ↔
        c ≠ 0 ∧ (sortedDegrees G)[idx]'(by rw [length_sortedDegrees, hV]; omega) ≤ c - 1) := by
    intro idx c hidx hc
    rw [sortedDegrees_getD_le_iff (coneGraph G) (by omega) c]
    by_cases hc0 : c = 0
    · subst hc0
      have hemp : ((Finset.univ : Finset (Option V)).filter fun x ↦
          (coneGraph G).degree x ≤ 0) = ∅ := by
        ext x
        cases x with
        | none => simp [degree_coneGraph_none, hV]
        | some v => simp [degree_coneGraph_some]
      rw [hemp, Finset.card_empty]
      omega
    · have hbij : #((Finset.univ : Finset (Option V)).filter fun x ↦
            (coneGraph G).degree x ≤ c) =
          #((Finset.univ : Finset V).filter fun v ↦ G.degree v ≤ c - 1) := by
        refine Finset.card_bij (fun x hx ↦ x.get (by
            cases x with
            | none =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                degree_coneGraph_none, hV] at hx
              omega
            | some _ => rfl))
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun v hv ↦ ?_)
        · cases x with
          | none =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              degree_coneGraph_none, hV] at hx
            omega
          | some v =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              degree_coneGraph_some] at hx ⊢
            change G.degree v ≤ c - 1
            omega
        · cases x₁ with
          | none =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              degree_coneGraph_none, hV] at hx₁
            omega
          | some v₁ =>
            cases x₂ with
            | none =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                degree_coneGraph_none, hV] at hx₂
              omega
            | some v₂ => simpa using h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨some v, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_coneGraph_some]
          omega
      rw [hbij, ← sortedDegrees_getD_le_iff G (by omega) (c - 1),
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_sortedDegrees, hV]; omega), Option.getD_some]
      exact ⟨fun h ↦ ⟨hc0, h⟩, fun h ↦ h.2⟩
  refine exists_isHamiltonian_walk_of_isHamiltonian_coneGraph (by omega) ?_
  obtain ⟨π, hmono, hsort⟩ := exists_degreeSortEquiv (coneGraph G)
  let π7 : Fin 7 ≃ Option V := (finCongr hcard.symm).trans π
  have hmono7 : Monotone (fun j : Fin 7 ↦ (coneGraph G).degree (π7 j)) :=
    fun i j hij ↦ hmono (by simpa [π7] using hij)
  have hget7 : ∀ j : Fin 7,
      (coneGraph G).degree (π7 j) = (sortedDegrees (coneGraph G)).getD j.1 0 := fun j ↦ by
    have hj : j.1 < Fintype.card (Option V) := by omega
    rw [hsort, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj),
      Option.getD_some, List.getElem_ofFn]
    rfl
  refine SimpleGraph.isHamiltonian_of_chvatal π7 (by omega) hmono7 fun k hk_lt hk_le ↦ ?_
  have hk3 : k.1 + 1 ≤ 3 := by omega
  rcases hdeg (k.1 + 1) (by omega) hk3 with hleft | hright
  · rw [hget7 k] at hk_le
    have hcontra := (hcone_le k.1 (k.1 + 1) (by omega) (by omega)).mp hk_le
    have hle_k : (sortedDegrees G)[k.1]'(by rw [length_sortedDegrees, hV]; omega) ≤ k.1 :=
      hcontra.2
    simp only [Nat.add_sub_cancel] at hleft
    omega
  · rw [hget7 ⟨7 - 2 - k.1, _⟩]
    by_contra! hlt
    have h5 : 7 - 2 - k.1 = 5 - k.1 := by omega
    have hle : (sortedDegrees (coneGraph G)).getD (5 - k.1) 0 ≤ 5 - k.1 := by
      have hlt' : (sortedDegrees (coneGraph G)).getD (5 - k.1) 0 < 7 - (k.1 + 1) := by
        simpa [h5] using hlt
      omega
    have hcontra := (hcone_le (5 - k.1) (5 - k.1) (by omega) (by omega)).mp hle
    have hle5 :
        (sortedDegrees G)[5 - k.1]'(by rw [length_sortedDegrees, hV]; omega) ≤ 5 - k.1 - 1 :=
      hcontra.2
    have hidx : 6 - (k.1 + 1) = 5 - k.1 := by omega
    simp only [hidx] at hright
    omega

end Papers.arxiv_2606_22828

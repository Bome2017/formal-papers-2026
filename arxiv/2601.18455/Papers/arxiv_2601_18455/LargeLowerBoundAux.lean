module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Partition

import Mathlib.Tactic.FinCases

/-!
# Auxiliary Structural Lemmas for the Large-Order Berge-$K_4$ Lower Bound

Internal helper lemmas supporting `Papers.arxiv_2601_18455.LargeLowerBound` for Section 3.2 of
`arXiv:2601.18455v1` (`saturation_numbers_for_Berge_K4-260126.tex`, lines 473–517) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Shared Finset, degree, and hypergraph helpers -/

section SharedHelpers

/-- Three pairwise distinct elements form a `Finset` of cardinality `3`. -/
private lemma card_triple_eq {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

/-- Two distinct elements belonging to `{a, b}` match `(a, b)` or `(b, a)`. -/
lemma pair_ne_mem_cases {α : Type*} {u v a b : α} (huv : u ≠ v)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp

/-- Two distinct incident hyperedges at a degree-`2` vertex form its full `incEdges`. -/
lemma incEdges_pair_eq {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    (hv : H.degree v = 2) (e₁ e₂ : Finset V) (h1 : e₁ ∈ H.incEdges v)
    (h2 : e₂ ∈ H.incEdges v) (hne : e₁ ≠ e₂) : H.incEdges v = {e₁, e₂} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    (by rw [← degree_def, hv, card_pair hne])).symm

/-- Three pairwise distinct incident hyperedges at a degree-`3` vertex form its full `incEdges`. -/
lemma incEdges_triple_eq {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    (hv : H.degree v = 3) (e₁ e₂ e₃ : Finset V) (h1 : e₁ ∈ H.incEdges v)
    (h2 : e₂ ∈ H.incEdges v) (h3 : e₃ ∈ H.incEdges v)
    (d12 : e₁ ≠ e₂) (d13 : e₁ ≠ e₃) (d23 : e₂ ≠ e₃) : H.incEdges v = {e₁, e₂, e₃} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨h1, insert_subset_iff.mpr ⟨h2, singleton_subset_iff.mpr h3⟩⟩)
    (by rw [← degree_def, hv, card_triple_eq d12 d13 d23])).symm

/-- Extracts the third vertex of a `3`-edge containing two distinct vertices `a ≠ b`. -/
lemma edge_split_third {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ H.edges) {a b : V} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ c ∈ e ∧ {a, b, c} = e := by
  have hc1 : #((e.erase a).erase b) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, H.edge_card e he]
  rcases card_eq_one.mp hc1 with ⟨c, hc⟩
  have hm : c ∈ (e.erase a).erase b := hc ▸ mem_singleton_self c
  exact ⟨c, (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1,
    (mem_erase.mp (mem_erase.mp hm).2).2,
    by rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), hc]⟩

/-- In a Berge-$K_4$-saturated `3`-graph, if all three pairs of `{a, b, c}` are bad, then
`{a, b, c}` is a hyperedge. -/
lemma edge_of_all_bad {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (h1 : IsBadPair H a b) (h2 : IsBadPair H b c) (h3 : IsBadPair H a c) :
    {a, b, c} ∈ H.edges := by_contra fun hn ↦ by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hn with g | g | g
  exacts [h1.not_isGoodPair g, h2.not_isGoodPair g, h3.not_isGoodPair g]

/-- In a Berge-$K_4$-saturated `3`-graph, if `{a, b, c}` is not a hyperedge and `(a, b)`, `(a, c)`
are bad, then `(b, c)` is good. -/
lemma isGood_mid {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hnot : {a, b, c} ∉ H.edges) (h1 : IsBadPair H a b)
    (h2 : IsBadPair H a c) : IsGoodPair H b c := by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hnot with g | g | g
  exacts [absurd g h1.not_isGoodPair, g, absurd g h2.not_isGoodPair]

/-- Vertices in `vertA H` and `vertX H` are distinct. -/
lemma ne_AX {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {a x : V}
    (ha : a ∈ vertA H) (hx : x ∈ vertX H) : a ≠ x :=
  fun h ↦ disjoint_left.mp (disjoint_vertX_vertA H) (h ▸ hx) ha

/-- Uniform lower bound on a `Finset` sum. -/
lemma sum_const_mul_le {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ S, k ≤ f x) : k * #S ≤ ∑ x ∈ S, f x :=
  (by rw [sum_const, smul_eq_mul, mul_comm] : k * #S = ∑ _ ∈ S, k).trans_le (sum_le_sum hk)

/-- Double-counting incidence between `D` and `E`. -/
lemma sum_card_filter_mem_eq_sum_card_inter {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (D : Finset α) :
    ∑ x ∈ D, #(E.filter (x ∈ ·)) = ∑ e ∈ E, #(e ∩ D) := by
  simp_rw [card_filter]; rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ by rw [inter_comm e D, ← filter_mem_eq_inter, card_filter]

/-- Degree sum over `D` equals the sum of intersection sizes `#(e ∩ D)` over `H.edges`. -/
lemma sum_degree_eq_sum_card_inter {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (D : Finset V) :
    ∑ x ∈ D, H.degree x = ∑ e ∈ H.edges, #(e ∩ D) := by
  have hdeg : ∀ x : V, H.degree x = #(H.edges.filter (x ∈ ·)) := fun x ↦ by
    rw [degree_def]; congr 1; ext e; simp [mem_incEdges_iff]
  simp_rw [hdeg]; exact sum_card_filter_mem_eq_sum_card_inter H.edges D

/-- An element in `s` omitted from `{a, b, c}` proves `s ≠ {a, b, c}`. -/
lemma ne_triple_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {x a b c : α}
    (hx : x ∈ s) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : s ≠ {a, b, c} := fun h ↦ by
  have hm := h ▸ hx; simp [ha, hb, hc] at hm

/-- Eliminates two impossible cases of a `3`-element `incEdges` membership. -/
lemma eq_third_of_mem_incEdges_triple {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} {e f₁ f₂ f₃ : Finset V}
    (hinc : H.incEdges v = {f₁, f₂, f₃}) (he : e ∈ H.edges) (hv : v ∈ e)
    (h1 : e ≠ f₁) (h2 : e ≠ f₂) : e = f₃ := by
  have hm : e ∈ ({f₁, f₂, f₃} : Finset (Finset V)) := hinc ▸ mem_incEdges_iff.mpr ⟨he, hv⟩
  rw [mem_insert, mem_insert, mem_singleton] at hm
  exact (hm.resolve_left h1).resolve_left h2

/-- Edge contribution function for the `E_A' ∪ E_X` surplus sum. -/
def edgeContrib {V : Type*} [DecidableEq V] (E_A' : Finset (Finset V)) (D e : Finset V) : ℕ :=
  if e ∈ E_A' then #(e ∩ D) - 1 else #(e ∩ D)

end SharedHelpers

/-! ### All-good structural helpers and `#D = 4` empty-`E_X2` subcase -/

section AllGoodHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `hAllGood`, every hyperedge meeting `vertA H` is Type 2. -/
theorem allGood_isType2Edge [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {e : Finset V} (he : e ∈ H.edges) (hne : (e ∩ vertA H).Nonempty) : IsType2Edge H e := by
  refine (mem_edges_vertA_eq_isType1_or_isType2 hB he hne).resolve_left fun h1 ↦ ?_
  rcases isType1Edge_iff.mp h1 with ⟨_, hA2, hX1⟩
  rcases card_eq_two.mp hA2 with ⟨a₁, a₂, ha12, hA_eq⟩
  rcases card_eq_one.mp hX1 with ⟨x, hX_eq⟩
  rcases mem_inter.mp (hA_eq ▸ mem_insert_self a₁ {a₂}) with ⟨ha1e, ha1A⟩
  rcases mem_inter.mp (hA_eq ▸ mem_insert_of_mem (mem_singleton_self a₂)) with ⟨ha2e, ha2A⟩
  rcases mem_inter.mp (hX_eq ▸ mem_singleton_self x) with ⟨hxe, hxX⟩
  have he_eq := edge_eq_triple_of_mem he ha12 (ne_AX ha1A hxX) (ne_AX ha2A hxX) ha1e ha2e hxe
  exact (hAllGood a₁ ha1A a₂ ha2A ha12 |>
    (fact1_part2_two hfree ha12 (ne_AX ha1A hxX) (ne_AX ha2A hxX) (he_eq ▸ he)
      (degree_eq_two_of_mem_vertA hmin ha1A).le
      (degree_eq_two_of_mem_vertA hmin ha2A).le).1.not_isGoodPair)

/-- Under `hAllGood`, any two vertices of `vertA H` in the same hyperedge are equal. -/
theorem allGood_mem_vertA_unique [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {e : Finset V} (he : e ∈ H.edges) {a₁ a₂ : V} (ha1 : a₁ ∈ vertA H) (ha2 : a₂ ∈ vertA H)
    (h1e : a₁ ∈ e) (h2e : a₂ ∈ e) : a₁ = a₂ :=
  card_le_one.mp (isType2Edge_iff.mp (allGood_isType2Edge hfree hmin hB hAllGood he
    ⟨a₁, mem_inter.mpr ⟨h1e, ha1⟩⟩)).2.1.le a₁ (mem_inter.mpr ⟨h1e, ha1⟩)
    a₂ (mem_inter.mpr ⟨h2e, ha2⟩)

private lemma allGood_incEdges_disjoint [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₁ a₂ : V} (ha1 : a₁ ∈ vertA H) (ha2 : a₂ ∈ vertA H) (hne : a₁ ≠ a₂) :
    Disjoint (H.incEdges a₁) (H.incEdges a₂) :=
  disjoint_left.mpr fun _ h1 h2 ↦ hne (allGood_mem_vertA_unique hfree hmin hB hAllGood
    (mem_incEdges_iff.mp h1).1 ha1 ha2 (mem_incEdges_iff.mp h1).2 (mem_incEdges_iff.mp h2).2)

/-- Decomposes the two incident Type 2 edges of `a₈ ∈ vertA H`. -/
theorem allGood_incEdges_a8 [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ : V} (ha₈ : a₈ ∈ vertA H) :
    ∃ xₐ x_b x_c x_d : V,
      xₐ ≠ x_b ∧ xₐ ≠ a₈ ∧ x_b ≠ a₈ ∧ x_c ≠ x_d ∧ x_c ≠ a₈ ∧ x_d ≠ a₈ ∧
      xₐ ∈ vertX H ∧ x_b ∈ vertX H ∧ x_c ∈ vertX H ∧ x_d ∈ vertX H ∧
      ({a₈, xₐ, x_b} : Finset V) ≠ {a₈, x_c, x_d} ∧
      H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}} := by
  have hd := degree_eq_two_of_mem_vertA hmin ha₈
  rcases card_eq_two.mp (degree_def H a₈ ▸ hd) with ⟨e₁, e₂, he12, hinc⟩
  have h1 : e₁ ∈ H.incEdges a₈ := hinc ▸ mem_insert_self _ _
  have h2 : e₂ ∈ H.incEdges a₈ := hinc ▸ mem_insert_of_mem (mem_singleton_self _)
  rcases mem_incEdges_iff.mp h1 with ⟨he1H, ha1⟩
  rcases mem_incEdges_iff.mp h2 with ⟨he2H, ha2⟩
  rcases edge_split_pair he1H ha1 with ⟨xₐ, x_b, hab, haa, hba, rfl⟩
  rcases edge_split_pair he2H ha2 with ⟨x_c, x_d, hcd, hca, hda, rfl⟩
  have memX : ∀ {e : Finset V}, e ∈ H.edges → a₈ ∈ e → ∀ z ∈ e, z ≠ a₈ → z ∈ vertX H :=
    fun {e} heH hae z hze hza ↦ (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸
      mem_univ z)).resolve_right fun hzA ↦ hza
        (allGood_mem_vertA_unique hfree hmin hB hAllGood heH hzA ha₈ hze hae)
  exact ⟨xₐ, x_b, x_c, x_d, hab, haa, hba, hcd, hca, hda,
    memX he1H ha1 xₐ (by simp) haa, memX he1H ha1 x_b (by simp) hba,
    memX he2H ha2 x_c (by simp) hca, memX he2H ha2 x_d (by simp) hda, he12, hinc⟩

/-- Extracts core partners `(p₁, p₂)` and external edges `(e₁, e₂, e₃)` from `IsGoodPair H a₈ a`. -/
theorem allGood_partner_exists [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H)
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    {a : V} (haA' : a ∈ (vertA H).erase a₈) :
    ∃ p₁ p₂ : V, ∃ e₁ e₂ e₃ : Finset V,
      p₁ ∈ ({xₐ, x_b} : Finset V) ∧ p₂ ∈ ({x_c, x_d} : Finset V) ∧ p₁ ≠ p₂ ∧
      p₁ ∈ vertX H ∧ p₂ ∈ vertX H ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      H.incEdges a = {e₁, e₂} ∧
      e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₃ ∈ H.edges ∧
      a ∈ e₁ ∧ p₁ ∈ e₁ ∧ a ∈ e₂ ∧ p₂ ∈ e₂ ∧ p₁ ∈ e₃ ∧ p₂ ∈ e₃ ∧ a ∉ e₃ ∧ a₈ ∉ e₃ := by
  rcases mem_erase.mp haA' with ⟨haa₈, ha⟩
  rcases isGoodPair_iff.mp (hAllGood a₈ ha₈ a ha haa₈.symm) with ⟨b, hb0, hb1⟩
  have hdeg3 := isGoodPair_core_partner_degree_ge_three b
  have h02_m : (b.toEdge (k4ME 0 2)).1 ∈
      ({({a₈, xₐ, x_b} : Finset V), {a₈, x_c, x_d}} : Finset _) := hinc8 ▸ hb0 ▸ bIncL b 0 2
  have h03_m : (b.toEdge (k4ME 0 3)).1 ∈
      ({({a₈, xₐ, x_b} : Finset V), {a₈, x_c, x_d}} : Finset _) := hinc8 ▸ hb0 ▸ bIncL b 0 3
  rw [mem_insert, mem_singleton] at h02_m h03_m
  have mk_witness : ∀ {j₁ j₂ : Fin 4} (hj₁ : bergeK4MinusEdge.Adj 0 j₁)
      (hj₂ : bergeK4MinusEdge.Adj 0 j₂) (h1j₁ : bergeK4MinusEdge.Adj 1 j₁)
      (h1j₂ : bergeK4MinusEdge.Adj 1 j₂) (hj₁₂ : bergeK4MinusEdge.Adj j₁ j₂),
      j₁ ≠ j₂ → j₁ ≠ 0 → j₂ ≠ 0 → j₁ ≠ 1 → j₂ ≠ 1 →
      (b.toEdge (k4ME 0 j₁ hj₁)).1 = {a₈, xₐ, x_b} →
      (b.toEdge (k4ME 0 j₂ hj₂)).1 = {a₈, x_c, x_d} →
      ∃ p₁ p₂ : V, ∃ e₁ e₂ e₃ : Finset V,
        p₁ ∈ ({xₐ, x_b} : Finset V) ∧ p₂ ∈ ({x_c, x_d} : Finset V) ∧ p₁ ≠ p₂ ∧
        p₁ ∈ vertX H ∧ p₂ ∈ vertX H ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        H.incEdges a = {e₁, e₂} ∧ e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₃ ∈ H.edges ∧
        a ∈ e₁ ∧ p₁ ∈ e₁ ∧ a ∈ e₂ ∧ p₂ ∈ e₂ ∧ p₁ ∈ e₃ ∧ p₂ ∈ e₃ ∧ a ∉ e₃ ∧ a₈ ∉ e₃ := by
    intro j₁ j₂ hj₁ hj₂ h1j₁ h1j₂ hj₁₂ hjne hj10 hj20 hj11 hj21 he01 he02
    let p₁ := b.toVert j₁; let p₂ := b.toVert j₂
    let e₁ := (b.toEdge (k4ME 1 j₁ h1j₁)).1; let e₂ := (b.toEdge (k4ME 1 j₂ h1j₂)).1
    let e₃ := (b.toEdge (k4ME j₁ j₂ hj₁₂)).1
    have hp₁_ab : p₁ ∈ ({xₐ, x_b} : Finset V) := by
      have hm : p₁ ∈ ({a₈, xₐ, x_b} : Finset V) := he01 ▸ bMemR b 0 j₁ hj₁
      rw [mem_insert] at hm
      exact hm.resolve_left (hb0 ▸ bVNe b j₁ 0 hj10)
    have hp₂_cd : p₂ ∈ ({x_c, x_d} : Finset V) := by
      have hm : p₂ ∈ ({a₈, x_c, x_d} : Finset V) := he02 ▸ bMemR b 0 j₂ hj₂
      rw [mem_insert] at hm
      exact hm.resolve_left (hb0 ▸ bVNe b j₂ 0 hj20)
    have he₁₂ : e₁ ≠ e₂ := bENe b _ _ fun h ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
    have he₁₃ : e₁ ≠ e₃ := bENe b _ _ fun h ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    have he₂₃ : e₂ ≠ e₃ := bENe b _ _ fun h ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    have hinc_a : H.incEdges a = {e₁, e₂} := incEdges_pair_eq (degree_eq_two_of_mem_vertA hmin ha)
      e₁ e₂ (hb1 ▸ bIncL b 1 j₁ h1j₁) (hb1 ▸ bIncL b 1 j₂ h1j₂) he₁₂
    have ha_not : a ∉ e₃ := fun hm ↦ by
      have hmem : e₃ ∈ ({e₁, e₂} : Finset (Finset V)) :=
        hinc_a ▸ mem_incEdges_iff.mpr ⟨(b.toEdge _).2, hm⟩
      rw [mem_insert, mem_singleton] at hmem
      exact hmem.elim he₁₃.symm he₂₃.symm
    have ha₈_not : a₈ ∉ e₃ := fun hm ↦ by
      have hmem : e₃ ∈ ({({a₈, xₐ, x_b} : Finset V), {a₈, x_c, x_d}} : Finset _) :=
        hinc8 ▸ mem_incEdges_iff.mpr ⟨(b.toEdge _).2, hm⟩
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with hEq | hEq
      · exact (bENe b _ _ fun h ↦ by
          rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction)
          (he01.trans hEq.symm)
      · exact (bENe b _ _ fun h ↦ by
          rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction)
          (he02.trans hEq.symm)
    have hdx1 : p₁ ∈ vertX H := by
      rcases (by omega : j₁ = 2 ∨ j₁ = 3) with rfl | rfl <;> exact mem_vertX_iff.mpr (by tauto)
    have hdx2 : p₂ ∈ vertX H := by
      rcases (by omega : j₂ = 2 ∨ j₂ = 3) with rfl | rfl <;> exact mem_vertX_iff.mpr (by tauto)
    exact ⟨p₁, p₂, e₁, e₂, e₃, hp₁_ab, hp₂_cd, bVNe b j₁ j₂ hjne, hdx1, hdx2,
      he₁₂, he₁₃, he₂₃, hinc_a, (b.toEdge _).2, (b.toEdge _).2, (b.toEdge _).2,
      hb1 ▸ bMemL b 1 j₁ h1j₁, bMemR b 1 j₁ h1j₁, hb1 ▸ bMemL b 1 j₂ h1j₂,
      bMemR b 1 j₂ h1j₂, bMemL b j₁ j₂ hj₁₂, bMemR b j₁ j₂ hj₁₂, ha_not, ha₈_not⟩
  rcases pair_ne_mem_cases (bENe b (k4ME 0 2) (k4ME 0 3)) h02_m h03_m with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mk_witness (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2
  · exact mk_witness (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) h2 h1

/-- Structural properties of an edge in `A'.biUnion H.incEdges` meeting `D` in at least `2`
vertices. -/
theorem allGood_ea_prime_edge_props [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {A' : Finset V} (hA'_sub : A' ⊆ vertA H)
    (p₁ p₂ : V → V) (e₁ e₂ : V → Finset V)
    (hinc : ∀ a ∈ A', H.incEdges a = {e₁ a, e₂ a} ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a)
    {D : Finset V} (hDX : D ⊆ vertX H) (hpD : ∀ a ∈ A', p₁ a ∈ D ∧ p₂ a ∈ D)
    {e : Finset V} (heEA' : e ∈ A'.biUnion H.incEdges) (h2 : 2 ≤ #(e ∩ D)) :
    ∃ b ∈ A', b ∈ e ∧ b ∉ D ∧ #(e ∩ D) = 2 ∧ e ∩ D = e ∩ vertX H ∧
      e = insert b (e ∩ D) ∧ ({p₁ b, p₂ b} ∩ (e ∩ D)).Nonempty ∧
      ∀ u v : V, u ≠ v → e ∩ D = {u, v} → IsBadPair H u v := by
  rcases mem_biUnion.mp heEA' with ⟨b, hbA', heb⟩
  have hbA : b ∈ vertA H := hA'_sub hbA'
  rcases mem_incEdges_iff.mp heb with ⟨heH, hbe⟩
  have ht2 := allGood_isType2Edge hfree hmin hB hAllGood heH ⟨b, mem_inter.mpr ⟨hbe, hbA⟩⟩
  have hX2 := (isType2Edge_iff.mp ht2).2.2
  have hsubX : e ∩ D ⊆ e ∩ vertX H := inter_subset_inter Subset.rfl hDX
  have hcard2 : #(e ∩ D) = 2 := by have := card_le_card hsubX; omega
  have hEqX : e ∩ D = e ∩ vertX H := eq_of_subset_of_card_le hsubX (by omega)
  have hbD : b ∉ D := fun hm ↦ ne_AX hbA (hDX hm) rfl
  have he_eq : insert b (e ∩ D) = e := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hbe, inter_subset_left⟩) ?_
    rw [H.edge_card e heH, card_insert_of_notMem (fun hm ↦ hbD (mem_inter.mp hm).2), hcard2]
  have hmeet : ({p₁ b, p₂ b} ∩ (e ∩ D)).Nonempty := by
    rcases hinc b hbA' with ⟨hinc_b, hp1e1, hp2e2⟩
    have hm : e ∈ ({e₁ b, e₂ b} : Finset (Finset V)) := hinc_b ▸ heb
    rw [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨p₁ b, mem_inter.mpr ⟨by simp, mem_inter.mpr ⟨hp1e1, (hpD b hbA').1⟩⟩⟩
    · exact ⟨p₂ b, mem_inter.mpr ⟨by simp, mem_inter.mpr ⟨hp2e2, (hpD b hbA').2⟩⟩⟩
  have hbad : ∀ u v : V, u ≠ v → e ∩ D = {u, v} → IsBadPair H u v := fun u v huv huv_eq ↦ by
    have huD : u ∈ D := (mem_inter.mp (huv_eq ▸ mem_insert_self u {v})).2
    have hvD : v ∈ D := (mem_inter.mp (huv_eq ▸ mem_insert_of_mem (mem_singleton_self v))).2
    have hbu : b ≠ u := fun h ↦ hbD (h ▸ huD)
    have hbv : b ≠ v := fun h ↦ hbD (h ▸ hvD)
    have he3 : {b, u, v} ∈ H.edges := by
      have h1 : insert b ({u, v} : Finset V) = {b, u, v} := rfl
      rw [← h1, ← huv_eq, he_eq]
      exact heH
    exact fact1_part2_one hfree hbu hbv huv he3 (degree_eq_two_of_mem_vertA hmin hbA).le
  exact ⟨b, hbA', hbe, hbD, hcard2, hEqX, he_eq.symm, hmeet, hbad⟩

/-- Edge partition and degree-sum identity over `D`. -/
theorem allGood_deg_D_identity [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ : V} (ha₈ : a₈ ∈ vertA H) (p₁ p₂ : V → V) (e₁ e₂ : V → Finset V)
    (hinc : ∀ a ∈ (vertA H).erase a₈,
      H.incEdges a = {e₁ a, e₂ a} ∧ e₁ a ≠ e₂ a ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a)
    {D : Finset V} (hpD : ∀ a ∈ (vertA H).erase a₈, p₁ a ∈ D ∧ p₂ a ∈ D) :
    let A' := (vertA H).erase a₈
    let E₈ := H.incEdges a₈
    let E_A' := A'.biUnion H.incEdges
    let E_X := edgesWithinVertX H
    Disjoint E₈ E_A' ∧ Disjoint E₈ E_X ∧ Disjoint E_A' E_X ∧
      E₈ ∪ (E_A' ∪ E_X) = H.edges ∧
      (∀ e ∈ H.edges, a₈ ∉ e → e ∈ E_A' ∪ E_X) ∧
      (∀ e ∈ E_A' ∪ E_X, 2 ≤ #(e ∩ D) → 1 ≤ edgeContrib E_A' D e) ∧
      (∀ e ∈ E_X, 2 ≤ #(e ∩ D) → 2 ≤ edgeContrib E_A' D e) ∧
      (∀ e ∈ E_X, 3 ≤ #(e ∩ D) → 3 ≤ edgeContrib E_A' D e) ∧
      ∑ x ∈ D, H.degree x =
        (∑ e ∈ E₈, #(e ∩ D)) + 2 * #A' + ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := by
  intro A' E₈ E_A' E_X
  have hA'_sub : A' ⊆ vertA H := erase_subset _ _
  have hd8A' : Disjoint E₈ E_A' := disjoint_left.mpr fun e h8 hA' ↦ by
    rcases mem_biUnion.mp hA' with ⟨a, haA', ha⟩
    exact absurd (allGood_mem_vertA_unique hfree hmin hB hAllGood (mem_incEdges_iff.mp h8).1
      ha₈ (hA'_sub haA') (mem_incEdges_iff.mp h8).2 (mem_incEdges_iff.mp ha).2)
      (mem_erase.mp haA').1.symm
  have hd8X : Disjoint E₈ E_X := disjoint_left.mpr fun e h8 hX ↦
    ne_AX ha₈ ((mem_edgesWithinVertX_iff.mp hX).2 (mem_incEdges_iff.mp h8).2) rfl
  have hdA'X : Disjoint E_A' E_X := disjoint_left.mpr fun e hA' hX ↦ by
    rcases mem_biUnion.mp hA' with ⟨a, haA', ha⟩
    exact ne_AX (hA'_sub haA') ((mem_edgesWithinVertX_iff.mp hX).2 (mem_incEdges_iff.mp ha).2) rfl
  have hunion : E₈ ∪ (E_A' ∪ E_X) = H.edges := by
    ext e; simp only [E₈, E_A', E_X, mem_union, mem_biUnion, mem_incEdges_iff,
      mem_edgesWithinVertX_iff]
    refine ⟨?_, fun heH ↦ ?_⟩
    · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩) <;> exact h
    · by_cases ha8e : a₈ ∈ e
      · exact Or.inl ⟨heH, ha8e⟩
      · by_cases hneA : (e ∩ vertA H).Nonempty
        · rcases hneA with ⟨a, ha⟩
          rcases mem_inter.mp ha with ⟨hae, haA⟩
          exact Or.inr (Or.inl ⟨a, mem_erase.mpr ⟨fun h ↦ ha8e (h ▸ hae), haA⟩, heH, hae⟩)
        · exact Or.inr (Or.inr ⟨heH, fun z hze ↦ (mem_union.mp
            (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ z)).resolve_right
              fun hzA ↦ hneA ⟨z, mem_inter.mpr ⟨hze, hzA⟩⟩⟩)
  have hnot8 : ∀ e ∈ H.edges, a₈ ∉ e → e ∈ E_A' ∪ E_X := fun e heH ha8e ↦
    (mem_union.mp (hunion.symm ▸ heH)).resolve_left fun h8 ↦
      ha8e (mem_incEdges_iff.mp h8).2
  have hc1 : ∀ e ∈ E_A' ∪ E_X, 2 ≤ #(e ∩ D) → 1 ≤ edgeContrib E_A' D e := fun e _ h2 ↦ by
    dsimp only [edgeContrib]; split_ifs <;> omega
  have hc2 : ∀ e ∈ E_X, 2 ≤ #(e ∩ D) → 2 ≤ edgeContrib E_A' D e := fun e heX h2 ↦ by
    dsimp only [edgeContrib]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (disjoint_right.mp hdA'X heX)]; exact h2
  have hc3 : ∀ e ∈ E_X, 3 ≤ #(e ∩ D) → 3 ≤ edgeContrib E_A' D e := fun e heX h3 ↦ by
    dsimp only [edgeContrib]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (disjoint_right.mp hdA'X heX)]; exact h3
  have hsum_deg : ∑ x ∈ D, H.degree x =
      (∑ e ∈ E₈, #(e ∩ D)) + 2 * #A' + ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := by
    rw [sum_degree_eq_sum_card_inter H D, ← hunion,
      sum_union (disjoint_union_right.mpr ⟨hd8A', hd8X⟩), sum_union hdA'X]
    have hpw : (A' : Set V).PairwiseDisjoint H.incEdges := fun a ha a' ha' hne ↦
      allGood_incEdges_disjoint hfree hmin hB hAllGood (hA'_sub ha) (hA'_sub ha') hne
    have hEA'_card : #E_A' = 2 * #A' := by
      rw [card_biUnion hpw, sum_const_nat (fun a ha ↦ by
        rw [← degree_def, degree_eq_two_of_mem_vertA hmin (hA'_sub ha)]), mul_comm]
    have hEA'_ge1 : ∀ e ∈ E_A', 1 ≤ #(e ∩ D) := fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨a, haA', hae⟩
      rcases hinc a haA' with ⟨hinc_a, _, hp1, hp2⟩
      have hm : e ∈ ({e₁ a, e₂ a} : Finset (Finset V)) := hinc_a ▸ hae
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact card_pos.mpr ⟨p₁ a, mem_inter.mpr ⟨hp1, (hpD a haA').1⟩⟩
      · exact card_pos.mpr ⟨p₂ a, mem_inter.mpr ⟨hp2, (hpD a haA').2⟩⟩
    have hEA'_sum : ∑ e ∈ E_A', #(e ∩ D) = (∑ e ∈ E_A', (#(e ∩ D) - 1)) + 2 * #A' := by
      have h1 : ∑ e ∈ E_A', #(e ∩ D) = ∑ e ∈ E_A', ((#(e ∩ D) - 1) + 1) :=
        sum_congr rfl fun e he ↦ (Nat.sub_add_cancel (hEA'_ge1 e he)).symm
      rw [h1, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hEA'_card]
    have hcontrib_union : ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e =
        (∑ e ∈ E_A', (#(e ∩ D) - 1)) + ∑ e ∈ E_X, #(e ∩ D) := by
      rw [sum_union hdA'X]
      exact congrArg₂ (· + ·)
        (sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ absurd he h)
        (sum_congr rfl fun e he ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (disjoint_right.mp hdA'X he))
    omega
  exact ⟨hd8A', hd8X, hdA'X, hunion, hnot8, hc1, hc2, hc3, hsum_deg⟩

/-- Converts a degree lower bound on `D ⊆ vertX H` into `Fintype.card V ≤ #H.edges`. -/
theorem allGood_card_edges_of_deg_D_ge [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅) {D : Finset V} (hDX : D ⊆ vertX H)
    (hbound : 3 * #D + #(vertA H) ≤ ∑ x ∈ D, H.degree x + 2) :
    Fintype.card V ≤ #H.edges := by
  have hsum_all := sum_degree_eq_mul_card_edges H
  rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H),
    ← sum_sdiff hDX] at hsum_all
  have hX_rem : 3 * #(vertX H \ D) ≤ ∑ v ∈ vertX H \ D, H.degree v :=
    sum_const_mul_le _ H.degree 3 fun _ hv ↦ mem_vertX_iff.mp (mem_sdiff.mp hv).1
  have hA_deg : 2 * #(vertA H) ≤ ∑ v ∈ vertA H, H.degree v :=
    sum_const_mul_le _ H.degree 2 fun _ hv ↦ (degree_eq_two_of_mem_vertA hmin hv).symm.le
  have hX_sdiff : #(vertX H \ D) + #D = #(vertX H) := by
    have h1 := card_sdiff_add_card_inter (vertX H) D
    rwa [inter_eq_right.mpr hDX] at h1
  have hXA := card_vertX_add_card_vertA_of_vertB_eq_empty hB
  have h3n : 3 * Fintype.card V ≤ 3 * #H.edges + 2 := by
    calc 3 * Fintype.card V = 3 * (#(vertX H \ D) + #D + #(vertA H)) := by rw [← hXA, ← hX_sdiff]
      _ = 3 * #(vertX H \ D) + (3 * #D + #(vertA H)) + 2 * #(vertA H) := by ring
      _ ≤ ∑ v ∈ vertX H \ D, H.degree v + (∑ x ∈ D, H.degree x + 2) +
            ∑ v ∈ vertA H, H.degree v := add_le_add (add_le_add hX_rem hbound) hA_deg
      _ = 3 * #H.edges + 2 := by rw [← hsum_all]; ring
  omega

/-- Subcase `#D = 4` with no `E_X` edge meeting `D` in `≥ 2` vertices: `4 ≤ ∑ e ∈ E_A', ...`. -/
theorem allGood_D4_empty_EX2_surplus [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hsat : H.IsBergeSaturated bergeK4Graph)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H) (hab : xₐ ≠ x_b) (hcd : x_c ≠ x_d)
    (hxaX : xₐ ∈ vertX H) (hxbX : x_b ∈ vertX H) (hxcX : x_c ∈ vertX H) (hxdX : x_d ∈ vertX H)
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (p₁ p₂ : V → V) (e₁ e₂ e₃ : V → Finset V)
    (hprop : ∀ a ∈ (vertA H).erase a₈,
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      H.incEdges a = {e₁ a, e₂ a} ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a ∧
      e₃ a ∈ H.edges ∧ p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a)
    (hD_eq4 : ((vertA H).erase a₈).biUnion (fun a ↦ ({p₁ a, p₂ a} : Finset V)) =
      {xₐ, x_b, x_c, x_d})
    (hcard4 : #({xₐ, x_b, x_c, x_d} : Finset V) = 4)
    (hdisj_abcd : Disjoint ({xₐ, x_b} : Finset V) {x_c, x_d})
    (hEX2_0 : #(edgesWithinVertX H |>.filter fun e ↦
      2 ≤ #(e ∩ (((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)))) = 0) :
    4 ≤ ∑ e ∈ ((vertA H).erase a₈).biUnion H.incEdges ∪ edgesWithinVertX H,
      edgeContrib (((vertA H).erase a₈).biUnion H.incEdges)
        (((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) e := by
  set A' := (vertA H).erase a₈
  set D := A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)
  set E_A' := A'.biUnion H.incEdges
  set E_X := edgesWithinVertX H
  set E_X2 := E_X.filter fun e ↦ 2 ≤ #(e ∩ D)
  have hp1_ab : ∀ a ∈ A', p₁ a ∈ ({xₐ, x_b} : Finset V) := fun a ha ↦ (hprop a ha).1
  have hp2_cd : ∀ a ∈ A', p₂ a ∈ ({x_c, x_d} : Finset V) := fun a ha ↦ (hprop a ha).2.1
  have hp12_ne : ∀ a ∈ A', p₁ a ≠ p₂ a := fun a ha ↦ (hprop a ha).2.2.1
  have hinc_a' : ∀ a ∈ A', H.incEdges a = {e₁ a, e₂ a} ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a :=
    fun a ha ↦ ⟨(hprop a ha).2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.1,
      (hprop a ha).2.2.2.2.2.2.2.1⟩
  have he3_prop : ∀ a ∈ A',
      e₃ a ∈ H.edges ∧ p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a :=
    fun a ha ↦ (hprop a ha).2.2.2.2.2.2.2.2
  have hD4 : #D = 4 := by rw [hD_eq4, hcard4]
  have hDX : D ⊆ vertX H := fun z hz ↦ by
    rw [hD_eq4] at hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hpD : ∀ a ∈ A', p₁ a ∈ D ∧ p₂ a ∈ D := fun a ha ↦
    ⟨mem_biUnion.mpr ⟨a, ha, by simp⟩, mem_biUnion.mpr ⟨a, ha, by simp⟩⟩
  have hc1 : ∀ e ∈ E_A' ∪ E_X, 2 ≤ #(e ∩ D) → 1 ≤ edgeContrib E_A' D e := fun e _ h2 ↦ by
    dsimp only [edgeContrib]; split_ifs <;> omega
  have he3_mem : ∀ a ∈ A', e₃ a ∈ E_A' ∪ E_X ∧ 2 ≤ #(e₃ a ∩ D) := fun a ha ↦ by
    rcases he3_prop a ha with ⟨he3H, hp1e3, hp2e3, _, ha8e3⟩
    have hm : e₃ a ∈ E_A' ∪ E_X := by
      rw [mem_union]
      by_cases hneA : (e₃ a ∩ vertA H).Nonempty
      · rcases hneA with ⟨a', ha'⟩; rcases mem_inter.mp ha' with ⟨ha'e, ha'A⟩
        exact Or.inl (mem_biUnion.mpr ⟨a', mem_erase.mpr
          ⟨fun hEq ↦ ha8e3 (hEq ▸ ha'e), ha'A⟩, mem_incEdges_iff.mpr ⟨he3H, ha'e⟩⟩)
      · exact Or.inr (mem_edgesWithinVertX_iff.mpr ⟨he3H, fun z hze ↦
          (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ z)).resolve_right
            fun hzA ↦ hneA ⟨z, mem_inter.mpr ⟨hze, hzA⟩⟩⟩)
    exact ⟨hm, (card_pair (hp12_ne a ha)).symm.le.trans (card_le_card (insert_subset_iff.mpr
      ⟨mem_inter.mpr ⟨hp1e3, (hpD a ha).1⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2e3, (hpD a ha).2⟩)⟩))⟩
  have hEA_all : ∀ a ∈ A', e₃ a ∈ E_A' := fun a ha ↦ by
    rcases he3_mem a ha with ⟨hma, h2a⟩
    refine (mem_union.mp hma).resolve_right fun hXa ↦ ?_
    have hmem : e₃ a ∈ E_X2 := mem_filter.mpr ⟨hXa, h2a⟩
    rw [card_eq_zero.mp hEX2_0] at hmem; exact notMem_empty _ hmem
  have ea_props : ∀ a ∈ A', e₃ a ∩ D = {p₁ a, p₂ a} ∧ IsBadPair H (p₁ a) (p₂ a) := fun a ha ↦ by
    rcases allGood_ea_prime_edge_props hfree hmin hB hAllGood (erase_subset _ _)
      p₁ p₂ e₁ e₂ hinc_a' hDX hpD (hEA_all a ha) (he3_mem a ha).2 with
      ⟨_, _, _, _, hc2a, _, _, _, hbad_a⟩
    have hEq : e₃ a ∩ D = {p₁ a, p₂ a} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨(he3_prop a ha).2.1, (hpD a ha).1⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨(he3_prop a ha).2.2.1, (hpD a ha).2⟩)⟩)
      (by rw [hc2a, card_pair (hp12_ne a ha)])).symm
    exact ⟨hEq, hbad_a (p₁ a) (p₂ a) (hp12_ne a ha) hEq⟩
  let P : Finset (Finset V) := A'.image fun a ↦ ({p₁ a, p₂ a} : Finset V)
  have hP_biU : P.biUnion id = D := by
    ext z; simp only [P, D, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hz⟩ ↦ ⟨a, ha, hz⟩,
      fun ⟨a, ha, hz⟩ ↦ ⟨{p₁ a, p₂ a}, ⟨a, ha, rfl⟩, hz⟩⟩
  have hP_card2 : ∀ q ∈ P, #q = 2 := fun q hq ↦ by
    rcases mem_image.mp hq with ⟨a, ha, rfl⟩; exact card_pair (hp12_ne a ha)
  by_cases hP4 : 4 ≤ #P
  · choose f hfA' hfq using (fun q (hq : q ∈ P) ↦ mem_image.mp hq)
    let g : Finset V → Finset V := fun q ↦ if hq : q ∈ P then e₃ (f q hq) else ∅
    have hg_sub : P.image g ⊆ E_A' ∪ E_X := fun _ he ↦ by
      rcases mem_image.mp he with ⟨q, hq, rfl⟩
      simp only [g, hq, ↓reduceDIte]; exact mem_union_left _ (hEA_all _ (hfA' q hq))
    have hg_inj : ∀ q₁ ∈ P, ∀ q₂ ∈ P, g q₁ = g q₂ → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ hEq ↦ by
      simp only [g, hq₁, hq₂, ↓reduceDIte] at hEq
      rw [← hfq q₁ hq₁, ← (ea_props _ (hfA' q₁ hq₁)).1, hEq, (ea_props _ (hfA' q₂ hq₂)).1,
        hfq q₂ hq₂]
    have hsum4 : 4 ≤ ∑ e ∈ P.image g, edgeContrib E_A' D e := by
      have h1 := sum_const_mul_le (P.image g) (edgeContrib E_A' D) 1 fun e he ↦ by
        rcases mem_image.mp he with ⟨q, hq, rfl⟩; simp only [g, hq, ↓reduceDIte]
        exact hc1 _ (mem_union_left _ (hEA_all _ (hfA' q hq))) (he3_mem _ (hfA' q hq)).2
      rw [card_image_of_injOn hg_inj, one_mul] at h1; omega
    exact hsum4.trans (sum_le_sum_of_subset hg_sub)
  · by_cases hP3 : #P = 3
    · let Pa := P.filter (xₐ ∈ ·); let Pb := P.filter (x_b ∈ ·)
      have hPaUb : Pa ∪ Pb = P := by
        ext q; simp only [Pa, Pb, mem_union, mem_filter]
        refine ⟨(·.elim And.left And.left), fun hq ↦ ?_⟩
        rcases mem_image.mp hq with ⟨a, ha, rfl⟩
        have hm := hp1_ab a ha; rw [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> simp [hq]
      have hPab_disj : Disjoint Pa Pb := disjoint_left.mpr fun q hqa hqb ↦ by
        rcases mem_image.mp (mem_filter.mp hqa).1 with ⟨a, ha, rfl⟩
        have hxa_q := (mem_filter.mp hqa).2; have hxb_q := (mem_filter.mp hqb).2
        have hp2_ne : p₂ a ∉ ({xₐ, x_b} : Finset V) := disjoint_right.mp hdisj_abcd (hp2_cd a ha)
        rw [mem_insert, mem_singleton] at hxa_q hxb_q
        exact hab ((hxa_q.resolve_right fun h ↦ hp2_ne (h ▸ by simp)).trans
          (hxb_q.resolve_right fun h ↦ hp2_ne (h ▸ by simp)).symm)
      have hPaPb_sum : #Pa + #Pb = 3 := by rw [← card_union_of_disjoint hPab_disj, hPaUb, hP3]
      have wedge_in_EX2 : ∀ x ∈ ({xₐ, x_b} : Finset V), 2 ≤ #(P.filter (x ∈ ·)) →
          ({x, x_c, x_d} : Finset V) ∈ E_X2 := fun x hx h2x ↦ by
        rcases one_lt_card.mp (by omega : 1 < #(P.filter (x ∈ ·))) with ⟨q₁, hq₁, q₂, hq₂, hq12⟩
        rcases mem_filter.mp hq₁ with ⟨hq₁P, hxq₁⟩; rcases mem_filter.mp hq₂ with ⟨hq₂P, hxq₂⟩
        rcases mem_image.mp hq₁P with ⟨a₁, ha₁, rfl⟩; rcases mem_image.mp hq₂P with ⟨a₂, ha₂, rfl⟩
        have hp21_ne : p₂ a₁ ≠ x := fun h ↦ disjoint_right.mp hdisj_abcd (h ▸ hp2_cd a₁ ha₁) hx
        have hp22_ne : p₂ a₂ ≠ x := fun h ↦ disjoint_right.mp hdisj_abcd (h ▸ hp2_cd a₂ ha₂) hx
        rw [mem_insert, mem_singleton] at hxq₁ hxq₂
        have hp11 : p₁ a₁ = x := (hxq₁.resolve_right hp21_ne.symm).symm
        have hp12 : p₁ a₂ = x := (hxq₂.resolve_right hp22_ne.symm).symm
        have hcd_eq : ({p₂ a₁, p₂ a₂} : Finset V) = {x_c, x_d} := eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hp2_cd a₁ ha₁, singleton_subset_iff.mpr (hp2_cd a₂ ha₂)⟩)
          (by rw [card_pair (show p₂ a₁ ≠ p₂ a₂ from fun hEq ↦ hq12 (by rw [hp11, hp12, hEq])),
            card_pair hcd])
        have hbad_pair : ∀ y ∈ ({x_c, x_d} : Finset V), IsBadPair H x y := fun y hy ↦ by
          have hm : y ∈ ({p₂ a₁, p₂ a₂} : Finset V) := hcd_eq ▸ hy
          rw [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl <;> [exact hp11 ▸ (ea_props a₁ ha₁).2;
            exact hp12 ▸ (ea_props a₂ ha₂).2]
        have hbad_cd : IsBadPair H x_c x_d := fact1_part2_one hfree (ne_AX ha₈ hxcX)
          (ne_AX ha₈ hxdX) hcd (mem_incEdges_iff.mp (hinc8 ▸ mem_insert_of_mem
            (mem_singleton_self _))).1 (degree_eq_two_of_mem_vertA hmin ha₈).le
        have hxc : x ≠ x_c := fun h ↦ disjoint_left.mp hdisj_abcd hx (h ▸ by simp)
        have hxd : x ≠ x_d := fun h ↦ disjoint_left.mp hdisj_abcd hx (h ▸ by simp)
        have hxX : x ∈ vertX H := by
          rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hsubX : ({x, x_c, x_d} : Finset V) ⊆ vertX H := insert_subset_iff.mpr
          ⟨hxX, insert_subset_iff.mpr ⟨hxcX, singleton_subset_iff.mpr hxdX⟩⟩
        have hsubD : ({x, x_c, x_d} : Finset V) ⊆ D := by
          rw [hD_eq4]; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp
        exact mem_filter.mpr ⟨mem_edgesWithinVertX_iff.mpr ⟨edge_of_all_bad hsat hxc hcd hxd
          (hbad_pair _ (by simp)) hbad_cd (hbad_pair _ (by simp)), hsubX⟩,
          by rw [inter_eq_left.mpr hsubD, card_triple_eq hxc hxd hcd]; decide⟩
      exfalso
      rcases (by omega : 2 ≤ #Pa ∨ 2 ≤ #Pb) with h2a | h2b
      · exact notMem_empty _ (card_eq_zero.mp hEX2_0 ▸ wedge_in_EX2 xₐ (by simp) h2a)
      · exact notMem_empty _ (card_eq_zero.mp hEX2_0 ▸ wedge_in_EX2 x_b (by simp) h2b)
    · have hD_le_2P : #D ≤ 2 * #P := by
        rw [← hP_biU]
        exact card_biUnion_le.trans ((sum_le_sum fun q hq ↦ (hP_card2 q hq).le).trans_eq
          (by rw [sum_const, smul_eq_mul, mul_comm]))
      rcases card_eq_two.mp (by omega : #P = 2) with ⟨q₁, q₂, hq12, hP_eq⟩
      have hq₁P : q₁ ∈ P := hP_eq ▸ mem_insert_self _ _
      have hq₂P : q₂ ∈ P := hP_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hq12_disj : Disjoint q₁ q₂ := by
        have hcu := card_union_add_card_inter q₁ q₂
        rw [show q₁ ∪ q₂ = D by rw [← hP_biU, hP_eq]; simp, hD4,
          hP_card2 q₁ hq₁P, hP_card2 q₂ hq₂P] at hcu
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      rcases mem_image.mp hq₁P with ⟨a₁, ha₁, hqa₁⟩; rcases mem_image.mp hq₂P with ⟨a₂, ha₂, hqa₂⟩
      have pair_double : ∀ {a : V} {q : Finset V}, a ∈ A' →
          ({p₁ a, p₂ a} : Finset V) = q → q ∈ P →
          ∃ b ∈ A', b ∈ e₃ a ∧ e₃ b ≠ e₃ a ∧ e₃ a ∩ D = q ∧ e₃ b ∩ D = q := by
        intro a q ha hqa hqP
        rcases allGood_ea_prime_edge_props hfree hmin hB hAllGood (erase_subset _ _)
          p₁ p₂ e₁ e₂ hinc_a' hDX hpD (hEA_all a ha) (he3_mem a ha).2 with
          ⟨b, hbA', hbe, _, _, _, _, hmeet_b, _⟩
        have he3a_q : e₃ a ∩ D = q := (ea_props a ha).1.trans hqa
        have hpb_in_P : ({p₁ b, p₂ b} : Finset V) ∈ P := mem_image_of_mem _ hbA'
        have hpb_eq : ({p₁ b, p₂ b} : Finset V) = q := by
          rw [hP_eq, mem_insert, mem_singleton] at hpb_in_P hqP
          rcases hpb_in_P with hb1 | hb2 <;> rcases hqP with rfl | rfl
          · exact hb1
          · exfalso; rcases hmeet_b with ⟨z, hz⟩
            rw [mem_inter, hb1, he3a_q] at hz; exact disjoint_left.mp hq12_disj hz.1 hz.2
          · exfalso; rcases hmeet_b with ⟨z, hz⟩
            rw [mem_inter, hb2, he3a_q] at hz; exact disjoint_right.mp hq12_disj hz.1 hz.2
          · exact hb2
        exact ⟨b, hbA', hbe, fun hEq ↦ (he3_prop b hbA').2.2.2.1 (hEq ▸ hbe), he3a_q,
          (ea_props b hbA').1.trans hpb_eq⟩
      rcases pair_double ha₁ hqa₁ hq₁P with ⟨b₁, hb₁, _, hneb1, he3a1_q, he3b1_q⟩
      rcases pair_double ha₂ hqa₂ hq₂P with ⟨b₂, hb₂, _, hneb2, he3a2_q, he3b2_q⟩
      have hsub4 : ({e₃ a₁, e₃ b₁, e₃ a₂, e₃ b₂} : Finset (Finset V)) ⊆ E_A' ∪ E_X :=
        insert_subset_iff.mpr ⟨mem_union_left _ (hEA_all a₁ ha₁),
          insert_subset_iff.mpr ⟨mem_union_left _ (hEA_all b₁ hb₁),
          insert_subset_iff.mpr ⟨mem_union_left _ (hEA_all a₂ ha₂),
            singleton_subset_iff.mpr (mem_union_left _ (hEA_all b₂ hb₂))⟩⟩⟩
      have hsum4 := sum_le_sum_of_subset (f := edgeContrib E_A' D) hsub4
      have hne_a1_a2 : e₃ a₁ ≠ e₃ a₂ :=
        fun h ↦ hq12 (he3a1_q.symm.trans ((congrArg (· ∩ D) h).trans he3a2_q))
      have hne_a1_b2 : e₃ a₁ ≠ e₃ b₂ :=
        fun h ↦ hq12 (he3a1_q.symm.trans ((congrArg (· ∩ D) h).trans he3b2_q))
      have hne_b1_a2 : e₃ b₁ ≠ e₃ a₂ :=
        fun h ↦ hq12 (he3b1_q.symm.trans ((congrArg (· ∩ D) h).trans he3a2_q))
      have hne_b1_b2 : e₃ b₁ ≠ e₃ b₂ :=
        fun h ↦ hq12 (he3b1_q.symm.trans ((congrArg (· ∩ D) h).trans he3b2_q))
      rw [sum_insert (by simp [hneb1.symm, hne_a1_a2, hne_a1_b2]),
        sum_insert (by simp [hne_b1_a2, hne_b1_b2]), sum_pair hneb2.symm] at hsum4
      have := hc1 _ (mem_union_left _ (hEA_all a₁ ha₁)) (he3_mem a₁ ha₁).2
      have := hc1 _ (mem_union_left _ (hEA_all b₁ hb₁)) (he3_mem b₁ hb₁).2
      have := hc1 _ (mem_union_left _ (hEA_all a₂ ha₂)) (he3_mem a₂ ha₂).2
      have := hc1 _ (mem_union_left _ (hEA_all b₂ hb₂)) (he3_mem b₂ hb₂).2; omega

/-- Subcase `#D = 2` under `hAllGood`: `Fintype.card V ≤ #H.edges`. -/
theorem allGood_case_D2 [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H)
    (he812 : ({a₈, xₐ, x_b} : Finset V) ≠ {a₈, x_c, x_d})
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (p₁ p₂ : V → V) (e₁ e₂ e₃ : V → Finset V)
    (hprop : ∀ a ∈ (vertA H).erase a₈,
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      e₁ a ≠ e₂ a ∧ e₁ a ≠ e₃ a ∧ e₂ a ≠ e₃ a ∧
      H.incEdges a = {e₁ a, e₂ a} ∧
      e₁ a ∈ H.edges ∧ e₂ a ∈ H.edges ∧ e₃ a ∈ H.edges ∧
      a ∈ e₁ a ∧ p₁ a ∈ e₁ a ∧ a ∈ e₂ a ∧ p₂ a ∈ e₂ a ∧
      p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a)
    (hD2 : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) = 2)
    (hA3 : 3 ≤ #(vertA H)) : Fintype.card V ≤ #H.edges := by
  set A' := (vertA H).erase a₈; set D := A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)
  have hDX : D ⊆ vertX H := fun z hz ↦ by
    rcases mem_biUnion.mp hz with ⟨a, haA', hza⟩; rw [mem_insert, mem_singleton] at hza
    rcases hza with rfl | rfl <;> [exact (hprop a haA').2.2.2.1; exact (hprop a haA').2.2.2.2.1]
  have hpD : ∀ a ∈ A', p₁ a ∈ D ∧ p₂ a ∈ D := fun a haA' ↦
    ⟨mem_biUnion.mpr ⟨a, haA', by simp⟩, mem_biUnion.mpr ⟨a, haA', by simp⟩⟩
  have hinc_a' : ∀ a ∈ A',
      H.incEdges a = {e₁ a, e₂ a} ∧ e₁ a ≠ e₂ a ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a := fun a ha ↦
    ⟨(hprop a ha).2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.1,
      (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rcases allGood_deg_D_identity hfree hmin hB hAllGood ha₈ p₁ p₂ e₁ e₂ hinc_a' hpD with
    ⟨_, _, _, _, hnot8, hc1, hc2, _, hsum_deg⟩
  set E₈ := H.incEdges a₈; set E_A' := A'.biUnion H.incEdges; set E_X := edgesWithinVertX H
  rcases card_pos.mp (by rw [card_erase_of_mem ha₈]; omega : 0 < #A') with ⟨a₀, ha₀⟩
  have he8_sum : 2 ≤ ∑ e ∈ E₈, #(e ∩ D) := by
    rw [hinc8, sum_pair he812]
    have hp1_in : p₁ a₀ ∈ {a₈, xₐ, x_b} ∩ D := by
      have hm := (hprop a₀ ha₀).1; rw [mem_insert, mem_singleton] at hm
      exact mem_inter.mpr ⟨by rcases hm with rfl | rfl <;> simp, (hpD a₀ ha₀).1⟩
    have hp2_in : p₂ a₀ ∈ {a₈, x_c, x_d} ∩ D := by
      have hm := (hprop a₀ ha₀).2.1; rw [mem_insert, mem_singleton] at hm
      exact mem_inter.mpr ⟨by rcases hm with rfl | rfl <;> simp, (hpD a₀ ha₀).2⟩
    have := card_pos.mpr ⟨p₁ a₀, hp1_in⟩; have := card_pos.mpr ⟨p₂ a₀, hp2_in⟩; omega
  have he3_mem : ∀ a ∈ A', e₃ a ∈ E_A' ∪ E_X ∧ 2 ≤ #(e₃ a ∩ D) := fun a ha ↦ by
    rcases hprop a ha with ⟨_, _, hp12, _, _, _, _, _, _, _, _, he3H, _, _, _, _, hp1e3, hp2e3,
      _, ha8_not⟩
    refine ⟨hnot8 _ he3H ha8_not, (card_pair hp12).symm.le.trans (card_le_card
      (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hp1e3, (hpD a ha).1⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2e3, (hpD a ha).2⟩)⟩))⟩
  have hS_ge2 : 2 ≤ ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := by
    rcases he3_mem a₀ ha₀ with ⟨hm0, h20⟩
    by_cases hX0 : e₃ a₀ ∈ E_X
    · exact (hc2 _ hX0 h20).trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hm0)
    · have hEA0 : e₃ a₀ ∈ E_A' := (mem_union.mp hm0).resolve_right hX0
      rcases allGood_ea_prime_edge_props hfree hmin hB hAllGood (erase_subset _ _)
        p₁ p₂ e₁ e₂ (fun a ha ↦ ⟨(hinc_a' a ha).1, (hinc_a' a ha).2.2.1,
          (hinc_a' a ha).2.2.2⟩) hDX hpD hEA0 h20 with ⟨b, hbA', hbe, _⟩
      have hne3 : e₃ b ≠ e₃ a₀ := fun hEq ↦
        (hprop b hbA').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hEq ▸ hbe)
      rcases he3_mem b hbA' with ⟨hmb, h2b⟩
      have hsum2 := sum_le_sum_of_subset (f := edgeContrib E_A' D)
        (insert_subset_iff.mpr ⟨hm0, singleton_subset_iff.mpr hmb⟩)
      rw [sum_pair hne3.symm] at hsum2; have := hc1 _ hm0 h20; have := hc1 _ hmb h2b; omega
  have hA'_eq : #((vertA H).erase a₈) = #(vertA H) - 1 := card_erase_of_mem ha₈
  exact allGood_card_edges_of_deg_D_ge hmin hB hDX (by omega)

end AllGoodHelpers

end Papers.arxiv_2601_18455

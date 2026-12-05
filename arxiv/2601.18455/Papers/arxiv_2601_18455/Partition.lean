module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455 (v1),
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Structural

/-!
# Vertex Partition and Edge Counting for Large $3$-Uniform Berge-$K_4$ Saturation

Formalizes Section 3.2 of `arXiv:2601.18455v1` (`saturation_numbers_for_Berge_K4-260126.tex`,
lines 384–471) under standard Lean axioms: `(vertX, vertA, vertB)` and Lemma 3.5, edge types
(`IsType1Edge`, `IsType2Edge`) and Lemma 3.6, and `(vertA1, vertA2, vertA3, vertA4)` with
Claim 3.7. For Lemma 3.6 Case (a) (`\label{Lem:no case a,b}`, line 420), where the statement writes
$e(\mathcal{H}) \le n$ while lines 423–438 prove $e(\mathcal{H}) \ge n$ (yielding equality
$e(\mathcal{H}) = n$ under Section 3.2's standing minimum-edge assumption $e(\mathcal{H}) \le n$,
and ruling out Case (a) under $e(\mathcal{H}) < n$), we formalize `lem_case_a_card_edges_ge`,
`lem_case_a_eq_card_of_le`, and `lem_case_a_impossible_of_lt`.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

section Helpers
variable {V : Type*}

private lemma mem_notMem_ne {α : Type*} (x : α) (s t : Finset α)
    (hxs : x ∈ s) (hxt : x ∉ t) : s ≠ t := fun h ↦ hxt (h ▸ hxs)
private lemma incEdges_pair_eq [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    (hv : H.degree v = 2) (e₁ e₂ : Finset V) (h1 : e₁ ∈ H.incEdges v)
    (h2 : e₂ ∈ H.incEdges v) (hne : e₁ ≠ e₂) : H.incEdges v = {e₁, e₂} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    (by rw [← degree_def, hv, card_pair hne])).symm
private lemma exists_other_incEdge [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    (hv : H.degree v = 2) {e₁ : Finset V} (h1 : e₁ ∈ H.incEdges v) :
    ∃ e₂ ∈ H.incEdges v, e₂ ≠ e₁ ∧ H.incEdges v = {e₁, e₂} := by
  rcases card_eq_one.mp (by rw [card_erase_of_mem h1, ← degree_def, hv] :
      #((H.incEdges v).erase e₁) = 1) with ⟨e₂, he₂⟩
  rcases mem_erase.mp (he₂ ▸ mem_singleton_self e₂) with ⟨h21, h2⟩
  exact ⟨e₂, h2, h21, incEdges_pair_eq hv e₁ e₂ h1 h2 h21.symm⟩
private lemma pair_ne_mem_cases {α : Type*} {u v a b : α} (huv : u ≠ v)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp
private lemma mem_pair_of_incEdges [DecidableEq V] {H : UniformHypergraph 3 V} {a : V}
    {e e₁ e₂ : Finset V} (hinc : H.incEdges a = {e₁, e₂}) (he : e ∈ H.incEdges a) :
    e = e₁ ∨ e = e₂ := by rw [hinc, mem_insert, mem_singleton] at he; exact he
private lemma notMem_of_inc_pair [DecidableEq V] {H : UniformHypergraph 3 V} {a : V}
    {e₁ e₂ g : Finset V} (hinc : H.incEdges a = {e₁, e₂}) (hag : a ∈ g)
    (h1 : ∃ u ∈ e₁, u ∉ g) (h2 : ∃ v ∈ e₂, v ∉ g) : g ∉ H.edges := fun hg ↦
  (mem_pair_of_incEdges hinc (mem_incEdges_iff.mpr ⟨hg, hag⟩)).elim
    (fun h ↦ h1.elim fun _ ⟨m, n⟩ ↦ n (h ▸ m)) (fun h ↦ h2.elim fun _ ⟨m, n⟩ ↦ n (h ▸ m))
private lemma eq_third_of_mem_triple_deg [DecidableEq V] {H : UniformHypergraph 3 V}
    {a y x z : V} (hz : z ∈ ({a, y, x} : Finset V)) (ha : H.degree a < 3) (hy : H.degree y < 3)
    (hz3 : 3 ≤ H.degree z) : z = x := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> first | exact absurd hz3 (by omega) | rfl
private lemma sum_const_mul_le {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ S, k ≤ f x) : k * #S ≤ ∑ x ∈ S, f x :=
  (by rw [sum_const, smul_eq_mul, mul_comm] : k * #S = ∑ _ ∈ S, k).trans_le (sum_le_sum hk)
private lemma sum_eq_mul_card {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ S, f x = k) : ∑ x ∈ S, f x = k * #S := by
  rw [sum_congr rfl hk, sum_const, smul_eq_mul, mul_comm]
private lemma edge_of_all_bad [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (h1 : IsBadPair H a b) (h2 : IsBadPair H b c) (h3 : IsBadPair H a c) :
    {a, b, c} ∈ H.edges := by_contra fun hn ↦ by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hn with g | g | g
  exacts [h1.not_isGoodPair g, h2.not_isGoodPair g, h3.not_isGoodPair g]
private lemma isGood_mid [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hnot : {a, b, c} ∉ H.edges) (h1 : IsBadPair H a b)
    (h2 : IsBadPair H a c) : IsGoodPair H b c := by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hnot with g | g | g
  exacts [absurd g h1.not_isGoodPair, g, absurd g h2.not_isGoodPair]
private lemma inter_triple_two [DecidableEq V] {S : Finset V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) : {a, b, c} ∩ S = {a, b} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨h, hs⟩ ↦ h.elim Or.inl (·.elim Or.inr fun e ↦ absurd (e ▸ hs) hc),
    by rintro (rfl | rfl) <;> simp [ha, hb]⟩
private lemma inter_triple_one [DecidableEq V] {S : Finset V} {a b c : V}
    (ha : a ∈ S) (hb : b ∉ S) (hc : c ∉ S) : {a, b, c} ∩ S = {a} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨h, hs⟩ ↦ h.elim id (·.elim (fun e ↦ absurd (e ▸ hs) hb)
    (fun e ↦ absurd (e ▸ hs) hc)), fun e ↦ ⟨Or.inl e, e ▸ ha⟩⟩
private lemma case_a_deg_sum_ge [DecidableEq V] {H : UniformHypergraph 3 V} (S : Finset V)
    {x₁ x₂ : V} (E₁ E₂ : Finset (Finset V)) (hS_pos : 0 < #S) (hx12 : x₁ ≠ x₂) (hx1_S : x₁ ∉ S)
    (hx2_S : x₂ ∉ S) (hE1 : ∀ e ∈ E₁, e ∈ H.edges ∧ x₁ ∈ e) (hE2 : ∀ e ∈ E₂, e ∈ H.edges ∧ x₂ ∈ e)
    (h_for_S : ∀ v ∈ S, ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ e₃ ∈ E₁ ∩ E₂,
      v ∈ e₁ ∧ v ∈ e₂ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂) : #S + 2 ≤ #E₁ + #E₂ := by
  have hk_ge1 : 1 ≤ #(E₁ ∩ E₂) := let ⟨_, hv⟩ := card_pos.mp hS_pos
    let ⟨_, _, _, _, e₃, he₃, _⟩ := h_for_S _ hv; card_pos.mpr ⟨e₃, he₃⟩
  have h12 : ∀ e ∈ E₁ ∩ E₂, #(e ∩ S) ≤ 1 := fun e he ↦ by
    rcases mem_inter.mp he with ⟨he1, he2⟩
    exact (card_le_card (t := (e.erase x₁).erase x₂) fun z hz ↦ mem_erase.mpr
      ⟨fun h ↦ hx2_S (h ▸ (mem_inter.mp hz).2), mem_erase.mpr
        ⟨fun h ↦ hx1_S (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩⟩).trans
      (by rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, (hE2 e he2).2⟩),
        card_erase_of_mem (hE1 e he1).2, H.edge_card e (hE1 e he1).1])
  have hbound : ∀ (E : Finset (Finset V)) (x : V), E₁ ∩ E₂ ⊆ E →
      (∀ e ∈ E, e ∈ H.edges ∧ x ∈ e) → x ∉ S →
      (∀ v ∈ S, ∃ e ∈ E, ∃ e₃ ∈ E₁ ∩ E₂, v ∈ e ∧ e₃ ≠ e) → #S + 2 ≤ 2 * #E :=
    fun E x hsub hE hxS hcov ↦ by
      have hs := card_sdiff_add_card_inter E (E₁ ∩ E₂); rw [inter_eq_right.mpr hsub] at hs
      have hle2 : ∀ e ∈ E, #(e ∩ S) ≤ 2 := fun e he ↦ (card_le_card (t := e.erase x) fun z hz ↦
        mem_erase.mpr ⟨fun h ↦ hxS (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩).trans
          (by rw [card_erase_of_mem (hE e he).2, H.edge_card e (hE e he).1])
      have cov_sum : ∀ U : Finset (Finset V),
          (∀ v ∈ S, ∃ e ∈ U, v ∈ e) → #S ≤ ∑ e ∈ U, #(e ∩ S) := fun U hU ↦
        (card_le_card fun v hv ↦ let ⟨e, he, hve⟩ := hU v hv
          mem_biUnion.mpr ⟨e, he, mem_inter.mpr ⟨hve, hv⟩⟩).trans card_biUnion_le
      have h2sum : ∑ _ ∈ E \ (E₁ ∩ E₂), 2 = 2 * #(E \ (E₁ ∩ E₂)) := by
        rw [sum_const, smul_eq_mul, mul_comm]
      by_cases hk1 : #(E₁ ∩ E₂) = 1
      · rcases card_eq_one.mp hk1 with ⟨e₀, he₀⟩
        have := (cov_sum (E \ (E₁ ∩ E₂)) fun v hv ↦ let ⟨e, he, e₃, he₃, hve, h3e⟩ := hcov v hv
          ⟨e, mem_sdiff.mpr ⟨he, fun h ↦ h3e ((mem_singleton.mp (he₀ ▸ he₃)).trans
            (mem_singleton.mp (he₀ ▸ h)).symm)⟩, hve⟩).trans
          ((sum_le_sum fun e he ↦ hle2 e (mem_sdiff.mp he).1).trans_eq h2sum); omega
      · have hle := cov_sum E fun v hv ↦ let ⟨e, he, _, _, hve, _⟩ := hcov v hv; ⟨e, he, hve⟩
        rw [← sum_sdiff hsub] at hle
        have := (sum_le_sum h12).trans_eq (by rw [sum_const, smul_eq_mul, mul_one] :
          ∑ _ ∈ E₁ ∩ E₂, 1 = #(E₁ ∩ E₂))
        have := (sum_le_sum fun e he ↦ hle2 e (mem_sdiff.mp he).1).trans_eq h2sum; omega
  have := hbound E₁ x₁ inter_subset_left hE1 hx1_S fun v hv ↦
    let ⟨e₁, he₁, _, _, e₃, he₃, hve₁, _, h31, _⟩ := h_for_S v hv; ⟨e₁, he₁, e₃, he₃, hve₁, h31⟩
  have := hbound E₂ x₂ inter_subset_right hE2 hx2_S fun v hv ↦
    let ⟨_, _, e₂, he₂, e₃, he₃, _, hve₂, _, h32⟩ := h_for_S v hv; ⟨e₂, he₂, e₃, he₃, hve₂, h32⟩
  omega
end Helpers

/-! ### Vertex partition `(X, A, B)` and Lemma 3.5 -/

section VertexPartition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices of degree at least `3` in `H` (`X`). -/
def vertX (H : UniformHypergraph 3 V) : Finset V := univ.filter (3 ≤ H.degree ·)
/-- Definitional unfolding of `vertX H`. -/
lemma vertX_def (H : UniformHypergraph 3 V) : vertX H = univ.filter (3 ≤ H.degree ·) := by rfl
/-- Membership characterization of `vertX H`. -/
@[simp, grind =] lemma mem_vertX_iff {H : UniformHypergraph 3 V} {v : V} :
    v ∈ vertX H ↔ 3 ≤ H.degree v := by simp [vertX_def]
/-- Vertices of degree less than `3` whose incident edges all meet `vertX H` (`A`). -/
def vertA (H : UniformHypergraph 3 V) : Finset V :=
  (univ \ vertX H).filter fun v ↦ ∀ e ∈ H.edges, v ∈ e → ∃ x ∈ vertX H, x ∈ e
/-- Definitional unfolding of `vertA H`. -/
lemma vertA_def (H : UniformHypergraph 3 V) : vertA H =
    (univ \ vertX H).filter fun v ↦ ∀ e ∈ H.edges, v ∈ e → ∃ x ∈ vertX H, x ∈ e := by rfl
/-- Membership characterization of `vertA H`. -/
@[simp, grind =] lemma mem_vertA_iff {H : UniformHypergraph 3 V} {v : V} :
    v ∈ vertA H ↔ H.degree v < 3 ∧ ∀ e ∈ H.edges, v ∈ e → ∃ x ∈ e, 3 ≤ H.degree x := by
  simp only [vertA_def, mem_filter, mem_sdiff, mem_univ, true_and, mem_vertX_iff, not_le]
  exact and_congr Iff.rfl (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ and_comm)
/-- Membership characterization of `vertA H` in terms of `vertX H`. -/
lemma mem_vertA_iff_vertX {H : UniformHypergraph 3 V} {v : V} :
    v ∈ vertA H ↔ v ∉ vertX H ∧ ∀ e ∈ H.edges, v ∈ e → ∃ x ∈ vertX H, x ∈ e := by
  simp only [vertA_def, mem_filter, mem_sdiff, mem_univ, true_and]
/-- Remaining vertices outside `vertX H ∪ vertA H` (`B`). -/
def vertB (H : UniformHypergraph 3 V) : Finset V := univ \ (vertX H ∪ vertA H)
/-- Definitional unfolding of `vertB H`. -/
lemma vertB_def (H : UniformHypergraph 3 V) : vertB H = univ \ (vertX H ∪ vertA H) := by rfl
/-- Membership characterization of `vertB H`. -/
@[simp, grind =] lemma mem_vertB_iff {H : UniformHypergraph 3 V} {v : V} :
    v ∈ vertB H ↔ H.degree v < 3 ∧ ∃ e ∈ H.edges, v ∈ e ∧ ∀ x ∈ e, H.degree x < 3 := by
  simp only [vertB_def, mem_sdiff, mem_univ, true_and, mem_union, not_or, mem_vertX_iff,
    mem_vertA_iff, not_le, not_and, not_forall, not_exists]
  exact ⟨fun ⟨h3, h⟩ ↦ let ⟨e, he, hv, hx⟩ := h h3; ⟨h3, e, he, hv, hx⟩,
    fun ⟨h3, e, he, hv, hx⟩ ↦ ⟨h3, fun _ ↦ ⟨e, he, hv, hx⟩⟩⟩
/-- Membership characterization of `vertB H` in terms of `vertX H`. -/
lemma mem_vertB_iff_vertX {H : UniformHypergraph 3 V} {v : V} :
    v ∈ vertB H ↔ v ∉ vertX H ∧ ∃ e ∈ H.edges, v ∈ e ∧ ∀ x ∈ e, x ∉ vertX H := by
  simp only [mem_vertB_iff, mem_vertX_iff, not_le]
/-- `vertX H` and `vertA H` are disjoint. -/
lemma disjoint_vertX_vertA (H : UniformHypergraph 3 V) : Disjoint (vertX H) (vertA H) :=
  disjoint_left.mpr fun _ hx ha ↦ (mem_vertA_iff_vertX.mp ha).1 hx
/-- `vertX H` and `vertB H` are disjoint. -/
lemma disjoint_vertX_vertB (H : UniformHypergraph 3 V) : Disjoint (vertX H) (vertB H) :=
  disjoint_left.mpr fun _ hx hb ↦ (mem_vertB_iff_vertX.mp hb).1 hx
/-- `vertA H` and `vertB H` are disjoint. -/
lemma disjoint_vertA_vertB (H : UniformHypergraph 3 V) : Disjoint (vertA H) (vertB H) :=
  disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp (vertB_def H ▸ hb)).2 (mem_union_right _ ha)
private lemma ne_AX {H : UniformHypergraph 3 V} {a x : V} (ha : a ∈ vertA H)
    (hx : x ∈ vertX H) : a ≠ x := fun h ↦ disjoint_left.mp (disjoint_vertX_vertA H) (h ▸ hx) ha
/-- `vertX H`, `vertA H`, and `vertB H` cover `univ`. -/
lemma vertX_union_vertA_union_vertB (H : UniformHypergraph 3 V) :
    vertX H ∪ vertA H ∪ vertB H = univ := by
  ext v; simp only [mem_union, mem_univ, iff_true, vertB_def, mem_sdiff, not_or, true_and]; tauto
/-- Vertex cardinalities of `vertX H`, `vertA H`, and `vertB H` sum to `Fintype.card V`. -/
lemma card_vertX_add_card_vertA_add_card_vertB (H : UniformHypergraph 3 V) :
    #(vertX H) + #(vertA H) + #(vertB H) = Fintype.card V := by
  rw [← card_union_of_disjoint (disjoint_vertX_vertA H), ← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨disjoint_vertX_vertB H, disjoint_vertA_vertB H⟩),
    vertX_union_vertA_union_vertB, card_univ]
/-- When `vertB H = ∅`, `vertX H` and `vertA H` cover `univ`. -/
lemma vertX_union_vertA_of_vertB_eq_empty {H : UniformHypergraph 3 V} (hB : vertB H = ∅) :
    vertX H ∪ vertA H = univ := by simpa [hB] using vertX_union_vertA_union_vertB H
/-- When `vertB H = ∅`, `#(vertX H) + #(vertA H) = Fintype.card V`. -/
lemma card_vertX_add_card_vertA_of_vertB_eq_empty {H : UniformHypergraph 3 V} (hB : vertB H = ∅) :
    #(vertX H) + #(vertA H) = Fintype.card V := by
  simpa [hB] using card_vertX_add_card_vertA_add_card_vertB H
/-- Every vertex in `vertA H` has degree `2` when `2 ≤ H.minDegree`. -/
lemma degree_eq_two_of_mem_vertA [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) {v : V} (hv : v ∈ vertA H) : H.degree v = 2 := by
  have := (mem_vertA_iff.mp hv).1; have := hmin.trans (H.minDegree_le_degree v); omega
/-- Every vertex in `vertB H` has degree `2` when `2 ≤ H.minDegree`. -/
lemma degree_eq_two_of_mem_vertB [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) {v : V} (hv : v ∈ vertB H) : H.degree v = 2 := by
  have := (mem_vertB_iff.mp hv).1; have := hmin.trans (H.minDegree_le_degree v); omega
/-- No hyperedge of `H` is contained in `vertA H`. -/
theorem induce_vertA_edges_eq_empty (H : UniformHypergraph 3 V) :
    (H.induce (vertA H)).edges = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro e he
  rcases mem_induce_edges_iff.mp he with ⟨heH, hsub⟩
  rcases card_pos.mp (by rw [H.edge_card e heH]; omega : 0 < #e) with ⟨v, hve⟩
  rcases (mem_vertA_iff_vertX.mp (hsub hve)).2 e heH hve with ⟨x, hxX, hxe⟩
  exact (mem_vertA_iff_vertX.mp (hsub hxe)).1 hxX

/-- **Lemma 3.5** (`cla:B is empty`): if `H` is Berge-$K_4$-saturated on at least `4` vertices
with `2 ≤ H.minDegree`, then `vertB H = ∅`. -/
theorem lem_vertB_eq_empty [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree)
    (hcard : 4 ≤ Fintype.card V) : vertB H = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro v hvB
  have hfree := (isBergeSaturated_iff.mp hsat).1; have hdv := degree_eq_two_of_mem_vertB hmin hvB
  rcases mem_vertB_iff.mp hvB with ⟨_, e, heH, hve, hdeg⟩
  rcases edge_split_pair heH hve with ⟨v₁, v₂, hv12, hv1, hv2, he_eq⟩
  have hd1 : H.degree v₁ ≤ 2 := Nat.lt_succ_iff.mp (hdeg v₁ (he_eq ▸ by simp))
  have hd2 : H.degree v₂ ≤ 2 := Nat.lt_succ_iff.mp (hdeg v₂ (he_eq ▸ by simp))
  have : #({v, v₁, v₂} : Finset V) ≤ 3 := by rw [he_eq, H.edge_card e heH]
  rcases card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega :
    0 < #(univ \ ({v, v₁, v₂} : Finset V))) with ⟨u, hu⟩
  have hnu := (mem_sdiff.mp hu).2
  have hun : u ≠ v ∧ u ≠ v₁ ∧ u ≠ v₂ := by simpa [not_or] using hnu
  have hp := fact1_part2_two hfree hv1.symm hv2.symm hv12 (he_eq.symm ▸ heH) hdv.le hd1
  have huB := fact1_part2_three (he_eq.symm ▸ heH) hdv.le hd1 hd2 hnu
  have he1 := edge_of_all_bad hsat hv1.symm hun.2.1.symm hun.1.symm hp.1 huB.2.1 huB.1
  have he2 := edge_of_all_bad hsat hv2.symm hun.2.2.symm hun.1.symm hp.2.1 huB.2.2 huB.1
  have hle := card_le_card (s := {e, {v, v₁, u}, {v, v₂, u}}) (t := H.incEdges v) fun g hg ↦ by
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨‹_›, by simp [hve]⟩
  rw [card_insert_of_notMem (by simp [(mem_notMem_ne u {v, v₁, u} e (by simp) (he_eq ▸ hnu)).symm,
      (mem_notMem_ne u {v, v₂, u} e (by simp) (he_eq ▸ hnu)).symm]),
    card_pair (mem_notMem_ne v₁ {v, v₁, u} {v, v₂, u} (by simp)
      (by simp [hv1, hv12, hun.2.1.symm])), ← degree_def] at hle; omega

/-- Corollary after Lemma 3.5: if `vertB H = ∅`, `2 ≤ H.minDegree`, and `#(vertA H) ≤ 2`,
then `Fintype.card V ≤ #H.edges`. -/
theorem card_edges_ge_of_card_vertA_le_two [Nonempty V] {H : UniformHypergraph 3 V}
    (hB : vertB H = ∅) (hmin : 2 ≤ H.minDegree) (hA : #(vertA H) ≤ 2) :
    Fintype.card V ≤ #H.edges := by
  have hsum := sum_degree_eq_mul_card_edges H
  rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H)] at hsum
  have := sum_const_mul_le (vertX H) H.degree 3 fun _ hx ↦ mem_vertX_iff.mp hx
  have := sum_const_mul_le (vertA H) H.degree 2 fun _ ha ↦
    (degree_eq_two_of_mem_vertA hmin ha).symm.le
  have := card_vertX_add_card_vertA_of_vertB_eq_empty hB; omega
end VertexPartition

/-! ### Edge types and Lemma 3.6 -/

section EdgeTypes
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A hyperedge of `H` is of **Type 1** (`2` vertices in `vertA H`, `1` in `vertX H`). -/
def IsType1Edge (H : UniformHypergraph 3 V) (e : Finset V) : Prop :=
  e ∈ H.edges ∧ #(e ∩ vertA H) = 2 ∧ #(e ∩ vertX H) = 1
/-- Definitional unfolding of `IsType1Edge H e`. -/
lemma isType1Edge_def (H : UniformHypergraph 3 V) (e : Finset V) :
    IsType1Edge H e = (e ∈ H.edges ∧ #(e ∩ vertA H) = 2 ∧ #(e ∩ vertX H) = 1) := by rfl
/-- Logical characterization of `IsType1Edge H e`. -/
@[grind =] lemma isType1Edge_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    IsType1Edge H e ↔ e ∈ H.edges ∧ #(e ∩ vertA H) = 2 ∧ #(e ∩ vertX H) = 1 := by rfl
/-- Decidability of `IsType1Edge H e`. -/
instance instDecidableIsType1Edge (H : UniformHypergraph 3 V) (e : Finset V) :
    Decidable (IsType1Edge H e) := decidable_of_iff _ isType1Edge_iff.symm
/-- A hyperedge of `H` is of **Type 2** (`1` vertex in `vertA H`, `2` in `vertX H`). -/
def IsType2Edge (H : UniformHypergraph 3 V) (e : Finset V) : Prop :=
  e ∈ H.edges ∧ #(e ∩ vertA H) = 1 ∧ #(e ∩ vertX H) = 2
/-- Definitional unfolding of `IsType2Edge H e`. -/
lemma isType2Edge_def (H : UniformHypergraph 3 V) (e : Finset V) :
    IsType2Edge H e = (e ∈ H.edges ∧ #(e ∩ vertA H) = 1 ∧ #(e ∩ vertX H) = 2) := by rfl
/-- Logical characterization of `IsType2Edge H e`. -/
@[grind =] lemma isType2Edge_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    IsType2Edge H e ↔ e ∈ H.edges ∧ #(e ∩ vertA H) = 1 ∧ #(e ∩ vertX H) = 2 := by rfl
/-- Decidability of `IsType2Edge H e`. -/
instance instDecidableIsType2Edge (H : UniformHypergraph 3 V) (e : Finset V) :
    Decidable (IsType2Edge H e) := decidable_of_iff _ isType2Edge_iff.symm
/-- No hyperedge can be simultaneously Type 1 and Type 2. -/
lemma not_isType1Edge_and_isType2Edge {H : UniformHypergraph 3 V} {e : Finset V} :
    ¬ (IsType1Edge H e ∧ IsType2Edge H e) := fun ⟨h1, h2⟩ ↦ by
  rw [isType1Edge_iff] at h1; rw [isType2Edge_iff] at h2; omega

/-- When `vertB H = ∅`, every hyperedge meeting `vertA H` is either Type 1 or Type 2. -/
theorem mem_edges_vertA_eq_isType1_or_isType2 {H : UniformHypergraph 3 V} (hB : vertB H = ∅)
    {e : Finset V} (he : e ∈ H.edges) (hne : (e ∩ vertA H).Nonempty) :
    IsType1Edge H e ∨ IsType2Edge H e := by
  have hsum : #(e ∩ vertA H) + #(e ∩ vertX H) = 3 := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_vertX_vertA H).symm), ← inter_union_distrib_left, Finset.union_comm,
      vertX_union_vertA_of_vertB_eq_empty hB, inter_univ, H.edge_card e he]
  rcases hne with ⟨a, ha⟩
  rcases (mem_vertA_iff_vertX.mp (mem_inter.mp ha).2).2 e he (mem_inter.mp ha).1 with
    ⟨x, hxX, hxe⟩
  have := card_pos.mpr ⟨a, ha⟩; have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hxX⟩⟩
  rcases (by omega : #(e ∩ vertA H) = 2 ∨ #(e ∩ vertA H) = 1) with h2 | h1
  exacts [Or.inl (isType1Edge_iff.mpr ⟨he, h2, by omega⟩),
    Or.inr (isType2Edge_iff.mpr ⟨he, h1, by omega⟩)]

private lemma isType1Edge_of_triple {H : UniformHypergraph 3 V} {a₁ a₂ x : V}
    (ha₁ : a₁ ∈ vertA H) (ha₂ : a₂ ∈ vertA H) (hne : a₁ ≠ a₂) (hx : x ∈ vertX H)
    (he : {a₁, a₂, x} ∈ H.edges) : IsType1Edge H {a₁, a₂, x} :=
  isType1Edge_iff.mpr ⟨he, by rw [inter_triple_two ha₁ ha₂ (fun h ↦ ne_AX h hx rfl),
    card_pair hne], by rw [(by ext; simp [or_comm, or_left_comm] :
      ({a₁, a₂, x} : Finset V) = {x, a₁, a₂}), inter_triple_one hx
      (fun h ↦ ne_AX ha₁ h rfl) (fun h ↦ ne_AX ha₂ h rfl), card_singleton]⟩
private lemma isType2Edge_of_triple {H : UniformHypergraph 3 V} {a x₁ x₂ : V}
    (ha : a ∈ vertA H) (hx₁ : x₁ ∈ vertX H) (hx₂ : x₂ ∈ vertX H) (hne : x₁ ≠ x₂)
    (he : {a, x₁, x₂} ∈ H.edges) : IsType2Edge H {a, x₁, x₂} :=
  isType2Edge_iff.mpr ⟨he, by rw [inter_triple_one ha (fun h ↦ ne_AX h hx₁ rfl)
    (fun h ↦ ne_AX h hx₂ rfl), card_singleton], by rw [(by ext; simp [or_comm, or_left_comm] :
      ({a, x₁, x₂} : Finset V) = {x₁, x₂, a}), inter_triple_two hx₁ hx₂
      (fun h ↦ ne_AX ha h rfl), card_pair hne]⟩
private lemma type1_edge_split {H : UniformHypergraph 3 V} {e : Finset V}
    (h1 : IsType1Edge H e) {a₁ : V} (ha₁e : a₁ ∈ e) (ha₁A : a₁ ∈ vertA H) :
    ∃ a₂ x : V, a₂ ∈ vertA H ∧ a₂ ≠ a₁ ∧ x ∈ vertX H ∧ e = {a₁, a₂, x} := by
  rcases isType1Edge_iff.mp h1 with ⟨heH, hA2, hX1⟩
  rcases card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ha₁e, ha₁A⟩), hA2] :
      #((e ∩ vertA H).erase a₁) = 1) with ⟨a₂, ha₂_eq⟩
  rcases mem_erase.mp (ha₂_eq ▸ mem_singleton_self a₂) with ⟨ha21, ha₂m⟩
  rcases card_eq_one.mp hX1 with ⟨x, hx_eq⟩
  rcases mem_inter.mp (hx_eq ▸ mem_singleton_self x) with ⟨hxe, hxX⟩
  exact ⟨a₂, x, (mem_inter.mp ha₂m).2, ha21, hxX, (edge_eq_triple_of_mem heH ha21.symm
    (ne_AX ha₁A hxX) (ne_AX (mem_inter.mp ha₂m).2 hxX) ha₁e (mem_inter.mp ha₂m).1 hxe).symm⟩

/-- Case (a) configuration of Lemma 3.6: two distinct vertices `a₁, a₂ ∈ vertA H` sharing two
Type 1 edges `{a₁, a₂, x₁}` and `{a₁, a₂, x₂}` with distinct `x₁, x₂ ∈ vertX H`. -/
def ExistsCaseA (H : UniformHypergraph 3 V) : Prop :=
  ∃ a₁ a₂ x₁ x₂ : V, a₁ ∈ vertA H ∧ a₂ ∈ vertA H ∧ a₁ ≠ a₂ ∧ x₁ ∈ vertX H ∧ x₂ ∈ vertX H ∧
    x₁ ≠ x₂ ∧ {a₁, a₂, x₁} ∈ H.edges ∧ {a₁, a₂, x₂} ∈ H.edges
/-- Definitional unfolding of `ExistsCaseA H`. -/
lemma existsCaseA_def (H : UniformHypergraph 3 V) : ExistsCaseA H =
    (∃ a₁ a₂ x₁ x₂ : V, a₁ ∈ vertA H ∧ a₂ ∈ vertA H ∧ a₁ ≠ a₂ ∧ x₁ ∈ vertX H ∧
      x₂ ∈ vertX H ∧ x₁ ≠ x₂ ∧ {a₁, a₂, x₁} ∈ H.edges ∧ {a₁, a₂, x₂} ∈ H.edges) := by rfl
/-- Logical characterization of `ExistsCaseA H`. -/
@[grind =] lemma existsCaseA_iff {H : UniformHypergraph 3 V} : ExistsCaseA H ↔
    ∃ a₁ a₂ x₁ x₂ : V, a₁ ∈ vertA H ∧ a₂ ∈ vertA H ∧ a₁ ≠ a₂ ∧ x₁ ∈ vertX H ∧
      x₂ ∈ vertX H ∧ x₁ ≠ x₂ ∧ {a₁, a₂, x₁} ∈ H.edges ∧ {a₁, a₂, x₂} ∈ H.edges := by rfl
end EdgeTypes

section EdgeTypesCont
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma case_a_witness_from_good {H : UniformHypergraph 3 V} {a₁ a₂ x₁ x₂ v : V}
    (ha₁ : a₁ ∈ vertA H) (ha₂ : a₂ ∈ vertA H) (hx₁ : x₁ ∈ vertX H) (hx₂ : x₂ ∈ vertX H)
    (hx12 : x₁ ≠ x₂) (hvn : v ≠ a₁ ∧ v ≠ a₂ ∧ v ≠ x₁ ∧ v ≠ x₂)
    (hinc1 : H.incEdges a₁ = {{a₁, a₂, x₁}, {a₁, a₂, x₂}})
    (hinc2 : H.incEdges a₂ = {{a₁, a₂, x₁}, {a₁, a₂, x₂}})
    (hgv : IsGoodPair H a₁ v ∨ IsGoodPair H a₂ v) :
    ∃ e₁ ∈ (H.incEdges x₁).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e),
      ∃ e₂ ∈ (H.incEdges x₂).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e),
      ∃ e₃ ∈ (H.incEdges x₁).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e) ∩
        (H.incEdges x₂).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e),
      v ∈ e₁ ∧ v ∈ e₂ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ := by
  obtain ⟨a, ha_inc, hg⟩ :
      ∃ a, H.incEdges a = {{a₁, a₂, x₁}, {a₁, a₂, x₂}} ∧ IsGoodPair H a v :=
    hgv.elim (fun h ↦ ⟨a₁, hinc1, h⟩) (fun h ↦ ⟨a₂, hinc2, h⟩)
  rcases isGoodPair_iff.mp hg with ⟨b, hb0, hb1⟩
  have hdeg3 := isGoodPair_core_partner_degree_ge_three b
  have coreX : ∀ {k : Fin 4}, bergeK4MinusEdge.Adj 0 k → 3 ≤ H.degree (b.toVert k) →
      b.toVert k = x₁ ∨ b.toVert k = x₂ := fun hadj hk3 ↦
    (mem_pair_of_incEdges ha_inc (hb0 ▸ bIncL b 0 _ hadj)).elim
      (fun h ↦ Or.inl (eq_third_of_mem_triple_deg (h ▸ bMemR b 0 _ hadj)
        (mem_vertA_iff.mp ha₁).1 (mem_vertA_iff.mp ha₂).1 hk3))
      (fun h ↦ Or.inr (eq_third_of_mem_triple_deg (h ▸ bMemR b 0 _ hadj)
        (mem_vertA_iff.mp ha₁).1 (mem_vertA_iff.mp ha₂).1 hk3))
  have mem_E : ∀ {q : bergeK4MinusEdge.edgeSet} {x : V}, x ∈ (b.toEdge q).1 →
      (v ∈ (b.toEdge q).1 ∨ x₁ ∈ (b.toEdge q).1 ∧ x₂ ∈ (b.toEdge q).1) →
      (b.toEdge q).1 ∈ (H.incEdges x).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e) := fun {q x} hx hc ↦ by
    have ⟨h1, h2⟩ : (b.toEdge q).1 ≠ {a₁, a₂, x₁} ∧ (b.toEdge q).1 ≠ {a₁, a₂, x₂} :=
      hc.elim (fun hv ↦ ⟨mem_notMem_ne v _ _ hv (by simp [hvn.1, hvn.2.1, hvn.2.2.1]),
          mem_notMem_ne v _ _ hv (by simp [hvn.1, hvn.2.1, hvn.2.2.2])⟩)
        fun ⟨hx1, hx2⟩ ↦ ⟨mem_notMem_ne x₂ _ _ hx2
          (by simp [(ne_AX ha₁ hx₂).symm, (ne_AX ha₂ hx₂).symm, hx12.symm]),
          mem_notMem_ne x₁ _ _ hx1 (by simp [(ne_AX ha₁ hx₁).symm, (ne_AX ha₂ hx₁).symm, hx12])⟩
    have not_in : ∀ {a'}, H.incEdges a' = {{a₁, a₂, x₁}, {a₁, a₂, x₂}} → a' ∉ (b.toEdge q).1 :=
      fun hi hm ↦ (mem_pair_of_incEdges hi (mem_incEdges_iff.mpr ⟨(b.toEdge q).2, hm⟩)).elim h1 h2
    exact mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨(b.toEdge q).2, hx⟩, not_in hinc1, not_in hinc2⟩
  have h23_p := pair_ne_mem_cases (bVNe b 2 3)
    (coreX (by decide) hdeg3.1) (coreX (by decide) hdeg3.2)
  have h23_m : x₁ ∈ (b.toEdge (k4ME 2 3)).1 ∧ x₂ ∈ (b.toEdge (k4ME 2 3)).1 :=
    h23_p.elim (fun ⟨h2, h3⟩ ↦ ⟨h2 ▸ bMemL b 2 3, h3 ▸ bMemR b 2 3⟩)
      (fun ⟨h2, h3⟩ ↦ ⟨h3 ▸ bMemR b 2 3, h2 ▸ bMemL b 2 3⟩)
  have he23 := mem_inter.mpr ⟨mem_E h23_m.1 (Or.inr h23_m), mem_E h23_m.2 (Or.inr h23_m)⟩
  have hv_e : ∀ {j : Fin 4} (hj : bergeK4MinusEdge.Adj 1 j) {x : V}, b.toVert j = x →
      (b.toEdge (k4ME 1 j hj)).1 ∈ (H.incEdges x).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e) ∧
        v ∈ (b.toEdge (k4ME 1 j hj)).1 := fun {j} hj {x} hx ↦
    ⟨mem_E (hx ▸ bMemR b 1 _ hj) (Or.inl (hb1 ▸ bMemL b 1 _ hj)), hb1 ▸ bMemL b 1 _ hj⟩
  rcases h23_p with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨he1, hv1⟩ := hv_e (by decide) h2; obtain ⟨he2, hv2⟩ := hv_e (by decide) h3
    exact ⟨_, he1, _, he2, _, he23, hv1, hv2, bENe b _ _, bENe b _ _⟩
  · obtain ⟨he1, hv1⟩ := hv_e (by decide) h3; obtain ⟨he2, hv2⟩ := hv_e (by decide) h2
    exact ⟨_, he1, _, he2, _, he23, hv1, hv2, bENe b _ _, bENe b _ _⟩

private lemma exists_coreX_ne {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H)
    (x₁ : V) : ∃ x ∈ vertX H, x ≠ x₁ ∧ x ≠ b.toVert 1 ∧ ∃ e ∈ H.incEdges (b.toVert 0), x ∈ e := by
  have hdb := isGoodPair_core_partner_degree_ge_three b
  by_cases h2 : b.toVert 2 = x₁
  · exact ⟨b.toVert 3, mem_vertX_iff.mpr hdb.2, fun h ↦ (bVNe b 2 3) (h2.trans h.symm),
      (bVNe b 1 3).symm, (b.toEdge (k4ME 0 3)).1, bIncL b 0 3, bMemR b 0 3⟩
  · exact ⟨b.toVert 2, mem_vertX_iff.mpr hdb.1, h2, (bVNe b 1 2).symm,
      (b.toEdge (k4ME 0 2)).1, bIncL b 0 2, bMemR b 0 2⟩

/-- **Lemma 3.6 (Case (a))**: if `vertB H = ∅`, `2 ≤ H.minDegree`, and Case (a) occurs in a
Berge-$K_4$-saturated $3$-graph `H`, then `Fintype.card V ≤ #H.edges`. -/
theorem lem_case_a_card_edges_ge [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hCase : ExistsCaseA H) : Fintype.card V ≤ #H.edges := by
  rcases existsCaseA_iff.mp hCase with ⟨a₁, a₂, x₁, x₂, ha₁, ha₂, ha12, hx₁, hx₂, hx12, he₁, he₂⟩
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have hd1 := degree_eq_two_of_mem_vertA hmin ha₁; have hd2 := degree_eq_two_of_mem_vertA hmin ha₂
  have hax11 := ne_AX ha₁ hx₁; have hax12 := ne_AX ha₁ hx₂
  have hax21 := ne_AX ha₂ hx₁; have hax22 := ne_AX ha₂ hx₂
  have he12 := mem_notMem_ne x₁ {a₁, a₂, x₁} {a₁, a₂, x₂} (by simp)
    (by simp [hax11.symm, hax21.symm, hx12])
  have hinc1 := incEdges_pair_eq hd1 {a₁, a₂, x₁} {a₁, a₂, x₂}
    (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) he12
  have hinc2 := incEdges_pair_eq hd2 {a₁, a₂, x₁} {a₁, a₂, x₂}
    (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) he12
  have hbad1 := fact1_part2_two hfree ha12 hax11 hax21 he₁ hd1.le hd2.le
  have hbad2 := fact1_part2_two hfree ha12 hax12 hax22 he₂ hd1.le hd2.le
  have hX4 : 4 ≤ #(vertX H) := by
    have hnot : {a₁, x₁, x₂} ∉ H.edges := notMem_of_inc_pair hinc1 (by simp)
      ⟨a₂, by simp, by simp [ha12.symm, hax21, hax22]⟩
      ⟨a₂, by simp, by simp [ha12.symm, hax21, hax22]⟩
    rcases isGoodPair_iff.mp (isGood_mid hsat hax11 hx12 hax12 hnot hbad1.2.1 hbad2.2.1)
      with ⟨bx, hbx0, hbx1⟩
    have hdb := isGoodPair_core_partner_degree_ge_three bx
    exact (by rw [card_insert_of_notMem (by simp [hbx0 ▸ bVNe bx 0 2, hbx0 ▸ bVNe bx 0 3, hx12]),
      card_insert_of_notMem (by simp [hbx1 ▸ bVNe bx 1 2, hbx1 ▸ bVNe bx 1 3]),
      card_pair (bVNe bx 2 3)] : #({x₁, x₂, bx.toVert 2, bx.toVert 3} : Finset V) = 4) ▸
      card_le_card fun z hz ↦ by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [hx₁, hx₂, hdb.1, hdb.2]
  let S : Finset V := univ \ {a₁, a₂, x₁, x₂}
  have hS_card : #S = Fintype.card V - 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem (by simp [ha12, hax11, hax12]),
      card_insert_of_notMem (by simp [hax21, hax22]), card_pair hx12]
  have hS_pos : 0 < #S := by
    have := card_vertX_add_card_vertA_of_vertB_eq_empty hB
    have := (card_pair ha12) ▸ card_le_card
      (insert_subset_iff.mpr ⟨ha₁, singleton_subset_iff.mpr ha₂⟩); omega
  let E₁ := (H.incEdges x₁).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e)
  let E₂ := (H.incEdges x₂).filter (fun e ↦ a₁ ∉ e ∧ a₂ ∉ e)
  have hdeg_ge : ∀ {x : V}, {a₁, a₂, x} ∈ H.edges →
      #((H.incEdges x).filter fun e ↦ a₁ ∉ e ∧ a₂ ∉ e) + 1 ≤ H.degree x := fun hx ↦ by
    rw [degree_def]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,
      fun h ↦ (mem_filter.mp (h ▸ mem_incEdges_iff.mpr ⟨hx, by simp⟩)).2.1 (by simp)⟩)
  have hdx1 : #E₁ + 1 ≤ H.degree x₁ := hdeg_ge he₁
  have hdx2 : #E₂ + 1 ≤ H.degree x₂ := hdeg_ge he₂
  have hE12_sum : #S + 2 ≤ #E₁ + #E₂ := case_a_deg_sum_ge S E₁ E₂ hS_pos hx12
    (fun hm ↦ (mem_sdiff.mp hm).2 (by simp)) (fun hm ↦ (mem_sdiff.mp hm).2 (by simp))
    (fun _ he ↦ mem_incEdges_iff.mp (mem_filter.mp he).1)
    (fun _ he ↦ mem_incEdges_iff.mp (mem_filter.mp he).1) fun v hv ↦ by
      have hvn : v ≠ a₁ ∧ v ≠ a₂ ∧ v ≠ x₁ ∧ v ≠ x₂ := by simpa [not_or] using (mem_sdiff.mp hv).2
      have hnot : {a₁, a₂, v} ∉ H.edges := notMem_of_inc_pair hinc1 (by simp)
        ⟨x₁, by simp, by simp [hax11.symm, hax21.symm, hvn.2.2.1.symm]⟩
        ⟨x₂, by simp, by simp [hax12.symm, hax22.symm, hvn.2.2.2.symm]⟩
      exact case_a_witness_from_good ha₁ ha₂ hx₁ hx₂ hx12 hvn hinc1 hinc2 <|
        (exists_isGoodPair_of_notMem_saturated hsat ha12 hvn.2.1.symm hvn.1.symm hnot).elim
          (fun hg ↦ absurd hg hbad1.1.not_isGoodPair) (·.elim Or.inr Or.inl)
  have hsum := sum_degree_eq_mul_card_edges H
  rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H),
    ← sum_sdiff (insert_subset_iff.mpr ⟨hx₁, singleton_subset_iff.mpr hx₂⟩),
    sum_pair hx12] at hsum
  have := sum_const_mul_le (vertX H \ {x₁, x₂}) H.degree 3 fun _ h ↦
    mem_vertX_iff.mp (mem_sdiff.mp h).1
  have := sum_const_mul_le (vertA H) H.degree 2 fun _ h ↦
    (degree_eq_two_of_mem_vertA hmin h).symm.le
  have := card_sdiff_of_subset (insert_subset_iff.mpr ⟨hx₁, singleton_subset_iff.mpr hx₂⟩)
  have := card_pair hx12; have := card_vertX_add_card_vertA_of_vertB_eq_empty hB; omega

/-- Under `#H.edges ≤ Fintype.card V`, Case (a) forces `#H.edges = Fintype.card V`. -/
theorem lem_case_a_eq_card_of_le [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hEdges : #H.edges ≤ Fintype.card V) (hCase : ExistsCaseA H) :
    #H.edges = Fintype.card V := le_antisymm hEdges (lem_case_a_card_edges_ge hsat hmin hB hCase)

/-- Whenever `#H.edges < Fintype.card V` (`vertB H = ∅`, `2 ≤ H.minDegree`), Case (a) fails. -/
theorem lem_case_a_impossible_of_lt [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hEdges : #H.edges < Fintype.card V) : ¬ ExistsCaseA H := fun hCase ↦ by
  have := lem_case_a_card_edges_ge hsat hmin hB hCase; omega

/-- **Lemma 3.6 (Case (b))**: under `vertB H = ∅` and `2 ≤ H.minDegree`, no vertex `a₁ ∈ vertA H`
has two Type 1 hyperedges `{a₁, a₂, x₁}` and `{a₁, a₃, x₁}` sharing `x₁ ∈ vertX H` with
distinct `a₂, a₃ ∈ vertA H`. -/
theorem lem_not_case_b [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    {a₁ a₂ a₃ x₁ : V} (ha₁ : a₁ ∈ vertA H) (ha₂ : a₂ ∈ vertA H) (ha₃ : a₃ ∈ vertA H)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hx₁ : x₁ ∈ vertX H)
    (he₁ : {a₁, a₂, x₁} ∈ H.edges) (he₂ : {a₁, a₃, x₁} ∈ H.edges) : False := by
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have hd1 := degree_eq_two_of_mem_vertA hmin ha₁; have hd2 := degree_eq_two_of_mem_vertA hmin ha₂
  have hax2 := ne_AX ha₂ hx₁; have hax3 := ne_AX ha₃ hx₁
  have hinc1 := incEdges_pair_eq hd1 {a₁, a₂, x₁} {a₁, a₃, x₁}
    (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩)
    (mem_notMem_ne a₂ {a₁, a₂, x₁} {a₁, a₃, x₁} (by simp) (by simp [h12.symm, h23, hax2]))
  have hbad_all : ∀ v : V, v ≠ a₁ → IsBadPair H a₁ v := fun v hva₁ ↦
    isBadPair_iff.mpr ⟨hva₁.symm, fun hg ↦ by
      rcases isGoodPair_iff.mp hg with ⟨b, hb0, _⟩
      have hd3 := isGoodPair_core_partner_degree_ge_three b
      have step : ∀ {k : Fin 4}, bergeK4MinusEdge.Adj 0 k → 3 ≤ H.degree (b.toVert k) →
          b.toVert k = x₁ := fun hk hk3 ↦ (mem_pair_of_incEdges hinc1 (hb0 ▸ bIncL b 0 _ hk)).elim
        (fun h ↦ eq_third_of_mem_triple_deg (h ▸ bMemR b 0 _ hk)
          (mem_vertA_iff.mp ha₁).1 (mem_vertA_iff.mp ha₂).1 hk3)
        (fun h ↦ eq_third_of_mem_triple_deg (h ▸ bMemR b 0 _ hk)
          (mem_vertA_iff.mp ha₁).1 (mem_vertA_iff.mp ha₃).1 hk3)
      exact (bVNe b 2 3) ((step (by decide) hd3.1).trans (step (by decide) hd3.2).symm)⟩
  have hgood_other : ∀ u v : V, u ≠ a₁ → v ≠ a₁ → u ≠ v →
      ({a₁, u, v} : Finset V) ≠ {a₁, a₂, x₁} → ({a₁, u, v} : Finset V) ≠ {a₁, a₃, x₁} →
      IsGoodPair H u v := fun u v hua₁ hva₁ huv hp2 hp3 ↦ isGood_mid hsat hua₁.symm huv
    hva₁.symm (fun hm ↦ (mem_pair_of_incEdges hinc1 (mem_incEdges_iff.mpr ⟨hm, by simp⟩)).elim
      hp2 hp3) (hbad_all u hua₁) (hbad_all v hva₁)
  rcases isGoodPair_iff.mp (hgood_other a₂ a₃ h12.symm h13.symm h23
    (mem_notMem_ne a₃ {a₁, a₂, a₃} {a₁, a₂, x₁} (by simp) (by simp [h13.symm, h23.symm, hax3]))
    (mem_notMem_ne a₂ {a₁, a₂, a₃} {a₁, a₃, x₁} (by simp) (by simp [h12.symm, h23, hax2]))) with
    ⟨b, hb0, _⟩
  rcases exists_coreX_ne b x₁ with ⟨x₂, hx₂, hx21, _, e', he'2, hx2e'⟩
  rw [hb0] at he'2; rcases mem_incEdges_iff.mp he'2 with ⟨he'H, ha2e'⟩
  have ha2_x2 := ne_AX ha₂ hx₂; have hx2_a1 := (ne_AX ha₁ hx₂).symm
  have hx2_a3 := (ne_AX ha₃ hx₂).symm
  rcases edge_split_pair he'H ha2e' with ⟨u, v, huv, hua2, hva2, he'_eq⟩
  obtain ⟨w, hwa2, hwx2, hwe'⟩ := (by
    rcases (by simpa [ha2_x2.symm, ← he'_eq] using hx2e' : x₂ = u ∨ x₂ = v) with rfl | rfl
    exacts [⟨v, hva2, huv.symm, he'_eq ▸ by simp⟩,
      ⟨u, hua2, huv, he'_eq ▸ by simp⟩] : ∃ w, w ≠ a₂ ∧ w ≠ x₂ ∧ w ∈ e')
  have hwa1 : w ≠ a₁ := fun h ↦ by
    rcases mem_pair_of_incEdges hinc1 (mem_incEdges_iff.mpr ⟨he'H, h ▸ hwe'⟩) with rfl | rfl <;>
      simp [hx2_a1, ha2_x2.symm, hx2_a3, hx21] at hx2e'
  rcases mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ w) with hwX | hwA
  · exact (fact1_part2_one hfree ha2_x2 hwa2.symm hwx2.symm
      (edge_eq_triple_of_mem he'H ha2_x2 hwa2.symm hwx2.symm ha2e' hx2e' hwe' ▸ he'H)
      hd2.le).not_isGoodPair (hgood_other x₂ w hx2_a1 hwa1 hwx2.symm
        (mem_notMem_ne x₂ {a₁, x₂, w} {a₁, a₂, x₁} (by simp)
          (by simp [hx2_a1, ha2_x2.symm, hx21]))
        (mem_notMem_ne x₂ {a₁, x₂, w} {a₁, a₃, x₁} (by simp) (by simp [hx2_a1, hx2_a3, hx21])))
  · exact (fact1_part2_two hfree hwa2 hwx2 ha2_x2
      (edge_eq_triple_of_mem he'H hwa2 hwx2 ha2_x2 hwe' ha2e' hx2e' ▸ he'H)
      (degree_eq_two_of_mem_vertA hmin hwA).le hd2.le).1.not_isGoodPair
      (hgood_other w a₂ hwa1 h12.symm hwa2
        (mem_notMem_ne w {a₁, w, a₂} {a₁, a₂, x₁} (by simp) (by simp [hwa1, ne_AX hwA hx₁, hwa2]))
        (mem_notMem_ne a₂ {a₁, w, a₂} {a₁, a₃, x₁} (by simp) (by simp [h12.symm, h23, hax2])))

/-- Whenever Case (a) does not occur, distinct vertices in `vertA H` have codegree `≤ 1`. -/
theorem codegree_vertA_pair_le_one {H : UniformHypergraph 3 V} (hNoA : ¬ ExistsCaseA H)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ vertA H) (ha₂ : a₂ ∈ vertA H) (hne : a₁ ≠ a₂) :
    H.codegree {a₁, a₂} ≤ 1 := by
  rw [← card_pairNeighbors_eq_codegree hne]; by_contra hlt
  rcases one_lt_card.mp (by omega : 2 ≤ #(pairNeighbors H a₁ a₂)) with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
  rcases mem_pairNeighbors_iff.mp hv₁ with ⟨_, _, _, he₁⟩
  rcases mem_pairNeighbors_iff.mp hv₂ with ⟨_, _, _, he₂⟩
  have extractX : ∀ {v : V}, {a₁, a₂, v} ∈ H.edges → v ∈ vertX H := fun {v} he ↦ by
    rcases (mem_vertA_iff_vertX.mp ha₁).2 _ he (by simp) with ⟨x, hxX, hxm⟩
    rcases (by simpa using hxm : x = a₁ ∨ x = a₂ ∨ x = v) with rfl | rfl | rfl
    exacts [absurd hxX (mem_vertA_iff_vertX.mp ha₁).1,
      absurd hxX (mem_vertA_iff_vertX.mp ha₂).1, hxX]
  exact hNoA (existsCaseA_iff.mpr
    ⟨a₁, a₂, v₁, v₂, ha₁, ha₂, hne, extractX he₁, extractX he₂, hv12, he₁, he₂⟩)
end EdgeTypesCont

/-! ### Partition `(A₁, A₂, A₃, A₄)` and Claim 3.7 -/

section VertAPartitionAndClaim37
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices in `vertA H` whose incident hyperedges are all Type 1 (`A₁`). -/
def vertA1 (H : UniformHypergraph 3 V) : Finset V :=
  (vertA H).filter fun a ↦ ∀ e ∈ H.incEdges a, IsType1Edge H e
/-- Definitional unfolding of `vertA1 H`. -/
lemma vertA1_def (H : UniformHypergraph 3 V) :
    vertA1 H = (vertA H).filter fun a ↦ ∀ e ∈ H.incEdges a, IsType1Edge H e := by rfl
/-- Membership characterization of `vertA1 H`. -/
@[grind =] lemma mem_vertA1_iff {H : UniformHypergraph 3 V} {a : V} :
    a ∈ vertA1 H ↔ a ∈ vertA H ∧ ∀ e ∈ H.incEdges a, IsType1Edge H e := by simp [vertA1_def]
/-- Vertices in `vertA H` having a neighbor in `vertA1 H` (`A₂`). -/
def vertA2 (H : UniformHypergraph 3 V) : Finset V :=
  (vertA H).filter fun a ↦ ∃ a₁ ∈ vertA1 H, a ∈ incNeighbors H a₁
/-- Definitional unfolding of `vertA2 H`. -/
lemma vertA2_def (H : UniformHypergraph 3 V) :
    vertA2 H = (vertA H).filter fun a ↦ ∃ a₁ ∈ vertA1 H, a ∈ incNeighbors H a₁ := by rfl
/-- Membership characterization of `vertA2 H`. -/
@[grind =] lemma mem_vertA2_iff {H : UniformHypergraph 3 V} {a : V} :
    a ∈ vertA2 H ↔ a ∈ vertA H ∧ ∃ a₁ ∈ vertA1 H, a ∈ incNeighbors H a₁ := by simp [vertA2_def]
/-- Vertices in `vertA H \ (vertA1 H ∪ vertA2 H)` incident to at least one Type 1 edge (`A₃`). -/
def vertA3 (H : UniformHypergraph 3 V) : Finset V :=
  (vertA H \ (vertA1 H ∪ vertA2 H)).filter fun a ↦ ∃ e ∈ H.incEdges a, IsType1Edge H e
/-- Definitional unfolding of `vertA3 H`. -/
lemma vertA3_def (H : UniformHypergraph 3 V) : vertA3 H =
    (vertA H \ (vertA1 H ∪ vertA2 H)).filter fun a ↦ ∃ e ∈ H.incEdges a, IsType1Edge H e := by rfl
/-- Membership characterization of `vertA3 H`. -/
@[grind =] lemma mem_vertA3_iff {H : UniformHypergraph 3 V} {a : V} : a ∈ vertA3 H ↔
    a ∈ vertA H ∧ a ∉ vertA1 H ∧ a ∉ vertA2 H ∧ ∃ e ∈ H.incEdges a, IsType1Edge H e := by
  simp [vertA3_def, and_assoc]
/-- Vertices in `vertA H` whose incident hyperedges are all Type 2 (`A₄`). -/
def vertA4 (H : UniformHypergraph 3 V) : Finset V :=
  (vertA H).filter fun a ↦ ∀ e ∈ H.incEdges a, IsType2Edge H e
/-- Definitional unfolding of `vertA4 H`. -/
lemma vertA4_def (H : UniformHypergraph 3 V) :
    vertA4 H = (vertA H).filter fun a ↦ ∀ e ∈ H.incEdges a, IsType2Edge H e := by rfl
/-- Membership characterization of `vertA4 H`. -/
@[grind =] lemma mem_vertA4_iff {H : UniformHypergraph 3 V} {a : V} :
    a ∈ vertA4 H ↔ a ∈ vertA H ∧ ∀ e ∈ H.incEdges a, IsType2Edge H e := by simp [vertA4_def]
/-- Hyperedges of `H` meeting `vertA H` (`E(H[A, X])`). -/
def edgesMeetingVertA (H : UniformHypergraph 3 V) : Finset (Finset V) :=
  H.edges.filter fun e ↦ (e ∩ vertA H).Nonempty
/-- Definitional unfolding of `edgesMeetingVertA H`. -/
lemma edgesMeetingVertA_def (H : UniformHypergraph 3 V) :
    edgesMeetingVertA H = H.edges.filter fun e ↦ (e ∩ vertA H).Nonempty := by rfl
/-- Membership characterization of `edgesMeetingVertA H`. -/
@[grind =] lemma mem_edgesMeetingVertA_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    e ∈ edgesMeetingVertA H ↔ e ∈ H.edges ∧ (e ∩ vertA H).Nonempty := by
  simp [edgesMeetingVertA_def]
/-- Hyperedges of `H` contained in `vertX H` (`E(H[X])`). -/
def edgesWithinVertX (H : UniformHypergraph 3 V) : Finset (Finset V) := (H.induce (vertX H)).edges
/-- Definitional unfolding of `edgesWithinVertX H`. -/
lemma edgesWithinVertX_def (H : UniformHypergraph 3 V) :
    edgesWithinVertX H = (H.induce (vertX H)).edges := by rfl
/-- Membership characterization of `edgesWithinVertX H`. -/
@[grind =] lemma mem_edgesWithinVertX_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    e ∈ edgesWithinVertX H ↔ e ∈ H.edges ∧ e ⊆ vertX H := by
  rw [edgesWithinVertX_def, mem_induce_edges_iff]
/-- When `vertB H = ∅`, `#H.edges = #(edgesMeetingVertA H) + #(edgesWithinVertX H)`. -/
lemma card_edges_eq_meetingVertA_add_withinVertX {H : UniformHypergraph 3 V} (hB : vertB H = ∅) :
    #H.edges = #(edgesMeetingVertA H) + #(edgesWithinVertX H) := by
  rw [← show edgesMeetingVertA H ∪ edgesWithinVertX H = H.edges by
    ext e; simp only [mem_union, mem_edgesMeetingVertA_iff, mem_edgesWithinVertX_iff]
    refine ⟨(·.elim And.left And.left), fun he ↦ ?_⟩
    by_cases hne : (e ∩ vertA H).Nonempty
    · exact Or.inl ⟨he, hne⟩
    · exact Or.inr ⟨he, fun v hv ↦ (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸
        mem_univ v)).resolve_right fun hA ↦ hne ⟨v, mem_inter.mpr ⟨hv, hA⟩⟩⟩,
    card_union_of_disjoint (disjoint_left.mpr fun _ hA hX ↦ let ⟨_, ha⟩ :=
      (mem_edgesMeetingVertA_iff.mp hA).2
      ne_AX (mem_inter.mp ha).2 ((mem_edgesWithinVertX_iff.mp hX).2 (mem_inter.mp ha).1) rfl)]

private lemma type2_edge_of_vertA1_partner {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a₁ a₂ x₁ x₂ : V} (ha₁ : a₁ ∈ vertA H)
    (ha₂ : a₂ ∈ vertA H) (hx₂ : x₂ ∈ vertX H) (ha12 : a₁ ≠ a₂) (hbad12 : IsBadPair H a₁ a₂)
    (hbad1x : IsBadPair H a₁ x₂) {e₃ : Finset V} (hinc2 : H.incEdges a₂ = {{a₁, a₂, x₁}, e₃})
    (hx2_e3 : x₂ ∈ e₃) (hnot : {a₁, a₂, x₂} ∉ H.edges) : IsType2Edge H e₃ := by
  rcases isGoodPair_iff.mp (isGood_mid hsat ha12 (ne_AX ha₂ hx₂) (ne_AX ha₁ hx₂)
    hnot hbad12 hbad1x) with ⟨b, hb0, hb1⟩
  rcases exists_coreX_ne b x₁ with ⟨x₃, hx₃, hx31, hx32, e', he'2, hx3e'⟩
  rw [hb0] at he'2; rw [hb1] at hx32
  have he'_eq : e' = e₃ := (mem_pair_of_incEdges hinc2 he'2).resolve_left fun h ↦ by
    have : x₃ ∈ ({a₁, a₂, x₁} : Finset V) := h ▸ hx3e'
    simp [(ne_AX ha₁ hx₃).symm, (ne_AX ha₂ hx₃).symm, hx31] at this
  rcases mem_incEdges_iff.mp (he'_eq ▸ he'2) with ⟨he3H, ha2_e3⟩
  rcases (edge_eq_triple_of_mem he3H (ne_AX ha₂ hx₂) (ne_AX ha₂ hx₃) hx32.symm ha2_e3
    hx2_e3 (he'_eq ▸ hx3e')).symm with rfl
  exact isType2Edge_of_triple ha₂ hx₂ hx₃ hx32.symm he3H

/-- **Claim 3.7 (local structure around `vertA1 H`)**: for `a₁ ∈ vertA1 H`, its two neighbors
`a₂, a₃ ∈ vertA2 H` (`≠ a₁`) have distinct `vertX H` partners `x₁, x₂` and Type 2 other edges. -/
theorem type2_edges_of_adj_vertA1 [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) {a₁ : V} (ha₁ : a₁ ∈ vertA1 H) :
    ∃ a₂ a₃ x₁ x₂ : V,
      a₂ ∈ vertA2 H ∧ a₃ ∈ vertA2 H ∧ a₂ ≠ a₁ ∧ a₃ ≠ a₁ ∧ a₂ ≠ a₃ ∧
      x₁ ∈ vertX H ∧ x₂ ∈ vertX H ∧ x₁ ≠ x₂ ∧
      H.incEdges a₁ = {{a₁, a₂, x₁}, {a₁, a₃, x₂}} ∧
      ∃ e₃ e₄ : Finset V,
        e₃ ≠ {a₁, a₂, x₁} ∧ e₄ ≠ {a₁, a₃, x₂} ∧
        H.incEdges a₂ = {{a₁, a₂, x₁}, e₃} ∧ H.incEdges a₃ = {{a₁, a₃, x₂}, e₄} ∧
        IsType2Edge H e₃ ∧ IsType2Edge H e₄ ∧ x₂ ∈ e₃ ∧ x₁ ∈ e₄ := by
  rcases mem_vertA1_iff.mp ha₁ with ⟨ha₁A, htype1⟩
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have hd1 := degree_eq_two_of_mem_vertA hmin ha₁A
  rcases card_eq_two.mp (degree_def H a₁ ▸ hd1) with ⟨e₁, e₂, he12, hinc1⟩
  have he1i : e₁ ∈ H.incEdges a₁ := hinc1 ▸ mem_insert_self _ _
  have he2i : e₂ ∈ H.incEdges a₁ := hinc1 ▸ mem_insert_of_mem (mem_singleton_self _)
  rcases type1_edge_split (htype1 e₁ he1i) (mem_incEdges_iff.mp he1i).2 ha₁A with
    ⟨a₂, x₁, ha₂A, ha21, hx₁, rfl⟩
  rcases type1_edge_split (htype1 e₂ he2i) (mem_incEdges_iff.mp he2i).2 ha₁A with
    ⟨a₃, x₂, ha₃A, ha31, hx₂, rfl⟩
  have he1H := (mem_incEdges_iff.mp he1i).1; have he2H := (mem_incEdges_iff.mp he2i).1
  have ha23 : a₂ ≠ a₃ := fun h ↦ by subst h; exact hNoA (existsCaseA_iff.mpr
    ⟨a₁, a₂, x₁, x₂, ha₁A, ha₂A, ha21.symm, hx₁, hx₂, fun hx ↦ he12 (hx ▸ rfl), he1H, he2H⟩)
  have hx12 : x₁ ≠ x₂ := by
    rintro rfl
    exact lem_not_case_b hsat hmin hB ha₁A ha₂A ha₃A ha21.symm ha31.symm ha23 hx₁ he1H he2H
  have mkA2 : ∀ {a x : V}, a ∈ vertA H → a ≠ a₁ → {a₁, a, x} ∈ H.edges → a ∈ vertA2 H :=
    fun ha hne he ↦ mem_vertA2_iff.mpr
      ⟨ha, a₁, ha₁, mem_incNeighbors_iff.mpr ⟨hne, _, he, by simp, by simp⟩⟩
  rcases exists_other_incEdge (degree_eq_two_of_mem_vertA hmin ha₂A)
    (mem_incEdges_iff.mpr ⟨he1H, by simp⟩) with ⟨e₃, _, he3_ne, hinc2⟩
  rcases exists_other_incEdge (degree_eq_two_of_mem_vertA hmin ha₃A)
    (mem_incEdges_iff.mpr ⟨he2H, by simp⟩) with ⟨e₄, _, he4_ne, hinc3⟩
  have hbad1 := fact1_part2_two hfree ha21.symm (ne_AX ha₁A hx₁) (ne_AX ha₂A hx₁) he1H
    hd1.le (degree_eq_two_of_mem_vertA hmin ha₂A).le
  have hbad2 := fact1_part2_two hfree ha31.symm (ne_AX ha₁A hx₂) (ne_AX ha₃A hx₂) he2H
    hd1.le (degree_eq_two_of_mem_vertA hmin ha₃A).le
  have hnot123 : {a₁, a₂, a₃} ∉ H.edges := notMem_of_inc_pair hinc1 (by simp)
    ⟨x₁, by simp, by simp [(ne_AX ha₁A hx₁).symm, (ne_AX ha₂A hx₁).symm, (ne_AX ha₃A hx₁).symm]⟩
    ⟨x₂, by simp, by simp [(ne_AX ha₁A hx₂).symm, (ne_AX ha₂A hx₂).symm, (ne_AX ha₃A hx₂).symm]⟩
  have hx23 : x₂ ∈ e₃ ∧ x₁ ∈ e₄ := by
    rcases isGoodPair_iff.mp (isGood_mid hsat ha21.symm ha23 ha31.symm hnot123 hbad1.1 hbad2.1)
      with ⟨b, hb0, hb1⟩
    have hdb := isGoodPair_core_partner_degree_ge_three b
    have hx_e : ∀ {i k : Fin 4} {hk : bergeK4MinusEdge.Adj i k} {a' x' : V}, H.degree a' < 3 →
        k = 2 ∨ k = 3 → (b.toEdge (k4ME i k hk)).1 = {a₁, a', x'} → b.toVert k = x' :=
      fun {i k hk a' x'} ha' h23 hEq ↦ eq_third_of_mem_triple_deg (hEq ▸ bMemR b i k hk)
        (mem_vertA_iff.mp ha₁A).1 ha' (h23.elim (· ▸ hdb.1) (· ▸ hdb.2))
    have hd2 := (mem_vertA_iff.mp ha₂A).1; have hd3 := (mem_vertA_iff.mp ha₃A).1
    rcases pair_ne_mem_cases (bENe b (k4ME 0 2) (k4ME 0 3))
      (mem_pair_of_incEdges hinc2 (hb0 ▸ bIncL b 0 2))
      (mem_pair_of_incEdges hinc2 (hb0 ▸ bIncL b 0 3)) with ⟨h02, h03⟩ | ⟨h02, h03⟩ <;>
      rcases pair_ne_mem_cases (bENe b (k4ME 1 2) (k4ME 1 3))
        (mem_pair_of_incEdges hinc3 (hb1 ▸ bIncL b 1 2))
        (mem_pair_of_incEdges hinc3 (hb1 ▸ bIncL b 1 3)) with ⟨h12, h13⟩ | ⟨h12, h13⟩
    · exact absurd ((hx_e hd2 (Or.inl rfl) h02).symm.trans (hx_e hd3 (Or.inl rfl) h12)) hx12
    · exact ⟨hx_e hd3 (Or.inr rfl) h13 ▸ h03 ▸ bMemR b 0 3,
        hx_e hd2 (Or.inl rfl) h02 ▸ h12 ▸ bMemR b 1 2⟩
    · exact ⟨hx_e hd3 (Or.inl rfl) h12 ▸ h02 ▸ bMemR b 0 2,
        hx_e hd2 (Or.inr rfl) h03 ▸ h13 ▸ bMemR b 1 3⟩
    · exact absurd ((hx_e hd2 (Or.inr rfl) h03).symm.trans (hx_e hd3 (Or.inr rfl) h13)) hx12
  exact ⟨a₂, a₃, x₁, x₂, mkA2 ha₂A ha21 he1H, mkA2 ha₃A ha31 he2H, ha21, ha31, ha23, hx₁, hx₂,
    hx12, hinc1, e₃, e₄, he3_ne, he4_ne, hinc2, hinc3,
    type2_edge_of_vertA1_partner hsat ha₁A ha₂A hx₂ ha21.symm hbad1.1 hbad2.2.1 hinc2 hx23.1
      (notMem_of_inc_pair hinc1 (by simp)
        ⟨x₁, by simp, by simp [(ne_AX ha₁A hx₁).symm, (ne_AX ha₂A hx₁).symm, hx12]⟩
        ⟨a₃, by simp, by simp [ha31, ha23.symm, ne_AX ha₃A hx₂]⟩),
    type2_edge_of_vertA1_partner hsat ha₁A ha₃A hx₁ ha31.symm hbad2.1 hbad1.2.1 hinc3 hx23.2
      (notMem_of_inc_pair hinc1 (by simp)
        ⟨a₂, by simp, by simp [ha21, ha23, ne_AX ha₂A hx₁]⟩
        ⟨x₂, by simp, by simp [(ne_AX ha₁A hx₂).symm, (ne_AX ha₃A hx₂).symm, hx12.symm]⟩),
    hx23⟩

private lemma vertA2_incEdges_structure [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) {a : V} (ha : a ∈ vertA2 H) :
    ∃ a₁ ∈ vertA1 H, ∃ e₁ e₂ : Finset V, e₁ ≠ e₂ ∧ H.incEdges a = {e₁, e₂} ∧
      IsType1Edge H e₁ ∧ a₁ ∈ e₁ ∧ IsType2Edge H e₂ := by
  rcases mem_vertA2_iff.mp ha with ⟨haA, a₁, ha₁, ha_nei⟩
  rcases mem_incNeighbors_iff.mp ha_nei with ⟨haa₁, e, heH, ha₁e, hae⟩
  rcases type2_edges_of_adj_vertA1 hsat hmin hB hNoA ha₁ with ⟨a₂, a₃, x₁, x₂, _, _, ha21, ha31,
    _, hx₁, hx₂, _, hinc1, e₃, e₄, he3_ne, he4_ne, hinc2, hinc3, hty3, hty4, _⟩
  have ha₁A := (mem_vertA1_iff.mp ha₁).1
  rcases mem_pair_of_incEdges hinc1 (mem_incEdges_iff.mpr ⟨heH, ha₁e⟩) with rfl | rfl
  · rcases (by simpa [haa₁] using hae : a = a₂ ∨ a = x₁).resolve_right (ne_AX haA hx₁) with rfl
    exact ⟨a₁, ha₁, _, _, he3_ne.symm, hinc2,
      isType1Edge_of_triple ha₁A haA ha21.symm hx₁ heH, by simp, hty3⟩
  · rcases (by simpa [haa₁] using hae : a = a₃ ∨ a = x₂).resolve_right (ne_AX haA hx₂) with rfl
    exact ⟨a₁, ha₁, _, _, he4_ne.symm, hinc3,
      isType1Edge_of_triple ha₁A haA ha31.symm hx₂ heH, by simp, hty4⟩

/-- **Claim 3.7**: `(vertA1 H, vertA2 H, vertA3 H, vertA4 H)` partitions `vertA H`. -/
theorem vertA_partition [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) :
    Disjoint (vertA1 H) (vertA2 H) ∧ Disjoint (vertA1 H) (vertA3 H) ∧
      Disjoint (vertA1 H) (vertA4 H) ∧ Disjoint (vertA2 H) (vertA3 H) ∧
      Disjoint (vertA2 H) (vertA4 H) ∧ Disjoint (vertA3 H) (vertA4 H) ∧
      vertA1 H ∪ vertA2 H ∪ vertA3 H ∪ vertA4 H = vertA H := by
  have d14 : Disjoint (vertA1 H) (vertA4 H) := disjoint_left.mpr fun a h1 h4 ↦ by
    rcases card_pos.mp (by rw [← degree_def, degree_eq_two_of_mem_vertA hmin
      (mem_vertA1_iff.mp h1).1]; omega : 0 < #(H.incEdges a)) with ⟨e, he⟩
    exact not_isType1Edge_and_isType2Edge
      ⟨(mem_vertA1_iff.mp h1).2 e he, (mem_vertA4_iff.mp h4).2 e he⟩
  have hu : vertA1 H ∪ vertA2 H ∪ vertA3 H ∪ vertA4 H = vertA H := by
    ext a; simp only [mem_union]
    refine ⟨by rintro (((h | h) | h) | h); exacts [(mem_vertA1_iff.mp h).1,
      (mem_vertA2_iff.mp h).1, (mem_vertA3_iff.mp h).1, (mem_vertA4_iff.mp h).1], fun haA ↦ ?_⟩
    by_cases h1 : a ∈ vertA1 H; · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : a ∈ vertA2 H; · exact Or.inl (Or.inl (Or.inr h2))
    by_cases h3 : ∃ e ∈ H.incEdges a, IsType1Edge H e
    · exact Or.inl (Or.inr (mem_vertA3_iff.mpr ⟨haA, h1, h2, h3⟩))
    · exact Or.inr (mem_vertA4_iff.mpr ⟨haA, fun e he ↦ (mem_edges_vertA_eq_isType1_or_isType2 hB
        (mem_incEdges_iff.mp he).1 ⟨a, mem_inter.mpr ⟨(mem_incEdges_iff.mp he).2,
          haA⟩⟩).resolve_left fun h1' ↦ h3 ⟨e, he, h1'⟩⟩)
  exact ⟨disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨_, _, _, e₂, _, hi, _, _, ht2⟩ := vertA2_incEdges_structure hsat hmin hB hNoA h2
      not_isType1Edge_and_isType2Edge ⟨(mem_vertA1_iff.mp h1).2 e₂ (hi ▸ by simp), ht2⟩,
    disjoint_left.mpr fun _ _ h ↦ (mem_vertA3_iff.mp h).2.1 ‹_›, d14,
    disjoint_left.mpr fun _ _ h ↦ (mem_vertA3_iff.mp h).2.2.1 ‹_›,
    disjoint_left.mpr fun _ h2 h4 ↦
      let ⟨_, _, e₁, _, _, hi, ht1, _⟩ := vertA2_incEdges_structure hsat hmin hB hNoA h2
      not_isType1Edge_and_isType2Edge ⟨ht1, (mem_vertA4_iff.mp h4).2 e₁ (hi ▸ by simp)⟩,
    disjoint_left.mpr fun _ h3 h4 ↦ let ⟨e, he, ht1⟩ := (mem_vertA3_iff.mp h3).2.2.2
      not_isType1Edge_and_isType2Edge ⟨ht1, (mem_vertA4_iff.mp h4).2 e he⟩, hu⟩

/-- Cardinality of `vertA H` equals `#(vertA1 H) + #(vertA2 H) + #(vertA3 H) + #(vertA4 H)`. -/
lemma card_vertA_eq_sum_parts [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) :
    #(vertA H) = #(vertA1 H) + #(vertA2 H) + #(vertA3 H) + #(vertA4 H) := by
  rcases vertA_partition hsat hmin hB hNoA with ⟨d12, d13, d14, d23, d24, d34, hu⟩
  rw [← hu, card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩), card_union_of_disjoint d12]

/-- Every `a₂ ∈ vertA2 H` has a unique neighbor in `vertA1 H`, so
`#(vertA2 H) = 2 * #(vertA1 H)`. -/
theorem card_vertA2_eq_two_mul_card_vertA1 [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) : #(vertA2 H) = 2 * #(vertA1 H) := by
  let F : V → Finset V := fun a₁ ↦ incNeighbors H a₁ ∩ vertA H
  have hbiU : vertA2 H = (vertA1 H).biUnion F := by
    ext a; simp only [mem_vertA2_iff, mem_biUnion, F, mem_inter]; tauto
  have hcard2 : ∀ a₁ ∈ vertA1 H, #(F a₁) = 2 := fun a₁ ha₁ ↦ by
    rcases type2_edges_of_adj_vertA1 hsat hmin hB hNoA ha₁ with
      ⟨a₂, a₃, x₁, x₂, ha₂, ha₃, ha21, ha31, ha23, hx₁, hx₂, _, hinc, _⟩
    rw [show F a₁ = {a₂, a₃} by
      ext z; simp only [F, mem_inter, mem_incNeighbors_iff, mem_insert, mem_singleton]
      refine ⟨fun ⟨⟨hza1, e, heH, ha1e, hze⟩, hzA⟩ ↦ ?_, fun h ↦ h.elim
        (fun hz ↦ ⟨⟨hz ▸ ha21, _, (mem_incEdges_iff.mp (hinc ▸ mem_insert_self _ _)).1,
          by simp, by simp [hz]⟩, hz ▸ (mem_vertA2_iff.mp ha₂).1⟩)
        (fun hz ↦ ⟨⟨hz ▸ ha31, _, (mem_incEdges_iff.mp (hinc ▸ mem_insert_of_mem
          (mem_singleton_self _))).1, by simp, by simp [hz]⟩, hz ▸ (mem_vertA2_iff.mp ha₃).1⟩)⟩
      rcases mem_pair_of_incEdges hinc (mem_incEdges_iff.mpr ⟨heH, ha1e⟩) with rfl | rfl <;>
        simp only [mem_insert, mem_singleton, hza1, false_or] at hze
      exacts [Or.inl (hze.resolve_right (ne_AX hzA hx₁)),
        Or.inr (hze.resolve_right (ne_AX hzA hx₂))], card_pair ha23]
  have hdisj : (vertA1 H : Set V).PairwiseDisjoint F := fun a₁ ha₁ a₁' ha₁' hne ↦ by
    rw [Function.onFun, disjoint_left]; intro a haF haF'
    rcases mem_inter.mp haF with ⟨ha_n1, haA⟩; have ha_n1' := (mem_inter.mp haF').1
    rcases vertA2_incEdges_structure hsat hmin hB hNoA
      (mem_vertA2_iff.mpr ⟨haA, a₁, ha₁, ha_n1⟩) with ⟨_, _, e₁, e₂, _, hinc_a, hty1, _, hty2⟩
    rcases mem_incNeighbors_iff.mp ha_n1 with ⟨haa1, ea, heaH, ha1_ea, ha_ea⟩
    rcases mem_incNeighbors_iff.mp ha_n1' with ⟨haa1', ea', hea'H, ha1'_ea', ha_ea'⟩
    have uniq_e : ∀ {u eu}, u ∈ vertA1 H → eu ∈ H.edges → u ∈ eu → a ∈ eu → eu = e₁ :=
      fun {u eu} hu heuH hue haeu ↦ (mem_pair_of_incEdges hinc_a (mem_incEdges_iff.mpr
        ⟨heuH, haeu⟩)).elim id fun h ↦ absurd ⟨(mem_vertA1_iff.mp hu).2 eu
          (mem_incEdges_iff.mpr ⟨heuH, hue⟩), h ▸ hty2⟩ not_isType1Edge_and_isType2Edge
    have hle := card_le_card (s := {a, a₁, a₁'}) (t := e₁ ∩ vertA H) (insert_subset_iff.mpr
      ⟨mem_inter.mpr ⟨uniq_e ha₁ heaH ha1_ea ha_ea ▸ ha_ea, haA⟩, insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨uniq_e ha₁ heaH ha1_ea ha_ea ▸ ha1_ea, (mem_vertA1_iff.mp ha₁).1⟩,
          singleton_subset_iff.mpr (mem_inter.mpr
            ⟨uniq_e ha₁' hea'H ha1'_ea' ha_ea' ▸ ha1'_ea', (mem_vertA1_iff.mp ha₁').1⟩)⟩⟩)
    rw [card_insert_of_notMem (by simp [haa1, haa1']), card_pair hne,
      (isType1Edge_iff.mp hty1).2.1] at hle; omega
  rw [hbiU, card_biUnion hdisj]; exact sum_eq_mul_card (vertA1 H) (fun a ↦ #(F a)) 2 hcard2

/-- Exact double counting identity for edges meeting `vertA H`:
`8 * #(vertA1 H) + 3 * #(vertA3 H) + 4 * #(vertA4 H) = 2 * #(edgesMeetingVertA H)`. -/
theorem two_mul_card_edgesMeetingVertA_eq [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) :
    8 * #(vertA1 H) + 3 * #(vertA3 H) + 4 * #(vertA4 H) = 2 * #(edgesMeetingVertA H) := by
  let T₁ := (edgesMeetingVertA H).filter (IsType1Edge H)
  let T₂ := (edgesMeetingVertA H).filter (IsType2Edge H)
  have huT : T₁ ∪ T₂ = edgesMeetingVertA H := by
    ext e; simp only [T₁, T₂, mem_union, mem_filter]
    exact ⟨(·.elim And.left And.left), fun he ↦ (mem_edges_vertA_eq_isType1_or_isType2
      hB (mem_edgesMeetingVertA_iff.mp he).1 (mem_edgesMeetingVertA_iff.mp he).2).elim
        (fun h ↦ Or.inl ⟨he, h⟩) (fun h ↦ Or.inr ⟨he, h⟩)⟩
  have hdT : Disjoint T₁ T₂ := disjoint_left.mpr fun _ h1 h2 ↦
    not_isType1Edge_and_isType2Edge ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hdc : ∀ E : Finset (Finset V),
      ∑ e ∈ E, #(e ∩ vertA H) = ∑ a ∈ vertA H, #(E.filter (a ∈ ·)) := fun E ↦ by
    simp_rw [card_filter]; rw [← sum_comm]
    exact sum_congr rfl fun e _ ↦ by
      rw [inter_comm e (vertA H), ← filter_mem_eq_inter, card_filter]
  have hTf : ∀ {P : Finset V → Prop} [DecidablePred P] (a : V), a ∈ vertA H →
      ((edgesMeetingVertA H).filter P).filter (a ∈ ·) = (H.incEdges a).filter P := fun a ha ↦ by
    ext e; simp only [mem_filter, mem_edgesMeetingVertA_iff, mem_incEdges_iff]
    exact ⟨fun ⟨⟨⟨h, _⟩, hp⟩, hae⟩ ↦ ⟨⟨h, hae⟩, hp⟩,
      fun ⟨⟨h, hae⟩, hp⟩ ↦ ⟨⟨⟨h, ⟨a, mem_inter.mpr ⟨hae, ha⟩⟩⟩, hp⟩, hae⟩⟩
  have hEq1 : 2 * #T₁ + #T₂ = 2 * #(vertA H) := by
    have h1 := hdc (T₁ ∪ T₂)
    rw [sum_union hdT,
      sum_eq_mul_card T₁ _ 2 fun _ h ↦ (isType1Edge_iff.mp (mem_filter.mp h).2).2.1,
      sum_eq_mul_card T₂ _ 1 fun _ h ↦ (isType2Edge_iff.mp (mem_filter.mp h).2).2.1,
      one_mul, huT] at h1
    rw [h1, sum_eq_mul_card (vertA H) _ 2 fun a ha ↦ by
      simpa [← degree_def, degree_eq_two_of_mem_vertA hmin ha] using
        congrArg Finset.card (hTf (P := fun _ ↦ True) a ha)]
  rcases vertA_partition hsat hmin hB hNoA with ⟨d12, d13, d14, d23, d24, d34, hu⟩
  have hc23 : ∀ a ∈ vertA2 H ∪ vertA3 H, #((H.incEdges a).filter (IsType2Edge H)) = 1 :=
    fun a ha ↦ by
      obtain ⟨e₁, e₂, hinc, h1, h2⟩ : ∃ e₁ e₂ : Finset V,
          H.incEdges a = {e₁, e₂} ∧ IsType1Edge H e₁ ∧ IsType2Edge H e₂ := by
        rcases mem_union.mp ha with ha2 | ha3
        · rcases vertA2_incEdges_structure hsat hmin hB hNoA ha2 with
            ⟨_, _, e₁, e₂, _, hinc, h1, _, h2⟩; exact ⟨e₁, e₂, hinc, h1, h2⟩
        · rcases mem_vertA3_iff.mp ha3 with ⟨haA, ha1, _, e₁, he₁, h1⟩
          rcases exists_other_incEdge (degree_eq_two_of_mem_vertA hmin haA) he₁ with
            ⟨e₂, he₂, _, hinc⟩
          exact ⟨e₁, e₂, hinc, h1, (mem_edges_vertA_eq_isType1_or_isType2 hB
            (mem_incEdges_iff.mp he₂).1 ⟨a, mem_inter.mpr
              ⟨(mem_incEdges_iff.mp he₂).2, haA⟩⟩).resolve_left fun h1' ↦
                ha1 (mem_vertA1_iff.mpr ⟨haA, fun e he ↦
                  (mem_pair_of_incEdges hinc he).elim (· ▸ h1) (· ▸ h1')⟩)⟩
      rw [show (H.incEdges a).filter (IsType2Edge H) = {e₂} by
        ext e; simp only [hinc, mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨m, p⟩ ↦ m.elim (fun h ↦ absurd ⟨h ▸ h1, p⟩ not_isType1Edge_and_isType2Edge)
          id, fun h ↦ ⟨Or.inr h, h ▸ h2⟩⟩, card_singleton]
  have hEq2 : #T₂ = #(vertA2 H) + #(vertA3 H) + 2 * #(vertA4 H) := by
    have h2 := hdc T₂
    rw [sum_eq_mul_card T₂ _ 1 fun _ h ↦ (isType2Edge_iff.mp (mem_filter.mp h).2).2.1,
      one_mul, ← hu, sum_union (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩),
      sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12] at h2
    rw [h2, sum_eq_mul_card (vertA1 H) _ 0 fun a ha ↦ by
        rw [hTf a (mem_vertA1_iff.mp ha).1, card_eq_zero, filter_eq_empty_iff]
        exact fun e he h2 ↦ not_isType1Edge_and_isType2Edge ⟨(mem_vertA1_iff.mp ha).2 e he, h2⟩,
      sum_eq_mul_card (vertA2 H) _ 1 fun a ha ↦
        (congrArg Finset.card (hTf a (mem_vertA2_iff.mp ha).1)).trans
          (hc23 a (mem_union_left _ ha)),
      sum_eq_mul_card (vertA3 H) _ 1 fun a ha ↦
        (congrArg Finset.card (hTf a (mem_vertA3_iff.mp ha).1)).trans
          (hc23 a (mem_union_right _ ha)),
      sum_eq_mul_card (vertA4 H) _ 2 fun a ha ↦ by
        rw [hTf a (mem_vertA4_iff.mp ha).1, filter_true_of_mem (mem_vertA4_iff.mp ha).2,
          ← degree_def, degree_eq_two_of_mem_vertA hmin (mem_vertA4_iff.mp ha).1]]
    omega
  have : #(edgesMeetingVertA H) = #T₁ + #T₂ := by rw [← huT, card_union_of_disjoint hdT]
  have := card_vertA_eq_sum_parts hsat hmin hB hNoA
  have := card_vertA2_eq_two_mul_card_vertA1 hsat hmin hB hNoA; omega

/-- **Claim 3.7 (`4|A| ≤ 3 e(H[A, X])`)**. -/
theorem claim3_7_card_edges_ge_vertA [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) : 4 * #(vertA H) ≤ 3 * #(edgesMeetingVertA H) := by
  have := card_vertA_eq_sum_parts hsat hmin hB hNoA
  have := card_vertA2_eq_two_mul_card_vertA1 hsat hmin hB hNoA
  have := two_mul_card_edgesMeetingVertA_eq hsat hmin hB hNoA; omega

/-- Compatibility alias for `claim3_7_card_edges_ge_vertA`. -/
lemma claim3_6_card_edges_ge_vertA [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) : 4 * #(vertA H) ≤ 3 * #(edgesMeetingVertA H) :=
  claim3_7_card_edges_ge_vertA hsat hmin hB hNoA

/-- **Claim 3.7 (`|X| ≥ n / 4`)**: when `#H.edges ≤ Fintype.card V`,
`Fintype.card V ≤ 4 * #(vertX H)`. -/
theorem claim3_7_card_vertX_ge [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) (hEdges : #H.edges ≤ Fintype.card V) :
    Fintype.card V ≤ 4 * #(vertX H) := by
  have := claim3_7_card_edges_ge_vertA hsat hmin hB hNoA
  have := card_edges_eq_meetingVertA_add_withinVertX hB
  have := card_vertX_add_card_vertA_of_vertB_eq_empty hB; omega

/-- **Claim 3.7 (`|X| ≥ 24`)**: when `96 ≤ Fintype.card V` and `#H.edges ≤ Fintype.card V`,
`24 ≤ #(vertX H)`. -/
theorem claim3_7_card_vertX_ge_twentyFour [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) (hEdges : #H.edges ≤ Fintype.card V) (hn : 96 ≤ Fintype.card V) :
    24 ≤ #(vertX H) := by
  have := claim3_7_card_vertX_ge hsat hmin hB hNoA hEdges; omega

end VertAPartitionAndClaim37

end Papers.arxiv_2601_18455

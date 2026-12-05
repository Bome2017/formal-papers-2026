module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.StarComponents

/-!
# Avoidance of Disjoint `S_3` and `P_2` in Extremal Candidates (Lemma 3.13(1))

Formalization of Lemma 3.13(1) of `arXiv:2601.19068v1` (`main.tex:1313–1375`) under
standard Lean axioms: an extremal candidate `G` cannot embed vertex-disjoint copies of the `3`-star
`S_3` (`looseStarUniform 3 3`) and `P_2` (`loosePath 3 2`).

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_s3_and_p2`: no extremal
  candidate `G` embeds vertex-disjoint copies of `S_3` (`looseStarUniform 3 3`) and `P_2`
  (`loosePath 3 2`).
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_s3_and_p2_of_disjoint`:
  induced-subhypergraph avoidance for `S_3` and `P_2` on disjoint vertex subsets.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`), lines 1313–1375 (`\label{2P2}`,
  part 1): `IsExtremalCandidate.not_embeds_disjoint_s3_and_p2`,
  `IsExtremalCandidate.not_embeds_s3_and_p2_of_disjoint`.

## Formalization Notes

None for the theorem statements. In `main.tex:1369`, the proof remarks that every vertex in
`S \ W` has degree `2`, whereas `u_1` has degree at least `3`; pairing vertices in
`(S \ W) \ {u_1, v_1}` with incident edges at `u_1` and `v_1` (while absorbing any `{u_1, v_1, x}`
edge into `W`) preserves the contradiction to `\label{contradiction}`.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Embedding, Linearity, `P_2`, and `S_3` Structural Helpers -/

section Helpers

private lemma fin3_other {j k : Fin 3} : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := by
  fin_cases j <;> fin_cases k <;> decide

private lemma isEmbed_and_image_subset_of_induce {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {F : UniformHypergraph 3 (Fin m)}
    (hconn : F.toHypergraph.IsConnected) {G : UniformHypergraph 3 V}
    {S : Finset V} {f : Fin m → V} (hf : F.IsEmbed (G.induce S) f) :
    F.IsEmbed G f ∧ univ.image f ⊆ S := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine ⟨isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp (hhom.image_mem he)).1⟩, fun _ hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  obtain ⟨_, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) i
  obtain ⟨e, heF, hi⟩ := exists_mem_edges_of_ne_of_isConnected hconn hij
  exact (mem_induce_edges_iff.mp (hhom.image_mem heF)).2 (mem_image_of_mem f hi)

private lemma not_embeds_p5_of_list {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hnp5 : ¬ (loosePath 3 5).Embeds G) (L : List V) (hlen : L.length = 11) (hnd : L.Nodup)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[4]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges)
    (he3 : ({L[6]'(by omega), L[7]'(by omega), L[8]'(by omega)} : Finset V) ∈ G.edges)
    (he4 : ({L[8]'(by omega), L[9]'(by omega), L[10]'(by omega)} : Finset V) ∈ G.edges) :
    False :=
  hnp5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨fun i ↦ L[i.1]'(i.2.trans_le hlen.ge), (isLinearPathSeq_def G 5 _).mpr
      ⟨fun_inj_of_nodup hlen hnd, fun j ↦ by fin_cases j <;> assumption⟩⟩

private lemma not_disjoint_p2_of_p3_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (L : List V) (hlen : L.length = 7) (hnd : L.Nodup)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[4]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges)
    (hdisj : ∀ x ∈ L, x ∉ univ.image fV) : False :=
  hG.not_embeds_disjoint_p2_and_p3 hfV (isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd,
    isHom_iff.mpr fun e he ↦ by
      rw [edges_loosePath_three] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simpa [image_insert]⟩)
    (disjoint_right.mpr fun _ hx ↦ by
      rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact hdisj _ (List.getElem_mem _))

private lemma not_disjoint_p2_of_c3_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (L : List V) (hlen : L.length = 6) (hnd : L.Nodup)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[4]'(by omega), L[5]'(by omega), L[0]'(by omega)} : Finset V) ∈ G.edges)
    (hdisj : ∀ x ∈ L, x ∉ univ.image fV) : False :=
  hG.not_embeds_disjoint_p2_and_c3 hfV (isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd,
    isHom_iff.mpr fun e he ↦ by
      rw [edges_looseCycle_three] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simpa [image_insert]⟩)
    (disjoint_right.mpr fun _ hx ↦ by
      rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact hdisj _ (List.getElem_mem _))

private def vec5 {V : Type*} (a b c d e : V) : Fin 5 → V
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

private lemma image_vec5 {V : Type*} [DecidableEq V] (a b c d e : V) :
    univ.image (vec5 a b c d e) = {a, b, c, d, e} := by
  ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [vec5], fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩

private lemma isEmbed_p2_vec5 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {a b c d e : V} (hnd : ([a, b, c, d, e] : List V).Nodup)
    (he0 : ({a, b, c} : Finset V) ∈ G.edges) (he1 : ({c, d, e} : Finset V) ∈ G.edges) :
    (loosePath 3 2).IsEmbed G (vec5 a b c d e) := by
  have hfg : vec5 a b c d e = fun i : Fin 5 ↦ ([a, b, c, d, e] : List V)[i.1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hfg]
  exact isEmbed_iff.mpr ⟨fun_inj_of_nodup rfl hnd, isHom_iff.mpr fun ed hed ↦ by
    rw [edges_loosePath_two] at hed; simp only [mem_insert, mem_singleton] at hed
    rcases hed with rfl | rfl <;> simpa [image_insert]⟩

private def s3Edge {V : Type*} [DecidableEq V] (f : Fin 7 → V) (j : Fin 3) : Finset V :=
  {f 0, f ⟨2 * j.1 + 1, by omega⟩, f ⟨2 * j.1 + 2, by omega⟩}

private lemma s3Edge_image_eq {V : Type*} [DecidableEq V] (f : Fin 7 → V) (j : Fin 3) :
    (looseStarEdge 3 3 j).image f = s3Edge f j := by
  have hmem : ∀ i : Fin 7, i ∈ looseStarEdge 3 3 j ↔
      i = 0 ∨ i = ⟨2 * j.1 + 1, by omega⟩ ∨ i = ⟨2 * j.1 + 2, by omega⟩ := fun i ↦ by
    rw [mem_looseStarEdge_iff (by decide)]; simp only [Fin.ext_iff]; omega
  ext x; simp only [s3Edge, mem_image, hmem, mem_insert, mem_singleton]
  refine ⟨fun ⟨_, hi, hix⟩ ↦ by subst hix; rcases hi with rfl | rfl | rfl <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩

private lemma s3Edge_mem {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V} {f : Fin 7 → V}
    (hf : (looseStarUniform 3 3).IsEmbed G f) (j : Fin 3) : s3Edge f j ∈ G.edges :=
  s3Edge_image_eq f j ▸ (isEmbed_iff.mp hf).2.image_mem
    (mem_edges_looseStarUniform_iff.mpr ⟨j, rfl⟩)

private lemma s3Edge_subset_univ_image {V : Type*} [DecidableEq V] (f : Fin 7 → V) (j : Fin 3) :
    s3Edge f j ⊆ univ.image f := fun _ hx ↦ by
  simp only [s3Edge, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)

private lemma card_pair_filter_le_one {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {E : Finset (Finset V)} (hE : E ⊆ G.edges) {u v : V} (huv : u ≠ v) :
    #(E.filter fun e ↦ u ∈ e ∧ v ∈ e) ≤ 1 :=
  Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
    let a := mem_filter.mp h₁; let b := mem_filter.mp h₂
    hlin.eq_of_pair_subset (hE a.1) (hE b.1) huv a.2.1 a.2.2 b.2.1 b.2.2

private lemma linear_notMem_of_mem_ne {V : Type*} {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (hne : e₁ ≠ e₂) {x y : V} (hxy : x ≠ y) (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) (hy₂ : y ∈ e₂) :
    y ∉ e₁ :=
  fun hy₁ ↦ hne (hlin.eq_of_pair_subset he₁ he₂ hxy hx₁ hy₁ hx₂ hy₂)

private lemma edge_pair_of_mem {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ G.edges) {x : V} (hx : x ∈ e) :
    ∃ y z : V, y ≠ z ∧ y ≠ x ∧ z ≠ x ∧ y ∈ e ∧ z ∈ e ∧ e = {x, y, z} := by
  have hc : #(e \ {x}) = 2 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), G.edge_card e he, card_singleton]
  obtain ⟨y, z, hyz, hys⟩ := card_eq_two.mp hc
  have hym := mem_sdiff.mp (hys ▸ mem_insert_self y {z})
  have hzm := mem_sdiff.mp (hys ▸ mem_insert_of_mem (mem_singleton_self z))
  exact ⟨y, z, hyz, mem_singleton.not.mp hym.2, mem_singleton.not.mp hzm.2, hym.1, hzm.1,
    by rw [← insert_erase hx, ← sdiff_singleton_eq_erase, hys]⟩

private lemma nodup_append_of_mem_disjoint {V : Type*} {L₁ L₂ : List V} {S T : Finset V}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hS : ∀ x ∈ L₁, x ∈ S) (hT : ∀ y ∈ L₂, y ∈ T)
    (hd : Disjoint S T) : (L₁ ++ L₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun _ hx _ hy hxy ↦
    disjoint_left.mp hd (hS _ hx) (hxy ▸ hT _ hy)⟩

private lemma not_embeds_p5_of_bridge {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hnp5 : ¬ (loosePath 3 5).Embeds G) {a₀ a₁ a₂ a₃ a₄ m b₀ b₁ b₂ b₃ b₄ : V}
    {S₁ S₂ : Finset V} (hA : ([a₀, a₁, a₂, a₃, a₄] : List V).Nodup)
    (hB : ([b₀, b₁, b₂, b₃, b₄] : List V).Nodup)
    (hAS : ∀ x ∈ ([a₀, a₁, a₂, a₃, a₄] : List V), x ∈ S₁)
    (hBS : ∀ y ∈ ([b₀, b₁, b₂, b₃, b₄] : List V), y ∈ S₂)
    (hd : Disjoint S₁ S₂) (hm1 : m ∉ S₁) (hm2 : m ∉ S₂)
    (he0 : ({a₀, a₁, a₂} : Finset V) ∈ G.edges) (he1 : ({a₂, a₃, a₄} : Finset V) ∈ G.edges)
    (he2 : ({a₄, m, b₀} : Finset V) ∈ G.edges) (he3 : ({b₀, b₁, b₂} : Finset V) ∈ G.edges)
    (he4 : ({b₂, b₃, b₄} : Finset V) ∈ G.edges) : False := by
  have hnd : ([a₀, a₁, a₂, a₃, a₄] ++ [m] ++ [b₀, b₁, b₂, b₃, b₄]).Nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨hA, nodup_append_of_mem_disjoint (List.nodup_singleton m) hB
      (S := {m}) (T := S₂) (by simp) hBS (disjoint_singleton_left.mpr hm2),
      fun x hx y hy hxy ↦ (List.mem_append.mp hy).elim
        (fun hm ↦ hm1 (List.mem_singleton.mp hm ▸ hxy.symm ▸ hAS x hx))
        (fun hB' ↦ disjoint_left.mp hd (hAS x hx) (hxy ▸ hBS y hB'))⟩
  exact not_embeds_p5_of_list hnp5 [a₀, a₁, a₂, a₃, a₄, m, b₀, b₁, b₂, b₃, b₄] rfl hnd
    he0 he1 he2 he3 he4

private lemma mem_of_five_list {V : Type*} [DecidableEq V] {A : Finset V} {a b c d e : V}
    (hA : A = {a, b, c, d, e}) {x : V} (hx : x ∈ ([a, b, c, d, e] : List V)) : x ∈ A := by
  rw [hA]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma forall_mem_six {V : Type*} {P : V → Prop} {a b c d e f : V}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f) :
    ∀ x ∈ ([a, b, c, d, e, f] : List V), P x := fun _ hx ↦ by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma forall_mem_seven {V : Type*} {P : V → Prop} {a b c d e f g : V}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f) (hg : P g) :
    ∀ x ∈ ([a, b, c, d, e, f, g] : List V), P x := fun _ hx ↦ by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma nodup4_mk {V : Type*} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ([a, b, c, d] : List V).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma nodup5_mk {V : Type*} {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : ([a, b, c, d, e] : List V).Nodup := by
  simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private lemma p2_edges_mem {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V} {f : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) :
    ({f 0, f 1, f 2} : Finset V) ∈ G.edges ∧ ({f 2, f 3, f 4} : Finset V) ∈ G.edges := by
  have he0 : ({0, 1, 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  have he1 : ({2, 3, 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  exact ⟨by simpa [image_insert] using (isEmbed_iff.mp hf).2.image_mem he0,
    by simpa [image_insert] using (isEmbed_iff.mp hf).2.image_mem he1⟩

private lemma p2_leaf_decomp {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {f : Fin 5 → V} (hf : (loosePath 3 2).IsEmbed G f) {v : V} (hv : v ∈ univ.image f)
    (hne : v ≠ f 2) :
    ∃ v' y₁ y₂ : V, ([v, v', f 2, y₁, y₂] : List V).Nodup ∧
      univ.image f = {v, v', f 2, y₁, y₂} ∧
      ({v, v', f 2} : Finset V) ∈ G.edges ∧ ({f 2, y₁, y₂} : Finset V) ∈ G.edges := by
  have hinj := (isEmbed_iff.mp hf).1; obtain ⟨he0, he1⟩ := p2_edges_mem hf
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  have mk : ∀ (a b c d e : Fin 5), ([a, b, c, d, e] : List (Fin 5)).Nodup →
      (∀ k : Fin 5, k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e) →
      ({f a, f b, f c} : Finset V) ∈ G.edges → ({f c, f d, f e} : Finset V) ∈ G.edges →
      ∃ v' y₁ y₂ : V, ([f a, v', f c, y₁, y₂] : List V).Nodup ∧
        univ.image f = {f a, v', f c, y₁, y₂} ∧
        ({f a, v', f c} : Finset V) ∈ G.edges ∧ ({f c, y₁, y₂} : Finset V) ∈ G.edges :=
    fun a b c d e hnd hall ha hc ↦ ⟨f b, f d, f e, (List.nodup_map_iff hinj).mpr hnd, by
      ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; rcases hall k with rfl | rfl | rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩, ha, hc⟩
  fin_cases i
  · exact mk 0 1 2 3 4 (by decide) (fun k ↦ by fin_cases k <;> simp) he0 he1
  · exact mk 1 0 2 3 4 (by decide) (fun k ↦ by fin_cases k <;> simp)
      (by rwa [insert_comm (f 1) (f 0) {f 2}]) he1
  · exact absurd rfl hne
  · exact mk 3 4 2 0 1 (by decide) (fun k ↦ by fin_cases k <;> simp)
      (by rwa [triple_perm_120]) (by rwa [triple_perm_201])
  · exact mk 4 3 2 0 1 (by decide) (fun k ↦ by fin_cases k <;> simp)
      (by rwa [triple_perm_210]) (by rwa [triple_perm_201])

private lemma p2_edge_subset_of_mem_erase {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {f : Fin 5 → V} (hf : (loosePath 3 2).IsEmbed G f) {e : Finset V}
    (he : e ∈ G.edges) (hc : f 2 ∈ e) {x : V} (hxU : x ∈ (univ.image f).erase (f 2))
    (hxe : x ∈ e) : e ⊆ univ.image f := by
  obtain ⟨he0, he1⟩ := p2_edges_mem hf
  have hne : x ≠ f 2 := ne_of_mem_erase hxU
  have mem3 : ∀ {a b c : Fin 5}, e = {f a, f b, f c} → e ⊆ univ.image f := fun h _ hz ↦ by
    rw [h] at hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)
  rcases mem_image.mp (mem_of_mem_erase hxU) with ⟨i, _, rfl⟩
  fin_cases i
  · exact mem3 (hlin.eq_of_pair_subset he he0 hne hxe hc (by simp) (by simp))
  · exact mem3 (hlin.eq_of_pair_subset he he0 hne hxe hc (by simp) (by simp))
  · exact absurd rfl hne
  · exact mem3 (hlin.eq_of_pair_subset he he1 hne hxe hc (by simp) (by simp))
  · exact mem3 (hlin.eq_of_pair_subset he he1 hne hxe hc (by simp) (by simp))

private lemma s3_leaf_decomp {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {f : Fin 7 → V} (hf : (looseStarUniform 3 3).IsEmbed G f) {u : V} (hu : u ∈ univ.image f)
    (hne : u ≠ f 0) :
    ∃ j : Fin 3, ∃ u' : V, u ≠ u' ∧ u' ∈ univ.image f ∧ u' ≠ f 0 ∧
      s3Edge f j = {f 0, u', u} ∧ ∀ k : Fin 3, k ≠ j → Disjoint (s3Edge f k) {u', u} := by
  have hinj := (isEmbed_iff.mp hf).1; rcases mem_image.mp hu with ⟨i, _, rfl⟩
  have hdisj : ∀ j k : Fin 3, j ≠ k →
      Disjoint (s3Edge f k) {f ⟨2 * j.1 + 1, by omega⟩, f ⟨2 * j.1 + 2, by omega⟩} := by
    intro j k hjk; rw [disjoint_left]; intro z hz₁ hz₂
    simp only [s3Edge, mem_insert, mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h <;> exact absurd (hinj h)
      (by fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide)
  have mk : ∀ (j : Fin 3) (i₁ i₂ : Fin 7), i₁ ≠ i₂ → i₂ ≠ 0 →
      s3Edge f j = {f 0, f i₂, f i₁} →
      (∀ k : Fin 3, k ≠ j → Disjoint (s3Edge f k) {f i₂, f i₁}) →
      ∃ j' : Fin 3, ∃ u' : V, f i₁ ≠ u' ∧ u' ∈ univ.image f ∧ u' ≠ f 0 ∧
        s3Edge f j' = {f 0, u', f i₁} ∧
        ∀ k : Fin 3, k ≠ j' → Disjoint (s3Edge f k) {u', f i₁} :=
    fun j _ i₂ h12 h20 hs hd ↦
      ⟨j, f i₂, hinj.ne h12, mem_image_of_mem f (mem_univ _), hinj.ne h20, hs, hd⟩
  fin_cases i
  · exact absurd rfl hne
  · exact mk 0 1 2 (by decide) (by decide) (by simp [s3Edge, triple_perm_021])
      fun k hk ↦ by simpa [pair_comm] using hdisj 0 k hk.symm
  · exact mk 0 2 1 (by decide) (by decide) (by simp [s3Edge]) fun k hk ↦ hdisj 0 k hk.symm
  · exact mk 1 3 4 (by decide) (by decide) (by simp [s3Edge, triple_perm_021])
      fun k hk ↦ by simpa [pair_comm] using hdisj 1 k hk.symm
  · exact mk 1 4 3 (by decide) (by decide) (by simp [s3Edge]) fun k hk ↦ hdisj 1 k hk.symm
  · exact mk 2 5 6 (by decide) (by decide) (by simp [s3Edge, triple_perm_021])
      fun k hk ↦ by simpa [pair_comm] using hdisj 2 k hk.symm
  · exact mk 2 6 5 (by decide) (by decide) (by simp [s3Edge]) fun k hk ↦ hdisj 2 k hk.symm

private lemma s3_mem_unique_idx {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {f : Fin 7 → V} (hf : (looseStarUniform 3 3).IsEmbed G f) {j : Fin 3} {a : V}
    (ha : a ∈ s3Edge f j \ {f 0}) :
    ∃ a' : V, a ≠ a' ∧ a' ∈ univ.image f ∧ a' ≠ f 0 ∧ s3Edge f j = {f 0, a', a} ∧
      ∀ k : Fin 3, k ≠ j → Disjoint (s3Edge f k) {a', a} := by
  obtain ⟨j', a', haa', ha'U, ha'0, hja', hdisj⟩ := s3_leaf_decomp hf
    (s3Edge_subset_univ_image f j (mem_sdiff.mp ha).1) (mem_singleton.not.mp (mem_sdiff.mp ha).2)
  have hj_eq : j' = j := by_contra fun hne ↦
    disjoint_left.mp (hdisj j (Ne.symm hne)) (mem_sdiff.mp ha).1 (by simp)
  exact ⟨a', haa', ha'U, ha'0, hj_eq ▸ hja', hj_eq ▸ hdisj⟩

private lemma s3_two_other_edges_avoid {V : Type*} [DecidableEq V] {f : Fin 7 → V}
    (hinj : Function.Injective f) {w : V} (hw : w ≠ f 0) :
    ∃ k l : Fin 3, k ≠ l ∧ w ∉ s3Edge f k ∧ w ∉ s3Edge f l := by
  have hnot : ∀ j k : Fin 3, j ≠ k → w ∈ s3Edge f j → w ∉ s3Edge f k := by
    intro j k hjk hj hk; simp only [s3Edge, mem_insert, mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl
    · exact hw rfl
    · rcases hk with h | h | h <;> exact absurd (hinj h)
        (by fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide)
    · rcases hk with h | h | h <;> exact absurd (hinj h)
        (by fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide)
  by_cases h0 : w ∈ s3Edge f 0
  · exact ⟨1, 2, by decide, hnot 0 1 (by decide) h0, hnot 0 2 (by decide) h0⟩
  · by_cases h1 : w ∈ s3Edge f 1
    · exact ⟨0, 2, by decide, h0, hnot 1 2 (by decide) h1⟩
    · exact ⟨0, 1, by decide, h0, h1⟩

private lemma s3_p2_of_two_edges {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {f : Fin 7 → V} (hf : (looseStarUniform 3 3).IsEmbed G f) {k l : Fin 3} (hkl : k ≠ l) :
    ∃ g : Fin 5 → V, (loosePath 3 2).IsEmbed G g ∧
      univ.image g = s3Edge f k ∪ s3Edge f l ∧ univ.image g ⊆ univ.image f := by
  let idx : List (Fin 7) := [⟨2 * k.1 + 1, by omega⟩, ⟨2 * k.1 + 2, by omega⟩, 0,
    ⟨2 * l.1 + 1, by omega⟩, ⟨2 * l.1 + 2, by omega⟩]
  have hnd : (idx.map f).Nodup := (List.nodup_map_iff (isEmbed_iff.mp hf).1).mpr
    (by fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide)
  refine ⟨vec5 _ _ (f 0) _ _, isEmbed_p2_vec5 (by simpa [idx] using hnd)
    (by rw [triple_perm_120 (f 0)]; exact s3Edge_mem hf k) (s3Edge_mem hf l), ?_, ?_⟩
  · rw [image_vec5]; ext x; simp only [mem_union, s3Edge, mem_insert, mem_singleton]; tauto
  · rw [image_vec5]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)

private lemma embeds_induce_of_isEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {f : Fin m → V}
    (hf : F.IsEmbed G f) : F.Embeds (G.induce (univ.image f)) :=
  embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1, isHom_iff.mpr fun _ he ↦
    mem_induce_edges_iff.mpr
      ⟨(isEmbed_iff.mp hf).2.image_mem he, image_subset_image (subset_univ _)⟩⟩⟩

private lemma p2_not_add_edge_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {f g : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) (hg : (loosePath 3 2).IsEmbed G g)
    (hdisj : Disjoint (univ.image f) (univ.image g)) {e : Finset V} (heG : e ∈ G.edges)
    (hf2_not : f 2 ∉ e) (he_inter : (e ∩ univ.image f).Nonempty)
    (he_disj : Disjoint e (univ.image g)) : False := by
  have he_not : e ∉ ({{f 0, f 1, f 2}, {f 2, f 3, f 4}} : Finset (Finset V)) := fun h ↦ by
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> exact hf2_not (by simp)
  have hd := disjoint_union_right.mpr ⟨hdisj.symm, he_disj.symm⟩
  rcases embeds_p3_or_c3_of_p2_add_edge hG.isLinear hf heG he_not he_inter hf2_not with hP3 | hC3
  · exact hG.not_embeds_p2_and_p3_of_disjoint hd ⟨embeds_induce_of_isEmbed hg, hP3⟩
  · exact hG.not_embeds_p2_and_c3_of_disjoint hd ⟨embeds_induce_of_isEmbed hg, hC3⟩

private lemma two_mul_card_edges_mem_le {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {E : Finset (Finset V)} (hE : E ⊆ G.edges)
    {c : V} (hc : ∀ e ∈ E, c ∈ e) {B : Finset V} (hB : ∀ e ∈ E, e.erase c ⊆ B) :
    2 * #E ≤ #B := by
  have hdisj : (↑E : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase c) :=
    fun e₁ h₁ e₂ h₂ hne ↦ disjoint_left.mpr fun _ hq₁ hq₂ ↦ hne <|
      hlin.eq_of_pair_subset (hE h₁) (hE h₂) (ne_of_mem_erase hq₁).symm
        (hc e₁ h₁) (mem_of_mem_erase hq₁) (hc e₂ h₂) (mem_of_mem_erase hq₂)
  have hcard : 2 * #E = #(E.biUnion fun e ↦ e.erase c) := by
    rw [card_biUnion hdisj, sum_congr rfl fun e he ↦ by
      rw [card_erase_of_mem (hc e he), G.edge_card e (hE he)], sum_const, smul_eq_mul, mul_comm]
  exact hcard ▸ card_le_card (biUnion_subset.mpr hB)

private lemma not_p2_of_center_ep_h {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fB : Fin 5 → V}
    (hfB : (loosePath 3 2).IsEmbed G fB) {A : Finset V} {a b c w' p y z : V}
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hnd3 : ([a, b, c] : List V).Nodup)
    {h : Finset V} (hhG : h ∈ G.edges) (hh_eq : h = {p, y, z}) (hyz : y ≠ z)
    (hyp : y ≠ p) (hzp : z ≠ p) (hw'p : w' ≠ p) (hw'h : w' ∉ h)
    (hw'A : w' ∉ A) (hpA : p ∉ A) (hdisj_hA : Disjoint h A)
    (he1 : ({a, b, c} : Finset V) ∈ G.edges) (he2 : ({c, w', p} : Finset V) ∈ G.edges)
    (hw'B : w' ∉ univ.image fB) (hpB : p ∉ univ.image fB)
    (hAB : Disjoint A (univ.image fB)) (hhB : Disjoint h (univ.image fB)) : False := by
  subst hh_eq
  have h4 := nodup4_mk hw'p (fun e ↦ hw'h (e ▸ by simp)) (fun e ↦ hw'h (e ▸ by simp))
    hyp.symm hzp.symm hyz
  have hnd : ([a, b, c, w', p, y, z] : List V).Nodup :=
    nodup_append_of_mem_disjoint hnd3 h4 (S := A) (T := {w', p, y, z})
      (by simp [haA, hbA, hcA]) (by simp) (disjoint_right.mpr fun _ hq ↦ by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hw'A
        · exact hpA
        · exact fun hy ↦ disjoint_left.mp hdisj_hA (by simp) hy
        · exact fun hz ↦ disjoint_left.mp hdisj_hA (by simp) hz)
  exact not_disjoint_p2_of_p3_list hG hfB [a, b, c, w', p, y, z] rfl hnd he1 he2 hhG
    (forall_mem_seven (disjoint_left.mp hAB haA) (disjoint_left.mp hAB hbA)
      (disjoint_left.mp hAB hcA) hw'B hpB (disjoint_left.mp hhB (by simp : y ∈ {p, y, z}))
      (disjoint_left.mp hhB (by simp : z ∈ {p, y, z})))

private lemma card_le_of_exists_pair_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {W T : Finset V} {c : V}
    (hc : ∀ t ∈ T, c ≠ t) (hdisj : Disjoint W T) (hcW : c ∉ W) (ht_ne : T.Nonempty)
    (hex : ∀ w ∈ W, ∃ t ∈ T, ({c, t, w} : Finset V) ∈ G.edges) : #W ≤ #T := by
  classical
  choose t htT hte using fun w (hw : w ∈ W) ↦ hex w hw
  obtain ⟨t₀, _⟩ := ht_ne
  refine card_le_card_of_injOn (fun w ↦ if hw : w ∈ W then t w hw else t₀)
    (fun w hw ↦ by have hw' := mem_coe.mp hw; simp only [hw', ↓reduceDIte]; exact htT w hw')
    fun w₁ h₁ w₂ h₂ hEq ↦ ?_
  have h₁' := mem_coe.mp h₁; have h₂' := mem_coe.mp h₂
  simp only [h₁', h₂', ↓reduceDIte] at hEq
  have hm : w₁ ∈ ({c, t w₂ h₂', w₂} : Finset V) :=
    hlin.eq_of_pair_subset (hEq ▸ hte w₁ h₁') (hte w₂ h₂') (hc _ (htT w₂ h₂'))
      (by simp) (by simp) (by simp) (by simp) ▸ by simp
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact absurd h₁' hcW
  · exact absurd (htT w₂ h₂') (disjoint_left.mp hdisj h₁')
  · rfl

end Helpers

/-! ### 2. Lemma 3.13(1): No Disjoint `S_3` and `P_2` -/

section DisjointS3AndP2

private lemma s3_arm_with_other {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} (hfU : (looseStarUniform 3 3).IsEmbed G fU) {j l : Fin 3} (hlj : l ≠ j)
    {a : V} (ha : a ∈ s3Edge fU j \ {fU 0}) :
    ∃ a' u₁ u₂ : V, s3Edge fU j = {fU 0, a', a} ∧ ([u₁, u₂, fU 0, a', a] : List V).Nodup ∧
      (∀ x ∈ ([u₁, u₂, fU 0, a', a] : List V), x ∈ univ.image fU) ∧
      ({u₁, u₂, fU 0} : Finset V) ∈ G.edges ∧ ({fU 0, a', a} : Finset V) ∈ G.edges ∧
      u₁ ∈ s3Edge fU l ∧ u₂ ∈ s3Edge fU l := by
  have ha0 : a ≠ fU 0 := mem_singleton.not.mp (mem_sdiff.mp ha).2
  obtain ⟨a', haa', ha'U, ha'0, hja', hdisj_j⟩ := s3_mem_unique_idx hfU ha
  let u₁ := fU ⟨2 * l.1 + 1, by omega⟩; let u₂ := fU ⟨2 * l.1 + 2, by omega⟩
  have hinj := (isEmbed_iff.mp hfU).1
  have hu₁₂ : u₁ ≠ u₂ := fun e ↦ by
    have h := congrArg Fin.val (hinj e); dsimp [u₁, u₂] at h; omega
  have hu₁0 : u₁ ≠ fU 0 := fun e ↦ by
    have h := congrArg Fin.val (hinj e); change 2 * l.1 + 1 = 0 at h; omega
  have hu₂0 : u₂ ≠ fU 0 := fun e ↦ by
    have h := congrArg Fin.val (hinj e); change 2 * l.1 + 2 = 0 at h; omega
  have hu₁l : u₁ ∈ s3Edge fU l := by simp [s3Edge, u₁]
  have hu₂l : u₂ ∈ s3Edge fU l := by simp [s3Edge, u₂]
  have hdl : ∀ z ∈ ({a', a} : Finset V), z ∉ s3Edge fU l :=
    fun _ hz hzl ↦ disjoint_left.mp (hdisj_j l hlj) hzl hz
  refine ⟨a', u₁, u₂, hja', nodup5_mk hu₁₂ hu₁0 (fun h ↦ hdl a' (by simp) (h ▸ hu₁l))
    (fun h ↦ hdl a (by simp) (h ▸ hu₁l)) hu₂0 (fun h ↦ hdl a' (by simp) (h ▸ hu₂l))
    (fun h ↦ hdl a (by simp) (h ▸ hu₂l)) ha'0.symm ha0.symm haa'.symm, fun x hx ↦ ?_,
    by rw [triple_perm_120]; exact s3Edge_mem hfU l, hja' ▸ s3Edge_mem hfU j, hu₁l, hu₂l⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> first
    | exact mem_image_of_mem fU (mem_univ _) | exact ha'U
    | exact s3Edge_subset_univ_image fU j (mem_sdiff.mp ha).1

private lemma s3_p2_not_c3_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (looseStarUniform 3 3).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges) (hu0 : fU 0 ∉ e) (heV : Disjoint e (univ.image fV))
    {j k : Fin 3} (hjk : j ≠ k) {a b : V} (ha : a ∈ e ∩ (s3Edge fU j \ {fU 0}))
    (hb : b ∈ e ∩ (s3Edge fU k \ {fU 0})) : False := by
  have ha' := mem_inter.mp ha; have hb' := mem_inter.mp hb
  have ha0 : a ≠ fU 0 := mem_singleton.not.mp (mem_sdiff.mp ha'.2).2
  have hb0 : b ≠ fU 0 := mem_singleton.not.mp (mem_sdiff.mp hb'.2).2
  obtain ⟨a', haa', ha'U, ha'0, hja', hdisj_j⟩ := s3_mem_unique_idx hfU ha'.2
  obtain ⟨b', hbb', hb'U, hb'0, hkb', hdisj_k⟩ := s3_mem_unique_idx hfU hb'.2
  have hab : a ≠ b :=
    fun h ↦ disjoint_left.mp (hdisj_j k hjk.symm) (h ▸ (mem_sdiff.mp hb'.2).1) (by simp)
  obtain ⟨c, hca, hcb, he_eq⟩ := exists_third_of_two_mem_edge heG hab ha'.1 hb'.1
  have hc_not_j : c ∉ s3Edge fU j := linear_notMem_of_mem_ne hG.isLinear (s3Edge_mem hfU j) heG
    (fun h ↦ hu0 (h ▸ (hja' ▸ by simp : fU 0 ∈ s3Edge fU j))) hca.symm (hja' ▸ by simp) ha'.1
    (he_eq ▸ by simp)
  have hc_not_k : c ∉ s3Edge fU k := linear_notMem_of_mem_ne hG.isLinear (s3Edge_mem hfU k) heG
    (fun h ↦ hu0 (h ▸ (hkb' ▸ by simp : fU 0 ∈ s3Edge fU k))) hcb.symm (hkb' ▸ by simp) hb'.1
    (he_eq ▸ by simp)
  have ha'_not_k : a' ∉ s3Edge fU k := fun h ↦ disjoint_left.mp (hdisj_j k hjk.symm) h (by simp)
  have hb'_not_j : b' ∉ s3Edge fU j := fun h ↦ disjoint_left.mp (hdisj_k j hjk) h (by simp)
  have hf0c : fU 0 ≠ c := fun h ↦ hu0 (h ▸ (he_eq ▸ by simp))
  have ha'c : a' ≠ c := fun h ↦ hc_not_j (h ▸ (hja' ▸ by simp))
  have ha'b : a' ≠ b := fun h ↦ ha'_not_k (h ▸ (hkb' ▸ by simp))
  have ha'b' : a' ≠ b' := fun h ↦ ha'_not_k (h ▸ (hkb' ▸ by simp))
  have hab' : a ≠ b' := fun h ↦ hb'_not_j (h ▸ (hja' ▸ by simp))
  have hcb' : c ≠ b' := fun h ↦ hc_not_k (h ▸ (hkb' ▸ by simp))
  have hnd : ([fU 0, a', a, c, b, b'] : List V).Nodup := by
    simp [ha'0.symm, ha0.symm, hf0c, hb0.symm, hb'0.symm, haa'.symm, ha'c, ha'b, ha'b',
      hca.symm, hab, hab', hcb, hcb', hbb']
  refine not_disjoint_p2_of_c3_list hG hfV [fU 0, a', a, c, b, b'] rfl hnd
    (hja' ▸ s3Edge_mem hfU j) (he_eq ▸ heG)
    (show ({b, b', fU 0} : Finset V) ∈ G.edges from by
      rw [triple_perm_210 (fU 0) b' b, ← hkb']; exact s3Edge_mem hfU k) ?_
  exact forall_mem_six (disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ 0)))
    (disjoint_left.mp hdisj ha'U)
    (disjoint_left.mp hdisj (s3Edge_subset_univ_image fU j (mem_sdiff.mp ha'.2).1))
    (disjoint_left.mp heV (he_eq ▸ by simp))
    (disjoint_left.mp hdisj (s3Edge_subset_univ_image fU k (mem_sdiff.mp hb'.2).1))
    (disjoint_left.mp hdisj hb'U)

private lemma s3_p2_not_p5_mix {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (looseStarUniform 3 3).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges) (hu0 : fU 0 ∉ e)
    {j : Fin 3} {a b v_c : V} (haU : a ∈ s3Edge fU j \ {fU 0})
    (hv_cV : v_c ∈ univ.image fV) (hv_c0 : v_c ≠ fV 2)
    (hbe : b ∈ e) (hba : b ≠ a) (he_eq : e = {a, b, v_c})
    (hb_notV : b ∉ univ.image fV) (hb_notj : b ∉ s3Edge fU j)
    (hother : ∃ l : Fin 3, l ≠ j ∧ b ∉ s3Edge fU l) : False := by
  obtain ⟨l, hlj, hbl⟩ := hother
  obtain ⟨a', u₁, u₂, hsj, hndU, hmemU, heL, heJ, hu₁l, hu₂l⟩ := s3_arm_with_other hfU hlj haU
  obtain ⟨_, _, _, hndV, hvV_eq, heV1, heV2⟩ := p2_leaf_decomp hfV hv_cV hv_c0
  let S₁ : Finset V := {u₁, u₂, fU 0, a', a}
  have hS₁U : S₁ ⊆ univ.image fU := fun _ hz ↦ by
    simp only [S₁, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hmemU _ (by simp)
  have hb_notS1 : b ∉ S₁ := by
    simp only [S₁, mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hbl (h ▸ hu₁l), fun h ↦ hbl (h ▸ hu₂l), fun h ↦ hu0 (h ▸ hbe),
      fun h ↦ hb_notj (h ▸ (hsj ▸ by simp)), hba⟩
  exact not_embeds_p5_of_bridge hG.not_embeds_p5 hndU hndV (S₁ := S₁) (S₂ := univ.image fV)
    (by simp [S₁]) (fun _ h ↦ mem_of_five_list hvV_eq h) (hdisj.mono_left hS₁U) hb_notS1 hb_notV
    heL heJ (he_eq ▸ heG) heV1 heV2

private lemma s3_p2_not_c3_on_v {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (looseStarUniform 3 3).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges) (hu0 : fU 0 ∉ e) (hv0 : fV 2 ∉ e)
    {a : V} (ha_eq : e ∩ univ.image fU = {a}) (hcV : #(e ∩ univ.image fV) = 2) : False := by
  have hae : a ∈ e := (mem_inter.mp (ha_eq ▸ mem_singleton_self a)).1
  obtain ⟨k, l, hkl, hak, hal⟩ :=
    s3_two_other_edges_avoid (isEmbed_iff.mp hfU).1 (fun h ↦ hu0 (h ▸ hae))
  obtain ⟨fP2, hfP2, hP2_img, hP2_sub⟩ := s3_p2_of_two_edges hfU hkl
  have he_sub : e = insert a (e ∩ univ.image fV) :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hae, inter_subset_left⟩) (by
      rw [card_insert_of_notMem fun h ↦ disjoint_left.mp hdisj
        (mem_inter.mp (ha_eq ▸ mem_singleton_self a)).2 (mem_inter.mp h).2, hcV,
        G.edge_card e heG])).symm
  have he_disj : Disjoint e (univ.image fP2) := disjoint_left.mpr fun z hze hzP2 ↦ by
    rcases mem_insert.mp (he_sub ▸ hze) with rfl | hzV
    · rw [hP2_img] at hzP2; exact (mem_union.mp hzP2).elim hak hal
    · exact disjoint_left.mp hdisj (hP2_sub hzP2) (mem_inter.mp hzV).2
  exact p2_not_add_edge_disjoint hG hfV hfP2 (hdisj.mono_left hP2_sub).symm heG hv0
    (card_pos.mp (by omega)) he_disj

private lemma s3_p2_incEdgesSet_u_mem_center {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (looseStarUniform 3 3).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (he : e ∈ incEdgesSet G (univ.image fU)) : fU 0 ∈ e ∨ fV 2 ∈ e := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hu0, hv0⟩
  rcases mem_incEdgesSet_iff.mp he with ⟨heG, hneU⟩
  let U_set := univ.image fU; let V_set := univ.image fV
  have hle_j : ∀ j : Fin 3, #(e ∩ (s3Edge fU j \ {fU 0})) ≤ 1 := fun j ↦
    card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
      have hx' := mem_inter.mp hx; have hy' := mem_inter.mp hy
      exact hu0 (hG.isLinear.eq_of_pair_subset heG (s3Edge_mem hfU j) hxy
        hx'.1 hy'.1 (mem_sdiff.mp hx'.2).1 (mem_sdiff.mp hy'.2).1 ▸ by simp [s3Edge])
  have hU_sub : U_set \ {fU 0} ⊆
      (s3Edge fU 0 \ {fU 0}) ∪ (s3Edge fU 1 \ {fU 0}) ∪ (s3Edge fU 2 \ {fU 0}) := fun _ hx ↦ by
    rcases mem_image.mp (mem_sdiff.mp hx).1 with ⟨i, _, rfl⟩
    have h0 := mem_singleton.not.mp (mem_sdiff.mp hx).2; fin_cases i <;> simp_all [s3Edge]
  have h2_edges : 2 ≤ #(e ∩ U_set) → ∃ j k : Fin 3, j ≠ k ∧
      (e ∩ (s3Edge fU j \ {fU 0})).Nonempty ∧ (e ∩ (s3Edge fU k \ {fU 0})).Nonempty := fun hc2 ↦ by
    have hle_sum : #(e ∩ U_set) ≤ #(e ∩ (s3Edge fU 0 \ {fU 0}) ∪
        e ∩ (s3Edge fU 1 \ {fU 0}) ∪ e ∩ (s3Edge fU 2 \ {fU 0})) := by
      refine card_le_card fun z hz ↦ ?_; rcases mem_inter.mp hz with ⟨hze, hzU⟩
      have hzs := hU_sub (mem_sdiff.mpr ⟨hzU, fun eq ↦ hu0 (mem_singleton.mp eq ▸ hze)⟩)
      rcases mem_union.mp hzs with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hze, h0⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hze, h1⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hze, h2⟩)
    by_contra hnone; push Not at hnone
    by_cases n0 : (e ∩ (s3Edge fU 0 \ {fU 0})).Nonempty
    · rw [hnone 0 1 (by decide) n0, hnone 0 2 (by decide) n0, union_empty, union_empty] at hle_sum
      have := hle_j 0; omega
    · by_cases n1 : (e ∩ (s3Edge fU 1 \ {fU 0})).Nonempty
      · rw [not_nonempty_iff_eq_empty] at n0
        rw [n0, hnone 1 2 (by decide) n1, empty_union, union_empty] at hle_sum
        have := hle_j 1; omega
      · rw [not_nonempty_iff_eq_empty] at n0 n1
        rw [n0, n1, empty_union, empty_union] at hle_sum; have := hle_j 2; omega
  have h_c3 : Disjoint e V_set → 2 ≤ #(e ∩ U_set) → False := fun heV hc2 ↦ by
    obtain ⟨j, k, hjk, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h2_edges hc2
    exact s3_p2_not_c3_disjoint hG hfU hfV hdisj heG hu0 heV hjk ha hb
  have he3 := G.edge_card e heG
  have hcU_pos : 1 ≤ #(e ∩ U_set) := card_pos.mpr hneU
  have hcU_le : #(e ∩ U_set) ≤ 3 := (card_le_card inter_subset_left).trans_eq he3
  rcases (by omega : #(e ∩ U_set) = 3 ∨ #(e ∩ U_set) = 2 ∨ #(e ∩ U_set) = 1) with
    hc3 | hc2 | hc1
  · have he_eq : e ∩ U_set = e := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact h_c3 (disjoint_left.mpr fun _ hxe hxV ↦
      disjoint_left.mp hdisj (mem_inter.mp (he_eq.symm ▸ hxe)).2 hxV) (by omega)
  · by_cases heV : (e ∩ V_set).Nonempty
    · obtain ⟨j, k, hjk, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h2_edges (by omega)
      obtain ⟨v_c, hv_c⟩ := heV; have hv_cm := mem_inter.mp hv_c
      have ha' := mem_inter.mp ha; have hb' := mem_inter.mp hb
      obtain ⟨_, _, _, _, _, hdj⟩ := s3_mem_unique_idx hfU ha'.2
      obtain ⟨_, _, _, _, _, hdk⟩ := s3_mem_unique_idx hfU hb'.2
      have hba : b ≠ a :=
        fun h ↦ disjoint_left.mp (hdj k hjk.symm) (mem_sdiff.mp hb'.2).1 (by simp [h])
      have hav : a ≠ v_c := disjoint_iff_ne.mp hdisj _
        (s3Edge_subset_univ_image fU j (mem_sdiff.mp ha'.2).1) _ hv_cm.2
      have hbv : b ≠ v_c := disjoint_iff_ne.mp hdisj _
        (s3Edge_subset_univ_image fU k (mem_sdiff.mp hb'.2).1) _ hv_cm.2
      have he_eq : e = {a, b, v_c} := (eq_of_subset_of_card_le (insert_subset_iff.mpr
        ⟨ha'.1, insert_subset_iff.mpr ⟨hb'.1, singleton_subset_iff.mpr hv_cm.1⟩⟩)
        (by rw [he3, card_insert_of_notMem (by simp [hba.symm, hav]), card_pair hbv])).symm
      obtain ⟨l, hlj, hlk⟩ := fin3_other (j := j) (k := k)
      exact s3_p2_not_p5_mix hG hfU hfV hdisj heG hu0 ha'.2 hv_cm.2
        (fun h ↦ hv0 (h ▸ hv_cm.1)) hb'.1 hba he_eq
        (fun h ↦ disjoint_left.mp hdisj (s3Edge_subset_univ_image fU k (mem_sdiff.mp hb'.2).1) h)
        (linear_notMem_of_mem_ne hG.isLinear (s3Edge_mem hfU j) heG
          (fun heq ↦ hu0 (heq ▸ by simp [s3Edge])) hba.symm (mem_sdiff.mp ha'.2).1 ha'.1
          (he_eq ▸ by simp)) ⟨l, hlj, fun h ↦ disjoint_left.mp (hdk l hlk) h (by simp)⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at heV
      exact h_c3 heV (by omega)
  · obtain ⟨a, ha_eq⟩ := card_eq_one.mp hc1; have ham := mem_inter.mp (ha_eq ▸ mem_singleton_self a)
    have ha0 : a ≠ fU 0 := fun h ↦ hu0 (h ▸ ham.1)
    obtain ⟨j, _, _, _, _, hsj, _⟩ := s3_leaf_decomp hfU ham.2 ha0
    have ha_j : a ∈ s3Edge fU j \ {fU 0} := mem_sdiff.mpr ⟨hsj ▸ by simp, mem_singleton.not.mpr ha0⟩
    by_cases heV : (e ∩ V_set).Nonempty
    · have hle3 : #((e ∩ U_set) ∪ (e ∩ V_set)) ≤ 3 :=
        (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq he3
      rw [card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right), hc1] at hle3
      have hposV : 1 ≤ #(e ∩ V_set) := card_pos.mpr heV
      rcases (by dsimp only [V_set] at hposV ⊢; omega :
          #(e ∩ V_set) = 2 ∨ #(e ∩ V_set) = 1) with hcV2 | hcV1
      · exact s3_p2_not_c3_on_v hG hfU hfV hdisj heG hu0 hv0 ha_eq hcV2
      · obtain ⟨v_c, hv_eq⟩ := card_eq_one.mp hcV1
        have hvm := mem_inter.mp (hv_eq ▸ mem_singleton_self v_c)
        obtain ⟨b, hba, hbv, he_eq⟩ := exists_third_of_two_mem_edge heG
          (disjoint_iff_ne.mp hdisj a ham.2 v_c hvm.2) ham.1 hvm.1
        have hbU : b ∉ U_set :=
          fun h ↦ hba (mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, h⟩))
        have hbV : b ∉ V_set :=
          fun h ↦ hbv (mem_singleton.mp (hv_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, h⟩))
        obtain ⟨l, hlj, _⟩ := fin3_other (j := j) (k := j)
        exact s3_p2_not_p5_mix hG hfU hfV hdisj heG hu0 ha_j hvm.2
          (fun h ↦ hv0 (h ▸ hvm.1)) (he_eq ▸ by simp) hba he_eq hbV
          (fun h ↦ hbU (s3Edge_subset_univ_image fU j h))
          ⟨l, hlj, fun h ↦ hbU (s3Edge_subset_univ_image fU l h)⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at heV
      obtain ⟨b, c, hbc, hba, hca, hbe, hce, he_eq⟩ := edge_pair_of_mem heG ham.1
      have hbU : b ∉ U_set := fun h ↦ hba (mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hbe, h⟩))
      have hcU : c ∉ U_set := fun h ↦ hca (mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hce, h⟩))
      obtain ⟨l, hlj, _⟩ := fin3_other (j := j) (k := j)
      obtain ⟨a'₁, u₁, u₂, _, h5, hmemU5, heL, heJ, _, _⟩ := s3_arm_with_other hfU hlj ha_j
      have hnd : ([u₁, u₂, fU 0, a'₁, a, b, c] : List V).Nodup :=
        nodup_append_of_mem_disjoint h5 (by simp [hbc]) (S := U_set) (T := {b, c})
          hmemU5 (by simp) (disjoint_right.mpr fun _ hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      exact not_disjoint_p2_of_p3_list hG hfV [u₁, u₂, fU 0, a'₁, a, b, c] rfl hnd heL heJ
        (he_eq ▸ heG) (forall_mem_seven (disjoint_left.mp hdisj (hmemU5 _ (by simp)))
          (disjoint_left.mp hdisj (hmemU5 _ (by simp)))
          (disjoint_left.mp hdisj (hmemU5 _ (by simp)))
          (disjoint_left.mp hdisj (hmemU5 _ (by simp)))
          (disjoint_left.mp hdisj ham.2) (disjoint_left.mp heV hbe) (disjoint_left.mp heV hce))

private lemma s3_p2_incEdgesSet_v_mem_center {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (looseStarUniform 3 3).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (he : e ∈ incEdgesSet G (univ.image fV)) : fU 0 ∈ e ∨ fV 2 ∈ e := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hu0, hv0⟩
  rcases mem_incEdgesSet_iff.mp he with ⟨heG, hneV⟩
  have he_notU : Disjoint e (univ.image fU) := disjoint_left.mpr fun x hxe hxU ↦
    (s3_p2_incEdgesSet_u_mem_center hG hfU hfV hdisj
      (mem_incEdgesSet_iff.mpr ⟨heG, ⟨x, mem_inter.mpr ⟨hxe, hxU⟩⟩⟩)).elim hu0 hv0
  obtain ⟨fP2, hfP2, _, hP2_sub⟩ := s3_p2_of_two_edges hfU (by decide : (0 : Fin 3) ≠ 1)
  exact p2_not_add_edge_disjoint hG hfV hfP2 (hdisj.mono_left hP2_sub).symm heG hv0 hneV
    (he_notU.mono_right hP2_sub)

/-- An extremal candidate `G` contains no vertex-disjoint copies of `S_3` (`looseStarUniform 3 3`)
and `P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_s3_and_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : (looseStarUniform 3 3).IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (univ.image fU) (univ.image fV) := fun hdisj ↦ by
  classical
  let U_set := univ.image fU; let V_set := univ.image fV
  let u₀ := fU 0; let v₀ := fV 2
  have hu₀U : u₀ ∈ U_set := mem_image_of_mem fU (mem_univ 0)
  have hv₀V : v₀ ∈ V_set := mem_image_of_mem fV (mem_univ 2)
  have huv₀ : u₀ ≠ v₀ := disjoint_iff_ne.mp hdisj u₀ hu₀U v₀ hv₀V
  let S : Finset V := univ.filter fun x ↦
    x = u₀ ∨ x = v₀ ∨ ∃ e ∈ G.edges, x ∈ e ∧ (u₀ ∈ e ∨ v₀ ∈ e)
  have hUS : U_set ⊆ S := fun x hx ↦ mem_filter.mpr ⟨mem_univ x, by
    by_cases hx0 : x = u₀; · exact Or.inl hx0
    obtain ⟨j, _, _, _, _, hsj, _⟩ := s3_leaf_decomp hfU hx hx0
    exact Or.inr (Or.inr
      ⟨s3Edge fU j, s3Edge_mem hfU j, hsj ▸ by simp, Or.inl (hsj ▸ by simp [u₀])⟩)⟩
  have hVS : V_set ⊆ S := fun x hx ↦ mem_filter.mpr ⟨mem_univ x, by
    by_cases hx0 : x = v₀; · exact Or.inr (Or.inl hx0)
    obtain ⟨_, _, _, _, _, he1, _⟩ := p2_leaf_decomp hfV hx hx0
    exact Or.inr (Or.inr ⟨_, he1, by simp, Or.inr (by simp [v₀])⟩)⟩
  let W : Finset V := (S \ (U_set ∪ V_set)).filter fun w ↦
    ∃ t ∈ V_set, ({u₀, t, w} : Finset V) ∈ G.edges
  have hW_le : #W ≤ 5 := by
    have hV5 : #V_set = 5 := by
      rw [card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ, Fintype.card_fin]
    exact (card_le_of_exists_pair_edge hG.isLinear
      (fun _ ht ↦ disjoint_iff_ne.mp hdisj u₀ hu₀U _ ht)
      (disjoint_left.mpr fun _ hw ht ↦ (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_right _ ht))
      (fun hu ↦ (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_union_left _ hu₀U)) ⟨v₀, hv₀V⟩
      fun _ hw ↦ (mem_filter.mp hw).2).trans_eq hV5
  let S' := S \ W
  have hS'_mem : ∀ h ∈ incEdgesSet G S', u₀ ∈ h ∨ v₀ ∈ h := fun h hh ↦ by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hu0_h, hv0_h⟩
    rcases mem_incEdgesSet_iff.mp hh with ⟨hhG, p, hp⟩; rcases mem_inter.mp hp with ⟨hph, hpS'⟩
    have hdisj_hU : Disjoint h U_set := disjoint_left.mpr fun x hxh hxU ↦
      (s3_p2_incEdgesSet_u_mem_center hG hfU hfV hdisj
        (mem_incEdgesSet_iff.mpr ⟨hhG, ⟨x, mem_inter.mpr ⟨hxh, hxU⟩⟩⟩)).elim hu0_h hv0_h
    have hdisj_hV : Disjoint h V_set := disjoint_left.mpr fun x hxh hxV ↦
      (s3_p2_incEdgesSet_v_mem_center hG hfU hfV hdisj
        (mem_incEdgesSet_iff.mpr ⟨hhG, ⟨x, mem_inter.mpr ⟨hxh, hxV⟩⟩⟩)).elim hu0_h hv0_h
    have hpU : p ∉ U_set := disjoint_left.mp hdisj_hU hph
    have hpV : p ∉ V_set := disjoint_left.mp hdisj_hV hph
    have hpS := (mem_sdiff.mp hpS').1; have hpW := (mem_sdiff.mp hpS').2
    rcases mem_filter.mp hpS with ⟨_, rfl | rfl | ⟨ep, hepG, hpep, hep_c⟩⟩
    · exact hpU hu₀U
    · exact hpV hv₀V
    · have hp_not_uv : p ≠ u₀ ∧ p ≠ v₀ := ⟨fun h ↦ hpU (h ▸ hu₀U), fun h ↦ hpV (h ▸ hv₀V)⟩
      have hnot_both : ¬ (u₀ ∈ ep ∧ v₀ ∈ ep) := fun ⟨hu_ep, hv_ep⟩ ↦ hpW (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hpS, by simp [hpU, hpV]⟩, v₀, hv₀V,
          (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu_ep, insert_subset_iff.mpr
            ⟨hv_ep, singleton_subset_iff.mpr hpep⟩⟩) (by rw [G.edge_card ep hepG,
              card_insert_of_notMem (by simp [huv₀, hp_not_uv.1.symm]),
              card_pair hp_not_uv.2.symm])).symm ▸ hepG⟩)
      obtain ⟨y, z, hyz, hyp, hzp, _, _, hh_eq⟩ := edge_pair_of_mem hhG hph
      rcases hep_c with hu_ep | hv_ep
      · obtain ⟨w', hw'u, hw'p, hep_eq⟩ :=
          exists_third_of_two_mem_edge hepG hp_not_uv.1.symm hu_ep hpep
        have hw'h : w' ∉ h := linear_notMem_of_mem_ne hG.isLinear hhG hepG
          (fun heq ↦ hu0_h (heq ▸ hu_ep)) hw'p.symm hph hpep (hep_eq ▸ by simp)
        have hw'U : w' ∉ U_set := fun hw' ↦ by
          by_cases h0 : w' = u₀; · exact hw'u h0
          obtain ⟨j, _, _, _, _, hsj, _⟩ := s3_leaf_decomp hfU hw' h0
          exact hpU (s3Edge_subset_univ_image fU j ((hG.isLinear.eq_of_pair_subset hepG
            (s3Edge_mem hfU j) hw'u (hep_eq ▸ by simp) hu_ep (hsj ▸ by simp)
            (hsj ▸ by simp [u₀])) ▸ hpep))
        have hw'V : w' ∉ V_set := fun hw' ↦
          hpW (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpS, by simp [hpU, hpV]⟩, w', hw', hep_eq ▸ hepG⟩)
        have hnd3 : ([fU 1, fU 2, u₀] : List V).Nodup := (List.nodup_map_iff
          (isEmbed_iff.mp hfU).1).mpr (show ([1, 2, 0] : List (Fin 7)).Nodup by decide)
        exact not_p2_of_center_ep_h hG hfV (mem_image_of_mem fU (mem_univ 1))
          (mem_image_of_mem fU (mem_univ 2)) hu₀U hnd3 hhG hh_eq hyz hyp hzp hw'p hw'h
          hw'U hpU hdisj_hU (by rw [triple_perm_120]; exact s3Edge_mem hfU 0) (hep_eq ▸ hepG)
          hw'V hpV hdisj hdisj_hV
      · have hu_not_ep : u₀ ∉ ep := fun hu ↦ hnot_both ⟨hu, hv_ep⟩
        obtain ⟨w', hw'v, hw'p, hep_eq⟩ :=
          exists_third_of_two_mem_edge hepG hp_not_uv.2.symm hv_ep hpep
        have hw'h : w' ∉ h := linear_notMem_of_mem_ne hG.isLinear hhG hepG
          (fun heq ↦ hv0_h (heq ▸ hv_ep)) hw'p.symm hph hpep (hep_eq ▸ by simp)
        have hw'V : w' ∉ V_set := fun hw' ↦ by
          by_cases h0 : w' = v₀; · exact hw'v h0
          exact hpV (p2_edge_subset_of_mem_erase hG.isLinear hfV hepG hv_ep
            (mem_erase.mpr ⟨h0, hw'⟩) (hep_eq ▸ by simp) hpep)
        obtain ⟨k, l, hkl, hwk, hwl⟩ := s3_two_other_edges_avoid (isEmbed_iff.mp hfU).1
          (fun h : w' = u₀ ↦ hu_not_ep (h ▸ (hep_eq ▸ by simp)))
        obtain ⟨fP2, hfP2, hP2_img, hP2_sub⟩ := s3_p2_of_two_edges hfU hkl
        have hnd3 : ([fV 0, fV 1, v₀] : List V).Nodup := (List.nodup_map_iff
          (isEmbed_iff.mp hfV).1).mpr (show ([0, 1, 2] : List (Fin 5)).Nodup by decide)
        exact not_p2_of_center_ep_h hG hfP2 (mem_image_of_mem fV (mem_univ 0))
          (mem_image_of_mem fV (mem_univ 1)) hv₀V hnd3 hhG hh_eq hyz hyp hzp hw'p hw'h
          hw'V hpV hdisj_hV (p2_edges_mem hfV).1 (hep_eq ▸ hepG)
          (fun hw' ↦ (mem_union.mp (hP2_img ▸ hw')).elim hwk hwl) (fun hp ↦ hpU (hP2_sub hp))
          (hdisj.symm.mono_right hP2_sub) (hdisj_hU.mono_right hP2_sub)
  have hUS' : U_set ⊆ S' := fun _ hx ↦
    mem_sdiff.mpr ⟨hUS hx, fun hxW ↦ (mem_sdiff.mp (mem_filter.mp hxW).1).2 (mem_union_left _ hx)⟩
  have hVS' : V_set ⊆ S' := fun _ hx ↦
    mem_sdiff.mpr ⟨hVS hx, fun hxW ↦ (mem_sdiff.mp (mem_filter.mp hxW).1).2 (mem_union_right _ hx)⟩
  let T₀ := S' \ {u₀, v₀}
  have hT₀_ge : 10 ≤ #T₀ := by
    have hsub : U_set.erase u₀ ∪ V_set.erase v₀ ⊆ T₀ := fun _ hx ↦ mem_sdiff.mpr
      ⟨(mem_union.mp hx).elim (fun h ↦ hUS' (mem_of_mem_erase h))
        (fun h ↦ hVS' (mem_of_mem_erase h)), by
        simp only [mem_insert, mem_singleton, not_or]
        rcases mem_union.mp hx with hxU | hxV
        · exact ⟨ne_of_mem_erase hxU, disjoint_iff_ne.mp hdisj _ (mem_of_mem_erase hxU) _ hv₀V⟩
        · exact ⟨disjoint_iff_ne.mp hdisj.symm _ (mem_of_mem_erase hxV) _ hu₀U,
            ne_of_mem_erase hxV⟩⟩
    have hU6 : #(U_set.erase u₀) = 6 := by
      rw [card_erase_of_mem hu₀U, card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ,
        Fintype.card_fin]
    have hV4 : #(V_set.erase v₀) = 4 := by
      rw [card_erase_of_mem hv₀V, card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ,
        Fintype.card_fin]
    have hle := card_le_card hsub
    rw [card_union_of_disjoint (hdisj.mono (erase_subset _ _) (erase_subset _ _)), hU6, hV4] at hle
    exact hle
  have hS'_card : #S' = #T₀ + 2 := by
    have hcard := card_sdiff_add_card_eq_card
      (insert_subset_iff.mpr ⟨hUS' hu₀U, singleton_subset_iff.mpr (hVS' hv₀V)⟩)
    rw [card_pair huv₀] at hcard; exact hcard.symm
  have hSW_disj : Disjoint T₀ W :=
    disjoint_left.mpr fun _ hxT hxW ↦ (mem_sdiff.mp (mem_sdiff.mp hxT).1).2 hxW
  let E_all := incEdgesSet G S'; let E_uv := E_all.filter fun e ↦ u₀ ∈ e ∧ v₀ ∈ e
  let E_u := E_all.filter fun e ↦ u₀ ∈ e ∧ v₀ ∉ e; let E_v := E_all.filter fun e ↦ u₀ ∉ e ∧ v₀ ∈ e
  have hcov : E_all ⊆ E_uv ∪ E_u ∪ E_v := fun e he ↦ by
    rcases hS'_mem e he with hu | hv <;> by_cases hu' : u₀ ∈ e <;> by_cases hv' : v₀ ∈ e <;>
      first | exact absurd hu hu' | exact absurd hv hv' | simp [E_uv, E_u, E_v, he, hu', hv']
  have hE_uv_le : #E_uv ≤ 1 :=
    card_pair_filter_le_one hG.isLinear (fun _ h ↦ (mem_incEdgesSet_iff.mp h).1) huv₀
  have hdouble : ∀ {c d : V}, (c = u₀ ∧ d = v₀) ∨ (c = v₀ ∧ d = u₀) →
      2 * #(E_all.filter fun e ↦ c ∈ e ∧ d ∉ e) ≤ #T₀ + #W := fun {c d} hcd ↦ by
    rw [← card_union_of_disjoint hSW_disj]
    refine two_mul_card_edges_mem_le hG.isLinear
      (fun _ he ↦ (mem_incEdgesSet_iff.mp (mem_filter.mp he).1).1)
      (fun _ he ↦ (mem_filter.mp he).2.1) fun e he q hqe ↦ ?_
    have he' := mem_filter.mp he
    have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ q, Or.inr (Or.inr
      ⟨e, (mem_incEdgesSet_iff.mp he'.1).1, mem_of_mem_erase hqe,
        hcd.elim (fun h ↦ Or.inl (h.1 ▸ he'.2.1)) (fun h ↦ Or.inr (h.1 ▸ he'.2.1))⟩)⟩
    by_cases hqW : q ∈ W; · exact mem_union_right _ hqW
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqS, hqW⟩, ?_⟩)
    simp only [mem_insert, mem_singleton, not_or]
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ne_of_mem_erase hqe, fun hv ↦ he'.2.2 (hv ▸ mem_of_mem_erase hqe)⟩
    · exact ⟨fun hu ↦ he'.2.2 (hu ▸ mem_of_mem_erase hqe), ne_of_mem_erase hqe⟩
  have hEu := hdouble (Or.inl ⟨rfl, rfl⟩); change 2 * #E_u ≤ #T₀ + #W at hEu
  have hEv := hdouble (Or.inr ⟨rfl, rfl⟩)
  have hEv_eq : E_v = E_all.filter fun e ↦ v₀ ∈ e ∧ u₀ ∉ e := by ext e; simp [E_v, and_comm]
  rw [← hEv_eq] at hEv
  have h1 := (card_le_card hcov).trans (card_union_le (E_uv ∪ E_u) E_v)
  have h2 := card_union_le E_uv E_u
  change #E_all ≤ #(E_uv ∪ E_u) + #E_v at h1
  have hdense := hG.mul_card_le_incEdgesSet S'; change 15 * #S' ≤ 11 * #E_all at hdense
  omega

/-- Induced-subhypergraph avoidance for `S_3` (`looseStarUniform 3 3`) and `P_2` (`loosePath 3 2`)
on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_s3_and_p2_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((looseStarUniform 3 3).Embeds (G.induce U_set) ∧
      (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseStarUniform (by decide) 3) hfU
  obtain ⟨hfV', hV_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_s3_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end DisjointS3AndP2

end Papers.arxiv_2601_19068

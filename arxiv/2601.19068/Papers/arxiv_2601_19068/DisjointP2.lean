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
import Papers.arxiv_2601_19068.DisjointS3P2

/-!
# Avoidance of Two Disjoint `P_2` Copies in Extremal Candidates (Lemma 3.13(2) & Lemma 3.1)

Formalization of Claim 3.14, Lemma 3.13(2) (`\label{2P2}`, part 2), and Lemma 3.1 of
`arXiv:2601.19068v1` (`main.tex:456–458, 1377–1496`) under standard Lean
axioms, building on `Papers.arxiv_2601_19068.DisjointS3P2`.

## Main declarations

- `Papers.arxiv_2601_19068.disjointP2OutsideSet`,
  `Papers.arxiv_2601_19068.mem_disjointP2OutsideSet_iff`,
  `Papers.arxiv_2601_19068.mem_disjointP2OutsideSet_iff_sdiff`: the outside vertex set `W` of
  vertices `w ∉ S` adjacent via `E_2(S)` without forming `{fV 2, w, fU 2} ∈ G.edges`
  (`main.tex:1425`).
- `Papers.arxiv_2601_19068.IsExtremalCandidate.card_disjointP2OutsideSet_le_one`:
  Claim 3.14, proving `#(disjointP2OutsideSet G fU fV) ≤ 1`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_p2_and_p2`: no extremal
  candidate `G` embeds two vertex-disjoint copies of `P_2` (`loosePath 3 2`).
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_two_disjoint_p2`:
  `¬ (disjointCopies 2 (loosePath 3 2)).Embeds G`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 1377–1496 (`\label{2P2}`, part 2, and Claim 3.14 `\label{Exonly}`):
    `disjointP2OutsideSet`, `IsExtremalCandidate.card_disjointP2OutsideSet_le_one`,
    `IsExtremalCandidate.not_embeds_disjoint_p2_and_p2`.
  - Lines 456–458: `IsExtremalCandidate.not_embeds_two_disjoint_p2`.

## Formalization Notes

None for the theorem and claim statements. In `main.tex:1494–1495`, the proof writes `8 + 2|W'|`
in place of `12 + 2|W'|`, `y_1 ∉ W` in place of `y_1 ∉ S ∪ W'`, and `z` for `x ∈ W' \ W`; the
formalization uses the exact `12 + 2|W'|` bound and `y_1 ∉ S ∪ W'`.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Linearity, Bridge-Path, and `P_2` Helpers -/

section Helpers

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

private lemma isEmbed_s3_of_list {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (L : List V) (hlen : L.length = 7) (hnd : L.Nodup)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[0]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[0]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges) :
    (looseStarUniform 3 3).IsEmbed G (fun i : Fin 7 ↦ L[i.1]'(i.2.trans_le hlen.ge)) := by
  refine isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd, isHom_iff.mpr fun e he ↦ ?_⟩
  rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
  rw [s3Edge_image_eq]; simp only [s3Edge]; fin_cases j <;> assumption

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

private lemma sdiff_eq_singleton_of_incEdgesAt_two {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {S e : Finset V} (he : e ∈ incEdgesAt G S 2) :
    ∃ q : V, e \ S = {q} ∧ q ∈ e ∧ q ∉ S := by
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc2⟩
  obtain ⟨q, hq⟩ := card_eq_one.mp (by
    have := card_inter_add_card_sdiff e S; rw [hc2, G.edge_card e heG] at this; omega :
    #(e \ S) = 1)
  have hqm := mem_sdiff.mp (hq ▸ mem_singleton_self q)
  exact ⟨q, hq, hqm.1, hqm.2⟩

private lemma mem_incEdgesAt_two_of_empty_one {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {S e : Finset V} (h1 : incEdgesAt G S 1 = ∅)
    (heG : e ∈ G.edges) (hne : (e ∩ S).Nonempty) (hnsub : ¬ e ⊆ S) :
    e ∈ incEdgesAt G S 2 := by
  have hpos : 1 ≤ #(e ∩ S) := card_pos.mpr hne
  have hle : #(e ∩ S) ≤ 3 := (card_le_card inter_subset_left).trans_eq (G.edge_card e heG)
  have hne1 : #(e ∩ S) ≠ 1 := fun h ↦ by
    have hm : e ∈ incEdgesAt G S 1 := mem_incEdgesAt_iff.mpr ⟨heG, h⟩; rw [h1] at hm; simp at hm
  have hne3 : #(e ∩ S) ≠ 3 := fun h ↦ hnsub
    ((eq_of_subset_of_card_le inter_subset_left (by rw [G.edge_card e heG, h])).symm.trans_subset
      inter_subset_right)
  exact mem_incEdgesAt_iff.mpr ⟨heG, by omega⟩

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

private lemma mem_five_rev {V : Type*} [DecidableEq V] {A : Finset V} {a b c d e : V}
    (hA : A = {a, b, c, d, e}) {x : V} (hx : x ∈ ([e, d, c, b, a] : List V)) : x ∈ A :=
  mem_of_five_list hA (List.mem_reverse.mp hx)

private lemma mem_five_last3 {V : Type*} [DecidableEq V] {A : Finset V} {a b c d e : V}
    (hA : A = {a, b, c, d, e}) {x : V} (hx : x ∈ ([e, d, c] : List V)) : x ∈ A := by
  rw [hA]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp

private lemma nodup5_disj3 {V : Type*} {a b c d e : V}
    (h : ([a, b, c, d, e] : List V).Nodup) {x : V} (hx : x ∈ ([e, d, c] : List V)) :
    x ≠ a ∧ x ≠ b := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩ <;> simp_all

private lemma nodup5_last2 {V : Type*} {a b c d e : V}
    (h : ([a, b, c, d, e] : List V).Nodup) : d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.1

private lemma nodup2_mk {V : Type*} {a b : V} (hab : a ≠ b) : ([a, b] : List V).Nodup := by
  simp [hab]

private lemma nodup4_mk {V : Type*} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ([a, b, c, d] : List V).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma nodup5_mk {V : Type*} {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : ([a, b, c, d, e] : List V).Nodup := by
  simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private lemma nodup_perm_eleven_a {V : Type*} {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 : V}
    (h : ([a0, a1, a2, a3] ++ [b0, b1, b2, b3] ++ [c0, c1, c2] : List V).Nodup) :
    ([a0, a1, a2, b0, c0, c1, c2, a3, b1, b2, b3] : List V).Nodup := by
  classical
  refine (List.Perm.nodup_iff ?_).mpr h; rw [List.perm_iff_count]; intro q
  simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil, Nat.zero_add]
  ac_rfl

private lemma nodup_perm_eleven_b {V : Type*} {b0 b1 b2 b3 a0 a1 a2 c0 c1 c2 c3 : V}
    (h : ([b0, b1, b2, b3] ++ [a0, a1, a2] ++ [c0, c1, c2, c3] : List V).Nodup) :
    ([b0, b1, b2, c0, a0, a1, a2, b3, c1, c2, c3] : List V).Nodup := by
  classical
  refine (List.Perm.nodup_iff ?_).mpr h; rw [List.perm_iff_count]; intro q
  simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil, Nat.zero_add]
  ac_rfl

private lemma twoConnected_crossing_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) (u : V) {A : Finset V}
    (hu : u ∉ A) (hAne : A.Nonempty) (hnot : insert u A ≠ univ) :
    ∃ e ∈ G.edges, u ∉ e ∧ (e ∩ A).Nonempty ∧ ¬ e ⊆ A := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert u A := by
    by_contra hall; push Not at hall; exact hnot (eq_univ_iff_forall.mpr hall)
  have hua : a ≠ u := fun h ↦ hu (h ▸ ha)
  have huz : z ≠ u := fun h ↦ hz (h ▸ mem_insert_self u A)
  have hreach := ((hG.twoConnected u).2
    (by simp : (⟨a, mem_compl.mpr (mem_singleton.not.mpr hua)⟩ : ↥({u}ᶜ : Finset V)) ∈ _)
    (by simp : (⟨z, mem_compl.mpr (mem_singleton.not.mpr huz)⟩ : ↥({u}ᶜ : Finset V)) ∈ _)).2.2
  obtain ⟨p, q, hpA, hqA, s, hs, hps, hqs⟩ := exists_adj_boundary
    (P := fun x : ↥({u}ᶜ : Finset V) ↦ x.1 ∈ A) hreach ha (fun h ↦ hz (mem_insert_of_mem h))
  rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e', he', rfl⟩
  refine ⟨e'.map (Function.Embedding.subtype _), mem_edges_restrict_iff.mp he', fun hu_e ↦ ?_,
    ⟨p.1, mem_inter.mpr ⟨mem_map_of_mem _ hps, hpA⟩⟩, fun heA ↦ hqA (heA (mem_map_of_mem _ hqs))⟩
  rcases mem_map.mp hu_e with ⟨r, _, hr⟩; exact mem_compl.mp r.2 (mem_singleton.mpr hr)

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

private lemma card_filter_mem_le_one {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {E : Finset (Finset V)} (hE : E ⊆ G.edges) {w c : V}
    (hw : ∀ e ∈ E, w ∈ e) (hwc : w ≠ c) : #(E.filter (c ∈ ·)) ≤ 1 := by
  have heq : E.filter (c ∈ ·) = E.filter fun e ↦ w ∈ e ∧ c ∈ e := by
    ext e; simp only [mem_filter]; exact and_congr_right fun h ↦ ⟨fun hc ↦ ⟨hw e h, hc⟩, (·.2)⟩
  rw [heq]; exact card_pair_filter_le_one hlin hE hwc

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

private lemma card_inter_pair_le_one {V : Type*} [DecidableEq V] {f : Finset V} {p q : V}
    (hnot : ¬ (p ∈ f ∧ q ∈ f)) : #(f ∩ {p, q}) ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb ↦ by
    simp only [mem_inter, mem_insert, mem_singleton] at ha hb
    rcases ha with ⟨haf, rfl | rfl⟩ <;> rcases hb with ⟨hbf, rfl | rfl⟩
    · rfl
    · exact absurd ⟨haf, hbf⟩ hnot
    · exact absurd ⟨hbf, haf⟩ hnot
    · rfl

end Helpers

/-! ### 2. Claim 3.14, Lemma 3.13(2), and Lemma 3.1 -/

section DisjointP2AndP2

private lemma p2_p2_not_hit_only_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {f g : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) (hg : (loosePath 3 2).IsEmbed G g)
    (hdisj : Disjoint (univ.image f) (univ.image g)) {e : Finset V} (heG : e ∈ G.edges)
    (hc1 : #(e ∩ univ.image f) = 1) (he_g : Disjoint e (univ.image g)) : False := by
  by_cases hf2 : f 2 ∈ e
  · obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
    have hxf2 : x = f 2 :=
      (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hf2, mem_image_of_mem f (mem_univ 2)⟩)).symm
    subst hxf2; obtain ⟨a, b, hab, haf2, hbf2, hae, hbe, he_eq⟩ := edge_pair_of_mem heG hf2
    have haf : a ∉ univ.image f := fun h ↦ haf2 (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hae, h⟩))
    have hbf : b ∉ univ.image f := fun h ↦ hbf2 (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hbe, h⟩))
    have hnd5 : ([f 2, f 0, f 1, f 3, f 4] : List V).Nodup := by
      simpa using (List.nodup_map_iff (isEmbed_iff.mp hf).1).mpr
        (by decide : ([2, 0, 1, 3, 4] : List (Fin 5)).Nodup)
    have hnd : ([f 2, f 0, f 1, f 3, f 4, a, b] : List V).Nodup :=
      nodup_append_of_mem_disjoint hnd5 (by simp [hab]) (S := univ.image f) (T := {a, b})
        (fun _ hy ↦ by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _))
        (by simp) (disjoint_right.mpr fun _ hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    obtain ⟨he0, he1⟩ := p2_edges_mem hf
    have hfS3 := isEmbed_s3_of_list [f 2, f 0, f 1, f 3, f 4, a, b] rfl hnd
      (by rw [triple_perm_201]; exact he0) he1 (he_eq ▸ heG)
    refine hG.not_embeds_disjoint_s3_and_p2 hfS3 hg (disjoint_left.mpr fun _ hzS hzG ↦ ?_)
    rcases mem_image.mp hzS with ⟨i, _, rfl⟩
    fin_cases i
    · exact disjoint_left.mp hdisj (mem_image_of_mem f (mem_univ 2)) hzG
    · exact disjoint_left.mp hdisj (mem_image_of_mem f (mem_univ 0)) hzG
    · exact disjoint_left.mp hdisj (mem_image_of_mem f (mem_univ 1)) hzG
    · exact disjoint_left.mp hdisj (mem_image_of_mem f (mem_univ 3)) hzG
    · exact disjoint_left.mp hdisj (mem_image_of_mem f (mem_univ 4)) hzG
    · exact disjoint_left.mp he_g hae hzG
    · exact disjoint_left.mp he_g hbe hzG
  · exact p2_not_add_edge_disjoint hG hf hg hdisj heG hf2 (card_pos.mp (by omega)) he_g

private lemma p2_p2_incEdgesAt_one_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    incEdgesAt G (univ.image fU ∪ univ.image fV) 1 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro e he; rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc1⟩
  have hsum : #(e ∩ univ.image fU) + #(e ∩ univ.image fV) = 1 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hc1]
  rcases (by omega : #(e ∩ univ.image fU) = 1 ∧ #(e ∩ univ.image fV) = 0 ∨
      #(e ∩ univ.image fU) = 0 ∧ #(e ∩ univ.image fV) = 1) with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · exact p2_p2_not_hit_only_one hG hfU hfV hdisj heG hU
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hV))
  · exact p2_p2_not_hit_only_one hG hfV hfU hdisj.symm heG hV
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hU))

private lemma card_edges_inter_p2_two_le_four {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) :
    #(G.edges.filter fun e ↦ #(e ∩ univ.image f) = 2) ≤ 4 := by
  let P : Finset (Finset V) := {{f 0, f 3}, {f 0, f 4}, {f 1, f 3}, {f 1, f 4}}
  have hP_le : #P ≤ 4 := (card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_insert_le _ _).trans (by simp)
  obtain ⟨he0, he1⟩ := p2_edges_mem hf
  refine (card_le_card_of_injOn (fun e ↦ e ∩ univ.image f) (fun e he ↦ ?_)
    fun e₁ h₁ e₂ h₂ hEq ↦ ?_).trans hP_le
  · rcases mem_filter.mp (mem_coe.mp he) with ⟨heG, hc2⟩
    have hf2_not : f 2 ∉ e := fun hf2 ↦ by
      have hpos : 0 < #((e ∩ univ.image f).erase (f 2)) := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hf2, mem_image_of_mem f (mem_univ 2)⟩), hc2]; decide
      obtain ⟨x, hx⟩ := card_pos.mp hpos; have hx' := mem_inter.mp (mem_of_mem_erase hx)
      have hsub := p2_edge_subset_of_mem_erase hlin hf heG hf2
        (mem_erase.mpr ⟨ne_of_mem_erase hx, hx'.2⟩) hx'.1
      rw [inter_eq_left.mpr hsub, G.edge_card e heG] at hc2; omega
    obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp hc2
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_inter.mp (hxy_eq ▸ mem_insert_self x {y})).2
    obtain ⟨j, _, rfl⟩ :=
      mem_image.mp (mem_inter.mp (hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y))).2
    have hxi : f i ∈ e := (mem_inter.mp (hxy_eq ▸ mem_insert_self (f i) {f j})).1
    have hyj : f j ∈ e :=
      (mem_inter.mp (hxy_eq ▸ mem_insert_of_mem (mem_singleton_self (f j)))).1
    have hnot_pair : ∀ (a b : Fin 5) (ed : Finset V), ed ∈ G.edges → f a ∈ ed → f b ∈ ed →
        f 2 ∈ ed → ¬ (i = a ∧ j = b ∨ i = b ∧ j = a) := fun _ _ _ hed ha hb h2 h ↦
      h.elim (fun ⟨rfl, rfl⟩ ↦ hf2_not (hlin.eq_of_pair_subset heG hed hxy hxi hyj ha hb ▸ h2))
        (fun ⟨rfl, rfl⟩ ↦ hf2_not (hlin.eq_of_pair_subset heG hed hxy hxi hyj hb ha ▸ h2))
    have h01 := hnot_pair 0 1 {f 0, f 1, f 2} he0 (by simp) (by simp) (by simp)
    have h34 := hnot_pair 3 4 {f 2, f 3, f 4} he1 (by simp) (by simp) (by simp)
    have hi2 : i ≠ 2 := fun h ↦ hf2_not (h ▸ hxi)
    have hj2 : j ≠ 2 := fun h ↦ hf2_not (h ▸ hyj)
    have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
    rw [mem_coe]; dsimp only; rw [hxy_eq]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd (Or.inl ⟨rfl, rfl⟩) h01
    · exact absurd rfl hj2
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) h01
    · exact absurd rfl hij
    · exact absurd rfl hj2
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · exact absurd rfl hi2
    · exact absurd rfl hi2
    · exact absurd rfl hij
    · exact absurd rfl hi2
    · exact absurd rfl hi2
    · rw [pair_comm]; exact mem_insert_self _ _
    · rw [pair_comm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact absurd rfl hj2
    · exact absurd rfl hij
    · exact absurd (Or.inl ⟨rfl, rfl⟩) h34
    · rw [pair_comm]; exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [pair_comm]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · exact absurd rfl hj2
    · exact absurd (Or.inr ⟨rfl, rfl⟩) h34
    · exact absurd rfl hij
  · rcases mem_filter.mp (mem_coe.mp h₁) with ⟨he₁, hc₁⟩
    rcases mem_filter.mp (mem_coe.mp h₂) with ⟨he₂, _⟩
    dsimp only at hEq; obtain ⟨a, b, hab, hEq_ab⟩ := card_eq_two.mp hc₁
    have hEq_ab2 : e₂ ∩ univ.image f = {a, b} := hEq.symm.trans hEq_ab
    exact hlin.eq_of_pair_subset he₁ he₂ hab
      (mem_inter.mp (hEq_ab ▸ mem_insert_self a {b})).1
      (mem_inter.mp (hEq_ab ▸ mem_insert_of_mem (mem_singleton_self b))).1
      (mem_inter.mp (hEq_ab2 ▸ mem_insert_self a {b})).1
      (mem_inter.mp (hEq_ab2 ▸ mem_insert_of_mem (mem_singleton_self b))).1

private lemma p2_p2_card_induce_le_twelve {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(G.induce (univ.image fU ∪ univ.image fV)).edges ≤ 12 := by
  let U_set := univ.image fU; let V_set := univ.image fV
  let EU2 := G.edges.filter fun e ↦ #(e ∩ U_set) = 2
  let EV2 := G.edges.filter fun e ↦ #(e ∩ V_set) = 2
  have hcov : (G.induce (U_set ∪ V_set)).edges ⊆
      (G.induce U_set).edges ∪ (G.induce V_set).edges ∪ EU2 ∪ EV2 := fun e he ↦ by
    rcases mem_induce_edges_iff.mp he with ⟨heG, heS⟩; have he3 := G.edge_card e heG
    have hsum : #(e ∩ U_set) + #(e ∩ V_set) = 3 := by
      rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.mpr heS, he3]
    have hU_le : #(e ∩ U_set) ≤ 3 := (card_le_card inter_subset_left).trans_eq he3
    rcases (by omega : #(e ∩ U_set) = 3 ∨ #(e ∩ U_set) = 2 ∨
        #(e ∩ U_set) = 1 ∨ #(e ∩ U_set) = 0) with h3 | h2 | h1 | h0
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_induce_edges_iff.mpr ⟨heG,
        (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans_subset
          inter_subset_right⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨heG, h2⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨heG, by omega⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_induce_edges_iff.mpr ⟨heG,
        (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans_subset
          inter_subset_right⟩)))
  have hEU := card_edges_induce_loosePath_two_eq_two hlin hfU
  have hEV := card_edges_induce_loosePath_two_eq_two hlin hfV
  have hU2 := card_edges_inter_p2_two_le_four hlin hfU
  have hV2 := card_edges_inter_p2_two_le_four hlin hfV
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 := card_union_le ((G.induce U_set).edges ∪ (G.induce V_set).edges) EU2
  have h3 := card_union_le (G.induce U_set).edges (G.induce V_set).edges
  dsimp only [U_set, V_set, EU2, EV2] at h1 h2 h3; omega

private lemma p2_p2_incEdgesAt_two_mem_center {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (he : e ∈ incEdgesAt G (univ.image fU ∪ univ.image fV) 2) :
    fU 2 ∈ e ∨ fV 2 ∈ e := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hu0, hv0⟩
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc2⟩
  let U_set := univ.image fU; let V_set := univ.image fV
  have hsum : #(e ∩ U_set) + #(e ∩ V_set) = 2 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hc2]
  rcases (by omega : #(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 0 ∨
      #(e ∩ U_set) = 0 ∧ #(e ∩ V_set) = 2 ∨
      #(e ∩ U_set) = 1 ∧ #(e ∩ V_set) = 1) with ⟨hU, hV⟩ | ⟨hU, hV⟩ | ⟨hU, hV⟩
  · exact p2_not_add_edge_disjoint hG hfU hfV hdisj heG hu0
      (card_pos.mp (by dsimp only [U_set] at hU; omega))
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hV))
  · exact p2_not_add_edge_disjoint hG hfV hfU hdisj.symm heG hv0
      (card_pos.mp (by dsimp only [V_set] at hV; omega))
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hU))
  · obtain ⟨u_a, hu_eq⟩ := card_eq_one.mp hU; obtain ⟨v_b, hv_eq⟩ := card_eq_one.mp hV
    have hum := mem_inter.mp (hu_eq ▸ mem_singleton_self u_a)
    have hvm := mem_inter.mp (hv_eq ▸ mem_singleton_self v_b)
    obtain ⟨w, hwu, hwv, he_eq⟩ := exists_third_of_two_mem_edge heG
      (disjoint_iff_ne.mp hdisj u_a hum.2 v_b hvm.2) hum.1 hvm.1
    have hwU : w ∉ U_set :=
      fun h ↦ hwu (mem_singleton.mp (hu_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, h⟩))
    have hwV : w ∉ V_set :=
      fun h ↦ hwv (mem_singleton.mp (hv_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, h⟩))
    obtain ⟨_, _, _, hndU, hU_eq, heUa, heUb⟩ := p2_leaf_decomp hfU hum.2 (fun h ↦ hu0 (h ▸ hum.1))
    obtain ⟨_, _, _, hndV, hV_eq, heVa, heVb⟩ := p2_leaf_decomp hfV hvm.2 (fun h ↦ hv0 (h ▸ hvm.1))
    exact not_embeds_p5_of_bridge hG.not_embeds_p5 (List.nodup_reverse.mpr hndU) hndV
      (fun _ hx ↦ mem_five_rev hU_eq hx) (fun _ hy ↦ mem_of_five_list hV_eq hy)
      hdisj hwU hwV (by rw [triple_perm_210]; exact heUb)
      (by rw [triple_perm_210]; exact heUa) (he_eq ▸ heG) heVa heVb

private def p2W {V : Type*} [DecidableEq V]
    (G : UniformHypergraph 3 V) (fU fV : Fin 5 → V) : Finset V :=
  ((incEdgesAt G (univ.image fU ∪ univ.image fV) 2).filter
    fun f ↦ ¬ (fU 2 ∈ f ∧ fV 2 ∈ f)).biUnion id \ (univ.image fU ∪ univ.image fV)

private lemma mem_p2W_iff {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU fV : Fin 5 → V} {w : V} :
    w ∈ p2W G fU fV ↔ w ∉ univ.image fU ∪ univ.image fV ∧
      ∃ f ∈ incEdgesAt G (univ.image fU ∪ univ.image fV) 2,
        w ∈ f ∧ ¬ (fU 2 ∈ f ∧ fV 2 ∈ f) := by
  simp only [p2W, mem_sdiff, mem_biUnion, mem_filter, id_eq]
  exact ⟨fun ⟨⟨f, ⟨hf, hnot⟩, hwf⟩, hw⟩ ↦ ⟨hw, f, hf, hwf, hnot⟩,
    fun ⟨hw, f, hf, hwf, hnot⟩ ↦ ⟨⟨f, ⟨hf, hnot⟩, hwf⟩, hw⟩⟩

private lemma p2W_comm {V : Type*} [DecidableEq V]
    (G : UniformHypergraph 3 V) (fU fV : Fin 5 → V) : p2W G fV fU = p2W G fU fV := by
  ext w; simp only [mem_p2W_iff, Finset.union_comm, and_comm]

private lemma p2_p2_extract_center_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fA fB : Fin 5 → V}
    (hfA : (loosePath 3 2).IsEmbed G fA) {e : Finset V} {w : V}
    (hwAB : w ∉ univ.image fA ∪ univ.image fB)
    (he2 : e ∈ incEdgesAt G (univ.image fA ∪ univ.image fB) 2)
    (hwe : w ∈ e) (ha2 : fA 2 ∈ e) (hb2 : fB 2 ∉ e) :
    ∃ b ∈ (univ.image fB).erase (fB 2), ({fA 2, w, b} : Finset V) ∈ G.edges := by
  have heG := (mem_incEdgesAt_iff.mp he2).1
  have ha2S : fA 2 ∈ e ∩ (univ.image fA ∪ univ.image fB) :=
    mem_inter.mpr ⟨ha2, mem_union_left _ (mem_image_of_mem fA (mem_univ 2))⟩
  obtain ⟨t, ht_eq⟩ := card_eq_one.mp (by
    rw [card_erase_of_mem ha2S, (mem_incEdgesAt_iff.mp he2).2] :
      #((e ∩ (univ.image fA ∪ univ.image fB)).erase (fA 2)) = 1)
  have ht_m := mem_inter.mp (mem_of_mem_erase (ht_eq ▸ mem_singleton_self t))
  have hta : t ≠ fA 2 := ne_of_mem_erase (ht_eq ▸ mem_singleton_self t)
  have htw : t ≠ w := fun h ↦ hwAB (h ▸ ht_m.2)
  have haw : fA 2 ≠ w := fun h ↦ hwAB (mem_union_left _ (h ▸ mem_image_of_mem fA (mem_univ 2)))
  have he_eq : ({fA 2, w, t} : Finset V) = e := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ha2, insert_subset_iff.mpr ⟨hwe, singleton_subset_iff.mpr ht_m.1⟩⟩)
    (by rw [G.edge_card e heG, card_insert_of_notMem (by simp [haw, hta.symm]), card_pair htw.symm])
  rcases mem_union.mp ht_m.2 with htA | htB
  · exact absurd (mem_union_left _ (p2_edge_subset_of_mem_erase hlin hfA heG ha2
      (mem_erase.mpr ⟨hta, htA⟩) ht_m.1 hwe)) hwAB
  · exact ⟨t, mem_erase.mpr ⟨fun h ↦ hb2 (h ▸ ht_m.1), htB⟩, he_eq.symm ▸ heG⟩

private lemma p2_p2_mem_p2W_cases {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) {w : V} (hw : w ∈ p2W G fU fV) :
    w ∉ univ.image fU ∪ univ.image fV ∧
      ((∃ u_a ∈ (univ.image fU).erase (fU 2), ({fV 2, w, u_a} : Finset V) ∈ G.edges) ∨
        (∃ v_b ∈ (univ.image fV).erase (fV 2), ({fU 2, w, v_b} : Finset V) ∈ G.edges)) := by
  rcases mem_p2W_iff.mp hw with ⟨hw_notS, f, hf2, hwf, hnot_both⟩; refine ⟨hw_notS, ?_⟩
  rcases p2_p2_incEdgesAt_two_mem_center hG hfU hfV hdisj hf2 with hu2 | hv2
  · exact Or.inr (p2_p2_extract_center_edge hG.isLinear hfU hw_notS hf2 hwf hu2
      (fun hv ↦ hnot_both ⟨hu2, hv⟩))
  · exact Or.inl (p2_p2_extract_center_edge hG.isLinear hfV (by rwa [Finset.union_comm])
      (by rwa [Finset.union_comm]) hwf hv2 (fun hu ↦ hnot_both ⟨hu, hv2⟩))

private lemma p2_p2_cross_incEdges_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ u_a v_b : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : w₁ ∉ univ.image fU ∪ univ.image fV) (hw₂ : w₂ ∉ univ.image fU ∪ univ.image fV)
    (hu_a : u_a ∈ (univ.image fU).erase (fU 2)) (hv_b : v_b ∈ (univ.image fV).erase (fV 2))
    (h1 : ({fV 2, w₁, u_a} : Finset V) ∈ G.edges)
    (h2 : ({fU 2, w₂, v_b} : Finset V) ∈ G.edges) :
    G.incEdges w₂ ⊆ incEdgesAt G (univ.image fU ∪ univ.image fV) 2 := by
  intro f hf; rcases mem_incEdges_iff.mp hf with ⟨hfG, hw₂f⟩
  let U_set := univ.image fU; let V_set := univ.image fV; let S := U_set ∪ V_set
  have hfS : (f ∩ S).Nonempty := by
    by_contra hnone; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
    obtain ⟨u_a', u_d₁, u_d₂, hndU, hU_eq, heUa, heUb⟩ :=
      p2_leaf_decomp hfU (mem_of_mem_erase hu_a) (ne_of_mem_erase hu_a)
    obtain ⟨_, v_d₁, v_d₂, hndV, hV_eq, _, heVb⟩ :=
      p2_leaf_decomp hfV (mem_of_mem_erase hv_b) (ne_of_mem_erase hv_b)
    by_cases hw₁f : w₁ ∈ f
    · obtain ⟨y, hyw₂, hyw₁, hf_eq⟩ := exists_third_of_two_mem_edge hfG hw₁₂.symm hw₂f hw₁f
      have hmemU4 : ∀ x ∈ ([u_d₂, u_d₁, fU 2, u_a] : List V), x ∈ U_set := fun _ hx ↦
        mem_five_rev hU_eq (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)
      have hmemV4 : ∀ x ∈ ([v_b, fV 2, v_d₁, v_d₂] : List V), x ∈ V_set := fun _ hx ↦
        mem_of_five_list hV_eq (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)
      have hM_nd := nodup_append_of_mem_disjoint (nodup_append_of_mem_disjoint
        ((List.nodup_reverse.mpr hndU).sublist (by simp)) (hndV.sublist (by simp))
        hmemU4 hmemV4 hdisj) (by simp [hw₁₂.symm, hyw₂.symm, hyw₁] : ([w₂, y, w₁] : List V).Nodup)
        (S := S) (T := f) (fun x hx ↦ (List.mem_append.mp hx).elim
          (fun h ↦ mem_union_left _ (hmemU4 x h)) (fun h ↦ mem_union_right _ (hmemV4 x h)))
        (by rw [hf_eq]; simp) hnone.symm
      exact not_embeds_p5_of_list hG.not_embeds_p5
        [u_d₂, u_d₁, fU 2, v_b, w₂, y, w₁, u_a, fV 2, v_d₁, v_d₂] rfl (nodup_perm_eleven_a hM_nd)
        (by rw [triple_perm_210]; exact heUb) (by rw [triple_perm_021]; exact h2) (hf_eq ▸ hfG)
        (by rw [triple_perm_120]; exact h1) heVb
    · obtain ⟨y, z, hyz, hyw₂, hzw₂, hyf, hzf, hf_eq⟩ := edge_pair_of_mem hfG hw₂f
      have hmemV4' : ∀ a ∈ ([v_d₂, v_d₁, fV 2, v_b] : List V), a ∈ V_set := fun _ ha ↦
        mem_five_rev hV_eq (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> simp)
      have hmemU3 : ∀ b ∈ ([u_a, u_a', fU 2] : List V), b ∈ U_set := fun _ hb ↦
        mem_of_five_list hU_eq (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> simp)
      have hM_nd := nodup_append_of_mem_disjoint (nodup_append_of_mem_disjoint
        ((List.nodup_reverse.mpr hndV).sublist (by simp)) (hndU.sublist (by simp))
        hmemV4' hmemU3 hdisj.symm)
        (nodup4_mk hw₁₂ (fun h ↦ hw₁f (h ▸ hyf)) (fun h ↦ hw₁f (h ▸ hzf)) hyw₂.symm hzw₂.symm hyz)
        (S := S) (T := {w₁, w₂, y, z}) (fun x hx ↦ (List.mem_append.mp hx).elim
          (fun h ↦ mem_union_right _ (hmemV4' x h)) (fun h ↦ mem_union_left _ (hmemU3 x h)))
        (by simp) (disjoint_right.mpr fun _ hq ↦ by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact hw₁
          · exact hw₂
          · exact disjoint_left.mp hnone hyf
          · exact disjoint_left.mp hnone hzf)
      exact not_embeds_p5_of_list hG.not_embeds_p5
        [v_d₂, v_d₁, fV 2, w₁, u_a, u_a', fU 2, v_b, w₂, y, z] rfl (nodup_perm_eleven_b hM_nd)
        (by rw [triple_perm_210]; exact heVb) h1 heUa (by rw [triple_perm_021]; exact h2)
        (hf_eq ▸ hfG)
  exact mem_incEdgesAt_two_of_empty_one (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) hfG hfS
    (fun h ↦ hw₂ (h hw₂f))

private lemma p2_p2_degree_eq_two_of_incEdges_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) {w : V}
    (hwS : w ∉ univ.image fU ∪ univ.image fV)
    (hsub : G.incEdges w ⊆ incEdgesAt G (univ.image fU ∪ univ.image fV) 2) :
    G.degree w = 2 ∧ ({fU 2, fV 2, w} : Finset V) ∉ G.edges ∧
      (∃ u_a ∈ (univ.image fU).erase (fU 2), ({fV 2, w, u_a} : Finset V) ∈ G.edges) ∧
      (∃ v_b ∈ (univ.image fV).erase (fV 2), ({fU 2, w, v_b} : Finset V) ∈ G.edges) := by
  have hwu : w ≠ fU 2 := fun h ↦ hwS (mem_union_left _ (h ▸ mem_image_of_mem fU (mem_univ 2)))
  have hwv : w ≠ fV 2 := fun h ↦ hwS (mem_union_right _ (h ▸ mem_image_of_mem fV (mem_univ 2)))
  let Eu := (G.incEdges w).filter fun e ↦ fU 2 ∈ e
  let Ev := (G.incEdges w).filter fun e ↦ fV 2 ∈ e
  have hEu_le : #Eu ≤ 1 := card_filter_mem_le_one hG.isLinear
    (fun _ h ↦ (mem_incEdges_iff.mp h).1) (fun _ h ↦ (mem_incEdges_iff.mp h).2) hwu
  have hEv_le : #Ev ≤ 1 := card_filter_mem_le_one hG.isLinear
    (fun _ h ↦ (mem_incEdges_iff.mp h).1) (fun _ h ↦ (mem_incEdges_iff.mp h).2) hwv
  have hcov : G.incEdges w ⊆ Eu ∪ Ev := fun _ he ↦
    (p2_p2_incEdgesAt_two_mem_center hG hfU hfV hdisj (hsub he)).elim
      (fun hu ↦ by simp [Eu, he, hu]) (fun hv ↦ by simp [Ev, he, hv])
  have hdeg2 := hG.two_le_degree w
  have hdeg_eq : G.degree w = 2 := by
    rw [degree_def] at hdeg2 ⊢; have := (card_le_card hcov).trans (card_union_le Eu Ev); omega
  have hdisj_uv : Disjoint Eu Ev := by
    by_contra hnd; obtain ⟨e, heu, hev⟩ := not_disjoint_iff.mp hnd
    have hcard := card_union_add_card_inter Eu Ev
    have hpos : 0 < #(Eu ∩ Ev) := card_pos.mpr ⟨e, mem_inter.mpr ⟨heu, hev⟩⟩
    have hle := card_le_card hcov; rw [← degree_def, hdeg_eq] at hle; omega
  have hle_uv := (card_le_card hcov).trans_eq (card_union_of_disjoint hdisj_uv)
  rw [← degree_def, hdeg_eq] at hle_uv
  obtain ⟨eu, heu_eq⟩ := card_eq_one.mp (by omega : #Eu = 1)
  obtain ⟨ev, hev_eq⟩ := card_eq_one.mp (by omega : #Ev = 1)
  have heu := mem_filter.mp (heu_eq ▸ mem_singleton_self eu)
  have hev := mem_filter.mp (hev_eq ▸ mem_singleton_self ev)
  exact ⟨hdeg_eq, fun h ↦ by
      have hm : ({fU 2, fV 2, w} : Finset V) ∈ G.incEdges w := mem_incEdges_iff.mpr ⟨h, by simp⟩
      exact disjoint_left.mp hdisj_uv (mem_filter.mpr ⟨hm, by simp⟩) (mem_filter.mpr ⟨hm, by simp⟩),
    p2_p2_extract_center_edge hG.isLinear hfV (by rwa [Finset.union_comm])
      (by rw [Finset.union_comm]; exact hsub hev.1) (mem_incEdges_iff.mp hev.1).2 hev.2
      fun h ↦ disjoint_right.mp hdisj_uv (hev_eq ▸ mem_singleton_self ev)
        (mem_filter.mpr ⟨hev.1, h⟩),
    p2_p2_extract_center_edge hG.isLinear hfU hwS (hsub heu.1) (mem_incEdges_iff.mp heu.1).2 heu.2
      fun h ↦ disjoint_left.mp hdisj_uv (heu_eq ▸ mem_singleton_self eu)
        (mem_filter.mpr ⟨heu.1, h⟩)⟩

private lemma p2_p2_W_bounds_of_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ u_a v_b : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : w₁ ∉ univ.image fU ∪ univ.image fV) (hw₂ : w₂ ∉ univ.image fU ∪ univ.image fV)
    (hu_a : u_a ∈ (univ.image fU).erase (fU 2)) (hv_b : v_b ∈ (univ.image fV).erase (fV 2))
    (h1 : ({fV 2, w₁, u_a} : Finset V) ∈ G.edges)
    (h2 : ({fU 2, w₂, v_b} : Finset V) ∈ G.edges) :
    #(p2W G fU fV) ≤ 4 ∧
      #(incEdgesAt G (univ.image fU ∪ univ.image fV) 2) ≤ 2 * #(p2W G fU fV) + 1 ∧
      ∀ w ∈ p2W G fU fV, G.incEdges w ⊆ incEdgesAt G (univ.image fU ∪ univ.image fV) 2 := by
  let U_set := univ.image fU; let V_set := univ.image fV; let S := U_set ∪ V_set
  let W := p2W G fU fV
  have hW_sub : ∀ w ∈ W, G.incEdges w ⊆ incEdgesAt G S 2 := fun w hw ↦ by
    by_cases hw2 : w = w₂
    · exact hw2 ▸ p2_p2_cross_incEdges_sub hG hfU hfV hdisj hw₁₂ hw₁ hw₂ hu_a hv_b h1 h2
    · by_cases hw1 : w = w₁
      · rw [hw1]; change G.incEdges w₁ ⊆ incEdgesAt G (U_set ∪ V_set) 2; rw [Finset.union_comm]
        exact p2_p2_cross_incEdges_sub hG hfV hfU hdisj.symm hw₁₂.symm
          (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) hv_b hu_a h2 h1
      · have hwS := (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw).1
        rcases (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw).2 with
          ⟨u_c, hu_c, hwc⟩ | ⟨v_d, hv_d, hwd⟩
        · change G.incEdges w ⊆ incEdgesAt G (U_set ∪ V_set) 2; rw [Finset.union_comm]
          exact p2_p2_cross_incEdges_sub hG hfV hfU hdisj.symm (Ne.symm hw2)
            (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) hv_b hu_c h2 hwc
        · exact p2_p2_cross_incEdges_sub hG hfU hfV hdisj (Ne.symm hw1) hw₁ hwS hu_a hv_d h1 hwd
  have hW_deg : ∀ w ∈ W, G.degree w = 2 ∧
      ∃ v_c ∈ V_set.erase (fV 2), ({fU 2, v_c, w} : Finset V) ∈ G.edges := fun w hw ↦
    let h := p2_p2_degree_eq_two_of_incEdges_sub hG hfU hfV hdisj
      (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw).1 (hW_sub w hw)
    ⟨h.1, let ⟨v_c, hv_c, hvc⟩ := h.2.2.2; ⟨v_c, hv_c, by rwa [triple_perm_021]⟩⟩
  have hV4 : #(V_set.erase (fV 2)) = 4 := by
    rw [card_erase_of_mem (mem_image_of_mem fV (mem_univ 2)),
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ, Fintype.card_fin]
  have hW_le : #W ≤ 4 := (card_le_of_exists_pair_edge hG.isLinear
    (fun _ ht ↦ disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ 2)) _
      (mem_of_mem_erase ht))
    (disjoint_left.mpr fun _ hw ht ↦
      (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw).1 (mem_union_right _ (mem_of_mem_erase ht)))
    (fun h ↦ (p2_p2_mem_p2W_cases hG hfU hfV hdisj h).1
      (mem_union_left _ (mem_image_of_mem fU (mem_univ 2))))
    ⟨fV 0, mem_erase.mpr ⟨(isEmbed_iff.mp hfV).1.ne (by decide), mem_image_of_mem fV (mem_univ 0)⟩⟩
    fun w hw ↦ (hW_deg w hw).2).trans_eq hV4
  have hE2_le : #(incEdgesAt G S 2) ≤ 2 * #W + 1 := by
    let E_uv := (incEdgesAt G S 2).filter fun e ↦ fU 2 ∈ e ∧ fV 2 ∈ e
    let E_rem := (incEdgesAt G S 2).filter fun e ↦ ¬ (fU 2 ∈ e ∧ fV 2 ∈ e)
    have hcov : incEdgesAt G S 2 ⊆ E_uv ∪ E_rem := fun e he ↦ by
      by_cases hu : fU 2 ∈ e <;> by_cases hv : fV 2 ∈ e <;> simp [E_uv, E_rem, he, hu, hv]
    have hE_uv_le : #E_uv ≤ 1 := card_pair_filter_le_one hG.isLinear
      (fun _ h ↦ (mem_incEdgesAt_iff.mp h).1) (disjoint_iff_ne.mp hdisj _
        (mem_image_of_mem fU (mem_univ 2)) _ (mem_image_of_mem fV (mem_univ 2)))
    have hrem_sub : E_rem ⊆ W.biUnion G.incEdges := fun e he ↦ by
      rcases mem_filter.mp he with ⟨he2, hnot⟩
      obtain ⟨q, _, hqe, hqS⟩ := sdiff_eq_singleton_of_incEdgesAt_two he2
      exact mem_biUnion.mpr ⟨q, mem_p2W_iff.mpr ⟨hqS, e, he2, hqe, hnot⟩,
        mem_incEdges_iff.mpr ⟨(mem_incEdgesAt_iff.mp he2).1, hqe⟩⟩
    have hrem_le : #E_rem ≤ 2 * #W := calc #E_rem
      _ ≤ #(W.biUnion G.incEdges) := card_le_card hrem_sub
      _ ≤ ∑ w ∈ W, #(G.incEdges w) := card_biUnion_le
      _ = ∑ _w ∈ W, 2 := sum_congr rfl fun w hw ↦ by rw [← degree_def, (hW_deg w hw).1]
      _ = 2 * #W := by rw [sum_const, smul_eq_mul, mul_comm]
    have hle := (card_le_card hcov).trans (card_union_le E_uv E_rem); omega
  exact ⟨hW_le, hE2_le, hW_sub⟩

private lemma p2_p2_induce_center_notMem {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fA fB : Fin 5 → V}
    (hd : Disjoint (univ.image fA) (univ.image fB)) {wA x_a x_rem x_d₁ x_d₂ y_b y_rem y_d₁ y_d₂ : V}
    (hwA : wA ∉ univ.image fA ∪ univ.image fB) (hBridge : ({fA 2, wA, y_b} : Finset V) ∈ G.edges)
    (hA_eq : univ.image fA = {x_a, x_rem, fA 2, x_d₁, x_d₂})
    (hndA : ([x_a, x_rem, fA 2, x_d₁, x_d₂] : List V).Nodup)
    (heAa : ({x_a, x_rem, fA 2} : Finset V) ∈ G.edges)
    (heAb : ({fA 2, x_d₁, x_d₂} : Finset V) ∈ G.edges)
    (hB_eq : univ.image fB = {y_b, y_rem, fB 2, y_d₁, y_d₂})
    (heBb : ({fB 2, y_d₁, y_d₂} : Finset V) ∈ G.edges) {f : Finset V} (hfG : f ∈ G.edges)
    (hf_sub : f ⊆ univ.image fA ∪ univ.image fB)
    (hf_neA : f ≠ ({fA 2, x_d₁, x_d₂} : Finset V)) (hf_neB : f ≠ ({fB 2, y_d₁, y_d₂} : Finset V))
    (hx_r : x_rem ∉ f) (hy_r : y_rem ∉ f) : fA 2 ∉ f := fun hcA ↦ by
  have hndA2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hndA).2).2).1
  have hxd1 : x_d₁ ∉ f := linear_notMem_of_mem_ne hlin hfG heAb hf_neA
    (fun h ↦ hndA2 (by simp [h])) hcA (by simp) (by simp)
  have hxd2 : x_d₂ ∉ f := linear_notMem_of_mem_ne hlin hfG heAb hf_neA
    (fun h ↦ hndA2 (by simp [h])) hcA (by simp) (by simp)
  have hxa : x_a ∉ f := linear_notMem_of_mem_ne hlin hfG heAa (fun h ↦ hx_r (h ▸ by simp))
    (fun h ↦ (List.nodup_cons.mp hndA).1 (by simp [h.symm])) hcA (by simp) (by simp)
  have hyb : y_b ∉ f := linear_notMem_of_mem_ne hlin hfG hBridge
    (fun h ↦ hwA (hf_sub (h ▸ by simp)))
    (disjoint_iff_ne.mp hd (fA 2) (hA_eq ▸ by simp) y_b (hB_eq ▸ by simp)) hcA (by simp) (by simp)
  have hsub_B : f.erase (fA 2) ⊆ ({fB 2, y_d₁, y_d₂} : Finset V) := fun z hz ↦ by
    have hzm := mem_of_mem_erase hz; have hzS := hf_sub hzm
    rw [mem_union, hA_eq, hB_eq] at hzS; simp only [mem_insert, mem_singleton] at hzS
    rcases hzS with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · exact absurd hzm hxa
    · exact absurd hzm hx_r
    · exact absurd rfl (ne_of_mem_erase hz)
    · exact absurd hzm hxd1
    · exact absurd hzm hxd2
    · exact absurd hzm hyb
    · exact absurd hzm hy_r
    · simp
    · simp
    · simp
  obtain ⟨p, q, hpq, hpq_eq⟩ :=
    card_eq_two.mp (by rw [card_erase_of_mem hcA, G.edge_card f hfG] : #(f.erase (fA 2)) = 2)
  exact hf_neB (hlin.eq_of_pair_subset hfG heBb hpq
    (mem_of_mem_erase (hpq_eq ▸ mem_insert_self p {q}))
    (mem_of_mem_erase (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self q)))
    (hsub_B (hpq_eq ▸ mem_insert_self p {q}))
    (hsub_B (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self q))))

private lemma p2_p2_induce_le_ten_of_cross {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ u_a u_rem u_d₁ u_d₂ v_b v_rem v_d₁ v_d₂ : V}
    (hw₁ : w₁ ∉ univ.image fU ∪ univ.image fV) (hw₂ : w₂ ∉ univ.image fU ∪ univ.image fV)
    (hU_eq : univ.image fU = {u_a, u_rem, fU 2, u_d₁, u_d₂})
    (hndU : ([u_a, u_rem, fU 2, u_d₁, u_d₂] : List V).Nodup)
    (heUa : ({u_a, u_rem, fU 2} : Finset V) ∈ G.edges)
    (heUb : ({fU 2, u_d₁, u_d₂} : Finset V) ∈ G.edges)
    (hV_eq : univ.image fV = {v_b, v_rem, fV 2, v_d₁, v_d₂})
    (hndV : ([v_b, v_rem, fV 2, v_d₁, v_d₂] : List V).Nodup)
    (heVa : ({v_b, v_rem, fV 2} : Finset V) ∈ G.edges)
    (heVb : ({fV 2, v_d₁, v_d₂} : Finset V) ∈ G.edges)
    (h1 : ({fV 2, w₁, u_a} : Finset V) ∈ G.edges)
    (h2 : ({fU 2, w₂, v_b} : Finset V) ∈ G.edges)
    (hdeg_u_rem : G.degree u_rem = 2) (hdeg_v_rem : G.degree v_rem = 2) :
    #(G.induce (univ.image fU ∪ univ.image fV)).edges ≤ 10 := by
  let S := univ.image fU ∪ univ.image fV
  let eUb := ({fU 2, u_d₁, u_d₂} : Finset V); let eVb := ({fV 2, v_d₁, v_d₂} : Finset V)
  let F := ((G.induce S).edges \ {eUb, eVb}).filter fun f ↦ u_rem ∉ f ∧ v_rem ∉ f
  have hS_cov : (G.induce S).edges ⊆ {eUb, eVb} ∪ G.incEdges u_rem ∪ G.incEdges v_rem ∪ F :=
    fun f hf ↦ by
      have hfG := (mem_induce_edges_iff.mp hf).1
      by_cases hbase : f ∈ ({eUb, eVb} : Finset (Finset V))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hbase))
      · by_cases hu_r : u_rem ∈ f
        · exact mem_union_left _
            (mem_union_left _ (mem_union_right _ (mem_incEdges_iff.mpr ⟨hfG, hu_r⟩)))
        · by_cases hv_r : v_rem ∈ f
          · exact mem_union_left _ (mem_union_right _ (mem_incEdges_iff.mpr ⟨hfG, hv_r⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hf, hbase⟩, hu_r, hv_r⟩)
  let B : Finset V := {u_d₁, u_d₂, u_a, v_d₁, v_d₂, v_b}
  have hF_prop : ∀ f ∈ F, f ∈ G.edges ∧ f ⊆ B ∧ (u_a ∈ f ∨ v_b ∈ f) := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hf_sd, hu_r, hv_r⟩
    rcases mem_sdiff.mp hf_sd with ⟨hfS, hf_base⟩
    rcases mem_induce_edges_iff.mp hfS with ⟨hfG, hf_sub⟩
    have hf_neU : f ≠ eUb := fun h ↦ hf_base (by simp [h])
    have hf_neV : f ≠ eVb := fun h ↦ hf_base (by simp [h])
    have hu0_not := p2_p2_induce_center_notMem hlin hdisj hw₂ h2 hU_eq hndU heUa heUb hV_eq
      heVb hfG hf_sub hf_neU hf_neV hu_r hv_r
    have hv0_not := p2_p2_induce_center_notMem hlin hdisj.symm (by rwa [Finset.union_comm]) h1
      hV_eq hndV heVa heVb hU_eq heUb hfG (by rwa [Finset.union_comm]) hf_neV hf_neU hv_r hu_r
    have hfB : f ⊆ B := fun z hz ↦ by
      have hzS := hf_sub hz; rw [mem_union, hU_eq, hV_eq] at hzS
      simp only [mem_insert, mem_singleton] at hzS
      rcases hzS with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;> first
        | exact absurd hz hu_r | exact absurd hz hv_r | exact absurd hz hu0_not
        | exact absurd hz hv0_not | simp [B]
    have huv_mem : u_a ∈ f ∨ v_b ∈ f := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hua_n, hvb_n⟩
      have h1' := card_inter_pair_le_one (f := f) fun ⟨h1f, h2f⟩ ↦ hf_neU <|
        hlin.eq_of_pair_subset hfG heUb (nodup5_last2 hndU) h1f h2f
          (by simp [eUb]) (by simp [eUb])
      have h2' := card_inter_pair_le_one (f := f) fun ⟨h1f, h2f⟩ ↦ hf_neV <|
        hlin.eq_of_pair_subset hfG heVb (nodup5_last2 hndV) h1f h2f
          (by simp [eVb]) (by simp [eVb])
      have hsub' : f ⊆ (f ∩ {u_d₁, u_d₂}) ∪ (f ∩ {v_d₁, v_d₂}) := fun z hz ↦ by
        have hzB := hfB hz; simp only [B, mem_insert, mem_singleton] at hzB
        rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hz]
        · simp [hz]
        · exact absurd hz hua_n
        · simp [hz]
        · simp [hz]
        · exact absurd hz hvb_n
      have hc_le : #f ≤ 2 := (card_le_card hsub').trans ((card_union_le _ _).trans (by omega))
      rw [G.edge_card f hfG] at hc_le; omega
    exact ⟨hfG, hfB, huv_mem⟩
  have hF_side : ∀ {c : V}, c ∈ B → #(F.filter (c ∈ ·)) ≤ 2 := fun {c} hcB ↦ by
    have h2' := two_mul_card_edges_mem_le hlin
      (fun f hf ↦ (hF_prop f (mem_filter.mp hf).1).1) (fun _ hf ↦ (mem_filter.mp hf).2)
      (B := B.erase c) fun f hf ↦ erase_subset_erase c (hF_prop f (mem_filter.mp hf).1).2.1
    have hB6 : #B ≤ 6 := (card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_insert_le _ _).trans <|
      Nat.succ_le_succ <| (card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (card_insert_le _ _).trans (by simp)
    have hB5 : #(B.erase c) ≤ 5 := by rw [card_erase_of_mem hcB]; omega
    omega
  have hF_le : #F ≤ 4 := by
    have hcovF : F ⊆ (F.filter (u_a ∈ ·)) ∪ (F.filter (v_b ∈ ·)) := fun f hf ↦
      (hF_prop f hf).2.2.elim (fun hu ↦ by simp [hf, hu]) (fun hv ↦ by simp [hf, hv])
    have hFu := hF_side (by simp [B] : u_a ∈ B); have hFv := hF_side (by simp [B] : v_b ∈ B)
    exact (card_le_card hcovF).trans ((card_union_le _ _).trans (by omega))
  have h2' : #({eUb, eVb} : Finset (Finset V)) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hru : #(G.incEdges u_rem) = 2 := by rw [← degree_def, hdeg_u_rem]
  have hrv : #(G.incEdges v_rem) = 2 := by rw [← degree_def, hdeg_v_rem]
  have c1 := (card_le_card hS_cov).trans (card_union_le _ F)
  have c2 := card_union_le ({eUb, eVb} ∪ G.incEdges u_rem) (G.incEdges v_rem)
  have c3 := card_union_le ({eUb, eVb} : Finset (Finset V)) (G.incEdges u_rem)
  change #(G.induce (univ.image fU ∪ univ.image fV)).edges ≤ _; dsimp only [S] at c1; omega

private lemma p2_p2_deg_rem_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ u_a u_rem u_d₁ u_d₂ v_b v_rem v_d₁ v_d₂ : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : w₁ ∉ univ.image fU ∪ univ.image fV) (hw₂ : w₂ ∉ univ.image fU ∪ univ.image fV)
    (hu_a : u_a ∈ (univ.image fU).erase (fU 2)) (hv_b : v_b ∈ (univ.image fV).erase (fV 2))
    (hU_eq : univ.image fU = {u_a, u_rem, fU 2, u_d₁, u_d₂})
    (hndU : ([u_a, u_rem, fU 2, u_d₁, u_d₂] : List V).Nodup)
    (heUa : ({u_a, u_rem, fU 2} : Finset V) ∈ G.edges)
    (heUb : ({fU 2, u_d₁, u_d₂} : Finset V) ∈ G.edges)
    (hV_eq : univ.image fV = {v_b, v_rem, fV 2, v_d₁, v_d₂})
    (hndV : ([v_b, v_rem, fV 2, v_d₁, v_d₂] : List V).Nodup)
    (heVa : ({v_b, v_rem, fV 2} : Finset V) ∈ G.edges)
    (heVb : ({fV 2, v_d₁, v_d₂} : Finset V) ∈ G.edges)
    (h1 : ({fV 2, w₁, u_a} : Finset V) ∈ G.edges)
    (h2 : ({fU 2, w₂, v_b} : Finset V) ∈ G.edges) :
    G.degree u_rem = 2 ∧ G.degree v_rem = 2 := by
  let U_set := univ.image fU; let V_set := univ.image fV
  have hu_aU : u_a ∈ U_set := mem_of_mem_erase hu_a
  have hv_bV : v_b ∈ V_set := mem_of_mem_erase hv_b
  have hU3 : ∀ x ∈ ([u_d₂, u_d₁, fU 2] : List V), x ∈ U_set ∧ x ≠ u_a ∧ x ≠ u_rem :=
    fun _ hx ↦ ⟨mem_five_last3 hU_eq hx, nodup5_disj3 hndU hx⟩
  have hV3 : ∀ y ∈ ([v_d₂, v_d₁, fV 2] : List V), y ∈ V_set ∧ y ≠ v_b ∧ y ≠ v_rem :=
    fun _ hy ↦ ⟨mem_five_last3 hV_eq hy, nodup5_disj3 hndV hy⟩
  have hLU_nd : ([u_d₂, u_d₁, fU 2, w₂, v_b] : List V).Nodup := nodup_append_of_mem_disjoint
    ((List.nodup_reverse.mpr hndU).sublist (by simp))
    (nodup2_mk fun (h : w₂ = v_b) ↦ hw₂ (mem_union_right _ (h ▸ hv_bV)))
    (S := U_set) (T := {w₂, v_b}) (fun _ hx ↦ (hU3 _ hx).1) (by simp)
    (disjoint_right.mpr fun _ hy ↦ by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact fun h ↦ hw₂ (mem_union_left _ h)
      · exact disjoint_right.mp hdisj hv_bV)
  have hLV_nd : ([v_d₂, v_d₁, fV 2, w₁, u_a] : List V).Nodup := nodup_append_of_mem_disjoint
    ((List.nodup_reverse.mpr hndV).sublist (by simp))
    (nodup2_mk fun (h : w₁ = u_a) ↦ hw₁ (mem_union_left _ (h ▸ hu_aU)))
    (S := V_set) (T := {w₁, u_a}) (fun _ hy ↦ (hV3 _ hy).1) (by simp)
    (disjoint_right.mpr fun _ hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h ↦ hw₁ (mem_union_right _ h)
      · exact disjoint_left.mp hdisj hu_aU)
  let fU' := vec5 u_d₂ u_d₁ (fU 2) w₂ v_b; let fV' := vec5 v_d₂ v_d₁ (fV 2) w₁ u_a
  have hfU' := isEmbed_p2_vec5 hLU_nd (by rw [triple_perm_210]; exact heUb) h2
  have hfV' := isEmbed_p2_vec5 hLV_nd (by rw [triple_perm_210]; exact heVb) h1
  have hsubU : ∀ z ∈ univ.image fU', (z ∈ U_set ∧ z ≠ u_a ∧ z ≠ u_rem) ∨ z = w₂ ∨ z = v_b := by
    rw [image_vec5]; intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hU3 _ (by simp))
    · exact Or.inl (hU3 _ (by simp))
    · exact Or.inl (hU3 _ (by simp))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hsubV : ∀ z ∈ univ.image fV', (z ∈ V_set ∧ z ≠ v_b ∧ z ≠ v_rem) ∨ z = w₁ ∨ z = u_a := by
    rw [image_vec5]; intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hV3 _ (by simp))
    · exact Or.inl (hV3 _ (by simp))
    · exact Or.inl (hV3 _ (by simp))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hdisj' : Disjoint (univ.image fU') (univ.image fV') := disjoint_left.mpr fun _ hU hV ↦ by
    rcases hsubU _ hU with ⟨hzU, hza, _⟩ | rfl | rfl <;>
      rcases hsubV _ hV with ⟨hzV, hzb, _⟩ | rfl | rfl
    · exact disjoint_left.mp hdisj hzU hzV
    · exact hw₁ (mem_union_left _ hzU)
    · exact hza rfl
    · exact hw₂ (mem_union_right _ hzV)
    · exact hw₁₂ rfl
    · exact hw₂ (mem_union_left _ hu_aU)
    · exact hzb rfl
    · exact hw₁ (mem_union_right _ hv_bV)
    · exact disjoint_left.mp hdisj hu_aU hv_bV
  have hu_rem_not : u_rem ∉ univ.image fU' ∪ univ.image fV' := fun h ↦ by
    have hu_rU : u_rem ∈ U_set := by dsimp only [U_set]; rw [hU_eq]; simp
    rcases mem_union.mp h with hU | hV
    · rcases hsubU _ hU with ⟨_, _, hne⟩ | rfl | rfl
      · exact hne rfl
      · exact hw₂ (mem_union_left _ hu_rU)
      · exact disjoint_left.mp hdisj hu_rU hv_bV
    · rcases hsubV _ hV with ⟨huV, _, _⟩ | rfl | rfl
      · exact disjoint_left.mp hdisj hu_rU huV
      · exact hw₁ (mem_union_left _ hu_rU)
      · exact (List.nodup_cons.mp hndU).1 (by simp)
  have hv_rem_not : v_rem ∉ univ.image fU' ∪ univ.image fV' := fun h ↦ by
    have hv_rV : v_rem ∈ V_set := by dsimp only [V_set]; rw [hV_eq]; simp
    rcases mem_union.mp h with hU | hV
    · rcases hsubU _ hU with ⟨hvU, _, _⟩ | rfl | rfl
      · exact disjoint_left.mp hdisj hvU hv_rV
      · exact hw₂ (mem_union_right _ hv_rV)
      · exact (List.nodup_cons.mp hndV).1 (by simp)
    · rcases hsubV _ hV with ⟨_, _, hne⟩ | rfl | rfl
      · exact hne rfl
      · exact hw₁ (mem_union_right _ hv_rV)
      · exact disjoint_left.mp hdisj hu_aU hv_rV
  have huv_rem : u_rem ≠ v_rem :=
    disjoint_iff_ne.mp hdisj u_rem (hU_eq ▸ by simp) v_rem (hV_eq ▸ by simp)
  have hvb_er : v_b ∈ (univ.image fU').erase (fU' 2) := mem_erase.mpr
    ⟨disjoint_iff_ne.mp hdisj.symm _ hv_bV _ (mem_image_of_mem fU (mem_univ 2)),
      mem_image.mpr ⟨4, mem_univ _, rfl⟩⟩
  have hua_er : u_a ∈ (univ.image fV').erase (fV' 2) := mem_erase.mpr
    ⟨disjoint_iff_ne.mp hdisj _ hu_aU _ (mem_image_of_mem fV (mem_univ 2)),
      mem_image.mpr ⟨4, mem_univ _, rfl⟩⟩
  have hdeg_u := (p2_p2_degree_eq_two_of_incEdges_sub hG hfU' hfV' hdisj' hu_rem_not
    (p2_p2_cross_incEdges_sub hG hfU' hfV' hdisj' huv_rem.symm hv_rem_not hu_rem_not hvb_er hua_er
      (by dsimp [fV', vec5]; rw [triple_perm_210]; exact heVa)
      (by dsimp [fU', vec5]; rw [triple_perm_210]; exact heUa))).1
  have hv_sub := p2_p2_cross_incEdges_sub hG hfV' hfU' hdisj'.symm huv_rem
    (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) hua_er hvb_er
    (by dsimp [fU', vec5]; rw [triple_perm_210]; exact heUa)
    (by dsimp [fV', vec5]; rw [triple_perm_210]; exact heVa)
  exact ⟨hdeg_u, (p2_p2_degree_eq_two_of_incEdges_sub hG hfV' hfU' hdisj'.symm
    (by rwa [Finset.union_comm]) hv_sub).1⟩

private lemma p2_p2_no_cross_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ u_a v_b : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : w₁ ∉ univ.image fU ∪ univ.image fV) (hw₂ : w₂ ∉ univ.image fU ∪ univ.image fV)
    (hu_a : u_a ∈ (univ.image fU).erase (fU 2)) (hv_b : v_b ∈ (univ.image fV).erase (fV 2))
    (h1 : ({fV 2, w₁, u_a} : Finset V) ∈ G.edges)
    (h2 : ({fU 2, w₂, v_b} : Finset V) ∈ G.edges) : False := by
  let U_set := univ.image fU; let V_set := univ.image fV; let S := U_set ∪ V_set
  let W := p2W G fU fV
  obtain ⟨hW_le, hE2_le, hW_sub⟩ :=
    p2_p2_W_bounds_of_cross hG hfU hfV hdisj hw₁₂ hw₁ hw₂ hu_a hv_b h1 h2
  obtain ⟨u_rem, u_d₁, u_d₂, hndU, hU_eq, heUa, heUb⟩ :=
    p2_leaf_decomp hfU (mem_of_mem_erase hu_a) (ne_of_mem_erase hu_a)
  obtain ⟨v_rem, v_d₁, v_d₂, hndV, hV_eq, heVa, heVb⟩ :=
    p2_leaf_decomp hfV (mem_of_mem_erase hv_b) (ne_of_mem_erase hv_b)
  obtain ⟨hdeg_u_rem, hdeg_v_rem⟩ := p2_p2_deg_rem_eq_two hG hdisj hw₁₂ hw₁ hw₂
    hu_a hv_b hU_eq hndU heUa heUb hV_eq hndV heVa heVb h1 h2
  have hS_ind_le : #(G.induce S).edges ≤ 10 :=
    p2_p2_induce_le_ten_of_cross hG.isLinear hdisj hw₁ hw₂ hU_eq hndU heUa heUb hV_eq hndV heVa
      heVb h1 h2 hdeg_u_rem hdeg_v_rem
  have hSW_cov : incEdgesSet G (S ∪ W) ⊆ incEdgesAt G S 2 ∪ (G.induce S).edges := fun e he ↦ by
    rcases mem_incEdgesSet_iff.mp he with ⟨heG, x, hx⟩; rcases mem_inter.mp hx with ⟨hxe, hxSW⟩
    by_cases heS : (e ∩ S).Nonempty
    · by_cases hsubS : e ⊆ S
      · exact mem_union_right _ (mem_induce_edges_iff.mpr ⟨heG, hsubS⟩)
      · exact mem_union_left _ (mem_incEdgesAt_two_of_empty_one
          (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) heG heS hsubS)
    · have hxW : x ∈ W :=
        (mem_union.mp hxSW).resolve_left fun hxS ↦ heS ⟨x, mem_inter.mpr ⟨hxe, hxS⟩⟩
      exact mem_union_left _ (hW_sub x hxW (mem_incEdges_iff.mpr ⟨heG, hxe⟩))
  have hdisj_SW : Disjoint S W :=
    disjoint_left.mpr fun x hxS hxW ↦ (p2_p2_mem_p2W_cases hG hfU hfV hdisj hxW).1 hxS
  have hS_card : #S = 10 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (isEmbed_iff.mp hfU).1,
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ, Fintype.card_fin]
  have hdense := hG.mul_card_le_incEdgesSet (S ∪ W)
  have hinc_le := (card_le_card hSW_cov).trans (card_union_le (incEdgesAt G S 2) (G.induce S).edges)
  rw [card_union_of_disjoint hdisj_SW, hS_card] at hdense
  dsimp only [U_set, V_set, S, W] at hinc_le hS_ind_le hE2_le hW_le hdense; omega

private lemma p2_p2_contradict_no_center_W {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hnone : ∀ w ∈ p2W G fU fV, ¬ ∃ v_b ∈ (univ.image fV).erase (fV 2),
      ({fU 2, w, v_b} : Finset V) ∈ G.edges) : False := by
  let S := univ.image fU ∪ univ.image fV
  have hA_ne : (S \ {fV 2}).Nonempty :=
    ⟨fU 2, mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem fU (mem_univ 2)),
      mem_singleton.not.mpr (disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ 2)) _
        (mem_image_of_mem fV (mem_univ 2)))⟩⟩
  have hS10 : #S = 10 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (isEmbed_iff.mp hfU).1,
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ, Fintype.card_fin]
  have hnot_univ : insert (fV 2) (S \ {fV 2}) ≠ univ := fun h ↦ by
    have h11 := hG.eleven_le_card
    rw [insert_sdiff_self_of_mem (mem_union_right _ (mem_image_of_mem fV (mem_univ 2)))] at h
    have := congrArg Finset.card h; rw [hS10, card_univ] at this; omega
  obtain ⟨e, heG, hv2_not, heA, he_notA⟩ := twoConnected_crossing_edge hG (fV 2)
    (fun h ↦ (mem_sdiff.mp h).2 (mem_singleton_self _)) hA_ne hnot_univ
  have heS : (e ∩ S).Nonempty := let ⟨x, hx⟩ := heA
    ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_sdiff.mp (mem_inter.mp hx).2).1⟩⟩
  have hnot_subS : ¬ e ⊆ S := fun h ↦ he_notA fun _ hz ↦
    mem_sdiff.mpr ⟨h hz, fun hz2 ↦ hv2_not (mem_singleton.mp hz2 ▸ hz)⟩
  have he2 : e ∈ incEdgesAt G S 2 := mem_incEdgesAt_two_of_empty_one
    (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) heG heS hnot_subS
  have hu2 : fU 2 ∈ e :=
    (p2_p2_incEdgesAt_two_mem_center hG hfU hfV hdisj he2).resolve_right hv2_not
  obtain ⟨w, _, hwe, hwS⟩ := sdiff_eq_singleton_of_incEdgesAt_two he2
  exact hnone w (mem_p2W_iff.mpr ⟨hwS, e, he2, hwe, fun h ↦ hv2_not h.2⟩)
    (p2_p2_extract_center_edge hG.isLinear hfU hwS he2 hwe hu2 hv2_not)

private lemma p2_p2_card_p2W_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) : #(p2W G fU fV) ≤ 1 := by
  by_contra hlt; push Not at hlt; let W := p2W G fU fV
  refine p2_p2_contradict_no_center_W hG hfU hfV hdisj fun w₂ hw₂ ⟨v_b, hv_b, h2⟩ ↦ ?_
  obtain ⟨w₁, hw₁, hw₁₂⟩ := Finset.exists_mem_ne hlt w₂
  rcases (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₁).2 with ⟨u_a, hu_a, h1⟩ | ⟨v_d, hv_d, h1'⟩
  · exact p2_p2_no_cross_pair hG hfU hfV hdisj hw₁₂ (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₁).1
      (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₂).1 hu_a hv_b h1 h2
  · by_cases hw_u : ∃ w₀ ∈ W, ∃ u_a ∈ (univ.image fU).erase (fU 2),
        ({fV 2, w₀, u_a} : Finset V) ∈ G.edges
    · rcases hw_u with ⟨w₀, hw₀, u_a, hu_a, h0⟩
      by_cases h02 : w₀ = w₂
      · exact p2_p2_no_cross_pair hG hfU hfV hdisj (h02 ▸ hw₁₂.symm)
          (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₀).1
          (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₁).1 hu_a hv_d h0 h1'
      · exact p2_p2_no_cross_pair hG hfU hfV hdisj h02
          (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₀).1
          (p2_p2_mem_p2W_cases hG hfU hfV hdisj hw₂).1 hu_a hv_b h0 h2
    · push Not at hw_u
      refine p2_p2_contradict_no_center_W hG hfV hfU hdisj.symm fun w hw ⟨u_a, hu_a, h1⟩ ↦ ?_
      rw [p2W_comm] at hw; exact hw_u w hw u_a hu_a h1

private lemma p2_p2_final_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU fV : Fin 5 → V}
    (hfU : (loosePath 3 2).IsEmbed G fU) (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w x u_a : V} (hwx : w ≠ x) (hwS : w ∉ univ.image fU ∪ univ.image fV)
    (hxS : x ∉ univ.image fU ∪ univ.image fV) (hW_sub : p2W G fU fV ⊆ {w})
    (hx_edge : ({fV 2, x, fU 2} : Finset V) ∈ G.edges)
    (hu_a : u_a ∈ (univ.image fU).erase (fU 2))
    (hw_edge : ({fV 2, w, u_a} : Finset V) ∈ G.edges) : False := by
  let U_set := univ.image fU; let V_set := univ.image fV; let S := U_set ∪ V_set
  have he2_hit : ∀ e ∈ incEdgesAt G S 2, w ∈ e ∨ x ∈ e := fun e he2 ↦ by
    obtain ⟨q, _, hqe, hqS⟩ := sdiff_eq_singleton_of_incEdgesAt_two he2
    by_cases hboth : fU 2 ∈ e ∧ fV 2 ∈ e
    · have huv0 : fV 2 ≠ fU 2 := disjoint_iff_ne.mp hdisj.symm _
        (mem_image_of_mem fV (mem_univ 2)) _ (mem_image_of_mem fU (mem_univ 2))
      exact Or.inr (hG.isLinear.eq_of_pair_subset (mem_incEdgesAt_iff.mp he2).1 hx_edge huv0
        hboth.2 hboth.1 (by simp) (by simp) ▸ by simp)
    · exact Or.inl (mem_singleton.mp (hW_sub (mem_p2W_iff.mpr ⟨hqS, e, he2, hqe, hboth⟩)) ▸ hqe)
  have hw_sub : G.incEdges w ⊆ incEdgesAt G S 2 := fun h hh ↦ by
    rcases mem_incEdges_iff.mp hh with ⟨hhG, hwh⟩
    have hhS : (h ∩ S).Nonempty := by
      by_contra hnone; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
      obtain ⟨y₁, y₂, hy₁₂, hy₁w, hy₂w, hy₁h, hy₂h, hh_eq⟩ := edge_pair_of_mem hhG hwh
      have hy_ex : ∃ y y' : V, y ≠ x ∧ y ≠ y' ∧ y ≠ w ∧ y' ≠ w ∧ y ∈ h ∧ y' ∈ h ∧
          h = {w, y', y} :=
        if h1 : y₁ = x then ⟨y₂, y₁, h1 ▸ hy₁₂.symm, hy₁₂.symm, hy₂w, hy₁w, hy₂h, hy₁h, hh_eq⟩
        else ⟨y₁, y₂, h1, hy₁₂, hy₁w, hy₂w, hy₁h, hy₂h, by rw [hh_eq, triple_perm_021]⟩
      obtain ⟨y, y', hyx, hyy', hyw, hy'w, hy_in, hy'_in, hh_eq'⟩ := hy_ex
      have hy_notS : y ∉ S := disjoint_left.mp hnone hy_in
      have hdeg_y := hG.two_le_degree y; rw [degree_def] at hdeg_y
      have hc_er := card_erase_of_mem (mem_incEdges_iff.mpr ⟨hhG, hy_in⟩)
      obtain ⟨g, hg_er⟩ := card_pos.mp (by omega : 0 < #((G.incEdges y).erase h))
      have hgh : g ≠ h := ne_of_mem_erase hg_er
      rcases mem_incEdges_iff.mp (mem_of_mem_erase hg_er) with ⟨hgG, hyg⟩
      have hgS : Disjoint g S := by
        by_contra hnd; obtain ⟨s, hsg, hsS⟩ := not_disjoint_iff.mp hnd
        have hg2 := mem_incEdgesAt_two_of_empty_one (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj)
          hgG ⟨s, mem_inter.mpr ⟨hsg, hsS⟩⟩ (fun hsub ↦ hy_notS (hsub hyg))
        rcases he2_hit g hg2 with hwg | hxg
        · exact linear_notMem_of_mem_ne hG.isLinear hgG hhG hgh hyw hyg hy_in hwh hwg
        · obtain ⟨_, hsd1, _, _⟩ := sdiff_eq_singleton_of_incEdgesAt_two hg2
          have hc2 := card_le_card (insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hxg, hxS⟩,
            singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyg, hy_notS⟩)⟩)
          rw [card_pair hyx.symm, hsd1, card_singleton] at hc2; omega
      obtain ⟨z₁, z₂, hz₁₂, hz₁y, hz₂y, hz₁g, hz₂g, hg_eq⟩ := edge_pair_of_mem hgG hyg
      have hwg : w ∉ g := linear_notMem_of_mem_ne hG.isLinear hgG hhG hgh hyw hyg hy_in hwh
      have hy'g : y' ∉ g := linear_notMem_of_mem_ne hG.isLinear hgG hhG hgh hyy' hyg hy_in hy'_in
      obtain ⟨_, _, _, hndU, hU_eq, heUa, heUb⟩ :=
        p2_leaf_decomp hfU (mem_of_mem_erase hu_a) (ne_of_mem_erase hu_a)
      have h5 := nodup5_mk hy'w.symm hyw.symm (fun h ↦ hwg (h ▸ hz₁g)) (fun h ↦ hwg (h ▸ hz₂g))
        hyy'.symm (fun h ↦ hy'g (h ▸ hz₁g)) (fun h ↦ hy'g (h ▸ hz₂g)) hz₁y.symm hz₂y.symm hz₁₂
      have hv2U : fV 2 ∉ U_set := disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 2))
      have hv2S : fV 2 ∈ S := mem_union_right _ (mem_image_of_mem fV (mem_univ 2))
      have hB_notS : ∀ q ∈ ({w, y', y, z₁, z₂} : Finset V), q ∉ S := fun q hq hqS ↦ by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
          | exact hwS hqS | exact disjoint_left.mp hnone hy'_in hqS | exact hy_notS hqS
          | exact disjoint_left.mp hgS hz₁g hqS | exact disjoint_left.mp hgS hz₂g hqS
      exact not_embeds_p5_of_bridge hG.not_embeds_p5 (List.nodup_reverse.mpr hndU) h5
        (S₁ := U_set) (S₂ := {w, y', y, z₁, z₂}) (fun _ hq ↦ mem_five_rev hU_eq hq) (by simp)
        (disjoint_right.mpr fun _ hq hU ↦ hB_notS _ hq (mem_union_left _ hU))
        hv2U (fun hv ↦ hB_notS _ hv hv2S) (by rw [triple_perm_210]; exact heUb)
        (by rw [triple_perm_210]; exact heUa)
        (by rw [triple_perm_201 (fV 2) w u_a]; exact hw_edge) (hh_eq' ▸ hhG) (hg_eq ▸ hgG)
    exact mem_incEdgesAt_two_of_empty_one (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) hhG hhS
      (fun hsub ↦ hwS (hsub hwh))
  let A : Finset V := (S \ {fV 2}) ∪ {w}
  have hv2_A : fV 2 ∉ A := fun h ↦ (mem_union.mp h).elim
    (fun h1 ↦ (mem_sdiff.mp h1).2 (mem_singleton_self _))
    (fun h2 ↦ hwS (mem_union_right _ (mem_singleton.mp h2 ▸ mem_image_of_mem fV (mem_univ 2))))
  have hnot_univ : insert (fV 2) A ≠ univ := fun h ↦ by
    have hxA : x ∈ insert (fV 2) A := h ▸ mem_univ x
    simp only [A, mem_insert, mem_union, mem_sdiff, mem_singleton] at hxA
    rcases hxA with rfl | ⟨hx1, _⟩ | rfl
    · exact hxS (mem_union_right _ (mem_image_of_mem fV (mem_univ 2)))
    · exact hxS hx1
    · exact hwx rfl
  obtain ⟨e, heG, hv2_not, heA, he_notA⟩ := twoConnected_crossing_edge hG (fV 2)
    hv2_A ⟨w, mem_union_right _ (mem_singleton_self w)⟩ hnot_univ
  have heS : (e ∩ S).Nonempty := by
    by_contra hnone; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
    obtain ⟨q, hq⟩ := heA; have hqe := (mem_inter.mp hq).1
    rcases mem_union.mp (mem_inter.mp hq).2 with hqS | hqw
    · exact disjoint_left.mp hnone hqe (mem_sdiff.mp hqS).1
    · have he2 := hw_sub (mem_incEdges_iff.mpr ⟨heG, mem_singleton.mp hqw ▸ hqe⟩)
      obtain ⟨s, hs⟩ := card_pos.mp (by rw [(mem_incEdgesAt_iff.mp he2).2]; decide : 0 < #(e ∩ S))
      exact disjoint_left.mp hnone (mem_inter.mp hs).1 (mem_inter.mp hs).2
  have hnot_subS : ¬ e ⊆ S := fun h ↦ he_notA fun _ hz ↦
    mem_union_left _ (mem_sdiff.mpr ⟨h hz, fun hz2 ↦ hv2_not (mem_singleton.mp hz2 ▸ hz)⟩)
  have he2 := mem_incEdgesAt_two_of_empty_one (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj)
    heG heS hnot_subS
  obtain ⟨q, hq_eq, hqe, hqS⟩ := sdiff_eq_singleton_of_incEdgesAt_two he2
  have hqw := mem_singleton.mp (hW_sub (mem_p2W_iff.mpr ⟨hqS, e, he2, hqe, fun h ↦ hv2_not h.2⟩))
  refine he_notA fun z hz ↦ ?_
  by_cases hzS : z ∈ S
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hzS, fun hz2 ↦ hv2_not (mem_singleton.mp hz2 ▸ hz)⟩)
  · exact mem_union_right _ (mem_singleton.mpr
      ((mem_singleton.mp (hq_eq ▸ mem_sdiff.mpr ⟨hz, hzS⟩)).trans hqw))

/-- For two copies `fU, fV : Fin 5 → V` of `P_2` (`loosePath 3 2`) in `G` with union
`S = univ.image fU ∪ univ.image fV`, the outside set `W` of vertices `w ∉ S` lying in some
`f ∈ E_2(S)` with `{fV 2, w, fU 2} ∉ G.edges`. -/
def disjointP2OutsideSet {V : Type*} [DecidableEq V]
    (G : UniformHypergraph 3 V) (fU fV : Fin 5 → V) : Finset V :=
  ((incEdgesAt G (univ.image fU ∪ univ.image fV) 2).biUnion id \
      (univ.image fU ∪ univ.image fV)).filter fun w ↦ ({fV 2, w, fU 2} : Finset V) ∉ G.edges

@[simp, grind =]
theorem mem_disjointP2OutsideSet_iff {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU fV : Fin 5 → V} {w : V} :
    w ∈ disjointP2OutsideSet G fU fV ↔ w ∉ univ.image fU ∪ univ.image fV ∧
      ({fV 2, w, fU 2} : Finset V) ∉ G.edges ∧
      ∃ f ∈ incEdgesAt G (univ.image fU ∪ univ.image fV) 2, w ∈ f := by
  simp only [disjointP2OutsideSet, mem_filter, mem_sdiff, mem_biUnion, id_eq]
  exact ⟨fun ⟨⟨⟨f, hf, hwf⟩, hwS⟩, hne⟩ ↦ ⟨hwS, hne, f, hf, hwf⟩,
    fun ⟨hwS, hne, f, hf, hwf⟩ ↦ ⟨⟨⟨f, hf, hwf⟩, hwS⟩, hne⟩⟩

/-- Membership in `disjointP2OutsideSet` expressed via the singleton difference `f \ S = {w}`. -/
theorem mem_disjointP2OutsideSet_iff_sdiff {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {fU fV : Fin 5 → V} {w : V} :
    w ∈ disjointP2OutsideSet G fU fV ↔ w ∉ univ.image fU ∪ univ.image fV ∧
      ({fV 2, w, fU 2} : Finset V) ∉ G.edges ∧
      ∃ f ∈ incEdgesAt G (univ.image fU ∪ univ.image fV) 2,
        f \ (univ.image fU ∪ univ.image fV) = {w} := by
  rw [mem_disjointP2OutsideSet_iff]
  refine and_congr_right fun hwS ↦ and_congr_right fun _ ↦
    exists_congr fun f ↦ and_congr_right fun hf2 ↦ ⟨fun hwf ↦ ?_, fun hfeq ↦ ?_⟩
  · obtain ⟨q, hq_eq, _, _⟩ := sdiff_eq_singleton_of_incEdgesAt_two hf2
    have hqw : w = q := mem_singleton.mp (by rw [← hq_eq]; exact mem_sdiff.mpr ⟨hwf, hwS⟩)
    rw [hq_eq, hqw]
  · exact (mem_sdiff.mp (hfeq ▸ mem_singleton_self w)).1

/-- For two vertex-disjoint copies `fU, fV` of `P_2` (`loosePath 3 2`) in an extremal candidate
`G`, `#(disjointP2OutsideSet G fU fV) ≤ 1`. -/
theorem IsExtremalCandidate.card_disjointP2OutsideSet_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU fV : Fin 5 → V} (hfU : (loosePath 3 2).IsEmbed G fU)
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(disjointP2OutsideSet G fU fV) ≤ 1 := by
  have hsub : disjointP2OutsideSet G fU fV ⊆ p2W G fU fV := fun w hw ↦ by
    rcases mem_disjointP2OutsideSet_iff.mp hw with ⟨hwS, hnot, f, hf2, hwf⟩
    refine mem_p2W_iff.mpr ⟨hwS, f, hf2, hwf, fun hboth ↦ hnot ?_⟩
    have huv0 : fV 2 ≠ fU 2 := disjoint_iff_ne.mp hdisj.symm _
      (mem_image_of_mem fV (mem_univ 2)) _ (mem_image_of_mem fU (mem_univ 2))
    have hwu : w ≠ fU 2 := fun h ↦ hwS (mem_union_left _ (h ▸ mem_image_of_mem fU (mem_univ 2)))
    have hwv : w ≠ fV 2 := fun h ↦ hwS (mem_union_right _ (h ▸ mem_image_of_mem fV (mem_univ 2)))
    have hfG := (mem_incEdgesAt_iff.mp hf2).1
    have hfeq : ({fV 2, w, fU 2} : Finset V) = f := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hboth.2,
        insert_subset_iff.mpr ⟨hwf, singleton_subset_iff.mpr hboth.1⟩⟩)
      (by rw [G.edge_card f hfG, card_insert_of_notMem (by simp [hwv.symm, huv0]), card_pair hwu])
    exact hfeq ▸ hfG
  exact (card_le_card hsub).trans (p2_p2_card_p2W_le_one hG hfU hfV hdisj)

/-- An extremal candidate `G` contains no two vertex-disjoint copies of `P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p2_and_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU fV : Fin 5 → V} (hfU : (loosePath 3 2).IsEmbed G fU)
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (univ.image fU) (univ.image fV) := fun hdisj ↦ by
  let U_set := univ.image fU; let V_set := univ.image fV; let S := U_set ∪ V_set
  let W := p2W G fU fV
  have hW_le : #W ≤ 1 := p2_p2_card_p2W_le_one hG hfU hfV hdisj
  let X := (univ \ S).filter fun x ↦ ({fV 2, x, fU 2} : Finset V) ∈ G.edges
  have hX_le : #X ≤ 1 := card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
    have h1 := mem_filter.mp hx₁; have h2 := mem_filter.mp hx₂
    have huv0 : fV 2 ≠ fU 2 := disjoint_iff_ne.mp hdisj.symm _ (mem_image_of_mem fV (mem_univ 2))
      _ (mem_image_of_mem fU (mem_univ 2))
    have hx₁_in : x₁ ∈ ({fV 2, x₂, fU 2} : Finset V) :=
      hG.isLinear.eq_of_pair_subset h1.2 h2.2 huv0 (by simp) (by simp) (by simp) (by simp) ▸
        by simp
    simp only [mem_insert, mem_singleton] at hx₁_in
    rcases hx₁_in with rfl | rfl | rfl
    · exact absurd (mem_union_right _ (mem_image_of_mem fV (mem_univ 2))) (mem_sdiff.mp h1.1).2
    · rfl
    · exact absurd (mem_union_left _ (mem_image_of_mem fU (mem_univ 2))) (mem_sdiff.mp h1.1).2
  let W' := W ∪ X
  have hW'_le : #W' ≤ 2 := (card_union_le W X).trans (by omega)
  have hW'_disj : Disjoint S W' := disjoint_left.mpr fun _ hzS hzW' ↦
    (mem_union.mp hzW').elim (fun hzW ↦ (mem_p2W_iff.mp hzW).1 hzS)
      (fun hzX ↦ (mem_sdiff.mp (mem_filter.mp hzX).1).2 hzS)
  have hS10 : #S = 10 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (isEmbed_iff.mp hfU).1,
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_univ, Fintype.card_fin]
  have hE2_hit : ∀ e ∈ incEdgesAt G S 2, (e ∩ W').Nonempty := fun e he2 ↦ by
    obtain ⟨q, _, hqe, hqS⟩ := sdiff_eq_singleton_of_incEdgesAt_two he2
    refine ⟨q, mem_inter.mpr ⟨hqe, ?_⟩⟩
    by_cases hboth : fU 2 ∈ e ∧ fV 2 ∈ e
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ q, hqS⟩, ?_⟩)
      have hqv : q ≠ fV 2 :=
        fun h ↦ hqS (mem_union_right _ (h ▸ mem_image_of_mem fV (mem_univ 2)))
      have hqu : q ≠ fU 2 :=
        fun h ↦ hqS (mem_union_left _ (h ▸ mem_image_of_mem fU (mem_univ 2)))
      have huv0 : fV 2 ≠ fU 2 := disjoint_iff_ne.mp hdisj.symm _
        (mem_image_of_mem fV (mem_univ 2)) _ (mem_image_of_mem fU (mem_univ 2))
      have heG := (mem_incEdgesAt_iff.mp he2).1
      exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hboth.2, insert_subset_iff.mpr
        ⟨hqe, singleton_subset_iff.mpr hboth.1⟩⟩) (by rw [G.edge_card e heG,
          card_insert_of_notMem (by simp [hqv.symm, huv0]), card_pair hqu])).symm ▸ heG
    · exact mem_union_left _ (mem_p2W_iff.mpr ⟨hqS, e, he2, hqe, hboth⟩)
  have hE2_le : #(incEdgesAt G S 2) ≤ 2 * #W' := by
    have hcov : incEdgesAt G S 2 ⊆ W'.biUnion fun z ↦ (incEdgesAt G S 2).filter (z ∈ ·) :=
      fun e he2 ↦ let ⟨z, hz⟩ := hE2_hit e he2
      mem_biUnion.mpr ⟨z, (mem_inter.mp hz).2, mem_filter.mpr ⟨he2, (mem_inter.mp hz).1⟩⟩
    have hdeg_z : ∀ z ∈ W', #((incEdgesAt G S 2).filter (z ∈ ·)) ≤ 2 := fun z hz ↦ by
      have hzS : z ∉ S := disjoint_right.mp hW'_disj hz
      have hzu : z ≠ fU 2 :=
        fun h ↦ hzS (mem_union_left _ (h ▸ mem_image_of_mem fU (mem_univ 2)))
      have hzv : z ≠ fV 2 :=
        fun h ↦ hzS (mem_union_right _ (h ▸ mem_image_of_mem fV (mem_univ 2)))
      have hEu_le := card_filter_mem_le_one hG.isLinear (E := (incEdgesAt G S 2).filter (z ∈ ·))
        (fun _ h ↦ (mem_incEdgesAt_iff.mp (mem_filter.mp h).1).1) (fun _ h ↦ (mem_filter.mp h).2)
        hzu
      have hEv_le := card_filter_mem_le_one hG.isLinear (E := (incEdgesAt G S 2).filter (z ∈ ·))
        (fun _ h ↦ (mem_incEdgesAt_iff.mp (mem_filter.mp h).1).1) (fun _ h ↦ (mem_filter.mp h).2)
        hzv
      have hcov_z : (incEdgesAt G S 2).filter (z ∈ ·) ⊆
          ((incEdgesAt G S 2).filter (z ∈ ·)).filter (fU 2 ∈ ·) ∪
          ((incEdgesAt G S 2).filter (z ∈ ·)).filter (fV 2 ∈ ·) := fun _ he ↦
        (p2_p2_incEdgesAt_two_mem_center hG hfU hfV hdisj (mem_filter.mp he).1).elim
          (fun hu ↦ by simp [he, hu]) (fun hv ↦ by simp [he, hv])
      have hle := (card_le_card hcov_z).trans (card_union_le _ _); omega
    calc #(incEdgesAt G S 2)
      _ ≤ #(W'.biUnion fun z ↦ (incEdgesAt G S 2).filter (z ∈ ·)) := card_le_card hcov
      _ ≤ ∑ z ∈ W', #((incEdgesAt G S 2).filter (z ∈ ·)) := card_biUnion_le
      _ ≤ ∑ _z ∈ W', 2 := sum_le_sum hdeg_z
      _ = 2 * #W' := by rw [sum_const, smul_eq_mul, mul_comm]
  have hS_ind_le : #(G.induce S).edges ≤ 12 := p2_p2_card_induce_le_twelve hG.isLinear hfU hfV hdisj
  by_cases huniv : S ∪ W' = univ
  · have hV_card : Fintype.card V = 10 + #W' := by
      have h := congrArg Finset.card huniv
      rw [card_union_of_disjoint hW'_disj, hS10, card_univ] at h; exact h.symm
    have hE_cov : G.edges ⊆ incEdgesAt G S 2 ∪ (G.induce S).edges := fun e heG ↦ by
      have hle_W' : #(e ∩ W') ≤ 2 := (card_le_card inter_subset_right).trans hW'_le
      have hsum : #(e ∩ S) + #(e ∩ W') = 3 := by
        rw [← card_union_of_disjoint (hW'_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, inter_eq_left.mpr (huniv ▸ subset_univ e), G.edge_card e heG]
      by_cases hsubS : e ⊆ S
      · exact mem_union_right _ (mem_induce_edges_iff.mpr ⟨heG, hsubS⟩)
      · exact mem_union_left _ (mem_incEdgesAt_two_of_empty_one
          (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) heG (card_pos.mp (by omega)) hsubS)
    have hG_le := (card_le_card hE_cov).trans (card_union_le (incEdgesAt G S 2) (G.induce S).edges)
    have hdense := hG.dense; rw [hV_card] at hdense; omega
  · have hW'_ge : 2 ≤ #W' := by
      by_contra hlt; push Not at hlt
      rcases (by omega : #W' = 0 ∨ #W' = 1) with h0 | h1
      · have hE2_0 : incEdgesAt G S 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun e he2 ↦ by
          obtain ⟨z, hz⟩ := hE2_hit e he2; rw [card_eq_zero.mp h0] at hz
          exact notMem_empty z (mem_inter.mp hz).2
        have hinc : #(incEdgesSet G S) = #(G.induce S).edges := by
          rw [card_incEdgesSet_eq_add, p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj, hE2_0,
            incEdgesAt_three_eq_induce]; simp
        have hdense := hG.mul_card_le_incEdgesSet S; rw [hS10, hinc] at hdense; omega
      · obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
        have hzS : z ∉ S := disjoint_right.mp hW'_disj (hz_eq ▸ mem_singleton_self z)
        have hnot_ins : insert z S ≠ univ := fun h ↦ huniv <| by
          rwa [show S ∪ W' = insert z S by rw [hz_eq, Finset.union_comm, insert_eq]]
        obtain ⟨e, heG, hz_not, heS, hnot_sub⟩ := twoConnected_crossing_edge hG z hzS
          (by rw [← card_pos, hS10]; decide) hnot_ins
        obtain ⟨q, hq⟩ := hE2_hit e (mem_incEdgesAt_two_of_empty_one
          (p2_p2_incEdgesAt_one_empty hG hfU hfV hdisj) heG heS hnot_sub)
        exact hz_not ((mem_singleton.mp (hz_eq ▸ (mem_inter.mp hq).2)) ▸ (mem_inter.mp hq).1)
    have hW'_union : #W' ≤ #W + #X := card_union_le W X
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by omega : #W = 1)
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by omega : #X = 1)
    have hwW : w ∈ W := hw_eq ▸ mem_singleton_self w
    have hxX : x ∈ X := hx_eq ▸ mem_singleton_self x
    have hx_edge : ({fV 2, x, fU 2} : Finset V) ∈ G.edges := (mem_filter.mp hxX).2
    have hxS : x ∉ S := (mem_sdiff.mp (mem_filter.mp hxX).1).2
    have hwS : w ∉ S := (p2_p2_mem_p2W_cases hG hfU hfV hdisj hwW).1
    have hwx_side : ∀ {fA fB : Fin 5 → V}, Disjoint (univ.image fA) (univ.image fB) →
        w ∉ univ.image fA ∪ univ.image fB → ({fA 2, w, fB 2} : Finset V) ∈ G.edges →
        ∀ b ∈ (univ.image fB).erase (fB 2), ({fA 2, w, b} : Finset V) ∈ G.edges → False :=
      fun {fA fB} hd hwn hwe b hb hbe ↦ by
        have hwa : fA 2 ≠ w :=
          fun e ↦ hwn (mem_union_left _ (e ▸ mem_image_of_mem fA (mem_univ 2)))
        have hm : fB 2 ∈ ({fA 2, w, b} : Finset V) :=
          hG.isLinear.eq_of_pair_subset hwe hbe hwa (by simp) (by simp) (by simp) (by simp) ▸
            by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with hf2 | hf2 | hf2
        · exact disjoint_iff_ne.mp hd _ (mem_image_of_mem fA (mem_univ 2)) _
            (mem_image_of_mem fB (mem_univ 2)) hf2.symm
        · exact hwn (mem_union_right _ (hf2 ▸ mem_image_of_mem fB (mem_univ 2)))
        · exact ne_of_mem_erase hb hf2.symm
    have hwx : w ≠ x := fun h ↦ by
      have hw_e : ({fV 2, w, fU 2} : Finset V) ∈ G.edges := h ▸ hx_edge
      rcases (p2_p2_mem_p2W_cases hG hfU hfV hdisj hwW).2 with ⟨u_a, hu_a, h1⟩ | ⟨v_b, hv_b, h2⟩
      · exact hwx_side hdisj.symm (by rwa [Finset.union_comm]) hw_e u_a hu_a h1
      · exact hwx_side hdisj hwS (by rw [triple_perm_210]; exact hw_e) v_b hv_b h2
    rcases (p2_p2_mem_p2W_cases hG hfU hfV hdisj hwW).2 with
      ⟨u_a, hu_a, hw_edge⟩ | ⟨v_b, hv_b, hw_edge⟩
    · exact p2_p2_final_contradiction hG hfU hfV hdisj hwx hwS hxS (hw_eq ▸ Subset.rfl)
        hx_edge hu_a hw_edge
    · exact p2_p2_final_contradiction hG hfV hfU hdisj.symm hwx
        (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm])
        (by rw [p2W_comm]; exact hw_eq ▸ Subset.rfl) (by rw [triple_perm_210]; exact hx_edge)
        hv_b hw_edge

/-- An extremal candidate `G` embeds no two vertex-disjoint copies of `P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_two_disjoint_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) :
    ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G := by
  rw [embeds_disjointCopies_iff]; rintro ⟨f, hdisj, hf⟩
  exact hG.not_embeds_disjoint_p2_and_p2 (hf 0) (hf 1) <| disjoint_left.mpr fun _ hv0 hv1 ↦ by
    rcases mem_image.mp hv0 with ⟨i, _, rfl⟩; rcases mem_image.mp hv1 with ⟨j, _, hj⟩
    exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) ⟨i, rfl⟩ ⟨j, hj⟩

end DisjointP2AndP2

end Papers.arxiv_2601_19068

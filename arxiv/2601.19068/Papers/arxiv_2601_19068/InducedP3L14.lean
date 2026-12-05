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

public import Papers.arxiv_2601_19068.FourEdgeAvoidance
public import Papers.arxiv_2601_19068.SubgraphExtensions

/-!
# Disjoint `L_{14}` and `P_2` Avoidance in Extremal Candidates (Lemma 3.9, Case 1)

Formalization of Case (1) (`U = L_{14}`) of Lemma 3.9 (`\label{I3P2}`, `main.tex:707–797`) under
standard Lean axioms: an extremal candidate `G` contains no vertex-disjoint copies of `graphL14`
and `loosePath 3 2` (`P_2`).

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_graphL14_and_p2`:
  if `fU : Fin 7 → V` embeds `graphL14` and `fV : Fin 5 → V` embeds `loosePath 3 2` in an
  extremal candidate `G`, then their images are not disjoint.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_graphL14_and_p2_of_disjoint`:
  induced-subhypergraph avoidance corollary on disjoint vertex subsets `U_set` and `V_set`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`), lines 707–797 (`\label{I3P2}`,
  Case `(1) U = L_{14}`): `IsExtremalCandidate.not_embeds_disjoint_graphL14_and_p2` and
  `IsExtremalCandidate.not_embeds_graphL14_and_p2_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Witness Builders, Symmetries, and Linearity Helpers -/

section WitnessHelpers

private inductive Tok
  | u (i : Fin 7)
  | v (j : Fin 5)
  | w1
  | w2
  deriving DecidableEq

private def evalTok {V : Type*} (fU : Fin 7 → V) (fV : Fin 5 → V) (w₁ w₂ : V) : Tok → V
  | .u i => fU i
  | .v j => fV j
  | .w1 => w₁
  | .w2 => w₂

private def sameTriple (a b c x y z : Tok) : Bool :=
  (a == x && ((b == y && c == z) || (b == z && c == y))) ||
  (a == y && ((b == x && c == z) || (b == z && c == x))) ||
  (a == z && ((b == x && c == y) || (b == y && c == x)))

private lemma set_eq_of_sameTriple {a b c x y z : Tok} (h : sameTriple a b c x y z = true) :
    ({a, b, c} : Finset Tok) = {x, y, z} := by
  simp only [sameTriple, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · exact triple_perm_021 _ _ _
  · rw [insert_comm]
  · exact (triple_perm_201 _ _ _).symm
  · exact (triple_perm_120 _ _ _).symm
  · exact (triple_perm_210 _ _ _).symm

private def baseTriples : List (Tok × Tok × Tok) :=
  [(.u 0, .u 1, .u 2), (.u 2, .u 3, .u 4), (.u 4, .u 5, .u 6), (.u 0, .u 3, .u 6),
   (.v 0, .v 1, .v 2), (.v 2, .v 3, .v 4)]

private def tokEdgeOk (extra : List (Tok × Tok × Tok)) (a b c : Tok) : Bool :=
  (extra ++ baseTriples).any fun t ↦ sameTriple a b c t.1 t.2.1 t.2.2

private def evalTriple {V : Type*} [DecidableEq V] (fU : Fin 7 → V) (fV : Fin 5 → V)
    (w₁ w₂ : V) (t : Tok × Tok × Tok) : Finset V :=
  {evalTok fU fV w₁ w₂ t.1, evalTok fU fV w₁ w₂ t.2.1, evalTok fU fV w₁ w₂ t.2.2}

private lemma forall_mem_one {α : Type*} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := by simp [ha]

private lemma forall_mem_two {α : Type*} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := by simp [ha, hb]

private lemma forall_mem_three {α : Type*} {P : α → Prop} {a b c : α}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := by simp [ha, hb, hc]

private def isNotVTok : Tok → Bool
  | .v _ => false
  | _ => true

private def p5Ok (extra : List (Tok × Tok × Tok)) (ts : List Tok) : Bool :=
  (ts.length == 11) && ts.Nodup && ts.all (· != .w2) &&
    (List.finRange 5).all fun j ↦
      match ts[2 * j.1]?, ts[2 * j.1 + 1]?, ts[2 * j.1 + 2]? with
      | some a, some b, some c => tokEdgeOk extra a b c
      | _, _, _ => false

private def fourOk (n : ℕ) (extra : List (Tok × Tok × Tok)) (ts : List Tok) : Bool :=
  (ts.length == n) && ts.Nodup && ts.all isNotVTok &&
    (List.finRange 4).all fun j ↦
      match ts[2 * j.1]?, ts[2 * j.1 + 1]?, ts[(2 * j.1 + 2) % n]? with
      | some a, some b, some c => tokEdgeOk extra a b c
      | _, _, _ => false

private lemma map_evalTok_nodup {V : Type*} [DecidableEq V]
    {fU : Fin 7 → V} (hfU_inj : Function.Injective fU)
    {fV : Fin 5 → V} (hfV_inj : Function.Injective fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ : V} {ts : List Tok} (hts : ts.Nodup)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) :
    (ts.map (evalTok fU fV w₁ w₂)).Nodup := by
  rw [List.nodup_map_iff_inj_on hts]
  intro t₁ ht₁ t₂ ht₂ heq
  cases t₁ <;> cases t₂ <;> simp only [evalTok] at heq
  · exact congrArg Tok.u (hfU_inj heq)
  · exact absurd (heq ▸ mem_image_of_mem fU (mem_univ _))
      (disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ _)))
  · exact absurd (heq ▸ mem_image_of_mem fU (mem_univ _)) (hw₁ ht₂).1
  · exact absurd (heq ▸ mem_image_of_mem fU (mem_univ _)) (hw₂ ht₂).1
  · exact absurd (heq ▸ mem_image_of_mem fV (mem_univ _))
      (disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ _)))
  · exact congrArg Tok.v (hfV_inj heq)
  · exact absurd (heq ▸ mem_image_of_mem fV (mem_univ _)) (hw₁ ht₂).2
  · exact absurd (heq ▸ mem_image_of_mem fV (mem_univ _)) (hw₂ ht₂).2
  · exact absurd (heq.symm ▸ mem_image_of_mem fU (mem_univ _)) (hw₁ ht₁).1
  · exact absurd (heq.symm ▸ mem_image_of_mem fV (mem_univ _)) (hw₁ ht₁).2
  · rfl
  · exact absurd heq (hw₁₂ ht₁ ht₂)
  · exact absurd (heq.symm ▸ mem_image_of_mem fU (mem_univ _)) (hw₂ ht₁).1
  · exact absurd (heq.symm ▸ mem_image_of_mem fV (mem_univ _)) (hw₂ ht₁).2
  · exact absurd heq.symm (hw₁₂ ht₂ ht₁)
  · rfl

private lemma edge_fU {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU) {a b c : Fin 7}
    (h : ({a, b, c} : Finset (Fin 7)) ∈ graphL14.edges) :
    ({fU a, fU b, fU c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem h

private lemma edge_fV {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {a b c : Fin 5}
    (h : ({a, b, c} : Finset (Fin 5)) ∈ (loosePath 3 2).edges) :
    ({fV a, fV b, fV c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h

private lemma mem_edges_of_tokEdgeOk {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {w₁ w₂ : V} {extra : List (Tok × Tok × Tok)}
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    {a b c : Tok} (h : tokEdgeOk extra a b c = true) :
    ({evalTok fU fV w₁ w₂ a, evalTok fU fV w₁ w₂ b,
      evalTok fU fV w₁ w₂ c} : Finset V) ∈ G.edges := by
  obtain ⟨t, ht, hsame⟩ := List.any_eq_true.mp h
  have himg : ({evalTok fU fV w₁ w₂ a, evalTok fU fV w₁ w₂ b,
      evalTok fU fV w₁ w₂ c} : Finset V) = evalTriple fU fV w₁ w₂ t := by
    have hs := congrArg (Finset.image (evalTok fU fV w₁ w₂)) (set_eq_of_sameTriple hsame)
    simpa [evalTriple, image_insert] using hs
  rw [himg]
  rcases List.mem_append.mp ht with hEx | hBase
  · exact hextra t hEx
  · simp only [baseTriples, List.mem_cons, List.not_mem_nil, or_false] at hBase
    rcases hBase with rfl | rfl | rfl | rfl | rfl | rfl
    · exact edge_fU hfU (by rw [edges_graphL14]; simp)
    · exact edge_fU hfU (by rw [edges_graphL14]; simp)
    · exact edge_fU hfU (by rw [edges_graphL14]; simp)
    · exact edge_fU hfU (by rw [edges_graphL14]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)

private lemma absurd_p5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : p5Ok extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w w t ∈ G.edges)
    (hw : Tok.w1 ∈ ts → w ∉ univ.image fU ∧ w ∉ univ.image fV) : False := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hno2⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = 11 := beq_iff_eq.mp hlenB
  have hw2_not : Tok.w2 ∉ ts := fun h ↦ by
    have := List.all_eq_true.mp hno2 .w2 h; simp at this
  have hndL : (ts.map (evalTok fU fV w w)).Nodup :=
    map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw (fun h ↦ absurd h hw2_not) (fun _ h ↦ absurd h hw2_not)
  let L := ts.map (evalTok fU fV w w)
  have hlenL : L.length = 11 := by simp [L, hlen]
  refine hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨fun i ↦ L[i.1]'(by omega), (isLinearPathSeq_def G 5 _).mpr
      ⟨fun_inj_of_nodup hlenL hndL, fun j ↦ ?_⟩⟩
  have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
  have h0 : 2 * j.1 < ts.length := by have := j.2; omega
  have h1 : 2 * j.1 + 1 < ts.length := by have := j.2; omega
  have h2 : 2 * j.1 + 2 < ts.length := by have := j.2; omega
  rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at hj
  simpa [L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra hj

private lemma four_tok_setup {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {n : ℕ} (hn : 8 ≤ n) (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : fourOk n extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) :
    ∃ f : Fin n → V, Function.Injective f ∧ Disjoint (univ.image f) (univ.image fV) ∧
      ∀ j : Fin 4, ({f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩,
        f ⟨(2 * j.1 + 2) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G.edges := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hnoV⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = n := beq_iff_eq.mp hlenB
  have hndL : (ts.map (evalTok fU fV w₁ w₂)).Nodup :=
    map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw₁ hw₂ hw₁₂
  let L := ts.map (evalTok fU fV w₁ w₂)
  have hlenL : L.length = n := by simp [L, hlen]
  let f : Fin n → V := fun i ↦ L[i.1]'(by omega)
  refine ⟨f, fun_inj_of_nodup hlenL hndL, disjoint_left.mpr fun z hz hzV ↦ ?_, fun j ↦ ?_⟩
  · rcases mem_image.mp hz with ⟨i, _, rfl⟩
    have hmem : ts[i.1]'(by rw [hlen]; exact i.2) ∈ ts :=
      List.getElem_mem (by rw [hlen]; exact i.2)
    have hnt := List.all_eq_true.mp hnoV _ hmem
    have hzfV : evalTok fU fV w₁ w₂ (ts[i.1]'(by rw [hlen]; exact i.2)) ∈ univ.image fV := by
      simpa [f, L] using hzV
    cases htok : ts[i.1]'(by rw [hlen]; exact i.2) with
    | u k =>
      rw [htok] at hzfV
      exact disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ k)) hzfV
    | v _ => simp [isNotVTok, htok] at hnt
    | w1 => rw [htok] at hzfV; exact (hw₁ (htok ▸ hmem)).2 hzfV
    | w2 => rw [htok] at hzfV; exact (hw₂ (htok ▸ hmem)).2 hzfV
  · have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
    have h0 : 2 * j.1 < ts.length := by have := j.2; omega
    have h1 : 2 * j.1 + 1 < ts.length := by have := j.2; omega
    have h2 : (2 * j.1 + 2) % n < ts.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] at hj
    simpa [f, L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra hj

private lemma absurd_p4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : fourOk 9 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨fP, hinj, hdisjP, hedge⟩ :=
    four_tok_setup hfU hfV hdisj (by decide) w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_disjoint_p4_and_p2 (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩)
    hfV hdisjP
  rw [edges_loosePath_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [image_insert] using hedge 0
  · simpa [image_insert] using hedge 1
  · simpa [image_insert] using hedge 2
  · simpa [image_insert] using hedge 3

private lemma absurd_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : fourOk 8 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨fC, hinj, hdisjC, hedge⟩ :=
    four_tok_setup hfU hfV hdisj (by decide) w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_disjoint_c4_and_p2 (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩)
    hfV hdisjC
  rw [edges_looseCycle_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [image_insert] using hedge 0
  · simpa [image_insert] using hedge 1
  · simpa [image_insert] using hedge 2
  · simpa [image_insert] using hedge 3

private def p3From (i : Fin 7) : List (Fin 7) :=
  match i with
  | 0 => [0, 1, 2, 3, 4, 5, 6]
  | 1 => [1, 0, 2, 3, 4, 5, 6]
  | 2 => [2, 1, 0, 3, 6, 5, 4]
  | 3 => [0, 1, 2, 3, 4, 5, 6]
  | 4 => [4, 5, 6, 3, 0, 1, 2]
  | 5 => [5, 6, 4, 3, 2, 1, 0]
  | 6 => [6, 5, 4, 3, 2, 1, 0]

private lemma absurd_p5_of_prefix4_and_u {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {a b c d : V} (hnd4 : ([a, b, c, d] : List V).Nodup)
    (haU : a ∉ univ.image fU) (hbU : b ∉ univ.image fU)
    (hcU : c ∉ univ.image fU) (hdU : d ∉ univ.image fU)
    (he0 : ({a, b, c} : Finset V) ∈ G.edges)
    {i : Fin 7} (hi3 : i ≠ 3) (he1 : ({c, d, fU i} : Finset V) ∈ G.edges) : False := by
  let us := p3From i
  have hus_ok : us.length = 7 ∧ us.Nodup ∧ us[0]! = i ∧
      (∀ j : Fin 3, ({us[2 * j.1]!, us[2 * j.1 + 1]!,
        us[2 * j.1 + 2]!} : Finset (Fin 7)) ∈ graphL14.edges) := by
    fin_cases i <;> first | exact absurd rfl hi3 | (rw [edges_graphL14]; decide)
  rcases hus_ok with ⟨hlen_u, hnd_u, hhead, hedges_u⟩
  let L : List V := [a, b, c, d] ++ us.map fU
  have hlenL : L.length = 11 := by simp [L, hlen_u]
  have hndL : L.Nodup := List.nodup_append.mpr
    ⟨hnd4, (List.nodup_map_iff (isEmbed_iff.mp hfU).1).mpr hnd_u, fun x hx y hy hxy ↦ by
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact haU (hxy ▸ mem_image_of_mem fU (mem_univ k))
      · exact hbU (hxy ▸ mem_image_of_mem fU (mem_univ k))
      · exact hcU (hxy ▸ mem_image_of_mem fU (mem_univ k))
      · exact hdU (hxy ▸ mem_image_of_mem fU (mem_univ k))⟩
  have hedge_u : ∀ j : Fin 3, ({fU (us[2 * j.1]'(by omega)),
      fU (us[2 * j.1 + 1]'(by omega)),
      fU (us[2 * j.1 + 2]'(by omega))} : Finset V) ∈ G.edges := fun j ↦ by
    have hm := hedges_u j
    have h0 : 2 * j.1 < us.length := by have := j.2; omega
    have h1 : 2 * j.1 + 1 < us.length := by have := j.2; omega
    have h2 : 2 * j.1 + 2 < us.length := by have := j.2; omega
    simp only [getElem!_pos, h0, h1, h2] at hm
    simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem hm
  have hhead' : us[0]'(by omega) = i := by simpa [getElem!_pos, hlen_u] using hhead
  refine hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨fun k ↦ L[k.1]'(by omega), (isLinearPathSeq_def G 5 _).mpr
      ⟨fun_inj_of_nodup hlenL hndL, fun j ↦ ?_⟩⟩
  fin_cases j
  · exact he0
  · simpa [L, hhead'] using he1
  · simpa [L] using hedge_u 0
  · simpa [L] using hedge_u 1
  · simpa [L] using hedge_u 2

private lemma p2_perm_to_zero {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {x : V}
    (hxV : x ∈ univ.image fV) (hxv2 : x ≠ fV 2) :
    ∃ fV' : Fin 5 → V, (loosePath 3 2).IsEmbed G fV' ∧
      univ.image fV' = univ.image fV ∧ fV' 2 = fV 2 ∧ fV' 0 = x := by
  rcases mem_image.mp hxV with ⟨j, _, rfl⟩
  have perm_embed : ∀ σ : Fin 5 → Fin 5, Function.Injective σ → univ.image σ = univ →
      ({σ 0, σ 1, σ 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges →
      ({σ 2, σ 3, σ 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges →
      (loosePath 3 2).IsEmbed G (fV ∘ σ) ∧ univ.image (fV ∘ σ) = univ.image fV :=
    fun σ hσ hsurj he0 he1 ↦ ⟨isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfV).1.comp hσ,
      isHom_iff.mpr fun e he ↦ by
        rw [← image_image]
        refine (isEmbed_iff.mp hfV).2.image_mem ?_
        rw [edges_loosePath_two] at he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> simpa [image_insert]⟩,
      by rw [← image_image, hsurj]⟩
  fin_cases j
  · exact ⟨fV, hfV, rfl, rfl, rfl⟩
  · have h := perm_embed ![1, 0, 2, 3, 4] (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩
  · exact absurd rfl hxv2
  · have h := perm_embed ![3, 4, 2, 1, 0] (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩
  · have h := perm_embed ![4, 3, 2, 1, 0] (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩

private def symmL14 (i : Fin 7) : Fin 7 := ⟨6 - i.1, by omega⟩

private lemma isEmbed_graphL14_symm {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU) :
    graphL14.IsEmbed G (fU ∘ symmL14) := by
  refine isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfU).1.comp (by decide : Function.Injective symmL14),
    isHom_iff.mpr fun e he ↦ ?_⟩
  rw [← image_image]
  refine (isEmbed_iff.mp hfU).2.image_mem ?_
  rw [edges_graphL14] at he ⊢
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma image_symmL14 {V : Type*} [DecidableEq V] (fU : Fin 7 → V) :
    univ.image (fU ∘ symmL14) = univ.image fU := by
  rw [← image_image, show (univ.image symmL14 : Finset (Fin 7)) = univ by decide]

private lemma ne_of_disjoint_UV {V : Type*} [DecidableEq V] {fU : Fin 7 → V} {fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) (i : Fin 7) (j : Fin 5) :
    fU i ≠ fV j :=
  disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ i)) _
    (mem_image_of_mem fV (mem_univ j))

private lemma edge_eq_triple_of_mem {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ G.edges) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) : e = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ e := by simp [insert_subset_iff, ha, hb, hc]
  have hcard : #({a, b, c} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  exact (eq_of_subset_of_card_le hsub (by rw [G.edge_card e he, hcard])).symm

end WitnessHelpers

/-! ### 2. Set Partition and Size Bounds Around `S = V(U) \ {u_4}` -/

section PartitionAndBounds

private def S_set {V : Type*} [DecidableEq V] (fU : Fin 7 → V) : Finset V :=
  (univ.image fU).erase (fU 3)

private def F_U {V : Type*} [DecidableEq V] (fU : Fin 7 → V) : Finset (Finset V) :=
  graphL14.edges.image (Finset.image fU)

private def remSet {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) : Finset (Finset V) :=
  incEdgesSet G (S_set fU) \ F_U fU

private def Ev3Set {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : Finset (Finset V) :=
  (remSet G fU).filter (fV 2 ∈ ·)

private def E1Set {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : Finset (Finset V) :=
  (remSet G fU).filter fun e ↦ fV 2 ∉ e ∧ #(e ∩ S_set fU) = 1

private def E2Set {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : Finset (Finset V) :=
  (remSet G fU).filter fun e ↦ fV 2 ∉ e ∧ #(e ∩ S_set fU) = 2

private def E'Set {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : Finset (Finset V) :=
  (E2Set G fU fV).filter fun e ↦
    ({fU 0, fU 4} : Finset V) ⊆ e ∨ ({fU 2, fU 6} : Finset V) ⊆ e

private lemma mem_G_of_Ev3 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} {fV : Fin 5 → V} {e : Finset V} (h : e ∈ Ev3Set G fU fV) :
    e ∈ G.edges :=
  (mem_incEdgesSet_iff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1

private lemma mem_G_of_E1 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} {fV : Fin 5 → V} {e : Finset V} (h : e ∈ E1Set G fU fV) :
    e ∈ G.edges :=
  (mem_incEdgesSet_iff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1

private lemma mem_G_of_E2 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} {fV : Fin 5 → V} {e : Finset V} (h : e ∈ E2Set G fU fV) :
    e ∈ G.edges :=
  (mem_incEdgesSet_iff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1

private lemma mem_G_of_E' {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 7 → V} {fV : Fin 5 → V} {e : Finset V} (h : e ∈ E'Set G fU fV) :
    e ∈ G.edges :=
  mem_G_of_E2 (mem_filter.mp h).1

private lemma S_set_symm {V : Type*} [DecidableEq V] (fU : Fin 7 → V) :
    S_set (fU ∘ symmL14) = S_set fU := by
  simp only [S_set, image_symmL14, Function.comp_apply]; rfl

private lemma F_U_symm {V : Type*} [DecidableEq V] (fU : Fin 7 → V) :
    F_U (fU ∘ symmL14) = F_U fU := by
  have himg : graphL14.edges.image (Finset.image symmL14) = graphL14.edges := by
    rw [edges_graphL14]; decide
  rw [F_U, F_U]; conv_rhs => rw [← himg, image_image]
  ext s; simp only [mem_image, Function.comp_apply, image_image]

private lemma remSet_symm {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) : remSet G (fU ∘ symmL14) = remSet G fU := by
  simp only [remSet, S_set_symm, F_U_symm]

private lemma E2Set_symm {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : E2Set G (fU ∘ symmL14) fV = E2Set G fU fV := by
  simp only [E2Set, remSet_symm, S_set_symm]

private lemma pair_symmL14_zero_four {V : Type*} [DecidableEq V] (fU : Fin 7 → V) :
    ({(fU ∘ symmL14) 0, (fU ∘ symmL14) 4} : Finset V) = {fU 2, fU 6} :=
  pair_comm (fU 6) (fU 2)

private lemma pair_symmL14_two_six {V : Type*} [DecidableEq V] (fU : Fin 7 → V) :
    ({(fU ∘ symmL14) 2, (fU ∘ symmL14) 6} : Finset V) = {fU 0, fU 4} :=
  pair_comm (fU 4) (fU 0)

private lemma E'Set_symm {V : Type*} [DecidableEq V] (G : UniformHypergraph 3 V)
    (fU : Fin 7 → V) (fV : Fin 5 → V) : E'Set G (fU ∘ symmL14) fV = E'Set G fU fV := by
  ext e
  simp only [E'Set, mem_filter, E2Set_symm]
  exact and_congr_right fun _ ↦ by
    rw [pair_symmL14_zero_four, pair_symmL14_two_six, or_comm]

private lemma mem_S_set_iff {V : Type*} [DecidableEq V] {fU : Fin 7 → V}
    (hfU_inj : Function.Injective fU) {x : V} :
    x ∈ S_set fU ↔ ∃ i : Fin 7, i ≠ 3 ∧ x = fU i := by
  simp only [S_set, mem_erase, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨hx3, i, hi⟩ ↦ ⟨i, fun h ↦ hx3 (hi ▸ congrArg fU h), hi.symm⟩,
    fun ⟨i, hi3, hx⟩ ↦ ⟨hx ▸ hfU_inj.ne hi3, i, hx.symm⟩⟩

private def pairInL14 (a b : Fin 7) : Bool :=
  ([(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4),
    (4, 5), (4, 6), (5, 6), (0, 3), (0, 6), (3, 6)] : List (Fin 7 × Fin 7)).any
    fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)

private lemma exists_edge_of_pairInL14 {a b : Fin 7} (h : pairInL14 a b = true) :
    ∃ f ∈ graphL14.edges, a ∈ f ∧ b ∈ f := by
  rw [edges_graphL14]; revert a b h; decide

private lemma exists_ne_three_of_mem_graphL14 {f : Finset (Fin 7)}
    (hf : f ∈ graphL14.edges) : ∃ i ∈ f, i ≠ (3 : Fin 7) := by
  rw [edges_graphL14] at hf
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> decide

private lemma fin7_no_anticlique_in_S {i j k : Fin 7} (hi3 : i ≠ 3) (hj3 : j ≠ 3) (hk3 : k ≠ 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pairInL14 i j || pairInL14 i k || pairInL14 j k = true := by
  revert i j k hi3 hj3 hk3 hij hik hjk; decide

private lemma fin7_of_pairInL14_three_false {i : Fin 7} (hi3 : i ≠ 3)
    (h : pairInL14 3 i = false) : i = 1 ∨ i = 5 := by
  revert i hi3 h; decide

private lemma fin7_pair_cases_avoid {a b : Fin 7} (hab : a < b) (hp : pairInL14 a b = false)
    (h04 : ¬ (a = 0 ∧ b = 4)) (h26 : ¬ (a = 2 ∧ b = 6)) :
    a = 1 ∨ b = 1 ∨ a = 5 ∨ b = 5 := by
  revert a b hab hp h04 h26; decide

private lemma fin7_e2_diff_cases {a b : Fin 7} (hab : a < b) (ha3 : a ≠ 3) (hb3 : b ≠ 3)
    (hp : pairInL14 a b = false) (h04 : ¬ (a = 0 ∧ b = 4)) (h26 : ¬ (a = 2 ∧ b = 6)) :
    (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 6) ∨
      (a = 2 ∧ b = 5) := by
  revert a b hab ha3 hb3 hp h04 h26; decide

private lemma fin7_case2_ev3_a_eq_one {a b : Fin 7} (hab : a < b) (hp : pairInL14 a b = false)
    (h04 : ¬ (a = 0 ∧ b = 4)) (h26 : ¬ (a = 2 ∧ b = 6)) (h13 : ¬ (a = 1 ∧ b = 3))
    (h05 : ¬ (a = 0 ∧ b = 5)) (h25 : ¬ (a = 2 ∧ b = 5)) (h35 : ¬ (a = 3 ∧ b = 5)) :
    a = 1 := by
  revert a b hab hp h04 h26 h13 h05 h25 h35; decide

private lemma pairInL14_false_of_edge {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {e : Finset V} (he : e ∈ G.edges) (hne : e ∉ F_U fU)
    {a b : Fin 7} (hab : a ≠ b) (ha : fU a ∈ e) (hb : fU b ∈ e) :
    pairInL14 a b = false := by
  by_contra htrue
  obtain ⟨f, hf, haf, hbf⟩ := exists_edge_of_pairInL14 (Bool.eq_true_of_not_eq_false htrue)
  have heq := hlin.eq_of_pair_subset he ((isEmbed_iff.mp hfU).2.image_mem hf)
    ((isEmbed_iff.mp hfU).1.ne hab) ha hb (mem_image_of_mem fU haf) (mem_image_of_mem fU hbf)
  exact hne (heq ▸ mem_image_of_mem (Finset.image fU) hf)

private lemma decomp_edge_inter_two_U {V : Type*} [DecidableEq V] {fU : Fin 7 → V}
    {g : Finset V} {T : Finset V} (hT : T ⊆ univ.image fU) (hc : #(g ∩ T) = 2) :
    ∃ (a b : Fin 7), a < b ∧ fU a ∈ T ∧ fU b ∈ T ∧ g ∩ T = {fU a, fU b} := by
  obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp hc
  have hx : x ∈ g ∩ T := hxy_eq ▸ mem_insert_self x {y}
  have hy : y ∈ g ∩ T := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
  obtain ⟨a₀, _, rfl⟩ := mem_image.mp (hT (mem_inter.mp hx).2)
  obtain ⟨b₀, _, rfl⟩ := mem_image.mp (hT (mem_inter.mp hy).2)
  rcases lt_or_gt_of_ne (fun h ↦ hxy (congrArg fU h)) with hlt | hgt
  · exact ⟨a₀, b₀, hlt, (mem_inter.mp hx).2, (mem_inter.mp hy).2, hxy_eq⟩
  · exact ⟨b₀, a₀, hgt, (mem_inter.mp hy).2, (mem_inter.mp hx).2, hxy_eq.trans (pair_comm _ _)⟩

private lemma five_le_card_remSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU) :
    5 ≤ #(remSet G fU) := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hS_card : #(S_set fU) = 6 := by
    rw [S_set, card_erase_of_mem (mem_image_of_mem fU (mem_univ 3)),
      card_image_of_injective _ hfU_inj, card_fin]
  have hFU_sub : F_U fU ⊆ incEdgesSet G (S_set fU) := fun e he ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨i, hif, hi3⟩ := exists_ne_three_of_mem_graphL14 hf
    exact mem_incEdgesSet_iff.mpr ⟨(isEmbed_iff.mp hfU).2.image_mem hf,
      ⟨fU i, mem_inter.mpr ⟨mem_image_of_mem fU hif, (mem_S_set_iff hfU_inj).mpr ⟨i, hi3, rfl⟩⟩⟩⟩
  have himg_inj : Function.Injective (Finset.image fU) := fun s t hst ↦ ext fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (hst ▸ mem_image_of_mem fU hx)
      exact hfU_inj hyx.symm ▸ hy,
     fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (hst.symm ▸ mem_image_of_mem fU hx)
      exact hfU_inj hyx.symm ▸ hy⟩
  have hFU_card : #(F_U fU) = 4 := by
    rw [F_U, card_image_of_injective _ himg_inj, edges_graphL14]; decide
  have hdense := hG.mul_card_le_incEdgesSet (S_set fU)
  rw [hS_card] at hdense
  rw [remSet, card_sdiff_of_subset hFU_sub, hFU_card]
  omega

private lemma card_inter_S_set_ne_three {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {e : Finset V} (he : e ∈ remSet G fU) : #(e ∩ S_set fU) ≠ 3 := by
  intro h3
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_sdiff.mp he with ⟨he_inc, he_notFU⟩
  have heG := (mem_incEdgesSet_iff.mp he_inc).1
  have he3 := G.edge_card e heG
  have heS : e ⊆ S_set fU :=
    (eq_of_subset_of_card_le (inter_subset_left : e ∩ S_set fU ⊆ e)
      (h3 ▸ he3.le)).symm.trans_subset inter_subset_right
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp he3
  obtain ⟨i, hi3, rfl⟩ := (mem_S_set_iff hfU_inj).mp (heS (mem_insert_self _ _))
  obtain ⟨j, hj3, rfl⟩ :=
    (mem_S_set_iff hfU_inj).mp (heS (mem_insert_of_mem (mem_insert_self _ _)))
  obtain ⟨k, hk3, rfl⟩ :=
    (mem_S_set_iff hfU_inj).mp (heS (by simp : z ∈ ({fU i, fU j, z} : Finset V)))
  have hij : i ≠ j := fun h ↦ hxy (congrArg fU h)
  have hik : i ≠ k := fun h ↦ hxz (congrArg fU h)
  have hjk : j ≠ k := fun h ↦ hyz (congrArg fU h)
  have hpij := pairInL14_false_of_edge hlin hfU heG he_notFU hij (by simp) (by simp)
  have hpik := pairInL14_false_of_edge hlin hfU heG he_notFU hik (by simp) (by simp)
  have hpjk := pairInL14_false_of_edge hlin hfU heG he_notFU hjk (by simp) (by simp)
  have hbot := fin7_no_anticlique_in_S hi3 hj3 hk3 hij hik hjk
  simp [hpij, hpik, hpjk] at hbot

private lemma card_remSet_eq {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU) (fV : Fin 5 → V) :
    #(remSet G fU) = #(Ev3Set G fU fV) + #(E1Set G fU fV) + #(E2Set G fU fV) := by
  have hd1 : Disjoint (Ev3Set G fU fV) (E1Set G fU fV) := disjoint_left.mpr fun _ h1 h2 ↦
    (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
  have hd2 : Disjoint (Ev3Set G fU fV ∪ E1Set G fU fV) (E2Set G fU fV) :=
    disjoint_left.mpr fun _ h12 h2 ↦ by
      rcases mem_filter.mp h2 with ⟨_, hnv, hc2⟩
      rcases mem_union.mp h12 with h1 | h1
      · exact hnv (mem_filter.mp h1).2
      · have hc1 := (mem_filter.mp h1).2.2; omega
  have hu : Ev3Set G fU fV ∪ E1Set G fU fV ∪ E2Set G fU fV = remSet G fU := by
    ext e
    simp only [mem_union, Ev3Set, E1Set, E2Set, mem_filter]
    refine ⟨by rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he, fun he ↦ ?_⟩
    by_cases hv : fV 2 ∈ e
    · exact Or.inl (Or.inl ⟨he, hv⟩)
    · have he_inc := (mem_sdiff.mp he).1
      have he3 := G.edge_card e (mem_incEdgesSet_iff.mp he_inc).1
      have hpos : 0 < #(e ∩ S_set fU) := card_pos.mpr (mem_incEdgesSet_iff.mp he_inc).2
      have hle : #(e ∩ S_set fU) ≤ 3 := (card_le_card inter_subset_left).trans_eq he3
      have hne3 := card_inter_S_set_ne_three hlin hfU he
      rcases (by omega : #(e ∩ S_set fU) = 1 ∨ #(e ∩ S_set fU) = 2) with h1 | h2
      · exact Or.inl (Or.inr ⟨he, hv, h1⟩)
      · exact Or.inr ⟨he, hv, h2⟩
  rw [← hu, card_union_of_disjoint hd2, card_union_of_disjoint hd1]

private lemma mem_E1Set_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hg : g ∈ E1Set G fU fV) :
    ∃ (i : Fin 7) (w : V), (i = 1 ∨ i = 5) ∧
      w ∉ univ.image fU ∧ w ∉ univ.image fV ∧ g = {fU 3, fU i, w} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_filter.mp hg with ⟨hg_rem, hnv2, hc1⟩
  rcases mem_sdiff.mp hg_rem with ⟨hg_inc, hg_notFU⟩
  have hgG := (mem_incEdgesSet_iff.mp hg_inc).1
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  have hx_mem : x ∈ g ∩ S_set fU := hx_eq ▸ mem_singleton_self x
  obtain ⟨i, hi3, rfl⟩ := (mem_S_set_iff hfU_inj).mp (mem_inter.mp hx_mem).2
  have hi_mem : fU i ∈ g := (mem_inter.mp hx_mem).1
  have h3_mem : fU 3 ∈ g := by
    by_contra h3_not
    have hgU : g ∩ univ.image fU = {fU i} := by
      ext z; simp only [mem_inter, mem_singleton]
      exact ⟨fun ⟨hzg, hzU⟩ ↦ mem_singleton.mp (hx_eq ▸
          mem_inter.mpr ⟨hzg, mem_erase.mpr ⟨fun h ↦ h3_not (h ▸ hzg), hzU⟩⟩),
        fun h ↦ h ▸ ⟨hi_mem, mem_image_of_mem fU (mem_univ i)⟩⟩
    by_cases hgV : (g ∩ univ.image fV).Nonempty
    · obtain ⟨v, hv⟩ := hgV
      rcases mem_inter.mp hv with ⟨hvg, hvV⟩
      obtain ⟨fV', hfV', hV'_eq, hfV'_2, hfV'_0⟩ :=
        p2_perm_to_zero hfV hvV (fun h ↦ hnv2 (h ▸ hvg))
      have hfV'_inj := (isEmbed_iff.mp hfV').1
      have hvfU : v ≠ fU i :=
        (disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ i)) _ hvV).symm
      obtain ⟨y, hy1, hy2, hg_eq⟩ := exists_third_of_two_mem_edge hgG hvfU hvg hi_mem
      have hyU : y ∉ univ.image fU := fun hy ↦
        hy2 (mem_singleton.mp (hgU ▸ mem_inter.mpr ⟨hg_eq ▸ by simp, hy⟩))
      have heV' : ({fV' 1, fV' 2, fV' 0} : Finset V) ∈ G.edges :=
        edge_fV hfV' (by rw [edges_loosePath_two]; decide)
      have hneV' : g ≠ {fV' 1, fV' 2, fV' 0} := fun h ↦ hnv2 (hfV'_2 ▸ h ▸ by simp)
      have hy_not_eV' : y ∉ ({fV' 1, fV' 2, fV' 0} : Finset V) := fun hy ↦
        hneV' (hG.isLinear.eq_of_pair_subset hgG heV' hy1
          (hg_eq ▸ by simp) hvg hy (hfV'_0 ▸ by simp))
      have hnd4 : ([fV' 1, fV' 2, fV' 0, y] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hfV'_inj.ne (by decide), hfV'_inj.ne (by decide),
            fun h ↦ hy_not_eV' (h ▸ by simp)⟩,
          ⟨hfV'_inj.ne (by decide), fun h ↦ hy_not_eV' (h ▸ by simp)⟩,
          fun h ↦ hy_not_eV' (h ▸ by simp)⟩
      have hdisj' : Disjoint (univ.image fU) (univ.image fV') := hV'_eq ▸ hdisj
      exact absurd_p5_of_prefix4_and_u hG hfU hnd4
        (disjoint_right.mp hdisj' (mem_image_of_mem fV' (mem_univ 1)))
        (disjoint_right.mp hdisj' (mem_image_of_mem fV' (mem_univ 2)))
        (disjoint_right.mp hdisj' (mem_image_of_mem fV' (mem_univ 0)))
        hyU heV' hi3 (by simpa [hfV'_0] using hg_eq ▸ hgG)
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hgV
      have hsub_sdiff : #(g.erase (fU i)) = 2 := by
        rw [card_erase_of_mem hi_mem, G.edge_card g hgG]
      obtain ⟨a, b, hab, hsdiff⟩ := card_eq_two.mp hsub_sdiff
      have ha_mem : a ∈ g.erase (fU i) := hsdiff ▸ mem_insert_self a {b}
      have hb_mem : b ∈ g.erase (fU i) := hsdiff ▸ mem_insert_of_mem (mem_singleton_self b)
      have haU : a ∉ univ.image fU := fun ha ↦
        (ne_of_mem_erase ha_mem) (mem_singleton.mp
          (hgU ▸ mem_inter.mpr ⟨mem_of_mem_erase ha_mem, ha⟩))
      have hbU : b ∉ univ.image fU := fun hb ↦
        (ne_of_mem_erase hb_mem) (mem_singleton.mp
          (hgU ▸ mem_inter.mpr ⟨mem_of_mem_erase hb_mem, hb⟩))
      have haV : a ∉ univ.image fV := disjoint_left.mp hgV (mem_of_mem_erase ha_mem)
      have hbV : b ∉ univ.image fV := disjoint_left.mp hgV (mem_of_mem_erase hb_mem)
      have hg_eq : g = {a, b, fU i} :=
        ((insert_erase hi_mem).symm.trans (by rw [hsdiff])).trans
          (triple_perm_120 (fU i) a b).symm
      have hp4ok : fourOk 9 [(.w1, .w2, .u i)] ([.w1, .w2] ++ (p3From i).map .u) = true := by
        fin_cases i <;> first | exact absurd rfl hi3 | decide
      exact absurd_p4 hG hfU hfV hdisj a b [(.w1, .w2, .u i)]
        ([.w1, .w2] ++ (p3From i).map .u) hp4ok
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hg_eq] using hgG))
        (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
  have hi_cases : i = 1 ∨ i = 5 := fin7_of_pairInL14_three_false hi3
    (pairInL14_false_of_edge hG.isLinear hfU hgG hg_notFU hi3.symm h3_mem hi_mem)
  obtain ⟨w, hw3, hwi, hg_eq⟩ :=
    exists_third_of_two_mem_edge hgG (hfU_inj.ne hi3.symm) h3_mem hi_mem
  have hwU : w ∉ univ.image fU := fun hw ↦ by
    by_cases hw3' : w = fU 3
    · exact hw3 hw3'
    · exact hwi (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hg_eq ▸ by simp,
        mem_erase.mpr ⟨hw3', hw⟩⟩))
  have hg_perm : g = {fU 3, fU i, w} := hg_eq.trans (triple_perm_021 (fU 3) (fU i) w)
  have hwV : w ∉ univ.image fV := fun hwV ↦ by
    obtain ⟨fV', hfV', hV'_eq, _, hfV'_0⟩ :=
      p2_perm_to_zero hfV hwV (fun h ↦ hnv2 (h ▸ hg_perm ▸ by simp))
    have hdisj' : Disjoint (univ.image fU) (univ.image fV') := hV'_eq ▸ hdisj
    have hg_img : evalTriple fU fV' (fU 0) (fU 0) (.v 0, .u 3, .u i) ∈ G.edges := by
      simpa [evalTriple, evalTok, hfV'_0, ← hg_perm, triple_perm_201] using hgG
    rcases hi_cases with rfl | rfl
    · exact absurd_p5 hG hfU hfV' hdisj' (fU 0) [(.v 0, .u 3, .u 1)]
        [.v 4, .v 3, .v 2, .v 1, .v 0, .u 1, .u 3, .u 2, .u 4, .u 5, .u 6] (by decide)
        (forall_mem_one hg_img) (by simp)
    · exact absurd_p5 hG hfU hfV' hdisj' (fU 0) [(.v 0, .u 3, .u 5)]
        [.v 4, .v 3, .v 2, .v 1, .v 0, .u 5, .u 3, .u 4, .u 2, .u 1, .u 0] (by decide)
        (forall_mem_one hg_img) (by simp)
  exact ⟨i, w, hi_cases, hwU, hwV, hg_perm⟩

private lemma card_E1Set_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(E1Set G fU fV) ≤ 1 := by
  by_contra hgt
  obtain ⟨g₁, hg₁, g₂, hg₂, hg₁₂⟩ := one_lt_card.mp (by omega : 1 < #(E1Set G fU fV))
  obtain ⟨i₁, w₁, hi₁, hw₁U, hw₁V, hg₁_eq⟩ := mem_E1Set_decomp hG hfU hfV hdisj hg₁
  obtain ⟨i₂, w₂, hi₂, hw₂U, hw₂V, hg₂_eq⟩ := mem_E1Set_decomp hG hfU hfV hdisj hg₂
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hg₁G : ({fU 3, fU i₁, w₁} : Finset V) ∈ G.edges := hg₁_eq ▸ mem_G_of_E1 hg₁
  have hg₂G : ({fU 3, fU i₂, w₂} : Finset V) ∈ G.edges := hg₂_eq ▸ mem_G_of_E1 hg₂
  have hi_ne : i₁ ≠ i₂ := fun h ↦ by
    subst h
    have h3i : (3 : Fin 7) ≠ i₁ := by rcases hi₁ with rfl | rfl <;> decide
    exact hg₁₂ (hg₁_eq.trans ((hG.isLinear.eq_of_pair_subset hg₁G hg₂G
      (hfU_inj.ne h3i) (by simp) (by simp) (by simp) (by simp)).trans hg₂_eq.symm))
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by
    subst h
    have h3w : fU 3 ≠ w₁ := fun heq ↦ hw₁U (heq ▸ mem_image_of_mem fU (mem_univ 3))
    exact hg₁₂ (hg₁_eq.trans ((hG.isLinear.eq_of_pair_subset hg₁G hg₂G h3w
      (by simp) (by simp) (by simp) (by simp)).trans hg₂_eq.symm))
  have mk_p4 : ∀ {a b : V} {ia ib : Fin 7},
      ({fU 3, fU ia, a} : Finset V) ∈ G.edges → ({fU 3, fU ib, b} : Finset V) ∈ G.edges →
      a ∉ univ.image fU → a ∉ univ.image fV → b ∉ univ.image fU → b ∉ univ.image fV →
      a ≠ b → ia = 1 → ib = 5 → False := fun {a b ia ib} ha hb haU haV hbU hbV hab hia hib ↦ by
    subst hia; subst hib
    exact absurd_p4 hG hfU hfV hdisj a b [(.u 3, .u 1, .w1), (.u 3, .u 5, .w2)]
      [.u 6, .u 4, .u 5, .w2, .u 3, .w1, .u 1, .u 0, .u 2] (by decide)
      (forall_mem_two (by simpa [evalTriple, evalTok] using ha)
        (by simpa [evalTriple, evalTok] using hb))
      (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
  · exact absurd rfl hi_ne
  · exact mk_p4 hg₁G hg₂G hw₁U hw₁V hw₂U hw₂V hw₁₂ rfl rfl
  · exact mk_p4 hg₂G hg₁G hw₂U hw₂V hw₁U hw₁V hw₁₂.symm rfl rfl
  · exact absurd rfl hi_ne

private lemma mem_Ev3Set_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hg : g ∈ Ev3Set G fU fV) :
    ∃ a b : Fin 7, a < b ∧ g = {fV 2, fU a, fU b} ∧
      pairInL14 a b = false ∧ g ∩ univ.image fU = {fU a, fU b} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hfV_inj := (isEmbed_iff.mp hfV).1
  rcases mem_filter.mp hg with ⟨hg_rem, hv2g⟩
  rcases mem_sdiff.mp hg_rem with ⟨hg_inc, hg_notFU⟩
  rcases mem_incEdgesSet_iff.mp hg_inc with ⟨hgG, ⟨x, hx⟩⟩
  rcases mem_inter.mp hx with ⟨hxg, hxS⟩
  obtain ⟨i, hi3, rfl⟩ := (mem_S_set_iff hfU_inj).mp hxS
  obtain ⟨y, hyv2, hyui, hg_eq⟩ :=
    exists_third_of_two_mem_edge hgG (ne_of_disjoint_UV hdisj i 2).symm hv2g hxg
  have hyV : y ∉ univ.image fV := fun hyV ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hyV
    have hj2 : j ≠ 2 := fun h ↦ hyv2 (congrArg fV h)
    have hV_edge : ∃ eV ∈ (loosePath 3 2).edges, ({fV j, fV 2} : Finset V) ⊆ eV.image fV := by
      rw [edges_loosePath_two]
      fin_cases j
      · exact ⟨{0, 1, 2}, by simp, by simp [insert_subset_iff]⟩
      · exact ⟨{0, 1, 2}, by simp, by simp⟩
      · exact absurd rfl hj2
      · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
      · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
    obtain ⟨eV, heV, hsub⟩ := hV_edge
    have heq := hG.isLinear.eq_of_pair_subset hgG ((isEmbed_iff.mp hfV).2.image_mem heV)
      (hfV_inj.ne hj2) (hg_eq ▸ by simp) hv2g (hsub (by simp)) (hsub (by simp))
    obtain ⟨k, _, hk⟩ := mem_image.mp (heq ▸ hxg)
    exact ne_of_disjoint_UV hdisj i k hk.symm
  have hyU : y ∈ univ.image fU := by
    by_contra hyU
    have hnd4 : ([fV 0, fV 1, fV 2, y] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hfV_inj.ne (by decide), hfV_inj.ne (by decide),
          fun h ↦ hyV (h ▸ mem_image_of_mem fV (mem_univ 0))⟩,
        ⟨hfV_inj.ne (by decide), fun h ↦ hyV (h ▸ mem_image_of_mem fV (mem_univ 1))⟩,
        fun h ↦ hyV (h ▸ mem_image_of_mem fV (mem_univ 2))⟩
    exact absurd_p5_of_prefix4_and_u hG hfU hnd4
      (disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 0)))
      (disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 1)))
      (disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 2)))
      hyU (edge_fV hfV (by rw [edges_loosePath_two]; decide)) hi3 (hg_eq ▸ hgG)
  obtain ⟨j, _, rfl⟩ := mem_image.mp hyU
  have hmk : ∀ {a b : Fin 7}, a < b → g = {fV 2, fU a, fU b} →
      ∃ a' b' : Fin 7, a' < b' ∧ g = {fV 2, fU a', fU b'} ∧
        pairInL14 a' b' = false ∧ g ∩ univ.image fU = {fU a', fU b'} :=
    fun {a b} hab hgab ↦ ⟨a, b, hab, hgab,
      pairInL14_false_of_edge hG.isLinear hfU hgG hg_notFU (ne_of_lt hab)
        (hgab ▸ by simp) (hgab ▸ by simp), by
      ext z; rw [hgab, mem_inter]; simp only [mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hzU⟩ ↦ hz.elim (fun h ↦ absurd (h ▸ hzU) (by
          rw [mem_image]; rintro ⟨k, _, hk⟩; exact ne_of_disjoint_UV hdisj k 2 hk)) id,
        fun hz ↦ hz.elim (fun h ↦ ⟨Or.inr (Or.inl h), h ▸ mem_image_of_mem fU (mem_univ a)⟩)
          (fun h ↦ ⟨Or.inr (Or.inr h), h ▸ mem_image_of_mem fU (mem_univ b)⟩)⟩⟩
  rcases lt_or_gt_of_ne (fun h ↦ hyui (congrArg fU h.symm)) with hlt | hgt
  · exact hmk hlt (hg_eq.trans (triple_perm_021 (fV 2) (fU i) (fU j)))
  · exact hmk hgt hg_eq

private lemma card_Ev3Set_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(Ev3Set G fU fV) ≤ 3 := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hdisj_ev : (↑(Ev3Set G fU fV) : Set (Finset V)).PairwiseDisjoint (· ∩ univ.image fU) :=
    fun g₁ hg₁ g₂ hg₂ hne ↦ disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rcases mem_inter.mp hz₁ with ⟨hzg₁, hzU⟩
      rcases mem_inter.mp hz₂ with ⟨hzg₂, _⟩
      have hzv2 : z ≠ fV 2 := fun h ↦
        disjoint_left.mp hdisj hzU (h ▸ mem_image_of_mem fV (mem_univ 2))
      exact hne (hG.isLinear.eq_of_pair_subset (mem_G_of_Ev3 hg₁) (mem_G_of_Ev3 hg₂)
        hzv2 hzg₁ (mem_filter.mp hg₁).2 hzg₂ (mem_filter.mp hg₂).2)
  have hsum : ∑ g ∈ Ev3Set G fU fV, #(g ∩ univ.image fU) = 2 * #(Ev3Set G fU fV) := by
    have hconst : ∀ g ∈ Ev3Set G fU fV, #(g ∩ univ.image fU) = 2 := fun g hg ↦ by
      obtain ⟨a, b, hab, _, _, heq⟩ := mem_Ev3Set_decomp hG hfU hfV hdisj hg
      rw [heq, card_pair (hfU_inj.ne (ne_of_lt hab))]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
  have hle : #(Ev3Set G fU fV) * 2 ≤ #(univ.image fU) := by
    rw [mul_comm, ← hsum, ← card_biUnion hdisj_ev]
    exact card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
  rw [card_image_of_injective _ hfU_inj, card_fin] at hle
  omega

private lemma card_Ev3Set_le_one_of_forall_mem {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {fU : Fin 7 → V} {fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {i : Fin 7} (hall : ∀ g ∈ Ev3Set G fU fV, fU i ∈ g) :
    #(Ev3Set G fU fV) ≤ 1 :=
  card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦
    hlin.eq_of_pair_subset (mem_G_of_Ev3 hg₁) (mem_G_of_Ev3 hg₂)
      (ne_of_disjoint_UV hdisj i 2) (hall g₁ hg₁) (mem_filter.mp hg₁).2
      (hall g₂ hg₂) (mem_filter.mp hg₂).2

private lemma card_Ev3Set_le_two_of_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (h04 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 0, fU 4} : Finset V) ⊆ h)
    (h26 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 2, fU 6} : Finset V) ⊆ h) :
    #(Ev3Set G fU fV) ≤ 2 := by
  let A1 := (Ev3Set G fU fV).filter (fU 1 ∈ ·)
  let A5 := (Ev3Set G fU fV).filter (fU 5 ∈ ·)
  have hsub : Ev3Set G fU fV ⊆ A1 ∪ A5 := fun h hh ↦ by
    obtain ⟨a, b, hab, hh_eq, hbad, _⟩ := mem_Ev3Set_decomp hG hfU hfV hdisj hh
    have hnot04 : ¬ (a = 0 ∧ b = 4) := by
      rintro ⟨rfl, rfl⟩; exact h04 h hh (hh_eq ▸ by simp)
    have hnot26 : ¬ (a = 2 ∧ b = 6) := by
      rintro ⟨rfl, rfl⟩; exact h26 h hh (hh_eq ▸ by simp)
    rcases fin7_pair_cases_avoid hab hbad hnot04 hnot26 with rfl | rfl | rfl | rfl <;>
      simp only [A1, A5, mem_union, mem_filter]
    · exact Or.inl ⟨hh, hh_eq ▸ by simp⟩
    · exact Or.inl ⟨hh, hh_eq ▸ by simp⟩
    · exact Or.inr ⟨hh, hh_eq ▸ by simp⟩
    · exact Or.inr ⟨hh, hh_eq ▸ by simp⟩
  have hle1 : #A1 ≤ 1 := card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦
    hG.isLinear.eq_of_pair_subset (mem_G_of_Ev3 (mem_filter.mp hg₁).1)
      (mem_G_of_Ev3 (mem_filter.mp hg₂).1) (ne_of_disjoint_UV hdisj 1 2)
      (mem_filter.mp hg₁).2 (mem_filter.mp (mem_filter.mp hg₁).1).2
      (mem_filter.mp hg₂).2 (mem_filter.mp (mem_filter.mp hg₂).1).2
  have hle5 : #A5 ≤ 1 := card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦
    hG.isLinear.eq_of_pair_subset (mem_G_of_Ev3 (mem_filter.mp hg₁).1)
      (mem_G_of_Ev3 (mem_filter.mp hg₂).1) (ne_of_disjoint_UV hdisj 5 2)
      (mem_filter.mp hg₁).2 (mem_filter.mp (mem_filter.mp hg₁).1).2
      (mem_filter.mp hg₂).2 (mem_filter.mp (mem_filter.mp hg₂).1).2
  have hu := (card_le_card hsub).trans (card_union_le A1 A5)
  omega

private def p5TailE2 (a b : Fin 7) : List Tok :=
  match a, b with
  | 0, 5 => [.v 4, .v 3, .v 2, .v 1, .v 0, .u 0, .u 5, .u 6, .u 4, .u 3, .u 2]
  | 1, 4 => [.v 4, .v 3, .v 2, .v 1, .v 0, .u 1, .u 4, .u 5, .u 6, .u 3, .u 0]
  | 1, 5 => [.v 4, .v 3, .v 2, .v 1, .v 0, .u 1, .u 5, .u 6, .u 4, .u 3, .u 2]
  | 1, 6 => [.v 4, .v 3, .v 2, .v 1, .v 0, .u 6, .u 1, .u 0, .u 2, .u 3, .u 4]
  | _, _ => [.v 4, .v 3, .v 2, .v 1, .v 0, .u 5, .u 2, .u 1, .u 0, .u 3, .u 6]

private def c4E2 (a b : Fin 7) : List Tok :=
  match a, b with
  | 0, 5 => [.u 0, .u 1, .u 2, .u 3, .u 4, .u 6, .u 5, .w1]
  | 1, 4 => [.u 1, .u 2, .u 0, .u 3, .u 6, .u 5, .u 4, .w1]
  | 1, 5 => [.u 1, .u 2, .u 0, .u 3, .u 6, .u 4, .u 5, .w1]
  | 1, 6 => [.u 6, .u 5, .u 4, .u 3, .u 2, .u 0, .u 1, .w1]
  | _, _ => [.u 5, .u 4, .u 6, .u 3, .u 0, .u 1, .u 2, .w1]

private lemma mem_E2Set_sdiff_E'Set_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hh : h ∈ E2Set G fU fV \ E'Set G fU fV) :
    h = {fU 1, fU 3, fU 5} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_sdiff.mp hh with ⟨hh2, hhnot⟩
  rcases mem_filter.mp hh2 with ⟨hh_rem, hnv2, hc2⟩
  rcases mem_sdiff.mp hh_rem with ⟨hh_inc, hh_notFU⟩
  have hhG := (mem_incEdgesSet_iff.mp hh_inc).1
  have hnot04 : ¬ ({fU 0, fU 4} : Finset V) ⊆ h :=
    fun hsub ↦ hhnot (mem_filter.mpr ⟨hh2, Or.inl hsub⟩)
  have hnot26 : ¬ ({fU 2, fU 6} : Finset V) ⊆ h :=
    fun hsub ↦ hhnot (mem_filter.mpr ⟨hh2, Or.inr hsub⟩)
  obtain ⟨a, b, hab, haS, hbS, hS_eq⟩ :=
    decomp_edge_inter_two_U (fun _ hz ↦ (mem_erase.mp hz).2) hc2
  obtain ⟨a', ha', haeq⟩ := (mem_S_set_iff hfU_inj).mp haS
  have ha3 : a ≠ 3 := (hfU_inj haeq).symm ▸ ha'
  obtain ⟨b', hb', hbeq⟩ := (mem_S_set_iff hfU_inj).mp hbS
  have hb3 : b ≠ 3 := (hfU_inj hbeq).symm ▸ hb'
  have ha_h : fU a ∈ h := (mem_inter.mp (hS_eq ▸ mem_insert_self _ _)).1
  have hb_h : fU b ∈ h := (mem_inter.mp (hS_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
  obtain ⟨w, hwa, hwb, h_eq⟩ :=
    exists_third_of_two_mem_edge hhG (hfU_inj.ne (ne_of_lt hab)) ha_h hb_h
  have hwS : w ∉ S_set fU := fun hw ↦ by
    have hm : w ∈ h ∩ S_set fU := mem_inter.mpr ⟨h_eq ▸ by simp, hw⟩
    dsimp only [S_set] at hm
    rw [hS_eq, mem_insert, mem_singleton] at hm; exact hm.elim hwa hwb
  have hw_ne_v2 : w ≠ fV 2 := fun h ↦ hnv2 (h ▸ h_eq ▸ by simp)
  have h_perm : h = {fU a, fU b, w} := h_eq.trans (triple_perm_021 (fU a) (fU b) w)
  have hpair_bad := pairInL14_false_of_edge hG.isLinear hfU hhG hh_notFU (ne_of_lt hab) ha_h hb_h
  have hno04 : ¬ (a = 0 ∧ b = 4) := by
    rintro ⟨rfl, rfl⟩; exact hnot04 (h_perm ▸ by simp)
  have hno26 : ¬ (a = 2 ∧ b = 6) := by
    rintro ⟨rfl, rfl⟩; exact hnot26 (h_perm ▸ by simp)
  have hab_cases := fin7_e2_diff_cases hab ha3 hb3 hpair_bad hno04 hno26
  have hwU : w ∈ univ.image fU := by
    by_contra hwU
    by_cases hwV : w ∈ univ.image fV
    · obtain ⟨fV', hfV', hV'_eq, _, hfV'_0⟩ := p2_perm_to_zero hfV hwV hw_ne_v2
      have h_img : evalTriple fU fV' (fU 0) (fU 0) (.v 0, .u a, .u b) ∈ G.edges := by
        simpa [evalTriple, evalTok, hfV'_0, ← h_perm, triple_perm_201] using hhG
      have hok : p5Ok [(.v 0, .u a, .u b)] (p5TailE2 a b) = true := by
        rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide
      exact absurd_p5 hG hfU hfV' (hV'_eq ▸ hdisj) (fU 0) [(.v 0, .u a, .u b)]
        (p5TailE2 a b) hok (forall_mem_one h_img) (fun hw1 ↦ by
          exfalso
          rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [p5TailE2] at hw1)
    · have h_img : evalTriple fU fV w w (.u a, .u b, .w1) ∈ G.edges := by
        simpa [evalTriple, evalTok, ← h_perm] using hhG
      have hok : fourOk 8 [(.u a, .u b, .w1)] (c4E2 a b) = true := by
        rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide
      have hw2_not : Tok.w2 ∉ c4E2 a b := by
        rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [c4E2]
      exact absurd_c4 hG hfU hfV hdisj w w [(.u a, .u b, .w1)] (c4E2 a b) hok
        (forall_mem_one h_img)
        (fun _ ↦ ⟨hwU, hwV⟩) (fun h ↦ absurd h hw2_not) (fun _ h ↦ absurd h hw2_not)
  have hw_eq3 : w = fU 3 := by_contra fun hw3 ↦ hwS (mem_erase.mpr ⟨hw3, hwU⟩)
  subst hw_eq3
  have ha3_h : fU 3 ∈ h := h_perm ▸ by simp
  have hbad3a := pairInL14_false_of_edge hG.isLinear hfU hhG hh_notFU
    (hfU_inj.ne_iff.mp hwa).symm ha_h ha3_h
  have hbad3b := pairInL14_false_of_edge hG.isLinear hfU hhG hh_notFU
    (hfU_inj.ne_iff.mp hwb).symm hb_h ha3_h
  rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hbad3a (by decide)
  · exact absurd hbad3b (by decide)
  · exact h_perm.trans (triple_perm_021 (fU 1) (fU 3) (fU 5))
  · exact absurd hbad3b (by decide)
  · exact absurd hbad3a (by decide)

private lemma card_E'Set_le_two {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU) (fV : Fin 5 → V) :
    #(E'Set G fU fV) ≤ 2 := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  let B04 := (E'Set G fU fV).filter fun e ↦ ({fU 0, fU 4} : Finset V) ⊆ e
  let B26 := (E'Set G fU fV).filter fun e ↦ ({fU 2, fU 6} : Finset V) ⊆ e
  have hsub : E'Set G fU fV ⊆ B04 ∪ B26 := fun e he ↦
    (mem_filter.mp he).2.elim (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨he, h⟩))
      (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨he, h⟩))
  have h04 : #B04 ≤ 1 := card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦
    hlin.eq_of_pair_subset (mem_G_of_E' (mem_filter.mp h₁).1)
      (mem_G_of_E' (mem_filter.mp h₂).1) (hfU_inj.ne (by decide : (0 : Fin 7) ≠ 4))
      ((mem_filter.mp h₁).2 (by simp)) ((mem_filter.mp h₁).2 (by simp))
      ((mem_filter.mp h₂).2 (by simp)) ((mem_filter.mp h₂).2 (by simp))
  have h26 : #B26 ≤ 1 := card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦
    hlin.eq_of_pair_subset (mem_G_of_E' (mem_filter.mp h₁).1)
      (mem_G_of_E' (mem_filter.mp h₂).1) (hfU_inj.ne (by decide : (2 : Fin 7) ≠ 6))
      ((mem_filter.mp h₁).2 (by simp)) ((mem_filter.mp h₁).2 (by simp))
      ((mem_filter.mp h₂).2 (by simp)) ((mem_filter.mp h₂).2 (by simp))
  have hcard := (card_le_card hsub).trans (card_union_le B04 B26)
  omega

end PartitionAndBounds

/-! ### 3. Case Analysis on `#E'` -/

section CaseAnalysis

private lemma ev3_not_subset_pair {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {a b : Fin 7} (hab : a ≠ b) {w : V} (hw_ne_v2 : w ≠ fV 2)
    (heG : ({fU a, fU b, w} : Finset V) ∈ G.edges)
    {h : Finset V} (hh : h ∈ Ev3Set G fU fV) :
    ¬ ({fU a, fU b} : Finset V) ⊆ h := fun hsub ↦ by
  have heq := hlin.eq_of_pair_subset (mem_G_of_Ev3 hh) heG
    ((isEmbed_iff.mp hfU).1.ne hab) (hsub (by simp)) (hsub (by simp)) (by simp) (by simp)
  have hv2 : fV 2 ∈ ({fU a, fU b, w} : Finset V) := heq ▸ (mem_filter.mp hh).2
  simp only [mem_insert, mem_singleton] at hv2
  rcases hv2 with ha | hb | hw
  · exact ne_of_disjoint_UV hdisj a 2 ha.symm
  · exact ne_of_disjoint_UV hdisj b 2 hb.symm
  · exact hw_ne_v2 hw.symm

private lemma zero_four_edge_decomp {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} {e' : Finset V} (he' : e' ∈ E2Set G fU fV)
    (h04 : ({fU 0, fU 4} : Finset V) ⊆ e') :
    ∃ w : V, w ∉ univ.image fU ∧ w ≠ fV 2 ∧ e' = {fU 0, fU 4, w} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_filter.mp he' with ⟨he'_rem, hnv2, hc2⟩
  rcases mem_sdiff.mp he'_rem with ⟨he'_inc, he'_notFU⟩
  have he'G := (mem_incEdgesSet_iff.mp he'_inc).1
  obtain ⟨w, hw0, hw4, he'_eq⟩ := exists_third_of_two_mem_edge he'G
    (hfU_inj.ne (by decide : (0 : Fin 7) ≠ 4)) (h04 (by simp)) (h04 (by simp))
  have he'_perm : e' = {fU 0, fU 4, w} := he'_eq.trans (triple_perm_021 (fU 0) (fU 4) w)
  have hw_not_S : w ∉ S_set fU := fun hwS ↦ by
    have hsub : ({fU 0, fU 4, w} : Finset V) ⊆ e' ∩ S_set fU := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨h04 (by simp), (mem_S_set_iff hfU_inj).mpr ⟨0, by decide, rfl⟩⟩
      · exact mem_inter.mpr ⟨h04 (by simp), (mem_S_set_iff hfU_inj).mpr ⟨4, by decide, rfl⟩⟩
      · exact mem_inter.mpr ⟨he'_perm ▸ by simp, hwS⟩
    have hc3 : #({fU 0, fU 4, w} : Finset V) = 3 := by rw [← he'_perm]; exact G.edge_card e' he'G
    have hle := card_le_card hsub; omega
  have hwU : w ∉ univ.image fU := fun hwU ↦ by
    by_cases hw3 : w = fU 3
    · subst hw3
      have hbad := pairInL14_false_of_edge hlin hfU he'G he'_notFU (by decide : (0 : Fin 7) ≠ 3)
        (h04 (by simp)) (he'_perm ▸ by simp)
      exact absurd hbad (by decide)
    · exact hw_not_S (mem_erase.mpr ⟨hw3, hwU⟩)
  exact ⟨w, hwU, fun h ↦ hnv2 (h ▸ he'_perm ▸ by simp), he'_perm⟩

private lemma not_one_three_five_of_zero_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w : V} (hwU : w ∉ univ.image fU) (hw_ne_v2 : w ≠ fV 2)
    (he'G : ({fU 0, fU 4, w} : Finset V) ∈ G.edges) :
    ({fU 1, fU 3, fU 5} : Finset V) ∉ G.edges := by
  intro hhG
  by_cases hwV : w ∈ univ.image fV
  · obtain ⟨fV', hfV', hV'_eq, _, hfV'_0⟩ := p2_perm_to_zero hfV hwV hw_ne_v2
    exact absurd_p5 hG hfU hfV' (hV'_eq ▸ hdisj) (fU 0) [(.v 0, .u 0, .u 4), (.u 1, .u 3, .u 5)]
      [.v 4, .v 3, .v 2, .v 1, .v 0, .u 0, .u 4, .u 2, .u 3, .u 1, .u 5] (by decide)
      (forall_mem_two (by simpa [evalTriple, evalTok, hfV'_0, triple_perm_120] using he'G)
        (by simpa [evalTriple, evalTok] using hhG)) (by simp)
  · exact absurd_c4 hG hfU hfV hdisj w w [(.u 0, .u 4, .w1), (.u 1, .u 3, .u 5)]
      [.u 0, .u 2, .u 1, .u 3, .u 5, .u 6, .u 4, .w1] (by decide)
      (forall_mem_two (by simpa [evalTriple, evalTok] using he'G)
        (by simpa [evalTriple, evalTok] using hhG))
      (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (by simp)

private lemma e1_empty_of_zero_four_in_V {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w : V} (hwV : w ∈ univ.image fV) (hw_ne_v2 : w ≠ fV 2)
    (he'G : ({fU 0, fU 4, w} : Finset V) ∈ G.edges) :
    E1Set G fU fV = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  obtain ⟨i, w', hi, hw'U, hw'V, hg_eq⟩ := mem_E1Set_decomp hG hfU hfV hdisj hg
  have hgG : ({fU 3, fU i, w'} : Finset V) ∈ G.edges := hg_eq ▸ mem_G_of_E1 hg
  obtain ⟨fV', hfV', hV_eq, _, hfV'_0⟩ := p2_perm_to_zero hfV hwV hw_ne_v2
  have hdisj' : Disjoint (univ.image fU) (univ.image fV') := hV_eq ▸ hdisj
  have he'G' : evalTriple fU fV' w' w' (.v 0, .u 0, .u 4) ∈ G.edges := by
    simpa [evalTriple, evalTok, hfV'_0, triple_perm_120] using he'G
  rcases hi with rfl | rfl
  · exact absurd_p5 hG hfU hfV' hdisj' w' [(.v 0, .u 0, .u 4), (.u 3, .u 1, .w1)]
      [.v 4, .v 3, .v 2, .v 1, .v 0, .u 4, .u 0, .u 2, .u 1, .u 3, .w1] (by decide)
      (forall_mem_two he'G' (by simpa [evalTriple, evalTok] using hgG))
      (fun _ ↦ ⟨hw'U, hV_eq ▸ hw'V⟩)
  · exact absurd_p5 hG hfU hfV' hdisj' w' [(.v 0, .u 0, .u 4), (.u 3, .u 5, .w1)]
      [.v 4, .v 3, .v 2, .v 1, .v 0, .u 0, .u 4, .u 2, .u 3, .u 5, .w1] (by decide)
      (forall_mem_two he'G' (by simpa [evalTriple, evalTok] using hgG))
      (fun _ ↦ ⟨hw'U, hV_eq ▸ hw'V⟩)

private lemma case_zero_E' {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hE' : E'Set G fU fV = ∅) : False := by
  have h5 := five_le_card_remSet hG hfU
  rw [card_remSet_eq hG.isLinear hfU fV] at h5
  have hEv3 := card_Ev3Set_le_three hG hfU hfV hdisj
  have hE1 := card_E1Set_le_one hG hfU hfV hdisj
  have hE2_sub : E2Set G fU fV ⊆ {{fU 1, fU 3, fU 5}} := fun h hh ↦
    mem_singleton.mpr (mem_E2Set_sdiff_E'Set_eq hG hfU hfV hdisj
      (mem_sdiff.mpr ⟨hh, hE' ▸ notMem_empty h⟩))
  have hE2 : #(E2Set G fU fV) ≤ 1 := (card_le_card hE2_sub).trans (by simp)
  have h12 : #(E1Set G fU fV) + #(E2Set G fU fV) ≤ 1 := by
    by_cases he1 : E1Set G fU fV = ∅
    · rw [he1, card_empty]; omega
    · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr he1
      obtain ⟨i, w, hi, hwU, _, hg_eq⟩ := mem_E1Set_decomp hG hfU hfV hdisj hg
      have he2 : E2Set G fU fV = ∅ := eq_empty_of_forall_notMem fun h hh ↦ by
        have hh_eq := mem_singleton.mp (hE2_sub hh)
        have hfU_inj := (isEmbed_iff.mp hfU).1
        have h3i : (3 : Fin 7) ≠ i := by rcases hi with rfl | rfl <;> decide
        have hne : g ≠ h := fun heq ↦ hwU (by
          have hw_mem : w ∈ h := heq ▸ hg_eq ▸ by simp
          rw [hh_eq] at hw_mem; simp only [mem_insert, mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl <;> exact mem_image_of_mem fU (mem_univ _))
        refine hne (hG.isLinear.eq_of_pair_subset (mem_G_of_E1 hg) (mem_G_of_E2 hh)
          (hfU_inj.ne h3i) (hg_eq ▸ by simp) (hg_eq ▸ by simp) (hh_eq ▸ by simp) ?_)
        rcases hi with rfl | rfl <;> rw [hh_eq] <;> simp
      rw [he2, card_empty]; omega
  omega

private lemma e1_w_eq_of_zero_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w : V} (hwU : w ∉ univ.image fU) (hwV : w ∉ univ.image fV)
    (he'G : ({fU 0, fU 4, w} : Finset V) ∈ G.edges)
    {g : Finset V} (hg : g ∈ E1Set G fU fV) :
    g = {fU 1, fU 3, w} ∨ g = {fU 3, fU 5, w} := by
  obtain ⟨i, w', hi, hw'U, hw'V, hg_eq⟩ := mem_E1Set_decomp hG hfU hfV hdisj hg
  have hgG : ({fU 3, fU i, w'} : Finset V) ∈ G.edges := hg_eq ▸ mem_G_of_E1 hg
  have hw_eq : w' = w := by
    by_contra hne
    rcases hi with rfl | rfl
    · exact absurd_p4 hG hfU hfV hdisj w w' [(.u 0, .u 4, .w1), (.u 3, .u 1, .w2)]
        [.w2, .u 3, .u 1, .u 2, .u 0, .w1, .u 4, .u 5, .u 6] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok] using he'G)
          (by simpa [evalTriple, evalTok] using hgG))
        (fun _ ↦ ⟨hwU, hwV⟩) (fun _ ↦ ⟨hw'U, hw'V⟩) (fun _ _ h ↦ hne h.symm)
    · exact absurd_p4 hG hfU hfV hdisj w w' [(.u 0, .u 4, .w1), (.u 3, .u 5, .w2)]
        [.w2, .u 3, .u 5, .u 6, .u 4, .w1, .u 0, .u 1, .u 2] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok] using he'G)
          (by simpa [evalTriple, evalTok] using hgG))
        (fun _ ↦ ⟨hwU, hwV⟩) (fun _ ↦ ⟨hw'U, hw'V⟩) (fun _ _ h ↦ hne h.symm)
  rw [hg_eq, hw_eq]
  rcases hi with rfl | rfl
  · exact Or.inl (insert_comm (fU 3) (fU 1) {w})
  · exact Or.inr rfl

private lemma case_one_E'_of_zero_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e' : Finset V} (hE'_eq : E'Set G fU fV = {e'})
    (h04 : ({fU 0, fU 4} : Finset V) ⊆ e') : False := by
  have he' : e' ∈ E2Set G fU fV := (mem_filter.mp (hE'_eq ▸ mem_singleton_self e')).1
  obtain ⟨w, hwU, hw_ne_v2, he'_eq⟩ := zero_four_edge_decomp hG.isLinear hfU he' h04
  have he'G : ({fU 0, fU 4, w} : Finset V) ∈ G.edges := he'_eq ▸ mem_G_of_E2 he'
  have hnot135 := not_one_three_five_of_zero_four hG hfU hfV hdisj hwU hw_ne_v2 he'G
  have hE2_eq : E2Set G fU fV = {e'} := eq_of_subset_of_card_le (fun h hh ↦ by
    by_cases hE' : h ∈ E'Set G fU fV
    · rwa [hE'_eq] at hE'
    · have hh_eq := mem_E2Set_sdiff_E'Set_eq hG hfU hfV hdisj (mem_sdiff.mpr ⟨hh, hE'⟩)
      exact absurd (hh_eq ▸ mem_G_of_E2 hh) hnot135)
    (by rw [card_singleton]; exact one_le_card.mpr ⟨e', he'⟩)
  have hE2_card : #(E2Set G fU fV) = 1 := by rw [hE2_eq, card_singleton]
  have h5 := five_le_card_remSet hG hfU
  rw [card_remSet_eq hG.isLinear hfU fV, hE2_card] at h5
  by_cases hwV : w ∈ univ.image fV
  · have he1 := e1_empty_of_zero_four_in_V hG hfU hfV hdisj hwV hw_ne_v2 he'G
    have hEv3 := card_Ev3Set_le_three hG hfU hfV hdisj
    rw [he1, card_empty] at h5; omega
  · by_cases he1 : E1Set G fU fV = ∅
    · have hEv3 := card_Ev3Set_le_three hG hfU hfV hdisj
      rw [he1, card_empty] at h5; omega
    · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr he1
      have hEv3_04 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 0, fU 4} : Finset V) ⊆ h := fun h hh ↦
        ev3_not_subset_pair hG.isLinear hfU hdisj (by decide : (0 : Fin 7) ≠ 4) hw_ne_v2 he'G hh
      have hEv3_26 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 2, fU 6} : Finset V) ⊆ h := fun h hh hsub ↦ by
        have hh_26 : ({fV 2, fU 2, fU 6} : Finset V) ∈ G.edges :=
          edge_eq_triple_of_mem (mem_G_of_Ev3 hh) (ne_of_disjoint_UV hdisj 2 2).symm
            (ne_of_disjoint_UV hdisj 6 2).symm ((isEmbed_iff.mp hfU).1.ne (by decide))
            (mem_filter.mp hh).2 (hsub (by simp)) (hsub (by simp)) ▸ mem_G_of_Ev3 hh
        rcases e1_w_eq_of_zero_four hG hfU hfV hdisj hwU hwV he'G hg with h1 | h5'
        · exact absurd_p5 hG hfU hfV hdisj w
            [(.v 2, .u 2, .u 6), (.u 0, .u 4, .w1), (.u 1, .u 3, .w1)]
            [.v 0, .v 1, .v 2, .u 2, .u 6, .u 5, .u 4, .u 0, .w1, .u 1, .u 3] (by decide)
            (forall_mem_three (by simpa [evalTriple, evalTok] using hh_26)
              (by simpa [evalTriple, evalTok] using he'G)
              (by simpa [evalTriple, evalTok] using h1 ▸ mem_G_of_E1 hg))
            (fun _ ↦ ⟨hwU, hwV⟩)
        · exact absurd_p5 hG hfU hfV hdisj w
            [(.v 2, .u 2, .u 6), (.u 0, .u 4, .w1), (.u 3, .u 5, .w1)]
            [.v 0, .v 1, .v 2, .u 6, .u 2, .u 1, .u 0, .u 4, .w1, .u 3, .u 5] (by decide)
            (forall_mem_three (by simpa [evalTriple, evalTok] using hh_26)
              (by simpa [evalTriple, evalTok] using he'G)
              (by simpa [evalTriple, evalTok] using h5' ▸ mem_G_of_E1 hg))
            (fun _ ↦ ⟨hwU, hwV⟩)
      have hEv3 := card_Ev3Set_le_two_of_avoid hG hfU hfV hdisj hEv3_04 hEv3_26
      have hE1 := card_E1Set_le_one hG hfU hfV hdisj
      omega

private lemma case_one_E' {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hcard : #(E'Set G fU fV) = 1) : False := by
  obtain ⟨e', he'_eq⟩ := card_eq_one.mp hcard
  have he' : e' ∈ E'Set G fU fV := he'_eq ▸ mem_singleton_self e'
  rcases (mem_filter.mp he').2 with h04 | h26
  · exact case_one_E'_of_zero_four hG hfU hfV hdisj he'_eq h04
  · exact case_one_E'_of_zero_four hG (isEmbed_graphL14_symm hfU) hfV
      (by rw [image_symmL14]; exact hdisj) (by rw [E'Set_symm]; exact he'_eq)
      (by rw [pair_symmL14_zero_four]; exact h26)

private lemma case_two_E'_of_one_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w : V} (hwU : w ∉ univ.image fU) (hwV : w ∉ univ.image fV)
    (he₁G : ({fU 0, fU 4, w} : Finset V) ∈ G.edges)
    (he₂G : ({fU 2, fU 6, w} : Finset V) ∈ G.edges)
    (hgG : ({fU 1, fU 3, w} : Finset V) ∈ G.edges)
    (hE2_card : #(E2Set G fU fV) = 2) : False := by
  have hw_ne_v2 : w ≠ fV 2 := fun h ↦ hwV (h ▸ mem_image_of_mem fV (mem_univ 2))
  have hall1 : ∀ h ∈ Ev3Set G fU fV, fU 1 ∈ h := fun h hh ↦ by
    obtain ⟨a, b, hab, hh_eq, hbad, _⟩ := mem_Ev3Set_decomp hG hfU hfV hdisj hh
    have hhG := mem_G_of_Ev3 hh
    have hne04 : ¬ (a = 0 ∧ b = 4) := fun ⟨h1, h2⟩ ↦
      ev3_not_subset_pair hG.isLinear hfU hdisj (by decide) hw_ne_v2 he₁G hh
        (h1 ▸ h2 ▸ hh_eq ▸ by simp)
    have hne26 : ¬ (a = 2 ∧ b = 6) := fun ⟨h1, h2⟩ ↦
      ev3_not_subset_pair hG.isLinear hfU hdisj (by decide) hw_ne_v2 he₂G hh
        (h1 ▸ h2 ▸ hh_eq ▸ by simp)
    have hne13 : ¬ (a = 1 ∧ b = 3) := fun ⟨h1, h2⟩ ↦
      ev3_not_subset_pair hG.isLinear hfU hdisj (by decide) hw_ne_v2 hgG hh
        (h1 ▸ h2 ▸ hh_eq ▸ by simp)
    have h05 : ¬ (a = 0 ∧ b = 5) := by
      rintro ⟨rfl, rfl⟩
      exact absurd_p5 hG hfU hfV hdisj w [(.v 2, .u 0, .u 5), (.u 1, .u 3, .w1)]
        [.v 0, .v 1, .v 2, .u 0, .u 5, .u 6, .u 4, .u 2, .u 3, .w1, .u 1] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok, ← hh_eq] using hhG)
          (by simpa [evalTriple, evalTok] using hgG)) (fun _ ↦ ⟨hwU, hwV⟩)
    have h25 : ¬ (a = 2 ∧ b = 5) := by
      rintro ⟨rfl, rfl⟩
      exact absurd_p5 hG hfU hfV hdisj w [(.v 2, .u 2, .u 5), (.u 1, .u 3, .w1)]
        [.v 0, .v 1, .v 2, .u 2, .u 5, .u 4, .u 6, .u 0, .u 3, .w1, .u 1] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok, ← hh_eq] using hhG)
          (by simpa [evalTriple, evalTok] using hgG)) (fun _ ↦ ⟨hwU, hwV⟩)
    have h35 : ¬ (a = 3 ∧ b = 5) := by
      rintro ⟨rfl, rfl⟩
      exact absurd_p5 hG hfU hfV hdisj w [(.v 2, .u 3, .u 5), (.u 0, .u 4, .w1)]
        [.v 0, .v 1, .v 2, .u 3, .u 5, .u 6, .u 4, .w1, .u 0, .u 1, .u 2] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok, ← hh_eq] using hhG)
          (by simpa [evalTriple, evalTok] using he₁G)) (fun _ ↦ ⟨hwU, hwV⟩)
    have ha1 : a = 1 := fin7_case2_ev3_a_eq_one hab hbad hne04 hne26 hne13 h05 h25 h35
    subst ha1; rw [hh_eq]; simp
  have hEv3 := card_Ev3Set_le_one_of_forall_mem hG.isLinear hdisj hall1
  have hE1 := card_E1Set_le_one hG hfU hfV hdisj
  have h5 := five_le_card_remSet hG hfU
  rw [card_remSet_eq hG.isLinear hfU fV, hE2_card] at h5
  omega

private lemma case_two_E' {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : graphL14.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hcard : #(E'Set G fU fV) = 2) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := one_lt_card.mp (by omega : 1 < #(E'Set G fU fV))
  have get_04_26 : ∀ {a b : Finset V}, a ∈ E'Set G fU fV → b ∈ E'Set G fU fV → a ≠ b →
      (({fU 0, fU 4} : Finset V) ⊆ a ∧ ({fU 2, fU 6} : Finset V) ⊆ b) ∨
      (({fU 0, fU 4} : Finset V) ⊆ b ∧ ({fU 2, fU 6} : Finset V) ⊆ a) := fun {a b} ha hb hab ↦ by
    rcases (mem_filter.mp ha).2 with ha04 | ha26 <;>
      rcases (mem_filter.mp hb).2 with hb04 | hb26
    · exact absurd (hG.isLinear.eq_of_pair_subset (mem_G_of_E' ha) (mem_G_of_E' hb)
        (hfU_inj.ne (by decide : (0 : Fin 7) ≠ 4))
        (ha04 (by simp)) (ha04 (by simp)) (hb04 (by simp)) (hb04 (by simp))) hab
    · exact Or.inl ⟨ha04, hb26⟩
    · exact Or.inr ⟨hb04, ha26⟩
    · exact absurd (hG.isLinear.eq_of_pair_subset (mem_G_of_E' ha) (mem_G_of_E' hb)
        (hfU_inj.ne (by decide : (2 : Fin 7) ≠ 6))
        (ha26 (by simp)) (ha26 (by simp)) (hb26 (by simp)) (hb26 (by simp))) hab
  obtain ⟨e04, he04, h04, e26, he26, h26⟩ :
      ∃ e04 ∈ E'Set G fU fV, ({fU 0, fU 4} : Finset V) ⊆ e04 ∧
      ∃ e26 ∈ E'Set G fU fV, ({fU 2, fU 6} : Finset V) ⊆ e26 :=
    (get_04_26 he₁ he₂ he₁₂).elim
      (fun ⟨h1, h2⟩ ↦ ⟨e₁, he₁, h1, e₂, he₂, h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨e₂, he₂, h1, e₁, he₁, h2⟩)
  obtain ⟨w₁, hw₁U, hw₁_ne_v2, he04_eq⟩ :=
    zero_four_edge_decomp hG.isLinear hfU (mem_filter.mp he04).1 h04
  obtain ⟨w₂, hw₂U', hw₂_ne_v2, he26_eq'⟩ :=
    zero_four_edge_decomp hG.isLinear (isEmbed_graphL14_symm hfU)
      (mem_filter.mp (E'Set_symm G fU fV ▸ he26)).1
      (by rw [pair_symmL14_zero_four]; exact h26)
  have hw₂U : w₂ ∉ univ.image fU := by rwa [image_symmL14] at hw₂U'
  have he26_eq : e26 = {fU 2, fU 6, w₂} := by
    rw [he26_eq']; change ({fU 6, fU 2, w₂} : Finset V) = {fU 2, fU 6, w₂}; rw [insert_comm]
  have he₁G : ({fU 0, fU 4, w₁} : Finset V) ∈ G.edges := he04_eq ▸ mem_G_of_E' he04
  have he₂G : ({fU 2, fU 6, w₂} : Finset V) ∈ G.edges := he26_eq ▸ mem_G_of_E' he26
  have hnot135 := not_one_three_five_of_zero_four hG hfU hfV hdisj hw₁U hw₁_ne_v2 he₁G
  have hE2_eq : E2Set G fU fV = E'Set G fU fV := eq_of_subset_of_card_le (fun h hh ↦ by
    by_contra hE'
    have hh_eq := mem_E2Set_sdiff_E'Set_eq hG hfU hfV hdisj (mem_sdiff.mpr ⟨hh, hE'⟩)
    exact hnot135 (hh_eq ▸ mem_G_of_E2 hh)) (card_le_card (filter_subset _ _))
  have hE2_card : #(E2Set G fU fV) = 2 := by rw [hE2_eq, hcard]
  have h5 := five_le_card_remSet hG hfU
  rw [card_remSet_eq hG.isLinear hfU fV, hE2_card] at h5
  have hEv3_04 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 0, fU 4} : Finset V) ⊆ h := fun h hh ↦
    ev3_not_subset_pair hG.isLinear hfU hdisj (by decide) hw₁_ne_v2 he₁G hh
  have hEv3_26 : ∀ h ∈ Ev3Set G fU fV, ¬ ({fU 2, fU 6} : Finset V) ⊆ h := fun h hh ↦
    ev3_not_subset_pair hG.isLinear hfU hdisj (by decide) hw₂_ne_v2 he₂G hh
  have hEv3_le2 := card_Ev3Set_le_two_of_avoid hG hfU hfV hdisj hEv3_04 hEv3_26
  by_cases hw₁V : w₁ ∈ univ.image fV <;> by_cases hw₂V : w₂ ∈ univ.image fV
  · have he1 := e1_empty_of_zero_four_in_V hG hfU hfV hdisj hw₁V hw₁_ne_v2 he₁G
    rw [he1, card_empty] at h5; omega
  · obtain ⟨fV', hfV', hV_eq, _, hfV'_0⟩ := p2_perm_to_zero hfV hw₁V hw₁_ne_v2
    exact absurd_p5 hG hfU hfV' (hV_eq ▸ hdisj) w₂ [(.v 0, .u 0, .u 4), (.u 2, .u 6, .w1)]
      [.v 4, .v 3, .v 2, .v 1, .v 0, .u 0, .u 4, .u 5, .u 6, .u 2, .w1] (by decide)
      (forall_mem_two (by simpa [evalTriple, evalTok, hfV'_0, triple_perm_120] using he₁G)
        (by simpa [evalTriple, evalTok] using he₂G)) (fun _ ↦ ⟨hw₂U, hV_eq ▸ hw₂V⟩)
  · obtain ⟨fV', hfV', hV_eq, _, hfV'_0⟩ := p2_perm_to_zero hfV hw₂V hw₂_ne_v2
    exact absurd_p5 hG hfU hfV' (hV_eq ▸ hdisj) w₁ [(.u 0, .u 4, .w1), (.v 0, .u 2, .u 6)]
      [.v 4, .v 3, .v 2, .v 1, .v 0, .u 2, .u 6, .u 5, .u 4, .u 0, .w1] (by decide)
      (forall_mem_two (by simpa [evalTriple, evalTok] using he₁G)
        (by simpa [evalTriple, evalTok, hfV'_0, triple_perm_120] using he₂G))
      (fun _ ↦ ⟨hw₁U, hV_eq ▸ hw₁V⟩)
  · by_cases hw₁₂ : w₁ = w₂
    · subst hw₁₂
      by_cases he1 : E1Set G fU fV = ∅
      · rw [he1, card_empty] at h5; omega
      · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr he1
        have hgG := mem_G_of_E1 hg
        rcases e1_w_eq_of_zero_four hG hfU hfV hdisj hw₁U hw₁V he₁G hg with hg13 | hg35
        · exact case_two_E'_of_one_three hG hfU hfV hdisj hw₁U hw₁V he₁G he₂G
            (hg13 ▸ hgG) hE2_card
        · refine case_two_E'_of_one_three hG (isEmbed_graphL14_symm hfU) hfV
            (by rw [image_symmL14]; exact hdisj) hw₂U' hw₁V ?_ ?_ ?_
            (by rw [E2Set_symm]; exact hE2_card)
          · change ({fU 6, fU 2, w₁} : Finset V) ∈ G.edges; rw [insert_comm]; exact he₂G
          · change ({fU 4, fU 0, w₁} : Finset V) ∈ G.edges; rw [insert_comm]; exact he₁G
          · change ({fU 5, fU 3, w₁} : Finset V) ∈ G.edges; rw [insert_comm]; exact hg35 ▸ hgG
    · exact absurd_c4 hG hfU hfV hdisj w₁ w₂ [(.u 0, .u 4, .w1), (.u 2, .u 6, .w2)]
        [.u 0, .u 1, .u 2, .w2, .u 6, .u 5, .u 4, .w1] (by decide)
        (forall_mem_two (by simpa [evalTriple, evalTok] using he₁G)
          (by simpa [evalTriple, evalTok] using he₂G))
        (fun _ ↦ ⟨hw₁U, hw₁V⟩) (fun _ ↦ ⟨hw₂U, hw₂V⟩) (fun _ _ ↦ hw₁₂)

end CaseAnalysis

/-! ### 4. Main Lemma 3.9 Case (1) Theorems -/

/-- An extremal candidate `G` contains no vertex-disjoint copies of `L_{14}` (`graphL14`) and
`P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_graphL14_and_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : graphL14.IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := by
  intro hdisj
  have hle : #(E'Set G fU fV) ≤ 2 := card_E'Set_le_two hG.isLinear hfU fV
  rcases (by omega :
      #(E'Set G fU fV) = 0 ∨ #(E'Set G fU fV) = 1 ∨ #(E'Set G fU fV) = 2) with
    h0 | h1 | h2
  · exact case_zero_E' hG hfU hfV hdisj (card_eq_zero.mp h0)
  · exact case_one_E' hG hfU hfV hdisj h1
  · exact case_two_E' hG hfU hfV hdisj h2

private lemma isEmbed_and_image_subset_of_induce {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {F : UniformHypergraph 3 (Fin m)}
    (hconn : F.toHypergraph.IsConnected) {G : UniformHypergraph 3 V}
    {S : Finset V} {f : Fin m → V} (hf : F.IsEmbed (G.induce S) f) :
    F.IsEmbed G f ∧ Finset.univ.image f ⊆ S := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine ⟨isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp (hhom.image_mem he)).1⟩, fun v hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) i
  obtain ⟨e, heF, hi⟩ := exists_mem_edges_of_ne_of_isConnected hconn hij
  exact (mem_induce_edges_iff.mp (hhom.image_mem heF)).2 (mem_image_of_mem f hi)

/-- Induced-subhypergraph avoidance for `L_{14}` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `graphL14` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_graphL14_and_p2_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ (graphL14.Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL14 hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_graphL14_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end Papers.arxiv_2601_19068

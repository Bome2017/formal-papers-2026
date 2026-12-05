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

public import Papers.arxiv_2601_19068.InducedP3L14
public import Papers.arxiv_2601_19068.SmallGraphCenters

/-!
# Disjoint `L_{11}` and `P_2` Avoidance in Extremal Candidates (Lemma 3.9, Case 2)

Formalization of Case (2) (`U = L_{11}`) of Lemma 3.9 (`\label{I3P2}`, `main.tex:799–868`) under
standard Lean axioms: an extremal candidate `G` contains no vertex-disjoint copies of `graphL11`
and `loosePath 3 2` (`P_2`).

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_graphL11_and_p2`:
  if `fU : Fin 8 → V` embeds `graphL11` and `fV : Fin 5 → V` embeds `loosePath 3 2` in an
  extremal candidate `G`, then their images are not disjoint.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_graphL11_and_p2_of_disjoint`:
  induced-subhypergraph avoidance corollary on disjoint vertex subsets `U_set` and `V_set`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`), lines 799–868 (`\label{I3P2}`,
  Case `(2) U = L_{11}`): `IsExtremalCandidate.not_embeds_disjoint_graphL11_and_p2` and
  `IsExtremalCandidate.not_embeds_graphL11_and_p2_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Sequence Contradiction Builders, Witness Evaluators, and `L_{11}` Symmetries -/

section WitnessHelpers

private lemma not_p5_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    (L : List V) (hlen : L.length = 11) (hnd : L.Nodup)
    (hedges : ∀ j : Fin 5, ({L[2 * j.1]'(by omega), L[2 * j.1 + 1]'(by omega),
      L[2 * j.1 + 2]'(by omega)} : Finset V) ∈ G.edges) : False :=
  hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨fun i ↦ L[i.1]'(by omega), (isLinearPathSeq_def G 5 _).mpr
      ⟨fun_inj_of_nodup hlen hnd, fun j ↦ hedges j⟩⟩

private lemma not_disj_p4_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (L : List V) (hlen : L.length = 9) (hnd : L.Nodup)
    (hdisjL : ∀ x ∈ L, x ∉ univ.image fV)
    (hedges : ∀ j : Fin 4, ({L[2 * j.1]'(by omega), L[2 * j.1 + 1]'(by omega),
      L[2 * j.1 + 2]'(by omega)} : Finset V) ∈ G.edges) : False := by
  let fP : Fin 9 → V := fun i ↦ L[i.1]'(by omega)
  have hdisjP : Disjoint (univ.image fP) (univ.image fV) :=
    disjoint_left.mpr fun _ hzP hzV ↦ by
      rcases mem_image.mp hzP with ⟨i, _, rfl⟩
      exact hdisjL _ (List.getElem_mem (by omega)) hzV
  refine hG.not_embeds_disjoint_p4_and_p2 (isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd,
    isHom_iff.mpr fun e he ↦ ?_⟩) hfV hdisjP
  rw [edges_loosePath_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [fP, image_insert] using hedges 0
  · simpa [fP, image_insert] using hedges 1
  · simpa [fP, image_insert] using hedges 2
  · simpa [fP, image_insert] using hedges 3

private lemma not_disj_c4_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (L : List V) (hlen : L.length = 8) (hnd : L.Nodup)
    (hdisjL : ∀ x ∈ L, x ∉ univ.image fV)
    (hedges : ∀ j : Fin 4, ({L[2 * j.1]'(by omega), L[2 * j.1 + 1]'(by omega),
      L[(2 * j.1 + 2) % 8]'(by omega)} : Finset V) ∈ G.edges) : False := by
  let fC : Fin 8 → V := fun i ↦ L[i.1]'(by omega)
  have hdisjC : Disjoint (univ.image fC) (univ.image fV) :=
    disjoint_left.mpr fun _ hzC hzV ↦ by
      rcases mem_image.mp hzC with ⟨i, _, rfl⟩
      exact hdisjL _ (List.getElem_mem (by omega)) hzV
  refine hG.not_embeds_disjoint_c4_and_p2 (isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd,
    isHom_iff.mpr fun e he ↦ ?_⟩) hfV hdisjC
  rw [edges_looseCycle_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [fC, image_insert] using hedges 0
  · simpa [fC, image_insert] using hedges 1
  · simpa [fC, image_insert] using hedges 2
  · simpa [fC, image_insert] using hedges 3

private lemma not_disj_l14_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (L : List V) (hlen : L.length = 7) (hnd : L.Nodup)
    (hdisjL : ∀ x ∈ L, x ∉ univ.image fV)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[4]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges)
    (he3 : ({L[0]'(by omega), L[3]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges) :
    False := by
  let fL : Fin 7 → V := fun i ↦ L[i.1]'(by omega)
  have hdisjL' : Disjoint (univ.image fL) (univ.image fV) :=
    disjoint_left.mpr fun _ hzL hzV ↦ by
      rcases mem_image.mp hzL with ⟨i, _, rfl⟩
      exact hdisjL _ (List.getElem_mem (by omega)) hzV
  refine hG.not_embeds_disjoint_graphL14_and_p2 (isEmbed_iff.mpr ⟨fun_inj_of_nodup hlen hnd,
    isHom_iff.mpr fun e he ↦ ?_⟩) hfV hdisjL'
  rw [edges_graphL14] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [fL, image_insert] using he0
  · simpa [fL, image_insert] using he1
  · simpa [fL, image_insert] using he2
  · simpa [fL, image_insert] using he3

private inductive Tok
  | u (i : Fin 8)
  | v (j : Fin 5)
  | w1
  | w2
  deriving DecidableEq

private def evalTok {V : Type*} (fU : Fin 8 → V) (fV : Fin 5 → V) (w₁ w₂ : V) : Tok → V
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
  [(.u 0, .u 1, .u 2), (.u 2, .u 3, .u 4), (.u 0, .u 4, .u 5), (.u 0, .u 6, .u 7),
   (.v 0, .v 1, .v 2), (.v 2, .v 3, .v 4)]

private def tokEdgeOk (extra : List (Tok × Tok × Tok)) (a b c : Tok) : Bool :=
  (extra ++ baseTriples).any fun t ↦ sameTriple a b c t.1 t.2.1 t.2.2

private def evalTriple {V : Type*} [DecidableEq V] (fU : Fin 8 → V) (fV : Fin 5 → V)
    (w₁ w₂ : V) (t : Tok × Tok × Tok) : Finset V :=
  {evalTok fU fV w₁ w₂ t.1, evalTok fU fV w₁ w₂ t.2.1, evalTok fU fV w₁ w₂ t.2.2}

private lemma forall_mem_one {α : Type*} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := by simp [ha]

private lemma forall_mem_two {α : Type*} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := by simp [ha, hb]

private def isNotVTok : Tok → Bool
  | .v _ => false
  | _ => true

private def isUTok : Tok → Bool
  | .u _ => true
  | _ => false

private def p5Ok (extra : List (Tok × Tok × Tok)) (ts : List Tok) : Bool :=
  (ts.length == 11) && ts.Nodup &&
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

private def l14Ok (extra : List (Tok × Tok × Tok)) (ts : List Tok) : Bool :=
  (ts.length == 7) && ts.Nodup && ts.all isUTok &&
    match ts with
    | [a, b, c, d, e, f, g] =>
      tokEdgeOk extra a b c && tokEdgeOk extra c d e &&
        tokEdgeOk extra e f g && tokEdgeOk extra a d g
    | _ => false

private lemma map_evalTok_nodup {V : Type*} [DecidableEq V]
    {fU : Fin 8 → V} (hfU_inj : Function.Injective fU)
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
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU) {a b c : Fin 8}
    (h : ({a, b, c} : Finset (Fin 8)) ∈ graphL11.edges) :
    ({fU a, fU b, fU c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem h

private lemma edge_fV {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {a b c : Fin 5}
    (h : ({a, b, c} : Finset (Fin 5)) ∈ (loosePath 3 2).edges) :
    ({fV a, fV b, fV c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h

private lemma mem_edges_of_tokEdgeOk {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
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
    · exact edge_fU hfU (by rw [edges_graphL11]; simp)
    · exact edge_fU hfU (by rw [edges_graphL11]; simp)
    · exact edge_fU hfU (by rw [edges_graphL11]; simp)
    · exact edge_fU hfU (by rw [edges_graphL11]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)

private lemma map_evalTok_notMem_V {V : Type*} [DecidableEq V]
    {fU : Fin 8 → V} {fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ : V} {ts : List Tok} (hnoV : ts.all isNotVTok = true)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV) :
    ∀ x ∈ ts.map (evalTok fU fV w₁ w₂), x ∉ univ.image fV := fun _ hx hxV ↦ by
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hnt := List.all_eq_true.mp hnoV t ht
  cases t with
  | u k => exact disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ k)) hxV
  | v _ => simp [isNotVTok] at hnt
  | w1 => exact (hw₁ ht).2 hxV
  | w2 => exact (hw₂ ht).2 hxV

private lemma absurd_p5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : p5Ok extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h12, hall⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = 11 := beq_iff_eq.mp hlenB
  let L := ts.map (evalTok fU fV w₁ w₂)
  refine not_p5_of_seq hG L (by simp [L, hlen])
    (map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw₁ hw₂ hw₁₂) fun j ↦ ?_
  have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
  have h0 : 2 * j.1 < ts.length := by have := j.2; omega
  have h1 : 2 * j.1 + 1 < ts.length := by have := j.2; omega
  have h2 : 2 * j.1 + 2 < ts.length := by have := j.2; omega
  rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at hj
  simpa [L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra hj

private lemma absurd_p4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : fourOk 9 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hnoV⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = 9 := beq_iff_eq.mp hlenB
  let L := ts.map (evalTok fU fV w₁ w₂)
  refine not_disj_p4_of_seq hG hfV L (by simp [L, hlen])
    (map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw₁ hw₂ hw₁₂)
    (map_evalTok_notMem_V hdisj hnoV hw₁ hw₂) fun j ↦ ?_
  have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
  have h0 : 2 * j.1 < ts.length := by have := j.2; omega
  have h1 : 2 * j.1 + 1 < ts.length := by have := j.2; omega
  have h2 : 2 * j.1 + 2 < ts.length := by have := j.2; omega
  rw [Nat.mod_eq_of_lt (by have := j.2; omega)] at hj
  rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at hj
  simpa [L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra hj

private lemma absurd_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : fourOk 8 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hnoV⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = 8 := beq_iff_eq.mp hlenB
  let L := ts.map (evalTok fU fV w₁ w₂)
  refine not_disj_c4_of_seq hG hfV L (by simp [L, hlen])
    (map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw₁ hw₂ hw₁₂)
    (map_evalTok_notMem_V hdisj hnoV hw₁ hw₂) fun j ↦ ?_
  have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
  have h0 : 2 * j.1 < ts.length := by have := j.2; omega
  have h1 : 2 * j.1 + 1 < ts.length := by have := j.2; omega
  have h2 : (2 * j.1 + 2) % 8 < ts.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
  rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at hj
  simpa [L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra hj

private lemma absurd_l14 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : l14Ok extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV (fU 0) (fU 0) t ∈ G.edges) : False := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hmatch⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hallU⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = 7 := beq_iff_eq.mp hlenB
  have hnoV : ts.all isNotVTok = true := List.all_eq_true.mpr fun t ht ↦ by
    have htU := List.all_eq_true.mp hallU t ht
    cases t <;> simp [isUTok, isNotVTok] at htU ⊢
  have hw₁ : Tok.w1 ∉ ts := fun h ↦ by
    have htU := List.all_eq_true.mp hallU .w1 h; simp [isUTok] at htU
  have hw₂ : Tok.w2 ∉ ts := fun h ↦ by
    have htU := List.all_eq_true.mp hallU .w2 h; simp [isUTok] at htU
  rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ts⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rcases Bool.and_eq_true_iff.mp hmatch with ⟨h012, he3⟩
  rcases Bool.and_eq_true_iff.mp h012 with ⟨h01, he2⟩
  rcases Bool.and_eq_true_iff.mp h01 with ⟨he0, he1⟩
  let ts' : List Tok := [a, b, c, d, e, f, g]
  let L := ts'.map (evalTok fU fV (fU 0) (fU 0))
  exact not_disj_l14_of_seq hG hfV L rfl
    (map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) (fun h ↦ absurd h hw₁) (fun h ↦ absurd h hw₂)
      (fun h _ ↦ absurd h hw₁))
    (map_evalTok_notMem_V hdisj hnoV (fun h ↦ absurd h hw₁) (fun h ↦ absurd h hw₂))
    (mem_edges_of_tokEdgeOk hfU hfV hextra he0) (mem_edges_of_tokEdgeOk hfU hfV hextra he1)
    (mem_edges_of_tokEdgeOk hfU hfV hextra he2) (mem_edges_of_tokEdgeOk hfU hfV hextra he3)

private def swap67 : Fin 8 → Fin 8 := ![0, 1, 2, 3, 4, 5, 7, 6]

private lemma isEmbed_graphL11_swap67 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU) :
    graphL11.IsEmbed G (fU ∘ swap67) := by
  refine isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfU).1.comp (by decide : Function.Injective swap67),
    isHom_iff.mpr fun e he ↦ ?_⟩
  rw [← image_image]
  refine (isEmbed_iff.mp hfU).2.image_mem ?_
  rw [edges_graphL11] at he ⊢
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma image_swap67 {V : Type*} [DecidableEq V] (fU : Fin 8 → V) :
    univ.image (fU ∘ swap67) = univ.image fU := by
  rw [← image_image, show (univ.image swap67 : Finset (Fin 8)) = univ by decide]

private def symmL11 : Fin 8 → Fin 8 := ![0, 5, 4, 3, 2, 1, 6, 7]

private lemma isEmbed_graphL11_symm {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU) :
    graphL11.IsEmbed G (fU ∘ symmL11) := by
  refine isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfU).1.comp (by decide : Function.Injective symmL11),
    isHom_iff.mpr fun e he ↦ ?_⟩
  rw [← image_image]
  refine (isEmbed_iff.mp hfU).2.image_mem ?_
  rw [edges_graphL11] at he ⊢
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma image_symmL11 {V : Type*} [DecidableEq V] (fU : Fin 8 → V) :
    univ.image (fU ∘ symmL11) = univ.image fU := by
  rw [← image_image, show (univ.image symmL11 : Finset (Fin 8)) = univ by decide]

end WitnessHelpers

/-! ### 2. `equivOfEmbed` Lift and `L_{11}`/`P_2` Connecting-Edge Dichotomy -/

section ConnectingBridge

private noncomputable def equivOfEmbedL11 {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) : Fin m ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun q ↦ by rcases mem_image.mp q.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩

private lemma equivOfEmbedL11_apply {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) (i : Fin m) :
    (equivOfEmbedL11 f hinj i : V) = f i := rfl

private lemma mapEquiv_edges_subset_restrictL11 {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {f : Fin m → V}
    (hf : F.IsEmbed G f) :
    (F.mapEquiv (equivOfEmbedL11 f (isEmbed_iff.mp hf).1)).edges ⊆
      (G.restrict (univ.image f)).edges := by
  intro e' he'
  rw [edges_mapEquiv] at he'; rcases mem_map.mp he' with ⟨e, heF, rfl⟩
  rw [mem_edges_restrict_iff]
  change (e.map _).map (Function.Embedding.subtype _) ∈ G.edges
  rw [Finset.map_map, Finset.map_eq_image]
  exact (isEmbed_iff.mp hf).2.image_mem heF

private lemma map_subtype_of_subsetL11 {V : Type*} [DecidableEq V] {s S : Finset V}
    (hs : s ⊆ S) :
    (s.subtype (· ∈ S)).map (Function.Embedding.subtype _) = s := by
  ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hws, rfl⟩ ↦ hws, fun hw ↦ ⟨w, hs hw, hw, rfl⟩⟩

private lemma edge_connects_L11_p2_cases {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges) (hneU : (e ∩ univ.image fU).Nonempty)
    (hneV : (e ∩ univ.image fV).Nonempty) (hnv2 : fV 2 ∉ e) :
    (#(e ∩ univ.image fU) = 2 ∧ #(e ∩ univ.image fV) = 1 ∧
      e ∩ univ.image fU = {fU 0, fU 3}) ∨
    (#(e ∩ univ.image fV) = 2 ∧ #(e ∩ univ.image fU) = 1 ∧
      ∀ u ∈ e ∩ univ.image fU, u = fU 0 ∨ u = fU 1 ∨ u = fU 5) := by
  let U_set := univ.image fU; let V_set := univ.image fV
  let φU := equivOfEmbedL11 fU (isEmbed_iff.mp hfU).1
  let φV := equivOfEmbedL11 fV (isEmbed_iff.mp hfV).1
  let U_sub := graphL11.mapEquiv φU; let V_sub := (loosePath 3 2).mapEquiv φV
  let hisoU := graphL11.isoMapEquiv φU; let hisoV := (loosePath 3 2).isoMapEquiv φV
  have hncU : ∀ (u : V) (hu : u ∈ U_set), u ∈ e → ¬ IsCenter U_sub ⟨u, hu⟩ :=
    fun u hu _ hc ↦ by
      have hc' : IsCenter graphL11 (φU.symm ⟨u, hu⟩) := by
        rw [← Iso.isCenter_iff hisoU]
        change IsCenter U_sub (hisoU (φU.symm ⟨u, hu⟩))
        rw [isoMapEquiv_apply, φU.apply_symm_apply]
        exact hc
      exact not_isCenter_graphL11 _ hc'
  have hncV : ∀ (v : V) (hv : v ∈ V_set), v ∈ e → ¬ IsCenter V_sub ⟨v, hv⟩ :=
    fun v hv hve hc ↦ by
      have hc' : IsCenter (loosePath 3 2) (φV.symm ⟨v, hv⟩) := by
        rw [← Iso.isCenter_iff hisoV]
        change IsCenter V_sub (hisoV (φV.symm ⟨v, hv⟩))
        rw [isoMapEquiv_apply, φV.apply_symm_apply]
        exact hc
      rw [isCenter_loosePath_two_iff] at hc'
      have hvv2 : v = fV 2 := by
        have h := congrArg (fun x ↦ (φV x).1) hc'
        rw [φV.apply_symm_apply] at h
        exact h.trans (equivOfEmbedL11_apply fV _ 2)
      exact hnv2 (hvv2 ▸ hve)
  rcases edgeConnectsSubsets_subhypergraph_of_not_isCenter hG.isLinear hG.not_embeds_p5
      (mapEquiv_edges_subset_restrictL11 hfU) (mapEquiv_edges_subset_restrictL11 hfV)
      ((Iso.isConnected_iff hisoU).mp isConnected_graphL11)
      ((Iso.isConnected_iff hisoV).mp (isConnected_loosePath_three 2))
      ((edgeConnectsSubsets_def G U_set V_set e).mpr ⟨hdisj, heG, hneU, hneV⟩)
      hncU hncV with
    ⟨hcU, hcV, hcp, _⟩ | ⟨hcV, hcU, _, h2c⟩
  · refine Or.inl ⟨hcU, hcV, ?_⟩
    have heq_emb : hisoU.toEquiv.toEmbedding = φU.toEmbedding := by
      ext q; change (hisoU q).1 = (φU q).1
      rw [isoMapEquiv_apply]
    let p := ((e ∩ U_set).subtype (· ∈ U_set)).map φU.symm.toEmbedding
    have hp_map : p.map φU.toEmbedding = (e ∩ U_set).subtype (· ∈ U_set) := by
      ext q
      simp only [p, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨r, ⟨s, hs, hsq⟩, hr⟩ ↦ hr ▸ hsq ▸ (φU.apply_symm_apply s).symm ▸ hs,
        fun hq ↦ ⟨φU.symm q, ⟨q, hq, rfl⟩, φU.apply_symm_apply q⟩⟩
    have hcp' : p ∈ centerPairs graphL11 := by
      rw [mem_centerPairs_iff, ← Iso.isCenterPair_map_iff hisoU, heq_emb, hp_map]
      exact hcp
    rw [centerPairs_graphL11_eq, mem_singleton] at hcp'
    have hsub_eq : (e ∩ U_set).subtype (· ∈ U_set) = ({0, 3} : Finset (Fin 8)).map φU.toEmbedding :=
      hp_map.symm.trans (congrArg (Finset.map φU.toEmbedding) hcp')
    have hmap := congrArg (Finset.map (Function.Embedding.subtype (· ∈ U_set))) hsub_eq
    rw [map_subtype_of_subsetL11 inter_subset_right] at hmap
    have h0 : (φU 0 : V) = fU 0 := equivOfEmbedL11_apply fU _ 0
    have h3 : (φU 3 : V) = fU 3 := equivOfEmbedL11_apply fU _ 3
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
      Equiv.coe_toEmbedding, h0, h3] using hmap
  · refine Or.inr ⟨hcV, hcU, fun u hu ↦ ?_⟩
    rcases mem_inter.mp hu with ⟨hue, huU⟩
    have hk2 : IsKCenter graphL11 2 (φU.symm ⟨u, huU⟩) := by
      rw [← Iso.isKCenter_iff hisoU]
      change IsKCenter U_sub 2 (hisoU (φU.symm ⟨u, huU⟩))
      rw [isoMapEquiv_apply, φU.apply_symm_apply]
      exact h2c u huU hue
    have hmem : φU.symm ⟨u, huU⟩ ∈ twoCenters graphL11 := mem_twoCenters_iff.mpr hk2
    rw [twoCenters_graphL11_eq, mem_insert, mem_insert, mem_singleton] at hmem
    have hu_eq : u = fU (φU.symm ⟨u, huU⟩) :=
      (congrArg Subtype.val (φU.apply_symm_apply ⟨u, huU⟩)).symm.trans
        (equivOfEmbedL11_apply fU _ _)
    rcases hmem with h | h | h <;> rw [hu_eq, h] <;> simp

end ConnectingBridge

/-! ### 3. Step 2–3: Analyzing `S = {u₇, u₈}` and Fixing `h = {u₈, u₃, v₃}` -/

section StepS

private lemma step3a_aux_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hhG : h ∈ G.edges) (h6 : fU 6 ∈ h) (h7 : fU 7 ∉ h)
    (hdisjV : Disjoint h (univ.image fV)) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have h067 : ({fU 0, fU 6, fU 7} : Finset V) ∈ G.edges :=
    edge_fU hfU (by rw [edges_graphL11]; simp)
  have h0 : fU 0 ∉ h := fun h0h ↦
    h7 <| (hG.isLinear.eq_of_pair_subset hhG h067 (hfU_inj.ne (by decide))
      h0h h6 (by simp) (by simp)) ▸ by simp
  obtain ⟨y, z, hyz, hyz_eq⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem h6, G.edge_card h hhG] : #(h.erase (fU 6)) = 2)
  have hy_m : y ∈ h.erase (fU 6) := hyz_eq ▸ mem_insert_self y {z}
  have hz_m : z ∈ h.erase (fU 6) := hyz_eq ▸ mem_insert_of_mem (mem_singleton_self z)
  have hh_eq : h = {fU 6, y, z} := (insert_erase h6).symm.trans (by rw [hyz_eq])
  have hy_h : y ∈ h := mem_of_mem_erase hy_m
  have hz_h : z ∈ h := mem_of_mem_erase hz_m
  have hyV : y ∉ univ.image fV := disjoint_left.mp hdisjV hy_h
  have hzV : z ∉ univ.image fV := disjoint_left.mp hdisjV hz_h
  have aux_one : ∀ {a b : V}, a ∈ univ.image fU → b ∉ univ.image fU → b ∉ univ.image fV →
      ({fU 6, a, b} : Finset V) ∈ G.edges → a ≠ fU 0 → a ≠ fU 6 → a ≠ fU 7 → False :=
    fun {a b} haU hbU hbV heG ha0 ha6 ha7 ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp haU
      have hi0 : i ≠ 0 := fun hi ↦ ha0 (congrArg fU hi)
      have hi6 : i ≠ 6 := fun hi ↦ ha6 (congrArg fU hi)
      have hi7 : i ≠ 7 := fun hi ↦ ha7 (congrArg fU hi)
      have hex : evalTriple fU fV b b (.u 6, .u i, .w1) ∈ G.edges := by
        simpa [evalTriple, evalTok] using heG
      fin_cases i
      · exact absurd rfl hi0
      · exact absurd_p4 hG hfU hfV hdisj b b [(.u 6, .u 1, .w1)]
          [.u 2, .u 3, .u 4, .u 5, .u 0, .u 7, .u 6, .u 1, .w1] (by decide)
          (forall_mem_one hex) (fun _ ↦ ⟨hbU, hbV⟩) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · exact absurd_c4 hG hfU hfV hdisj b b [(.u 6, .u 2, .w1)]
          [.u 2, .u 3, .u 4, .u 5, .u 0, .u 7, .u 6, .w1] (by decide)
          (forall_mem_one hex) (fun _ ↦ ⟨hbU, hbV⟩) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · exact absurd_c4 hG hfU hfV hdisj b b [(.u 6, .u 3, .w1)]
          [.u 0, .u 1, .u 2, .u 4, .u 3, .w1, .u 6, .u 7] (by decide)
          (forall_mem_one hex) (fun _ ↦ ⟨hbU, hbV⟩) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · exact absurd_c4 hG hfU hfV hdisj b b [(.u 6, .u 4, .w1)]
          [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6, .w1] (by decide)
          (forall_mem_one hex) (fun _ ↦ ⟨hbU, hbV⟩) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · exact absurd_p4 hG hfU hfV hdisj b b [(.u 6, .u 5, .w1)]
          [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6, .u 5, .w1] (by decide)
          (forall_mem_one hex) (fun _ ↦ ⟨hbU, hbV⟩) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      · exact absurd rfl hi6
      · exact absurd rfl hi7
  by_cases hyU : y ∈ univ.image fU <;> by_cases hzU : z ∈ univ.image fU
  · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨j₀, _, rfl⟩ := mem_image.mp hzU
    have aux_pair : ∀ (i j : Fin 8), i < j → i ≠ 0 → i ≠ 6 → i ≠ 7 → j ≠ 0 → j ≠ 6 → j ≠ 7 →
        ({fU 6, fU i, fU j} : Finset V) ∈ G.edges → False :=
      fun i j hij hi0 hi6 hi7 hj0 hj6 hj7 heG ↦ by
        have hno : ∀ e₀ ∈ graphL11.edges, (6 : Fin 8) ∉ e₀ → ¬ (i ∈ e₀ ∧ j ∈ e₀) :=
          fun e₀ he₀ h6n ⟨hi, hj⟩ ↦ by
            have he_eq := hG.isLinear.eq_of_pair_subset heG
              ((isEmbed_iff.mp hfU).2.image_mem he₀) (hfU_inj.ne (ne_of_lt hij))
              (by simp) (by simp) (mem_image_of_mem fU hi) (mem_image_of_mem fU hj)
            have h6_in : fU 6 ∈ e₀.image fU := he_eq ▸ by simp
            rcases mem_image.mp h6_in with ⟨k, hk, hkf⟩
            exact h6n (hfU_inj hkf ▸ hk)
        have mk_l14 : ∀ ts : List (Tok), l14Ok [(.u 6, .u i, .u j)] ts = true → False :=
          fun ts hok ↦ absurd_l14 hG hfU hfV hdisj [(.u 6, .u i, .u j)] ts hok
            (forall_mem_one (by simpa [evalTriple, evalTok] using heG))
        have h_12 : ¬ (i ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 8))) :=
          hno {0, 1, 2} (by rw [edges_graphL11]; simp) (by decide)
        have h_234 : ¬ (i ∈ ({2, 3, 4} : Finset (Fin 8)) ∧ j ∈ ({2, 3, 4} : Finset (Fin 8))) :=
          hno {2, 3, 4} (by rw [edges_graphL11]; simp) (by decide)
        have h_045 : ¬ (i ∈ ({0, 4, 5} : Finset (Fin 8)) ∧ j ∈ ({0, 4, 5} : Finset (Fin 8))) :=
          hno {0, 4, 5} (by rw [edges_graphL11]; simp) (by decide)
        fin_cases i <;> fin_cases j <;>
          first
            | exact absurd hij (by decide)
            | exact absurd rfl hi0
            | exact absurd rfl hi6
            | exact absurd rfl hj6
            | exact absurd rfl hj7
            | exact absurd ⟨by decide, by decide⟩ h_12
            | exact absurd ⟨by decide, by decide⟩ h_234
            | exact absurd ⟨by decide, by decide⟩ h_045
            | exact mk_l14 [.u 3, .u 4, .u 2, .u 1, .u 0, .u 7, .u 6] (by decide)
            | exact mk_l14 [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6] (by decide)
            | exact mk_l14 [.u 4, .u 3, .u 2, .u 0, .u 1, .u 6, .u 5] (by decide)
            | exact mk_l14 [.u 2, .u 3, .u 4, .u 5, .u 0, .u 7, .u 6] (by decide)
            | exact mk_l14 [.u 3, .u 2, .u 4, .u 5, .u 0, .u 7, .u 6] (by decide)
    have hi0 : i₀ ≠ 0 := fun hi ↦ h0 (hi ▸ hy_h)
    have hi6 : i₀ ≠ 6 := fun hi ↦ ne_of_mem_erase hy_m (congrArg fU hi)
    have hi7 : i₀ ≠ 7 := fun hi ↦ h7 (hi ▸ hy_h)
    have hj0 : j₀ ≠ 0 := fun hj ↦ h0 (hj ▸ hz_h)
    have hj6 : j₀ ≠ 6 := fun hj ↦ ne_of_mem_erase hz_m (congrArg fU hj)
    have hj7 : j₀ ≠ 7 := fun hj ↦ h7 (hj ▸ hz_h)
    rcases lt_or_gt_of_ne (fun h ↦ hyz (congrArg fU h)) with hlt | hgt
    · exact aux_pair i₀ j₀ hlt hi0 hi6 hi7 hj0 hj6 hj7 (hh_eq ▸ hhG)
    · exact aux_pair j₀ i₀ hgt hj0 hj6 hj7 hi0 hi6 hi7
        (triple_perm_021 (fU 6) (fU i₀) (fU j₀) ▸ hh_eq ▸ hhG)
  · exact aux_one hyU hzU hzV (hh_eq ▸ hhG) (fun h ↦ h0 (h ▸ hy_h))
      (ne_of_mem_erase hy_m) (fun h ↦ h7 (h ▸ hy_h))
  · exact aux_one hzU hyU hyV (triple_perm_021 (fU 6) y z ▸ hh_eq ▸ hhG)
      (fun h ↦ h0 (h ▸ hz_h)) (ne_of_mem_erase hz_m) (fun h ↦ h7 (h ▸ hz_h))
  · exact absurd_p4 hG hfU hfV hdisj y z [(.u 6, .w1, .w2)]
      [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6, .w1, .w2] (by decide)
      (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_eq] using hhG))
      (fun _ ↦ ⟨hyU, hyV⟩) (fun _ ↦ ⟨hzU, hzV⟩) (fun _ _ ↦ hyz)

private lemma step3a_inter_V_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hh : h ∈ incEdgesAt G {fU 6, fU 7} 1) :
    (h ∩ univ.image fV).Nonempty := by
  by_contra hnone
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
  rcases mem_incEdgesAt_iff.mp hh with ⟨hhG, hc1⟩
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  have hx_m : x ∈ h ∩ {fU 6, fU 7} := hx_eq ▸ mem_singleton_self x
  rcases mem_inter.mp hx_m with ⟨hx_h, hxS⟩
  have h67 : fU 6 ≠ fU 7 := (isEmbed_iff.mp hfU).1.ne (by decide)
  rcases mem_insert.mp hxS with rfl | hx7
  · have h7 : fU 7 ∉ h := fun h7h ↦ h67.symm <|
      mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨h7h, by simp⟩)
    exact step3a_aux_six hG hfU hfV hdisj hhG hx_h h7 hnone
  · rw [mem_singleton] at hx7; subst x
    have h6 : fU 6 ∉ h := fun h6h ↦ h67 <|
      mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨h6h, by simp⟩)
    exact step3a_aux_six hG (isEmbed_graphL11_swap67 hfU) hfV
      (by rw [image_swap67]; exact hdisj) hhG hx_h h6 hnone

private lemma step3b_mem_and_form {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hh : h ∈ incEdgesAt G {fU 6, fU 7} 1) :
    fV 2 ∈ h ∧
      ∃ (x : V) (i : Fin 8), (x = fU 6 ∨ x = fU 7) ∧ (i = 2 ∨ i = 3 ∨ i = 4) ∧
        h = {x, fV 2, fU i} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hneV := step3a_inter_V_nonempty hG hfU hfV hdisj hh
  rcases mem_incEdgesAt_iff.mp hh with ⟨hhG, hc1⟩
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  have hx_m : x ∈ h ∩ {fU 6, fU 7} := hx_eq ▸ mem_singleton_self x
  rcases mem_inter.mp hx_m with ⟨hx_h, hxS⟩
  have hx_cases : x = fU 6 ∨ x = fU 7 := by
    rcases mem_insert.mp hxS with rfl | h7
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp h7)
  have hxU : x ∈ univ.image fU := by
    rcases hx_cases with rfl | rfl <;> exact mem_image_of_mem fU (mem_univ _)
  have hx_notV : x ∉ univ.image fV := disjoint_left.mp hdisj hxU
  have hv2_mem : fV 2 ∈ h := by
    by_contra hv2_not
    rcases edge_connects_L11_p2_cases hG hfU hfV hdisj hhG
        ⟨x, mem_inter.mpr ⟨hx_h, hxU⟩⟩ hneV hv2_not with
      ⟨_, _, hU_eq⟩ | ⟨_, _, h2c⟩
    · have hx03 : x ∈ ({fU 0, fU 3} : Finset V) := hU_eq ▸ mem_inter.mpr ⟨hx_h, hxU⟩
      rcases hx_cases with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hx03 <;>
        rcases hx03 with h' | h' <;> exact absurd (hfU_inj h') (by decide)
    · have h015 := h2c x (mem_inter.mpr ⟨hx_h, hxU⟩)
      rcases hx_cases with rfl | rfl <;>
        rcases h015 with h' | h' | h' <;> exact absurd (hfU_inj h') (by decide)
  have hxv2 : x ≠ fV 2 := fun h' ↦ hx_notV (h' ▸ mem_image_of_mem fV (mem_univ 2))
  have hv2_other : ∀ v ∈ univ.image fV, v ∈ h → v = fV 2 := fun v hvV hvh ↦ by
    by_contra hne
    obtain ⟨j, _, rfl⟩ := mem_image.mp hvV
    have hj2 : j ≠ 2 := fun h' ↦ hne (congrArg fV h')
    have hV_notU : ∀ a b c : Fin 5, ({fV a, fV b, fV c} : Finset V) ≠ h := fun a b c heq ↦ by
      have hxm : x ∈ ({fV a, fV b, fV c} : Finset V) := heq ▸ hx_h
      simp only [mem_insert, mem_singleton] at hxm
      rcases hxm with rfl | rfl | rfl <;> exact hx_notV (mem_image_of_mem fV (mem_univ _))
    have he0 : ({fV 0, fV 1, fV 2} : Finset V) ∈ G.edges :=
      edge_fV hfV (by rw [edges_loosePath_two]; simp)
    have he1 : ({fV 2, fV 3, fV 4} : Finset V) ∈ G.edges :=
      edge_fV hfV (by rw [edges_loosePath_two]; simp)
    fin_cases j
    · exact hV_notU 0 1 2
        (hG.isLinear.eq_of_pair_subset he0 hhG hne (by simp) (by simp) hvh hv2_mem)
    · exact hV_notU 0 1 2
        (hG.isLinear.eq_of_pair_subset he0 hhG hne (by simp) (by simp) hvh hv2_mem)
    · exact absurd rfl hj2
    · exact hV_notU 2 3 4
        (hG.isLinear.eq_of_pair_subset he1 hhG hne (by simp) (by simp) hvh hv2_mem)
    · exact hV_notU 2 3 4
        (hG.isLinear.eq_of_pair_subset he1 hhG hne (by simp) (by simp) hvh hv2_mem)
  obtain ⟨u', hu'x, hu'v2, hh_eq⟩ := exists_third_of_two_mem_edge hhG hxv2 hx_h hv2_mem
  have hu'V : u' ∉ univ.image fV := fun hu' ↦
    hu'v2 (hv2_other u' hu' (hh_eq ▸ by simp))
  have hh_perm : h = {x, fV 2, u'} := hh_eq.trans (triple_perm_021 x (fV 2) u')
  have hu'U : u' ∈ univ.image fU := by
    by_contra hu'U
    rcases hx_cases with rfl | rfl
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.u 6, .v 2, .w1)]
        [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6, .w1, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.u 7, .v 2, .w1)]
        [.u 4, .u 3, .u 2, .u 1, .u 0, .u 6, .u 7, .w1, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu'U
  have hi67 : i ≠ 6 ∧ i ≠ 7 := by
    have h67 : fU 6 ≠ fU 7 := hfU_inj.ne (by decide)
    constructor <;> intro hi
    · subst hi
      rcases hx_cases with hx6 | hx7
      · exact hu'x hx6.symm
      · have h_in : fU 6 ∈ h ∩ {fU 6, fU 7} := mem_inter.mpr ⟨hh_perm ▸ by simp, by simp⟩
        rw [hx_eq, mem_singleton] at h_in
        exact h67 (h_in.trans hx7)
    · subst hi
      rcases hx_cases with hx6 | hx7
      · have h_in : fU 7 ∈ h ∩ {fU 6, fU 7} := mem_inter.mpr ⟨hh_perm ▸ by simp, by simp⟩
        rw [hx_eq, mem_singleton] at h_in
        exact h67.symm (h_in.trans hx6)
      · exact hu'x hx7.symm
  have hi0 : i ≠ 0 := fun hi ↦ by
    subst hi
    have h067 : ({fU 0, fU 6, fU 7} : Finset V) ∈ G.edges :=
      edge_fU hfU (by rw [edges_graphL11]; simp)
    have hne0x : fU 0 ≠ x := hu'x
    have hx067 : x ∈ ({fU 0, fU 6, fU 7} : Finset V) := by
      rcases hx_cases with rfl | rfl <;> simp
    have heq := hG.isLinear.eq_of_pair_subset hhG h067 hne0x
      (hh_perm ▸ by simp) (hh_perm ▸ by simp) (by simp) hx067
    have hv2_in : fV 2 ∈ ({fU 0, fU 6, fU 7} : Finset V) := heq ▸ hh_perm ▸ by simp
    simp only [mem_insert, mem_singleton] at hv2_in
    rcases hv2_in with h' | h' | h' <;>
      exact disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ _))
        (h' ▸ mem_image_of_mem fV (mem_univ 2))
  have hi1 : i ≠ 1 := fun hi ↦ by
    subst hi
    rcases hx_cases with rfl | rfl
    · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0) [(.u 6, .v 2, .u 1)]
        [.u 2, .u 3, .u 4, .u 5, .u 0, .u 7, .u 6, .u 1, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (by simp) (by simp) (by simp)
    · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .v 2, .u 1)]
        [.u 2, .u 3, .u 4, .u 5, .u 0, .u 6, .u 7, .u 1, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (by simp) (by simp) (by simp)
  have hi5 : i ≠ 5 := fun hi ↦ by
    subst hi
    rcases hx_cases with rfl | rfl
    · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0) [(.u 6, .v 2, .u 5)]
        [.u 4, .u 3, .u 2, .u 1, .u 0, .u 7, .u 6, .u 5, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (by simp) (by simp) (by simp)
    · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .v 2, .u 5)]
        [.u 4, .u 3, .u 2, .u 1, .u 0, .u 6, .u 7, .u 5, .v 2, .v 1, .v 0] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_perm] using hhG))
        (by simp) (by simp) (by simp)
  have hi234 : i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i
    · exact absurd rfl hi0
    · exact absurd rfl hi1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hi5
    · exact absurd rfl hi67.1
    · exact absurd rfl hi67.2
  exact ⟨hv2_mem, x, i, hx_cases, hi234, hh_perm⟩

private lemma step3c_exists_normalized {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    ∃ fU' : Fin 8 → V, graphL11.IsEmbed G fU' ∧
      Disjoint (univ.image fU') (univ.image fV) ∧
      ({fU' 7, fU' 2, fV 2} : Finset V) ∈ G.edges := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have h67 : fU 6 ≠ fU 7 := hfU_inj.ne (by decide)
  let S : Finset V := {fU 6, fU 7}
  have hS_card : #S = 2 := card_pair h67
  have hdense := hG.mul_card_le_incEdgesSet S
  rw [hS_card] at hdense
  have hE3 : incEdgesAt G S 3 = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
    have hc3 := (mem_incEdgesAt_iff.mp he).2
    have hle : #(e ∩ S) ≤ #S := card_le_card inter_subset_right
    omega
  have hE2_le : #(incEdgesAt G S 2) ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
    rcases mem_incEdgesAt_iff.mp he₁ with ⟨he₁G, hc₁⟩
    rcases mem_incEdgesAt_iff.mp he₂ with ⟨he₂G, hc₂⟩
    have hs₁ : S ⊆ e₁ := (eq_of_subset_of_card_le (inter_subset_right : e₁ ∩ S ⊆ S)
      (by rw [hc₁, hS_card])).symm.trans_subset inter_subset_left
    have hs₂ : S ⊆ e₂ := (eq_of_subset_of_card_le (inter_subset_right : e₂ ∩ S ⊆ S)
      (by rw [hc₂, hS_card])).symm.trans_subset inter_subset_left
    exact hG.isLinear.eq_of_pair_subset he₁G he₂G h67
      (hs₁ (by simp [S])) (hs₁ (by simp [S])) (hs₂ (by simp [S])) (hs₂ (by simp [S]))
  have hE1_ge : 2 ≤ #(incEdgesAt G S 1) := by
    have hpart := card_incEdgesSet_eq_add G S
    rw [hE3, card_empty] at hpart
    omega
  obtain ⟨h₁, hh₁, h₂, hh₂, hh₁₂⟩ := one_lt_card.mp (by omega : 1 < #(incEdgesAt G S 1))
  have hv2₁ := (step3b_mem_and_form hG hfU hfV hdisj hh₁).1
  have hv2₂ := (step3b_mem_and_form hG hfU hfV hdisj hh₂).1
  have hv2u3 : fV 2 ≠ fU 3 :=
    (disjoint_iff_ne.mp hdisj (fU 3) (mem_image_of_mem fU (mem_univ 3))
      (fV 2) (mem_image_of_mem fV (mem_univ 2))).symm
  have hex_not3 : ∃ h ∈ incEdgesAt G S 1, fU 3 ∉ h := by
    by_contra hnot
    push Not at hnot
    exact hh₁₂ (hG.isLinear.eq_of_pair_subset
      (mem_incEdgesAt_iff.mp hh₁).1 (mem_incEdgesAt_iff.mp hh₂).1 hv2u3
      hv2₁ (hnot h₁ hh₁) hv2₂ (hnot h₂ hh₂))
  obtain ⟨h, hh, hnot3⟩ := hex_not3
  obtain ⟨_, x, i, hx, hi234, hh_eq⟩ := step3b_mem_and_form hG hfU hfV hdisj hh
  have hi24 : i = 2 ∨ i = 4 := by
    rcases hi234 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (hh_eq ▸ by simp) hnot3
    · exact Or.inr rfl
  have hhG : ({x, fV 2, fU i} : Finset V) ∈ G.edges :=
    hh_eq ▸ (mem_incEdgesAt_iff.mp hh).1
  obtain ⟨fU₁, hfU₁, hdisj₁, hh₁_edge⟩ :
      ∃ fU₁ : Fin 8 → V, graphL11.IsEmbed G fU₁ ∧
        Disjoint (univ.image fU₁) (univ.image fV) ∧
        ({fU₁ 7, fV 2, fU₁ i} : Finset V) ∈ G.edges := by
    rcases hx with rfl | rfl
    · refine ⟨fU ∘ swap67, isEmbed_graphL11_swap67 hfU, by rw [image_swap67]; exact hdisj, ?_⟩
      change ({fU (swap67 7), fV 2, fU (swap67 i)} : Finset V) ∈ G.edges
      rw [show swap67 7 = 6 by decide,
        show swap67 i = i by rcases hi24 with rfl | rfl <;> decide]
      exact hhG
    · exact ⟨fU, hfU, hdisj, hhG⟩
  rcases hi24 with rfl | rfl
  · exact ⟨fU₁, hfU₁, hdisj₁, triple_perm_021 (fU₁ 7) (fU₁ 2) (fV 2) ▸ hh₁_edge⟩
  · refine ⟨fU₁ ∘ symmL11, isEmbed_graphL11_symm hfU₁,
      by rw [image_symmL11]; exact hdisj₁, ?_⟩
    have h7 : (fU₁ ∘ symmL11) 7 = fU₁ 7 := rfl
    have h2 : (fU₁ ∘ symmL11) 2 = fU₁ 4 := rfl
    rw [h7, h2]
    exact triple_perm_021 (fU₁ 7) (fU₁ 4) (fV 2) ▸ hh₁_edge

end StepS

/-! ### 4. Steps 4–6: Analyzing `T = {v₁, v₂, v₄, v₅}` and Deriving the Final `P_5` -/

section StepT

private lemma mem_T_iff {V : Type*} [DecidableEq V] {fV : Fin 5 → V}
    (hfV_inj : Function.Injective fV) {v : V} :
    v ∈ (univ.image fV).erase (fV 2) ↔ v = fV 0 ∨ v = fV 1 ∨ v = fV 3 ∨ v = fV 4 := by
  simp only [mem_erase, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hv2, j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hv2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact ⟨hfV_inj.ne (by decide), _, rfl⟩

private lemma inter_triple_T_eq_pair {V : Type*} [DecidableEq V] {fV : Fin 5 → V}
    (hfV_inj : Function.Injective fV) {a b : Fin 5} (ha : a ≠ 2) (hb : b ≠ 2) :
    ({fV a, fV b, fV 2} : Finset V) ∩ (univ.image fV).erase (fV 2) = {fV a, fV b} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
  refine ⟨fun ⟨hz, hz2, _⟩ ↦ hz.elim Or.inl (·.elim Or.inr (fun h ↦ absurd h hz2)), fun hz ↦ ?_⟩
  rcases hz with rfl | rfl
  · exact ⟨Or.inl rfl, hfV_inj.ne ha, mem_image_of_mem fV (mem_univ _)⟩
  · exact ⟨Or.inr (Or.inl rfl), hfV_inj.ne hb, mem_image_of_mem fV (mem_univ _)⟩

private lemma FT_subset_incEdgesAt_T_two {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) :
    ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V)) ⊆
      incEdgesAt G ((univ.image fV).erase (fV 2)) 2 := by
  have hfV_inj := (isEmbed_iff.mp hfV).1
  intro e he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · refine mem_incEdgesAt_iff.mpr ⟨edge_fV hfV (by rw [edges_loosePath_two]; simp), ?_⟩
    rw [inter_triple_T_eq_pair hfV_inj (by decide) (by decide),
      card_pair (hfV_inj.ne (by decide))]
  · refine mem_incEdgesAt_iff.mpr ⟨edge_fV hfV (by rw [edges_loosePath_two]; simp), ?_⟩
    rw [← triple_perm_120 (fV 2) (fV 3) (fV 4),
      inter_triple_T_eq_pair hfV_inj (by decide) (by decide),
      card_pair (hfV_inj.ne (by decide))]

private lemma not_v2_of_mem_sdiff_FT {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {e : Finset V} (he : e ∈ incEdgesSet G ((univ.image fV).erase (fV 2)) \
      ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V))) :
    fV 2 ∉ e := by
  intro hv2
  rcases mem_sdiff.mp he with ⟨he_inc, he_not⟩
  rcases mem_incEdgesSet_iff.mp he_inc with ⟨heG, t, ht⟩
  rcases mem_inter.mp ht with ⟨hte, htT⟩
  have hne : t ≠ fV 2 := ne_of_mem_erase htT
  have he0 : ({fV 0, fV 1, fV 2} : Finset V) ∈ G.edges :=
    edge_fV hfV (by rw [edges_loosePath_two]; simp)
  have he1 : ({fV 2, fV 3, fV 4} : Finset V) ∈ G.edges :=
    edge_fV hfV (by rw [edges_loosePath_two]; simp)
  rcases (mem_T_iff (isEmbed_iff.mp hfV).1).mp htT with rfl | rfl | rfl | rfl
  · exact he_not (by simp [hlin.eq_of_pair_subset heG he0 hne hte hv2 (by simp) (by simp)])
  · exact he_not (by simp [hlin.eq_of_pair_subset heG he0 hne hte hv2 (by simp) (by simp)])
  · exact he_not (by simp [hlin.eq_of_pair_subset heG he1 hne hte hv2 (by simp) (by simp)])
  · exact he_not (by simp [hlin.eq_of_pair_subset heG he1 hne hte hv2 (by simp) (by simp)])

private lemma inter_compl_v2_eq {V : Type*} [DecidableEq V] {fV : Fin 5 → V}
    {e : Finset V} (hv2 : fV 2 ∉ e) :
    e ∩ univ.image fV = e ∩ (univ.image fV).erase (fV 2) := by
  ext z; simp only [mem_inter, mem_erase]
  exact ⟨fun ⟨hze, hzV⟩ ↦ ⟨hze, fun h ↦ hv2 (h ▸ hze), hzV⟩,
    fun ⟨hze, _, hzV⟩ ↦ ⟨hze, hzV⟩⟩

private lemma incEdgesAt_T_three_empty {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) :
    incEdgesAt G ((univ.image fV).erase (fV 2)) 3 = ∅ := by
  let T := (univ.image fV).erase (fV 2)
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc3⟩
  have heT : e ⊆ T := (eq_of_subset_of_card_le inter_subset_left
    (by rw [hc3, G.edge_card e heG])).symm.trans_subset inter_subset_right
  have hv2 : fV 2 ∉ e := fun h ↦ notMem_erase (fV 2) _ (heT h)
  have hno01 : ¬ ({fV 0, fV 1} : Finset V) ⊆ e := fun hsub ↦ by
    have he0 : ({fV 0, fV 1, fV 2} : Finset V) ∈ G.edges :=
      edge_fV hfV (by rw [edges_loosePath_two]; simp)
    have h01 : fV 0 ≠ fV 1 := (isEmbed_iff.mp hfV).1.ne (by decide)
    exact hv2 (hlin.eq_of_pair_subset heG he0 h01 (hsub (by simp)) (hsub (by simp))
      (by simp) (by simp) ▸ by simp)
  have hno34 : ¬ ({fV 3, fV 4} : Finset V) ⊆ e := fun hsub ↦ by
    have he1 : ({fV 2, fV 3, fV 4} : Finset V) ∈ G.edges :=
      edge_fV hfV (by rw [edges_loosePath_two]; simp)
    have h34 : fV 3 ≠ fV 4 := (isEmbed_iff.mp hfV).1.ne (by decide)
    exact hv2 (hlin.eq_of_pair_subset heG he1 h34 (hsub (by simp)) (hsub (by simp))
      (by simp) (by simp) ▸ by simp)
  have hle01 : #(e ∩ {fV 0, fV 1}) ≤ 1 := by
    by_contra hgt
    have hs : {fV 0, fV 1} ⊆ e ∩ {fV 0, fV 1} :=
      eq_of_subset_of_card_le inter_subset_right
        ((card_insert_le _ _).trans (by simp; omega)) |>.symm.subset
    exact hno01 (hs.trans inter_subset_left)
  have hle34 : #(e ∩ {fV 3, fV 4}) ≤ 1 := by
    by_contra hgt
    have hs : {fV 3, fV 4} ⊆ e ∩ {fV 3, fV 4} :=
      eq_of_subset_of_card_le inter_subset_right
        ((card_insert_le _ _).trans (by simp; omega)) |>.symm.subset
    exact hno34 (hs.trans inter_subset_left)
  have hT_sub : T ⊆ {fV 0, fV 1} ∪ {fV 3, fV 4} := fun z hz ↦ by
    rcases (mem_T_iff (isEmbed_iff.mp hfV).1).mp hz with rfl | rfl | rfl | rfl <;> simp
  have he_sub : e ⊆ (e ∩ {fV 0, fV 1}) ∪ (e ∩ {fV 3, fV 4}) := by
    rw [← inter_union_distrib_left]
    exact subset_inter Subset.rfl (heT.trans hT_sub)
  have hcard := (card_le_card he_sub).trans (card_union_le _ _)
  rw [G.edge_card e heG] at hcard
  omega

private lemma card_E1T_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 2, fV 2} : Finset V) ∈ G.edges) :
    #(incEdgesAt G ((univ.image fV).erase (fV 2)) 1) ≤ 1 := by
  let T := (univ.image fV).erase (fV 2)
  let F_T : Finset (Finset V) := {{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}}
  have hsub03 : ∀ e ∈ incEdgesAt G T 1, ({fU 0, fU 3} : Finset V) ⊆ e := fun e he ↦ by
    rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc1⟩
    have he_notFT : e ∉ F_T := fun hmem ↦ by
      have hc2 : #(e ∩ T) = 2 := (mem_incEdgesAt_iff.mp (FT_subset_incEdgesAt_T_two hfV hmem)).2
      omega
    have hpos : 0 < #(e ∩ (univ.image fV).erase (fV 2)) := by
      change 0 < #(e ∩ T); omega
    have hv2 : fV 2 ∉ e := not_v2_of_mem_sdiff_FT hG.isLinear hfV
      (mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr ⟨heG, card_pos.mp hpos⟩, he_notFT⟩)
    have heV_eq : e ∩ univ.image fV = e ∩ T := inter_compl_v2_eq hv2
    obtain ⟨t, ht_eq⟩ := card_eq_one.mp hc1
    have ht_m : t ∈ e ∩ T := ht_eq ▸ mem_singleton_self t
    rcases mem_inter.mp ht_m with ⟨hte, htT⟩
    have hneU : (e ∩ univ.image fU).Nonempty := by
      by_contra hnone
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
      obtain ⟨a, b, hab, hat, hbt, he_eq⟩ := exists_other_two_of_mem_edge heG hte
      have haU : a ∉ univ.image fU := disjoint_left.mp hnone (he_eq ▸ by simp)
      have hbU : b ∉ univ.image fU := disjoint_left.mp hnone (he_eq ▸ by simp)
      have haV : a ∉ univ.image fV := fun haV ↦
        hat (mem_singleton.mp (ht_eq ▸ heV_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, haV⟩))
      have hbV : b ∉ univ.image fV := fun hbV ↦
        hbt (mem_singleton.mp (ht_eq ▸ heV_eq ▸ mem_inter.mpr ⟨he_eq ▸ by simp, hbV⟩))
      have hh_tok : evalTriple fU fV a b (.u 7, .u 2, .v 2) ∈ G.edges := by
        simpa [evalTriple, evalTok] using hhG
      rcases (mem_T_iff (isEmbed_iff.mp hfV).1).mp htT with rfl | rfl | rfl | rfl
      · exact absurd_p5 hG hfU hfV hdisj a b [(.w1, .w2, .v 0), (.u 7, .u 2, .v 2)]
          [.w1, .w2, .v 0, .v 1, .v 2, .u 7, .u 2, .u 1, .u 0, .u 5, .u 4] (by decide)
          (forall_mem_two (by simpa [evalTriple, evalTok, triple_perm_120, ← he_eq] using heG)
            hh_tok)
          (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
      · exact absurd_p5 hG hfU hfV hdisj a b [(.w1, .w2, .v 1), (.u 7, .u 2, .v 2)]
          [.w1, .w2, .v 1, .v 0, .v 2, .u 7, .u 2, .u 1, .u 0, .u 5, .u 4] (by decide)
          (forall_mem_two (by simpa [evalTriple, evalTok, triple_perm_120, ← he_eq] using heG)
            hh_tok)
          (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
      · exact absurd_p5 hG hfU hfV hdisj a b [(.w1, .w2, .v 3), (.u 7, .u 2, .v 2)]
          [.w1, .w2, .v 3, .v 4, .v 2, .u 7, .u 2, .u 1, .u 0, .u 5, .u 4] (by decide)
          (forall_mem_two (by simpa [evalTriple, evalTok, triple_perm_120, ← he_eq] using heG)
            hh_tok)
          (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
      · exact absurd_p5 hG hfU hfV hdisj a b [(.w1, .w2, .v 4), (.u 7, .u 2, .v 2)]
          [.w1, .w2, .v 4, .v 3, .v 2, .u 7, .u 2, .u 1, .u 0, .u 5, .u 4] (by decide)
          (forall_mem_two (by simpa [evalTriple, evalTok, triple_perm_120, ← he_eq] using heG)
            hh_tok)
          (fun _ ↦ ⟨haU, haV⟩) (fun _ ↦ ⟨hbU, hbV⟩) (fun _ _ ↦ hab)
    rcases edge_connects_L11_p2_cases hG hfU hfV hdisj heG hneU
        ⟨t, mem_inter.mpr ⟨hte, erase_subset _ _ htT⟩⟩ hv2 with
      ⟨_, _, hU_eq⟩ | ⟨hcV2, _, _⟩
    · rw [← hU_eq]; exact inter_subset_left
    · have hcV1 : #(e ∩ univ.image fV) = 1 := by rw [heV_eq, hc1]
      omega
  have h03 : fU 0 ≠ fU 3 := (isEmbed_iff.mp hfU).1.ne (by decide)
  exact Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hG.isLinear.eq_of_pair_subset (mem_incEdgesAt_iff.mp he₁).1
      (mem_incEdgesAt_iff.mp he₂).1 h03 (hsub03 e₁ he₁ (by simp)) (hsub03 e₁ he₁ (by simp))
      (hsub03 e₂ he₂ (by simp)) (hsub03 e₂ he₂ (by simp))

private lemma three_le_card_E2T_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 2, fV 2} : Finset V) ∈ G.edges) :
    3 ≤ #(incEdgesAt G ((univ.image fV).erase (fV 2)) 2 \
      ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V))) := by
  let T := (univ.image fV).erase (fV 2)
  let F_T : Finset (Finset V) := {{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}}
  have hT_card : #T = 4 := by
    rw [card_erase_of_mem (mem_image_of_mem fV (mem_univ 2)),
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_fin]
  have hdense := hG.mul_card_le_incEdgesSet T
  rw [hT_card] at hdense
  have hpart := card_incEdgesSet_eq_add G T
  rw [incEdgesAt_T_three_empty hG.isLinear hfV, card_empty] at hpart
  have hE1 : #(incEdgesAt G T 1) ≤ 1 := card_E1T_le_one hG hfU hfV hdisj hhG
  have hFT_ne : ({fV 0, fV 1, fV 2} : Finset V) ≠ {fV 2, fV 3, fV 4} := fun heq ↦ by
    have h0 : fV 0 ∈ ({fV 2, fV 3, fV 4} : Finset V) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h | h | h <;> exact absurd ((isEmbed_iff.mp hfV).1 h) (by decide)
  have hsubFT : F_T ⊆ incEdgesAt G T 2 := FT_subset_incEdgesAt_T_two hfV
  change 3 ≤ #(incEdgesAt G T 2 \ F_T)
  rw [card_sdiff_of_subset hsubFT, card_pair hFT_ne]
  omega

private lemma mem_E2T_sdiff_aux_ab {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 2, fV 2} : Finset V) ∈ G.edges)
    {g : Finset V} (hgG : g ∈ G.edges)
    (hc2 : #(g ∩ (univ.image fV).erase (fV 2)) = 2) (hv2 : fV 2 ∉ g)
    {a b : V} (ha01 : a ∈ ({fV 0, fV 1} : Finset V))
    (hb34 : b ∈ ({fV 3, fV 4} : Finset V)) (hag : a ∈ g) (hbg : b ∈ g) :
    g ∩ univ.image fU = {fU 0} ∨ g ∩ univ.image fU = {fU 5} := by
  have hfV_inj := (isEmbed_iff.mp hfV).1
  have hgV_eq : g ∩ univ.image fV = g ∩ (univ.image fV).erase (fV 2) := inter_compl_v2_eq hv2
  have hab : a ≠ b := by
    simp only [mem_insert, mem_singleton] at ha01 hb34
    rcases ha01 with rfl | rfl <;> rcases hb34 with rfl | rfl <;> exact hfV_inj.ne (by decide)
  obtain ⟨u', hu'a, hu'b, hg_eq⟩ := exists_third_of_two_mem_edge hgG hab hag hbg
  have hu'V : u' ∉ univ.image fV := fun hu'V ↦ by
    have hsub : ({a, b, u'} : Finset V) ⊆ g ∩ univ.image fV := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨hag, by
          rcases mem_insert.mp ha01 with rfl | h1 <;>
            [exact mem_image_of_mem fV (mem_univ 0);
             exact (mem_singleton.mp h1) ▸ mem_image_of_mem fV (mem_univ 1)]⟩
      · exact mem_inter.mpr ⟨hbg, by
          rcases mem_insert.mp hb34 with rfl | h4 <;>
            [exact mem_image_of_mem fV (mem_univ 3);
             exact (mem_singleton.mp h4) ▸ mem_image_of_mem fV (mem_univ 4)]⟩
      · exact mem_inter.mpr ⟨hg_eq ▸ by simp, hu'V⟩
    have hc3 : #({a, b, u'} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hu'a.symm]), card_pair hu'b.symm]
    have hle := card_le_card hsub
    rw [hgV_eq, hc2, hc3] at hle
    omega
  have hh_tok : evalTriple fU fV u' u' (.u 7, .u 2, .v 2) ∈ G.edges := by
    simpa [evalTriple, evalTok] using hhG
  have ha_cases : a = fV 0 ∨ a = fV 1 := by
    rcases mem_insert.mp ha01 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp h1)
  have hb_cases : b = fV 3 ∨ b = fV 4 := by
    rcases mem_insert.mp hb34 with rfl | h4
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp h4)
  have hu'U : u' ∈ univ.image fU := by
    by_contra hu'U
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.w1, .v 3, .v 0), (.u 7, .u 2, .v 2)]
        [.w1, .v 3, .v 0, .v 1, .v 2, .u 2, .u 7, .u 6, .u 0, .u 5, .u 4] (by decide)
        (forall_mem_two
          (by simpa [evalTriple, evalTok] using
            (hg_eq.trans (triple_perm_201 u' (fV 3) (fV 0))) ▸ hgG)
          hh_tok)
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.w1, .v 4, .v 0), (.u 7, .u 2, .v 2)]
        [.w1, .v 4, .v 0, .v 1, .v 2, .u 2, .u 7, .u 6, .u 0, .u 5, .u 4] (by decide)
        (forall_mem_two
          (by simpa [evalTriple, evalTok] using
            (hg_eq.trans (triple_perm_201 u' (fV 4) (fV 0))) ▸ hgG)
          hh_tok)
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.w1, .v 3, .v 1), (.u 7, .u 2, .v 2)]
        [.w1, .v 3, .v 1, .v 0, .v 2, .u 2, .u 7, .u 6, .u 0, .u 5, .u 4] (by decide)
        (forall_mem_two
          (by simpa [evalTriple, evalTok] using
            (hg_eq.trans (triple_perm_201 u' (fV 3) (fV 1))) ▸ hgG)
          hh_tok)
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
    · exact absurd_p5 hG hfU hfV hdisj u' u' [(.w1, .v 4, .v 1), (.u 7, .u 2, .v 2)]
        [.w1, .v 4, .v 1, .v 0, .v 2, .u 2, .u 7, .u 6, .u 0, .u 5, .u 4] (by decide)
        (forall_mem_two
          (by simpa [evalTriple, evalTok] using
            (hg_eq.trans (triple_perm_201 u' (fV 4) (fV 1))) ▸ hgG)
          hh_tok)
        (fun _ ↦ ⟨hu'U, hu'V⟩) (fun h' ↦ by simp at h') (fun _ h' ↦ by simp at h')
  have hneU : (g ∩ univ.image fU).Nonempty := ⟨u', mem_inter.mpr ⟨hg_eq ▸ by simp, hu'U⟩⟩
  have haV : a ∈ univ.image fV := by
    rcases ha_cases with rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)
  have hneV : (g ∩ univ.image fV).Nonempty := ⟨a, mem_inter.mpr ⟨hag, haV⟩⟩
  rcases edge_connects_L11_p2_cases hG hfU hfV hdisj hgG hneU hneV hv2 with
    ⟨_, hcV1, _⟩ | ⟨_, hcU1, h2c⟩
  · have hcV2 : #(g ∩ univ.image fV) = 2 := by rw [hgV_eq, hc2]
    omega
  · have h015 := h2c u' (mem_inter.mpr ⟨hg_eq ▸ by simp, hu'U⟩)
    have hnot1 : u' ≠ fU 1 := fun hu1 ↦ by
      subst hu1
      rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
      · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0)
          [(.v 3, .u 1, .v 0), (.u 7, .u 2, .v 2)]
          [.u 0, .u 5, .u 4, .u 3, .u 2, .u 7, .v 2, .v 4, .v 3, .u 1, .v 0] (by decide)
          (forall_mem_two
            (by simpa [evalTriple, evalTok] using (hg_eq.trans (triple_perm_210 _ (fU 1) _)) ▸ hgG)
            hh_tok)
          (by simp) (by simp) (by simp)
      · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0)
          [(.v 4, .u 1, .v 0), (.u 7, .u 2, .v 2)]
          [.u 0, .u 5, .u 4, .u 3, .u 2, .u 7, .v 2, .v 3, .v 4, .u 1, .v 0] (by decide)
          (forall_mem_two
            (by simpa [evalTriple, evalTok] using (hg_eq.trans (triple_perm_210 _ (fU 1) _)) ▸ hgG)
            hh_tok)
          (by simp) (by simp) (by simp)
      · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0)
          [(.v 3, .u 1, .v 1), (.u 7, .u 2, .v 2)]
          [.u 0, .u 5, .u 4, .u 3, .u 2, .u 7, .v 2, .v 4, .v 3, .u 1, .v 1] (by decide)
          (forall_mem_two
            (by simpa [evalTriple, evalTok] using (hg_eq.trans (triple_perm_210 _ (fU 1) _)) ▸ hgG)
            hh_tok)
          (by simp) (by simp) (by simp)
      · exact absurd_p5 hG hfU hfV hdisj (fU 0) (fU 0)
          [(.v 4, .u 1, .v 1), (.u 7, .u 2, .v 2)]
          [.u 0, .u 5, .u 4, .u 3, .u 2, .u 7, .v 2, .v 3, .v 4, .u 1, .v 1] (by decide)
          (forall_mem_two
            (by simpa [evalTriple, evalTok] using (hg_eq.trans (triple_perm_210 _ (fU 1) _)) ▸ hgG)
            hh_tok)
          (by simp) (by simp) (by simp)
    have hu'_eq : g ∩ univ.image fU = {u'} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hg_eq ▸ by simp, hu'U⟩)) (by rw [hcU1, card_singleton])).symm
    rcases h015 with h0 | h1 | h5
    · exact Or.inl (hu'_eq.trans (h0 ▸ rfl))
    · exact absurd h1 hnot1
    · exact Or.inr (hu'_eq.trans (h5 ▸ rfl))

private lemma mem_E2T_sdiff_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 2, fV 2} : Finset V) ∈ G.edges)
    {g : Finset V} (hg : g ∈ incEdgesAt G ((univ.image fV).erase (fV 2)) 2 \
      ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V))) :
    g ∩ univ.image fU = {fU 0} ∨ g ∩ univ.image fU = {fU 5} := by
  let T := (univ.image fV).erase (fV 2)
  let F_T : Finset (Finset V) := {{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}}
  have hfV_inj := (isEmbed_iff.mp hfV).1
  rcases mem_sdiff.mp hg with ⟨hg_E2, hg_notFT⟩
  rcases mem_incEdgesAt_iff.mp hg_E2 with ⟨hgG, hc2⟩
  have hv2 : fV 2 ∉ g := not_v2_of_mem_sdiff_FT hG.isLinear hfV
    (mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr ⟨hgG, card_pos.mp (by omega)⟩, hg_notFT⟩)
  obtain ⟨t₁, t₂, ht₁₂, ht_eq⟩ := card_eq_two.mp hc2
  have ht₁_m : t₁ ∈ g ∩ T := ht_eq ▸ mem_insert_self t₁ {t₂}
  have ht₂_m : t₂ ∈ g ∩ T := ht_eq ▸ mem_insert_of_mem (mem_singleton_self t₂)
  rcases mem_inter.mp ht₁_m with ⟨ht₁g, ht₁T⟩
  rcases mem_inter.mp ht₂_m with ⟨ht₂g, ht₂T⟩
  have he0 : ({fV 0, fV 1, fV 2} : Finset V) ∈ G.edges :=
    edge_fV hfV (by rw [edges_loosePath_two]; simp)
  have he1 : ({fV 2, fV 3, fV 4} : Finset V) ∈ G.edges :=
    edge_fV hfV (by rw [edges_loosePath_two]; simp)
  have h01_sub : ({fV 0, fV 1} : Finset V) ⊆ {fV 0, fV 1, fV 2} :=
    insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩
  have h34_sub : ({fV 3, fV 4} : Finset V) ⊆ {fV 2, fV 3, fV 4} :=
    insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩
  have hnot_both01 : ¬ (t₁ ∈ ({fV 0, fV 1} : Finset V) ∧ t₂ ∈ ({fV 0, fV 1} : Finset V)) :=
    fun ⟨h1, h2⟩ ↦ hg_notFT (by
      have heq := hG.isLinear.eq_of_pair_subset hgG he0 ht₁₂ ht₁g ht₂g
        (h01_sub h1) (h01_sub h2)
      simp [heq])
  have hnot_both34 : ¬ (t₁ ∈ ({fV 3, fV 4} : Finset V) ∧ t₂ ∈ ({fV 3, fV 4} : Finset V)) :=
    fun ⟨h1, h2⟩ ↦ hg_notFT (by
      have heq := hG.isLinear.eq_of_pair_subset hgG he1 ht₁₂ ht₁g ht₂g
        (h34_sub h1) (h34_sub h2)
      simp [heq])
  have ht_mem : ∀ {t : V}, t ∈ T →
      t ∈ ({fV 0, fV 1} : Finset V) ∨ t ∈ ({fV 3, fV 4} : Finset V) := fun ht ↦ by
    rcases (mem_T_iff hfV_inj).mp ht with rfl | rfl | rfl | rfl <;> simp
  rcases ht_mem ht₁T with h1a | h1b <;> rcases ht_mem ht₂T with h2a | h2b
  · exact absurd ⟨h1a, h2a⟩ hnot_both01
  · exact mem_E2T_sdiff_aux_ab hG hfU hfV hdisj hhG hgG hc2 hv2 h1a h2b ht₁g ht₂g
  · exact mem_E2T_sdiff_aux_ab hG hfU hfV hdisj hhG hgG hc2 hv2 h2a h1b ht₂g ht₁g
  · exact absurd ⟨h1b, h2b⟩ hnot_both34

private lemma after_h_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL11.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 2, fV 2} : Finset V) ∈ G.edges) : False := by
  let T := (univ.image fV).erase (fV 2)
  let F_T : Finset (Finset V) := {{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}}
  let E' := incEdgesAt G T 2 \ F_T
  let E₀ := E'.filter (fU 0 ∈ ·)
  let E₅ := E'.filter (fU 5 ∈ ·)
  have hE'_ge3 : 3 ≤ #E' := three_le_card_E2T_sdiff hG hfU hfV hdisj hhG
  have hE'_eq_union : E' = E₀ ∪ E₅ := by
    ext g; simp only [E₀, E₅, mem_union, mem_filter]
    refine ⟨fun hg ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    rcases mem_E2T_sdiff_spec hG hfU hfV hdisj hhG hg with h0 | h5
    · exact Or.inl ⟨hg, (mem_inter.mp (h0 ▸ mem_singleton_self (fU 0))).1⟩
    · exact Or.inr ⟨hg, (mem_inter.mp (h5 ▸ mem_singleton_self (fU 5))).1⟩
  have hdisj_inter : ∀ {A : Finset (Finset V)} {u : V}, A ⊆ E' → u ∉ T → (∀ e ∈ A, u ∈ e) →
      (↑A : Set (Finset V)).PairwiseDisjoint (· ∩ T) := fun {A u} hA huT huA a ha b hb hab ↦ by
    change Disjoint (a ∩ T) (b ∩ T)
    rw [disjoint_left]; intro t hta htb
    have htu : t ≠ u := fun h ↦ huT (h ▸ (mem_inter.mp hta).2)
    have haG := (mem_incEdgesAt_iff.mp (mem_sdiff.mp (hA ha)).1).1
    have hbG := (mem_incEdgesAt_iff.mp (mem_sdiff.mp (hA hb)).1).1
    exact hab (hG.isLinear.eq_of_pair_subset haG hbG htu
      (mem_inter.mp hta).1 (huA a ha) (mem_inter.mp htb).1 (huA b hb))
  have hT_card : #T = 4 := by
    rw [card_erase_of_mem (mem_image_of_mem fV (mem_univ 2)),
      card_image_of_injective _ (isEmbed_iff.mp hfV).1, card_fin]
  have hu0_notT : fU 0 ∉ T := fun h ↦
    disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ 0)) (erase_subset _ _ h)
  have hu5_notT : fU 5 ∉ T := fun h ↦
    disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ 5)) (erase_subset _ _ h)
  have hex_pair : ∃ e₁ ∈ E₀, ∃ e₂ ∈ E₅, ¬ Disjoint (e₁ ∩ T) (e₂ ∩ T) := by
    by_contra hnone
    push Not at hnone
    let U₀ := E₀.biUnion (· ∩ T)
    let U₅ := E₅.biUnion (· ∩ T)
    have hU₀_card : #U₀ = 2 * #E₀ := by
      rw [card_biUnion (hdisj_inter (filter_subset _ _) hu0_notT fun _ h ↦ (mem_filter.mp h).2),
        sum_congr rfl fun e he ↦
          (mem_incEdgesAt_iff.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2,
        sum_const, smul_eq_mul, mul_comm]
    have hU₅_card : #U₅ = 2 * #E₅ := by
      rw [card_biUnion (hdisj_inter (filter_subset _ _) hu5_notT fun _ h ↦ (mem_filter.mp h).2),
        sum_congr rfl fun e he ↦
          (mem_incEdgesAt_iff.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2,
        sum_const, smul_eq_mul, mul_comm]
    have hdisj_U : Disjoint U₀ U₅ := by
      rw [disjoint_biUnion_left]; intro e₁ he₁
      rw [disjoint_biUnion_right]; intro e₂ he₂
      exact hnone e₁ he₁ e₂ he₂
    have hU_sub : U₀ ∪ U₅ ⊆ T :=
      union_subset (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
        (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
    have hle4 : #(U₀ ∪ U₅) ≤ 4 := hT_card ▸ card_le_card hU_sub
    rw [card_union_of_disjoint hdisj_U, hU₀_card, hU₅_card] at hle4
    have hle_sum : #E' ≤ #E₀ + #E₅ := hE'_eq_union ▸ card_union_le E₀ E₅
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hndisj⟩ := hex_pair
  obtain ⟨t, ht₁, ht₂⟩ := not_disjoint_iff.mp hndisj
  have he₁_E' : e₁ ∈ E' := (mem_filter.mp he₁).1
  have he₂_E' : e₂ ∈ E' := (mem_filter.mp he₂).1
  have hu0_e₁ : fU 0 ∈ e₁ := (mem_filter.mp he₁).2
  have hu5_e₂ : fU 5 ∈ e₂ := (mem_filter.mp he₂).2
  have he₁G : e₁ ∈ G.edges := (mem_incEdgesAt_iff.mp (mem_sdiff.mp he₁_E').1).1
  have he₂G : e₂ ∈ G.edges := (mem_incEdgesAt_iff.mp (mem_sdiff.mp he₂_E').1).1
  have h05 : fU 0 ≠ fU 5 := (isEmbed_iff.mp hfU).1.ne (by decide)
  have he₁_U : e₁ ∩ univ.image fU = {fU 0} := by
    rcases mem_E2T_sdiff_spec hG hfU hfV hdisj hhG he₁_E' with h0 | h5
    · exact h0
    · exact absurd (mem_singleton.mp (h5 ▸ mem_inter.mpr
        ⟨hu0_e₁, mem_image_of_mem fU (mem_univ 0)⟩)) h05
  have he₂_U : e₂ ∩ univ.image fU = {fU 5} := by
    rcases mem_E2T_sdiff_spec hG hfU hfV hdisj hhG he₂_E' with h0 | h5
    · exact absurd (mem_singleton.mp (h0 ▸ mem_inter.mpr
        ⟨hu5_e₂, mem_image_of_mem fU (mem_univ 5)⟩)) h05.symm
    · exact h5
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ h05 <|
    mem_singleton.mp (he₂_U ▸ h ▸ mem_inter.mpr ⟨hu0_e₁, mem_image_of_mem fU (mem_univ 0)⟩)
  have hc₁ : #((e₁ ∩ T).erase t) = 1 := by
    rw [card_erase_of_mem ht₁, (mem_incEdgesAt_iff.mp (mem_sdiff.mp he₁_E').1).2]
  have hc₂ : #((e₂ ∩ T).erase t) = 1 := by
    rw [card_erase_of_mem ht₂, (mem_incEdgesAt_iff.mp (mem_sdiff.mp he₂_E').1).2]
  obtain ⟨t₁', ht₁'_eq⟩ := card_eq_one.mp hc₁
  obtain ⟨t₂', ht₂'_eq⟩ := card_eq_one.mp hc₂
  have ht₁'_m : t₁' ∈ (e₁ ∩ T).erase t := ht₁'_eq ▸ mem_singleton_self t₁'
  have ht₂'_m : t₂' ∈ (e₂ ∩ T).erase t := ht₂'_eq ▸ mem_singleton_self t₂'
  have ht₁'_ne : t₁' ≠ t := ne_of_mem_erase ht₁'_m
  have ht₂'_ne : t₂' ≠ t := ne_of_mem_erase ht₂'_m
  have ht₁'_T : t₁' ∈ T := (mem_inter.mp (mem_of_mem_erase ht₁'_m)).2
  have ht₂'_T : t₂' ∈ T := (mem_inter.mp (mem_of_mem_erase ht₂'_m)).2
  have ht_T : t ∈ T := (mem_inter.mp ht₁).2
  have ht₁'₂' : t₁' ≠ t₂' := fun h ↦ he₁₂ <|
    hG.isLinear.eq_of_pair_subset he₁G he₂G ht₁'_ne
      (mem_inter.mp (mem_of_mem_erase ht₁'_m)).1 (mem_inter.mp ht₁).1
      (h ▸ (mem_inter.mp (mem_of_mem_erase ht₂'_m)).1) (mem_inter.mp ht₂).1
  have hUV_ne : ∀ (i : Fin 8) (v : V), v ∈ univ.image fV → fU i ≠ v := fun i v hv ↦
    disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ i)) _ hv
  have he₁_eq : e₁ = {fU 0, t₁', t} := by
    refine (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu0_e₁, insert_subset_iff.mpr
      ⟨(mem_inter.mp (mem_of_mem_erase ht₁'_m)).1,
       singleton_subset_iff.mpr (mem_inter.mp ht₁).1⟩⟩) ?_).symm
    rw [G.edge_card e₁ he₁G, card_insert_of_notMem
      (by simp [hUV_ne 0 t₁' (erase_subset _ _ ht₁'_T), hUV_ne 0 t (erase_subset _ _ ht_T)]),
      card_pair ht₁'_ne]
  have he₂_eq : e₂ = {t, fU 5, t₂'} := by
    refine (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_inter.mp ht₂).1,
      insert_subset_iff.mpr ⟨hu5_e₂,
       singleton_subset_iff.mpr (mem_inter.mp (mem_of_mem_erase ht₂'_m)).1⟩⟩) ?_).symm
    rw [G.edge_card e₂ he₂G, card_insert_of_notMem
      (by simp [(hUV_ne 5 t (erase_subset _ _ ht_T)).symm, ht₂'_ne.symm]),
      card_pair (hUV_ne 5 t₂' (erase_subset _ _ ht₂'_T))]
  let L : List V := [fU 4, fU 3, fU 2, fV 2, fU 7, fU 6, fU 0, t₁', t, fU 5, t₂']
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have ht₁'_V := erase_subset _ _ ht₁'_T
  have ht_V := erase_subset _ _ ht_T
  have ht₂'_V := erase_subset _ _ ht₂'_T
  have ht₁'_v2 : t₁' ≠ fV 2 := ne_of_mem_erase ht₁'_T
  have ht_v2 : t ≠ fV 2 := ne_of_mem_erase ht_T
  have ht₂'_v2 : t₂' ≠ fV 2 := ne_of_mem_erase ht₂'_T
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hfU_inj.ne (by decide), hfU_inj.ne (by decide),
        hUV_ne 4 (fV 2) (mem_image_of_mem fV (mem_univ 2)),
        hfU_inj.ne (by decide), hfU_inj.ne (by decide), hfU_inj.ne (by decide),
        hUV_ne 4 t₁' ht₁'_V, hUV_ne 4 t ht_V, hfU_inj.ne (by decide), hUV_ne 4 t₂' ht₂'_V⟩,
      ⟨hfU_inj.ne (by decide), hUV_ne 3 (fV 2) (mem_image_of_mem fV (mem_univ 2)),
        hfU_inj.ne (by decide), hfU_inj.ne (by decide), hfU_inj.ne (by decide),
        hUV_ne 3 t₁' ht₁'_V, hUV_ne 3 t ht_V, hfU_inj.ne (by decide), hUV_ne 3 t₂' ht₂'_V⟩,
      ⟨hUV_ne 2 (fV 2) (mem_image_of_mem fV (mem_univ 2)),
        hfU_inj.ne (by decide), hfU_inj.ne (by decide), hfU_inj.ne (by decide),
        hUV_ne 2 t₁' ht₁'_V, hUV_ne 2 t ht_V, hfU_inj.ne (by decide), hUV_ne 2 t₂' ht₂'_V⟩,
      ⟨(hUV_ne 7 (fV 2) (mem_image_of_mem fV (mem_univ 2))).symm,
        (hUV_ne 6 (fV 2) (mem_image_of_mem fV (mem_univ 2))).symm,
        (hUV_ne 0 (fV 2) (mem_image_of_mem fV (mem_univ 2))).symm,
        ht₁'_v2.symm, ht_v2.symm,
        (hUV_ne 5 (fV 2) (mem_image_of_mem fV (mem_univ 2))).symm, ht₂'_v2.symm⟩,
      ⟨hfU_inj.ne (by decide), hfU_inj.ne (by decide), hUV_ne 7 t₁' ht₁'_V,
        hUV_ne 7 t ht_V, hfU_inj.ne (by decide), hUV_ne 7 t₂' ht₂'_V⟩,
      ⟨hfU_inj.ne (by decide), hUV_ne 6 t₁' ht₁'_V, hUV_ne 6 t ht_V,
        hfU_inj.ne (by decide), hUV_ne 6 t₂' ht₂'_V⟩,
      ⟨hUV_ne 0 t₁' ht₁'_V, hUV_ne 0 t ht_V, hfU_inj.ne (by decide), hUV_ne 0 t₂' ht₂'_V⟩,
      ⟨ht₁'_ne, (hUV_ne 5 t₁' ht₁'_V).symm, ht₁'₂'⟩,
      ⟨(hUV_ne 5 t ht_V).symm, ht₂'_ne.symm⟩,
      hUV_ne 5 t₂' ht₂'_V⟩
  refine not_p5_of_seq hG L rfl hnd fun j ↦ ?_
  fin_cases j
  · simpa [L, triple_perm_210] using edge_fU hfU (by rw [edges_graphL11]; simp)
  · simpa [L, triple_perm_201] using hhG
  · simpa [L, triple_perm_210] using edge_fU hfU (by rw [edges_graphL11]; simp)
  · simpa [L, ← he₁_eq] using he₁G
  · simpa [L, ← he₂_eq] using he₂G

end StepT

/-! ### 5. Main Lemma 3.9 Case (2) Theorems -/

/-- An extremal candidate `G` contains no vertex-disjoint copies of `L_{11}` (`graphL11`) and
`P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_graphL11_and_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 8 → V}
    (hfU : graphL11.IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := by
  intro hdisj
  obtain ⟨fU', hfU', hdisj', hhG⟩ := step3c_exists_normalized hG hfU hfV hdisj
  exact after_h_absurd hG hfU' hfV hdisj' hhG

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

/-- Induced-subhypergraph avoidance for `L_{11}` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `graphL11` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_graphL11_and_p2_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ (graphL11.Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL11 hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_graphL11_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end Papers.arxiv_2601_19068

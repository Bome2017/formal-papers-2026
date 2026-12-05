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
# Disjoint `L_{12}` and `P_2` Avoidance in Extremal Candidates (Lemma 3.9, Case 3)

Formalization of Case (3) (`U = L_{12}`) of Lemma 3.9 (`\label{I3P2}`, `main.tex:869–930`) under
standard Lean axioms: an extremal candidate `G` contains no vertex-disjoint copies of `graphL12`
and `loosePath 3 2` (`P_2`).

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_graphL12_and_p2`:
  if `fU : Fin 8 → V` embeds `graphL12` and `fV : Fin 5 → V` embeds `loosePath 3 2` in an
  extremal candidate `G`, then their images are not disjoint.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_graphL12_and_p2_of_disjoint`:
  induced-subhypergraph avoidance corollary on disjoint vertex subsets `U_set` and `V_set`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`), lines 869–930 (`\label{I3P2}`,
  Case `(3) U = L_{12}`): `IsExtremalCandidate.not_embeds_disjoint_graphL12_and_p2` and
  `IsExtremalCandidate.not_embeds_graphL12_and_p2_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Sequence Witness Builders, Automorphisms, and `mapEquiv` Center Lifts -/

section WitnessHelpers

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
  [(.u 0, .u 1, .u 2), (.u 2, .u 3, .u 4), (.u 0, .u 4, .u 5), (.u 1, .u 6, .u 7),
   (.v 0, .v 1, .v 2), (.v 2, .v 3, .v 4)]

private def tokEdgeOk (extra : List (Tok × Tok × Tok)) (a b c : Tok) : Bool :=
  (extra ++ baseTriples).any fun t ↦ sameTriple a b c t.1 t.2.1 t.2.2

private def evalTriple {V : Type*} [DecidableEq V] (fU : Fin 8 → V) (fV : Fin 5 → V)
    (w₁ w₂ : V) (t : Tok × Tok × Tok) : Finset V :=
  {evalTok fU fV w₁ w₂ t.1, evalTok fU fV w₁ w₂ t.2.1, evalTok fU fV w₁ w₂ t.2.2}

private def isNotVTok : Tok → Bool
  | .v _ => false
  | _ => true

private def seqOk {n : ℕ} (noV : Bool) (triples : List (Fin n × Fin n × Fin n))
    (extra : List (Tok × Tok × Tok)) (ts : List Tok) : Bool :=
  (ts.length == n) && ts.Nodup && (!noV || ts.all isNotVTok) &&
    triples.all fun t ↦
      match ts[t.1.1]?, ts[t.2.1.1]?, ts[t.2.2.1]? with
      | some a, some b, some c => tokEdgeOk extra a b c
      | _, _, _ => false

private def triplesP5 : List (Fin 11 × Fin 11 × Fin 11) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8), (8, 9, 10)]

private def triplesP4 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)]

private def triplesC4 : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0)]

private def triplesL14 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (0, 3, 6)]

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
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU) {a b c : Fin 8}
    (h : ({a, b, c} : Finset (Fin 8)) ∈ graphL12.edges) :
    ({fU a, fU b, fU c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem h

private lemma edge_fV {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {a b c : Fin 5}
    (h : ({a, b, c} : Finset (Fin 5)) ∈ (loosePath 3 2).edges) :
    ({fV a, fV b, fV c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h

private lemma mem_edges_of_tokEdgeOk {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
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
    · exact edge_fU hfU (by rw [edges_graphL12]; simp)
    · exact edge_fU hfU (by rw [edges_graphL12]; simp)
    · exact edge_fU hfU (by rw [edges_graphL12]; simp)
    · exact edge_fU hfU (by rw [edges_graphL12]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)
    · exact edge_fV hfV (by rw [edges_loosePath_two]; simp)

private lemma seq_embed_setup {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {n : ℕ} {noV : Bool} {triples : List (Fin n × Fin n × Fin n)}
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk noV triples extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) :
    ∃ f : Fin n → V, Function.Injective f ∧
      (noV = true → Disjoint (univ.image f) (univ.image fV)) ∧
      ∀ t ∈ triples, ({f t.1, f t.2.1, f t.2.2} : Finset V) ∈ G.edges := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hnoVB⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hlenB, hndB⟩
  have hlen : ts.length = n := beq_iff_eq.mp hlenB
  have hndL : (ts.map (evalTok fU fV w₁ w₂)).Nodup :=
    map_evalTok_nodup (isEmbed_iff.mp hfU).1 (isEmbed_iff.mp hfV).1 hdisj
      (of_decide_eq_true hndB) hw₁ hw₂ hw₁₂
  let L := ts.map (evalTok fU fV w₁ w₂)
  have hlenL : L.length = n := by simp [L, hlen]
  let f : Fin n → V := fun i ↦ L[i.1]'(by omega)
  refine ⟨f, fun_inj_of_nodup hlenL hndL, fun hnv ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hnv] at hnoVB
    have hnoV : ts.all isNotVTok = true := by simpa using hnoVB
    refine disjoint_left.mpr fun z hz hzV ↦ ?_
    rcases mem_image.mp hz with ⟨i, _, rfl⟩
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
  · have ht_ok := List.all_eq_true.mp hall t ht
    have h0 : t.1.1 < ts.length := hlen ▸ t.1.2
    have h1 : t.2.1.1 < ts.length := hlen ▸ t.2.1.2
    have h2 : t.2.2.1 < ts.length := hlen ▸ t.2.2.2
    rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] at ht_ok
    simpa [f, L, List.getElem_map] using mem_edges_of_tokEdgeOk hfU hfV hextra ht_ok

private lemma not_p5_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk false triplesP5 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, _, hedge⟩ :=
    seq_embed_setup hfU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨f, (isLinearPathSeq_def G 5 f).mpr ⟨hinj, fun j ↦ ?_⟩⟩
  fin_cases j
  · exact hedge (0, 1, 2) (by simp [triplesP5])
  · exact hedge (2, 3, 4) (by simp [triplesP5])
  · exact hedge (4, 5, 6) (by simp [triplesP5])
  · exact hedge (6, 7, 8) (by simp [triplesP5])
  · exact hedge (8, 9, 10) (by simp [triplesP5])

private lemma not_disj_p4_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk true triplesP4 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, hdisjP, hedge⟩ :=
    seq_embed_setup hfU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_disjoint_p4_and_p2 (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩)
    hfV (hdisjP rfl)
  rw [edges_loosePath_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [image_insert] using hedge (0, 1, 2) (by simp [triplesP4])
  · simpa [image_insert] using hedge (2, 3, 4) (by simp [triplesP4])
  · simpa [image_insert] using hedge (4, 5, 6) (by simp [triplesP4])
  · simpa [image_insert] using hedge (6, 7, 8) (by simp [triplesP4])

private lemma not_disj_c4_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk true triplesC4 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, hdisjC, hedge⟩ :=
    seq_embed_setup hfU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_disjoint_c4_and_p2 (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩)
    hfV (hdisjC rfl)
  rw [edges_looseCycle_four] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [image_insert] using hedge (0, 1, 2) (by simp [triplesC4])
  · simpa [image_insert] using hedge (2, 3, 4) (by simp [triplesC4])
  · simpa [image_insert] using hedge (4, 5, 6) (by simp [triplesC4])
  · simpa [image_insert] using hedge (6, 7, 0) (by simp [triplesC4])

private lemma not_disj_l14_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk true triplesL14 extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, hdisjL, hedge⟩ :=
    seq_embed_setup hfU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_disjoint_graphL14_and_p2
    (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩) hfV (hdisjL rfl)
  rw [edges_graphL14] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [image_insert] using hedge (0, 1, 2) (by simp [triplesL14])
  · simpa [image_insert] using hedge (2, 3, 4) (by simp [triplesL14])
  · simpa [image_insert] using hedge (4, 5, 6) (by simp [triplesL14])
  · simpa [image_insert] using hedge (0, 3, 6) (by simp [triplesL14])

private def swap67 (i : Fin 8) : Fin 8 :=
  if i = 6 then 7 else if i = 7 then 6 else i

private def swap0235 (i : Fin 8) : Fin 8 :=
  match i with
  | 0 => 2
  | 2 => 0
  | 3 => 5
  | 5 => 3
  | k => k

private lemma isEmbed_graphL12_of_perm {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU) {σ : Fin 8 → Fin 8}
    (hσ : Function.Injective σ) (hσ_edges : ∀ e ∈ graphL12.edges, e.image σ ∈ graphL12.edges) :
    graphL12.IsEmbed G (fU ∘ σ) :=
  isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfU).1.comp hσ, isHom_iff.mpr fun e he ↦ by
    rw [← image_image]; exact (isEmbed_iff.mp hfU).2.image_mem (hσ_edges e he)⟩

private lemma isEmbed_graphL12_swap67 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU) : graphL12.IsEmbed G (fU ∘ swap67) :=
  isEmbed_graphL12_of_perm hfU (by decide) fun e he ↦ by
    rw [edges_graphL12] at he ⊢; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma image_swap67 {V : Type*} [DecidableEq V] (fU : Fin 8 → V) :
    univ.image (fU ∘ swap67) = univ.image fU := by
  rw [← image_image, show (univ.image swap67 : Finset (Fin 8)) = univ by decide]

private lemma isEmbed_graphL12_swap0235 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU) : graphL12.IsEmbed G (fU ∘ swap0235) :=
  isEmbed_graphL12_of_perm hfU (by decide) fun e he ↦ by
    rw [edges_graphL12] at he ⊢; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma image_swap0235 {V : Type*} [DecidableEq V] (fU : Fin 8 → V) :
    univ.image (fU ∘ swap0235) = univ.image fU := by
  rw [← image_image, show (univ.image swap0235 : Finset (Fin 8)) = univ by decide]

private lemma isEmbed_p2_of_perm {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {σ : Fin 5 → Fin 5}
    (hσ : Function.Injective σ) (hσ_surj : univ.image σ = univ)
    (hσ0 : ({σ 0, σ 1, σ 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges)
    (hσ1 : ({σ 2, σ 3, σ 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges) :
    (loosePath 3 2).IsEmbed G (fV ∘ σ) ∧ univ.image (fV ∘ σ) = univ.image fV :=
  ⟨isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfV).1.comp hσ, isHom_iff.mpr fun e he ↦ by
      rw [← image_image]; refine (isEmbed_iff.mp hfV).2.image_mem ?_
      rw [edges_loosePath_two] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simpa [image_insert]⟩,
    by rw [← image_image, hσ_surj]⟩

private lemma p2_perm_to_zero {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {x : V}
    (hxV : x ∈ univ.image fV) (hxv2 : x ≠ fV 2) :
    ∃ fV' : Fin 5 → V, (loosePath 3 2).IsEmbed G fV' ∧
      univ.image fV' = univ.image fV ∧ fV' 2 = fV 2 ∧ fV' 0 = x := by
  rcases mem_image.mp hxV with ⟨j, _, rfl⟩
  fin_cases j
  · exact ⟨fV, hfV, rfl, rfl, rfl⟩
  · have h := isEmbed_p2_of_perm hfV (σ := ![1, 0, 2, 3, 4]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩
  · exact absurd rfl hxv2
  · have h := isEmbed_p2_of_perm hfV (σ := ![3, 4, 2, 1, 0]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩
  · have h := isEmbed_p2_of_perm hfV (σ := ![4, 3, 2, 1, 0]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl⟩

private lemma p2_perm_to_zero_three {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {t₁ t₂ : V}
    (ht₁ : t₁ = fV 0 ∨ t₁ = fV 1) (ht₂ : t₂ = fV 3 ∨ t₂ = fV 4) :
    ∃ fV' : Fin 5 → V, (loosePath 3 2).IsEmbed G fV' ∧
      univ.image fV' = univ.image fV ∧ fV' 2 = fV 2 ∧ fV' 0 = t₁ ∧ fV' 3 = t₂ := by
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
  · exact ⟨fV, hfV, rfl, rfl, rfl, rfl⟩
  · have h := isEmbed_p2_of_perm hfV (σ := ![0, 1, 2, 4, 3]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl, rfl⟩
  · have h := isEmbed_p2_of_perm hfV (σ := ![1, 0, 2, 3, 4]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl, rfl⟩
  · have h := isEmbed_p2_of_perm hfV (σ := ![1, 0, 2, 4, 3]) (by decide) (by decide)
      (by rw [edges_loosePath_two]; decide) (by rw [edges_loosePath_two]; decide)
    exact ⟨_, h.1, h.2, rfl, rfl, rfl⟩

private noncomputable def equivOfEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) : Fin m ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun q ↦ by rcases mem_image.mp q.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩

private lemma equivOfEmbed_apply {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) (i : Fin m) :
    (equivOfEmbed f hinj i : V) = f i := rfl

private lemma mapEquiv_edges_subset_restrict {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {f : Fin m → V}
    (hf : F.IsEmbed G f) :
    (F.mapEquiv (equivOfEmbed f (isEmbed_iff.mp hf).1)).edges ⊆
      (G.restrict (univ.image f)).edges := by
  intro e' he'
  rw [edges_mapEquiv] at he'; rcases mem_map.mp he' with ⟨e, heF, rfl⟩
  rw [mem_edges_restrict_iff]
  change (e.map _).map (Function.Embedding.subtype _) ∈ G.edges
  rw [Finset.map_map, Finset.map_eq_image]
  exact (isEmbed_iff.mp hf).2.image_mem heF

private lemma isKCenter_mapEquiv_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph 3 U} (φ : U ≃ V) {k : ℕ} {v : V} :
    IsKCenter (F.mapEquiv φ) k v ↔ IsKCenter F k (φ.symm v) := by
  have h : (F.isoMapEquiv φ) (φ.symm v) = v := by rw [isoMapEquiv_apply, φ.apply_symm_apply]
  conv_lhs => rw [← h]
  exact Iso.isKCenter_iff (F.isoMapEquiv φ)

private lemma isCenter_mapEquiv_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph 3 U} (φ : U ≃ V) {v : V} :
    IsCenter (F.mapEquiv φ) v ↔ IsCenter F (φ.symm v) := by
  rw [isCenter_def, isCenter_def]; exact isKCenter_mapEquiv_iff φ

private lemma edge_connects_l12_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges)
    (hneU : (e ∩ univ.image fU).Nonempty) (hneV : (e ∩ univ.image fV).Nonempty)
    (hnv2 : fV 2 ∉ e) :
    (#(e ∩ univ.image fU) = 2 ∧ #(e ∩ univ.image fV) = 1 ∧
      e ∩ univ.image fU = {fU 1, fU 4}) ∨
    (#(e ∩ univ.image fV) = 2 ∧ #(e ∩ univ.image fU) = 1 ∧
      ∀ u ∈ e ∩ univ.image fU, u = fU 0 ∨ u = fU 1 ∨ u = fU 2) := by
  let U_set := univ.image fU; let V_set := univ.image fV
  let φU := equivOfEmbed fU (isEmbed_iff.mp hfU).1
  let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
  let U_sub := graphL12.mapEquiv φU; let V_sub := (loosePath 3 2).mapEquiv φV
  have hres := edgeConnectsSubsets_subhypergraph_of_not_isCenter hG.isLinear hG.not_embeds_p5
    (mapEquiv_edges_subset_restrict hfU) (mapEquiv_edges_subset_restrict hfV)
    ((Iso.isConnected_iff (isoMapEquiv φU _)).mp isConnected_graphL12)
    ((Iso.isConnected_iff (isoMapEquiv φV _)).mp (isConnected_loosePath_three 2))
    ((edgeConnectsSubsets_def G U_set V_set e).mpr ⟨hdisj, heG, hneU, hneV⟩)
    (fun u hu _ hc ↦ not_isCenter_graphL12 (φU.symm ⟨u, hu⟩) ((isCenter_mapEquiv_iff φU).mp hc))
    (fun v hv hve hc ↦ by
      have h2 := (isCenter_loosePath_two_iff _).mp ((isCenter_mapEquiv_iff φV).mp hc)
      have hv2 : (⟨v, hv⟩ : ↥V_set) = φV 2 := by rw [← h2, φV.apply_symm_apply]
      have hv2' : v = fV 2 := (congrArg Subtype.val hv2).trans (equivOfEmbed_apply fV _ 2)
      exact hnv2 (hv2' ▸ hve))
  rcases hres with ⟨hcU, hcV, hcpU, _⟩ | ⟨hcV, hcU, _, h2cU⟩
  · refine Or.inl ⟨hcU, hcV, ?_⟩
    have hsymm : (graphL12.isoMapEquiv φU).symm.toEmbedding = φU.symm.toEmbedding := by
      ext q; simp [Iso.symm_toEquiv]
    have hcp12 : ((e ∩ U_set).subtype (· ∈ U_set)).map φU.symm.toEmbedding ∈
        centerPairs graphL12 := by
      rw [mem_centerPairs_iff, ← hsymm, Iso.isCenterPair_map_iff (graphL12.isoMapEquiv φU).symm]
      exact hcpU
    rw [centerPairs_graphL12_eq, mem_singleton] at hcp12
    have h1 := congrArg (Finset.map φU.toEmbedding) hcp12
    rw [Finset.map_map] at h1
    have hmap_sub : ((e ∩ U_set).subtype (· ∈ U_set)).map
        (φU.symm.toEmbedding.trans φU.toEmbedding) =
        (e ∩ U_set).subtype (· ∈ U_set) := by
      ext q; simp
    rw [hmap_sub] at h1
    have h2 := congrArg (Finset.map (Function.Embedding.subtype (· ∈ U_set))) h1
    have hm : ((e ∩ U_set).subtype (· ∈ U_set)).map (Function.Embedding.subtype _) =
        e ∩ U_set := by
      ext z; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hze, hzx⟩ ↦ hzx ▸ hze, fun hz ↦ ⟨z, (mem_inter.mp hz).2, hz, rfl⟩⟩
    have hφU : ∀ i : Fin 8, (φU i : V) = fU i := fun _ ↦ rfl
    rw [hm] at h2
    simpa [Finset.map_insert, Finset.map_singleton, hφU] using h2
  · refine Or.inr ⟨hcV, hcU, fun u hu ↦ ?_⟩
    rcases mem_inter.mp hu with ⟨hue, huU⟩
    have hm : φU.symm ⟨u, huU⟩ ∈ twoCenters graphL12 :=
      mem_twoCenters_iff.mpr ((isKCenter_mapEquiv_iff φU).mp (h2cU u huU hue))
    rw [twoCenters_graphL12_eq, mem_insert, mem_insert, mem_singleton] at hm
    have hφU : ∀ i : Fin 8, (φU i : V) = fU i := fun _ ↦ rfl
    have apply_val : ∀ k : Fin 8, φU.symm ⟨u, huU⟩ = k → u = fU k := fun k hk ↦ by
      have h := congrArg (fun x ↦ (φU x).1) hk
      simpa [hφU] using h
    rcases hm with h0 | h1 | h2
    · exact Or.inl (apply_val 0 h0)
    · exact Or.inr (Or.inl (apply_val 1 h1))
    · exact Or.inr (Or.inr (apply_val 2 h2))

end WitnessHelpers

/-! ### 2. Analysis of `S = {u_7, u_8}` and Reduction to `u_8 v_3 u_1 ∈ E(G)` -/

section VertexPairS

private def S_l12 {V : Type*} [DecidableEq V] (fU : Fin 8 → V) : Finset V :=
  {fU 6, fU 7}

private lemma ne_of_disjoint_UV {V : Type*} [DecidableEq V] {fU : Fin 8 → V} {fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) (i : Fin 8) (j : Fin 5) :
    fU i ≠ fV j :=
  disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ i)) _
    (mem_image_of_mem fV (mem_univ j))

private def pairInL12 (a b : Fin 8) : Bool :=
  ([{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}] : List (Finset (Fin 8))).any
    fun e ↦ decide (a ∈ e ∧ b ∈ e)

private lemma exists_edge_of_pairInL12 {a b : Fin 8} (h : pairInL12 a b = true) :
    ∃ e ∈ graphL12.edges, a ∈ e ∧ b ∈ e := by
  rw [edges_graphL12]; revert a b h; decide

private lemma seven_mem_imp_six_mem_graphL12 {e : Finset (Fin 8)} (he : e ∈ graphL12.edges)
    (h7 : (7 : Fin 8) ∈ e) : (6 : Fin 8) ∈ e := by
  rw [edges_graphL12] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> revert h7 <;> decide

private lemma fin8_pair_of_seven_avoid {a b : Fin 8} (hab : a < b)
    (ha1 : a ≠ 1) (ha6 : a ≠ 6) (ha7 : a ≠ 7)
    (hb1 : b ≠ 1) (hb6 : b ≠ 6) (hb7 : b ≠ 7) (hp : pairInL12 a b = false) :
    (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) := by
  revert a b hab ha1 ha6 ha7 hb1 hb6 hb7 hp; decide

private lemma pairInL12_false_of_seven_not_six {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU : Fin 8 → V}
    (hfU : graphL12.IsEmbed G fU) {h : Finset V} (hhG : h ∈ G.edges)
    (h7 : fU 7 ∈ h) (h6 : fU 6 ∉ h) {a b : Fin 8} (hab : a ≠ b)
    (ha : fU a ∈ h) (hb : fU b ∈ h) : pairInL12 a b = false := by
  by_contra htrue
  obtain ⟨e₀, he₀, hae, hbe⟩ := exists_edge_of_pairInL12 (Bool.eq_true_of_not_eq_false htrue)
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have heq := hlin.eq_of_pair_subset hhG ((isEmbed_iff.mp hfU).2.image_mem he₀)
    (hfU_inj.ne hab) ha hb (mem_image_of_mem fU hae) (mem_image_of_mem fU hbe)
  obtain ⟨k, hk, h7k⟩ := mem_image.mp (heq ▸ h7)
  have h7e : (7 : Fin 8) ∈ e₀ := hfU_inj h7k ▸ hk
  exact h6 (heq ▸ mem_image_of_mem fU (seven_mem_imp_six_mem_graphL12 he₀ h7e))

private lemma not_mem_one_of_seven_not_six {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU : Fin 8 → V}
    (hfU : graphL12.IsEmbed G fU) {h : Finset V} (hhG : h ∈ G.edges)
    (h7 : fU 7 ∈ h) (h6 : fU 6 ∉ h) : fU 1 ∉ h := fun h1 ↦
  absurd (pairInL12_false_of_seven_not_six hlin hfU hhG h7 h6 (by decide) h7 h1) (by decide)

private lemma absurd_edge_7_u_out_034 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {i : Fin 8} (hi : i = 0 ∨ i = 3 ∨ i = 4) {w : V}
    (hwU : w ∉ univ.image fU) (hwV : w ∉ univ.image fV)
    (hhG : ({fU 7, fU i, w} : Finset V) ∈ G.edges) : False := by
  have himg : evalTriple fU fV w w (.u 7, .u i, .w1) ∈ G.edges := by
    simpa [evalTriple, evalTok] using hhG
  rcases hi with rfl | rfl | rfl
  · exact not_disj_p4_of_seq hG hfU hfV hdisj w w [(.u 7, .u 0, .w1)]
      [.u 2, .u 3, .u 4, .u 5, .u 0, .w1, .u 7, .u 6, .u 1] (by decide)
      (by simp [himg]) (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (by simp)
  · exact not_disj_c4_of_seq hG hfU hfV hdisj w w [(.u 7, .u 3, .w1)]
      [.u 1, .u 0, .u 2, .u 4, .u 3, .w1, .u 7, .u 6] (by decide)
      (by simp [himg]) (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (by simp)
  · exact not_disj_c4_of_seq hG hfU hfV hdisj w w [(.u 7, .u 4, .w1)]
      [.u 1, .u 0, .u 2, .u 3, .u 4, .w1, .u 7, .u 6] (by decide)
      (by simp [himg]) (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (by simp)

private lemma absurd_edge_7_u_out {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {i : Fin 8} (hi1 : i ≠ 1) (hi6 : i ≠ 6) (hi7 : i ≠ 7) {w : V}
    (hwU : w ∉ univ.image fU) (hwV : w ∉ univ.image fV)
    (hhG : ({fU 7, fU i, w} : Finset V) ∈ G.edges) : False := by
  fin_cases i
  · exact absurd_edge_7_u_out_034 hG hfU hfV hdisj (Or.inl rfl) hwU hwV hhG
  · exact absurd rfl hi1
  · exact absurd_edge_7_u_out_034 hG (isEmbed_graphL12_swap0235 hfU) hfV
      (by rw [image_swap0235]; exact hdisj) (Or.inl rfl)
      (by rw [image_swap0235]; exact hwU) hwV hhG
  · exact absurd_edge_7_u_out_034 hG hfU hfV hdisj (Or.inr (Or.inl rfl)) hwU hwV hhG
  · exact absurd_edge_7_u_out_034 hG hfU hfV hdisj (Or.inr (Or.inr rfl)) hwU hwV hhG
  · exact absurd_edge_7_u_out_034 hG (isEmbed_graphL12_swap0235 hfU) hfV
      (by rw [image_swap0235]; exact hdisj) (Or.inr (Or.inl rfl))
      (by rw [image_swap0235]; exact hwU) hwV hhG
  · exact absurd rfl hi6
  · exact absurd rfl hi7

private lemma absurd_edge_7_0_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (hhG : ({fU 7, fU 0, fU 3} : Finset V) ∈ G.edges) : False :=
  not_disj_l14_of_seq hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .u 0, .u 3)]
    [.u 3, .u 4, .u 2, .u 0, .u 1, .u 6, .u 7] (by decide)
    (by simp [evalTriple, evalTok, hhG]) (by simp) (by simp) (by simp)

private lemma inter_V_nonempty_of_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hhG : h ∈ G.edges) (h7 : fU 7 ∈ h) (h6 : fU 6 ∉ h) :
    (h ∩ univ.image fV).Nonempty := by
  by_contra hdisjV
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisjV
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have h1_not := not_mem_one_of_seven_not_six hG.isLinear hfU hhG h7 h6
  obtain ⟨y, z, hyz, hy7, hz7, hh_eq⟩ := exists_other_two_of_mem_edge hhG h7
  have hyV : y ∉ univ.image fV := disjoint_left.mp hdisjV (hh_eq ▸ by simp)
  have hzV : z ∉ univ.image fV := disjoint_left.mp hdisjV (hh_eq ▸ by simp)
  have hy_ne6 : y ≠ fU 6 := fun heq ↦ h6 (hh_eq ▸ heq ▸ by simp)
  have hz_ne6 : z ≠ fU 6 := fun heq ↦ h6 (hh_eq ▸ heq ▸ by simp)
  have hy_ne1 : y ≠ fU 1 := fun heq ↦ h1_not (hh_eq ▸ heq ▸ by simp)
  have hz_ne1 : z ≠ fU 1 := fun heq ↦ h1_not (hh_eq ▸ heq ▸ by simp)
  by_cases hyU : y ∈ univ.image fU <;> by_cases hzU : z ∈ univ.image fU
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨b, _, rfl⟩ := mem_image.mp hzU
    have hab : a ≠ b := fun heq ↦ hyz (congrArg fU heq)
    have step : ∀ a b : Fin 8, a < b → a ≠ 1 → a ≠ 6 → a ≠ 7 → b ≠ 1 → b ≠ 6 → b ≠ 7 →
        ({fU 7, fU a, fU b} : Finset V) ∈ G.edges → False :=
      fun a b hlt ha1 ha6 ha7 hb1 hb6 hb7 hmem ↦ by
        have hbad := pairInL12_false_of_seven_not_six hG.isLinear hfU hmem (by simp)
          (by simp only [mem_insert, mem_singleton, hfU_inj.eq_iff, not_or]
              exact ⟨by decide, ha6.symm, hb6.symm⟩) (ne_of_lt hlt) (by simp) (by simp)
        rcases fin8_pair_of_seven_avoid hlt ha1 ha6 ha7 hb1 hb6 hb7 hbad with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd_edge_7_0_3 hG hfU hfV hdisj hmem
        · exact absurd_edge_7_0_3 hG (isEmbed_graphL12_swap0235 hfU) hfV
            (by rw [image_swap0235]; exact hdisj) hmem
        · exact not_disj_c4_of_seq hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .u 3, .u 5)]
            [.u 0, .u 4, .u 5, .u 3, .u 7, .u 6, .u 1, .u 2] (by decide)
            (by simp [evalTriple, evalTok, hmem]) (by simp) (by simp) (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact step a b hlt (fun heq ↦ hy_ne1 (congrArg fU heq))
        (fun heq ↦ hy_ne6 (congrArg fU heq)) (fun heq ↦ hy7 (congrArg fU heq))
        (fun heq ↦ hz_ne1 (congrArg fU heq)) (fun heq ↦ hz_ne6 (congrArg fU heq))
        (fun heq ↦ hz7 (congrArg fU heq)) (hh_eq ▸ hhG)
    · exact step b a hgt (fun heq ↦ hz_ne1 (congrArg fU heq))
        (fun heq ↦ hz_ne6 (congrArg fU heq)) (fun heq ↦ hz7 (congrArg fU heq))
        (fun heq ↦ hy_ne1 (congrArg fU heq)) (fun heq ↦ hy_ne6 (congrArg fU heq))
        (fun heq ↦ hy7 (congrArg fU heq)) ((hh_eq.trans (triple_perm_021 _ _ _)) ▸ hhG)
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hyU
    exact absurd_edge_7_u_out hG hfU hfV hdisj
      (fun heq ↦ hy_ne1 (congrArg fU heq)) (fun heq ↦ hy_ne6 (congrArg fU heq))
      (fun heq ↦ hy7 (congrArg fU heq)) hzU hzV (hh_eq ▸ hhG)
  · obtain ⟨b, _, rfl⟩ := mem_image.mp hzU
    exact absurd_edge_7_u_out hG hfU hfV hdisj
      (fun heq ↦ hz_ne1 (congrArg fU heq)) (fun heq ↦ hz_ne6 (congrArg fU heq))
      (fun heq ↦ hz7 (congrArg fU heq)) hyU hyV ((hh_eq.trans (triple_perm_021 _ _ _)) ▸ hhG)
  · exact not_disj_p4_of_seq hG hfU hfV hdisj y z [(.u 7, .w1, .w2)]
      [.u 5, .u 4, .u 0, .u 2, .u 1, .u 6, .u 7, .w1, .w2] (by decide)
      (by simp [evalTriple, evalTok, ← hh_eq, hhG])
      (fun _ ↦ ⟨hyU, hyV⟩) (fun _ ↦ ⟨hzU, hzV⟩) (fun _ _ ↦ hyz)

private lemma inter_V_nonempty_of_incEdgesAt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hh : h ∈ incEdgesAt G (S_l12 fU) 1) :
    (h ∩ univ.image fV).Nonempty := by
  rcases mem_incEdgesAt_iff.mp hh with ⟨hhG, hc1⟩
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  have hx := hx_eq ▸ mem_singleton_self x
  have hxh := (mem_inter.mp hx).1
  have hxS := (mem_inter.mp hx).2
  have hfU_inj := (isEmbed_iff.mp hfU).1
  simp only [S_l12, mem_insert, mem_singleton] at hxS
  rcases hxS with rfl | rfl
  · have h7_not : fU 7 ∉ h := fun h7 ↦ by
      have hm : fU 7 ∈ h ∩ S_l12 fU := mem_inter.mpr ⟨h7, by simp [S_l12]⟩
      rw [hx_eq, mem_singleton] at hm
      exact absurd (hfU_inj hm) (by decide)
    exact inter_V_nonempty_of_seven hG (isEmbed_graphL12_swap67 hfU) hfV
      (by rw [image_swap67]; exact hdisj) hhG hxh h7_not
  · have h6_not : fU 6 ∉ h := fun h6 ↦ by
      have hm : fU 6 ∈ h ∩ S_l12 fU := mem_inter.mpr ⟨h6, by simp [S_l12]⟩
      rw [hx_eq, mem_singleton] at hm
      exact absurd (hfU_inj hm) (by decide)
    exact inter_V_nonempty_of_seven hG hfU hfV hdisj hhG hxh h6_not

private lemma u'_in_024_of_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hhG : h ∈ G.edges) (h7 : fU 7 ∈ h) (h6 : fU 6 ∉ h)
    (hv2 : fV 2 ∈ h) (hinterV : h ∩ univ.image fV = {fV 2}) :
    ∃ u' : V, (u' = fU 0 ∨ u' = fU 2 ∨ u' = fU 4) ∧ h = {fU 7, u', fV 2} := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  obtain ⟨u', hu'7, hu'v2, hh_eq⟩ := exists_third_of_two_mem_edge hhG
    (ne_of_disjoint_UV hdisj 7 2) h7 hv2
  have hu'V : u' ∉ univ.image fV := fun hu'V ↦ hu'v2 <|
    mem_singleton.mp (hinterV ▸ mem_inter.mpr ⟨hh_eq ▸ by simp, hu'V⟩)
  have hu'6 : u' ≠ fU 6 := fun heq ↦ h6 (hh_eq ▸ heq ▸ by simp)
  have hu'1 : u' ≠ fU 1 := fun heq ↦
    not_mem_one_of_seven_not_six hG.isLinear hfU hhG h7 h6 (hh_eq ▸ heq ▸ by simp)
  by_cases hu'U : u' ∈ univ.image fU
  · obtain ⟨i, _, hi⟩ := mem_image.mp hu'U
    subst hi
    fin_cases i
    · exact ⟨fU 0, Or.inl rfl, hh_eq⟩
    · exact absurd rfl hu'1
    · exact ⟨fU 2, Or.inr (Or.inl rfl), hh_eq⟩
    · have hh3 : ({fU 7, fU 3, fV 2} : Finset V) = h := by
        simpa [triple_perm_021] using hh_eq.symm
      exact False.elim <| not_p5_of_seq hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .u 3, .v 2)]
        [.u 5, .u 4, .u 0, .u 2, .u 1, .u 6, .u 7, .u 3, .v 2, .v 1, .v 0] (by decide)
        (by simpa [evalTriple, evalTok, hh3] using hhG) (by simp) (by simp) (by simp)
    · exact ⟨fU 4, Or.inr (Or.inr rfl), hh_eq⟩
    · have hh5 : ({fU 7, fU 5, fV 2} : Finset V) = h := by
        simpa [triple_perm_021] using hh_eq.symm
      exact False.elim <| not_p5_of_seq hG hfU hfV hdisj (fU 0) (fU 0) [(.u 7, .u 5, .v 2)]
        [.u 3, .u 4, .u 2, .u 0, .u 1, .u 6, .u 7, .u 5, .v 2, .v 1, .v 0] (by decide)
        (by simpa [evalTriple, evalTok, hh5] using hhG) (by simp) (by simp) (by simp)
    · exact absurd rfl hu'6
    · exact absurd rfl hu'7
  · exact False.elim <| not_p5_of_seq hG hfU hfV hdisj u' u' [(.u 7, .w1, .v 2)]
      [.u 5, .u 4, .u 0, .u 2, .u 1, .u 6, .u 7, .w1, .v 2, .v 1, .v 0] (by decide)
      (by simp [evalTriple, evalTok, ← hh_eq, hhG])
      (fun _ ↦ ⟨hu'U, hu'V⟩) (by simp) (by simp)

private lemma mem_incEdgesAt_S_one_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hh : h ∈ incEdgesAt G (S_l12 fU) 1) :
    fV 2 ∈ h ∧ ∃ x u' : V, (x = fU 6 ∨ x = fU 7) ∧
      (u' = fU 0 ∨ u' = fU 2 ∨ u' = fU 4) ∧ h = {x, u', fV 2} := by
  have hhG := (mem_incEdgesAt_iff.mp hh).1
  have hc1 := (mem_incEdgesAt_iff.mp hh).2
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  have hx := hx_eq ▸ mem_singleton_self x
  have hxh := (mem_inter.mp hx).1
  have hxS := (mem_inter.mp hx).2
  have hxU : x ∈ univ.image fU := by
    simp only [S_l12, mem_insert, mem_singleton] at hxS
    rcases hxS with rfl | rfl <;> exact mem_image_of_mem fU (mem_univ _)
  have hneU : (h ∩ univ.image fU).Nonempty := ⟨x, mem_inter.mpr ⟨hxh, hxU⟩⟩
  have hneV := inter_V_nonempty_of_incEdgesAt_one hG hfU hfV hdisj hh
  have hv2 : fV 2 ∈ h := by
    by_contra hnv2
    rcases edge_connects_l12_p2 hG hfU hfV hdisj hhG hneU hneV hnv2 with
      ⟨_, _, hcp⟩ | ⟨_, _, h2c⟩
    · have hm : x ∈ ({fU 1, fU 4} : Finset V) := hcp ▸ mem_inter.mpr ⟨hxh, hxU⟩
      simp only [S_l12, mem_insert, mem_singleton] at hxS hm
      rcases hxS with rfl | rfl <;> rcases hm with hm | hm <;>
        exact absurd ((isEmbed_iff.mp hfU).1 hm) (by decide)
    · have hm := h2c x (mem_inter.mpr ⟨hxh, hxU⟩)
      simp only [S_l12, mem_insert, mem_singleton] at hxS
      rcases hxS with rfl | rfl <;> rcases hm with hm | hm | hm <;>
        exact absurd ((isEmbed_iff.mp hfU).1 hm) (by decide)
  have hinterV : h ∩ univ.image fV = {fV 2} := by
    ext z; simp only [mem_inter, mem_singleton]
    refine ⟨fun ⟨hzh, hzV⟩ ↦ by_contra fun hzv2 ↦ ?_,
      fun h2 ↦ h2 ▸ ⟨hv2, mem_image_of_mem fV (mem_univ 2)⟩⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hzV
    have hj2 : j ≠ 2 := fun hj ↦ hzv2 (congrArg fV hj)
    have hV_sub : ∃ eV ∈ (loosePath 3 2).edges, ({fV j, fV 2} : Finset V) ⊆ eV.image fV := by
      rw [edges_loosePath_two]
      fin_cases j
      · exact ⟨{0, 1, 2}, by simp, by simp [insert_subset_iff]⟩
      · exact ⟨{0, 1, 2}, by simp, by simp⟩
      · exact absurd rfl hj2
      · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
      · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
    obtain ⟨eV, heV, hsub⟩ := hV_sub
    have heq := hG.isLinear.eq_of_pair_subset hhG ((isEmbed_iff.mp hfV).2.image_mem heV)
      ((isEmbed_iff.mp hfV).1.ne hj2) hzh hv2 (hsub (by simp)) (hsub (by simp))
    have hxV : x ∈ univ.image fV := by
      rcases mem_image.mp (heq ▸ hxh) with ⟨k, _, rfl⟩
      exact mem_image_of_mem fV (mem_univ k)
    exact disjoint_left.mp hdisj hxU hxV
  have hfU_inj := (isEmbed_iff.mp hfU).1
  simp only [S_l12, mem_insert, mem_singleton] at hxS
  refine ⟨hv2, ?_⟩
  rcases hxS with rfl | rfl
  · have h7_not : fU 7 ∉ h := fun h7 ↦ by
      have hm : fU 7 ∈ h ∩ S_l12 fU := mem_inter.mpr ⟨h7, by simp [S_l12]⟩
      rw [hx_eq, mem_singleton] at hm
      exact absurd (hfU_inj hm) (by decide)
    obtain ⟨u', hu', hh_eq⟩ := u'_in_024_of_seven hG (isEmbed_graphL12_swap67 hfU) hfV
      (by rw [image_swap67]; exact hdisj) hhG hxh h7_not hv2 hinterV
    exact ⟨fU 6, u', Or.inl rfl, hu', hh_eq⟩
  · have h6_not : fU 6 ∉ h := fun h6 ↦ by
      have hm : fU 6 ∈ h ∩ S_l12 fU := mem_inter.mpr ⟨h6, by simp [S_l12]⟩
      rw [hx_eq, mem_singleton] at hm
      exact absurd (hfU_inj hm) (by decide)
    obtain ⟨u', hu', hh_eq⟩ := u'_in_024_of_seven hG hfU hfV hdisj hhG hxh h6_not hv2 hinterV
    exact ⟨fU 7, u', Or.inr rfl, hu', hh_eq⟩

private lemma exists_edge_7_0_v2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    ∃ fU' : Fin 8 → V, graphL12.IsEmbed G fU' ∧
      Disjoint (univ.image fU') (univ.image fV) ∧
      ({fU' 7, fU' 0, fV 2} : Finset V) ∈ G.edges := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hS_card : #(S_l12 fU) = 2 := card_pair (hfU_inj.ne (by decide))
  have h3le : 3 ≤ #(incEdgesSet G (S_l12 fU)) := by
    have hmul := hG.mul_card_le_incEdgesSet (S_l12 fU)
    rw [hS_card] at hmul; omega
  have hE3 : #(incEdgesAt G (S_l12 fU) 3) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    have hle : #(e ∩ S_l12 fU) ≤ #(S_l12 fU) := card_le_card inter_subset_right
    have hc3 := (mem_incEdgesAt_iff.mp he).2
    omega
  have hE2 : #(incEdgesAt G (S_l12 fU) 2) ≤ 1 := card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
    rcases mem_incEdgesAt_iff.mp h₁ with ⟨he₁G, hc₁⟩
    rcases mem_incEdgesAt_iff.mp h₂ with ⟨he₂G, hc₂⟩
    have hsub₁ : S_l12 fU ⊆ e₁ :=
      (eq_of_subset_of_card_le inter_subset_right (by rw [hc₁, hS_card])).symm.trans_subset
        inter_subset_left
    have hsub₂ : S_l12 fU ⊆ e₂ :=
      (eq_of_subset_of_card_le inter_subset_right (by rw [hc₂, hS_card])).symm.trans_subset
        inter_subset_left
    exact hG.isLinear.eq_of_pair_subset he₁G he₂G (hfU_inj.ne (by decide : (6 : Fin 8) ≠ 7))
      (hsub₁ (by simp [S_l12])) (hsub₁ (by simp [S_l12]))
      (hsub₂ (by simp [S_l12])) (hsub₂ (by simp [S_l12]))
  have hpart := card_incEdgesSet_eq_add G (S_l12 fU)
  have h2le : 1 < #(incEdgesAt G (S_l12 fU) 1) := by omega
  obtain ⟨h₁, hh₁, h₂, hh₂, hh₁₂⟩ := one_lt_card.mp h2le
  obtain ⟨hv2₁, x₁, u₁, hx₁, hu₁, hh₁_eq⟩ := mem_incEdgesAt_S_one_decomp hG hfU hfV hdisj hh₁
  obtain ⟨hv2₂, x₂, u₂, hx₂, hu₂, hh₂_eq⟩ := mem_incEdgesAt_S_one_decomp hG hfU hfV hdisj hh₂
  have hex : ∃ h ∈ incEdgesAt G (S_l12 fU) 1, fU 4 ∉ h := by
    by_contra hnone; push Not at hnone
    exact hh₁₂ (hG.isLinear.eq_of_pair_subset (mem_incEdgesAt_iff.mp hh₁).1
      (mem_incEdgesAt_iff.mp hh₂).1 (ne_of_disjoint_UV hdisj 4 2)
      (hnone h₁ hh₁) hv2₁ (hnone h₂ hh₂) hv2₂)
  obtain ⟨h, hh, h4_not⟩ := hex
  obtain ⟨_, x, u', hx, hu', hh_eq⟩ := mem_incEdgesAt_S_one_decomp hG hfU hfV hdisj hh
  have hhG : h ∈ G.edges := (mem_incEdgesAt_iff.mp hh).1
  have hu'02 : u' = fU 0 ∨ u' = fU 2 := by
    rcases hu' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hh_eq ▸ by simp) h4_not
  rcases hx with rfl | rfl <;> rcases hu'02 with rfl | rfl
  · exact ⟨fU ∘ swap67, isEmbed_graphL12_swap67 hfU, by rw [image_swap67]; exact hdisj,
      by simpa [hh_eq, swap67] using hhG⟩
  · exact ⟨(fU ∘ swap67) ∘ swap0235, isEmbed_graphL12_swap0235 (isEmbed_graphL12_swap67 hfU),
      by rw [image_swap0235, image_swap67]; exact hdisj,
      by simpa [hh_eq, swap67, swap0235] using hhG⟩
  · exact ⟨fU, hfU, hdisj, by simpa [hh_eq] using hhG⟩
  · exact ⟨fU ∘ swap0235, isEmbed_graphL12_swap0235 hfU,
      by rw [image_swap0235]; exact hdisj, by simpa [hh_eq, swap0235] using hhG⟩

end VertexPairS

/-! ### 3. Counting Incident Edges on `T = {v_1, v_2, v_4, v_5}` -/

section VertexSetT

private def T_p2 {V : Type*} [DecidableEq V] (fV : Fin 5 → V) : Finset V :=
  {fV 0, fV 1, fV 3, fV 4}

private lemma card_T_p2 {V : Type*} [DecidableEq V] {fV : Fin 5 → V}
    (hfV_inj : Function.Injective fV) : #(T_p2 fV) = 4 := by
  have himg : T_p2 fV = ({0, 1, 3, 4} : Finset (Fin 5)).image fV := by
    simp [T_p2, image_insert]
  rw [himg, card_image_of_injective _ hfV_inj]; decide

private lemma v2_notMem_T_p2 {V : Type*} [DecidableEq V] {fV : Fin 5 → V}
    (hfV_inj : Function.Injective fV) : fV 2 ∉ T_p2 fV := by
  simp only [T_p2, mem_insert, mem_singleton]
  rintro (h | h | h | h) <;> exact absurd (hfV_inj h) (by decide)

private lemma mem_V_iff_mem_T_or_v2 {V : Type*} [DecidableEq V] (fV : Fin 5 → V) (z : V) :
    z ∈ univ.image fV ↔ z = fV 2 ∨ z ∈ T_p2 fV := by
  simp only [mem_image, mem_univ, true_and, T_p2, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

private lemma card_incEdgesAt_T_three_eq_zero {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    #(incEdgesAt G (T_p2 fV) 3) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc3⟩
  have he3 := G.edge_card e heG
  have heT : e ⊆ T_p2 fV :=
    (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans_subset inter_subset_right
  have hv2_not : fV 2 ∉ e := fun hv2 ↦ v2_notMem_T_p2 (isEmbed_iff.mp hfV).1 (heT hv2)
  let A : Finset V := {fV 0, fV 1}
  let B : Finset V := {fV 3, fV 4}
  have he_sub : e ⊆ (e ∩ A) ∪ (e ∩ B) := fun z hz ↦ by
    have hzT := heT hz
    simp only [T_p2, mem_insert, mem_singleton] at hzT
    rcases hzT with rfl | rfl | rfl | rfl <;> simp [A, B, hz]
  have hleA : #(e ∩ A) ≤ 2 := (card_le_card inter_subset_right).trans (card_insert_le _ _)
  have hleB : #(e ∩ B) ≤ 2 := (card_le_card inter_subset_right).trans (card_insert_le _ _)
  have hsum := (card_le_card he_sub).trans (card_union_le _ _)
  rw [he3] at hsum
  have hfV_inj := (isEmbed_iff.mp hfV).1
  rcases (by omega : #(e ∩ A) = 2 ∨ #(e ∩ B) = 2) with hA | hB
  · have hA_sub : A ⊆ e := (eq_of_subset_of_card_le inter_subset_right
      (by have := card_pair (hfV_inj.ne (by decide : (0 : Fin 5) ≠ 1)); rw [← hA] at this; exact
        this.le)).symm.trans_subset inter_subset_left
    have he0G := edge_fV hfV (a := 0) (b := 1) (c := 2) (by rw [edges_loosePath_two]; simp)
    have heq := hlin.eq_of_pair_subset heG he0G (hfV_inj.ne (by decide : (0 : Fin 5) ≠ 1))
      (hA_sub (by simp [A])) (hA_sub (by simp [A])) (by simp) (by simp)
    exact hv2_not (by rw [heq]; simp)
  · have hB_sub : B ⊆ e := (eq_of_subset_of_card_le inter_subset_right
      (by have := card_pair (hfV_inj.ne (by decide : (3 : Fin 5) ≠ 4)); rw [← hB] at this; exact
        this.le)).symm.trans_subset inter_subset_left
    have he1G := edge_fV hfV (a := 2) (b := 3) (c := 4) (by rw [edges_loosePath_two]; simp)
    have heq := hlin.eq_of_pair_subset heG he1G (hfV_inj.ne (by decide : (3 : Fin 5) ≠ 4))
      (hB_sub (by simp [B])) (hB_sub (by simp [B])) (by simp) (by simp)
    exact hv2_not (by rw [heq]; simp)

private lemma v2_notMem_of_incEdgesAt_T_one_or_two {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) {e : Finset V} (heG : e ∈ G.edges)
    (hneT : (e ∩ T_p2 fV).Nonempty)
    (he_notV : e ≠ {fV 0, fV 1, fV 2} ∧ e ≠ {fV 2, fV 3, fV 4}) : fV 2 ∉ e := by
  intro hv2
  obtain ⟨t, ht⟩ := hneT
  rcases mem_inter.mp ht with ⟨hte, htT⟩
  have hfV_inj := (isEmbed_iff.mp hfV).1
  simp only [T_p2, mem_insert, mem_singleton] at htT
  rcases htT with rfl | rfl | rfl | rfl
  · exact he_notV.1 <| hlin.eq_of_pair_subset heG
      (edge_fV hfV (a := 0) (b := 1) (c := 2) (by rw [edges_loosePath_two]; simp))
      (hfV_inj.ne (by decide : (0 : Fin 5) ≠ 2)) hte hv2 (by simp) (by simp)
  · exact he_notV.1 <| hlin.eq_of_pair_subset heG
      (edge_fV hfV (a := 0) (b := 1) (c := 2) (by rw [edges_loosePath_two]; simp))
      (hfV_inj.ne (by decide : (1 : Fin 5) ≠ 2)) hte hv2 (by simp) (by simp)
  · exact he_notV.2 <| hlin.eq_of_pair_subset heG
      (edge_fV hfV (a := 2) (b := 3) (c := 4) (by rw [edges_loosePath_two]; simp))
      (hfV_inj.ne (by decide : (3 : Fin 5) ≠ 2)) hte hv2 (by simp) (by simp)
  · exact he_notV.2 <| hlin.eq_of_pair_subset heG
      (edge_fV hfV (a := 2) (b := 3) (c := 4) (by rw [edges_loosePath_two]; simp))
      (hfV_inj.ne (by decide : (4 : Fin 5) ≠ 2)) hte hv2 (by simp) (by simp)

private lemma inter_V_eq_inter_T_of_not_v2 {V : Type*} [DecidableEq V] (fV : Fin 5 → V)
    {e : Finset V} (hv2 : fV 2 ∉ e) : e ∩ univ.image fV = e ∩ T_p2 fV := by
  ext z; simp only [mem_inter, mem_V_iff_mem_T_or_v2]
  exact ⟨fun ⟨hze, hz⟩ ↦ ⟨hze, hz.elim (fun h ↦ absurd (h ▸ hze) hv2) id⟩,
    fun ⟨hze, hzT⟩ ↦ ⟨hze, Or.inr hzT⟩⟩

private lemma card_incEdgesAt_T_one_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (h70 : ({fU 7, fU 0, fV 2} : Finset V) ∈ G.edges) :
    #(incEdgesAt G (T_p2 fV) 1) ≤ 1 := by
  have hfV_inj := (isEmbed_iff.mp hfV).1
  have h14_mem : ∀ e ∈ incEdgesAt G (T_p2 fV) 1, ({fU 1, fU 4} : Finset V) ⊆ e := by
    intro e he
    rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc1⟩
    have hv2 : fV 2 ∉ e := v2_notMem_of_incEdgesAt_T_one_or_two hG.isLinear hfV heG
      (card_pos.mp (by omega)) ⟨fun h ↦ by
        have hc2 : #(({fV 0, fV 1, fV 2} : Finset V) ∩ T_p2 fV) = 2 := by
          have hs : ({fV 0, fV 1, fV 2} : Finset V) ∩ T_p2 fV = {fV 0, fV 1} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, T_p2]
            exact ⟨fun ⟨h1, h2⟩ ↦ by rcases h1 with rfl | rfl | rfl <;>
              first
              | simp
              | exact absurd h2 (by simpa [T_p2] using v2_notMem_T_p2 hfV_inj),
              fun h ↦ by rcases h with rfl | rfl <;> simp⟩
          rw [hs, card_pair (hfV_inj.ne (by decide))]
        rw [h, hc2] at hc1; omega,
      fun h ↦ by
        have hc2 : #(({fV 2, fV 3, fV 4} : Finset V) ∩ T_p2 fV) = 2 := by
          have hs : ({fV 2, fV 3, fV 4} : Finset V) ∩ T_p2 fV = {fV 3, fV 4} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, T_p2]
            exact ⟨fun ⟨h1, h2⟩ ↦ by rcases h1 with rfl | rfl | rfl <;>
              first
              | simp
              | exact absurd h2 (by simpa [T_p2] using v2_notMem_T_p2 hfV_inj),
              fun h ↦ by rcases h with rfl | rfl <;> simp⟩
          rw [hs, card_pair (hfV_inj.ne (by decide))]
        rw [h, hc2] at hc1; omega⟩
    have heV_eq : e ∩ univ.image fV = e ∩ T_p2 fV := inter_V_eq_inter_T_of_not_v2 fV hv2
    have hcV1 : #(e ∩ univ.image fV) = 1 := by rw [heV_eq, hc1]
    obtain ⟨t, ht_eq⟩ := card_eq_one.mp hcV1
    have ht_mem := ht_eq ▸ mem_singleton_self t
    have hte := (mem_inter.mp ht_mem).1
    have htV := (mem_inter.mp ht_mem).2
    have htv2 : t ≠ fV 2 := fun h ↦ hv2 (h ▸ hte)
    have hneU : (e ∩ univ.image fU).Nonempty := by
      by_contra hdisjU
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisjU
      have hsdiff_card : #(e.erase t) = 2 := by rw [card_erase_of_mem hte, G.edge_card e heG]
      obtain ⟨a, b, hab, hsdiff⟩ := card_eq_two.mp hsdiff_card
      have ha_m := mem_erase.mp (hsdiff ▸ mem_insert_self a {b})
      have hb_m := mem_erase.mp (hsdiff ▸ mem_insert_of_mem (mem_singleton_self b))
      have haV : a ∉ univ.image fV := fun haV ↦ ha_m.1 <|
        mem_singleton.mp (ht_eq ▸ mem_inter.mpr ⟨ha_m.2, haV⟩)
      have hbV : b ∉ univ.image fV := fun hbV ↦ hb_m.1 <|
        mem_singleton.mp (ht_eq ▸ mem_inter.mpr ⟨hb_m.2, hbV⟩)
      have haU : a ∉ univ.image fU := disjoint_left.mp hdisjU ha_m.2
      have hbU : b ∉ univ.image fU := disjoint_left.mp hdisjU hb_m.2
      have he_eq : e = {a, b, t} :=
        ((insert_erase hte).symm.trans (by rw [hsdiff])).trans (triple_perm_120 t a b).symm
      obtain ⟨fV', hfV', hV'_eq, hfV'2, hfV'0⟩ := p2_perm_to_zero hfV htV htv2
      have hdisj' : Disjoint (univ.image fU) (univ.image fV') := by rw [hV'_eq]; exact hdisj
      have hex₁ : evalTriple fU fV' a b (.v 0, .w1, .w2) ∈ G.edges := by
        simpa [evalTriple, evalTok, hfV'0, triple_perm_120, ← he_eq] using heG
      have hex₂ : evalTriple fU fV' a b (.u 7, .u 0, .v 2) ∈ G.edges := by
        simpa [evalTriple, evalTok, hfV'2] using h70
      exact not_p5_of_seq hG hfU hfV' hdisj' a b [(.v 0, .w1, .w2), (.u 7, .u 0, .v 2)]
        [.w1, .w2, .v 0, .v 1, .v 2, .u 7, .u 0, .u 5, .u 4, .u 3, .u 2] (by decide)
        (fun t ht ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> assumption)
        (fun _ ↦ ⟨haU, by rw [hV'_eq]; exact haV⟩)
        (fun _ ↦ ⟨hbU, by rw [hV'_eq]; exact hbV⟩) (fun _ _ ↦ hab)
    rcases edge_connects_l12_p2 hG hfU hfV hdisj heG hneU ⟨t, ht_mem⟩ hv2 with
      ⟨_, _, hcp⟩ | ⟨hc2, _⟩
    · intro z hz; exact (mem_inter.mp (hcp ▸ hz)).1
    · omega
  exact card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦
    hG.isLinear.eq_of_pair_subset (mem_incEdgesAt_iff.mp h₁).1
      (mem_incEdgesAt_iff.mp h₂).1 ((isEmbed_iff.mp hfU).1.ne (by decide : (1 : Fin 8) ≠ 4))
      (h14_mem e₁ h₁ (by simp)) (h14_mem e₁ h₁ (by simp))
      (h14_mem e₂ h₂ (by simp)) (h14_mem e₂ h₂ (by simp))

private lemma card_incEdgesAt_T_two_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (h70 : ({fU 7, fU 0, fV 2} : Finset V) ∈ G.edges) :
    #(incEdgesAt G (T_p2 fV) 2) ≤ 4 := by
  let F_T : Finset (Finset V) := {{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}}
  let E₂' : Finset (Finset V) := incEdgesAt G (T_p2 fV) 2 \ F_T
  have hfV_inj := (isEmbed_iff.mp hfV).1
  have hu0_mem : ∀ g ∈ E₂', fU 0 ∈ g := fun g hg ↦ by
    rcases mem_sdiff.mp hg with ⟨hg2, hg_notFT⟩
    rcases mem_incEdgesAt_iff.mp hg2 with ⟨hgG, hc2⟩
    have hg_ne0 : g ≠ {fV 0, fV 1, fV 2} := fun h ↦ hg_notFT (h ▸ by simp [F_T])
    have hg_ne1 : g ≠ {fV 2, fV 3, fV 4} := fun h ↦ hg_notFT (h ▸ by simp [F_T])
    have hv2 : fV 2 ∉ g := v2_notMem_of_incEdgesAt_T_one_or_two hG.isLinear hfV hgG
      (card_pos.mp (by omega)) ⟨hg_ne0, hg_ne1⟩
    have hgV_eq : g ∩ univ.image fV = g ∩ T_p2 fV := inter_V_eq_inter_T_of_not_v2 fV hv2
    have hcV2 : #(g ∩ univ.image fV) = 2 := by rw [hgV_eq, hc2]
    obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp hc2
    have hx := hxy_eq ▸ mem_insert_self x {y}
    have hy := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hxT := (mem_inter.mp hx).2; have hyT := (mem_inter.mp hy).2
    have hnot01 : ¬ (x ∈ ({fV 0, fV 1} : Finset V) ∧ y ∈ ({fV 0, fV 1} : Finset V)) := by
      rintro ⟨hx01, hy01⟩
      simp only [mem_insert, mem_singleton] at hx01 hy01
      rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
      · exact absurd rfl hxy
      · exact hg_ne0 <| hG.isLinear.eq_of_pair_subset hgG
          (edge_fV hfV (a := 0) (b := 1) (c := 2) (by rw [edges_loosePath_two]; simp)) hxy
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by simp) (by simp)
      · exact hg_ne0 <| hG.isLinear.eq_of_pair_subset hgG
          (edge_fV hfV (a := 0) (b := 1) (c := 2) (by rw [edges_loosePath_two]; simp)) hxy
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by simp) (by simp)
      · exact absurd rfl hxy
    have hnot34 : ¬ (x ∈ ({fV 3, fV 4} : Finset V) ∧ y ∈ ({fV 3, fV 4} : Finset V)) := by
      rintro ⟨hx34, hy34⟩
      simp only [mem_insert, mem_singleton] at hx34 hy34
      rcases hx34 with rfl | rfl <;> rcases hy34 with rfl | rfl
      · exact absurd rfl hxy
      · exact hg_ne1 <| hG.isLinear.eq_of_pair_subset hgG
          (edge_fV hfV (a := 2) (b := 3) (c := 4) (by rw [edges_loosePath_two]; simp)) hxy
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by simp) (by simp)
      · exact hg_ne1 <| hG.isLinear.eq_of_pair_subset hgG
          (edge_fV hfV (a := 2) (b := 3) (c := 4) (by rw [edges_loosePath_two]; simp)) hxy
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by simp) (by simp)
      · exact absurd rfl hxy
    obtain ⟨t₁, t₂, ht₁₂, ht₁, ht₂, hpair_eq⟩ :
        ∃ t₁ t₂ : V, t₁ ≠ t₂ ∧ (t₁ = fV 0 ∨ t₁ = fV 1) ∧ (t₂ = fV 3 ∨ t₂ = fV 4) ∧
          ({x, y} : Finset V) = {t₁, t₂} := by
      simp only [T_p2, mem_insert, mem_singleton] at hxT hyT
      rcases hxT with rfl | rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact absurd ⟨by simp, by simp⟩ hnot01
      · exact ⟨_, _, hxy, Or.inl rfl, Or.inl rfl, rfl⟩
      · exact ⟨_, _, hxy, Or.inl rfl, Or.inr rfl, rfl⟩
      · exact absurd ⟨by simp, by simp⟩ hnot01
      · exact absurd rfl hxy
      · exact ⟨_, _, hxy, Or.inr rfl, Or.inl rfl, rfl⟩
      · exact ⟨_, _, hxy, Or.inr rfl, Or.inr rfl, rfl⟩
      · exact ⟨_, _, hxy.symm, Or.inl rfl, Or.inl rfl, pair_comm _ _⟩
      · exact ⟨_, _, hxy.symm, Or.inr rfl, Or.inl rfl, pair_comm _ _⟩
      · exact absurd rfl hxy
      · exact absurd ⟨by simp, by simp⟩ hnot34
      · exact ⟨_, _, hxy.symm, Or.inl rfl, Or.inr rfl, pair_comm _ _⟩
      · exact ⟨_, _, hxy.symm, Or.inr rfl, Or.inr rfl, pair_comm _ _⟩
      · exact absurd ⟨by simp, by simp⟩ hnot34
      · exact absurd rfl hxy
    have ht₁_in : t₁ ∈ g ∩ T_p2 fV := by rw [hxy_eq, hpair_eq]; simp
    have ht₂_in : t₂ ∈ g ∩ T_p2 fV := by rw [hxy_eq, hpair_eq]; simp
    have ht₁g : t₁ ∈ g := (mem_inter.mp ht₁_in).1
    have ht₂g : t₂ ∈ g := (mem_inter.mp ht₂_in).1
    obtain ⟨u', hu'1, hu'2, hg_eq⟩ := exists_third_of_two_mem_edge hgG ht₁₂ ht₁g ht₂g
    have hu'V : u' ∉ univ.image fV := fun hu'V ↦ by
      have hm : u' ∈ g ∩ T_p2 fV := by
        rw [← hgV_eq]; exact mem_inter.mpr ⟨hg_eq ▸ by simp, hu'V⟩
      rw [hxy_eq, hpair_eq, mem_insert, mem_singleton] at hm
      exact hm.elim hu'1 hu'2
    obtain ⟨fV', hfV', hV'_eq, hfV'2, hfV'0, hfV'3⟩ := p2_perm_to_zero_three hfV ht₁ ht₂
    have hdisj' : Disjoint (univ.image fU) (univ.image fV') := by rw [hV'_eq]; exact hdisj
    have h70' : evalTriple fU fV' (fU 0) (fU 0) (.u 7, .u 0, .v 2) ∈ G.edges := by
      simpa [evalTriple, evalTok, hfV'2] using h70
    have hu'U : u' ∈ univ.image fU := by
      by_contra hu'U
      have hg' : evalTriple fU fV' u' u' (.v 0, .v 3, .w1) ∈ G.edges := by
        simpa [evalTriple, evalTok, hfV'0, hfV'3, triple_perm_021, ← hg_eq] using hgG
      exact not_p5_of_seq hG hfU hfV' hdisj' u' u' [(.v 0, .v 3, .w1), (.u 7, .u 0, .v 2)]
        [.w1, .v 3, .v 0, .v 1, .v 2, .u 7, .u 0, .u 5, .u 4, .u 3, .u 2] (by decide)
        (fun t ht ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> assumption)
        (fun _ ↦ ⟨hu'U, by rw [hV'_eq]; exact hu'V⟩) (by simp) (by simp)
    have hneU : (g ∩ univ.image fU).Nonempty := ⟨u', mem_inter.mpr ⟨hg_eq ▸ by simp, hu'U⟩⟩
    have hneV : (g ∩ univ.image fV).Nonempty := ⟨t₁, mem_inter.mpr ⟨ht₁g, by
      rcases ht₁ with rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)⟩⟩
    rcases edge_connects_l12_p2 hG hfU hfV hdisj hgG hneU hneV hv2 with
      ⟨_, hc1, _⟩ | ⟨_, _, h2c⟩
    · omega
    · rcases h2c u' (mem_inter.mpr ⟨hg_eq ▸ by simp, hu'U⟩) with rfl | rfl | rfl
      · exact hg_eq ▸ by simp
      · have hg' : evalTriple fU fV' (fU 0) (fU 0) (.v 0, .v 3, .u 1) ∈ G.edges := by
          simpa [evalTriple, evalTok, hfV'0, hfV'3, triple_perm_021, ← hg_eq] using hgG
        exact False.elim <| not_p5_of_seq hG hfU hfV' hdisj' (fU 0) (fU 0)
          [(.v 0, .v 3, .u 1), (.u 7, .u 0, .v 2)]
          [.u 2, .u 3, .u 4, .u 5, .u 0, .u 7, .v 2, .v 4, .v 3, .v 0, .u 1] (by decide)
          (fun t ht ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> assumption)
          (by simp) (by simp) (by simp)
      · have hg' : evalTriple fU fV' (fU 0) (fU 0) (.v 0, .v 3, .u 2) ∈ G.edges := by
          simpa [evalTriple, evalTok, hfV'0, hfV'3, triple_perm_021, ← hg_eq] using hgG
        exact False.elim <| not_p5_of_seq hG hfU hfV' hdisj' (fU 0) (fU 0)
          [(.v 0, .v 3, .u 2), (.u 7, .u 0, .v 2)]
          [.u 1, .u 6, .u 7, .u 0, .v 2, .v 4, .v 3, .v 0, .u 2, .u 3, .u 4] (by decide)
          (fun t ht ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> assumption)
          (by simp) (by simp) (by simp)
  have hdisj_T : (↑E₂' : Set (Finset V)).PairwiseDisjoint (· ∩ T_p2 fV) :=
    fun g₁ hg₁ g₂ hg₂ hne ↦ disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      rcases mem_inter.mp ht₁ with ⟨htg₁, htT⟩
      rcases mem_inter.mp ht₂ with ⟨htg₂, _⟩
      have htV : t ∈ univ.image fV := (mem_V_iff_mem_T_or_v2 fV t).mpr (Or.inr htT)
      have htu0 : fU 0 ≠ t := disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ 0)) _ htV
      exact hne <| hG.isLinear.eq_of_pair_subset
        (mem_incEdgesAt_iff.mp (mem_sdiff.mp hg₁).1).1
        (mem_incEdgesAt_iff.mp (mem_sdiff.mp hg₂).1).1
        htu0 (hu0_mem g₁ hg₁) htg₁ (hu0_mem g₂ hg₂) htg₂
  have hsum : ∑ g ∈ E₂', #(g ∩ T_p2 fV) = 2 * #E₂' := by
    have hc : ∀ g ∈ E₂', #(g ∩ T_p2 fV) = 2 := fun g hg ↦
      (mem_incEdgesAt_iff.mp (mem_sdiff.mp hg).1).2
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
  have hE₂'_le : #E₂' ≤ 2 := by
    have hle : #E₂' * 2 ≤ #(T_p2 fV) := by
      rw [mul_comm, ← hsum, ← card_biUnion hdisj_T]
      exact card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
    rw [card_T_p2 hfV_inj] at hle; omega
  have hsub : incEdgesAt G (T_p2 fV) 2 ⊆ F_T ∪ E₂' := fun g hg ↦
    if h : g ∈ F_T then mem_union_left _ h else mem_union_right _ (mem_sdiff.mpr ⟨hg, h⟩)
  have hFT_le : #F_T ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact (card_le_card hsub).trans ((card_union_le F_T E₂').trans (by omega))

private lemma absurd_of_edge_7_0_v2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 8 → V} (hfU : graphL12.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (h70 : ({fU 7, fU 0, fV 2} : Finset V) ∈ G.edges) : False := by
  have h6le : 6 ≤ #(incEdgesSet G (T_p2 fV)) := by
    have hmul := hG.mul_card_le_incEdgesSet (T_p2 fV)
    rw [card_T_p2 (isEmbed_iff.mp hfV).1] at hmul; omega
  have hE1 := card_incEdgesAt_T_one_le_one hG hfU hfV hdisj h70
  have hE2 := card_incEdgesAt_T_two_le_four hG hfU hfV hdisj h70
  have hE3 := card_incEdgesAt_T_three_eq_zero hG.isLinear hfV
  have hpart := card_incEdgesSet_eq_add G (T_p2 fV)
  omega

end VertexSetT

/-! ### 4. Main Lemma 3.9 Case (3) Theorems -/

/-- An extremal candidate `G` contains no vertex-disjoint copies of `L_{12}` (`graphL12`) and
`P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_graphL12_and_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 8 → V}
    (hfU : graphL12.IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := fun hdisj ↦ by
  obtain ⟨fU', hfU', hdisj', h70⟩ := exists_edge_7_0_v2 hG hfU hfV hdisj
  exact absurd_of_edge_7_0_v2 hG hfU' hfV hdisj' h70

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

/-- Induced-subhypergraph avoidance for `L_{12}` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `graphL12` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_graphL12_and_p2_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ (graphL12.Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL12 hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_graphL12_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end Papers.arxiv_2601_19068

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

public import Papers.arxiv_2601_19068.InducedP3L11
public import Papers.arxiv_2601_19068.InducedP3L12

/-!
# Disjoint `L_8`/`L_{13}` and `P_2` Avoidance and Induced `P_3` Components (Lemma 3.9)

Formalization of Cases `(4)` (`U = L_8`) and `(5)` (`U = L_{13}`) and the full statement of
Lemma 3.9 (`\label{I3P2}`, `main.tex:707–709` and `931–1052`) under standard Lean axioms: in an
extremal candidate `G`, deleting the vertices of an arbitrary copy of `P_2` leaves no connected
component containing `P_3` other than `P_3` itself.

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_graphL8_and_p2`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_graphL8_and_p2_of_disjoint`:
  no extremal candidate `G` embeds vertex-disjoint copies of `graphL8` (`L_8`) and `loosePath 3 2`
  (`P_2`).
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_graphL13_and_p2`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_graphL13_and_p2_of_disjoint`:
  no extremal candidate `G` embeds vertex-disjoint copies of `graphL13` (`L_{13}`) and
  `loosePath 3 2` (`P_2`).
- `Papers.arxiv_2601_19068.IsExtremalCandidate.isIso_loosePath_three_of_disjoint_isConnected`:
  if `U_set` and `V_set` are disjoint, `G.restrict U_set` is connected and embeds `P_3`, and
  `G.restrict V_set` embeds `P_2`, then `G.restrict U_set` is isomorphic to `loosePath 3 3`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.isIso_loosePath_three_of_mem_components_compl`:
  after deleting the vertices of an embedded `P_2`, any connected component containing `P_3` is
  isomorphic to `loosePath 3 3`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 931–993 (`\label{I3P2}`, Case `(4) U = L_8`):
    `IsExtremalCandidate.not_embeds_disjoint_graphL8_and_p2`,
    `IsExtremalCandidate.not_embeds_graphL8_and_p2_of_disjoint`.
  - Lines 994–1052 (`\label{I3P2}`, Case `(5) U = L_{13}`):
    `IsExtremalCandidate.not_embeds_disjoint_graphL13_and_p2`,
    `IsExtremalCandidate.not_embeds_graphL13_and_p2_of_disjoint` (routing the `{u_3, u_4, u_6}`,
    `{u_4, u_2, w}`, and `{u_4, u_3, w}` configurations through the `L_{11}` and `L_{12}`
    avoidance bounds of Cases `(2)`–`(3)`).
  - Lines 707–709:
    `IsExtremalCandidate.isIso_loosePath_three_of_disjoint_isConnected`,
    `IsExtremalCandidate.isIso_loosePath_three_of_mem_components_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Sequence Witness Builders, Permutations, and `mapEquiv` Connecting-Edge Bridge -/

section WitnessAndConnectingBridge

private inductive Tok
  | u (i : Fin 9)
  | v (j : Fin 5)
  | w1
  | w2
  deriving DecidableEq

private def evalTok {V : Type*} (fU : Fin 9 → V) (fV : Fin 5 → V) (w₁ w₂ : V) : Tok → V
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

private def baseV : List (Tok × Tok × Tok) :=
  [(.v 0, .v 1, .v 2), (.v 2, .v 3, .v 4)]

private def tokEdgeOk (baseU : List (Fin 9 × Fin 9 × Fin 9))
    (extra : List (Tok × Tok × Tok)) (a b c : Tok) : Bool :=
  (extra ++ baseU.map (fun t ↦ (Tok.u t.1, Tok.u t.2.1, Tok.u t.2.2)) ++ baseV).any fun t ↦
    sameTriple a b c t.1 t.2.1 t.2.2

private def evalTriple {V : Type*} [DecidableEq V] (fU : Fin 9 → V) (fV : Fin 5 → V)
    (w₁ w₂ : V) (t : Tok × Tok × Tok) : Finset V :=
  {evalTok fU fV w₁ w₂ t.1, evalTok fU fV w₁ w₂ t.2.1, evalTok fU fV w₁ w₂ t.2.2}

private def isNotVTok : Tok → Bool
  | .v _ => false
  | _ => true

private def seqOk {n : ℕ} (noV : Bool) (triples : List (Fin n × Fin n × Fin n))
    (baseU : List (Fin 9 × Fin 9 × Fin 9)) (extra : List (Tok × Tok × Tok))
    (ts : List Tok) : Bool :=
  (ts.length == n) && ts.Nodup && (!noV || ts.all isNotVTok) &&
    triples.all fun t ↦
      match ts[t.1.1]?, ts[t.2.1.1]?, ts[t.2.2.1]? with
      | some a, some b, some c => tokEdgeOk baseU extra a b c
      | _, _, _ => false

private inductive AvoidKind
  | p4 | c4 | l11 | l12

private abbrev AvoidKind.size : AvoidKind → ℕ
  | .p4 => 9
  | _ => 8

private def AvoidKind.triples : (k : AvoidKind) → List (Fin k.size × Fin k.size × Fin k.size)
  | .p4 => [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)]
  | .c4 => [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0)]
  | .l11 => [(0, 1, 2), (2, 3, 4), (0, 4, 5), (0, 6, 7)]
  | .l12 => [(0, 1, 2), (2, 3, 4), (0, 4, 5), (1, 6, 7)]

private def triplesP5 : List (Fin 11 × Fin 11 × Fin 11) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8), (8, 9, 10)]

private def p2Tail : Fin 5 → List Tok
  | 0 => [.v 0, .v 1, .v 2]
  | 1 => [.v 1, .v 0, .v 2]
  | 2 => [.v 2, .v 1, .v 0]
  | 3 => [.v 3, .v 4, .v 2]
  | 4 => [.v 4, .v 3, .v 2]

private lemma map_evalTok_nodup {V : Type*} [DecidableEq V]
    {fU : Fin 9 → V} (hfU_inj : Function.Injective fU)
    {fV : Fin 5 → V} (hfV_inj : Function.Injective fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {w₁ w₂ : V} {ts : List Tok} (hts : ts.Nodup)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) :
    (ts.map (evalTok fU fV w₁ w₂)).Nodup := by
  rw [List.nodup_map_iff_inj_on hts]
  intro t₁ ht₁ t₂ ht₂ heq
  cases t₁ <;> cases t₂ <;> simp only [evalTok] at heq <;>
    first
      | rfl
      | exact congrArg Tok.u (hfU_inj heq)
      | exact congrArg Tok.v (hfV_inj heq)
      | exact absurd heq (hw₁₂ ht₁ ht₂)
      | exact absurd heq.symm (hw₁₂ ht₂ ht₁)
      | exact absurd (heq ▸ mem_image_of_mem fU (mem_univ _))
          (disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ _)))
      | exact absurd (heq ▸ mem_image_of_mem _ (mem_univ _)) (hw₁ ht₂).1
      | exact absurd (heq ▸ mem_image_of_mem _ (mem_univ _)) (hw₁ ht₂).2
      | exact absurd (heq ▸ mem_image_of_mem _ (mem_univ _)) (hw₂ ht₂).1
      | exact absurd (heq ▸ mem_image_of_mem _ (mem_univ _)) (hw₂ ht₂).2
      | exact absurd (heq.symm ▸ mem_image_of_mem _ (mem_univ _)) (hw₁ ht₁).1
      | exact absurd (heq.symm ▸ mem_image_of_mem _ (mem_univ _)) (hw₁ ht₁).2
      | exact absurd (heq.symm ▸ mem_image_of_mem _ (mem_univ _)) (hw₂ ht₁).1
      | exact absurd (heq.symm ▸ mem_image_of_mem _ (mem_univ _)) (hw₂ ht₁).2

private lemma edge_fV {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV) {a b c : Fin 5}
    (h : ({a, b, c} : Finset (Fin 5)) ∈ (loosePath 3 2).edges) :
    ({fV a, fV b, fV c} : Finset V) ∈ G.edges := by
  simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h

private lemma mem_edges_of_tokEdgeOk {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {fU : Fin 9 → V}
    {baseU : List (Fin 9 × Fin 9 × Fin 9)}
    (hbaseU : ∀ t ∈ baseU, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {w₁ w₂ : V} {extra : List (Tok × Tok × Tok)}
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    {a b c : Tok} (h : tokEdgeOk baseU extra a b c = true) :
    ({evalTok fU fV w₁ w₂ a, evalTok fU fV w₁ w₂ b,
      evalTok fU fV w₁ w₂ c} : Finset V) ∈ G.edges := by
  obtain ⟨t, ht, hsame⟩ := List.any_eq_true.mp h
  have himg : ({evalTok fU fV w₁ w₂ a, evalTok fU fV w₁ w₂ b,
      evalTok fU fV w₁ w₂ c} : Finset V) = evalTriple fU fV w₁ w₂ t := by
    have hs := congrArg (Finset.image (evalTok fU fV w₁ w₂)) (set_eq_of_sameTriple hsame)
    simpa [evalTriple, image_insert] using hs
  rw [himg]
  rcases List.mem_append.mp ht with hEU | hV
  · rcases List.mem_append.mp hEU with hEx | hU
    · exact hextra t hEx
    · rcases List.mem_map.mp hU with ⟨u, hu, rfl⟩
      exact hbaseU u hu
  · simp only [baseV, List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl <;> exact edge_fV hfV (by rw [edges_loosePath_two]; simp)

private lemma seq_embed_setup {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 9 → V} (hfU_inj : Function.Injective fU)
    {baseU : List (Fin 9 × Fin 9 × Fin 9)}
    (hbaseU : ∀ t ∈ baseU, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {n : ℕ} {noV : Bool} {triples : List (Fin n × Fin n × Fin n)}
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk noV triples baseU extra ts = true)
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
    map_evalTok_nodup hfU_inj (isEmbed_iff.mp hfV).1 hdisj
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
    simpa [f, L, List.getElem_map] using mem_edges_of_tokEdgeOk hbaseU hfV hextra ht_ok

private lemma not_p5_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU_inj : Function.Injective fU)
    {baseU : List (Fin 9 × Fin 9 × Fin 9)}
    (hbaseU : ∀ t ∈ baseU, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk false triplesP5 baseU extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, _, hedge⟩ :=
    seq_embed_setup hfU_inj hbaseU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  refine hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨f, (isLinearPathSeq_def G 5 f).mpr ⟨hinj, fun j ↦ ?_⟩⟩
  fin_cases j
  · exact hedge (0, 1, 2) (by simp [triplesP5])
  · exact hedge (2, 3, 4) (by simp [triplesP5])
  · exact hedge (4, 5, 6) (by simp [triplesP5])
  · exact hedge (6, 7, 8) (by simp [triplesP5])
  · exact hedge (8, 9, 10) (by simp [triplesP5])

private lemma not_seq {V : Type*} [Fintype V] [DecidableEq V]
    (k : AvoidKind) {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU_inj : Function.Injective fU)
    {baseU : List (Fin 9 × Fin 9 × Fin 9)}
    (hbaseU : ∀ t ∈ baseU, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (w₁ w₂ : V) (extra : List (Tok × Tok × Tok)) (ts : List Tok)
    (hok : seqOk true k.triples baseU extra ts = true)
    (hextra : ∀ t ∈ extra, evalTriple fU fV w₁ w₂ t ∈ G.edges)
    (hw₁ : Tok.w1 ∈ ts → w₁ ∉ univ.image fU ∧ w₁ ∉ univ.image fV)
    (hw₂ : Tok.w2 ∈ ts → w₂ ∉ univ.image fU ∧ w₂ ∉ univ.image fV)
    (hw₁₂ : Tok.w1 ∈ ts → Tok.w2 ∈ ts → w₁ ≠ w₂) : False := by
  obtain ⟨f, hinj, hdisjF, hedge⟩ :=
    seq_embed_setup hfU_inj hbaseU hfV hdisj w₁ w₂ extra ts hok hextra hw₁ hw₂ hw₁₂
  have of_edges : ∀ {F : UniformHypergraph 3 (Fin k.size)},
      F.edges = (k.triples.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin k.size))).toFinset →
      F.IsEmbed G f := fun hE ↦
    isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ by
      rw [hE, List.mem_toFinset, List.mem_map] at he
      obtain ⟨t, ht, rfl⟩ := he
      simpa [image_insert] using hedge t ht⟩
  cases k
  · exact hG.not_embeds_disjoint_p4_and_p2
      (of_edges (by rw [edges_loosePath_four]; simp [AvoidKind.triples])) hfV (hdisjF rfl)
  · exact hG.not_embeds_disjoint_c4_and_p2
      (of_edges (by rw [edges_looseCycle_four]; simp [AvoidKind.triples])) hfV (hdisjF rfl)
  · exact hG.not_embeds_disjoint_graphL11_and_p2
      (of_edges (by rw [edges_graphL11]; simp [AvoidKind.triples])) hfV (hdisjF rfl)
  · exact hG.not_embeds_disjoint_graphL12_and_p2
      (of_edges (by rw [edges_graphL12]; simp [AvoidKind.triples])) hfV (hdisjF rfl)

private lemma forall_mem_one {α : Type*} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := by simp [ha]

private lemma not_p5_pfx_p2Tail {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU_inj : Function.Injective fU)
    {baseU : List (Fin 9 × Fin 9 × Fin 9)}
    (hbaseU : ∀ t ∈ baseU, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    (j : Fin 5) (a b : Fin 9) (pfx : List Tok)
    (hab : ({fU a, fU b, fV j} : Finset V) ∈ G.edges)
    (hok : seqOk false triplesP5 baseU [(.u a, .u b, .v j)] (pfx ++ p2Tail j) = true)
    (hnw1 : Tok.w1 ∉ pfx) (hnw2 : Tok.w2 ∉ pfx) : False := by
  have hp2_1 : Tok.w1 ∉ p2Tail j := by fin_cases j <;> decide
  have hp2_2 : Tok.w2 ∉ p2Tail j := by fin_cases j <;> decide
  refine not_p5_of_seq hG hfU_inj hbaseU hfV hdisj (fU 0) (fU 0) [(.u a, .u b, .v j)]
    (pfx ++ p2Tail j) hok (forall_mem_one (by simpa [evalTriple, evalTok] using hab))
    (fun h ↦ False.elim ((List.mem_append.mp h).elim hnw1 hp2_1))
    (fun h ↦ False.elim ((List.mem_append.mp h).elim hnw2 hp2_2))
    (fun h _ ↦ False.elim ((List.mem_append.mp h).elim hnw1 hp2_1))

private def permOk9 (E : List (Finset (Fin 9))) (σ : Fin 9 → Fin 9) : Bool :=
  (List.finRange 9).all (fun i ↦ (List.finRange 9).any (fun j ↦ σ j == i)) &&
  E.all (fun e ↦ decide (e.image σ ∈ E))

private lemma isEmbed_and_image_of_permOk9 {V : Type*} [DecidableEq V]
    {F : UniformHypergraph 3 (Fin 9)} {E : List (Finset (Fin 9))} (hE : F.edges = E.toFinset)
    {G : UniformHypergraph 3 V} {fU : Fin 9 → V} (hfU : F.IsEmbed G fU)
    {σ : Fin 9 → Fin 9} (hok : permOk9 E σ = true) :
    F.IsEmbed G (fU ∘ σ) ∧ univ.image (fU ∘ σ) = univ.image fU := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨hsurjB, hedB⟩
  have hsurj : Function.Surjective σ := fun i ↦ by
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsurjB i (List.mem_finRange i))
    exact ⟨j, beq_iff_eq.mp hj⟩
  have hinj : Function.Injective σ := Finite.injective_iff_surjective.mpr hsurj
  have himg_univ : (univ.image σ : Finset (Fin 9)) = univ :=
    eq_univ_iff_forall.mpr fun i ↦ let ⟨j, hj⟩ := hsurj i; mem_image.mpr ⟨j, mem_univ j, hj⟩
  refine ⟨isEmbed_iff.mpr ⟨(isEmbed_iff.mp hfU).1.comp hinj, isHom_iff.mpr fun e he ↦ ?_⟩, ?_⟩
  · rw [← image_image]
    refine (isEmbed_iff.mp hfU).2.image_mem ?_
    rw [hE, List.mem_toFinset] at he ⊢
    exact of_decide_eq_true (List.all_eq_true.mp hedB e he)
  · rw [← image_image, himg_univ]

private noncomputable def equivOfEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) : Fin m ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun q ↦ by rcases mem_image.mp q.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩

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

private lemma mem_v2_of_not_center_and_not_twoCenter {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {F : UniformHypergraph 3 (Fin 9)} (hconnF : F.toHypergraph.IsConnected)
    (hno1F : ∀ i : Fin 9, ¬ IsCenter F i)
    {fU : Fin 9 → V} (hfU : F.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {e : Finset V} (heG : e ∈ G.edges) (hneV : (e ∩ univ.image fV).Nonempty)
    {i : Fin 9} (hi_mem : fU i ∈ e) (hi_2c : i ∉ twoCenters F)
    (hi_cp : ∀ p ∈ centerPairs F, i ∉ p) :
    fV 2 ∈ e := by
  by_contra hnv2
  let U_set := univ.image fU
  let V_set := univ.image fV
  let φU := equivOfEmbed fU (isEmbed_iff.mp hfU).1
  let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
  have hneU : (e ∩ U_set).Nonempty :=
    ⟨fU i, mem_inter.mpr ⟨hi_mem, mem_image_of_mem fU (mem_univ i)⟩⟩
  have hres := edgeConnectsSubsets_subhypergraph_of_not_isCenter hG.isLinear hG.not_embeds_p5
    (mapEquiv_edges_subset_restrict hfU) (mapEquiv_edges_subset_restrict hfV)
    ((Iso.isConnected_iff (isoMapEquiv φU F)).mp hconnF)
    ((Iso.isConnected_iff (isoMapEquiv φV _)).mp (isConnected_loosePath_three 2))
    ((edgeConnectsSubsets_def G U_set V_set e).mpr ⟨hdisj, heG, hneU, hneV⟩)
    (fun u hu _ hc ↦ hno1F (φU.symm ⟨u, hu⟩) ((isCenter_mapEquiv_iff φU).mp hc))
    (fun v hv hve hc ↦ by
      have h2 := (isCenter_loosePath_two_iff _).mp ((isCenter_mapEquiv_iff φV).mp hc)
      have hv2 : (⟨v, hv⟩ : ↥V_set) = φV 2 := by rw [← h2, φV.apply_symm_apply]
      have hv2' : v = fV 2 := congrArg Subtype.val hv2
      exact hnv2 (hv2' ▸ hve))
  rcases hres with ⟨_, _, hcpU, _⟩ | ⟨_, _, _, h2cU⟩
  · have hsymm : (F.isoMapEquiv φU).symm.toEmbedding = φU.symm.toEmbedding := by
      ext q; simp [Iso.symm_toEquiv]
    have hcpF : ((e ∩ U_set).subtype (· ∈ U_set)).map φU.symm.toEmbedding ∈ centerPairs F := by
      rw [mem_centerPairs_iff, ← hsymm, Iso.isCenterPair_map_iff (F.isoMapEquiv φU).symm]
      exact hcpU
    have hi_sub : (⟨fU i, mem_image_of_mem fU (mem_univ i)⟩ : ↥U_set) ∈
        (e ∩ U_set).subtype (· ∈ U_set) :=
      mem_subtype.mpr (mem_inter.mpr ⟨hi_mem, mem_image_of_mem fU (mem_univ i)⟩)
    have hi_in : i ∈ ((e ∩ U_set).subtype (· ∈ U_set)).map φU.symm.toEmbedding := by
      refine mem_map.mpr ⟨⟨fU i, mem_image_of_mem fU (mem_univ i)⟩, hi_sub, ?_⟩
      change φU.symm (φU i) = i
      exact φU.symm_apply_apply i
    exact hi_cp _ hcpF hi_in
  · have hk2 : IsKCenter F 2 i := by
      rw [← φU.symm_apply_apply i, ← isKCenter_mapEquiv_iff φU]
      exact h2cU (fU i) (mem_image_of_mem fU (mem_univ i)) hi_mem
    exact hi_2c (mem_twoCenters_iff.mpr hk2)

private lemma v2_only_in_V {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {g : Finset V} (hgG : g ∈ G.edges) (hv2 : fV 2 ∈ g)
    (hx_notV_edge : ∃ u ∈ g, u ∉ univ.image fV) :
    ∀ v ∈ univ.image fV, v ∈ g → v = fV 2 := fun v hvV hvg ↦ by
  by_contra hne
  obtain ⟨j, _, rfl⟩ := mem_image.mp hvV
  have hj2 : j ≠ 2 := fun h ↦ hne (congrArg fV h)
  have hV_sub : ∃ eV ∈ (loosePath 3 2).edges, ({fV j, fV 2} : Finset V) ⊆ eV.image fV := by
    rw [edges_loosePath_two]
    fin_cases j
    · exact ⟨{0, 1, 2}, by simp, by simp [insert_subset_iff]⟩
    · exact ⟨{0, 1, 2}, by simp, by simp⟩
    · exact absurd rfl hj2
    · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
    · exact ⟨{2, 3, 4}, by simp, by simp [insert_subset_iff]⟩
  obtain ⟨eV, heV, hsub⟩ := hV_sub
  have heq := hlin.eq_of_pair_subset hgG ((isEmbed_iff.mp hfV).2.image_mem heV)
    ((isEmbed_iff.mp hfV).1.ne hj2) hvg hv2 (hsub (by simp)) (hsub (by simp))
  rcases hx_notV_edge with ⟨u, hug, huV⟩
  rcases mem_image.mp (heq ▸ hug) with ⟨k, _, rfl⟩
  exact huV (mem_image_of_mem fV (mem_univ k))

private lemma card_inter_pair_le_one {V : Type*} [DecidableEq V] {h : Finset V} {a b : V}
    (hab : a ≠ b) (hno : ¬ (a ∈ h ∧ b ∈ h)) : #(h ∩ {a, b}) ≤ 1 := by
  by_contra hgt
  have hsub : ({a, b} : Finset V) ⊆ h ∩ {a, b} :=
    (eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)).symm.subset
  exact hno ⟨(mem_inter.mp (hsub (by simp))).1, (mem_inter.mp (hsub (by simp))).1⟩

private lemma card_inter_pair_mem {V : Type*} [DecidableEq V] {h : Finset V} {a b : V}
    (h1 : #(h ∩ {a, b}) = 1) : a ∈ h ∨ b ∈ h := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(h ∩ {a, b}))
  rcases mem_inter.mp hx with ⟨hxh, hxab⟩
  rcases mem_insert.mp hxab with rfl | hxb
  · exact Or.inl hxh
  · exact Or.inr (mem_singleton.mp hxb ▸ hxh)

private lemma card_inter_pair_not_mem {V : Type*} [DecidableEq V] {h : Finset V} {a b : V}
    (h0 : #(h ∩ {a, b}) = 0) : a ∉ h ∧ b ∉ h := by
  have hem := card_eq_zero.mp h0
  exact ⟨fun ha ↦ notMem_empty a (hem ▸ mem_inter.mpr ⟨ha, by simp⟩),
    fun hb ↦ notMem_empty b (hem ▸ mem_inter.mpr ⟨hb, by simp⟩)⟩

private lemma card_inter_pair_alt {V : Type*} [DecidableEq V] {h : Finset V} {a b : V}
    (h1 : #(h ∩ {a, b}) = 1) (hno : ¬ (a ∈ h ∧ b ∈ h)) : (a ∈ h ∧ b ∉ h) ∨ (b ∈ h ∧ a ∉ h) :=
  (card_inter_pair_mem h1).elim (fun ha ↦ Or.inl ⟨ha, fun hb ↦ hno ⟨ha, hb⟩⟩)
    (fun hb ↦ Or.inr ⟨hb, fun ha ↦ hno ⟨ha, hb⟩⟩)

private lemma card_filter_mem_le_one_of_v2 {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU : Fin 9 → V} {fV : Fin 5 → V}
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) {E₁ : Finset (Finset V)}
    (hE₁G : ∀ g ∈ E₁, g ∈ G.edges) (hE₁v2 : ∀ g ∈ E₁, fV 2 ∈ g) (i : Fin 9) :
    #(E₁.filter (fU i ∈ ·)) ≤ 1 :=
  Finset.card_le_one.mpr fun g₁ h₁ g₂ h₂ ↦ by
    have hg₁ := mem_filter.mp h₁; have hg₂ := mem_filter.mp h₂
    exact hlin.eq_of_pair_subset (hE₁G _ hg₁.1) (hE₁G _ hg₂.1)
      (disjoint_iff_ne.mp hdisj _ (mem_image_of_mem fU (mem_univ i)) _
        (mem_image_of_mem fV (mem_univ 2)))
      hg₁.2 (hE₁v2 _ hg₁.1) hg₂.2 (hE₁v2 _ hg₂.1)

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

end WitnessAndConnectingBridge

/-! ### 2. Case (4): Disjoint `L_8` and `P_2` Avoidance -/

section CaseL8

private def listL8 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}]

private lemma edges_graphL8_toFinset : graphL8.edges = listL8.toFinset := by
  rw [edges_graphL8]; simp [listL8]

private def baseTriplesL8 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (2, 3, 4), (4, 5, 6), (4, 7, 8)]

private lemma hbaseL8 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU) :
    ∀ t ∈ baseTriplesL8, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges := by
  have hmem : ∀ a b c : Fin 9, ({a, b, c} : Finset (Fin 9)) ∈ graphL8.edges →
      ({fU a, fU b, fU c} : Finset V) ∈ G.edges := fun a b c h ↦ by
    simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem h
  intro t ht
  simp only [baseTriplesL8, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact hmem _ _ _ (by rw [edges_graphL8]; simp)

private def swap56L8 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 6, 5, 7, 8]
private def swap78L8 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 8, 7]
private def swap5678L8 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 7, 8, 5, 6]
private def swap58L8 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 8, 7, 5, 6]

private def S_l8 {V : Type*} [DecidableEq V] (fU : Fin 9 → V) : Finset V :=
  {fU 5, fU 6, fU 7, fU 8}

private lemma card_S_l8 {V : Type*} [DecidableEq V] {fU : Fin 9 → V}
    (hfU_inj : Function.Injective fU) : #(S_l8 fU) = 4 := by
  have himg : S_l8 fU = ({5, 6, 7, 8} : Finset (Fin 9)).image fU := by simp [S_l8, image_insert]
  rw [himg, card_image_of_injective _ hfU_inj]; decide

private lemma incEdgesAt_S_l8_three_empty {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fU : Fin 9 → V}
    (hfU : graphL8.IsEmbed G fU) :
    incEdgesAt G (S_l8 fU) 3 = ∅ := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc3⟩
  have heS : e ⊆ S_l8 fU :=
    (eq_of_subset_of_card_le inter_subset_left (by rw [hc3, G.edge_card e heG])).symm.trans_subset
      inter_subset_right
  have no_pair : ∀ {a b : Fin 9}, a ≠ b → ({fU 4, fU a, fU b} : Finset V) ∈ G.edges →
      #(e ∩ {fU a, fU b}) ≤ 1 := fun {a b} hab heab ↦
    card_inter_pair_le_one (hfU_inj.ne hab) fun ⟨ha, hb⟩ ↦ by
      have heq := hlin.eq_of_pair_subset heG heab (hfU_inj.ne hab) ha hb (by simp) (by simp)
      have h4 : fU 4 ∈ S_l8 fU := heS (heq ▸ by simp)
      simp only [S_l8, mem_insert, mem_singleton, hfU_inj.eq_iff] at h4; omega
  have h456 : ({fU 4, fU 5, fU 6} : Finset V) ∈ G.edges :=
    hbaseL8 hfU (4, 5, 6) (by simp [baseTriplesL8])
  have h478 : ({fU 4, fU 7, fU 8} : Finset V) ∈ G.edges :=
    hbaseL8 hfU (4, 7, 8) (by simp [baseTriplesL8])
  have hle1 := no_pair (by decide) h456
  have hle2 := no_pair (by decide) h478
  have hS_sub : S_l8 fU ⊆ {fU 5, fU 6} ∪ {fU 7, fU 8} := fun z hz ↦ by
    simp only [S_l8, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  have he_sub : e ⊆ (e ∩ {fU 5, fU 6}) ∪ (e ∩ {fU 7, fU 8}) := by
    rw [← inter_union_distrib_left]; exact subset_inter Subset.rfl (heS.trans hS_sub)
  have hcard := (card_le_card he_sub).trans (card_union_le _ _)
  rw [G.edge_card e heG] at hcard; omega

private lemma not_mem_E2_S_l8_of_5_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hhG : h ∈ G.edges) (h5 : fU 5 ∈ h) (h7 : fU 7 ∈ h)
    (h6 : fU 6 ∉ h) (h8 : fU 8 ∉ h) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  obtain ⟨w, hw5, hw7, hh_eq0⟩ :=
    exists_third_of_two_mem_edge hhG (hfU_inj.ne (by decide : (5 : Fin 9) ≠ 7)) h5 h7
  have hh_eq : h = {fU 5, fU 7, w} := hh_eq0.trans (triple_perm_021 (fU 5) w (fU 7)).symm
  by_cases hwV : w ∈ univ.image fV
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hwV
    exact not_p5_pfx_p2Tail hG hfU_inj (hbaseL8 hfU) hfV hdisj j 5 7
      [.u 0, .u 1, .u 2, .u 3, .u 4, .u 6, .u 5, .u 7] (hh_eq ▸ hhG)
      (by fin_cases j <;> decide) (by decide) (by decide)
  · by_cases hwU : w ∈ univ.image fU
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hwU
      have hex : ∀ i₀ : Fin 9, fU i₀ = fU i → ∀ t ∈ [(.u 5, .u 7, .u i₀)],
          evalTriple fU fV (fU 0) (fU 0) t ∈ G.edges := fun i₀ hi₀ ↦
        forall_mem_one (by simpa [evalTriple, evalTok, hi₀, ← hh_eq] using hhG)
      fin_cases i
      · exact not_seq .c4 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
          [(.u 5, .u 7, .u 0)] [.u 2, .u 3, .u 4, .u 6, .u 5, .u 7, .u 0, .u 1]
          (by decide) (hex 0 rfl) (by simp) (by simp) (by simp)
      · exact not_seq .c4 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
          [(.u 5, .u 7, .u 1)] [.u 2, .u 3, .u 4, .u 6, .u 5, .u 7, .u 1, .u 0]
          (by decide) (hex 1 rfl) (by simp) (by simp) (by simp)
      · exact not_seq .l11 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
          [(.u 5, .u 7, .u 2)] [.u 2, .u 3, .u 4, .u 6, .u 5, .u 7, .u 0, .u 1]
          (by decide) (hex 2 rfl) (by simp) (by simp) (by simp)
      · exact not_seq .l12 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
          [(.u 5, .u 7, .u 3)] [.u 4, .u 2, .u 3, .u 7, .u 5, .u 6, .u 0, .u 1]
          (by decide) (hex 3 rfl) (by simp) (by simp) (by simp)
      · have heq := hG.isLinear.eq_of_pair_subset hhG
          (hbaseL8 hfU (4, 5, 6) (by simp [baseTriplesL8]))
          (hfU_inj.ne (by decide : (4 : Fin 9) ≠ 5))
          (hh_eq ▸ by simp) (hh_eq ▸ by simp) (by simp) (by simp)
        exact h6 (heq ▸ by simp)
      · exact hw5 rfl
      · exact h6 (hh_eq ▸ by simp)
      · exact hw7 rfl
      · exact h8 (hh_eq ▸ by simp)
    · exact not_seq .p4 hG hfU_inj (hbaseL8 hfU) hfV hdisj w w [(.u 5, .u 7, .w1)]
        [.u 0, .u 1, .u 2, .u 3, .u 4, .u 6, .u 5, .u 7, .w1] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_eq] using hhG))
        (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (fun _ h' ↦ by simp at h')

private lemma card_incEdgesAt_S_l8_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(incEdgesAt G (S_l8 fU) 2) ≤ 2 := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hsub : incEdgesAt G (S_l8 fU) 2 ⊆ {{fU 4, fU 5, fU 6}, {fU 4, fU 7, fU 8}} := by
    intro h hh
    rcases mem_incEdgesAt_iff.mp hh with ⟨hhG, hc2⟩
    by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
    have hno56 : ¬ (fU 5 ∈ h ∧ fU 6 ∈ h) := fun ⟨h5, h6⟩ ↦ hnot.1 <|
      hG.isLinear.eq_of_pair_subset hhG (hbaseL8 hfU (4, 5, 6) (by simp [baseTriplesL8]))
        (hfU_inj.ne (by decide : (5 : Fin 9) ≠ 6)) h5 h6 (by simp) (by simp)
    have hno78 : ¬ (fU 7 ∈ h ∧ fU 8 ∈ h) := fun ⟨h7, h8⟩ ↦ hnot.2 <|
      hG.isLinear.eq_of_pair_subset hhG (hbaseL8 hfU (4, 7, 8) (by simp [baseTriplesL8]))
        (hfU_inj.ne (by decide : (7 : Fin 9) ≠ 8)) h7 h8 (by simp) (by simp)
    have hle56 := card_inter_pair_le_one (hfU_inj.ne (by decide : (5 : Fin 9) ≠ 6)) hno56
    have hle78 := card_inter_pair_le_one (hfU_inj.ne (by decide : (7 : Fin 9) ≠ 8)) hno78
    have hS_sub : S_l8 fU ⊆ {fU 5, fU 6} ∪ {fU 7, fU 8} := fun z hz ↦ by
      simp only [S_l8, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    have hinter_sub : h ∩ S_l8 fU ⊆ (h ∩ {fU 5, fU 6}) ∪ (h ∩ {fU 7, fU 8}) := by
      rw [← inter_union_distrib_left]; exact inter_subset_inter_left hS_sub
    have hcard := (card_le_card hinter_sub).trans (card_union_le _ _)
    have mk_perm : ∀ {σ : Fin 9 → Fin 9}, permOk9 listL8 σ = true →
        fU (σ 5) ∈ h → fU (σ 7) ∈ h → fU (σ 6) ∉ h → fU (σ 8) ∉ h → False :=
      fun {σ} hok h5 h7 h6 h8 ↦ by
        obtain ⟨hfU', himg⟩ := isEmbed_and_image_of_permOk9 edges_graphL8_toFinset hfU hok
        exact not_mem_E2_S_l8_of_5_7 hG hfU' hfV (by rw [himg]; exact hdisj) hhG h5 h7 h6 h8
    rcases card_inter_pair_alt (by omega) hno56 with ⟨h5, h6⟩ | ⟨h6, h5⟩ <;>
      rcases card_inter_pair_alt (by omega) hno78 with ⟨h7, h8⟩ | ⟨h8, h7⟩
    · exact not_mem_E2_S_l8_of_5_7 hG hfU hfV hdisj hhG h5 h7 h6 h8
    · exact mk_perm (σ := swap78L8) (by decide) h5 h8 h6 h7
    · exact mk_perm (σ := swap56L8) (by decide) h6 h7 h5 h8
    · exact mk_perm (σ := swap56L8 ∘ swap78L8) (by decide) h6 h8 h5 h7
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

private lemma aux_five_inter_V_nonempty_l8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hgG : g ∈ G.edges) (h5 : fU 5 ∈ g) (h6 : fU 6 ∉ g)
    (h7 : fU 7 ∉ g) (h8 : fU 8 ∉ g) (hdisjV : Disjoint g (univ.image fV)) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have h456 := hbaseL8 hfU (4, 5, 6) (by simp [baseTriplesL8])
  have h4 : fU 4 ∉ g := fun h4g ↦
    h6 <| (hG.isLinear.eq_of_pair_subset hgG h456
      (hfU_inj.ne (by decide : (4 : Fin 9) ≠ 5)) h4g h5 (by simp) (by simp)) ▸ by simp
  obtain ⟨y, z, hyz, hyz_eq⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem h5, G.edge_card g hgG] : #(g.erase (fU 5)) = 2)
  have hy_m : y ∈ g.erase (fU 5) := hyz_eq ▸ mem_insert_self y {z}
  have hz_m : z ∈ g.erase (fU 5) := hyz_eq ▸ mem_insert_of_mem (mem_singleton_self z)
  have hg_eq : g = {fU 5, y, z} := (insert_erase h5).symm.trans (by rw [hyz_eq])
  have hy_g : y ∈ g := mem_of_mem_erase hy_m
  have hz_g : z ∈ g := mem_of_mem_erase hz_m
  have hyV : y ∉ univ.image fV := disjoint_left.mp hdisjV hy_g
  have hzV : z ∉ univ.image fV := disjoint_left.mp hdisjV hz_g
  have aux_one : ∀ {a b : V}, a ∈ univ.image fU → b ∉ univ.image fU → b ∉ univ.image fV →
      ({fU 5, a, b} : Finset V) ∈ G.edges → a ∈ g → a ≠ fU 5 → False :=
    fun {a b} haU hbU hbV heG hag ha5 ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp haU
      have hex : ∀ i₀ : Fin 9, fU i₀ = fU i → ∀ t ∈ [(.u 5, .u i₀, .w1)],
          evalTriple fU fV b b t ∈ G.edges := fun i₀ hi₀ ↦
        forall_mem_one (by simpa [evalTriple, evalTok, hi₀] using heG)
      fin_cases i
      · exact not_seq .c4 hG hfU_inj (hbaseL8 hfU) hfV hdisj b b [(.u 5, .u 0, .w1)]
          [.u 2, .u 3, .u 4, .u 6, .u 5, .w1, .u 0, .u 1] (by decide)
          (hex 0 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact not_seq .c4 hG hfU_inj (hbaseL8 hfU) hfV hdisj b b [(.u 5, .u 1, .w1)]
          [.u 2, .u 3, .u 4, .u 6, .u 5, .w1, .u 1, .u 0] (by decide)
          (hex 1 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact not_seq .l11 hG hfU_inj (hbaseL8 hfU) hfV hdisj b b [(.u 5, .u 2, .w1)]
          [.u 2, .u 3, .u 4, .u 6, .u 5, .w1, .u 0, .u 1] (by decide)
          (hex 2 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact not_seq .l12 hG hfU_inj (hbaseL8 hfU) hfV hdisj b b [(.u 5, .u 3, .w1)]
          [.u 4, .u 2, .u 3, .w1, .u 5, .u 6, .u 0, .u 1] (by decide)
          (hex 3 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact h4 hag
      · exact ha5 rfl
      · exact h6 hag
      · exact h7 hag
      · exact h8 hag
  by_cases hyU : y ∈ univ.image fU <;> by_cases hzU : z ∈ univ.image fU
  · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨j₀, _, rfl⟩ := mem_image.mp hzU
    have idx_lt : ∀ i : Fin 9, fU i ∈ g → fU i ≠ fU 5 → i.1 < 4 := fun i hig hi5 ↦ by
      by_contra hge
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
        rfl | rfl | rfl | rfl | rfl
      · exact h4 hig
      · exact hi5 rfl
      · exact h6 hig
      · exact h7 hig
      · exact h8 hig
    have aux_pair : ∀ (i j : Fin 9), i < j → i.1 < 4 → j.1 < 4 →
        ({fU 5, fU i, fU j} : Finset V) ∈ G.edges → False := fun i j hij hi4 hj4 heG ↦ by
      have hno : ∀ e₀ ∈ graphL8.edges, (5 : Fin 9) ∉ e₀ → ¬ (i ∈ e₀ ∧ j ∈ e₀) :=
        fun e₀ he₀ h5n ⟨hi, hj⟩ ↦ by
          have heq := hG.isLinear.eq_of_pair_subset heG
            ((isEmbed_iff.mp hfU).2.image_mem he₀) (hfU_inj.ne (ne_of_lt hij))
            (by simp) (by simp) (mem_image_of_mem fU hi) (mem_image_of_mem fU hj)
          rcases mem_image.mp (heq ▸ by simp : fU 5 ∈ e₀.image fU) with ⟨k, hk, hkf⟩
          exact h5n (hfU_inj hkf ▸ hk)
      have h012 := hno {0, 1, 2} (by rw [edges_graphL8]; simp) (by decide)
      have h234 := hno {2, 3, 4} (by rw [edges_graphL8]; simp) (by decide)
      have hex : ∀ i₀ j₀ : Fin 9, fU i₀ = fU i → fU j₀ = fU j →
          ∀ t ∈ [(.u 5, .u i₀, .u j₀)], evalTriple fU fV (fU 0) (fU 0) t ∈ G.edges :=
        fun i₀ j₀ hi₀ hj₀ ↦ forall_mem_one (by simpa [evalTriple, evalTok, hi₀, hj₀] using heG)
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | exact absurd hi4 (by decide)
          | exact absurd hj4 (by decide)
          | exact absurd ⟨by decide, by decide⟩ h012
          | exact absurd ⟨by decide, by decide⟩ h234
          | exact not_seq .l12 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
              [(.u 5, .u 0, .u 3)] [.u 3, .u 4, .u 2, .u 1, .u 0, .u 5, .u 7, .u 8]
              (by decide) (hex 0 3 rfl rfl) (by simp) (by simp) (by simp)
          | exact not_seq .l12 hG hfU_inj (hbaseL8 hfU) hfV hdisj (fU 0) (fU 0)
              [(.u 5, .u 1, .u 3)] [.u 3, .u 4, .u 2, .u 0, .u 1, .u 5, .u 7, .u 8]
              (by decide) (hex 1 3 rfl rfl) (by simp) (by simp) (by simp)
    have hi4 := idx_lt i₀ hy_g (ne_of_mem_erase hy_m)
    have hj4 := idx_lt j₀ hz_g (ne_of_mem_erase hz_m)
    rcases lt_or_gt_of_ne (fun h ↦ hyz (congrArg fU h)) with hlt | hgt
    · exact aux_pair i₀ j₀ hlt hi4 hj4 (hg_eq ▸ hgG)
    · exact aux_pair j₀ i₀ hgt hj4 hi4
        (triple_perm_021 (fU 5) (fU i₀) (fU j₀) ▸ hg_eq ▸ hgG)
  · exact aux_one hyU hzU hzV (hg_eq ▸ hgG) hy_g (ne_of_mem_erase hy_m)
  · exact aux_one hzU hyU hyV (triple_perm_021 (fU 5) y z ▸ hg_eq ▸ hgG) hz_g
      (ne_of_mem_erase hz_m)
  · exact not_seq .p4 hG hfU_inj (hbaseL8 hfU) hfV hdisj y z [(.u 5, .w1, .w2)]
      [.u 0, .u 1, .u 2, .u 3, .u 4, .u 6, .u 5, .w1, .w2] (by decide)
      (forall_mem_one (by simpa [evalTriple, evalTok, ← hg_eq] using hgG))
      (fun _ ↦ ⟨hyU, hyV⟩) (fun _ ↦ ⟨hzU, hzV⟩) (fun _ _ ↦ hyz)

private def redL8Ok (k : Fin 9) (σ : Fin 9 → Fin 9) : Bool :=
  permOk9 listL8 σ && (σ 2 == 2) && (σ 3 == 3) && (σ 5 == k) &&
  ([6, 7, 8].all fun i : Fin 9 ↦ decide (σ i ≠ k ∧ σ i ∈ ({5, 6, 7, 8} : Finset (Fin 9))))

private lemma reduce_mem_S_l8 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU) {g : Finset V}
    (hg : g ∈ incEdgesAt G (S_l8 fU) 1) :
    ∃ fU' : Fin 9 → V, graphL8.IsEmbed G fU' ∧ univ.image fU' = univ.image fU ∧
      fU' 2 = fU 2 ∧ fU' 3 = fU 3 ∧ fU' 5 ∈ g ∧ fU' 6 ∉ g ∧ fU' 7 ∉ g ∧ fU' 8 ∉ g := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_incEdgesAt_iff.mp hg with ⟨_, hc1⟩
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  rcases mem_inter.mp (hx_eq ▸ mem_singleton_self x) with ⟨hxg, hxS⟩
  have huniq : ∀ {k : Fin 9}, k ∈ ({5, 6, 7, 8} : Finset (Fin 9)) → fU k ≠ x → fU k ∉ g :=
    fun hk hne hmem ↦ hne <| mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hmem, by
      simp only [S_l8, mem_insert, mem_singleton]; fin_cases hk <;> simp⟩)
  have mk_res : ∀ {k : Fin 9} {σ : Fin 9 → Fin 9},
      x = fU k → redL8Ok k σ = true →
      ∃ fU' : Fin 9 → V, graphL8.IsEmbed G fU' ∧ univ.image fU' = univ.image fU ∧
        fU' 2 = fU 2 ∧ fU' 3 = fU 3 ∧ fU' 5 ∈ g ∧ fU' 6 ∉ g ∧ fU' 7 ∉ g ∧ fU' 8 ∉ g :=
    fun {k σ} hx hok ↦ by
      simp only [redL8Ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨hp, h2⟩, h3⟩, h5⟩, h678⟩
      obtain ⟨hfU', himg⟩ := isEmbed_and_image_of_permOk9 edges_graphL8_toFinset hfU hp
      have hnot : ∀ i : Fin 9, i ∈ ([6, 7, 8] : List (Fin 9)) → (fU ∘ σ) i ∉ g := fun i hi ↦
        huniq (h678 i hi).2 (hx ▸ hfU_inj.ne (h678 i hi).1)
      refine ⟨fU ∘ σ, hfU', himg, congrArg fU h2, congrArg fU h3, ?_,
        hnot 6 (by simp), hnot 7 (by simp), hnot 8 (by simp)⟩
      rw [Function.comp_apply, h5, ← hx]; exact hxg
  simp only [S_l8, mem_insert, mem_singleton] at hxS
  rcases hxS with rfl | rfl | rfl | rfl
  · exact mk_res rfl (by decide : redL8Ok 5 id = true)
  · exact mk_res rfl (by decide : redL8Ok 6 swap56L8 = true)
  · exact mk_res rfl (by decide : redL8Ok 7 swap5678L8 = true)
  · exact mk_res rfl (by decide : redL8Ok 8 swap58L8 = true)

private lemma mem_E1_S_l8_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hg : g ∈ incEdgesAt G (S_l8 fU) 1) :
    fV 2 ∈ g ∧ (fU 2 ∈ g ∨ fU 3 ∈ g) := by
  obtain ⟨fU', hfU', himg, h2, h3, h5, h6, h7, h8⟩ := reduce_mem_S_l8 hfU hg
  have hdisj' : Disjoint (univ.image fU') (univ.image fV) := by rw [himg]; exact hdisj
  have hgG := (mem_incEdgesAt_iff.mp hg).1
  have hneV : (g ∩ univ.image fV).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
    exact aux_five_inter_V_nonempty_l8 hG hfU' hfV hdisj' hgG h5 h6 h7 h8 hnone
  have hfU'_inj := (isEmbed_iff.mp hfU').1
  have hv2 : fV 2 ∈ g := mem_v2_of_not_center_and_not_twoCenter hG isConnected_graphL8
    not_isCenter_graphL8 hfU' hfV hdisj' hgG hneV h5
    (by rw [twoCenters_graphL8_eq]; decide)
    (fun p hp ↦ by
      rw [centerPairs_graphL8_eq] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
  have h5_notV : fU' 5 ∉ univ.image fV :=
    disjoint_left.mp hdisj' (mem_image_of_mem fU' (mem_univ 5))
  have hv2_only := v2_only_in_V hG.isLinear hfV hgG hv2 ⟨fU' 5, h5, h5_notV⟩
  have h5_v2 : fU' 5 ≠ fV 2 := fun h ↦ h5_notV (h ▸ mem_image_of_mem fV (mem_univ 2))
  obtain ⟨w, hw5, hwv2, hg_eq0⟩ := exists_third_of_two_mem_edge hgG h5_v2 h5 hv2
  have hg_eq : g = {fU' 5, fV 2, w} := hg_eq0.trans (triple_perm_021 (fU' 5) w (fV 2)).symm
  have hwV : w ∉ univ.image fV := fun hw ↦ hwv2 (hv2_only w hw (hg_eq ▸ by simp))
  by_cases hwU : w ∈ univ.image fU'
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hwU
    have hex : ∀ i₀ : Fin 9, fU' i₀ = fU' i → ∀ t ∈ [(.u 5, .v 2, .u i₀)],
        evalTriple fU' fV (fU' 0) (fU' 0) t ∈ G.edges := fun i₀ hi₀ ↦
      forall_mem_one (by simpa [evalTriple, evalTok, hi₀, ← hg_eq] using hgG)
    refine ⟨hv2, ?_⟩
    fin_cases i
    · exact absurd (not_p5_of_seq hG hfU'_inj (hbaseL8 hfU') hfV hdisj' (fU' 0) (fU' 0)
        [(.u 5, .v 2, .u 0)] [.v 0, .v 1, .v 2, .u 5, .u 0, .u 1, .u 2, .u 3, .u 4, .u 7, .u 8]
        (by decide) (hex 0 rfl) (by simp) (by simp) (by simp)) False.elim
    · exact absurd (not_p5_of_seq hG hfU'_inj (hbaseL8 hfU') hfV hdisj' (fU' 0) (fU' 0)
        [(.u 5, .v 2, .u 1)] [.v 0, .v 1, .v 2, .u 5, .u 1, .u 0, .u 2, .u 3, .u 4, .u 7, .u 8]
        (by decide) (hex 1 rfl) (by simp) (by simp) (by simp)) False.elim
    · exact Or.inl (h2 ▸ hg_eq ▸ by simp)
    · exact Or.inr (h3 ▸ hg_eq ▸ by simp)
    · have heq := hG.isLinear.eq_of_pair_subset hgG
        (hbaseL8 hfU' (4, 5, 6) (by simp [baseTriplesL8]))
        (hfU'_inj.ne (by decide : (4 : Fin 9) ≠ 5))
        (hg_eq ▸ by simp) (hg_eq ▸ by simp) (by simp) (by simp)
      exact absurd (heq ▸ by simp : fU' 6 ∈ g) h6
    · exact absurd rfl hw5
    · exact absurd (hg_eq ▸ by simp : fU' 6 ∈ g) h6
    · exact absurd (hg_eq ▸ by simp : fU' 7 ∈ g) h7
    · exact absurd (hg_eq ▸ by simp : fU' 8 ∈ g) h8
  · exact absurd (not_p5_of_seq hG hfU'_inj (hbaseL8 hfU') hfV hdisj' w w [(.u 5, .v 2, .w1)]
      [.u 0, .u 1, .u 2, .u 3, .u 4, .u 6, .u 5, .w1, .v 2, .v 1, .v 0] (by decide)
      (forall_mem_one (by simpa [evalTriple, evalTok, ← hg_eq] using hgG))
      (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (fun _ h ↦ by simp at h)) False.elim

private lemma card_incEdgesAt_S_l8_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL8.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(incEdgesAt G (S_l8 fU) 1) ≤ 2 := by
  let E₁ := incEdgesAt G (S_l8 fU) 1
  have hcov : E₁ ⊆ E₁.filter (fU 2 ∈ ·) ∪ E₁.filter (fU 3 ∈ ·) := fun g hg ↦ by
    rcases (mem_E1_S_l8_spec hG hfU hfV hdisj hg).2 with h2 | h3
    · exact mem_union_left _ (mem_filter.mpr ⟨hg, h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hg, h3⟩)
  have hle := card_filter_mem_le_one_of_v2 hG.isLinear hdisj
    (fun _ hg ↦ (mem_incEdgesAt_iff.mp hg).1)
    (fun _ hg ↦ (mem_E1_S_l8_spec hG hfU hfV hdisj hg).1)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add (hle 2) (hle 3)))

/-- An extremal candidate `G` contains no vertex-disjoint copies of `L_8` (`graphL8`) and `P_2`
(`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_graphL8_and_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 9 → V}
    (hfU : graphL8.IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := fun hdisj ↦ by
  have hdense := hG.mul_card_le_incEdgesSet (S_l8 fU)
  rw [card_S_l8 (isEmbed_iff.mp hfU).1] at hdense
  have hpart := card_incEdgesSet_eq_add G (S_l8 fU)
  have h3 := incEdgesAt_S_l8_three_empty hG.isLinear hfU
  have h2 := card_incEdgesAt_S_l8_two_le hG hfU hfV hdisj
  have h1 := card_incEdgesAt_S_l8_one_le hG hfU hfV hdisj
  rw [h3, card_empty] at hpart
  omega

/-- Induced-subhypergraph avoidance for `L_8` and `P_2`: if `U_set` and `V_set` are disjoint, then
`G.induce U_set` and `G.induce V_set` cannot simultaneously embed `graphL8` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_graphL8_and_p2_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ (graphL8.Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL8 hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_graphL8_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end CaseL8

/-! ### 3. Case (5): Disjoint `L_{13}` and `P_2` Avoidance -/

section CaseL13

private def listL13 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}]

private lemma edges_graphL13_toFinset : graphL13.edges = listL13.toFinset := by
  rw [edges_graphL13]; simp [listL13]

private def baseTriplesL13 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (2, 7, 8)]

private lemma hbaseL13 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU) :
    ∀ t ∈ baseTriplesL13, ({fU t.1, fU t.2.1, fU t.2.2} : Finset V) ∈ G.edges := by
  have hmem : ∀ a b c : Fin 9, ({a, b, c} : Finset (Fin 9)) ∈ graphL13.edges →
      ({fU a, fU b, fU c} : Finset V) ∈ G.edges := fun a b c h ↦ by
    simpa [image_insert] using (isEmbed_iff.mp hfU).2.image_mem h
  intro t ht
  simp only [baseTriplesL13, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact hmem _ _ _ (by rw [edges_graphL13]; simp)

private def swap34L13 : Fin 9 → Fin 9 := ![0, 1, 2, 4, 3, 5, 6, 7, 8]
private def swap56L13 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 6, 5, 7, 8]
private def swap78L13 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 8, 7]
private def rot120L13 : Fin 9 → Fin 9 := ![1, 2, 0, 5, 6, 7, 8, 3, 4]
private def swap12L13 : Fin 9 → Fin 9 := ![0, 2, 1, 3, 4, 7, 8, 5, 6]

private def S_l13 {V : Type*} [DecidableEq V] (fU : Fin 9 → V) : Finset V :=
  {fU 3, fU 4, fU 5, fU 6, fU 7, fU 8}

private lemma card_S_l13 {V : Type*} [DecidableEq V] {fU : Fin 9 → V}
    (hfU_inj : Function.Injective fU) : #(S_l13 fU) = 6 := by
  have himg : S_l13 fU = ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)).image fU := by
    simp [S_l13, image_insert]
  rw [himg, card_image_of_injective _ hfU_inj]; decide

private lemma incEdgesAt_S_l13_three_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    incEdgesAt G (S_l13 fU) 3 = ∅ := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc3⟩
  have heS : e ⊆ S_l13 fU :=
    (eq_of_subset_of_card_le inter_subset_left (by rw [hc3, G.edge_card e heG])).symm.trans_subset
      inter_subset_right
  have no_pair : ∀ (a b c : Fin 9), ({fU a, fU b, fU c} : Finset V) ∈ G.edges →
      a ∉ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)) → b ≠ c → #(e ∩ {fU b, fU c}) ≤ 1 :=
    fun a b c heabc ha hbc_ne ↦
      card_inter_pair_le_one (hfU_inj.ne hbc_ne) fun ⟨hb, hc⟩ ↦ by
        have heq := hG.isLinear.eq_of_pair_subset heG heabc (hfU_inj.ne hbc_ne)
          hb hc (by simp) (by simp)
        have ha_in : fU a ∈ S_l13 fU := heS (heq ▸ by simp)
        simp only [S_l13, mem_insert, mem_singleton, hfU_inj.eq_iff] at ha_in
        exact ha (by simp only [mem_insert, mem_singleton]; exact ha_in)
  have h034 : ({fU 0, fU 3, fU 4} : Finset V) ∈ G.edges :=
    hbaseL13 hfU (0, 3, 4) (by simp [baseTriplesL13])
  have h156 : ({fU 1, fU 5, fU 6} : Finset V) ∈ G.edges :=
    hbaseL13 hfU (1, 5, 6) (by simp [baseTriplesL13])
  have h278 : ({fU 2, fU 7, fU 8} : Finset V) ∈ G.edges :=
    hbaseL13 hfU (2, 7, 8) (by simp [baseTriplesL13])
  have hle34 := no_pair 0 3 4 h034 (by decide) (by decide)
  have hle56 := no_pair 1 5 6 h156 (by decide) (by decide)
  have hle78 := no_pair 2 7 8 h278 (by decide) (by decide)
  have hS_sub : S_l13 fU ⊆ {fU 3, fU 4} ∪ ({fU 5, fU 6} ∪ {fU 7, fU 8}) := fun z hz ↦ by
    simp only [S_l13, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have he_sub : e ⊆ (e ∩ {fU 3, fU 4}) ∪ ((e ∩ {fU 5, fU 6}) ∪ (e ∩ {fU 7, fU 8})) := by
    rw [← inter_union_distrib_left, ← inter_union_distrib_left]
    exact subset_inter Subset.rfl (heS.trans hS_sub)
  have hcard := (card_le_card he_sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [G.edge_card e heG] at hcard
  have aux_357 : ∀ {σ : Fin 9 → Fin 9}, permOk9 listL13 σ = true →
      fU (σ 3) ∈ e → fU (σ 5) ∈ e → fU (σ 7) ∈ e → False := fun {σ} hok h3 h5 h7 ↦ by
    obtain ⟨hfU', himg⟩ := isEmbed_and_image_of_permOk9 edges_graphL13_toFinset hfU hok
    let fU' := fU ∘ σ
    have hfU'_inj := (isEmbed_iff.mp hfU').1
    have he_eq : e = {fU' 3, fU' 5, fU' 7} := by
      have hsub : ({fU' 3, fU' 5, fU' 7} : Finset V) ⊆ e :=
        insert_subset_iff.mpr ⟨h3, insert_subset_iff.mpr ⟨h5, singleton_subset_iff.mpr h7⟩⟩
      have hc : #({fU' 3, fU' 5, fU' 7} : Finset V) = 3 := by
        rw [card_insert_of_notMem, card_pair (hfU'_inj.ne (by decide))]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hfU'_inj.ne (by decide), hfU'_inj.ne (by decide)⟩
      exact (eq_of_subset_of_card_le hsub (by rw [G.edge_card e heG, hc])).symm
    exact not_seq .c4 hG hfU'_inj (hbaseL13 hfU') hfV (by rw [himg]; exact hdisj)
      (fU' 0) (fU' 0) [(.u 3, .u 5, .u 7)] [.u 0, .u 1, .u 2, .u 8, .u 7, .u 5, .u 3, .u 4]
      (by decide) (forall_mem_one (by simp only [evalTriple, evalTok]; rw [← he_eq]; exact heG))
      (by simp) (by simp) (by simp)
  have hc34 : #(e ∩ {fU 3, fU 4}) = 1 := by omega
  have hc56 : #(e ∩ {fU 5, fU 6}) = 1 := by omega
  have hc78 : #(e ∩ {fU 7, fU 8}) = 1 := by omega
  rcases card_inter_pair_mem hc34 with h3 | h4 <;>
    rcases card_inter_pair_mem hc56 with h5 | h6 <;>
      rcases card_inter_pair_mem hc78 with h7 | h8
  · exact aux_357 (σ := id) (by decide) h3 h5 h7
  · exact aux_357 (σ := swap78L13) (by decide) h3 h5 h8
  · exact aux_357 (σ := swap56L13) (by decide) h3 h6 h7
  · exact aux_357 (σ := swap56L13 ∘ swap78L13) (by decide) h3 h6 h8
  · exact aux_357 (σ := swap34L13) (by decide) h4 h5 h7
  · exact aux_357 (σ := swap34L13 ∘ swap78L13) (by decide) h4 h5 h8
  · exact aux_357 (σ := swap34L13 ∘ swap56L13) (by decide) h4 h6 h7
  · exact aux_357 (σ := swap34L13 ∘ swap56L13 ∘ swap78L13) (by decide) h4 h6 h8

private lemma not_mem_E2_S_l13_of_3_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {h : Finset V} (hhG : h ∈ G.edges) (h3 : fU 3 ∈ h) (h5 : fU 5 ∈ h)
    (h4 : fU 4 ∉ h) (h6 : fU 6 ∉ h) (h7 : fU 7 ∉ h) (h8 : fU 8 ∉ h) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  obtain ⟨w, hw3, hw5, hh_eq0⟩ :=
    exists_third_of_two_mem_edge hhG (hfU_inj.ne (by decide : (3 : Fin 9) ≠ 5)) h3 h5
  have hh_eq : h = {fU 3, fU 5, w} := hh_eq0.trans (triple_perm_021 (fU 3) w (fU 5)).symm
  by_cases hwV : w ∈ univ.image fV
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hwV
    exact not_p5_pfx_p2Tail hG hfU_inj (hbaseL13 hfU) hfV hdisj j 3 5
      [.u 8, .u 7, .u 2, .u 1, .u 0, .u 4, .u 3, .u 5] (hh_eq ▸ hhG)
      (by fin_cases j <;> decide) (by decide) (by decide)
  · by_cases hwU : w ∈ univ.image fU
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hwU
      fin_cases i
      · have heq := hG.isLinear.eq_of_pair_subset hhG
          (hbaseL13 hfU (0, 3, 4) (by simp [baseTriplesL13]))
          (hfU_inj.ne (by decide : (0 : Fin 9) ≠ 3))
          (hh_eq ▸ by simp) (hh_eq ▸ by simp) (by simp) (by simp)
        exact h4 (heq ▸ by simp)
      · have heq := hG.isLinear.eq_of_pair_subset hhG
          (hbaseL13 hfU (1, 5, 6) (by simp [baseTriplesL13]))
          (hfU_inj.ne (by decide : (1 : Fin 9) ≠ 5))
          (hh_eq ▸ by simp) (hh_eq ▸ by simp) (by simp) (by simp)
        exact h6 (heq ▸ by simp)
      · exact not_seq .l11 hG hfU_inj (hbaseL13 hfU) hfV hdisj (fU 0) (fU 0)
          [(.u 3, .u 5, .u 2)] [.u 2, .u 1, .u 0, .u 4, .u 3, .u 5, .u 7, .u 8] (by decide)
          (forall_mem_one (by
            have h352 : ({fU 3, fU 5, fU 2} : Finset V) ∈ G.edges := hh_eq ▸ hhG
            simpa [evalTriple, evalTok] using h352))
          (by simp) (by simp) (by simp)
      · exact hw3 rfl
      · exact h4 (hh_eq ▸ by simp)
      · exact hw5 rfl
      · exact h6 (hh_eq ▸ by simp)
      · exact h7 (hh_eq ▸ by simp)
      · exact h8 (hh_eq ▸ by simp)
    · exact not_seq .p4 hG hfU_inj (hbaseL13 hfU) hfV hdisj w w [(.u 3, .u 5, .w1)]
        [.u 8, .u 7, .u 2, .u 1, .u 0, .u 4, .u 3, .u 5, .w1] (by decide)
        (forall_mem_one (by simpa [evalTriple, evalTok, ← hh_eq] using hhG))
        (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (fun _ h' ↦ by simp at h')

private lemma card_incEdgesAt_S_l13_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(incEdgesAt G (S_l13 fU) 2) ≤ 3 := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have hsub : incEdgesAt G (S_l13 fU) 2 ⊆
      {{fU 0, fU 3, fU 4}, {fU 1, fU 5, fU 6}, {fU 2, fU 7, fU 8}} := by
    intro h hh
    rcases mem_incEdgesAt_iff.mp hh with ⟨hhG, hc2⟩
    by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
    have h034 : ({fU 0, fU 3, fU 4} : Finset V) ∈ G.edges :=
      hbaseL13 hfU (0, 3, 4) (by simp [baseTriplesL13])
    have h156 : ({fU 1, fU 5, fU 6} : Finset V) ∈ G.edges :=
      hbaseL13 hfU (1, 5, 6) (by simp [baseTriplesL13])
    have h278 : ({fU 2, fU 7, fU 8} : Finset V) ∈ G.edges :=
      hbaseL13 hfU (2, 7, 8) (by simp [baseTriplesL13])
    have hno34 : ¬ (fU 3 ∈ h ∧ fU 4 ∈ h) := fun ⟨h3, h4⟩ ↦ hnot.1 <|
      hG.isLinear.eq_of_pair_subset hhG h034 (hfU_inj.ne (by decide : (3 : Fin 9) ≠ 4))
        h3 h4 (by simp) (by simp)
    have hno56 : ¬ (fU 5 ∈ h ∧ fU 6 ∈ h) := fun ⟨h5, h6⟩ ↦ hnot.2.1 <|
      hG.isLinear.eq_of_pair_subset hhG h156 (hfU_inj.ne (by decide : (5 : Fin 9) ≠ 6))
        h5 h6 (by simp) (by simp)
    have hno78 : ¬ (fU 7 ∈ h ∧ fU 8 ∈ h) := fun ⟨h7, h8⟩ ↦ hnot.2.2 <|
      hG.isLinear.eq_of_pair_subset hhG h278 (hfU_inj.ne (by decide : (7 : Fin 9) ≠ 8))
        h7 h8 (by simp) (by simp)
    have hle34 := card_inter_pair_le_one (hfU_inj.ne (by decide : (3 : Fin 9) ≠ 4)) hno34
    have hle56 := card_inter_pair_le_one (hfU_inj.ne (by decide : (5 : Fin 9) ≠ 6)) hno56
    have hle78 := card_inter_pair_le_one (hfU_inj.ne (by decide : (7 : Fin 9) ≠ 8)) hno78
    have hS_sub : S_l13 fU ⊆ {fU 3, fU 4} ∪ ({fU 5, fU 6} ∪ {fU 7, fU 8}) := fun z hz ↦ by
      simp only [S_l13, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hinter_sub : h ∩ S_l13 fU ⊆
        (h ∩ {fU 3, fU 4}) ∪ ((h ∩ {fU 5, fU 6}) ∪ (h ∩ {fU 7, fU 8})) := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left]
      exact inter_subset_inter_left hS_sub
    have hcard := (card_le_card hinter_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hpair_disj : ∀ (a b c d : Fin 9), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        Disjoint (h ∩ {fU a, fU b}) (h ∩ {fU c, fU d}) := fun a b c d hac had hbc hbd ↦
      disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        have hz₁' := (mem_inter.mp hz₁).2; have hz₂' := (mem_inter.mp hz₂).2
        simp only [mem_insert, mem_singleton] at hz₁' hz₂'
        rcases hz₁' with rfl | rfl <;> rcases hz₂' with h' | h' <;>
          first | exact hac (hfU_inj h') | exact had (hfU_inj h') |
            exact hbc (hfU_inj h') | exact hbd (hfU_inj h')
    have hunion_sub : (h ∩ {fU 3, fU 4}) ∪ ((h ∩ {fU 5, fU 6}) ∪ (h ∩ {fU 7, fU 8})) ⊆
        h ∩ S_l13 fU := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left]
      exact inter_subset_inter_left fun z hz ↦ by
        simp only [mem_union, mem_insert, mem_singleton] at hz
        rcases hz with (rfl | rfl) | ((rfl | rfl) | (rfl | rfl)) <;> simp [S_l13]
    have hd56_78 : Disjoint (h ∩ {fU 5, fU 6}) (h ∩ {fU 7, fU 8}) :=
      hpair_disj 5 6 7 8 (by decide) (by decide) (by decide) (by decide)
    have hd34_58 : Disjoint (h ∩ {fU 3, fU 4}) ((h ∩ {fU 5, fU 6}) ∪ (h ∩ {fU 7, fU 8})) :=
      disjoint_union_right.mpr
        ⟨hpair_disj 3 4 5 6 (by decide) (by decide) (by decide) (by decide),
         hpair_disj 3 4 7 8 (by decide) (by decide) (by decide) (by decide)⟩
    have hcard_le : #(h ∩ {fU 3, fU 4}) + (#(h ∩ {fU 5, fU 6}) + #(h ∩ {fU 7, fU 8})) ≤ 2 := by
      rw [← card_union_of_disjoint hd56_78, ← card_union_of_disjoint hd34_58]
      exact (card_le_card hunion_sub).trans_eq hc2
    have mk_35 : ∀ {σ : Fin 9 → Fin 9}, permOk9 listL13 σ = true →
        (fU (σ 3) ∈ h ∨ fU (σ 4) ∈ h) → (fU (σ 5) ∈ h ∨ fU (σ 6) ∈ h) →
        fU (σ 7) ∉ h → fU (σ 8) ∉ h → ¬ (fU (σ 3) ∈ h ∧ fU (σ 4) ∈ h) →
        ¬ (fU (σ 5) ∈ h ∧ fU (σ 6) ∈ h) → False :=
      fun {σ} hok h34 h56 h7 h8 hno34' hno56' ↦ by
        obtain ⟨hfU', himg⟩ := isEmbed_and_image_of_permOk9 edges_graphL13_toFinset hfU hok
        have hdisj' : Disjoint (univ.image (fU ∘ σ)) (univ.image fV) := by rw [himg]; exact hdisj
        have go : ∀ {τ : Fin 9 → Fin 9}, permOk9 listL13 τ = true →
            fU (σ (τ 3)) ∈ h → fU (σ (τ 5)) ∈ h → fU (σ (τ 4)) ∉ h → fU (σ (τ 6)) ∉ h →
            fU (σ (τ 7)) ∉ h → fU (σ (τ 8)) ∉ h → False := fun {τ} hokτ a3 a5 a4 a6 a7 a8 ↦ by
          obtain ⟨hfU'', himg'⟩ := isEmbed_and_image_of_permOk9 edges_graphL13_toFinset hfU' hokτ
          exact not_mem_E2_S_l13_of_3_5 hG hfU'' hfV (by rw [himg']; exact hdisj')
            hhG a3 a5 a4 a6 a7 a8
        rcases h34 with h3 | h4 <;> rcases h56 with h5 | h6
        · exact not_mem_E2_S_l13_of_3_5 hG hfU' hfV hdisj' hhG h3 h5
            (fun h4' ↦ hno34' ⟨h3, h4'⟩) (fun h6' ↦ hno56' ⟨h5, h6'⟩) h7 h8
        · exact go (τ := swap56L13) (by decide) h3 h6
            (fun h4' ↦ hno34' ⟨h3, h4'⟩) (fun h5' ↦ hno56' ⟨h5', h6⟩) h7 h8
        · exact go (τ := swap34L13) (by decide) h4 h5
            (fun h3' ↦ hno34' ⟨h3', h4⟩) (fun h6' ↦ hno56' ⟨h5, h6'⟩) h7 h8
        · exact go (τ := swap34L13 ∘ swap56L13) (by decide) h4 h6
            (fun h3' ↦ hno34' ⟨h3', h4⟩) (fun h5' ↦ hno56' ⟨h5', h6⟩) h7 h8
    rcases (by omega :
        (#(h ∩ {fU 3, fU 4}) = 1 ∧ #(h ∩ {fU 5, fU 6}) = 1 ∧ #(h ∩ {fU 7, fU 8}) = 0) ∨
        (#(h ∩ {fU 3, fU 4}) = 1 ∧ #(h ∩ {fU 5, fU 6}) = 0 ∧ #(h ∩ {fU 7, fU 8}) = 1) ∨
        (#(h ∩ {fU 3, fU 4}) = 0 ∧ #(h ∩ {fU 5, fU 6}) = 1 ∧ #(h ∩ {fU 7, fU 8}) = 1)) with
      ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · exact mk_35 (σ := id) (by decide) (card_inter_pair_mem c1) (card_inter_pair_mem c2)
        (card_inter_pair_not_mem c3).1 (card_inter_pair_not_mem c3).2 hno34 hno56
    · exact mk_35 (σ := swap12L13) (by decide) (card_inter_pair_mem c1)
        (card_inter_pair_mem c3) (card_inter_pair_not_mem c2).1
        (card_inter_pair_not_mem c2).2 hno34 hno78
    · exact mk_35 (σ := rot120L13) (by decide) (card_inter_pair_mem c2)
        (card_inter_pair_mem c3) (card_inter_pair_not_mem c1).1
        (card_inter_pair_not_mem c1).2 hno56 hno78
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))

private lemma aux_three_inter_V_nonempty_l13 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hgG : g ∈ G.edges) (h3 : fU 3 ∈ g)
    (h4 : fU 4 ∉ g) (h5 : fU 5 ∉ g) (h6 : fU 6 ∉ g) (h7 : fU 7 ∉ g) (h8 : fU 8 ∉ g)
    (hdisjV : Disjoint g (univ.image fV)) : False := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  have h034 := hbaseL13 hfU (0, 3, 4) (by simp [baseTriplesL13])
  have h0 : fU 0 ∉ g := fun h0g ↦
    h4 <| (hG.isLinear.eq_of_pair_subset hgG h034
      (hfU_inj.ne (by decide : (0 : Fin 9) ≠ 3)) h0g h3 (by simp) (by simp)) ▸ by simp
  obtain ⟨y, z, hyz, hyz_eq⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem h3, G.edge_card g hgG] : #(g.erase (fU 3)) = 2)
  have hy_m : y ∈ g.erase (fU 3) := hyz_eq ▸ mem_insert_self y {z}
  have hz_m : z ∈ g.erase (fU 3) := hyz_eq ▸ mem_insert_of_mem (mem_singleton_self z)
  have hg_eq : g = {fU 3, y, z} := (insert_erase h3).symm.trans (by rw [hyz_eq])
  have hy_g : y ∈ g := mem_of_mem_erase hy_m
  have hz_g : z ∈ g := mem_of_mem_erase hz_m
  have hyV : y ∉ univ.image fV := disjoint_left.mp hdisjV hy_g
  have hzV : z ∉ univ.image fV := disjoint_left.mp hdisjV hz_g
  have aux_one : ∀ {a b : V}, a ∈ univ.image fU → b ∉ univ.image fU → b ∉ univ.image fV →
      ({fU 3, a, b} : Finset V) ∈ G.edges → a ∈ g → a ≠ fU 3 → False :=
    fun {a b} haU hbU hbV heG hag ha3 ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp haU
      have hex : ∀ i₀ : Fin 9, fU i₀ = fU i → ∀ t ∈ [(.u 3, .u i₀, .w1)],
          evalTriple fU fV b b t ∈ G.edges := fun i₀ hi₀ ↦
        forall_mem_one (by simpa [evalTriple, evalTok, hi₀] using heG)
      fin_cases i
      · exact h0 hag
      · exact not_seq .l11 hG hfU_inj (hbaseL13 hfU) hfV hdisj b b [(.u 3, .u 1, .w1)]
          [.u 1, .u 2, .u 0, .u 4, .u 3, .w1, .u 5, .u 6] (by decide)
          (hex 1 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact not_seq .l12 hG hfU_inj (hbaseL13 hfU) hfV hdisj b b [(.u 3, .u 2, .w1)]
          [.u 0, .u 1, .u 2, .w1, .u 3, .u 4, .u 5, .u 6] (by decide)
          (hex 2 rfl) (fun _ ↦ ⟨hbU, hbV⟩) (by simp) (fun _ h ↦ by simp at h)
      · exact ha3 rfl
      · exact h4 hag
      · exact h5 hag
      · exact h6 hag
      · exact h7 hag
      · exact h8 hag
  by_cases hyU : y ∈ univ.image fU <;> by_cases hzU : z ∈ univ.image fU
  · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hyU
    obtain ⟨j₀, _, rfl⟩ := mem_image.mp hzU
    have idx_12 : ∀ i : Fin 9, fU i ∈ g → fU i ≠ fU 3 → i = 1 ∨ i = 2 := fun i hig hi3 ↦ by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hi3 |
          exact absurd hig h0 | exact absurd hig h4 | exact absurd hig h5 |
          exact absurd hig h6 | exact absurd hig h7 | exact absurd hig h8
    have h12 : fU 1 ∈ g ∧ fU 2 ∈ g := by
      rcases idx_12 i₀ hy_g (ne_of_mem_erase hy_m) with rfl | rfl <;>
        rcases idx_12 j₀ hz_g (ne_of_mem_erase hz_m) with rfl | rfl
      · exact absurd rfl hyz
      · exact ⟨hy_g, hz_g⟩
      · exact ⟨hz_g, hy_g⟩
      · exact absurd rfl hyz
    have heq := hG.isLinear.eq_of_pair_subset hgG
      (hbaseL13 hfU (0, 1, 2) (by simp [baseTriplesL13]))
      (hfU_inj.ne (by decide : (1 : Fin 9) ≠ 2)) h12.1 h12.2 (by simp) (by simp)
    have h3_in : fU 3 ∈ ({fU 0, fU 1, fU 2} : Finset V) := heq ▸ h3
    simp only [mem_insert, mem_singleton, hfU_inj.eq_iff] at h3_in; omega
  · exact aux_one hyU hzU hzV (hg_eq ▸ hgG) hy_g (ne_of_mem_erase hy_m)
  · exact aux_one hzU hyU hyV (triple_perm_021 (fU 3) y z ▸ hg_eq ▸ hgG) hz_g
      (ne_of_mem_erase hz_m)
  · exact not_seq .p4 hG hfU_inj (hbaseL13 hfU) hfV hdisj y z [(.u 3, .w1, .w2)]
      [.u 8, .u 7, .u 2, .u 1, .u 0, .u 4, .u 3, .w1, .w2] (by decide)
      (forall_mem_one (by simpa [evalTriple, evalTok, ← hg_eq] using hgG))
      (fun _ ↦ ⟨hyU, hyV⟩) (fun _ ↦ ⟨hzU, hzV⟩) (fun _ _ ↦ hyz)

private def redL13Ok (k : Fin 9) (σ : Fin 9 → Fin 9) : Bool :=
  permOk9 listL13 σ && (σ 3 == k) &&
  ([0, 1, 2].all fun i : Fin 9 ↦ decide (σ i ∈ ({0, 1, 2} : Finset (Fin 9)))) &&
  ([4, 5, 6, 7, 8].all fun i : Fin 9 ↦
    decide (σ i ≠ k ∧ σ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9))))

private lemma reduce_mem_S_l13 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU) {g : Finset V}
    (hg : g ∈ incEdgesAt G (S_l13 fU) 1) :
    ∃ fU' : Fin 9 → V, graphL13.IsEmbed G fU' ∧ univ.image fU' = univ.image fU ∧
      fU' 0 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧ fU' 1 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧
      fU' 2 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧
      fU' 3 ∈ g ∧ fU' 4 ∉ g ∧ fU' 5 ∉ g ∧ fU' 6 ∉ g ∧ fU' 7 ∉ g ∧ fU' 8 ∉ g := by
  have hfU_inj := (isEmbed_iff.mp hfU).1
  rcases mem_incEdgesAt_iff.mp hg with ⟨_, hc1⟩
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hc1
  rcases mem_inter.mp (hx_eq ▸ mem_singleton_self x) with ⟨hxg, hxS⟩
  have huniq : ∀ {k : Fin 9}, k ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)) → fU k ≠ x → fU k ∉ g :=
    fun hk hne hmem ↦ hne <| mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hmem, by
      simp only [S_l13, mem_insert, mem_singleton]; fin_cases hk <;> simp⟩)
  have mk_res : ∀ {k : Fin 9} {σ : Fin 9 → Fin 9},
      x = fU k → redL13Ok k σ = true →
      ∃ fU' : Fin 9 → V, graphL13.IsEmbed G fU' ∧ univ.image fU' = univ.image fU ∧
        fU' 0 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧ fU' 1 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧
        fU' 2 ∈ ({fU 0, fU 1, fU 2} : Finset V) ∧
        fU' 3 ∈ g ∧ fU' 4 ∉ g ∧ fU' 5 ∉ g ∧ fU' 6 ∉ g ∧ fU' 7 ∉ g ∧ fU' 8 ∉ g :=
    fun {k σ} hx hok ↦ by
      simp only [redL13Ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hp, h3⟩, h012⟩, h48⟩
      obtain ⟨hfU', himg⟩ := isEmbed_and_image_of_permOk9 edges_graphL13_toFinset hfU hp
      have hsub : ∀ i : Fin 9, i ∈ ([0, 1, 2] : List (Fin 9)) →
          (fU ∘ σ) i ∈ ({fU 0, fU 1, fU 2} : Finset V) := fun i hi ↦ by
        have hmem := h012 i hi
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [Function.comp_apply, h]
      have hnot : ∀ i : Fin 9, i ∈ ([4, 5, 6, 7, 8] : List (Fin 9)) → (fU ∘ σ) i ∉ g :=
        fun i hi ↦ huniq (h48 i hi).2 (hx ▸ hfU_inj.ne (h48 i hi).1)
      refine ⟨fU ∘ σ, hfU', himg, hsub 0 (by simp), hsub 1 (by simp), hsub 2 (by simp), ?_,
        hnot 4 (by simp), hnot 5 (by simp), hnot 6 (by simp), hnot 7 (by simp), hnot 8 (by simp)⟩
      rw [Function.comp_apply, h3, ← hx]; exact hxg
  simp only [S_l13, mem_insert, mem_singleton] at hxS
  rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk_res rfl (by decide : redL13Ok 3 id = true)
  · exact mk_res rfl (by decide : redL13Ok 4 swap34L13 = true)
  · exact mk_res rfl (by decide : redL13Ok 5 rot120L13 = true)
  · exact mk_res rfl (by decide : redL13Ok 6 (rot120L13 ∘ swap34L13) = true)
  · exact mk_res rfl (by decide : redL13Ok 7 (rot120L13 ∘ rot120L13) = true)
  · exact mk_res rfl (by decide : redL13Ok 8 (rot120L13 ∘ rot120L13 ∘ swap34L13) = true)

private lemma mem_E1_S_l13_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV))
    {g : Finset V} (hg : g ∈ incEdgesAt G (S_l13 fU) 1) :
    fV 2 ∈ g ∧ (fU 0 ∈ g ∨ fU 1 ∈ g ∨ fU 2 ∈ g) := by
  obtain ⟨fU', hfU', himg, h0m, h1m, h2m, h3, h4, h5, h6, h7, h8⟩ := reduce_mem_S_l13 hfU hg
  have hdisj' : Disjoint (univ.image fU') (univ.image fV) := by rw [himg]; exact hdisj
  have hgG := (mem_incEdgesAt_iff.mp hg).1
  have hneV : (g ∩ univ.image fV).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
    exact aux_three_inter_V_nonempty_l13 hG hfU' hfV hdisj' hgG h3 h4 h5 h6 h7 h8 hnone
  have hfU'_inj := (isEmbed_iff.mp hfU').1
  have hv2 : fV 2 ∈ g := mem_v2_of_not_center_and_not_twoCenter hG isConnected_graphL13
    not_isCenter_graphL13 hfU' hfV hdisj' hgG hneV h3
    (by rw [twoCenters_graphL13_eq]; decide)
    (fun p hp ↦ by rw [centerPairs_graphL13_eq] at hp; simp at hp)
  have h3_notV : fU' 3 ∉ univ.image fV :=
    disjoint_left.mp hdisj' (mem_image_of_mem fU' (mem_univ 3))
  have hv2_only := v2_only_in_V hG.isLinear hfV hgG hv2 ⟨fU' 3, h3, h3_notV⟩
  have h3_v2 : fU' 3 ≠ fV 2 := fun h ↦ h3_notV (h ▸ mem_image_of_mem fV (mem_univ 2))
  obtain ⟨w, hw3, hwv2, hg_eq0⟩ := exists_third_of_two_mem_edge hgG h3_v2 h3 hv2
  have hg_eq : g = {fU' 3, fV 2, w} := hg_eq0.trans (triple_perm_021 (fU' 3) w (fV 2)).symm
  have hwV : w ∉ univ.image fV := fun hw ↦ hwv2 (hv2_only w hw (hg_eq ▸ by simp))
  by_cases hwU : w ∈ univ.image fU'
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hwU
    have hw_mem : fU' i ∈ g := hg_eq ▸ by simp
    have h012_g : fU' 0 ∈ g ∨ fU' 1 ∈ g ∨ fU' 2 ∈ g := by
      fin_cases i <;> first | exact Or.inl hw_mem | exact Or.inr (Or.inl hw_mem) |
        exact Or.inr (Or.inr hw_mem) | exact absurd rfl hw3 | exact absurd hw_mem h4 |
        exact absurd hw_mem h5 | exact absurd hw_mem h6 | exact absurd hw_mem h7 |
        exact absurd hw_mem h8
    have lift_mem : ∀ {x : V}, x ∈ g → x ∈ ({fU 0, fU 1, fU 2} : Finset V) →
        fU 0 ∈ g ∨ fU 1 ∈ g ∨ fU 2 ∈ g := fun hx hm ↦ by
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    refine ⟨hv2, ?_⟩
    rcases h012_g with hm | hm | hm
    · exact lift_mem hm h0m
    · exact lift_mem hm h1m
    · exact lift_mem hm h2m
  · exact absurd (not_p5_of_seq hG hfU'_inj (hbaseL13 hfU') hfV hdisj' w w [(.u 3, .v 2, .w1)]
      [.u 8, .u 7, .u 2, .u 1, .u 0, .u 4, .u 3, .w1, .v 2, .v 1, .v 0] (by decide)
      (forall_mem_one (by simpa [evalTriple, evalTok, ← hg_eq] using hgG))
      (fun _ ↦ ⟨hwU, hwV⟩) (by simp) (fun _ h ↦ by simp at h)) False.elim

private lemma card_incEdgesAt_S_l13_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 9 → V} (hfU : graphL13.IsEmbed G fU)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint (univ.image fU) (univ.image fV)) :
    #(incEdgesAt G (S_l13 fU) 1) ≤ 3 := by
  let E₁ := incEdgesAt G (S_l13 fU) 1
  have hcov : E₁ ⊆ E₁.filter (fU 0 ∈ ·) ∪ (E₁.filter (fU 1 ∈ ·) ∪ E₁.filter (fU 2 ∈ ·)) :=
    fun g hg ↦ by
      rcases (mem_E1_S_l13_spec hG hfU hfV hdisj hg).2 with h0 | h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hg, h0⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hg, h1⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hg, h2⟩))
  have hle := card_filter_mem_le_one_of_v2 hG.isLinear hdisj
    (fun _ hg ↦ (mem_incEdgesAt_iff.mp hg).1)
    (fun _ hg ↦ (mem_E1_S_l13_spec hG hfU hfV hdisj hg).1)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hle 0) ((card_union_le _ _).trans (Nat.add_le_add (hle 1) (hle 2)))))

/-- An extremal candidate `G` contains no vertex-disjoint copies of `L_{13}` (`graphL13`) and
`P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_graphL13_and_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 9 → V}
    (hfU : graphL13.IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := fun hdisj ↦ by
  have hdense := hG.mul_card_le_incEdgesSet (S_l13 fU)
  rw [card_S_l13 (isEmbed_iff.mp hfU).1] at hdense
  have hpart := card_incEdgesSet_eq_add G (S_l13 fU)
  have h3 := incEdgesAt_S_l13_three_empty hG hfU hfV hdisj
  have h2 := card_incEdgesAt_S_l13_two_le hG hfU hfV hdisj
  have h1 := card_incEdgesAt_S_l13_one_le hG hfU hfV hdisj
  rw [h3, card_empty] at hpart
  omega

/-- Induced-subhypergraph avoidance for `L_{13}` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `graphL13` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_graphL13_and_p2_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ (graphL13.Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL13 hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_graphL13_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end CaseL13

/-! ### 4. Full Component Characterization of Lemma 3.9 -/

section Lemma39

private lemma embeds_induce_of_embeds_restrict {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {S : Finset V}
    (h : F.Embeds (G.restrict S)) : F.Embeds (G.induce S) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  have hsub : (G.restrict S).IsEmbed (G.induce S) Subtype.val := by
    refine isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun e he ↦ ?_⟩
    rw [mem_induce_edges_iff]
    refine ⟨?_, fun v hv ↦ by rcases mem_image.mp hv with ⟨q, _, rfl⟩; exact q.2⟩
    simpa [Finset.map_eq_image] using mem_edges_restrict_iff.mp he
  exact (hsub.comp hf).embeds

/-- In an extremal candidate `G`, if `U_set` and `V_set` are disjoint vertex subsets such that
`G.restrict U_set` is connected and embeds `P_3` (`loosePath 3 3`) while `G.restrict V_set`
embeds `P_2` (`loosePath 3 2`), then `G.restrict U_set` is isomorphic to `loosePath 3 3`. -/
theorem IsExtremalCandidate.isIso_loosePath_three_of_disjoint_isConnected
    {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hP3 : (loosePath 3 3).Embeds (G.restrict U_set))
    (hP2 : (loosePath 3 2).Embeds (G.restrict V_set)) :
    (G.restrict U_set).IsIso (loosePath 3 3) := by
  have hV_ind : (loosePath 3 2).Embeds (G.induce V_set) := embeds_induce_of_embeds_restrict hP2
  refine isIso_loosePath_three_of_embeds_of_no_extensions hconnU (hG.isLinear.restrict U_set) hP3
    (fun h ↦ hG.not_embeds_p4_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_c4_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_graphL14_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_graphL11_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_graphL12_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_graphL8_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)
    (fun h ↦ hG.not_embeds_graphL13_and_p2_of_disjoint hdisj
      ⟨embeds_induce_of_embeds_restrict h, hV_ind⟩)

/-- After deleting the vertices of an embedded copy of `P_2` (`loosePath 3 2`) in an extremal
candidate `G`, any connected component containing `P_3` (`loosePath 3 3`) is isomorphic to
`loosePath 3 3`. -/
theorem IsExtremalCandidate.isIso_loosePath_three_of_mem_components_compl
    {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {C : Finset ↥((Finset.univ.image fV)ᶜ : Finset V)}
    (hC : C ∈ (G.restrict ((Finset.univ.image fV)ᶜ : Finset V)).components)
    (hP3 : (loosePath 3 3).Embeds
      ((G.restrict ((Finset.univ.image fV)ᶜ : Finset V)).restrict C)) :
    ((G.restrict ((Finset.univ.image fV)ᶜ : Finset V)).restrict C).IsIso (loosePath 3 3) := by
  classical
  let V_set : Finset V := Finset.univ.image fV
  let C' : Finset V := C.map (Function.Embedding.subtype _)
  obtain ⟨_, hC'S, hconnC', _⟩ := restrict_component_isConnected hC
  have hdisj : Disjoint C' V_set := disjoint_left.mpr fun x hx hxV ↦
    (mem_compl.mp (hC'S hx)) hxV
  have hmemC : ∀ {x : V} (hx : x ∈ C'), (⟨x, hC'S hx⟩ : ↥(V_setᶜ : Finset V)) ∈ C :=
    fun {x} hx ↦ by
      rcases mem_map.mp hx with ⟨q, hq, hqx⟩
      exact (Subtype.ext hqx : q = ⟨x, hC'S hx⟩) ▸ hq
  let φ : ↥C' ≃ ↥C :=
    { toFun := fun x ↦ ⟨⟨x.1, hC'S x.2⟩, hmemC x.2⟩
      invFun := fun q ↦ ⟨q.1.1, mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hiso : (G.restrict C').Iso ((G.restrict (V_setᶜ : Finset V)).restrict C) :=
    ⟨φ, fun e _ ↦ by
      rw [mem_edges_restrict_iff, mem_edges_restrict_iff, mem_edges_restrict_iff]
      have hmap : ((e.map φ.toEmbedding).map (Function.Embedding.subtype _)).map
          (Function.Embedding.subtype _) = e.map (Function.Embedding.subtype _) := by
        ext v; simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨a, ⟨b, ⟨c, hce, hbc⟩, hab⟩, hbv⟩
          exact ⟨c, hce, by rw [← hbv, ← hab, ← hbc]; rfl⟩
        · rintro ⟨c, hce, hcv⟩
          exact ⟨⟨c.1, hC'S c.2⟩, ⟨φ c, ⟨c, hce, rfl⟩, rfl⟩, hcv⟩
      rw [hmap]⟩
  have hP3' : (loosePath 3 3).Embeds (G.restrict C') := by
    rcases embeds_iff.mp hP3 with ⟨fP, hfP⟩
    exact (hiso.symm.isInducedEmbed.isEmbed.comp hfP).embeds
  have hP2 : (loosePath 3 2).Embeds (G.restrict V_set) := by
    let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
    refine embeds_iff.mpr ⟨φV, isEmbed_iff.mpr ⟨φV.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    simpa [Finset.map_eq_image] using
      mapEquiv_edges_subset_restrict hfV (map_mem_mapEquiv_edges_iff.mpr he)
  exact (isIso_iff.mpr ⟨hiso.symm⟩).trans
    (hG.isIso_loosePath_three_of_disjoint_isConnected hdisj hconnC' hP3' hP2)

end Lemma39

end Papers.arxiv_2601_19068

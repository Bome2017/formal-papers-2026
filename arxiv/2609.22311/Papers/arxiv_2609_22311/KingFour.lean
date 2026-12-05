module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22311.Defs

import PaperLib.Combinatorics.WordRepresentable.Uniformization
import Papers.arxiv_2609_22311.KingBasic

/-!
# 3-Representability of `King_{4,n}` and `King_{3,n}`

This module formalizes Section 2.1 (`chessboard_graphs_final.tex:528-645`) of Kitaev and Pyatkin,
*On the representation number of chessboard graphs* (`arXiv:2609.22311`), proving Theorem 4
(`\label{King4}`) and its corollaries for `King_{4,n}`, `King_{n,4}`, `King_{3,n}`, and
`King_{n,3}` under standard Lean axioms:

- `king4_thm`: for every `n ≥ 1`, `kingGraph (rectBoard 4 n)` admits a 3-uniform representing word
  `Y_n` containing the prescribed odd/even boundary factors in column `n`.
- `isKWordRepresentable_three_kingGraph_four_n`: `kingGraph (rectBoard 4 n)` is 3-representable
  for all `n ≥ 1`.
- `isKWordRepresentable_three_kingGraph_three_n`: `kingGraph (rectBoard 3 n)` is 3-representable
  for all `n ≥ 1` via induced subboard embedding into `kingGraph (rectBoard 4 n)`.
- `repNumENat_kingGraph_four_n`, `repNumENat_kingGraph_n_four`, `repNumENat_kingGraph_three_n`,
  `repNumENat_kingGraph_n_three`: exact representation number `3` for all `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Cells, column embeddings, and occurrence-index helpers -/

private def cell (n i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 4 := by omega)
    (hj : 1 ≤ j ∧ j ≤ n := by omega) : rectBoard 4 n :=
  ⟨((i : ℤ), (j : ℤ)), by rw [mem_rectBoard_iff]; omega⟩

private lemma cell_fst (n i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 4) (hj : 1 ≤ j ∧ j ≤ n) :
    (cell n i j hi hj : ℤ × ℤ).1 = i :=
  rfl

private lemma cell_snd (n i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 4) (hj : 1 ≤ j ∧ j ≤ n) :
    (cell n i j hi hj : ℤ × ℤ).2 = j :=
  rfl

private lemma cell_inj {n i₁ j₁ i₂ j₂ : ℕ}
    {hi₁ : 1 ≤ i₁ ∧ i₁ ≤ 4} {hj₁ : 1 ≤ j₁ ∧ j₁ ≤ n}
    {hi₂ : 1 ≤ i₂ ∧ i₂ ≤ 4} {hj₂ : 1 ≤ j₂ ∧ j₂ ≤ n}
    (h : cell n i₁ j₁ hi₁ hj₁ = cell n i₂ j₂ hi₂ hj₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := congrArg (fun z : rectBoard 4 n ↦ z.1.1) h
  have h2 := congrArg (fun z : rectBoard 4 n ↦ z.1.2) h
  simp only [cell] at h1 h2
  omega

private abbrev emb (n : ℕ) : rectBoard 4 n ↪ rectBoard 4 (n + 1) :=
  rectBoardInclusion (le_refl 4) (Nat.le_succ n)

private lemma emb_cell (n i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 4) (hj : 1 ≤ j ∧ j ≤ n) :
    emb n (cell n i j hi hj) = cell (n + 1) i j hi (by omega) :=
  Subtype.ext (rectBoardInclusion_apply (le_refl 4) (Nat.le_succ n) (cell n i j hi hj))

private def colEmb (n j : ℕ) (hj : 1 ≤ j ∧ j ≤ n) : Fin 4 ↪ rectBoard 4 n where
  toFun i := cell n (i.1 + 1) j (by omega) hj
  inj' i₁ i₂ h := by
    have := (cell_inj h).1
    ext; omega

private lemma colEmb_apply (n j : ℕ) (hj : 1 ≤ j ∧ j ≤ n) (i : Fin 4) :
    colEmb n j hj i = cell n (i.1 + 1) j (by omega) hj :=
  rfl

private def twoColEmb (n : ℕ) (hn : 1 ≤ n) : Fin 8 ↪ rectBoard 4 (n + 1) where
  toFun i :=
    if h : i.1 < 4 then cell (n + 1) (i.1 + 1) n (by omega) (by omega)
    else cell (n + 1) (i.1 - 3) (n + 1) (by omega) (by omega)
  inj' i₁ i₂ h := by
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · have := (cell_inj h).1; ext; omega
    · have := (cell_inj h).2; omega
    · have := (cell_inj h).2; omega
    · have := (cell_inj h).1; ext; omega

private lemma twoColEmb_castAdd (n : ℕ) (hn : 1 ≤ n) (a : Fin 4) :
    twoColEmb n hn (a.castAdd 4) = cell (n + 1) (a.1 + 1) n (by omega) (by omega) := by
  change (if h : (a.castAdd 4).1 < 4 then _ else _) = _
  simp

private lemma twoColEmb_natAdd (n : ℕ) (hn : 1 ≤ n) (b : Fin 4) :
    twoColEmb n hn (b.natAdd 4) = cell (n + 1) (b.1 + 1) (n + 1) (by omega) (by omega) := by
  change (if h : (b.natAdd 4).1 < 4 then _ else _) = _
  split_ifs with h
  · simp at h
  · ext <;> simp [cell]

private lemma pairwise_lt_eq_of_mem_iff {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases L₂ with
    | nil =>
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have h1 := h₂.1 a ha'
            have h2 := h₁.1 b hb'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor <;> intro hx
      · have hne : x ≠ a := ne_of_gt (h₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · have hne : x ≠ a := ne_of_gt (h₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

private lemma count_decEq_eq_count {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V]
    (a : V) (l : List V) :
    @List.count V instBEqOfDecidableEq a l = l.count a := by
  simp only [List.count_eq_countP]
  exact List.countP_congr fun x _ ↦ by simp

private lemma occPositions_getElem?_eq_length {V : Type*} [DecidableEq V]
    (pre post : List V) (a : V) :
    (occPositions (pre ++ a :: post) a)[pre.count a]? = some pre.length := by
  let w := pre ++ a :: post
  have h_occ_eq : occPositions w a =
      occPositions pre a ++ pre.length ::
        (occPositions post a).map (fun j ↦ pre.length + 1 + j) := by
    have hpw1 : (occPositions w a).Pairwise (· < ·) := pairwise_lt_occPositions w a
    have hpw2 : (occPositions pre a ++ pre.length ::
        (occPositions post a).map (fun j ↦ pre.length + 1 + j)).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨pairwise_lt_occPositions pre a, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, List.Pairwise.map (fun j ↦ pre.length + 1 + j)
          (fun x y h ↦ by omega) (pairwise_lt_occPositions post a)⟩
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨j, _, rfl⟩
        omega
      · intro x hx y hy
        have hx_lt := (mem_occPositions_iff.mp hx).1
        simp only [List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | ⟨j, _, rfl⟩ <;> omega
    apply pairwise_lt_eq_of_mem_iff hpw1 hpw2
    intro i
    rw [mem_occPositions_iff, List.mem_append, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨hi, hget⟩
      by_cases h1 : i < pre.length
      · left
        rw [mem_occPositions_iff]
        exact ⟨h1, by simpa only [w, List.getElem_append_left h1] using hget⟩
      · by_cases h2 : i = pre.length
        · right; left; exact h2
        · right; right
          refine ⟨i - (pre.length + 1), ?_, by omega⟩
          rw [mem_occPositions_iff]
          have h3 : i - (pre.length + 1) < post.length := by
            simp only [w, List.length_append, List.length_cons] at hi
            omega
          refine ⟨h3, ?_⟩
          have hget2 : w[i]'hi = post[i - (pre.length + 1)]'h3 := by
            simp only [w, List.getElem_append_right (by omega : pre.length ≤ i),
              List.getElem_cons]
            split_ifs with hzero
            · omega
            · congr 1
          exact hget2.symm.trans hget
    · rintro (hx | rfl | ⟨j, hj, rfl⟩)
      · obtain ⟨hi, hget⟩ := mem_occPositions_iff.mp hx
        refine ⟨by simp [w]; omega, ?_⟩
        simpa only [w, List.getElem_append_left hi] using hget
      · refine ⟨by simp [w], ?_⟩
        simp [w]
      · obtain ⟨hj_lt, hget⟩ := mem_occPositions_iff.mp hj
        refine ⟨by simp [w]; omega, ?_⟩
        simp only [w, List.getElem_append_right (by omega : pre.length ≤ pre.length + 1 + j)]
        have hsub : pre.length + 1 + j - pre.length = j + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
        exact hget
  rw [h_occ_eq, List.getElem?_append_right (by rw [length_occPositions])]
  simp [length_occPositions]

private lemma not_alternatesIn_of_eq_append_cons_append_cons {α : Type*}
    {w pre mid post : List α} {u v : α} (huv : u ≠ v)
    (hw : w = pre ++ v :: mid ++ v :: post) (hmid : u ∉ mid) :
    ¬ w.AlternatesIn u v := by
  classical
  rw [List.alternatesIn_iff_filter]
  rintro ⟨_, hch⟩
  subst hw
  have hall_v : ∀ z ∈ mid.filter (fun x ↦ decide (x = u ∨ x = v)), z = v := by
    intro z hz
    simp only [List.mem_filter, decide_eq_true_eq] at hz
    rcases hz.2 with rfl | rfl
    · exact absurd hz.1 hmid
    · rfl
  have hfilt : (pre ++ v :: mid ++ v :: post).filter (fun x ↦ decide (x = u ∨ x = v)) =
      pre.filter (fun x ↦ decide (x = u ∨ x = v)) ++
        (v :: (mid.filter (fun x ↦ decide (x = u ∨ x = v)) ++ [v])) ++
        post.filter (fun x ↦ decide (x = u ∨ x = v)) := by
    simp [List.filter_append, huv.symm, List.append_assoc]
  rw [hfilt] at hch
  have hch_mid : (v :: (mid.filter (fun x ↦ decide (x = u ∨ x = v)) ++ [v])).IsChain (· ≠ ·) :=
    ((List.isChain_append.mp hch).1 |> List.isChain_append.mp).2.1
  cases hM : mid.filter (fun x ↦ decide (x = u ∨ x = v)) with
  | nil =>
    rw [hM] at hch_mid
    simp at hch_mid
  | cons a as =>
    rw [hM] at hch_mid hall_v
    have hav : a = v := hall_v a List.mem_cons_self
    simp [hav] at hch_mid

/-! ### Finite base words for single columns and adjacent column pairs -/

private def odFin : List (Fin 4) := [0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3]
private def evFin : List (Fin 4) := [1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3, 0]

private def twoColAfterOddFin : List (Fin 8) :=
  [0, 1, 5, 4, 6, 0, 2, 1, 5, 4, 0, 3, 7, 6, 2, 1, 3, 5, 7, 6, 2, 3, 7, 4]

private def twoColAfterEvenFin : List (Fin 8) :=
  [4, 5, 1, 0, 2, 4, 6, 5, 1, 0, 4, 7, 3, 2, 6, 5, 7, 1, 3, 2, 6, 7, 3, 0]

private lemma odFin_alternatesIn_iff (a b : Fin 4) (hab : a ≠ b) :
    odFin.AlternatesIn a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  revert a b; decide

private lemma evFin_alternatesIn_iff (a b : Fin 4) (hab : a ≠ b) :
    evFin.AlternatesIn a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  revert a b; decide

private lemma twoColAfterOddFin_alternatesIn_iff (a b : Fin 4) :
    twoColAfterOddFin.AlternatesIn (a.castAdd 4) (b.natAdd 4) ↔
      a.1 = b.1 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  revert a b; decide

private lemma twoColAfterEvenFin_alternatesIn_iff (a b : Fin 4) :
    twoColAfterEvenFin.AlternatesIn (a.castAdd 4) (b.natAdd 4) ↔
      a.1 = b.1 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  revert a b; decide

/-! ### Recursive 7-factor decomposition of `Y_n` -/

private structure King4State (n : ℕ) where
  p₀ : List (rectBoard 4 n)
  f₁ : List (rectBoard 4 n)
  p₁ : List (rectBoard 4 n)
  f₂ : List (rectBoard 4 n)
  p₂ : List (rectBoard 4 n)
  f₃ : List (rectBoard 4 n)
  p₃ : List (rectBoard 4 n)

private def King4State.word {n : ℕ} (s : King4State n) : List (rectBoard 4 n) :=
  s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃

private def isCol {n : ℕ} (j : ℕ) (v : rectBoard 4 n) : Bool :=
  decide (v.1.2 = (j : ℤ))

private structure ValidState (n : ℕ) (s : King4State n) (hn : 1 ≤ n := by omega) : Prop where
  uniform : s.word.IsKUniform 3
  rep : (kingGraph (rectBoard 4 n)).WordRepresents s.word
  odd_spec : Odd n →
    s.f₁ = [cell n 1 n, cell n 3 n, cell n 2 n] ∧
    s.f₂ = [cell n 3 n, cell n 2 n, cell n 4 n] ∧
    s.f₃ = [cell n 4 n] ∧
    s.p₀.filter (isCol n) = [cell n 1 n, cell n 2 n] ∧
    s.p₁.filter (isCol n) = [cell n 1 n, cell n 4 n] ∧
    s.p₂.filter (isCol n) = [cell n 3 n] ∧
    s.p₃.filter (isCol n) = []
  even_spec : Even n →
    s.f₁ = [cell n 2 n, cell n 1 n, cell n 3 n] ∧
    s.f₂ = [cell n 4 n] ∧
    s.f₃ = [cell n 2 n, cell n 4 n, cell n 3 n] ∧
    s.p₀.filter (isCol n) = [] ∧
    s.p₁.filter (isCol n) = [cell n 2 n, cell n 1 n] ∧
    s.p₂.filter (isCol n) = [cell n 3 n] ∧
    s.p₃.filter (isCol n) = [cell n 4 n, cell n 1 n]

private def baseState : King4State 1 where
  p₀ := [cell 1 1 1, cell 1 2 1]
  f₁ := [cell 1 1 1, cell 1 3 1, cell 1 2 1]
  p₁ := [cell 1 1 1, cell 1 4 1]
  f₂ := [cell 1 3 1, cell 1 2 1, cell 1 4 1]
  p₂ := [cell 1 3 1]
  f₃ := [cell 1 4 1]
  p₃ := []

private lemma baseState_word_eq :
    baseState.word = odFin.map (colEmb 1 1 (by omega)) := by
  rfl

private lemma baseState_valid : ValidState 1 baseState where
  uniform := by
    rw [List.isKUniform_iff_count, baseState_word_eq]
    intro v
    rw [count_decEq_eq_count]
    have hv := mem_rectBoard_iff.mp v.2
    have hv_eq : v = colEmb 1 1 (by omega) ⟨(v.1.1 - 1).toNat, by omega⟩ := by
      ext <;> simp [colEmb, cell] <;> omega
    rw [hv_eq, List.count_map_of_injective _ _ (colEmb 1 1 (by omega)).injective]
    generalize (⟨(v.1.1 - 1).toNat, by omega⟩ : Fin 4) = i
    revert i; decide
  rep := by
    rw [SimpleGraph.wordRepresents_iff, baseState_word_eq]
    refine ⟨?_, ?_⟩
    · intro v
      have hv := mem_rectBoard_iff.mp v.2
      have hv_eq : v = colEmb 1 1 (by omega) ⟨(v.1.1 - 1).toNat, by omega⟩ := by
        ext <;> simp [colEmb, cell] <;> omega
      rw [hv_eq]
      refine List.mem_map_of_mem ?_
      generalize (⟨(v.1.1 - 1).toNat, by omega⟩ : Fin 4) = i
      revert i; decide
    · intro a b hab
      have ha := mem_rectBoard_iff.mp a.2
      have hb := mem_rectBoard_iff.mp b.2
      let ia : Fin 4 := ⟨(a.1.1 - 1).toNat, by omega⟩
      let ib : Fin 4 := ⟨(b.1.1 - 1).toNat, by omega⟩
      have ha_eq : a = colEmb 1 1 (by omega) ia := by
        ext <;> simp [ia, colEmb, cell] <;> omega
      have hb_eq : b = colEmb 1 1 (by omega) ib := by
        ext <;> simp [ib, colEmb, cell] <;> omega
      rw [ha_eq, hb_eq,
        List.alternatesIn_map_iff_of_injective (colEmb 1 1 (by omega)).injective]
      have hiab : ia ≠ ib := by
        intro h; apply hab; rw [ha_eq, hb_eq, h]
      have hiab_val : ia.1 ≠ ib.1 := Fin.val_ne_of_ne hiab
      rw [odFin_alternatesIn_iff ia ib hiab, kingGraph_adj, kingAdj_def, abs_le, abs_le]
      simp only [colEmb_apply, cell, ne_eq, Prod.mk.injEq]
      omega
  odd_spec _ := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> simp [baseState, isCol, cell]
  even_spec he := by
    exact absurd he (by decide)

private def stepFromOdd (n : ℕ) (hn : 1 ≤ n) (s : King4State n) : King4State (n + 1) :=
  let m := n + 1
  { p₀ := s.p₀.map (emb n)
    f₁ := [cell m 2 m, cell m 1 m, cell m 3 m]
    p₁ := s.f₁.map (emb n) ++ [cell m 2 m, cell m 1 m] ++ s.p₁.map (emb n)
    f₂ := [cell m 4 m]
    p₂ := [cell m 3 m] ++ s.f₂.map (emb n)
    f₃ := [cell m 2 m, cell m 4 m, cell m 3 m]
    p₃ := s.p₂.map (emb n) ++ s.f₃.map (emb n) ++ [cell m 4 m, cell m 1 m] ++ s.p₃.map (emb n) }

private def stepFromEven (n : ℕ) (hn : 1 ≤ n) (s : King4State n) : King4State (n + 1) :=
  let m := n + 1
  { p₀ := s.p₀.map (emb n) ++ [cell m 1 m, cell m 2 m] ++ s.f₁.map (emb n)
    f₁ := [cell m 1 m, cell m 3 m, cell m 2 m]
    p₁ := s.p₁.map (emb n) ++ [cell m 1 m, cell m 4 m] ++ s.f₂.map (emb n) ++ s.p₂.map (emb n)
    f₂ := [cell m 3 m, cell m 2 m, cell m 4 m]
    p₂ := s.f₃.map (emb n) ++ [cell m 3 m]
    f₃ := [cell m 4 m]
    p₃ := s.p₃.map (emb n) }

private lemma filter_map_emb_isCol_succ {n : ℕ} (L : List (rectBoard 4 n)) :
    (L.map (emb n)).filter (isCol (n + 1)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro z hz
  rw [List.mem_map] at hz
  rcases hz with ⟨u, _, rfl⟩
  have hu := mem_rectBoard_iff.mp u.2
  simp only [isCol, rectBoardInclusion_apply, decide_eq_true_eq]
  omega

private lemma filter_map_emb_isCol_self {n : ℕ} (L : List (rectBoard 4 n)) :
    (L.map (emb n)).filter (isCol n) = (L.filter (isCol n)).map (emb n) := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, List.filter_cons, isCol, rectBoardInclusion_apply]
    split_ifs <;> simp_all

private lemma filter_map_emb_le_self {n : ℕ} (L : List (rectBoard 4 n)) :
    (L.map (emb n)).filter (fun z ↦ decide (z.1.2 ≤ (n : ℤ))) = L.map (emb n) := by
  rw [List.filter_eq_self]
  intro z hz
  rw [List.mem_map] at hz
  rcases hz with ⟨u, _, rfl⟩
  have hu := mem_rectBoard_iff.mp u.2
  simp only [rectBoardInclusion_apply, decide_eq_true_eq]
  omega

private lemma stepFromOdd_filter_le (n : ℕ) (hn : 1 ≤ n) (s : King4State n) :
    (stepFromOdd n hn s).word.filter (fun z ↦ decide (z.1.2 ≤ (n : ℤ))) = s.word.map (emb n) := by
  simp only [King4State.word, stepFromOdd, List.filter_append, filter_map_emb_le_self,
    List.filter_cons, List.filter_nil, cell,
    decide_eq_false (by omega : ¬ ((n + 1 : ℕ) : ℤ) ≤ n),
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_append, List.append_assoc]

private lemma stepFromEven_filter_le (n : ℕ) (hn : 1 ≤ n) (s : King4State n) :
    (stepFromEven n hn s).word.filter (fun z ↦ decide (z.1.2 ≤ (n : ℤ))) = s.word.map (emb n) := by
  simp only [King4State.word, stepFromEven, List.filter_append, filter_map_emb_le_self,
    List.filter_cons, List.filter_nil, cell,
    decide_eq_false (by omega : ¬ ((n + 1 : ℕ) : ℤ) ≤ n),
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_append, List.append_assoc]

private lemma stepFromOdd_filter_col_succ (n : ℕ) (hn : 1 ≤ n) (s : King4State n) :
    (stepFromOdd n hn s).word.filter (isCol (n + 1)) =
      evFin.map (colEmb (n + 1) (n + 1) (by omega)) := by
  simp only [King4State.word, stepFromOdd, List.filter_append, filter_map_emb_isCol_succ,
    List.filter_cons, List.filter_nil, isCol, cell, decide_true, ↓reduceIte,
    List.append_nil, List.nil_append, evFin, colEmb, List.map_cons, List.map_nil]
  rfl

private lemma stepFromEven_filter_col_succ (n : ℕ) (hn : 1 ≤ n) (s : King4State n) :
    (stepFromEven n hn s).word.filter (isCol (n + 1)) =
      odFin.map (colEmb (n + 1) (n + 1) (by omega)) := by
  simp only [King4State.word, stepFromEven, List.filter_append, filter_map_emb_isCol_succ,
    List.filter_cons, List.filter_nil, isCol, cell, decide_true, ↓reduceIte,
    List.append_nil, List.nil_append, odFin, colEmb, List.map_cons, List.map_nil]
  rfl

private lemma stepFromOdd_filter_twoCol (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (hodd : Odd n) :
    (stepFromOdd n hn s).word.filter (fun z ↦ decide (z.1.2 = (n : ℤ) ∨
      z.1.2 = ((n + 1 : ℕ) : ℤ))) =
      twoColAfterOddFin.map (twoColEmb n hn) := by
  obtain ⟨hf1, hf2, hf3, hp0, hp1, hp2, hp3⟩ := hs.odd_spec hodd
  have hmap_f1 : s.f₁.map (emb n) =
      [cell (n + 1) 1 n (by omega) (by omega), cell (n + 1) 3 n (by omega) (by omega),
       cell (n + 1) 2 n (by omega) (by omega)] := by
    rw [hf1]; simp [emb_cell]
  have hmap_f2 : s.f₂.map (emb n) =
      [cell (n + 1) 3 n (by omega) (by omega), cell (n + 1) 2 n (by omega) (by omega),
       cell (n + 1) 4 n (by omega) (by omega)] := by
    rw [hf2]; simp [emb_cell]
  have hmap_f3 : s.f₃.map (emb n) = [cell (n + 1) 4 n (by omega) (by omega)] := by
    rw [hf3]; simp [emb_cell]
  have hfilt_emb : ∀ L : List (rectBoard 4 n),
      (L.map (emb n)).filter (fun z ↦ decide (z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ))) =
        (L.filter (isCol n)).map (emb n) := by
    intro L
    induction L with
    | nil => rfl
    | cons u us ih =>
      have hu := mem_rectBoard_iff.mp u.2
      simp only [List.map_cons, List.filter_cons, isCol, rectBoardInclusion_apply]
      rw [ih]
      by_cases h : u.1.2 = (n : ℤ)
      · simp [h]
      · have hne : u.1.2 ≠ (n : ℤ) + 1 := by omega
        simp [h, hne]
  simp only [King4State.word, stepFromOdd, List.filter_append, hfilt_emb, hp0, hp1, hp2, hp3,
    hmap_f1, hmap_f2, hmap_f3, List.map_cons, List.map_nil, emb_cell]
  simp only [List.filter_cons, List.filter_nil, cell, or_true, true_or, decide_true, ↓reduceIte,
    List.append_nil, List.nil_append, List.cons_append]
  rfl

private lemma stepFromEven_filter_twoCol (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (heven : Even n) :
    (stepFromEven n hn s).word.filter (fun z ↦ decide (z.1.2 = (n : ℤ) ∨
      z.1.2 = ((n + 1 : ℕ) : ℤ))) =
      twoColAfterEvenFin.map (twoColEmb n hn) := by
  obtain ⟨hf1, hf2, hf3, hp0, hp1, hp2, hp3⟩ := hs.even_spec heven
  have hmap_f1 : s.f₁.map (emb n) =
      [cell (n + 1) 2 n (by omega) (by omega), cell (n + 1) 1 n (by omega) (by omega),
       cell (n + 1) 3 n (by omega) (by omega)] := by
    rw [hf1]; simp [emb_cell]
  have hmap_f2 : s.f₂.map (emb n) = [cell (n + 1) 4 n (by omega) (by omega)] := by
    rw [hf2]; simp [emb_cell]
  have hmap_f3 : s.f₃.map (emb n) =
      [cell (n + 1) 2 n (by omega) (by omega), cell (n + 1) 4 n (by omega) (by omega),
       cell (n + 1) 3 n (by omega) (by omega)] := by
    rw [hf3]; simp [emb_cell]
  have hfilt_emb : ∀ L : List (rectBoard 4 n),
      (L.map (emb n)).filter (fun z ↦ decide (z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ))) =
        (L.filter (isCol n)).map (emb n) := by
    intro L
    induction L with
    | nil => rfl
    | cons u us ih =>
      have hu := mem_rectBoard_iff.mp u.2
      simp only [List.map_cons, List.filter_cons, isCol, rectBoardInclusion_apply]
      rw [ih]
      by_cases h : u.1.2 = (n : ℤ)
      · simp [h]
      · have hne : u.1.2 ≠ (n : ℤ) + 1 := by omega
        simp [h, hne]
  simp only [King4State.word, stepFromEven, List.filter_append, hfilt_emb, hp0, hp1, hp2, hp3,
    hmap_f1, hmap_f2, hmap_f3, List.map_cons, List.map_nil, emb_cell]
  simp only [List.filter_cons, List.filter_nil, cell, or_true, true_or, decide_true, ↓reduceIte,
    List.nil_append, List.cons_append]
  rfl

private lemma stepFromOdd_not_alternatesIn_earlier (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (hodd : Odd n) {u v : rectBoard 4 (n + 1)}
    (hu : u.1.2 < (n : ℤ)) (hv : v.1.2 = ((n + 1 : ℕ) : ℤ)) :
    ¬ (stepFromOdd n hn s).word.AlternatesIn u v := by
  obtain ⟨hf1, hf2, _, _, _, _, _⟩ := hs.odd_spec hodd
  have huv : u ≠ v := by intro h; rw [h] at hu; omega
  have hv_mem := mem_rectBoard_iff.mp v.2
  have hmid_mem : ∀ {L : List (rectBoard 4 (n + 1))},
      (∀ z ∈ L, z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ)) → u ∉ L := by
    intro L hL hmem
    have := hL u hmem
    omega
  have hv_cases : v = cell (n + 1) 1 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 2 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 3 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 4 (n + 1) (by omega) (by omega) := by
    have h1 : v.1.1 = 1 ∨ v.1.1 = 2 ∨ v.1.1 = 3 ∨ v.1.1 = 4 := by omega
    rcases h1 with h1 | h1 | h1 | h1
    · left; ext <;> simp [cell, h1, hv]
    · right; left; ext <;> simp [cell, h1, hv]
    · right; right; left; ext <;> simp [cell, h1, hv]
    · right; right; right; ext <;> simp [cell, h1, hv]
  rcases hv_cases with h | h | h | h
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := s.p₀.map (emb n) ++ [cell (n + 1) 2 (n + 1) (by omega) (by omega)])
      (mid := [cell (n + 1) 3 (n + 1) (by omega) (by omega)] ++ s.f₁.map (emb n) ++
        [cell (n + 1) 2 (n + 1) (by omega) (by omega)])
      (post := s.p₁.map (emb n) ++ (stepFromOdd n hn s).f₂ ++ (stepFromOdd n hn s).p₂ ++
        (stepFromOdd n hn s).f₃ ++ (stepFromOdd n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromOdd, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf1]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := s.p₀.map (emb n))
      (mid := [cell (n + 1) 1 (n + 1) (by omega) (by omega),
        cell (n + 1) 3 (n + 1) (by omega) (by omega)] ++ s.f₁.map (emb n))
      (post := [cell (n + 1) 1 (n + 1) (by omega) (by omega)] ++ s.p₁.map (emb n) ++
        (stepFromOdd n hn s).f₂ ++ (stepFromOdd n hn s).p₂ ++
        (stepFromOdd n hn s).f₃ ++ (stepFromOdd n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromOdd, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf1]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := (stepFromOdd n hn s).p₀ ++ (stepFromOdd n hn s).f₁ ++ (stepFromOdd n hn s).p₁ ++
        [cell (n + 1) 4 (n + 1) (by omega) (by omega)])
      (mid := s.f₂.map (emb n) ++ [cell (n + 1) 2 (n + 1) (by omega) (by omega),
        cell (n + 1) 4 (n + 1) (by omega) (by omega)])
      (post := (stepFromOdd n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromOdd, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf2]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := (stepFromOdd n hn s).p₀ ++ (stepFromOdd n hn s).f₁ ++ (stepFromOdd n hn s).p₁)
      (mid := [cell (n + 1) 3 (n + 1) (by omega) (by omega)] ++ s.f₂.map (emb n) ++
        [cell (n + 1) 2 (n + 1) (by omega) (by omega)])
      (post := [cell (n + 1) 3 (n + 1) (by omega) (by omega)] ++ (stepFromOdd n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromOdd, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf2]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]

private lemma stepFromEven_not_alternatesIn_earlier (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (heven : Even n) {u v : rectBoard 4 (n + 1)}
    (hu : u.1.2 < (n : ℤ)) (hv : v.1.2 = ((n + 1 : ℕ) : ℤ)) :
    ¬ (stepFromEven n hn s).word.AlternatesIn u v := by
  obtain ⟨hf1, _, hf3, _, _, _, _⟩ := hs.even_spec heven
  have huv : u ≠ v := by intro h; rw [h] at hu; omega
  have hv_mem := mem_rectBoard_iff.mp v.2
  have hmid_mem : ∀ {L : List (rectBoard 4 (n + 1))},
      (∀ z ∈ L, z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ)) → u ∉ L := by
    intro L hL hmem
    have := hL u hmem
    omega
  have hv_cases : v = cell (n + 1) 1 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 2 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 3 (n + 1) (by omega) (by omega) ∨
      v = cell (n + 1) 4 (n + 1) (by omega) (by omega) := by
    have h1 : v.1.1 = 1 ∨ v.1.1 = 2 ∨ v.1.1 = 3 ∨ v.1.1 = 4 := by omega
    rcases h1 with h1 | h1 | h1 | h1
    · left; ext <;> simp [cell, h1, hv]
    · right; left; ext <;> simp [cell, h1, hv]
    · right; right; left; ext <;> simp [cell, h1, hv]
    · right; right; right; ext <;> simp [cell, h1, hv]
  rcases hv_cases with h | h | h | h
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := s.p₀.map (emb n))
      (mid := [cell (n + 1) 2 (n + 1) (by omega) (by omega)] ++ s.f₁.map (emb n))
      (post := [cell (n + 1) 3 (n + 1) (by omega) (by omega),
        cell (n + 1) 2 (n + 1) (by omega) (by omega)] ++
        (stepFromEven n hn s).p₁ ++ (stepFromEven n hn s).f₂ ++
        (stepFromEven n hn s).p₂ ++ (stepFromEven n hn s).f₃ ++
        (stepFromEven n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromEven, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf1]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := s.p₀.map (emb n) ++ [cell (n + 1) 1 (n + 1) (by omega) (by omega)])
      (mid := s.f₁.map (emb n) ++ [cell (n + 1) 1 (n + 1) (by omega) (by omega),
        cell (n + 1) 3 (n + 1) (by omega) (by omega)])
      (post := (stepFromEven n hn s).p₁ ++ (stepFromEven n hn s).f₂ ++
        (stepFromEven n hn s).p₂ ++ (stepFromEven n hn s).f₃ ++
        (stepFromEven n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromEven, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf1]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := (stepFromEven n hn s).p₀ ++ (stepFromEven n hn s).f₁ ++ (stepFromEven n hn s).p₁)
      (mid := [cell (n + 1) 2 (n + 1) (by omega) (by omega),
        cell (n + 1) 4 (n + 1) (by omega) (by omega)] ++ s.f₃.map (emb n))
      (post := (stepFromEven n hn s).f₃ ++ (stepFromEven n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromEven, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf3]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [cell]
  · rw [h] at huv ⊢
    refine not_alternatesIn_of_eq_append_cons_append_cons huv
      (pre := (stepFromEven n hn s).p₀ ++ (stepFromEven n hn s).f₁ ++ (stepFromEven n hn s).p₁ ++
        [cell (n + 1) 3 (n + 1) (by omega) (by omega),
         cell (n + 1) 2 (n + 1) (by omega) (by omega)])
      (mid := s.f₃.map (emb n) ++ [cell (n + 1) 3 (n + 1) (by omega) (by omega)])
      (post := (stepFromEven n hn s).p₃) ?_ ?_
    · simp [King4State.word, stepFromEven, List.append_assoc]
    · refine hmid_mem ?_
      rw [hf3]
      intro z hz
      simp only [List.map_cons, List.map_nil, emb_cell, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [cell]

private lemma validState_step_aux (n : ℕ) (hn : 1 ≤ n) (s : King4State n) (hs : ValidState n s)
    (w : List (rectBoard 4 (n + 1)))
    (hw_le : w.filter (fun z ↦ decide (z.1.2 ≤ (n : ℤ))) = s.word.map (emb n))
    (hw_succ : ∀ v : rectBoard 4 (n + 1), v.1.2 = ((n + 1 : ℕ) : ℤ) → w.count v = 3)
    (hw_col_succ : ∀ a b : rectBoard 4 (n + 1), a ≠ b →
      a.1.2 = ((n + 1 : ℕ) : ℤ) → b.1.2 = ((n + 1 : ℕ) : ℤ) →
      ((kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ w.AlternatesIn a b))
    (hw_adj_cols : ∀ a b : rectBoard 4 (n + 1),
      a.1.2 = (n : ℤ) → b.1.2 = ((n + 1 : ℕ) : ℤ) →
      ((kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ w.AlternatesIn a b))
    (hw_earlier : ∀ a b : rectBoard 4 (n + 1),
      a.1.2 < (n : ℤ) → b.1.2 = ((n + 1 : ℕ) : ℤ) →
      ¬ w.AlternatesIn a b) :
    w.IsKUniform 3 ∧ (kingGraph (rectBoard 4 (n + 1))).WordRepresents w := by
  have hunif : w.IsKUniform 3 := by
    rw [List.isKUniform_iff_count]
    intro v
    rw [count_decEq_eq_count]
    have hv := mem_rectBoard_iff.mp v.2
    by_cases hvn : v.1.2 ≤ (n : ℤ)
    · let u : rectBoard 4 n := ⟨v.1, by rw [mem_rectBoard_iff]; omega⟩
      have hvu : v = emb n u :=
        Subtype.ext (rectBoardInclusion_apply (le_refl 4) (Nat.le_succ n) u).symm
      have hcnt1 : w.count v = (w.filter (fun z ↦ decide (z.1.2 ≤ (n : ℤ)))).count v := by
        rw [List.count_filter]
        simp [hvn]
      rw [hcnt1, hw_le, hvu, List.count_map_of_injective _ _ (emb n).injective]
      have hu := List.isKUniform_iff_count.mp hs.uniform u
      rwa [count_decEq_eq_count] at hu
    · exact hw_succ v (by omega)
  refine ⟨hunif, ?_⟩
  rw [SimpleGraph.wordRepresents_iff]
  refine ⟨fun v ↦ hunif.mem (by decide) v, ?_⟩
  have hcol_pair : ∀ a b : rectBoard 4 (n + 1), a ≠ b →
      a.1.2 ≤ (n : ℤ) → b.1.2 = ((n + 1 : ℕ) : ℤ) →
      ((kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ w.AlternatesIn a b) := by
    intro a b _ ha hb
    by_cases han : a.1.2 = (n : ℤ)
    · exact hw_adj_cols a b han hb
    · have ha_lt : a.1.2 < (n : ℤ) := by omega
      constructor
      · intro hadj
        rw [kingGraph_adj, kingAdj_def, abs_le, abs_le] at hadj
        omega
      · intro halt
        exact absurd halt (hw_earlier a b ha_lt hb)
  intro a b hab
  have ha := mem_rectBoard_iff.mp a.2
  have hb := mem_rectBoard_iff.mp b.2
  by_cases han : a.1.2 ≤ (n : ℤ)
  · by_cases hbn : b.1.2 ≤ (n : ℤ)
    · let ua : rectBoard 4 n := ⟨a.1, by rw [mem_rectBoard_iff]; omega⟩
      let ub : rectBoard 4 n := ⟨b.1, by rw [mem_rectBoard_iff]; omega⟩
      have hua : a = emb n ua :=
        Subtype.ext (rectBoardInclusion_apply (le_refl 4) (Nat.le_succ n) ua).symm
      have hub : b = emb n ub :=
        Subtype.ext (rectBoardInclusion_apply (le_refl 4) (Nat.le_succ n) ub).symm
      have huab : ua ≠ ub := by intro h; apply hab; rw [hua, hub, h]
      rw [hua, hub,
        ← List.alternatesIn_filter_iff w (fun z ↦ decide (z.1.2 ≤ (n : ℤ)))
          (by simp [emb, rectBoardInclusion_apply, ua, han])
          (by simp [emb, rectBoardInclusion_apply, ub, hbn]),
        hw_le, List.alternatesIn_map_iff_of_injective (emb n).injective,
        ← (hs.rep.2 ua ub huab)]
      simp only [kingGraph_adj, emb, rectBoardInclusion_apply]
    · exact hcol_pair a b hab han (by omega)
  · by_cases hbn : b.1.2 ≤ (n : ℤ)
    · rw [adj_comm, List.alternatesIn_comm]
      exact hcol_pair b a hab.symm hbn (by omega)
    · exact hw_col_succ a b hab (by omega) (by omega)

private lemma stepFromOdd_count_succ (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (v : rectBoard 4 (n + 1)) (hv : v.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (stepFromOdd n hn s).word.count v = 3 := by
  have hv_mem := mem_rectBoard_iff.mp v.2
  let iv : Fin 4 := ⟨(v.1.1 - 1).toNat, by omega⟩
  have hv_eq : v = colEmb (n + 1) (n + 1) (by omega) iv := by
    ext <;> simp [iv, colEmb, cell] <;> omega
  have hcnt : (stepFromOdd n hn s).word.count v =
      ((stepFromOdd n hn s).word.filter (isCol (n + 1))).count v := by
    rw [List.count_filter]; simp [isCol, hv]
  rw [hcnt, stepFromOdd_filter_col_succ n hn s, hv_eq,
    List.count_map_of_injective _ _ (colEmb (n + 1) (n + 1) (by omega)).injective]
  exact (by decide : ∀ i : Fin 4, evFin.count i = 3) iv

private lemma stepFromOdd_col_succ_iff (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (a b : rectBoard 4 (n + 1)) (hab : a ≠ b)
    (ha : a.1.2 = ((n + 1 : ℕ) : ℤ)) (hb : b.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ (stepFromOdd n hn s).word.AlternatesIn a b := by
  have ha_mem := mem_rectBoard_iff.mp a.2
  have hb_mem := mem_rectBoard_iff.mp b.2
  have hcol : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.succ_pos n, le_refl _⟩
  let ia : Fin 4 := ⟨(a.1.1 - 1).toNat, by omega⟩
  let ib : Fin 4 := ⟨(b.1.1 - 1).toNat, by omega⟩
  have ha_eq : a = colEmb (n + 1) (n + 1) hcol ia := by
    ext <;> simp [ia, colEmb, cell] <;> omega
  have hb_eq : b = colEmb (n + 1) (n + 1) hcol ib := by
    ext <;> simp [ib, colEmb, cell] <;> omega
  rw [← List.alternatesIn_filter_iff (stepFromOdd n hn s).word (isCol (n + 1))
    (by simp [isCol, ha]) (by simp [isCol, hb]),
    stepFromOdd_filter_col_succ n hn s, ha_eq, hb_eq,
    List.alternatesIn_map_iff_of_injective (colEmb (n + 1) (n + 1) hcol).injective]
  have hiab : ia ≠ ib := by intro h; apply hab; rw [ha_eq, hb_eq, h]
  have hiab_val : ia.1 ≠ ib.1 := Fin.val_ne_of_ne hiab
  have hia : ia.1 < 4 := ia.2
  have hib : ib.1 < 4 := ib.2
  rw [evFin_alternatesIn_iff ia ib hiab, kingGraph_adj, kingAdj_def, abs_le, abs_le]
  simp only [colEmb_apply, cell, ne_eq, Prod.mk.injEq]
  push_cast
  omega

private lemma stepFromOdd_adj_cols_iff (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (hodd : Odd n) (a b : rectBoard 4 (n + 1))
    (ha : a.1.2 = (n : ℤ)) (hb : b.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ (stepFromOdd n hn s).word.AlternatesIn a b := by
  have ha_mem := mem_rectBoard_iff.mp a.2
  have hb_mem := mem_rectBoard_iff.mp b.2
  let ia : Fin 4 := ⟨(a.1.1 - 1).toNat, by omega⟩
  let ib : Fin 4 := ⟨(b.1.1 - 1).toNat, by omega⟩
  let emb2 := twoColEmb n hn
  have ha_eq : a = emb2 (ia.castAdd 4) := by
    rw [twoColEmb_castAdd]; ext <;> simp [ia, cell] <;> omega
  have hb_eq : b = emb2 (ib.natAdd 4) := by
    rw [twoColEmb_natAdd]; ext <;> simp [ib, cell] <;> omega
  rw [← List.alternatesIn_filter_iff (stepFromOdd n hn s).word
    (fun z ↦ decide (z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ)))
    (by simp [ha]) (by simp [hb]),
    stepFromOdd_filter_twoCol n hn s hs hodd, ha_eq, hb_eq,
    List.alternatesIn_map_iff_of_injective emb2.injective,
    twoColAfterOddFin_alternatesIn_iff, kingGraph_adj, kingAdj_def, abs_le, abs_le]
  have hia : ia.1 < 4 := ia.2
  have hib : ib.1 < 4 := ib.2
  have hia_eq : (ia.1 : ℤ) = a.1.1 - 1 := by simp [ia]; omega
  have hib_eq : (ib.1 : ℤ) = b.1.1 - 1 := by simp [ib]; omega
  simp only [emb2, twoColEmb_castAdd, twoColEmb_natAdd, cell, ne_eq, Prod.mk.injEq]
  push_cast
  omega

private lemma stepFromOdd_valid (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (hodd : Odd n) :
    ValidState (n + 1) (stepFromOdd n hn s) := by
  have hbase := validState_step_aux n hn s hs (stepFromOdd n hn s).word
    (stepFromOdd_filter_le n hn s)
    (stepFromOdd_count_succ n hn s)
    (stepFromOdd_col_succ_iff n hn s)
    (stepFromOdd_adj_cols_iff n hn s hs hodd)
    (fun a b ha hb ↦ stepFromOdd_not_alternatesIn_earlier n hn s hs hodd ha hb)
  refine ⟨hbase.1, hbase.2, ?_, ?_⟩
  · intro hodd'
    exact absurd hodd' (Nat.not_odd_iff_even.mpr (hodd.add_one))
  · intro _
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [stepFromOdd, filter_map_emb_isCol_succ]
    · simp only [stepFromOdd, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.append_nil, List.nil_append]
    · simp only [stepFromOdd, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.append_nil]
    · simp only [stepFromOdd, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.append_nil, List.nil_append]

private lemma stepFromEven_count_succ (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (v : rectBoard 4 (n + 1)) (hv : v.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (stepFromEven n hn s).word.count v = 3 := by
  have hv_mem := mem_rectBoard_iff.mp v.2
  let iv : Fin 4 := ⟨(v.1.1 - 1).toNat, by omega⟩
  have hv_eq : v = colEmb (n + 1) (n + 1) (by omega) iv := by
    ext <;> simp [iv, colEmb, cell] <;> omega
  have hcnt : (stepFromEven n hn s).word.count v =
      ((stepFromEven n hn s).word.filter (isCol (n + 1))).count v := by
    rw [List.count_filter]; simp [isCol, hv]
  rw [hcnt, stepFromEven_filter_col_succ n hn s, hv_eq,
    List.count_map_of_injective _ _ (colEmb (n + 1) (n + 1) (by omega)).injective]
  exact (by decide : ∀ i : Fin 4, odFin.count i = 3) iv

private lemma stepFromEven_col_succ_iff (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (a b : rectBoard 4 (n + 1)) (hab : a ≠ b)
    (ha : a.1.2 = ((n + 1 : ℕ) : ℤ)) (hb : b.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ (stepFromEven n hn s).word.AlternatesIn a b := by
  have ha_mem := mem_rectBoard_iff.mp a.2
  have hb_mem := mem_rectBoard_iff.mp b.2
  have hcol : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.succ_pos n, le_refl _⟩
  let ia : Fin 4 := ⟨(a.1.1 - 1).toNat, by omega⟩
  let ib : Fin 4 := ⟨(b.1.1 - 1).toNat, by omega⟩
  have ha_eq : a = colEmb (n + 1) (n + 1) hcol ia := by
    ext <;> simp [ia, colEmb, cell] <;> omega
  have hb_eq : b = colEmb (n + 1) (n + 1) hcol ib := by
    ext <;> simp [ib, colEmb, cell] <;> omega
  rw [← List.alternatesIn_filter_iff (stepFromEven n hn s).word (isCol (n + 1))
    (by simp [isCol, ha]) (by simp [isCol, hb]),
    stepFromEven_filter_col_succ n hn s, ha_eq, hb_eq,
    List.alternatesIn_map_iff_of_injective (colEmb (n + 1) (n + 1) hcol).injective]
  have hiab : ia ≠ ib := by intro h; apply hab; rw [ha_eq, hb_eq, h]
  have hiab_val : ia.1 ≠ ib.1 := Fin.val_ne_of_ne hiab
  have hia : ia.1 < 4 := ia.2
  have hib : ib.1 < 4 := ib.2
  rw [odFin_alternatesIn_iff ia ib hiab, kingGraph_adj, kingAdj_def, abs_le, abs_le]
  simp only [colEmb_apply, cell, ne_eq, Prod.mk.injEq]
  push_cast
  omega

private lemma stepFromEven_adj_cols_iff (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (heven : Even n) (a b : rectBoard 4 (n + 1))
    (ha : a.1.2 = (n : ℤ)) (hb : b.1.2 = ((n + 1 : ℕ) : ℤ)) :
    (kingGraph (rectBoard 4 (n + 1))).Adj a b ↔ (stepFromEven n hn s).word.AlternatesIn a b := by
  have ha_mem := mem_rectBoard_iff.mp a.2
  have hb_mem := mem_rectBoard_iff.mp b.2
  let ia : Fin 4 := ⟨(a.1.1 - 1).toNat, by omega⟩
  let ib : Fin 4 := ⟨(b.1.1 - 1).toNat, by omega⟩
  let emb2 := twoColEmb n hn
  have ha_eq : a = emb2 (ia.castAdd 4) := by
    rw [twoColEmb_castAdd]; ext <;> simp [ia, cell] <;> omega
  have hb_eq : b = emb2 (ib.natAdd 4) := by
    rw [twoColEmb_natAdd]; ext <;> simp [ib, cell] <;> omega
  rw [← List.alternatesIn_filter_iff (stepFromEven n hn s).word
    (fun z ↦ decide (z.1.2 = (n : ℤ) ∨ z.1.2 = ((n + 1 : ℕ) : ℤ)))
    (by simp [ha]) (by simp [hb]),
    stepFromEven_filter_twoCol n hn s hs heven, ha_eq, hb_eq,
    List.alternatesIn_map_iff_of_injective emb2.injective,
    twoColAfterEvenFin_alternatesIn_iff, kingGraph_adj, kingAdj_def, abs_le, abs_le]
  have hia : ia.1 < 4 := ia.2
  have hib : ib.1 < 4 := ib.2
  have hia_eq : (ia.1 : ℤ) = a.1.1 - 1 := by simp [ia]; omega
  have hib_eq : (ib.1 : ℤ) = b.1.1 - 1 := by simp [ib]; omega
  simp only [emb2, twoColEmb_castAdd, twoColEmb_natAdd, cell, ne_eq, Prod.mk.injEq]
  push_cast
  omega

private lemma stepFromEven_valid (n : ℕ) (hn : 1 ≤ n) (s : King4State n)
    (hs : ValidState n s) (heven : Even n) :
    ValidState (n + 1) (stepFromEven n hn s) := by
  have hbase := validState_step_aux n hn s hs (stepFromEven n hn s).word
    (stepFromEven_filter_le n hn s)
    (stepFromEven_count_succ n hn s)
    (stepFromEven_col_succ_iff n hn s)
    (stepFromEven_adj_cols_iff n hn s hs heven)
    (fun a b ha hb ↦ stepFromEven_not_alternatesIn_earlier n hn s hs heven ha hb)
  refine ⟨hbase.1, hbase.2, ?_, ?_⟩
  · intro _
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [stepFromEven, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.append_nil, List.nil_append]
    · simp only [stepFromEven, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.append_nil, List.nil_append]
    · simp only [stepFromEven, List.filter_append, filter_map_emb_isCol_succ, List.filter_cons,
        List.filter_nil, isCol, cell, decide_true, ↓reduceIte, List.nil_append]
    · simp only [stepFromEven, filter_map_emb_isCol_succ]
  · intro heven'
    exact absurd heven' (Nat.not_even_iff_odd.mpr (heven.add_one))

private lemma exists_validState (n : ℕ) (hn : 1 ≤ n) : ∃ s : King4State n, ValidState n s := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨baseState, baseState_valid⟩
    · obtain ⟨s, hs⟩ := ih hk
      rcases Nat.even_or_odd k with heven | hodd
      · exact ⟨stepFromEven k hk s, stepFromEven_valid k hk s hs heven⟩
      · exact ⟨stepFromOdd k hk s, stepFromOdd_valid k hk s hs hodd⟩

private lemma count_eq_count_filter_isCol {n r : ℕ} (hr : 1 ≤ r ∧ r ≤ 4) (hn : 1 ≤ n)
    (L : List (rectBoard 4 n)) :
    L.count (cell n r n hr (by omega)) = (L.filter (isCol n)).count (cell n r n hr (by omega)) := by
  rw [List.count_filter]
  simp [isCol, cell]

/-! ### Main theorems of Section 2.1 (`\label{King4}`) -/

private lemma cell_self_ne {n r₁ r₂ : ℕ}
    {hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 4} {hn₁ : 1 ≤ n ∧ n ≤ n}
    {hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 4} {hn₂ : 1 ≤ n ∧ n ≤ n}
    (h : r₁ ≠ r₂) :
    cell n r₁ n hr₁ hn₁ ≠ cell n r₂ n hr₂ hn₂ :=
  fun heq ↦ h (cell_inj heq).1

private lemma count_singleton_cell {n r a : ℕ}
    {hr : 1 ≤ r ∧ r ≤ 4} {ha : 1 ≤ a ∧ a ≤ 4} {hn : 1 ≤ n ∧ n ≤ n} :
    [cell n a n ha hn].count (cell n r n hr hn) = if a = r then 1 else 0 := by
  by_cases h : a = r
  · subst h; simp
  · have hne : cell n a n ha hn ≠ cell n r n hr hn := cell_self_ne h
    simp [hne, h]

private lemma count_pair_cell {n r a b : ℕ}
    {hr : 1 ≤ r ∧ r ≤ 4} {ha : 1 ≤ a ∧ a ≤ 4} {hb : 1 ≤ b ∧ b ≤ 4} {hn : 1 ≤ n ∧ n ≤ n} :
    [cell n a n ha hn, cell n b n hb hn].count (cell n r n hr hn) =
      (if a = r then 1 else 0) + (if b = r then 1 else 0) := by
  rw [← List.singleton_append, List.count_append, count_singleton_cell, count_singleton_cell]

private lemma count_triple_cell {n r a b c : ℕ}
    {hr : 1 ≤ r ∧ r ≤ 4} {ha : 1 ≤ a ∧ a ≤ 4} {hb : 1 ≤ b ∧ b ≤ 4} {hc : 1 ≤ c ∧ c ≤ 4}
    {hn : 1 ≤ n ∧ n ≤ n} :
    [cell n a n ha hn, cell n b n hb hn, cell n c n hc hn].count (cell n r n hr hn) =
      (if a = r then 1 else 0) + (if b = r then 1 else 0) + (if c = r then 1 else 0) := by
  rw [← List.singleton_append, List.count_append, count_singleton_cell, count_pair_cell]
  omega

private lemma occPositions_of_split {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V]
    {w pre post : List V} {a : V} {k idx : ℕ}
    (hw : w = pre ++ a :: post) (hcnt : pre.count a = k) (hlen : pre.length = idx) :
    (occPositions w a)[k]? = some idx := by
  have hcnt' : @List.count V instBEqOfDecidableEq a pre = k := by
    rw [count_decEq_eq_count, hcnt]
  subst hw hcnt' hlen
  exact occPositions_getElem?_eq_length pre post a

/-- **Theorem 4 (`\label{King4}`, `chessboard_graphs_final.tex:544-549`)**:
For every `n ≥ 1`, `kingGraph (rectBoard 4 n)` is 3-representable via a 3-uniform word `w`
containing the factors `x_{1,n}^{(2)} x_{3,n}^{(1)} x_{2,n}^{(2)}` and
`x_{3,n}^{(2)} x_{2,n}^{(3)} x_{4,n}^{(2)}` when `n` is odd, and
`x_{2,n}^{(1)} x_{1,n}^{(1)} x_{3,n}^{(1)}` and
`x_{2,n}^{(3)} x_{4,n}^{(2)} x_{3,n}^{(3)}` when `n` is even. -/
theorem king4_thm (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : List (rectBoard 4 n),
      w.IsKUniform 3 ∧
      (kingGraph (rectBoard 4 n)).WordRepresents w ∧
      (Odd n →
        let x₁ : rectBoard 4 n := ⟨(1, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₂ : rectBoard 4 n := ⟨(2, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₃ : rectBoard 4 n := ⟨(3, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₄ : rectBoard 4 n := ⟨(4, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        ([x₁, x₃, x₂] <:+: w ∧
          ∃ i₁ : ℕ,
            (occPositions w x₁)[1]? = some i₁ ∧
            (occPositions w x₃)[0]? = some (i₁ + 1) ∧
            (occPositions w x₂)[1]? = some (i₁ + 2)) ∧
        ([x₃, x₂, x₄] <:+: w ∧
          ∃ i₂ : ℕ,
            (occPositions w x₃)[1]? = some i₂ ∧
            (occPositions w x₂)[2]? = some (i₂ + 1) ∧
            (occPositions w x₄)[1]? = some (i₂ + 2))) ∧
      (Even n →
        let x₁ : rectBoard 4 n := ⟨(1, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₂ : rectBoard 4 n := ⟨(2, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₃ : rectBoard 4 n := ⟨(3, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        let x₄ : rectBoard 4 n := ⟨(4, (n : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
        ([x₂, x₁, x₃] <:+: w ∧
          ∃ i₁ : ℕ,
            (occPositions w x₂)[0]? = some i₁ ∧
            (occPositions w x₁)[0]? = some (i₁ + 1) ∧
            (occPositions w x₃)[0]? = some (i₁ + 2)) ∧
        ([x₂, x₄, x₃] <:+: w ∧
          ∃ i₂ : ℕ,
            (occPositions w x₂)[2]? = some i₂ ∧
            (occPositions w x₄)[1]? = some (i₂ + 1) ∧
            (occPositions w x₃)[2]? = some (i₂ + 2))) := by
  obtain ⟨s, hs⟩ := exists_validState n hn
  refine ⟨s.word, hs.uniform, hs.rep, ?_, ?_⟩
  · intro hodd
    change ([cell n 1 n (by omega) (by omega), cell n 3 n (by omega) (by omega),
        cell n 2 n (by omega) (by omega)] <:+: s.word ∧
      ∃ i₁ : ℕ,
        (occPositions s.word (cell n 1 n (by omega) (by omega)))[1]? = some i₁ ∧
        (occPositions s.word (cell n 3 n (by omega) (by omega)))[0]? = some (i₁ + 1) ∧
        (occPositions s.word (cell n 2 n (by omega) (by omega)))[1]? = some (i₁ + 2)) ∧
      ([cell n 3 n (by omega) (by omega), cell n 2 n (by omega) (by omega),
        cell n 4 n (by omega) (by omega)] <:+: s.word ∧
      ∃ i₂ : ℕ,
        (occPositions s.word (cell n 3 n (by omega) (by omega)))[1]? = some i₂ ∧
        (occPositions s.word (cell n 2 n (by omega) (by omega)))[2]? = some (i₂ + 1) ∧
        (occPositions s.word (cell n 4 n (by omega) (by omega)))[1]? = some (i₂ + 2))
    obtain ⟨hf1, hf2, _, hp0, hp1, _, _⟩ := hs.odd_spec hodd
    have hp0_1 : s.p₀.count (cell n 1 n (by omega) (by omega)) = 1 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp [cell]
    have hp0_2 : s.p₀.count (cell n 2 n (by omega) (by omega)) = 1 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp [cell]
    have hp0_3 : s.p₀.count (cell n 3 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp [cell]
    have hp0_4 : s.p₀.count (cell n 4 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp [cell]
    have hp1_2 : s.p₁.count (cell n 2 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    have hp1_3 : s.p₁.count (cell n 3 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    have hp1_4 : s.p₁.count (cell n 4 n (by omega) (by omega)) = 1 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    refine ⟨⟨⟨s.p₀, s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃,
        by simp only [King4State.word, hf1, List.append_assoc, List.cons_append,
          List.nil_append]⟩,
      s.p₀.length, ?_, ?_, ?_⟩,
      ⟨⟨s.p₀ ++ s.f₁ ++ s.p₁, s.p₂ ++ s.f₃ ++ s.p₃,
        by simp only [King4State.word, hf2, List.append_assoc, List.cons_append,
          List.nil_append]⟩,
      (s.p₀ ++ s.f₁ ++ s.p₁).length, ?_, ?_, ?_⟩⟩
    · have hw1 : s.word = s.p₀ ++ cell n 1 n (by omega) (by omega) ::
          (cell n 3 n (by omega) (by omega) :: cell n 2 n (by omega) (by omega) ::
            s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw1 hp0_1 rfl
    · have hw3 : s.word = (s.p₀ ++ [cell n 1 n (by omega) (by omega)]) ++
          cell n 3 n (by omega) (by omega) ::
          (cell n 2 n (by omega) (by omega) :: s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw3
        (by simp only [List.count_append, count_singleton_cell, hp0_3]; decide)
        (by simp)
    · have hw2 : s.word = (s.p₀ ++ [cell n 1 n (by omega) (by omega),
          cell n 3 n (by omega) (by omega)]) ++ cell n 2 n (by omega) (by omega) ::
          (s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw2
        (by simp only [List.count_append, count_pair_cell, hp0_2]; decide)
        (by simp)
    · have hw3 : s.word = (s.p₀ ++ s.f₁ ++ s.p₁) ++ cell n 3 n (by omega) (by omega) ::
          (cell n 2 n (by omega) (by omega) :: cell n 4 n (by omega) (by omega) ::
            s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf2, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw3
        (by simp only [List.count_append, hf1, count_triple_cell, hp0_3, hp1_3]; decide) rfl
    · have hw2 : s.word = ((s.p₀ ++ s.f₁ ++ s.p₁) ++ [cell n 3 n (by omega) (by omega)]) ++
          cell n 2 n (by omega) (by omega) ::
          (cell n 4 n (by omega) (by omega) :: s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf2, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw2
        (by simp only [List.count_append, hf1, count_singleton_cell, count_triple_cell,
          hp0_2, hp1_2]; decide)
        (by simp [Nat.add_assoc])
    · have hw4 : s.word = ((s.p₀ ++ s.f₁ ++ s.p₁) ++ [cell n 3 n (by omega) (by omega),
          cell n 2 n (by omega) (by omega)]) ++ cell n 4 n (by omega) (by omega) ::
          (s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf2, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw4
        (by simp only [List.count_append, hf1, count_pair_cell, count_triple_cell,
          hp0_4, hp1_4]; decide)
        (by simp [Nat.add_assoc])
  · intro heven
    change ([cell n 2 n (by omega) (by omega), cell n 1 n (by omega) (by omega),
        cell n 3 n (by omega) (by omega)] <:+: s.word ∧
      ∃ i₁ : ℕ,
        (occPositions s.word (cell n 2 n (by omega) (by omega)))[0]? = some i₁ ∧
        (occPositions s.word (cell n 1 n (by omega) (by omega)))[0]? = some (i₁ + 1) ∧
        (occPositions s.word (cell n 3 n (by omega) (by omega)))[0]? = some (i₁ + 2)) ∧
      ([cell n 2 n (by omega) (by omega), cell n 4 n (by omega) (by omega),
        cell n 3 n (by omega) (by omega)] <:+: s.word ∧
      ∃ i₂ : ℕ,
        (occPositions s.word (cell n 2 n (by omega) (by omega)))[2]? = some i₂ ∧
        (occPositions s.word (cell n 4 n (by omega) (by omega)))[1]? = some (i₂ + 1) ∧
        (occPositions s.word (cell n 3 n (by omega) (by omega)))[2]? = some (i₂ + 2))
    obtain ⟨hf1, hf2, hf3, hp0, hp1, hp2, _⟩ := hs.even_spec heven
    have hp0_1 : s.p₀.count (cell n 1 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp
    have hp0_2 : s.p₀.count (cell n 2 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp
    have hp0_3 : s.p₀.count (cell n 3 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp
    have hp0_4 : s.p₀.count (cell n 4 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp0]; simp
    have hp1_2 : s.p₁.count (cell n 2 n (by omega) (by omega)) = 1 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    have hp1_3 : s.p₁.count (cell n 3 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    have hp1_4 : s.p₁.count (cell n 4 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp1]; simp [cell]
    have hp2_2 : s.p₂.count (cell n 2 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp2]; simp [cell]
    have hp2_3 : s.p₂.count (cell n 3 n (by omega) (by omega)) = 1 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp2]; simp [cell]
    have hp2_4 : s.p₂.count (cell n 4 n (by omega) (by omega)) = 0 := by
      rw [count_eq_count_filter_isCol (by omega) hn, hp2]; simp [cell]
    refine ⟨⟨⟨s.p₀, s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃,
        by simp only [King4State.word, hf1, List.append_assoc, List.cons_append,
          List.nil_append]⟩,
      s.p₀.length, ?_, ?_, ?_⟩,
      ⟨⟨s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂, s.p₃,
        by simp only [King4State.word, hf3, List.append_assoc, List.cons_append,
          List.nil_append]⟩,
      (s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂).length, ?_, ?_, ?_⟩⟩
    · have hw2 : s.word = s.p₀ ++ cell n 2 n (by omega) (by omega) ::
          (cell n 1 n (by omega) (by omega) :: cell n 3 n (by omega) (by omega) ::
            s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw2 hp0_2 rfl
    · have hw1 : s.word = (s.p₀ ++ [cell n 2 n (by omega) (by omega)]) ++
          cell n 1 n (by omega) (by omega) ::
          (cell n 3 n (by omega) (by omega) :: s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw1
        (by simp only [List.count_append, count_singleton_cell, hp0_1]; decide)
        (by simp)
    · have hw3 : s.word = (s.p₀ ++ [cell n 2 n (by omega) (by omega),
          cell n 1 n (by omega) (by omega)]) ++ cell n 3 n (by omega) (by omega) ::
          (s.p₁ ++ s.f₂ ++ s.p₂ ++ s.f₃ ++ s.p₃) := by
        simp only [King4State.word, hf1, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw3
        (by simp only [List.count_append, count_pair_cell, hp0_3]; decide)
        (by simp)
    · have hw2 : s.word = (s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂) ++
          cell n 2 n (by omega) (by omega) ::
          (cell n 4 n (by omega) (by omega) :: cell n 3 n (by omega) (by omega) :: s.p₃) := by
        simp only [King4State.word, hf3, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw2
        (by simp only [List.count_append, hf1, hf2, count_singleton_cell, count_triple_cell,
          hp0_2, hp1_2, hp2_2]; decide) rfl
    · have hw4 : s.word = ((s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂) ++
          [cell n 2 n (by omega) (by omega)]) ++ cell n 4 n (by omega) (by omega) ::
          (cell n 3 n (by omega) (by omega) :: s.p₃) := by
        simp only [King4State.word, hf3, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw4
        (by simp only [List.count_append, hf1, hf2, count_singleton_cell, count_triple_cell,
          hp0_4, hp1_4, hp2_4]; decide)
        (by simp [Nat.add_assoc])
    · have hw3 : s.word = ((s.p₀ ++ s.f₁ ++ s.p₁ ++ s.f₂ ++ s.p₂) ++
          [cell n 2 n (by omega) (by omega), cell n 4 n (by omega) (by omega)]) ++
          cell n 3 n (by omega) (by omega) :: s.p₃ := by
        simp only [King4State.word, hf3, List.append_assoc, List.cons_append, List.nil_append]
      exact occPositions_of_split hw3
        (by simp only [List.count_append, hf1, hf2, count_singleton_cell, count_pair_cell,
          count_triple_cell, hp0_3, hp1_3, hp2_3]; decide)
        (by simp [Nat.add_assoc])

/-- **Theorem 4 (`\label{King4}`)**: `kingGraph (rectBoard 4 n)` is 3-representable for all
`n ≥ 1`. -/
theorem isKWordRepresentable_three_kingGraph_four_n (n : ℕ) (hn : 1 ≤ n) :
    (kingGraph (rectBoard 4 n)).IsKWordRepresentable 3 := by
  obtain ⟨w, hw_unif, hw_rep, _⟩ := king4_thm n hn
  exact ⟨by decide, w, hw_unif, hw_rep⟩

/-- **Corollary of Theorem 4 (`\label{King4}`)**: `kingGraph (rectBoard 3 n)` is 3-representable
for all `n ≥ 1`, since `King_{3,n}` embeds as an induced subgraph into `King_{4,n}`. -/
theorem isKWordRepresentable_three_kingGraph_three_n (n : ℕ) (hn : 1 ≤ n) :
    (kingGraph (rectBoard 3 n)).IsKWordRepresentable 3 :=
  (isKWordRepresentable_three_kingGraph_four_n n hn).of_embedding
    (kingGraphRectBoardEmbedding (by decide) (le_refl n))

/-- The exact representation number of `King_{4,n}` is `3` for all `n ≥ 3`. -/
theorem repNumENat_kingGraph_four_n {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 4 n)).repNumENat = 3 :=
  le_antisymm
    (repNumENat_le_iff.mpr (isKWordRepresentable_three_kingGraph_four_n n (by omega)))
    (three_le_repNumENat_kingGraph (by decide) hn)

/-- The exact representation number of `King_{n,4}` is `3` for all `n ≥ 3`. -/
theorem repNumENat_kingGraph_n_four {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard n 4)).repNumENat = 3 := by
  rw [repNumENat_kingGraph_comm]
  exact repNumENat_kingGraph_four_n hn

/-- The exact representation number of `King_{3,n}` is `3` for all `n ≥ 3`. -/
theorem repNumENat_kingGraph_three_n {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 3 n)).repNumENat = 3 :=
  le_antisymm
    (repNumENat_le_iff.mpr (isKWordRepresentable_three_kingGraph_three_n n (by omega)))
    (three_le_repNumENat_kingGraph (by decide) hn)

/-- The exact representation number of `King_{n,3}` is `3` for all `n ≥ 3`. -/
theorem repNumENat_kingGraph_n_three {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard n 3)).repNumENat = 3 := by
  rw [repNumENat_kingGraph_comm]
  exact repNumENat_kingGraph_three_n hn

end Papers.arxiv_2609_22311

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

import PaperLib.Combinatorics.WordRepresentable.Characterization
import PaperLib.Combinatorics.WordRepresentable.Orientation
import PaperLib.Combinatorics.WordRepresentable.Uniformization

/-!
# Rook Graphs: Word-Representability and Representation Numbers

This module formalizes Section 2.3 (`\label{rook-sec}`, `chessboard_graphs_final.tex:716-748`)
and Table 2(a) (`\label{rook-results}`, `chessboard_graphs_final.tex:255-272`) of Kitaev and
Pyatkin, *On the representation number of chessboard graphs* (`arXiv:2609.22311`):

- General word-representability of $\mathrm{Rook}_{m,n}$ for all $m, n \ge 0$ via the canonical
  isomorphism $\mathrm{Rook}_{m,n} \cong K_m \mathbin{\square} K_n \cong L(K_{m,n})$
  (`rookGraph_rectBoard_isWordRepresentable`), giving $\mathcal{R}(\mathrm{Rook}_{m,n}) < \infty$
  (`repNumENat_rookGraph_ne_top`).
- Exact small cases $\mathcal{R}(\mathrm{Rook}_{1,n}) = \mathcal{R}(\mathrm{Rook}_{n,1}) = 1$
  (`repNumENat_rookGraph_one_n`, `repNumENat_rookGraph_m_one`) and
  $\mathcal{R}(\mathrm{Rook}_{2,2}) = 2$ (`isKWordRepresentable_two_rookGraph_two_two`,
  `repNumENat_rookGraph_two_two`).
- Non-2-representability (`not_isKWordRepresentable_two_rookGraph_two_three`,
  `not_isKWordRepresentable_two_rookGraph`, `not_isKWordRepresentable_two_rookGraph_of_three_two`)
  and $\mathcal{R}(\mathrm{Rook}_{m,n}) \ge 3$ for $m \ge 2, n \ge 3$
  (`three_le_repNumENat_rookGraph`) and $m \ge 3, n \ge 2$
  (`three_le_repNumENat_rookGraph_of_three_two`) via the induced triangular prism
  $\mathrm{Rook}_{2,3} \cong K_2 \mathbin{\square} K_3$.
- Theorem 8 (`chessboard_graphs_final.tex:726-745`): 3-representability of $\mathrm{Rook}_{2,n}$
  via the explicit 3-uniform word $R_n$ (`rookGraph_two_n_isKWordRepresentable_three`), yielding
  $\mathcal{R}(\mathrm{Rook}_{2,n}) = \mathcal{R}(\mathrm{Rook}_{n,2}) = 3$ for all $n \ge 3$
  (`repNumENat_rookGraph_two_n`, `repNumENat_rookGraph_n_two`).
- Exact determination $\mathcal{R}(\mathrm{Rook}_{3,3}) = 3$ via the 27-letter 3-uniform word
  `abcdefgadhigbcaehbfdeighcfi` (`isKWordRepresentable_three_rookGraph_three_three`,
  `repNumENat_rookGraph_three_three`, `chessboard_graphs_final.tex:723-724`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

private lemma boxProd_top_wordRepresents_of_decide {m n : ℕ} (w : List (Fin m × Fin n))
    (hmem : ∀ v : Fin m × Fin n, v ∈ w)
    (halt : ∀ a b : Fin m × Fin n, a ≠ b →
      (decide (a.1 ≠ b.1 ∧ a.2 = b.2 ∨ a.2 ≠ b.2 ∧ a.1 = b.1) = true ↔ w.AlternatesIn a b)) :
    ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin n))).WordRepresents w := by
  rw [SimpleGraph.wordRepresents_iff]
  refine ⟨hmem, fun a b hne ↦ ?_⟩
  rw [boxProd_adj, top_adj, top_adj]
  rw [← decide_eq_true_eq (p := a.1 ≠ b.1 ∧ a.2 = b.2 ∨ a.2 ≠ b.2 ∧ a.1 = b.1)]
  exact halt a b hne

private lemma fin_two_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  rcases r with ⟨_ | _ | _, hr⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### General word-representability and small/non-circle cases -/

/-- Every rectangular rook graph $\mathrm{Rook}_{m,n}$ is word-representable (`L718`, Table 2(a)).
-/
theorem rookGraph_rectBoard_isWordRepresentable (m n : ℕ) :
    (rookGraph (rectBoard m n)).IsWordRepresentable := by
  have e : rookGraph (rectBoard m n) ≃g (completeBipartiteGraph (Fin m) (Fin n)).lineGraph :=
    (rookGraphRectIso m n).trans (completeBipartiteGraphLineGraphIso (Fin m) (Fin n)).symm
  exact e.isWordRepresentable_iff.mpr (completeBipartiteGraph_lineGraph_isWordRepresentable _ _)

/-- For all $m, n \ge 0$, the representation number $\mathcal{R}(\mathrm{Rook}_{m,n})$ is finite
(Table 2(a) caption, `L270`, `L718`). -/
theorem repNumENat_rookGraph_ne_top (m n : ℕ) :
    (rookGraph (rectBoard m n)).repNumENat ≠ ⊤ :=
  (rookGraph_rectBoard_isWordRepresentable m n).repNumENat_ne_top

/-- $\mathcal{R}(\mathrm{Rook}_{1,n}) = 1$ for all $n \ge 0$ (`L720`, Table 2(a)). -/
theorem repNumENat_rookGraph_one_n (n : ℕ) :
    (rookGraph (rectBoard 1 n)).repNumENat = 1 := by
  rw [SimpleGraph.repNumENat_eq_one_iff]
  refine ⟨inferInstance, ?_⟩
  ext u v
  rw [rookGraph_adj, rookAdj_def, top_adj]
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  constructor
  · exact fun h heq ↦ h.1 (congrArg Subtype.val heq)
  · intro hne
    refine ⟨fun h ↦ hne (Subtype.ext h), Or.inl ?_⟩
    omega

/-- $\mathcal{R}(\mathrm{Rook}_{m,1}) = 1$ for all $m \ge 0$ (Table 2(a)). -/
theorem repNumENat_rookGraph_m_one (m : ℕ) :
    (rookGraph (rectBoard m 1)).repNumENat = 1 :=
  (repNumENat_rookGraph_comm m 1).trans (repNumENat_rookGraph_one_n m)

private def rook22Word : List (Fin 2 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (0, 0), (1, 1), (1, 0), (0, 1), (1, 1)]

private lemma rook22Word_isKUniform : rook22Word.IsKUniform 2 := by
  rw [List.isKUniform_iff_count]
  decide

private lemma rook22Word_wordRepresents :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).WordRepresents rook22Word :=
  boxProd_top_wordRepresents_of_decide rook22Word (by decide) (by decide)

/-- $\mathrm{Rook}_{2,2} \cong C_4$ is 2-word-representable (`L720`). -/
theorem isKWordRepresentable_two_rookGraph_two_two :
    (rookGraph (rectBoard 2 2)).IsKWordRepresentable 2 :=
  ((rookGraphRectIso 2 2).isKWordRepresentable_iff 2).mpr
    ⟨by omega, rook22Word, rook22Word_isKUniform, rook22Word_wordRepresents⟩

/-- $\mathcal{R}(\mathrm{Rook}_{2,2}) = 2$ (`L720`, Table 2(a)). -/
theorem repNumENat_rookGraph_two_two :
    (rookGraph (rectBoard 2 2)).repNumENat = 2 := by
  let u : rectBoard 2 2 := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 2 2 := ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    isKWordRepresentable_two_rookGraph_two_two (u := u) (v := v) ?_ ?_
  · intro h
    have := congrArg Subtype.val h
    simp [u, v] at this
  · rw [rookGraph_adj, rookAdj_def]
    simp [u, v]

/-- $\mathrm{Rook}_{2,3}$ is isomorphic to the triangular prism $K_2 \mathbin{\square} K_3$ and
hence is not 2-word-representable (`L721`). -/
theorem not_isKWordRepresentable_two_rookGraph_two_three :
    ¬ (rookGraph (rectBoard 2 3)).IsKWordRepresentable 2 := by
  rw [(rookGraphRectIso 2 3).isKWordRepresentable_iff 2]
  exact SimpleGraph.not_isKWordRepresentable_two_triangularPrism

/-- $\mathrm{Rook}_{m,n}$ is not 2-word-representable for all $m \ge 2$ and $n \ge 3$ (`L721`). -/
theorem not_isKWordRepresentable_two_rookGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ¬ (rookGraph (rectBoard m n)).IsKWordRepresentable 2 := by
  intro h
  exact not_isKWordRepresentable_two_rookGraph_two_three
    (h.of_embedding (rookGraphRectBoardEmbedding hm hn))

/-- $\mathrm{Rook}_{m,n}$ is not 2-word-representable for all $m \ge 3$ and $n \ge 2$. -/
theorem not_isKWordRepresentable_two_rookGraph_of_three_two {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ¬ (rookGraph (rectBoard m n)).IsKWordRepresentable 2 := by
  intro h
  rw [(rookGraphRectBoardSwapIso m n).isKWordRepresentable_iff 2] at h
  exact not_isKWordRepresentable_two_rookGraph hn hm h

/-- $\mathcal{R}(\mathrm{Rook}_{m,n}) \ge 3$ for all $m \ge 2$ and $n \ge 3$ (`L721`, Table 2(a)).
-/
theorem three_le_repNumENat_rookGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (rookGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_rookGraph hm hn)

/-- $\mathcal{R}(\mathrm{Rook}_{m,n}) \ge 3$ for all $m \ge 3$ and $n \ge 2$ (Table 2(a)). -/
theorem three_le_repNumENat_rookGraph_of_three_two {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    3 ≤ (rookGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_rookGraph_of_three_two hm hn)

/-! ### Theorem 8: 3-representability of `Rook_{2,n}` -/

private lemma length_flatMap_pair {α β : Type*} (L : List β) (f g : β → α) :
    (L.flatMap (fun x ↦ [f x, g x])).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

private lemma getElem_flatMap_pair {α β : Type*} (L : List β) (f g : β → α) (p : ℕ)
    (hp : p < (L.flatMap (fun x ↦ [f x, g x])).length) :
    (L.flatMap (fun x ↦ [f x, g x]))[p]'hp =
      if p % 2 = 0 then f (L[p / 2]'(by rw [length_flatMap_pair] at hp; omega))
      else g (L[p / 2]'(by rw [length_flatMap_pair] at hp; omega)) := by
  induction L generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    rcases p with _ | _ | q
    · rfl
    · rfl
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      have hq : q < (xs.flatMap (fun y ↦ [f y, g y])).length := by
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hp
        omega
      rw [ih q hq]
      have hdiv : (q + 2) / 2 = q / 2 + 1 := by omega
      have hmod : (q + 2) % 2 = q % 2 := by omega
      simp only [hdiv, hmod, List.getElem_cons_succ]

private def rook2Block1 (n : ℕ) : List (Fin 2 × Fin n) :=
  (List.finRange n).flatMap (fun i ↦ [(0, i), (1, i)])

private def rook2Block2 (n : ℕ) : List (Fin 2 × Fin n) :=
  (List.finRange n).map (fun i ↦ (0, i))

private def rook2Block3 (n : ℕ) : List (Fin 2 × Fin n) :=
  (List.finRange n).flatMap (fun i ↦ [(1, i), (0, i)])

private def rook2Block4 (n : ℕ) : List (Fin 2 × Fin n) :=
  (List.finRange n).map (fun i ↦ (1, i))

private def rook2Word (n : ℕ) : List (Fin 2 × Fin n) :=
  rook2Block1 n ++ rook2Block2 n ++ rook2Block3 n ++ rook2Block4 n

private lemma length_rook2Block1 (n : ℕ) : (rook2Block1 n).length = 2 * n := by
  unfold rook2Block1
  rw [length_flatMap_pair, List.length_finRange]

private lemma length_rook2Block2 (n : ℕ) : (rook2Block2 n).length = n := by
  simp [rook2Block2]

private lemma length_rook2Block3 (n : ℕ) : (rook2Block3 n).length = 2 * n := by
  unfold rook2Block3
  rw [length_flatMap_pair, List.length_finRange]

private lemma length_rook2Block4 (n : ℕ) : (rook2Block4 n).length = n := by
  simp [rook2Block4]

private lemma length_rook2Word (n : ℕ) : (rook2Word n).length = 6 * n := by
  unfold rook2Word
  simp only [List.length_append, length_rook2Block1, length_rook2Block2,
    length_rook2Block3, length_rook2Block4]
  omega

private lemma getElem_rook2Word_lt_2n {n p : ℕ} (hp : p < 2 * n) :
    (rook2Word n)[p]'(by rw [length_rook2Word]; omega) =
      if p % 2 = 0 then (0, ⟨p / 2, by omega⟩) else (1, ⟨p / 2, by omega⟩) := by
  have h1 : p < (rook2Block1 n).length := by rw [length_rook2Block1]; omega
  have hstep : (rook2Word n)[p]'(by rw [length_rook2Word]; omega) = (rook2Block1 n)[p]'h1 := by
    simp only [rook2Word, List.append_assoc]
    exact List.getElem_append_left h1
  rw [hstep]
  change ((List.finRange n).flatMap (fun i ↦ [(0, i), (1, i)]))[p]'(by
    rw [length_flatMap_pair, List.length_finRange]; omega) = _
  rw [getElem_flatMap_pair]
  simp only [List.getElem_finRange]
  split_ifs <;> rfl

private lemma getElem_rook2Word_2n_3n {n p : ℕ} (hp1 : 2 * n ≤ p) (hp2 : p < 3 * n) :
    (rook2Word n)[p]'(by rw [length_rook2Word]; omega) = (0, ⟨p - 2 * n, by omega⟩) := by
  have h1 : (rook2Block1 n).length ≤ p := by rw [length_rook2Block1]; omega
  have h2 : p - (rook2Block1 n).length < (rook2Block2 n).length := by
    rw [length_rook2Block1, length_rook2Block2]; omega
  have hstep : (rook2Word n)[p]'(by rw [length_rook2Word]; omega) =
      (rook2Block2 n)[p - (rook2Block1 n).length]'h2 := by
    simp only [rook2Word, List.append_assoc]
    rw [List.getElem_append_right h1, List.getElem_append_left h2]
  rw [hstep]
  change ((List.finRange n).map (fun i ↦ (0, i)))[p - (rook2Block1 n).length]'(by
    rw [List.length_map, List.length_finRange, length_rook2Block1]; omega) = _
  rw [List.getElem_map, List.getElem_finRange]
  simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_cast]
  rw [length_rook2Block1]

private lemma getElem_rook2Word_3n_5n {n p : ℕ} (hp1 : 3 * n ≤ p) (hp2 : p < 5 * n) :
    (rook2Word n)[p]'(by rw [length_rook2Word]; omega) =
      if (p - 3 * n) % 2 = 0 then (1, ⟨(p - 3 * n) / 2, by omega⟩)
      else (0, ⟨(p - 3 * n) / 2, by omega⟩) := by
  have h1 : (rook2Block1 n).length ≤ p := by rw [length_rook2Block1]; omega
  have h2 : (rook2Block2 n).length ≤ p - (rook2Block1 n).length := by
    rw [length_rook2Block1, length_rook2Block2]; omega
  have h3 : p - (rook2Block1 n).length - (rook2Block2 n).length < (rook2Block3 n).length := by
    rw [length_rook2Block1, length_rook2Block2, length_rook2Block3]; omega
  have hstep : (rook2Word n)[p]'(by rw [length_rook2Word]; omega) =
      (rook2Block3 n)[p - (rook2Block1 n).length - (rook2Block2 n).length]'h3 := by
    simp only [rook2Word, List.append_assoc]
    rw [List.getElem_append_right h1, List.getElem_append_right h2, List.getElem_append_left h3]
  rw [hstep]
  change ((List.finRange n).flatMap (fun i ↦ [(1, i), (0, i)]))[
    p - (rook2Block1 n).length - (rook2Block2 n).length]'(by
      rw [length_flatMap_pair, List.length_finRange, length_rook2Block1, length_rook2Block2]
      omega) = _
  rw [getElem_flatMap_pair]
  simp only [List.getElem_finRange]
  have hsub : p - (rook2Block1 n).length - (rook2Block2 n).length = p - 3 * n := by
    rw [length_rook2Block1, length_rook2Block2]; omega
  simp only [hsub]
  split_ifs <;> rfl

private lemma getElem_rook2Word_5n_6n {n p : ℕ} (hp1 : 5 * n ≤ p) (hp2 : p < 6 * n) :
    (rook2Word n)[p]'(by rw [length_rook2Word]; omega) = (1, ⟨p - 5 * n, by omega⟩) := by
  have h1 : (rook2Block1 n).length ≤ p := by rw [length_rook2Block1]; omega
  have h2 : (rook2Block2 n).length ≤ p - (rook2Block1 n).length := by
    rw [length_rook2Block1, length_rook2Block2]; omega
  have h3 : (rook2Block3 n).length ≤ p - (rook2Block1 n).length - (rook2Block2 n).length := by
    rw [length_rook2Block1, length_rook2Block2, length_rook2Block3]; omega
  have h4 : p - (rook2Block1 n).length - (rook2Block2 n).length - (rook2Block3 n).length <
      (rook2Block4 n).length := by
    rw [length_rook2Block1, length_rook2Block2, length_rook2Block3, length_rook2Block4]; omega
  have hstep : (rook2Word n)[p]'(by rw [length_rook2Word]; omega) =
      (rook2Block4 n)[p - (rook2Block1 n).length - (rook2Block2 n).length -
        (rook2Block3 n).length]'h4 := by
    simp only [rook2Word, List.append_assoc]
    rw [List.getElem_append_right h1, List.getElem_append_right h2, List.getElem_append_right h3]
  rw [hstep]
  change ((List.finRange n).map (fun i ↦ (1, i)))[
    p - (rook2Block1 n).length - (rook2Block2 n).length - (rook2Block3 n).length]'(by
      rw [List.length_map, List.length_finRange, length_rook2Block1, length_rook2Block2,
        length_rook2Block3]
      omega) = _
  rw [List.getElem_map, List.getElem_finRange]
  simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_cast]
  rw [length_rook2Block1, length_rook2Block2, length_rook2Block3]
  omega

private lemma rook2Word_getElem_eq_zero_iff {n : ℕ} (i : Fin n) (p : ℕ)
    (hp : p < (rook2Word n).length) :
    (rook2Word n)[p]'hp = (0, i) ↔
      p = 2 * i.1 ∨ p = 2 * n + i.1 ∨ p = 3 * n + 2 * i.1 + 1 := by
  have hp6 : p < 6 * n := by rw [length_rook2Word] at hp; exact hp
  by_cases h1 : p < 2 * n
  · rw [getElem_rook2Word_lt_2n h1]
    by_cases hmod : p % 2 = 0
    · simp only [hmod, ↓reduceIte, Prod.mk.injEq, true_and, Fin.ext_iff]
      omega
    · simp only [hmod, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
      omega
  · by_cases h2 : p < 3 * n
    · rw [getElem_rook2Word_2n_3n (by omega) h2]
      simp only [Prod.mk.injEq, true_and, Fin.ext_iff]
      omega
    · by_cases h3 : p < 5 * n
      · rw [getElem_rook2Word_3n_5n (by omega) h3]
        by_cases hmod : (p - 3 * n) % 2 = 0
        · simp only [hmod, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
          omega
        · simp only [hmod, ↓reduceIte, Prod.mk.injEq, true_and, Fin.ext_iff]
          omega
      · rw [getElem_rook2Word_5n_6n (by omega) hp6]
        simp only [Prod.mk.injEq, Fin.ext_iff]
        omega

private lemma rook2Word_getElem_eq_one_iff {n : ℕ} (j : Fin n) (p : ℕ)
    (hp : p < (rook2Word n).length) :
    (rook2Word n)[p]'hp = (1, j) ↔
      p = 2 * j.1 + 1 ∨ p = 3 * n + 2 * j.1 ∨ p = 5 * n + j.1 := by
  have hp6 : p < 6 * n := by rw [length_rook2Word] at hp; exact hp
  by_cases h1 : p < 2 * n
  · rw [getElem_rook2Word_lt_2n h1]
    by_cases hmod : p % 2 = 0
    · simp only [hmod, ↓reduceIte, Prod.mk.injEq, Fin.zero_ne_one, false_and, false_iff]
      omega
    · simp only [hmod, ↓reduceIte, Prod.mk.injEq, true_and, Fin.ext_iff]
      omega
  · by_cases h2 : p < 3 * n
    · rw [getElem_rook2Word_2n_3n (by omega) h2]
      simp only [Prod.mk.injEq, Fin.zero_ne_one, false_and, false_iff]
      omega
    · by_cases h3 : p < 5 * n
      · rw [getElem_rook2Word_3n_5n (by omega) h3]
        by_cases hmod : (p - 3 * n) % 2 = 0
        · simp only [hmod, ↓reduceIte, Prod.mk.injEq, true_and, Fin.ext_iff]
          omega
        · simp only [hmod, ↓reduceIte, Prod.mk.injEq, Fin.zero_ne_one, false_and, false_iff]
          omega
      · rw [getElem_rook2Word_5n_6n (by omega) hp6]
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff]
        omega

private lemma rook2Word_isKUniform (n : ℕ) : (rook2Word n).IsKUniform 3 := by
  rw [List.isKUniform_def]
  rintro ⟨r, c⟩
  have hlen : (rook2Word n).length = 6 * n := length_rook2Word n
  rcases fin_two_eq_zero_or_one r with rfl | rfl
  · refine ⟨⟨fun k ↦ match k with
      | ⟨0, _⟩ => ⟨2 * c.1, by omega⟩
      | ⟨1, _⟩ => ⟨2 * n + c.1, by omega⟩
      | ⟨2, _⟩ => ⟨3 * n + 2 * c.1 + 1, by omega⟩, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all <;> omega
    · intro p
      change (rook2Word n)[p.1]'p.2 = (0, c) ↔ _
      rw [rook2Word_getElem_eq_zero_iff c p.1 p.2]
      constructor
      · rintro (h | h | h)
        · exact ⟨⟨0, by omega⟩, Fin.ext h.symm⟩
        · exact ⟨⟨1, by omega⟩, Fin.ext h.symm⟩
        · exact ⟨⟨2, by omega⟩, Fin.ext h.symm⟩
      · rintro ⟨⟨_ | _ | _ | k, hk⟩, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
  · refine ⟨⟨fun k ↦ match k with
      | ⟨0, _⟩ => ⟨2 * c.1 + 1, by omega⟩
      | ⟨1, _⟩ => ⟨3 * n + 2 * c.1, by omega⟩
      | ⟨2, _⟩ => ⟨5 * n + c.1, by omega⟩, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all <;> omega
    · intro p
      change (rook2Word n)[p.1]'p.2 = (1, c) ↔ _
      rw [rook2Word_getElem_eq_one_iff c p.1 p.2]
      constructor
      · rintro (h | h | h)
        · exact ⟨⟨0, by omega⟩, Fin.ext h.symm⟩
        · exact ⟨⟨1, by omega⟩, Fin.ext h.symm⟩
        · exact ⟨⟨2, by omega⟩, Fin.ext h.symm⟩
      · rintro ⟨⟨_ | _ | _ | k, hk⟩, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega

private lemma rook2Word_alternates_zero_one {n : ℕ} (i j : Fin n) :
    (rook2Word n).AlternatesIn (0, i) (1, j) ↔ i = j := by
  have hlen : (rook2Word n).length = 6 * n := length_rook2Word n
  rw [alternatesIn_iff_three_indices (by simp)
    (u₁ := 2 * i.1) (u₂ := 2 * n + i.1) (u₃ := 3 * n + 2 * i.1 + 1)
    (v₁ := 2 * j.1 + 1) (v₂ := 3 * n + 2 * j.1) (v₃ := 5 * n + j.1)
    (by omega) (by omega) (by omega)
    (fun p hp ↦ rook2Word_getElem_eq_zero_iff i p hp)
    (by omega) (by omega) (by omega)
    (fun p hp ↦ rook2Word_getElem_eq_one_iff j p hp)]
  constructor
  · intro h
    ext
    omega
  · rintro rfl
    left
    omega

private lemma rook2Word_wordRepresents (n : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin n))).WordRepresents (rook2Word n) := by
  rw [SimpleGraph.wordRepresents_iff]
  have hlen : (rook2Word n).length = 6 * n := length_rook2Word n
  refine ⟨fun v ↦ (rook2Word_isKUniform n).mem (by omega) v, ?_⟩
  rintro ⟨r₁, i⟩ ⟨r₂, j⟩ hne
  rw [boxProd_adj, top_adj, top_adj]
  rcases fin_two_eq_zero_or_one r₁ with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one r₂ with rfl | rfl
  · have hij : i ≠ j := fun h ↦ hne (congrArg (Prod.mk 0) h)
    have hadj : (0 : Fin 2) ≠ 0 ∧ i = j ∨ i ≠ j ∧ (0 : Fin 2) = 0 := Or.inr ⟨hij, rfl⟩
    rw [iff_true_intro hadj, true_iff]
    rw [alternatesIn_iff_three_indices hne
      (u₁ := 2 * i.1) (u₂ := 2 * n + i.1) (u₃ := 3 * n + 2 * i.1 + 1)
      (v₁ := 2 * j.1) (v₂ := 2 * n + j.1) (v₃ := 3 * n + 2 * j.1 + 1)
      (by omega) (by omega) (by omega)
      (fun p hp ↦ rook2Word_getElem_eq_zero_iff i p hp)
      (by omega) (by omega) (by omega)
      (fun p hp ↦ rook2Word_getElem_eq_zero_iff j p hp)]
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · left; omega
    · right; omega
  · have hadj : ((0 : Fin 2) ≠ 1 ∧ i = j ∨ i ≠ j ∧ (0 : Fin 2) = 1) ↔ i = j := by simp
    rw [hadj, rook2Word_alternates_zero_one i j, eq_comm]
  · have hadj : ((1 : Fin 2) ≠ 0 ∧ i = j ∨ i ≠ j ∧ (1 : Fin 2) = 0) ↔ i = j := by simp
    rw [hadj, List.alternatesIn_comm, rook2Word_alternates_zero_one j i, eq_comm]
  · have hij : i ≠ j := fun h ↦ hne (congrArg (Prod.mk 1) h)
    have hadj : (1 : Fin 2) ≠ 1 ∧ i = j ∨ i ≠ j ∧ (1 : Fin 2) = 1 := Or.inr ⟨hij, rfl⟩
    rw [iff_true_intro hadj, true_iff]
    rw [alternatesIn_iff_three_indices hne
      (u₁ := 2 * i.1 + 1) (u₂ := 3 * n + 2 * i.1) (u₃ := 5 * n + i.1)
      (v₁ := 2 * j.1 + 1) (v₂ := 3 * n + 2 * j.1) (v₃ := 5 * n + j.1)
      (by omega) (by omega) (by omega)
      (fun p hp ↦ rook2Word_getElem_eq_one_iff i p hp)
      (by omega) (by omega) (by omega)
      (fun p hp ↦ rook2Word_getElem_eq_one_iff j p hp)]
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · left; omega
    · right; omega

/-- **Theorem 8** (`chessboard_graphs_final.tex:726-745`): The rook graph $\mathrm{Rook}_{2,n}$ is
3-word-representable for all $n \ge 0$ (and in particular for all $n \ge 3$). -/
theorem rookGraph_two_n_isKWordRepresentable_three (n : ℕ) :
    (rookGraph (rectBoard 2 n)).IsKWordRepresentable 3 :=
  ((rookGraphRectIso 2 n).isKWordRepresentable_iff 3).mpr
    ⟨by omega, rook2Word n, rook2Word_isKUniform n, rook2Word_wordRepresents n⟩

/-- $\mathcal{R}(\mathrm{Rook}_{2,n}) = 3$ for all $n \ge 3$ (Theorem 8 + non-2-representability,
Table 2(a)). -/
theorem repNumENat_rookGraph_two_n {n : ℕ} (hn : 3 ≤ n) :
    (rookGraph (rectBoard 2 n)).repNumENat = 3 :=
  SimpleGraph.repNumENat_eq_three (rookGraph_two_n_isKWordRepresentable_three n)
    (not_isKWordRepresentable_two_rookGraph le_rfl hn)

/-- $\mathcal{R}(\mathrm{Rook}_{n,2}) = 3$ for all $n \ge 3$ (Table 2(a)). -/
theorem repNumENat_rookGraph_n_two {n : ℕ} (hn : 3 ≤ n) :
    (rookGraph (rectBoard n 2)).repNumENat = 3 :=
  (repNumENat_rookGraph_comm n 2).trans (repNumENat_rookGraph_two_n hn)

/-! ### `Rook_{3,3}` 3-representability (`L723-724`, Table 2(a)) -/

/-- The 27-letter 3-uniform word `abcdefgadhigbcaehbfdeighcfi` (`L723-724`), with
`a = (0,0)`, `b = (1,0)`, `c = (2,0)`, `d = (0,1)`, `e = (1,1)`, `f = (2,1)`,
`g = (0,2)`, `h = (1,2)`, `i = (2,2)`. -/
private def rook33Word : List (Fin 3 × Fin 3) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (0, 0), (0, 1),
   (1, 2), (2, 2), (0, 2), (1, 0), (2, 0), (0, 0), (1, 1), (1, 2), (1, 0),
   (2, 1), (0, 1), (1, 1), (2, 2), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)]

private lemma rook33Word_isKUniform : rook33Word.IsKUniform 3 := by
  rw [List.isKUniform_iff_count]
  decide

private lemma rook33Word_wordRepresents :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).WordRepresents rook33Word :=
  boxProd_top_wordRepresents_of_decide rook33Word (by decide) (by decide)

/-- $\mathrm{Rook}_{3,3}$ is 3-word-representable via `abcdefgadhigbcaehbfdeighcfi` (`L723-724`).
-/
theorem isKWordRepresentable_three_rookGraph_three_three :
    (rookGraph (rectBoard 3 3)).IsKWordRepresentable 3 :=
  ((rookGraphRectIso 3 3).isKWordRepresentable_iff 3).mpr
    ⟨by omega, rook33Word, rook33Word_isKUniform, rook33Word_wordRepresents⟩

/-- $\mathcal{R}(\mathrm{Rook}_{3,3}) = 3$ (`L723-724`, Table 2(a)). -/
theorem repNumENat_rookGraph_three_three :
    (rookGraph (rectBoard 3 3)).repNumENat = 3 :=
  SimpleGraph.repNumENat_eq_three isKWordRepresentable_three_rookGraph_three_three
    (not_isKWordRepresentable_two_rookGraph (by omega) le_rfl)

end Papers.arxiv_2609_22311

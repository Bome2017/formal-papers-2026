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
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Knight Graphs: Word-Representability and Representation Numbers

This module formalizes Section 2.5 (`\label{knight-sec}`, `chessboard_graphs_final.tex:824-870`)
and Table 3 (`\label{knight-results}`, `chessboard_graphs_final.tex:466-484`) of Kitaev and
Pyatkin, *On the representation number of chessboard graphs* (`arXiv:2609.22311`):

- General word-representability of $\mathrm{Knight}_{m,n}$ for all $m, n \ge 0$
  (`knightGraph_rectBoard_isWordRepresentable`) and finiteness
  $\mathcal{R}(\mathrm{Knight}_{m,n}) < \infty$ (`repNumENat_knightGraph_ne_top`).
- Exact small cases $\mathcal{R}(\mathrm{Knight}_{1,1}) = 1$ (`repNumENat_knightGraph_one_one`) and
  $\mathcal{R}(\mathrm{Knight}_{1,n}) = \mathcal{R}(\mathrm{Knight}_{n,1}) = 2$ for $n \ge 2$
  (`isKWordRepresentable_two_knightGraph_one_n`, `repNumENat_knightGraph_one_n`,
  `repNumENat_knightGraph_m_one`).
- Four-path decomposition of $\mathrm{Knight}_{2,n}$, showing $\mathrm{Knight}_{2,n}$ is
  $2$-word-representable for all $n \ge 0$ (`isKWordRepresentable_two_knightGraph_two_n`) and
  $\mathcal{R}(\mathrm{Knight}_{2,n}) = \mathcal{R}(\mathrm{Knight}_{n,2}) = 2$ for $n \ge 1$
  (`repNumENat_knightGraph_two_n`, `repNumENat_knightGraph_m_two`).
- Explicit $2$-uniform representations of $\mathrm{Knight}_{3,3}$ and $\mathrm{Knight}_{3,4}$
  (`isKWordRepresentable_two_knightGraph_three_three`,
  `isKWordRepresentable_two_knightGraph_three_four`), yielding
  $\mathcal{R}(\mathrm{Knight}_{3,3}) = \mathcal{R}(\mathrm{Knight}_{3,4}) =
  \mathcal{R}(\mathrm{Knight}_{4,3}) = 2$ (`repNumENat_knightGraph_three_three`,
  `repNumENat_knightGraph_three_four`, `repNumENat_knightGraph_four_three`).
- Non-$2$-representability of $\mathrm{Knight}_{3,5}$ and $\mathrm{Knight}_{4,4}$
  (`not_isKWordRepresentable_two_knightGraph_three_five`,
  `not_isKWordRepresentable_two_knightGraph_four_four`,
  `not_isKWordRepresentable_two_knightGraph_of_three_five`,
  `not_isKWordRepresentable_two_knightGraph_of_five_three`,
  `not_isKWordRepresentable_two_knightGraph_of_four_four`) via the asteroidal-neighborhood
  criterion (corresponding to induced subdivisions of $BW_3$), yielding
  $\mathcal{R}(\mathrm{Knight}_{m,n}) \ge 3$ for $(m \ge 3, n \ge 5)$, $(m \ge 5, n \ge 3)$, and
  $(m \ge 4, n \ge 4)$ (`three_le_repNumENat_knightGraph_of_three_five`,
  `three_le_repNumENat_knightGraph_of_five_three`,
  `three_le_repNumENat_knightGraph_of_four_four`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### 1. Word-representability and finiteness -/

/-- Every rectangular knight graph $\mathrm{Knight}_{m,n}$ is word-representable
(`chessboard_graphs_final.tex:826`). -/
theorem knightGraph_rectBoard_isWordRepresentable (m n : ℕ) :
    (knightGraph (rectBoard m n)).IsWordRepresentable :=
  Combinatorics.Chessboard.knightGraph_rectBoard_isWordRepresentable m n

/-- For all $m, n \ge 0$, the representation number $\mathcal{R}(\mathrm{Knight}_{m,n})$ is finite
(Table 3 caption, `chessboard_graphs_final.tex:483, 826`). -/
theorem repNumENat_knightGraph_ne_top (m n : ℕ) :
    (knightGraph (rectBoard m n)).repNumENat ≠ ⊤ :=
  (knightGraph_rectBoard_isWordRepresentable m n).repNumENat_ne_top

private lemma knightAdj_iff_cases {u v : ℤ × ℤ} :
    knightAdj u v ↔
      ((u.1 - v.1 = 1 ∨ u.1 - v.1 = -1) ∧ (u.2 - v.2 = 2 ∨ u.2 - v.2 = -2)) ∨
        ((u.1 - v.1 = 2 ∨ u.1 - v.1 = -2) ∧ (u.2 - v.2 = 1 ∨ u.2 - v.2 = -1)) := by
  rw [knightAdj_iff, abs_eq (by positivity), abs_eq (by positivity),
    abs_eq (by positivity), abs_eq (by positivity)]

/-! ### 2. Small boards ($m = 1$ or $n = 1$) -/

/-- $\mathcal{R}(\mathrm{Knight}_{1,1}) = 1$ (`L828`, Table 3). -/
theorem repNumENat_knightGraph_one_one :
    (knightGraph (rectBoard 1 1)).repNumENat = 1 := by
  rw [SimpleGraph.repNumENat_eq_one_iff]
  refine ⟨inferInstance, ?_⟩
  ext u v
  rw [knightGraph_adj, knightAdj_iff_cases, top_adj]
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  constructor
  · intro hadj heq
    subst heq
    omega
  · intro hne
    exfalso
    apply hne
    apply Subtype.ext
    ext <;> omega

/-- $\mathrm{Knight}_{1,n}$ is an empty graph and hence $2$-word-representable for all $n$
(`L828`). -/
theorem isKWordRepresentable_two_knightGraph_one_n (n : ℕ) :
    (knightGraph (rectBoard 1 n)).IsKWordRepresentable 2 := by
  have hbot : knightGraph (rectBoard 1 n) = ⊥ := by
    ext u v
    rw [knightGraph_adj, knightAdj_iff_cases, bot_adj, iff_false]
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    omega
  rw [hbot]
  exact SimpleGraph.isKWordRepresentable_bot_two

/-- $\mathcal{R}(\mathrm{Knight}_{1,n}) = 2$ for all $n \ge 2$ (`L828`, Table 3). -/
theorem repNumENat_knightGraph_one_n {n : ℕ} (hn : 2 ≤ n) :
    (knightGraph (rectBoard 1 n)).repNumENat = 2 := by
  let u : rectBoard 1 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 1 n := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    (isKWordRepresentable_two_knightGraph_one_n n) (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [knightGraph_adj, knightAdj_iff]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Knight}_{m,1}) = 2$ for all $m \ge 2$ (Table 3). -/
theorem repNumENat_knightGraph_m_one {m : ℕ} (hm : 2 ≤ m) :
    (knightGraph (rectBoard m 1)).repNumENat = 2 :=
  (repNumENat_knightGraph_comm m 1).trans (repNumENat_knightGraph_one_n hm)

/-! ### 3. Four-path decomposition of $\mathrm{Knight}_{2,n}$ -/

private lemma knightGraph_two_n_induce_isKWordRepresentable_two
    {n : ℕ} (cPar sPar : ℤ) (hc : cPar = 0 ∨ cPar = 1) (hs : sPar = 0 ∨ sPar = 1)
    {α : Type*} (G : SimpleGraph α) (val : α ↪ rectBoard 2 n)
    (hadj : ∀ u v : α, G.Adj u v ↔ (knightGraph (rectBoard 2 n)).Adj (val u) (val v))
    (hrange : ∀ x : rectBoard 2 n,
      (x.1.2 % 2 = cPar ∧ (x.1.1 + (x.1.2 - 1) / 2) % 2 = sPar) ↔ x ∈ Set.range val) :
    G.IsKWordRepresentable 2 := by
  rcases hc with rfl | rfl <;> rcases hs with rfl | rfl
  · let len : ℕ := n / 2
    let cell : Fin len → rectBoard 2 n := fun t ↦
      ⟨(if ((t : ℤ) + 0) % 2 = 0 then 2 else 1, 2 * (t : ℤ) + 2), by
        rw [mem_rectBoard_iff]
        have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
        have ht : (t.1 : ℤ) < n / 2 := Int.ofNat_lt.mpr t.isLt
        split_ifs <;> omega⟩
    have hcell_prop : ∀ t : Fin len,
        (cell t).1.2 % 2 = 0 ∧ ((cell t).1.1 + ((cell t).1.2 - 1) / 2) % 2 = 0 := by
      intro t
      have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
      dsimp [cell]
      split_ifs <;> omega
    have hcell_inj : Function.Injective cell := by
      intro t₁ t₂ h
      have h2 := congrArg (fun z : rectBoard 2 n ↦ z.1.2) h
      dsimp [cell] at h2
      ext; omega
    have hcell_mem : ∀ t : Fin len, cell t ∈ Set.range val :=
      fun t ↦ (hrange (cell t)).mp (hcell_prop t)
    let toAlpha : Fin len → α := fun t ↦ Classical.choose (hcell_mem t)
    have hval_toAlpha : ∀ t : Fin len, val (toAlpha t) = cell t :=
      fun t ↦ Classical.choose_spec (hcell_mem t)
    have htoAlpha_bij : Function.Bijective toAlpha := by
      refine ⟨fun t₁ t₂ h ↦ hcell_inj (by rw [← hval_toAlpha t₁, ← hval_toAlpha t₂, h]), fun u ↦ ?_⟩
      obtain ⟨hc_eq, hs_eq⟩ := (hrange (val u)).mpr ⟨u, rfl⟩
      have hu := mem_rectBoard_iff.mp (val u).2
      let tNat : ℕ := ((val u).1.2 - 1).toNat / 2
      have ht_lt : tNat < len := by dsimp [tNat, len]; omega
      refine ⟨⟨tNat, ht_lt⟩, val.injective ?_⟩
      rw [hval_toAlpha ⟨tNat, ht_lt⟩]
      apply Subtype.ext; ext
      · dsimp [cell, tNat]; split_ifs <;> omega
      · dsimp [cell, tNat]; omega
    let e : pathGraph len ≃g G :=
      { toEquiv := Equiv.ofBijective toAlpha htoAlpha_bij
        map_rel_iff' := by
          intro t₁ t₂
          change G.Adj (toAlpha t₁) (toAlpha t₂) ↔ (pathGraph len).Adj t₁ t₂
          rw [hadj, knightGraph_adj, knightAdj_iff_cases, hval_toAlpha, hval_toAlpha, pathGraph_adj]
          dsimp [cell]
          split_ifs <;> omega }
    exact (e.isKWordRepresentable_iff 2).mp (SimpleGraph.isKWordRepresentable_pathGraph_two len)
  · let len : ℕ := n / 2
    let cell : Fin len → rectBoard 2 n := fun t ↦
      ⟨(if ((t : ℤ) + 1) % 2 = 0 then 2 else 1, 2 * (t : ℤ) + 2), by
        rw [mem_rectBoard_iff]
        have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
        have ht : (t.1 : ℤ) < n / 2 := Int.ofNat_lt.mpr t.isLt
        split_ifs <;> omega⟩
    have hcell_prop : ∀ t : Fin len,
        (cell t).1.2 % 2 = 0 ∧ ((cell t).1.1 + ((cell t).1.2 - 1) / 2) % 2 = 1 := by
      intro t
      have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
      dsimp [cell]
      split_ifs <;> omega
    have hcell_inj : Function.Injective cell := by
      intro t₁ t₂ h
      have h2 := congrArg (fun z : rectBoard 2 n ↦ z.1.2) h
      dsimp [cell] at h2
      ext; omega
    have hcell_mem : ∀ t : Fin len, cell t ∈ Set.range val :=
      fun t ↦ (hrange (cell t)).mp (hcell_prop t)
    let toAlpha : Fin len → α := fun t ↦ Classical.choose (hcell_mem t)
    have hval_toAlpha : ∀ t : Fin len, val (toAlpha t) = cell t :=
      fun t ↦ Classical.choose_spec (hcell_mem t)
    have htoAlpha_bij : Function.Bijective toAlpha := by
      refine ⟨fun t₁ t₂ h ↦ hcell_inj (by rw [← hval_toAlpha t₁, ← hval_toAlpha t₂, h]), fun u ↦ ?_⟩
      obtain ⟨hc_eq, hs_eq⟩ := (hrange (val u)).mpr ⟨u, rfl⟩
      have hu := mem_rectBoard_iff.mp (val u).2
      let tNat : ℕ := ((val u).1.2 - 1).toNat / 2
      have ht_lt : tNat < len := by dsimp [tNat, len]; omega
      refine ⟨⟨tNat, ht_lt⟩, val.injective ?_⟩
      rw [hval_toAlpha ⟨tNat, ht_lt⟩]
      apply Subtype.ext; ext
      · dsimp [cell, tNat]; split_ifs <;> omega
      · dsimp [cell, tNat]; omega
    let e : pathGraph len ≃g G :=
      { toEquiv := Equiv.ofBijective toAlpha htoAlpha_bij
        map_rel_iff' := by
          intro t₁ t₂
          change G.Adj (toAlpha t₁) (toAlpha t₂) ↔ (pathGraph len).Adj t₁ t₂
          rw [hadj, knightGraph_adj, knightAdj_iff_cases, hval_toAlpha, hval_toAlpha, pathGraph_adj]
          dsimp [cell]
          split_ifs <;> omega }
    exact (e.isKWordRepresentable_iff 2).mp (SimpleGraph.isKWordRepresentable_pathGraph_two len)
  · let len : ℕ := (n + 1) / 2
    let cell : Fin len → rectBoard 2 n := fun t ↦
      ⟨(if ((t : ℤ) + 0) % 2 = 0 then 2 else 1, 2 * (t : ℤ) + 1), by
        rw [mem_rectBoard_iff]
        have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
        have ht : (t.1 : ℤ) < (n + 1) / 2 := Int.ofNat_lt.mpr t.isLt
        split_ifs <;> omega⟩
    have hcell_prop : ∀ t : Fin len,
        (cell t).1.2 % 2 = 1 ∧ ((cell t).1.1 + ((cell t).1.2 - 1) / 2) % 2 = 0 := by
      intro t
      have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
      dsimp [cell]
      split_ifs <;> omega
    have hcell_inj : Function.Injective cell := by
      intro t₁ t₂ h
      have h2 := congrArg (fun z : rectBoard 2 n ↦ z.1.2) h
      dsimp [cell] at h2
      ext; omega
    have hcell_mem : ∀ t : Fin len, cell t ∈ Set.range val :=
      fun t ↦ (hrange (cell t)).mp (hcell_prop t)
    let toAlpha : Fin len → α := fun t ↦ Classical.choose (hcell_mem t)
    have hval_toAlpha : ∀ t : Fin len, val (toAlpha t) = cell t :=
      fun t ↦ Classical.choose_spec (hcell_mem t)
    have htoAlpha_bij : Function.Bijective toAlpha := by
      refine ⟨fun t₁ t₂ h ↦ hcell_inj (by rw [← hval_toAlpha t₁, ← hval_toAlpha t₂, h]), fun u ↦ ?_⟩
      obtain ⟨hc_eq, hs_eq⟩ := (hrange (val u)).mpr ⟨u, rfl⟩
      have hu := mem_rectBoard_iff.mp (val u).2
      let tNat : ℕ := ((val u).1.2 - 1).toNat / 2
      have ht_lt : tNat < len := by dsimp [tNat, len]; omega
      refine ⟨⟨tNat, ht_lt⟩, val.injective ?_⟩
      rw [hval_toAlpha ⟨tNat, ht_lt⟩]
      apply Subtype.ext; ext
      · dsimp [cell, tNat]; split_ifs <;> omega
      · dsimp [cell, tNat]; omega
    let e : pathGraph len ≃g G :=
      { toEquiv := Equiv.ofBijective toAlpha htoAlpha_bij
        map_rel_iff' := by
          intro t₁ t₂
          change G.Adj (toAlpha t₁) (toAlpha t₂) ↔ (pathGraph len).Adj t₁ t₂
          rw [hadj, knightGraph_adj, knightAdj_iff_cases, hval_toAlpha, hval_toAlpha, pathGraph_adj]
          dsimp [cell]
          split_ifs <;> omega }
    exact (e.isKWordRepresentable_iff 2).mp (SimpleGraph.isKWordRepresentable_pathGraph_two len)
  · let len : ℕ := (n + 1) / 2
    let cell : Fin len → rectBoard 2 n := fun t ↦
      ⟨(if ((t : ℤ) + 1) % 2 = 0 then 2 else 1, 2 * (t : ℤ) + 1), by
        rw [mem_rectBoard_iff]
        have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
        have ht : (t.1 : ℤ) < (n + 1) / 2 := Int.ofNat_lt.mpr t.isLt
        split_ifs <;> omega⟩
    have hcell_prop : ∀ t : Fin len,
        (cell t).1.2 % 2 = 1 ∧ ((cell t).1.1 + ((cell t).1.2 - 1) / 2) % 2 = 1 := by
      intro t
      have ht0 : (0 : ℤ) ≤ t.1 := Int.natCast_nonneg t.1
      dsimp [cell]
      split_ifs <;> omega
    have hcell_inj : Function.Injective cell := by
      intro t₁ t₂ h
      have h2 := congrArg (fun z : rectBoard 2 n ↦ z.1.2) h
      dsimp [cell] at h2
      ext; omega
    have hcell_mem : ∀ t : Fin len, cell t ∈ Set.range val :=
      fun t ↦ (hrange (cell t)).mp (hcell_prop t)
    let toAlpha : Fin len → α := fun t ↦ Classical.choose (hcell_mem t)
    have hval_toAlpha : ∀ t : Fin len, val (toAlpha t) = cell t :=
      fun t ↦ Classical.choose_spec (hcell_mem t)
    have htoAlpha_bij : Function.Bijective toAlpha := by
      refine ⟨fun t₁ t₂ h ↦ hcell_inj (by rw [← hval_toAlpha t₁, ← hval_toAlpha t₂, h]), fun u ↦ ?_⟩
      obtain ⟨hc_eq, hs_eq⟩ := (hrange (val u)).mpr ⟨u, rfl⟩
      have hu := mem_rectBoard_iff.mp (val u).2
      let tNat : ℕ := ((val u).1.2 - 1).toNat / 2
      have ht_lt : tNat < len := by dsimp [tNat, len]; omega
      refine ⟨⟨tNat, ht_lt⟩, val.injective ?_⟩
      rw [hval_toAlpha ⟨tNat, ht_lt⟩]
      apply Subtype.ext; ext
      · dsimp [cell, tNat]; split_ifs <;> omega
      · dsimp [cell, tNat]; omega
    let e : pathGraph len ≃g G :=
      { toEquiv := Equiv.ofBijective toAlpha htoAlpha_bij
        map_rel_iff' := by
          intro t₁ t₂
          change G.Adj (toAlpha t₁) (toAlpha t₂) ↔ (pathGraph len).Adj t₁ t₂
          rw [hadj, knightGraph_adj, knightAdj_iff_cases, hval_toAlpha, hval_toAlpha, pathGraph_adj]
          dsimp [cell]
          split_ifs <;> omega }
    exact (e.isKWordRepresentable_iff 2).mp (SimpleGraph.isKWordRepresentable_pathGraph_two len)

private lemma knightGraph_two_n_same_diag {n : ℕ} {u v : rectBoard 2 n}
    (hadj : (knightGraph (rectBoard 2 n)).Adj u v) :
    (u.1.1 + (u.1.2 - 1) / 2) % 2 = (v.1.1 + (v.1.2 - 1) / 2) % 2 := by
  rw [knightGraph_adj, knightAdj_iff_cases] at hadj
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  have hstep : (u.1.1 - v.1.1 = 1 ∨ u.1.1 - v.1.1 = -1) ∧
      (u.1.2 - v.1.2 = 2 ∨ u.1.2 - v.1.2 = -2) := by
    rcases hadj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
    all_goals omega
  rcases hstep with ⟨h1, h2 | h2⟩
  · have hcol : u.1.2 - 1 = (v.1.2 - 1) + 2 * 1 := by omega
    rw [hcol, Int.add_mul_ediv_left _ _ (by decide)]
    omega
  · have hcol : v.1.2 - 1 = (u.1.2 - 1) + 2 * 1 := by omega
    rw [hcol, Int.add_mul_ediv_left _ _ (by decide)]
    omega

/-- $\mathrm{Knight}_{2,n}$ decomposes into four disjoint paths and is therefore
$2$-word-representable for all $n \ge 0$ (`L828`). -/
theorem isKWordRepresentable_two_knightGraph_two_n (n : ℕ) :
    (knightGraph (rectBoard 2 n)).IsKWordRepresentable 2 := by
  let S_even : Set (rectBoard 2 n) := {u | u.1.2 % 2 = 0}
  have hno_col : ∀ u ∈ S_even, ∀ v ∉ S_even, ¬ (knightGraph (rectBoard 2 n)).Adj u v := by
    intro u hu v hv hadj
    rw [knightGraph_adj, knightAdj_iff_cases] at hadj
    have hu_b := mem_rectBoard_iff.mp u.2
    have hv_b := mem_rectBoard_iff.mp v.2
    have hu' : u.1.2 % 2 = 0 := hu
    have hv' : v.1.2 % 2 ≠ 0 := hv
    rcases hadj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;> omega
  refine SimpleGraph.IsKWordRepresentable.of_partition S_even hno_col le_rfl ?_ ?_
  · let T₁ : Set S_even := {u | (u.1.1.1 + (u.1.1.2 - 1) / 2) % 2 = 0}
    have hno_T₁ : ∀ u ∈ T₁, ∀ v ∉ T₁,
        ¬ ((knightGraph (rectBoard 2 n)).induce S_even).Adj u v := by
      intro u hu v hv hadj
      have hsame := knightGraph_two_n_same_diag (u := u.1) (v := v.1) (comap_adj.mp hadj)
      have hu' : (u.1.1.1 + (u.1.1.2 - 1) / 2) % 2 = 0 := hu
      have hv' : (v.1.1.1 + (v.1.1.2 - 1) / 2) % 2 ≠ 0 := hv
      omega
    refine SimpleGraph.IsKWordRepresentable.of_partition T₁ hno_T₁ le_rfl ?_ ?_
    · refine knightGraph_two_n_induce_isKWordRepresentable_two 0 0 (Or.inl rfl) (Or.inl rfl)
        (((knightGraph (rectBoard 2 n)).induce S_even).induce T₁)
        ⟨fun u ↦ u.1.1, fun u v h ↦ Subtype.ext (Subtype.ext h)⟩
        (fun u v ↦ by simp only [comap_adj]; rfl) ?_
      intro x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨hc, hs⟩
        exact ⟨⟨⟨x, hc⟩, hs⟩, rfl⟩
      · rintro ⟨⟨⟨u, hu⟩, hu'⟩, hx⟩
        change u = x at hx
        subst hx
        exact ⟨hu, hu'⟩
    · refine knightGraph_two_n_induce_isKWordRepresentable_two 0 1 (Or.inl rfl) (Or.inr rfl)
        (((knightGraph (rectBoard 2 n)).induce S_even).induce T₁ᶜ)
        ⟨fun u ↦ u.1.1, fun u v h ↦ Subtype.ext (Subtype.ext h)⟩
        (fun u v ↦ by simp only [comap_adj]; rfl) ?_
      intro x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨hc, hs⟩
        exact ⟨⟨⟨x, hc⟩, show (x.1.1 + (x.1.2 - 1) / 2) % 2 ≠ 0 by omega⟩, rfl⟩
      · rintro ⟨⟨⟨u, hu⟩, hu'⟩, hx⟩
        change u = x at hx
        subst hx
        have hu'' : (u.1.1 + (u.1.2 - 1) / 2) % 2 ≠ 0 := hu'
        exact ⟨hu, by omega⟩
  · let T₂ : Set (S_evenᶜ : Set (rectBoard 2 n)) := {u | (u.1.1.1 + (u.1.1.2 - 1) / 2) % 2 = 0}
    have hno_T₂ : ∀ u ∈ T₂, ∀ v ∉ T₂,
        ¬ ((knightGraph (rectBoard 2 n)).induce S_evenᶜ).Adj u v := by
      intro u hu v hv hadj
      have hsame := knightGraph_two_n_same_diag (u := u.1) (v := v.1) (comap_adj.mp hadj)
      have hu' : (u.1.1.1 + (u.1.1.2 - 1) / 2) % 2 = 0 := hu
      have hv' : (v.1.1.1 + (v.1.1.2 - 1) / 2) % 2 ≠ 0 := hv
      omega
    refine SimpleGraph.IsKWordRepresentable.of_partition T₂ hno_T₂ le_rfl ?_ ?_
    · refine knightGraph_two_n_induce_isKWordRepresentable_two 1 0 (Or.inr rfl) (Or.inl rfl)
        (((knightGraph (rectBoard 2 n)).induce S_evenᶜ).induce T₂)
        ⟨fun u ↦ u.1.1, fun u v h ↦ Subtype.ext (Subtype.ext h)⟩
        (fun u v ↦ by simp only [comap_adj]; rfl) ?_
      intro x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨hc, hs⟩
        exact ⟨⟨⟨x, show x.1.2 % 2 ≠ 0 by omega⟩, hs⟩, rfl⟩
      · rintro ⟨⟨⟨u, hu⟩, hu'⟩, hx⟩
        change u = x at hx
        subst hx
        have hu'' : u.1.2 % 2 ≠ 0 := hu
        exact ⟨by omega, hu'⟩
    · refine knightGraph_two_n_induce_isKWordRepresentable_two 1 1 (Or.inr rfl) (Or.inr rfl)
        (((knightGraph (rectBoard 2 n)).induce S_evenᶜ).induce T₂ᶜ)
        ⟨fun u ↦ u.1.1, fun u v h ↦ Subtype.ext (Subtype.ext h)⟩
        (fun u v ↦ by simp only [comap_adj]; rfl) ?_
      intro x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨hc, hs⟩
        exact ⟨⟨⟨x, show x.1.2 % 2 ≠ 0 by omega⟩,
          show (x.1.1 + (x.1.2 - 1) / 2) % 2 ≠ 0 by omega⟩, rfl⟩
      · rintro ⟨⟨⟨u, hu⟩, hu'⟩, hx⟩
        change u = x at hx
        subst hx
        have hu₁ : u.1.2 % 2 ≠ 0 := hu
        have hu₂ : (u.1.1 + (u.1.2 - 1) / 2) % 2 ≠ 0 := hu'
        exact ⟨by omega, by omega⟩

/-- $\mathcal{R}(\mathrm{Knight}_{2,n}) = 2$ for all $n \ge 1$ (`L828`, Table 3). -/
theorem repNumENat_knightGraph_two_n {n : ℕ} (hn : 1 ≤ n) :
    (knightGraph (rectBoard 2 n)).repNumENat = 2 := by
  let u : rectBoard 2 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 2 n := ⟨(2, 1), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    (isKWordRepresentable_two_knightGraph_two_n n) (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [knightGraph_adj, knightAdj_iff]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Knight}_{m,2}) = 2$ for all $m \ge 1$ (Table 3). -/
theorem repNumENat_knightGraph_m_two {m : ℕ} (hm : 1 ≤ m) :
    (knightGraph (rectBoard m 2)).repNumENat = 2 :=
  (repNumENat_knightGraph_comm m 2).trans (repNumENat_knightGraph_two_n hm)

/-! ### 4. Exact 2-representations of $\mathrm{Knight}_{3,3}$ and $\mathrm{Knight}_{3,4}$ -/

private def knightFinAdjBool (m n : ℕ) (u v : Fin m × Fin n) : Bool :=
  let dr := if u.1.1 ≤ v.1.1 then v.1.1 - u.1.1 else u.1.1 - v.1.1
  let dc := if u.2.1 ≤ v.2.1 then v.2.1 - u.2.1 else u.2.1 - v.2.1
  (dr == 1 && dc == 2) || (dr == 2 && dc == 1)

private lemma knightFinAdjBool_eq_true_iff {m n : ℕ} (u v : Fin m × Fin n) :
    knightFinAdjBool m n u v = true ↔
      (knightGraph (rectBoard m n)).Adj
        ((rectBoardEquivFin m n).symm u) ((rectBoardEquivFin m n).symm v) := by
  rw [knightGraph_adj, knightAdj_iff_cases, rectBoardEquivFin_symm_apply,
    rectBoardEquivFin_symm_apply]
  simp only [knightFinAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

private lemma isKWordRepresentable_two_knightGraph_of_finWord {m n : ℕ} (w : List (Fin m × Fin n))
    (hunif : ∀ v : Fin m × Fin n, w.count v = 2)
    (halt : ∀ a b : Fin m × Fin n, a ≠ b →
      (knightFinAdjBool m n a b = true ↔ w.AlternatesIn a b)) :
    (knightGraph (rectBoard m n)).IsKWordRepresentable 2 := by
  have hw_unif : w.IsKUniform 2 := List.isKUniform_iff_count.mpr hunif
  have hmem : ∀ v : Fin m × Fin n, v ∈ w :=
    fun v ↦ List.count_pos_iff.mp (by rw [hunif v]; omega)
  refine ⟨by omega, w.map (rectBoardEquivFin m n).symm,
    hw_unif.map_equiv (rectBoardEquivFin m n).symm, ?_⟩
  rw [SimpleGraph.wordRepresents_iff]
  refine ⟨fun u ↦ List.mem_map.mpr
      ⟨rectBoardEquivFin m n u, hmem _, (rectBoardEquivFin m n).symm_apply_apply u⟩, ?_⟩
  intro u v huv
  let a := rectBoardEquivFin m n u
  let b := rectBoardEquivFin m n v
  have hab : a ≠ b := fun h ↦ huv ((rectBoardEquivFin m n).injective h)
  have hu : (rectBoardEquivFin m n).symm a = u := (rectBoardEquivFin m n).symm_apply_apply u
  have hv : (rectBoardEquivFin m n).symm b = v := (rectBoardEquivFin m n).symm_apply_apply v
  rw [← hu, ← hv, ← knightFinAdjBool_eq_true_iff,
    List.alternatesIn_map_iff_of_injective (rectBoardEquivFin m n).symm.injective]
  exact halt a b hab

private def knight33Word : List (Fin 3 × Fin 3) :=
  [(1, 1), (1, 1), (0, 0), (2, 1), (1, 2), (0, 0), (2, 0), (1, 2), (0, 1),
   (2, 0), (2, 2), (0, 1), (1, 0), (2, 2), (0, 2), (1, 0), (2, 1), (0, 2)]

private def knight34Word : List (Fin 3 × Fin 4) :=
  [(0, 0), (2, 1), (1, 2), (0, 0), (2, 0), (1, 2), (0, 1), (2, 0), (1, 3),
   (2, 2), (0, 1), (1, 0), (0, 3), (2, 2), (1, 1), (0, 3), (2, 3), (1, 1),
   (0, 2), (2, 3), (1, 0), (2, 1), (0, 2), (1, 3)]

/-- $\mathrm{Knight}_{3,3}$ is $2$-word-representable via the $18$-letter word at `L830`. -/
theorem isKWordRepresentable_two_knightGraph_three_three :
    (knightGraph (rectBoard 3 3)).IsKWordRepresentable 2 :=
  isKWordRepresentable_two_knightGraph_of_finWord knight33Word (by decide) (by decide)

/-- $\mathcal{R}(\mathrm{Knight}_{3,3}) = 2$ (`L828`, Table 3). -/
theorem repNumENat_knightGraph_three_three :
    (knightGraph (rectBoard 3 3)).repNumENat = 2 := by
  let u : rectBoard 3 3 := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 3 3 := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    isKWordRepresentable_two_knightGraph_three_three (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [knightGraph_adj, knightAdj_iff]; simp [u, v]

/-- $\mathrm{Knight}_{3,4}$ is $2$-word-representable via the $24$-letter word at `L834-835`. -/
theorem isKWordRepresentable_two_knightGraph_three_four :
    (knightGraph (rectBoard 3 4)).IsKWordRepresentable 2 :=
  isKWordRepresentable_two_knightGraph_of_finWord knight34Word (by decide) (by decide)

/-- $\mathcal{R}(\mathrm{Knight}_{3,4}) = 2$ (`L837`, Table 3). -/
theorem repNumENat_knightGraph_three_four :
    (knightGraph (rectBoard 3 4)).repNumENat = 2 := by
  let u : rectBoard 3 4 := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 3 4 := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    isKWordRepresentable_two_knightGraph_three_four (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [knightGraph_adj, knightAdj_iff]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Knight}_{4,3}) = 2$ (Table 3). -/
theorem repNumENat_knightGraph_four_three :
    (knightGraph (rectBoard 4 3)).repNumENat = 2 :=
  (repNumENat_knightGraph_comm 4 3).trans repNumENat_knightGraph_three_four

/-! ### 5. Non-2-representability of $\mathrm{Knight}_{3,5}$, $\mathrm{Knight}_{4,4}$,
  and larger boards -/

private def kcell (m n : ℕ) (i j : ℤ)
    (h : (i, j) ∈ rectBoard m n := by rw [mem_rectBoard_iff]; omega) : rectBoard m n :=
  ⟨(i, j), h⟩

private lemma kcell_ne {m n : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    {h₁ : (i₁, j₁) ∈ rectBoard m n} {h₂ : (i₂, j₂) ∈ rectBoard m n}
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    kcell m n i₁ j₁ h₁ ≠ kcell m n i₂ j₂ h₂ := by
  intro h
  have hv := congrArg Subtype.val h
  simp only [kcell, Prod.mk.injEq] at hv
  omega

private lemma kcell_adj {m n : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    {h₁ : (i₁, j₁) ∈ rectBoard m n} {h₂ : (i₂, j₂) ∈ rectBoard m n}
    (hadj : (|i₁ - i₂| = 1 ∧ |j₁ - j₂| = 2) ∨ (|i₁ - i₂| = 2 ∧ |j₁ - j₂| = 1)) :
    (knightGraph (rectBoard m n)).Adj (kcell m n i₁ j₁ h₁) (kcell m n i₂ j₂ h₂) := by
  rw [knightGraph_adj, knightAdj_iff]
  exact hadj

private lemma kcell_not_adj {m n : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    {h₁ : (i₁, j₁) ∈ rectBoard m n} {h₂ : (i₂, j₂) ∈ rectBoard m n}
    (hnadj : ¬ ((|i₁ - i₂| = 1 ∧ |j₁ - j₂| = 2) ∨ (|i₁ - i₂| = 2 ∧ |j₁ - j₂| = 1))) :
    ¬ (knightGraph (rectBoard m n)).Adj (kcell m n i₁ j₁ h₁) (kcell m n i₂ j₂ h₂) := by
  rw [knightGraph_adj, knightAdj_iff]
  exact hnadj

/-- $\mathrm{Knight}_{3,5}$ is not $2$-word-representable (`L839-841`), witnessed by the
asteroidal triple `(1,1), (3,1), (1,5)` in the neighborhood of `(2,3)`. -/
theorem not_isKWordRepresentable_two_knightGraph_three_five :
    ¬ (knightGraph (rectBoard 3 5)).IsKWordRepresentable 2 := by
  let G := knightGraph (rectBoard 3 5)
  let v := kcell 3 5 2 3
  let a := kcell 3 5 1 1
  let b := kcell 3 5 3 1
  let c := kcell 3 5 1 5
  let x12 := kcell 3 5 1 2
  let x13 := kcell 3 5 1 3
  let x14 := kcell 3 5 1 4
  let x22 := kcell 3 5 2 2
  let x24 := kcell 3 5 2 4
  let x32 := kcell 3 5 3 2
  let x33 := kcell 3 5 3 3
  let x34 := kcell 3 5 3 4
  let p_ab : G.Walk a b :=
    SimpleGraph.Walk.cons (v := x32) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x24) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x12) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := b) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))
  let p_bc : G.Walk b c :=
    SimpleGraph.Walk.cons (v := x12) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x33) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x14) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := x22) (kcell_adj (by decide))
            (SimpleGraph.Walk.cons (v := x34) (kcell_adj (by decide))
              (SimpleGraph.Walk.cons (v := c) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))))
  let p_ca : G.Walk c a :=
    SimpleGraph.Walk.cons (v := x34) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x13) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x32) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := a) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))
  refine SimpleGraph.not_isKWordRepresentable_two_of_asteroidal_neighbor
    (v := v) (a := a) (b := b) (c := c)
    (kcell_ne (by decide)) (kcell_ne (by decide)) (kcell_ne (by decide))
    (kcell_adj (by decide)) (kcell_adj (by decide)) (kcell_adj (by decide))
    (kcell_not_adj (by decide)) (kcell_not_adj (by decide)) (kcell_not_adj (by decide))
    p_ab ?_ p_bc ?_ p_ca ?_
  · intro u hu
    simp only [p_ab, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩
  · intro u hu
    simp only [p_bc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩
  · intro u hu
    simp only [p_ca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩

/-- $\mathrm{Knight}_{4,4}$ is not $2$-word-representable (`L839-841`), witnessed by the
asteroidal triple `(1,1), (3,1), (4,2)` in the neighborhood of `(2,3)`. -/
theorem not_isKWordRepresentable_two_knightGraph_four_four :
    ¬ (knightGraph (rectBoard 4 4)).IsKWordRepresentable 2 := by
  let G := knightGraph (rectBoard 4 4)
  let v := kcell 4 4 2 3
  let a := kcell 4 4 1 1
  let b := kcell 4 4 3 1
  let c := kcell 4 4 4 2
  let x12 := kcell 4 4 1 2
  let x13 := kcell 4 4 1 3
  let x14 := kcell 4 4 1 4
  let x22 := kcell 4 4 2 2
  let x24 := kcell 4 4 2 4
  let x32 := kcell 4 4 3 2
  let x33 := kcell 4 4 3 3
  let x34 := kcell 4 4 3 4
  let p_ab : G.Walk a b :=
    SimpleGraph.Walk.cons (v := x32) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x24) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x12) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := b) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))
  let p_bc : G.Walk b c :=
    SimpleGraph.Walk.cons (v := x12) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x33) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x14) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := x22) (kcell_adj (by decide))
            (SimpleGraph.Walk.cons (v := x34) (kcell_adj (by decide))
              (SimpleGraph.Walk.cons (v := c) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))))
  let p_ca : G.Walk c a :=
    SimpleGraph.Walk.cons (v := x34) (kcell_adj (by decide))
      (SimpleGraph.Walk.cons (v := x13) (kcell_adj (by decide))
        (SimpleGraph.Walk.cons (v := x32) (kcell_adj (by decide))
          (SimpleGraph.Walk.cons (v := a) (kcell_adj (by decide)) SimpleGraph.Walk.nil)))
  refine SimpleGraph.not_isKWordRepresentable_two_of_asteroidal_neighbor
    (v := v) (a := a) (b := b) (c := c)
    (kcell_ne (by decide)) (kcell_ne (by decide)) (kcell_ne (by decide))
    (kcell_adj (by decide)) (kcell_adj (by decide)) (kcell_adj (by decide))
    (kcell_not_adj (by decide)) (kcell_not_adj (by decide)) (kcell_not_adj (by decide))
    p_ab ?_ p_bc ?_ p_ca ?_
  · intro u hu
    simp only [p_ab, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩
  · intro u hu
    simp only [p_bc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩
  · intro u hu
    simp only [p_ca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨kcell_ne (by decide), kcell_not_adj (by decide)⟩

/-- $\mathrm{Knight}_{m,n}$ is not $2$-word-representable for any $m \ge 3$ and $n \ge 5$
(`L839-841`). -/
theorem not_isKWordRepresentable_two_knightGraph_of_three_five {m n : ℕ}
    (hm : 3 ≤ m) (hn : 5 ≤ n) :
    ¬ (knightGraph (rectBoard m n)).IsKWordRepresentable 2 :=
  fun h ↦ not_isKWordRepresentable_two_knightGraph_three_five
    (h.of_embedding (knightGraphRectBoardEmbedding hm hn))

/-- $\mathrm{Knight}_{m,n}$ is not $2$-word-representable for any $m \ge 5$ and $n \ge 3$
(Table 3). -/
theorem not_isKWordRepresentable_two_knightGraph_of_five_three {m n : ℕ}
    (hm : 5 ≤ m) (hn : 3 ≤ n) :
    ¬ (knightGraph (rectBoard m n)).IsKWordRepresentable 2 :=
  fun h ↦ not_isKWordRepresentable_two_knightGraph_of_three_five hn hm
    (((knightGraphRectBoardSwapIso m n).isKWordRepresentable_iff 2).mp h)

/-- $\mathrm{Knight}_{m,n}$ is not $2$-word-representable for any $m \ge 4$ and $n \ge 4$
(`L839-841`). -/
theorem not_isKWordRepresentable_two_knightGraph_of_four_four {m n : ℕ}
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ¬ (knightGraph (rectBoard m n)).IsKWordRepresentable 2 :=
  fun h ↦ not_isKWordRepresentable_two_knightGraph_four_four
    (h.of_embedding (knightGraphRectBoardEmbedding hm hn))

/-- $\mathcal{R}(\mathrm{Knight}_{m,n}) \ge 3$ for all $m \ge 3$ and $n \ge 5$ (Table 3). -/
theorem three_le_repNumENat_knightGraph_of_three_five {m n : ℕ}
    (hm : 3 ≤ m) (hn : 5 ≤ n) :
    3 ≤ (knightGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_knightGraph_of_three_five hm hn)

/-- $\mathcal{R}(\mathrm{Knight}_{m,n}) \ge 3$ for all $m \ge 5$ and $n \ge 3$ (Table 3). -/
theorem three_le_repNumENat_knightGraph_of_five_three {m n : ℕ}
    (hm : 5 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (knightGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_knightGraph_of_five_three hm hn)

/-- $\mathcal{R}(\mathrm{Knight}_{m,n}) \ge 3$ for all $m \ge 4$ and $n \ge 4$ (Table 3). -/
theorem three_le_repNumENat_knightGraph_of_four_four {m n : ℕ}
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 ≤ (knightGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_knightGraph_of_four_four hm hn)

end Papers.arxiv_2609_22311

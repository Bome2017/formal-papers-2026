module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.VertexDiamCritical
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Johnson and Kneser Graph Preliminaries and Literature Results

This module formalizes Subsection 1.2 ("Johnson and Kneser graphs and related results from
literature") of Kratica, Čangalović, and Kovačević-Vujčić (`arXiv:2605.06837v1`) under standard
Lean axioms, establishing the metric, regularity, connectedness, diameter, independence-number,
and resolving-set preliminaries on canonical `SimpleGraph` carriers (`SimpleGraph.johnsonGraph`,
`SimpleGraph.kneserGraph`).

## Main declarations

- **Johnson graph properties**: `johnsonGraph_complIso_fin`, `dist_johnsonGraph_eq_sdiff`,
  `dist_johnsonGraph_compl_eq`, `isRegularOfDegree_johnsonGraph`,
  `diam_johnsonGraph_of_two_mul_le`.
- **Kneser graph regularity, connectedness, and $k = 2$ complement distance**:
  `isRegularOfDegree_kneserGraph`, `connected_kneserGraph`, `connected_kneserGraph_iff`,
  `connected_kneserGraph_fin_two_one`, `dist_kneserGraph_two_add_dist_johnsonGraph_two`.
- **Stahl's lemma, Valencia-Pabon & Vera distance/diameter, and Erdős–Ko–Rado**:
  `stahl_even_dist_inter_bound`, `stahl_odd_dist_inter_bound`,
  `dist_kneserGraph_eq_min_ceil`, `diam_kneserGraph_eq_ceil_add_one`,
  `diam_kneserGraph_fin_eq_ceil_add_one`, `diam_kneserGraph_eq_two`,
  `diam_kneserGraph_fin_three_one`, `three_le_diam_kneserGraph`, `indepNum_kneserGraph_fin`.
- **Bailey–Cameron resolving basis**:
  `floor_two_mul_add_one_div_three_eq_ceil`, `ceil_two_mul_div_three_eq`, `baileyCameronSet`,
  `baileyCameronSet_def`, `mem_baileyCameronSet_iff`, `card_baileyCameronSet`,
  `isMetricGenerator_johnsonGraph_two_baileyCameronSet`, `exists_mem_baileyCameronSet_disjoint`,
  `isMetricGenerator_kneserGraph_two_baileyCameronSet`.

## Source correspondence

Corresponds to `paper.tex`, Subsection 1.2 (lines 272–360) and
Eq. `\eqref{dbas}` in Section 3:
- Complement isomorphism (`paper.tex` lines 282–283): `johnsonGraph_complIso_fin`
  (via `SimpleGraph.johnsonGraphComplIso`).
- Property `\ref{distj}`: `dist_johnsonGraph_eq_sdiff`.
- Property `\ref{comp}`: `dist_johnsonGraph_compl_eq`.
- Regularity and diameter of $J_{n,k}$ (`paper.tex` lines 297–298):
  `isRegularOfDegree_johnsonGraph`, `diam_johnsonGraph_of_two_mul_le`.
- Regularity and connectedness of $K_{n,k}$ (`paper.tex` line 305):
  `isRegularOfDegree_kneserGraph`, `connected_kneserGraph`, `connected_kneserGraph_iff`,
  `connected_kneserGraph_fin_two_one`.
- Complement distance for $k = 2$ (`paper.tex` lines 306–309):
  `dist_kneserGraph_two_add_dist_johnsonGraph_two`.
- Equations `\eqref{diam1}`, `\eqref{diam2}`, and `Diam(K_{n,k}) \ge 3`:
  `diam_kneserGraph_eq_ceil_add_one`, `diam_kneserGraph_fin_eq_ceil_add_one`,
  `diam_kneserGraph_eq_two`, `diam_kneserGraph_fin_three_one`, `three_le_diam_kneserGraph`.
- Lemma `\ref{sta}` (Stahl 1976): `stahl_even_dist_inter_bound`, `stahl_odd_dist_inter_bound`.
- Equation `\eqref{dkn}` (Valencia-Pabon & Vera 2005): `dist_kneserGraph_eq_min_ceil`.
- Theorem `\ref{erd}` (Erdős–Ko–Rado): `indepNum_kneserGraph_fin`
  (via `SimpleGraph.indepNum_kneserGraph`).
- Eq. `\eqref{dbas}` and upper-bound resolving generator for Theorem `\ref{mjk}`
  (Bailey & Cameron 2011): `baileyCameronSet`, `card_baileyCameronSet`,
  `isMetricGenerator_johnsonGraph_two_baileyCameronSet`, `exists_mem_baileyCameronSet_disjoint`,
  `isMetricGenerator_kneserGraph_two_baileyCameronSet`.
- Modulo-3 identity (`paper.tex` line 360):
  `floor_two_mul_add_one_div_three_eq_ceil`, `ceil_two_mul_div_three_eq`.

## Formalization Notes

In Subsection 1.2 of `arXiv:2605.06837v1` (under the standing assumption $n > k \ge 1$ of
`paper.tex` line 274), two $k = 1$ boundary specializations require $k \ge 2$ (as later written
explicitly in Theorem `\ref{k3s}`):
1. `paper.tex` line 305 states that $K_{n,k}$ is connected only if $n > 2k$; at $(n, k) = (2, 1)$,
   $K_{2,1} \cong K_2$ is connected while $n = 2k$ (`connected_kneserGraph_fin_two_one`), whereas
   for $k \ge 2$ connectedness holds iff $n > 2k$ (`connected_kneserGraph_iff`).
2. `paper.tex` lines 317–320 (`\eqref{diam2}`) deduce $\mathrm{Diam}(K_{n,k}) = 2$ from
   `\eqref{diam1}` whenever $n \ge 3k - 1$; at $k = 1$, $n \ge 3$, `\eqref{diam1}` yields
   $\lceil 0 / (n - 2) \rceil + 1 = 1 \ne 2$ (`diam_kneserGraph_fin_three_one`), and
   $\mathrm{Diam}(K_{n,k}) = 2$ holds sharply for $k \ge 2$ (`diam_kneserGraph_eq_two`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

/-! ### 1. Johnson Graph Metric, Complement, Regularity, and Diameter -/

section JohnsonPrelim

/-- Complement isomorphism between the Johnson graphs on `k`-subsets and `(n - k)`-subsets of
`Fin n` when `k ≤ n`. -/
def johnsonGraph_complIso_fin {n k : ℕ} (hk : k ≤ n) :
    SimpleGraph.johnsonGraph (Fin n) k ≃g SimpleGraph.johnsonGraph (Fin n) (n - k) where
  toEquiv := (SimpleGraph.johnsonGraphComplIso (V := Fin n) (r := k)
    (by simpa using hk)).toEquiv.trans
    ⟨fun A ↦ ⟨A.1, by rw [A.2, Fintype.card_fin]⟩,
     fun B ↦ ⟨B.1, by rw [B.2, Fintype.card_fin]⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  map_rel_iff' {A B} := by
    have h := (SimpleGraph.johnsonGraphComplIso (V := Fin n) (r := k)
      (by simpa using hk)).map_rel_iff' (a := A) (b := B)
    simpa [SimpleGraph.johnsonGraph_adj] using h

/-- Distance in `SimpleGraph.johnsonGraph V k` equals the symmetric difference cardinalities
`(A.1 \ B.1).card = (B.1 \ A.1).card = k - (A.1 ∩ B.1).card`. -/
theorem dist_johnsonGraph_eq_sdiff {V : Type*} [DecidableEq V] {k : ℕ}
    (A B : {s : Finset V // s.card = k}) :
    (SimpleGraph.johnsonGraph V k).dist A B = (A.1 \ B.1).card ∧
      (A.1 \ B.1).card = (B.1 \ A.1).card ∧
      (B.1 \ A.1).card = k - (A.1 ∩ B.1).card := by
  have h1 := Finset.card_sdiff_add_card_inter A.1 B.1
  have h2 := Finset.card_sdiff_add_card_inter B.1 A.1
  rw [A.2] at h1
  rw [B.2, Finset.inter_comm B.1 A.1] at h2
  rw [SimpleGraph.dist_johnsonGraph]
  omega

/-- Complement distance formula for the Johnson graph when `Fintype.card V = 2 * k`. -/
theorem dist_johnsonGraph_compl_eq {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k) (A B : {s : Finset V // s.card = k}) :
    (SimpleGraph.johnsonGraph V k).dist
        ⟨A.1ᶜ, by rw [Finset.card_compl, A.2, hcard]; omega⟩ B =
      k - (SimpleGraph.johnsonGraph V k).dist A B ∧
    k - (SimpleGraph.johnsonGraph V k).dist A B = (A.1 ∩ B.1).card := by
  have hinter : (A.1ᶜ ∩ B.1).card = (B.1 \ A.1).card := by
    rw [Finset.inter_comm, ← Finset.sdiff_eq_inter_compl]
  have hle : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  have hsub := Finset.card_sdiff_add_card_inter B.1 A.1
  rw [B.2, Finset.inter_comm B.1 A.1] at hsub
  rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph]
  dsimp only
  rw [hinter]
  omega

/-- The Johnson graph on `k`-subsets of `V` is `k * (Fintype.card V - k)`-regular. -/
theorem isRegularOfDegree_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (SimpleGraph.johnsonGraph V k).IsRegularOfDegree (k * (Fintype.card V - k)) := by
  intro A
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hempty : (SimpleGraph.johnsonGraph V 0).neighborFinset A = ∅ := by
      ext B; simp
    rw [hempty, Finset.card_empty, zero_mul]
  · let f : (A.1 : Finset V) × (A.1ᶜ : Finset V) → {s : Finset V // s.card = k} :=
      fun p ↦ ⟨insert p.2.1 (A.1.erase p.1.1), by
        have hnot : p.2.1 ∉ A.1.erase p.1.1 := fun h ↦
          Finset.mem_compl.mp p.2.2 (Finset.erase_subset _ _ h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem p.1.2, A.2]
        omega⟩
    have hf_inj : Function.Injective f := by
      intro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
      have hval : insert b₁ (A.1.erase a₁) = insert b₂ (A.1.erase a₂) :=
        congrArg Subtype.val heq
      have hb₁c : b₁ ∉ A.1 := Finset.mem_compl.mp hb₁
      have hb_eq : b₁ = b₂ := by
        rcases Finset.mem_insert.mp (hval ▸ Finset.mem_insert_self b₁ _) with h | h
        · exact h
        · exact (hb₁c (Finset.erase_subset _ _ h)).elim
      subst hb_eq
      have ha₁_not : a₁ ∉ insert b₁ (A.1.erase a₂) := by
        rw [← hval, Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨hne, _⟩)
        · exact hb₁c (h ▸ ha₁)
        · exact hne rfl
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        exact ha₁_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, ha₁⟩))
      subst ha_eq; rfl
    have hbij : (Finset.univ : Finset ((A.1 : Finset V) × (A.1ᶜ : Finset V))).image f =
        (SimpleGraph.johnsonGraph V k).neighborFinset A := by
      ext B
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
        SimpleGraph.johnsonGraph_adj]
      constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
        have hbc : b ∉ A.1 := Finset.mem_compl.mp hb
        have hinter : A.1 ∩ insert b (A.1.erase a) = A.1.erase a := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hxA, h⟩ ↦ h.elim (fun h' ↦ (hbc (h' ▸ hxA)).elim) id,
            fun ⟨hne, hxA⟩ ↦ ⟨hxA, Or.inr ⟨hne, hxA⟩⟩⟩
        dsimp only [f]
        rw [hinter, Finset.card_erase_of_mem ha, A.2]
        omega
      · intro hinter
        have ha_card : (A.1 \ B.1).card = 1 := by
          have h := Finset.card_sdiff_add_card_inter A.1 B.1; rw [A.2] at h; omega
        have hb_card : (B.1 \ A.1).card = 1 := by
          have h := Finset.card_sdiff_add_card_inter B.1 A.1
          rw [B.2, Finset.inter_comm] at h; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ha_card
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hb_card
        have haA : a ∈ A.1 := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
        have haB : a ∉ B.1 := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
        have hbB : b ∈ B.1 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
        have hbA : b ∉ A.1 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).2
        refine ⟨(⟨a, haA⟩, ⟨b, Finset.mem_compl.mpr hbA⟩), Subtype.ext ?_⟩
        ext x
        simp only [f, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxa, hxA⟩)
          · exact hbB
          · by_contra hxB
            have hxmem : x ∈ A.1 \ B.1 := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
            rw [ha, Finset.mem_singleton] at hxmem; exact hxa hxmem
        · intro hxB
          by_cases hxb : x = b
          · exact Or.inl hxb
          · refine Or.inr ⟨fun hxa ↦ haB (hxa ▸ hxB), ?_⟩
            by_contra hnx
            have hxmem : x ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hxB, hnx⟩
            rw [hb, Finset.mem_singleton] at hxmem; exact hxb hxmem
    rw [← hbij, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl, A.2]

/-- When `2 * k ≤ Fintype.card V`, the diameter of `SimpleGraph.johnsonGraph V k` equals `k`. -/
theorem diam_johnsonGraph_of_two_mul_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hn : 2 * k ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V k).diam = k := by
  rw [SimpleGraph.diam_johnsonGraph (by omega)]
  omega

end JohnsonPrelim

/-! ### 2. Kneser Graph Regularity, Connectedness, and Complement Distance -/

section KneserPrelim

/-- The Kneser graph on `k`-subsets of `V` is `(Fintype.card V - k).choose k`-regular whenever
`1 ≤ k`. -/
theorem isRegularOfDegree_kneserGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) :
    (SimpleGraph.kneserGraph V k).IsRegularOfDegree ((Fintype.card V - k).choose k) := by
  intro A
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let emb : (A.1ᶜ.powersetCard k) ↪ {s : Finset V // s.card = k} :=
    ⟨fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun s t h ↦
      Subtype.ext (Subtype.mk.inj h)⟩
  have hbij : (Finset.univ : Finset (A.1ᶜ.powersetCard k)).map emb =
      (SimpleGraph.kneserGraph V k).neighborFinset A := by
    ext B
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists,
      Finset.mem_powersetCard, SimpleGraph.mem_neighborFinset,
      SimpleGraph.kneserGraph_adj_iff_disjoint hk1]
    constructor
    · rintro ⟨s, ⟨hs, _⟩, rfl⟩
      exact Finset.disjoint_left.mpr fun x hxA hxs ↦ Finset.mem_compl.mp (hs hxs) hxA
    · intro hdisj
      refine ⟨B.1, ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj, B.2⟩, Subtype.ext rfl⟩
  rw [← hbij, Finset.card_map, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_compl, A.2]

/-- The Kneser graph on `k`-subsets of `V` is connected whenever `1 ≤ k` and
`2 * k < Fintype.card V`. -/
theorem connected_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) :
    (SimpleGraph.kneserGraph V k).Connected := by
  classical
  have hk_le : k ≤ Fintype.card V := by omega
  obtain ⟨A₀, -, hA₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk_le)
  have hadj_j : ∀ {X Y : {s : Finset V // s.card = k}},
      (SimpleGraph.johnsonGraph V k).Adj X Y → (SimpleGraph.kneserGraph V k).Reachable X Y := by
    intro X Y hXY
    rw [SimpleGraph.johnsonGraph_adj_iff_card_union] at hXY
    have hc : k ≤ (Finset.univ \ (X.1 ∪ Y.1)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hXY]
      omega
    obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hc
    let C : {s : Finset V // s.card = k} := ⟨C₀, hC₀_card⟩
    have h1 : (SimpleGraph.kneserGraph V k).Adj X C :=
      (SimpleGraph.kneserGraph_adj_iff_disjoint hk X C).mpr <|
        Finset.disjoint_left.mpr fun z hzX hzC ↦
          (Finset.mem_sdiff.mp (hC₀_sub hzC)).2 (Finset.mem_union_left _ hzX)
    have h2 : (SimpleGraph.kneserGraph V k).Adj C Y :=
      (SimpleGraph.kneserGraph_adj_iff_disjoint hk C Y).mpr <|
        Finset.disjoint_left.mpr fun z hzC hzY ↦
          (Finset.mem_sdiff.mp (hC₀_sub hzC)).2 (Finset.mem_union_right _ hzY)
    exact h1.reachable.trans h2.reachable
  have hpre : (SimpleGraph.kneserGraph V k).Preconnected := fun A B ↦ by
    obtain ⟨w⟩ := (SimpleGraph.connected_johnsonGraph hk_le).preconnected A B
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons X Y Z hXY _ ih => exact (hadj_j hXY).trans ih
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨A₀, hA₀⟩⟩
  exact ⟨hpre⟩

/-- For `2 ≤ k` and `k < Fintype.card V`, `SimpleGraph.kneserGraph V k` is connected if and only
if `2 * k < Fintype.card V`. -/
theorem connected_kneserGraph_iff {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : k < Fintype.card V) :
    (SimpleGraph.kneserGraph V k).Connected ↔ 2 * k < Fintype.card V := by
  classical
  refine ⟨fun hconn ↦ ?_, connected_kneserGraph (by omega)⟩
  by_contra hnot
  have hle : Fintype.card V ≤ 2 * k := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hbot : SimpleGraph.kneserGraph V k = ⊥ :=
      SimpleGraph.kneserGraph_eq_bot_of_card_lt_two_mul hlt
    have hchoose : 3 ≤ (Fintype.card V).choose k := by
      have h1 : (k + 1).choose k ≤ (Fintype.card V).choose k := Nat.choose_le_choose k hkn
      have h2 : (k + 1).choose k = k + 1 := by simp
      omega
    have hnt : Nontrivial {s : Finset V // s.card = k} :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [SimpleGraph.card_finset_card_eq]; omega)
    rw [hbot] at hconn
    exact SimpleGraph.not_connected_bot hconn
  · obtain ⟨A⟩ := hconn.nonempty
    let Ac : {s : Finset V // s.card = k} := ⟨A.1ᶜ, by rw [Finset.card_compl, A.2, heq]; omega⟩
    have hcard_ge : 6 ≤ Fintype.card {s : Finset V // s.card = k} := by
      rw [SimpleGraph.card_finset_card_eq, heq]
      have hstep : ∀ m, 2 ≤ m → 6 ≤ (2 * m).choose m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have h1 : (2 * m).choose m ≤ (2 * m + 1).choose m := Nat.choose_le_choose m (by omega)
          have h2 : (2 * m + 1).choose m ≤ (2 * m + 2).choose (m + 1) := by
            rw [Nat.choose_succ_succ (2 * m + 1) m]; exact Nat.le_add_right _ _
          have hmul : 2 * (m + 1) = 2 * m + 2 := by omega
          exact ih.trans (h1.trans (hmul ▸ h2))
      exact hstep k hk
    have hne_pair : ({A, Ac} : Finset {s : Finset V // s.card = k}).card ≤ 2 := Finset.card_le_two
    obtain ⟨B, hBnot⟩ : ∃ B : {s : Finset V // s.card = k}, B ∉ ({A, Ac} : Finset _) := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset _) ⊆ {A, Ac} := fun B _ ↦ hall B
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_univ] at hcard_le; omega
    obtain ⟨w⟩ := hconn A B
    have hwalk_mem : ∀ {X Y : {s : Finset V // s.card = k}},
        (SimpleGraph.kneserGraph V k).Walk X Y → X ∈ ({A, Ac} : Finset _) →
        Y ∈ ({A, Ac} : Finset _) := by
      intro X Y p
      induction p with
      | nil => exact id
      | @cons X Y Z hXY _ ih =>
        intro hX
        apply ih
        have hcompl : ∀ {U W : {s : Finset V // s.card = k}},
            Disjoint U.1 W.1 → W.1 = U.1ᶜ := fun {U W} hd ↦
          Finset.eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_left.mpr hd)
            (by rw [Finset.card_compl, U.2, W.2, heq]; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX ⊢
        rcases hX with rfl | rfl
        · exact Or.inr (Subtype.ext (hcompl hXY.2))
        · exact Or.inl (Subtype.ext ((hcompl hXY.2).trans (compl_compl A.1)))
    exact hBnot (hwalk_mem w (Finset.mem_insert_self _ _))

/-- Boundary counterexample at `(n, k) = (2, 1)` (`n > k ≥ 1`, `n = 2 * k`):
`SimpleGraph.kneserGraph (Fin 2) 1` is connected even though `¬ (2 * 1 < 2)`, showing why `2 ≤ k`
is required for the necessity of `2 * k < n` in `connected_kneserGraph_iff`. -/
theorem connected_kneserGraph_fin_two_one :
    (SimpleGraph.kneserGraph (Fin 2) 1).Connected :=
  (SimpleGraph.kneserGraphOneIsoTop (Fin 2)).symm.connected_iff.mp
    SimpleGraph.connected_top

/-- For `5 ≤ Fintype.card V` and distinct `2`-subsets `A ≠ B`, the Kneser and Johnson distances
satisfy `d_K(A, B) = 3 - d_J(A, B)`. -/
theorem dist_kneserGraph_two_add_dist_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) {A B : {s : Finset V // s.card = 2}} (hne : A ≠ B) :
    (SimpleGraph.kneserGraph V 2).dist A B = 3 - (SimpleGraph.johnsonGraph V 2).dist A B := by
  have hediam : (SimpleGraph.kneserGraph V 2).ediam = 2 :=
    SimpleGraph.ediam_kneserGraph_eq_two (by omega) (by omega)
  by_cases hdisj : Disjoint A.1 B.1
  · have hdK : (SimpleGraph.kneserGraph V 2).dist A B = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr
        ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A B).mpr hdisj)
    have hinter : (A.1 ∩ B.1).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
    rw [hdK, SimpleGraph.dist_johnsonGraph, hinter]
  · have hadj_K : ¬ (SimpleGraph.kneserGraph V 2).Adj A B := fun h ↦ hdisj h.2
    have hdist_gt : 1 < (SimpleGraph.kneserGraph V 2).dist A B :=
      (connected_kneserGraph (by omega) (by omega)).one_lt_dist_of_ne_of_not_adj hne hadj_K
    have hediam_ne : (SimpleGraph.kneserGraph V 2).ediam ≠ ⊤ := by
      rw [hediam]; exact ENat.natCast_ne_top 2
    have hdist_le : (SimpleGraph.kneserGraph V 2).dist A B ≤ 2 := by
      have hdiam : (SimpleGraph.kneserGraph V 2).diam = 2 := by
        rw [SimpleGraph.diam, hediam, ENat.toNat_ofNat]
      calc (SimpleGraph.kneserGraph V 2).dist A B
          ≤ (SimpleGraph.kneserGraph V 2).diam := SimpleGraph.dist_le_diam hediam_ne
        _ = 2 := hdiam
    have hdK : (SimpleGraph.kneserGraph V 2).dist A B = 2 := by omega
    have hpos : 0 < (A.1 ∩ B.1).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
    have hlt2 : (A.1 ∩ B.1).card < 2 := by
      by_contra hge
      have hle2 : (A.1 ∩ B.1).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have heq2 : (A.1 ∩ B.1).card = 2 := by omega
      have hA : A.1 ∩ B.1 = A.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq2, A.2])
      have hB : A.1 ∩ B.1 = B.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq2, B.2])
      exact hne (Subtype.ext (hA.symm.trans hB))
    have hinter : (A.1 ∩ B.1).card = 1 := by omega
    rw [hdK, SimpleGraph.dist_johnsonGraph, hinter]

end KneserPrelim

/-! ### 3. Stahl's Lemma, Valencia-Pabon & Vera Distance/Diameter, and Erdős–Ko–Rado -/

section KneserDistanceAndDiameter

private lemma card_inter_le_of_walk_two_step {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {C D B : {s : Finset V // s.card = k}}
    (hCD : (SimpleGraph.kneserGraph V k).Adj C D)
    (hDB : (SimpleGraph.kneserGraph V k).Adj D B) :
    (C.1 \ B.1).card ≤ Fintype.card V - 2 * k := by
  have hdisj_CD : Disjoint C.1 D.1 := hCD.2
  have hdisj_DB : Disjoint B.1 D.1 := hDB.2.symm
  have hsub : C.1 \ B.1 ⊆ (B.1 ∪ D.1)ᶜ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_compl, Finset.mem_union]
    rintro (hxB | hxD)
    · exact hx.2 hxB
    · exact Finset.disjoint_left.mp hdisj_CD hx.1 hxD
  have hunion : (B.1 ∪ D.1).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj_DB, B.2, D.2, two_mul]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl, hunion] at hle
  exact hle

private lemma stahl_even_walk_bound {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    ∀ (p : ℕ) {A B : {s : Finset V // s.card = k}}
      (w : (SimpleGraph.kneserGraph V k).Walk A B),
      w.length = 2 * p →
      (k : ℤ) * (2 * p + 1) - (p : ℤ) * Fintype.card V ≤ ((A.1 ∩ B.1).card : ℤ)
  | 0, A, B, w, hw => by
    obtain rfl : A = B := SimpleGraph.Walk.eq_of_length_eq_zero hw
    rw [Finset.inter_self, A.2]; norm_num
  | p + 1, A, B, w, hw => by
    have hlen : 2 ≤ w.length := by omega
    let D := w.getVert (2 * p + 1)
    let C := w.getVert (2 * p)
    let w₁ : (SimpleGraph.kneserGraph V k).Walk A C := w.take (2 * p)
    have hw₁_len : w₁.length = 2 * p := by rw [SimpleGraph.Walk.take_length, hw]; omega
    have ih := stahl_even_walk_bound p w₁ hw₁_len
    have hCD : (SimpleGraph.kneserGraph V k).Adj C D := w.adj_getVert_succ (by omega)
    have hDB : (SimpleGraph.kneserGraph V k).Adj D B := by
      have heq : w.getVert (2 * p + 2) = B := by
        have hlen' : 2 * p + 2 = w.length := by omega
        rw [hlen', SimpleGraph.Walk.getVert_length]
      rw [← heq]; exact w.adj_getVert_succ (by omega)
    have hCB_le := card_inter_le_of_walk_two_step hCD hDB
    have hsub : A.1 ∩ C.1 ⊆ (A.1 ∩ B.1) ∪ (C.1 \ B.1) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxB : x ∈ B.1 <;> [exact Or.inl ⟨hx.1, hxB⟩; exact Or.inr ⟨hx.2, hxB⟩]
    have hAC_le : (A.1 ∩ C.1).card ≤ (A.1 ∩ B.1).card + (C.1 \ B.1).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2k_le : 2 * k ≤ Fintype.card V := by
      have hunion : (C.1 ∪ D.1).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hCD.2, C.2, D.2, two_mul]
      exact hunion ▸ Finset.card_le_univ _
    have hring1 : (k : ℤ) * (2 * ((p : ℤ) + 1) + 1) = (k : ℤ) * (2 * p + 1) + 2 * k := by ring
    have hring2 : ((p : ℤ) + 1) * Fintype.card V = (p : ℤ) * Fintype.card V + Fintype.card V := by
      ring
    push_cast at ih ⊢
    omega

/-- Stahl's even-distance intersection bound for Kneser graphs: when `1 ≤ k`,
`2 * k < Fintype.card V`, and `d_K(A, B) = 2 * p`, we have
`|A ∩ B| ≥ k * (2 * p + 1) - p * Fintype.card V` over `ℤ`. -/
theorem stahl_even_dist_inter_bound {V : Type*} [Fintype V] [DecidableEq V] {k p : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) {A B : {s : Finset V // s.card = k}}
    (hd : (SimpleGraph.kneserGraph V k).dist A B = 2 * p) :
    (k : ℤ) * (2 * p + 1) - (p : ℤ) * Fintype.card V ≤ ((A.1 ∩ B.1).card : ℤ) := by
  obtain ⟨w, hw⟩ := (connected_kneserGraph hk hn).exists_walk_length_eq_dist A B
  exact stahl_even_walk_bound p w (hw.trans hd)

/-- Stahl's odd-distance intersection bound for Kneser graphs: when `1 ≤ k`,
`2 * k < Fintype.card V`, and `d_K(A, B) = 2 * p + 1`, we have
`|A ∩ B| ≤ p * (Fintype.card V - 2 * k)`. -/
theorem stahl_odd_dist_inter_bound {V : Type*} [Fintype V] [DecidableEq V] {k p : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) {A B : {s : Finset V // s.card = k}}
    (hd : (SimpleGraph.kneserGraph V k).dist A B = 2 * p + 1) :
    (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k) := by
  obtain ⟨w, hw⟩ := (connected_kneserGraph hk hn).exists_walk_length_eq_dist A B
  have hlen : w.length = 2 * p + 1 := hw.trans hd
  cases w with
  | nil => simp at hlen
  | @cons A C B hAC w' =>
    simp only [SimpleGraph.Walk.length_cons] at hlen
    have heven := stahl_even_walk_bound p w' (by omega)
    have hsub : A.1 ∩ B.1 ⊆ B.1 \ C.1 := fun x hx ↦ by
      rw [Finset.mem_inter] at hx
      exact Finset.mem_sdiff.mpr ⟨hx.2, fun hxC ↦ Finset.disjoint_left.mp hAC.2 hx.1 hxC⟩
    have hdiff : (B.1 \ C.1).card = k - (C.1 ∩ B.1).card := by
      have h := Finset.card_sdiff_add_card_inter B.1 C.1
      rw [B.2, Finset.inter_comm B.1 C.1] at h; omega
    have hle := Finset.card_le_card hsub
    have hinter_le : (C.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq C.2
    have hring1 : (k : ℤ) * (2 * p + 1) = 2 * (p : ℤ) * k + k := by ring
    have hring2 : (p : ℤ) * ((Fintype.card V : ℤ) - 2 * k) =
        (p : ℤ) * Fintype.card V - 2 * (p : ℤ) * k := by ring
    have hbound : ((A.1 ∩ B.1).card : ℤ) ≤ (p : ℤ) * ((Fintype.card V : ℤ) - 2 * k) := by
      omega
    have hcast : ((p * (Fintype.card V - 2 * k) : ℕ) : ℤ) =
        (p : ℤ) * ((Fintype.card V : ℤ) - 2 * k) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    exact_mod_cast hbound.trans_eq hcast.symm

private lemma ceil_nat_div_eq {a b : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  refine Nat.eq_iff_le_and_ge.mpr ⟨Nat.ceil_le.mpr ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hle : a ≤ ((a + b - 1) / b) * b := by
      have hmul : (a + b - 1) / b * b + (a + b - 1) % b = a + b - 1 := by
        simpa [mul_comm] using hdiv
      omega
    exact_mod_cast hle
  · by_contra hlt
    have hle : ⌈(a : ℚ) / b⌉₊ + 1 ≤ (a + b - 1) / b := by omega
    have hmul : (⌈(a : ℚ) / b⌉₊ + 1) * b ≤ a + b - 1 := by
      calc (⌈(a : ℚ) / b⌉₊ + 1) * b ≤ ((a + b - 1) / b) * b :=
            Nat.mul_le_mul_right b hle
        _ ≤ a + b - 1 := Nat.div_mul_le_self _ _
    have hmul' : ⌈(a : ℚ) / b⌉₊ * b + b ≤ (⌈(a : ℚ) / b⌉₊ + 1) * b := by
      rw [Nat.add_one_mul]
    have hceil : (a : ℚ) / b ≤ ⌈(a : ℚ) / b⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at hceil
    have hceil_nat : a ≤ ⌈(a : ℚ) / b⌉₊ * b := by exact_mod_cast hceil
    omega

private lemma ceil_nat_div_le_iff {a b p : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / b⌉₊ ≤ p ↔ a ≤ p * b := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  norm_cast

private lemma exists_kneser_two_step {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V)
    (A B : {s : Finset V // s.card = k}) :
    ∃ C : {s : Finset V // s.card = k},
      (SimpleGraph.kneserGraph V k).dist A C ≤ 2 ∧
      (C.1 ∩ B.1).card = min k ((A.1 ∩ B.1).card + (Fintype.card V - 2 * k)) := by
  set r := Fintype.card V - 2 * k
  set s := (A.1 ∩ B.1).card
  set m := min r (k - s)
  have hm_r : m ≤ r := min_le_left _ _
  have hm_ks : m ≤ k - s := min_le_right _ _
  have hs_le : s ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  have hBA_card : (B.1 \ A.1).card = k - s := by
    have h := Finset.card_sdiff_add_card_inter B.1 A.1
    rw [B.2, Finset.inter_comm B.1 A.1] at h; omega
  have hAB_card : (A.1 \ B.1).card = k - s := by
    have h := Finset.card_sdiff_add_card_inter A.1 B.1
    rw [A.2] at h; omega
  obtain ⟨U, hUsub, hUcard⟩ := (B.1 \ A.1).exists_subset_card_eq (hBA_card.symm ▸ hm_ks)
  obtain ⟨R, hRsub, hRcard⟩ := (A.1 \ B.1).exists_subset_card_eq (n := (k - s) - m) (by omega)
  let C₀ : Finset V := (A.1 ∩ B.1) ∪ R ∪ U
  have hdisj_IR : Disjoint (A.1 ∩ B.1) R := Finset.disjoint_left.mpr fun x hxI hxR ↦
    (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_inter.mp hxI).2
  have hdisj_IU : Disjoint ((A.1 ∩ B.1) ∪ R) U := Finset.disjoint_left.mpr fun x hx hxU ↦ by
    have hxA : x ∈ A.1 := by
      rcases Finset.mem_union.mp hx with hxI | hxR
      · exact (Finset.mem_inter.mp hxI).1
      · exact (Finset.mem_sdiff.mp (hRsub hxR)).1
    exact (Finset.mem_sdiff.mp (hUsub hxU)).2 hxA
  have hC₀_card : C₀.card = k := by
    dsimp only [C₀]
    rw [Finset.card_union_of_disjoint hdisj_IU, Finset.card_union_of_disjoint hdisj_IR,
      hRcard, hUcard]
    change s + (k - s - m) + m = k
    omega
  let C : {s : Finset V // s.card = k} := ⟨C₀, hC₀_card⟩
  have hAC_union : A.1 ∪ C₀ = A.1 ∪ U := by
    ext x
    simp only [C₀, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (hxA | ((⟨hxA, _⟩ | hxR) | hxU))
      · exact Or.inl hxA
      · exact Or.inl hxA
      · exact Or.inl (Finset.mem_sdiff.mp (hRsub hxR)).1
      · exact Or.inr hxU
    · rintro (hxA | hxU)
      · exact Or.inl hxA
      · exact Or.inr (Or.inr hxU)
  have hdisj_AU : Disjoint A.1 U := Finset.disjoint_left.mpr fun x hxA hxU ↦
    (Finset.mem_sdiff.mp (hUsub hxU)).2 hxA
  have hAC_card : (A.1 ∪ C₀).card = k + m := by
    rw [hAC_union, Finset.card_union_of_disjoint hdisj_AU, A.2, hUcard]
  have hrem_card : k ≤ (Finset.univ \ (A.1 ∪ C₀)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hAC_card]
    omega
  obtain ⟨D₀, hD₀_sub, hD₀_card⟩ := Finset.exists_subset_card_eq hrem_card
  let D : {s : Finset V // s.card = k} := ⟨D₀, hD₀_card⟩
  have hAD : (SimpleGraph.kneserGraph V k).Adj A D :=
    (SimpleGraph.kneserGraph_adj_iff_disjoint hk A D).mpr <|
      Finset.disjoint_left.mpr fun x hxA hxD ↦
        (Finset.mem_sdiff.mp (hD₀_sub hxD)).2 (Finset.mem_union_left _ hxA)
  have hDC : (SimpleGraph.kneserGraph V k).Adj D C :=
    (SimpleGraph.kneserGraph_adj_iff_disjoint hk D C).mpr <|
      Finset.disjoint_left.mpr fun x hxD hxC ↦
        (Finset.mem_sdiff.mp (hD₀_sub hxD)).2 (Finset.mem_union_right _ hxC)
  have hdist_AC : (SimpleGraph.kneserGraph V k).dist A C ≤ 2 :=
    SimpleGraph.dist_le (SimpleGraph.Walk.cons hAD (SimpleGraph.Walk.cons hDC .nil))
  have hinter_CB : C₀ ∩ B.1 = (A.1 ∩ B.1) ∪ U := by
    ext x
    simp only [C₀, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(⟨hxA, hxB⟩ | hxR) | hxU, hxB'⟩
      · exact Or.inl ⟨hxA, hxB⟩
      · exact ((Finset.mem_sdiff.mp (hRsub hxR)).2 hxB').elim
      · exact Or.inr hxU
    · rintro (⟨hxA, hxB⟩ | hxU)
      · exact ⟨Or.inl (Or.inl ⟨hxA, hxB⟩), hxB⟩
      · exact ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hUsub hxU)).1⟩
  have hdisj_IU' : Disjoint (A.1 ∩ B.1) U := Finset.disjoint_left.mpr fun x hxI hxU ↦
    (Finset.mem_sdiff.mp (hUsub hxU)).2 (Finset.mem_inter.mp hxI).1
  refine ⟨C, hdist_AC, ?_⟩
  change (C₀ ∩ B.1).card = min k (s + r)
  rw [hinter_CB, Finset.card_union_of_disjoint hdisj_IU', hUcard]
  omega

private lemma exists_kneser_even_walk {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) :
    ∀ (p : ℕ) (A B : {s : Finset V // s.card = k}),
      k - (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k) →
      (SimpleGraph.kneserGraph V k).dist A B ≤ 2 * p
  | 0, A, B, h => by
    have hs_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hcard : (A.1 ∩ B.1).card = k := by omega
    have hA : A.1 ∩ B.1 = A.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, A.2])
    have hB : A.1 ∩ B.1 = B.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, B.2])
    obtain rfl : A = B := Subtype.ext (hA.symm.trans hB)
    simp
  | p + 1, A, B, h => by
    obtain ⟨C, hAC, hCB⟩ := exists_kneser_two_step hk hn A B
    have hs_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hmul : (p + 1) * (Fintype.card V - 2 * k) =
        p * (Fintype.card V - 2 * k) + (Fintype.card V - 2 * k) := by rw [Nat.add_one_mul]
    have hCB' : k - (C.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k) := by
      rw [hCB]; omega
    have ih := exists_kneser_even_walk hk hn p C B hCB'
    have htri := (connected_kneserGraph hk hn).dist_triangle (u := A) (v := C) (w := B)
    omega

private lemma exists_kneser_odd_dist {V : Type*} [Fintype V] [DecidableEq V] {k p : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V)
    {A B : {s : Finset V // s.card = k}}
    (h : (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k)) :
    (SimpleGraph.kneserGraph V k).dist A B ≤ 2 * p + 1 := by
  have hBA_le : (B.1 \ A.1).card ≤ k :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq B.2
  have hAc_card : k ≤ (A.1ᶜ).card := by rw [Finset.card_compl, A.2]; omega
  have hBA_sub : B.1 \ A.1 ⊆ A.1ᶜ := fun x hx ↦
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hrem : k - (B.1 \ A.1).card ≤ (A.1ᶜ \ (B.1 \ A.1)).card := by
    rw [Finset.card_sdiff_of_subset hBA_sub]; omega
  obtain ⟨R, hRsub, hRcard⟩ := (A.1ᶜ \ (B.1 \ A.1)).exists_subset_card_eq hrem
  have hdisj : Disjoint (B.1 \ A.1) R := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp (hRsub hx2)).2 hx1
  let C₀ : Finset V := (B.1 \ A.1) ∪ R
  have hC₀_card : C₀.card = k := by
    dsimp only [C₀]
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  let C : {s : Finset V // s.card = k} := ⟨C₀, hC₀_card⟩
  have hAC_disj : Disjoint A.1 C₀ := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
    rcases Finset.mem_union.mp hxC with hx1 | hx2
    · exact (Finset.mem_sdiff.mp hx1).2 hxA
    · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp (hRsub hx2)).1 hxA
  have hdAC : (SimpleGraph.kneserGraph V k).dist A C = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr
      ((SimpleGraph.kneserGraph_adj_iff_disjoint hk A C).mpr hAC_disj)
  have hBA_in_CB : B.1 \ A.1 ⊆ C₀ ∩ B.1 := fun x hx ↦
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, (Finset.mem_sdiff.mp hx).1⟩
  have hBA_card : (B.1 \ A.1).card = k - (A.1 ∩ B.1).card := by
    have hs := Finset.card_sdiff_add_card_inter B.1 A.1
    rw [B.2, Finset.inter_comm B.1 A.1] at hs; omega
  have hCB_ge : k - (A.1 ∩ B.1).card ≤ (C.1 ∩ B.1).card :=
    hBA_card ▸ Finset.card_le_card hBA_in_CB
  have hCB_le : k - (C.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k) := by
    have hs_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    omega
  have hdCB := exists_kneser_even_walk hk hn p C B hCB_le
  have htri := (connected_kneserGraph hk hn).dist_triangle (u := A) (v := C) (w := B)
  omega

/-- Valencia-Pabon & Vera distance formula for the Kneser graph: when `1 ≤ k` and
`2 * k < Fintype.card V`,
`d(A, B) = min (2 * ⌈(k - |A ∩ B|) / (|V| - 2k)⌉) (2 * ⌈|A ∩ B| / (|V| - 2k)⌉ + 1)`. -/
theorem dist_kneserGraph_eq_min_ceil {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) (A B : {s : Finset V // s.card = k}) :
    (SimpleGraph.kneserGraph V k).dist A B =
      min (2 * ⌈((k - (A.1 ∩ B.1).card : ℕ) : ℚ) / (Fintype.card V - 2 * k : ℕ)⌉₊)
          (2 * ⌈((A.1 ∩ B.1).card : ℚ) / (Fintype.card V - 2 * k : ℕ)⌉₊ + 1) := by
  set r := Fintype.card V - 2 * k
  have hr : 0 < r := by omega
  set s := (A.1 ∩ B.1).card
  set pe := ⌈((k - s : ℕ) : ℚ) / r⌉₊
  set po := ⌈(s : ℚ) / r⌉₊
  have he_le : k - s ≤ pe * r := (ceil_nat_div_le_iff hr).mp le_rfl
  have ho_le : s ≤ po * r := (ceil_nat_div_le_iff hr).mp le_rfl
  have hup_e : (SimpleGraph.kneserGraph V k).dist A B ≤ 2 * pe :=
    exists_kneser_even_walk hk hn pe A B he_le
  have hup_o : (SimpleGraph.kneserGraph V k).dist A B ≤ 2 * po + 1 :=
    exists_kneser_odd_dist hk hn ho_le
  refine le_antisymm (le_min hup_e hup_o) ?_
  set d := (SimpleGraph.kneserGraph V k).dist A B
  rcases Nat.even_or_odd d with ⟨p, hp⟩ | ⟨p, hp⟩
  · have hd_eq : d = 2 * p := by omega
    have hstahl := stahl_even_dist_inter_bound hk hn hd_eq
    have hp_le : k - s ≤ p * r := by
      have hs_le : s ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hring : (k : ℤ) * (2 * p + 1) = 2 * (p : ℤ) * k + k := by ring
      have hpr_cast : (p : ℤ) * (r : ℤ) = (p : ℤ) * Fintype.card V - 2 * (p : ℤ) * k := by
        dsimp only [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hcast : ((k - s : ℕ) : ℤ) ≤ (p : ℤ) * r := by
        rw [hpr_cast, Nat.cast_sub hs_le]; omega
      exact_mod_cast hcast
    have hpe_le : pe ≤ p := (ceil_nat_div_le_iff hr).mpr hp_le
    exact (min_le_left _ _).trans (by omega)
  · have hd_eq : d = 2 * p + 1 := hp
    have hstahl := stahl_odd_dist_inter_bound hk hn hd_eq
    have hpo_le : po ≤ p := (ceil_nat_div_le_iff hr).mpr hstahl
    exact (min_le_right _ _).trans (by omega)

/-- Valencia-Pabon & Vera diameter formula for the Kneser graph: when `1 ≤ k` and
`2 * k < Fintype.card V`, `diam(K(V, k)) = ⌈(k - 1) / (Fintype.card V - 2 * k)⌉ + 1`. -/
theorem diam_kneserGraph_eq_ceil_add_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card V) :
    (SimpleGraph.kneserGraph V k).diam =
      ⌈((k - 1 : ℕ) : ℚ) / (Fintype.card V - 2 * k : ℕ)⌉₊ + 1 := by
  classical
  have hconn := connected_kneserGraph hk hn
  have : Nonempty {s : Finset V // s.card = k} := hconn.nonempty
  set r := Fintype.card V - 2 * k
  have hr : 0 < r := by omega
  set c := ⌈((k - 1 : ℕ) : ℚ) / r⌉₊
  have hle : (SimpleGraph.kneserGraph V k).diam ≤ c + 1 := by
    obtain ⟨A, B, hAB⟩ := (SimpleGraph.kneserGraph V k).exists_dist_eq_diam
    rw [← hAB, dist_kneserGraph_eq_min_ceil hk hn A B]
    set s := (A.1 ∩ B.1).card
    by_cases hs : s = k
    · have hs' : (A.1 ∩ B.1).card = k := hs
      have hA : A.1 ∩ B.1 = A.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hs', A.2])
      have hB : A.1 ∩ B.1 = B.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hs', B.2])
      obtain rfl : A = B := Subtype.ext (hA.symm.trans hB)
      rw [hs, Nat.sub_self]; simp
    · have hs_le : s ≤ k - 1 := by
        have h1 : s ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
        omega
      set pe := ⌈((k - s : ℕ) : ℚ) / r⌉₊
      set po := ⌈(s : ℚ) / r⌉₊
      by_cases hk1 : k = 1
      · have hs0 : s = 0 := by omega
        have hpo0 : po = 0 := by simp [po, hs0]
        exact (min_le_right _ _).trans (by omega)
      · have hc_ge : 1 ≤ c := by
          have hpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) / r :=
            div_pos (by exact_mod_cast (by omega : 0 < k - 1)) (by exact_mod_cast hr)
          exact Nat.one_le_ceil_iff.mpr hpos
        by_contra hgt
        have hpe_ge : c + 2 ≤ 2 * pe := by omega
        have hpo_ge : c + 2 ≤ 2 * po + 1 := by omega
        have hpe_pos : 1 ≤ pe := by omega
        have hpo_pos : 1 ≤ po := by omega
        have hpe_num : (pe - 1) * r < k - s := by
          by_contra hle'
          have hceil : pe ≤ pe - 1 := (ceil_nat_div_le_iff hr).mpr (by omega)
          omega
        have hpo_num : (po - 1) * r < s := by
          by_contra hle'
          have hceil : po ≤ po - 1 := (ceil_nat_div_le_iff hr).mpr (by omega)
          omega
        have hcr : k - 1 ≤ c * r := (ceil_nat_div_le_iff hr).mp le_rfl
        have hsum : (pe - 1) * r + (po - 1) * r + 2 ≤ k := by omega
        have hmul_sum : (pe + po - 2) * r ≤ (pe - 1) * r + (po - 1) * r := by
          have : pe + po - 2 = (pe - 1) + (po - 1) := by omega
          rw [this, Nat.add_mul]
        have hlt_c : (pe + po - 2) * r < c * r := by omega
        have hlt_c' : pe + po - 2 < c := Nat.lt_of_mul_lt_mul_right hlt_c
        omega
  refine le_antisymm hle ?_
  have hex : ∃ s ≤ k - 1,
      c + 1 ≤ min (2 * ⌈((k - s : ℕ) : ℚ) / r⌉₊) (2 * ⌈(s : ℚ) / r⌉₊ + 1) := by
    by_cases hc0 : c = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hc0]
      have hk_pos : 1 ≤ ⌈(k : ℚ) / r⌉₊ := Nat.one_le_ceil_iff.mpr
        (div_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hr))
      simp only [Nat.sub_zero, Nat.cast_zero, zero_div, Nat.ceil_zero, mul_zero, zero_add]
      exact le_min (by omega) le_rfl
    · have hc_pos : 1 ≤ c := by omega
      have hc_prev : ¬ ⌈((k - 1 : ℕ) : ℚ) / r⌉₊ ≤ c - 1 := by omega
      have hcr_gt : (c - 1) * r < k - 1 := by
        by_contra hle'
        exact hc_prev ((ceil_nat_div_le_iff hr).mpr (by omega))
      let s : ℕ := ((c - 1) / 2) * r + 1
      have hs_le : s ≤ k - 1 := by
        have h1 : (c - 1) / 2 ≤ c - 1 := Nat.div_le_self _ _
        have h2 : ((c - 1) / 2) * r ≤ (c - 1) * r := Nat.mul_le_mul_right r h1
        omega
      have hpo_gt : ¬ ⌈(s : ℚ) / r⌉₊ ≤ (c - 1) / 2 := by
        rw [ceil_nat_div_le_iff hr]; omega
      have hpo_ge : (c - 1) / 2 + 1 ≤ ⌈(s : ℚ) / r⌉₊ := by omega
      have hks_ge : (c - 1 - (c - 1) / 2) * r + 1 < k - s + 1 := by
        have : (c - 1) * r = ((c - 1) / 2) * r + (c - 1 - (c - 1) / 2) * r := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hpe_gt : ¬ ⌈((k - s : ℕ) : ℚ) / r⌉₊ ≤ c - 1 - (c - 1) / 2 := by
        rw [ceil_nat_div_le_iff hr]; omega
      have hpe_ge : c - 1 - (c - 1) / 2 + 1 ≤ ⌈((k - s : ℕ) : ℚ) / r⌉₊ := by omega
      refine ⟨s, hs_le, le_min ?_ ?_⟩ <;> omega
  obtain ⟨s, hs_le, hmin⟩ := hex
  have hvk : 2 * k ≤ Fintype.card V + s := by omega
  obtain ⟨A₀, -, hA₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  let A : {u : Finset V // u.card = k} := ⟨A₀, hA₀⟩
  obtain ⟨B, hAB⟩ := SimpleGraph.exists_finset_card_inter_eq (by omega : s ≤ k) hvk A
  have hd := dist_kneserGraph_eq_min_ceil hk hn A B
  rw [hAB] at hd
  have hediam_ne : (SimpleGraph.kneserGraph V k).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hdiam_ge := SimpleGraph.dist_le_diam hediam_ne (u := A) (v := B)
  change c + 1 ≤ min (2 * ⌈((k - s : ℕ) : ℚ) / r⌉₊) (2 * ⌈(s : ℚ) / r⌉₊ + 1) at hmin
  change (SimpleGraph.kneserGraph V k).dist A B =
    min (2 * ⌈((k - s : ℕ) : ℚ) / r⌉₊) (2 * ⌈(s : ℚ) / r⌉₊ + 1) at hd
  omega

/-- Specialization of the Kneser diameter formula to `Fin n`. -/
theorem diam_kneserGraph_fin_eq_ceil_add_one {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < n) :
    (SimpleGraph.kneserGraph (Fin n) k).diam =
      ⌈((k - 1 : ℕ) : ℚ) / (n - 2 * k : ℕ)⌉₊ + 1 := by
  simpa using diam_kneserGraph_eq_ceil_add_one (V := Fin n) hk (by simpa using hn)

/-- When `2 ≤ k` and `3 * k - 1 ≤ Fintype.card V`, the Kneser graph has diameter `2`. -/
theorem diam_kneserGraph_eq_two {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hn : 3 * k - 1 ≤ Fintype.card V) :
    (SimpleGraph.kneserGraph V k).diam = 2 := by
  rw [SimpleGraph.diam, SimpleGraph.ediam_kneserGraph_eq_two hk hn, ENat.toNat_ofNat]

/-- Boundary counterexample at `(n, k) = (3, 1)` (`n ≥ 3 * k - 1`, `n > 2 * k`, `k = 1`):
`(SimpleGraph.kneserGraph (Fin 3) 1).diam = 1`, showing why `2 ≤ k` is required in
`diam_kneserGraph_eq_two`. -/
theorem diam_kneserGraph_fin_three_one :
    (SimpleGraph.kneserGraph (Fin 3) 1).diam = 1 := by
  rw [SimpleGraph.diam, SimpleGraph.ediam_kneserGraph_of_one (by decide), ENat.toNat_one]

/-- When `2 * k + 1 ≤ Fintype.card V < 3 * k - 1`, the Kneser graph has diameter at least `3`. -/
theorem three_le_diam_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hn1 : 2 * k + 1 ≤ Fintype.card V) (hn2 : Fintype.card V < 3 * k - 1) :
    3 ≤ (SimpleGraph.kneserGraph V k).diam := by
  have hk : 2 ≤ k := by omega
  rw [diam_kneserGraph_eq_ceil_add_one (by omega) (by omega)]
  have hgt : 1 < ⌈((k - 1 : ℕ) : ℚ) / (Fintype.card V - 2 * k : ℕ)⌉₊ := by
    have hlt : 1 < ((k - 1 : ℕ) : ℚ) / (Fintype.card V - 2 * k : ℕ) := by
      rw [one_lt_div (by exact_mod_cast (by omega : 0 < Fintype.card V - 2 * k))]
      exact_mod_cast (by omega : Fintype.card V - 2 * k < k - 1)
    exact (Nat.add_one_le_ceil_iff (n := 1)).mpr (by simpa using hlt)
  omega

/-- Erdős–Ko–Rado theorem for `SimpleGraph.kneserGraph (Fin n) k`: for `1 ≤ k` and `2 * k ≤ n`,
the independence number equals `(n - 1).choose (k - 1)`. -/
theorem indepNum_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) k).indepNum = (n - 1).choose (k - 1) := by
  simpa using SimpleGraph.indepNum_kneserGraph (V := Fin n) hk (by simpa using hn)

end KneserDistanceAndDiameter

/-! ### 4. Resolving Sets and Metric Dimensions of Johnson and Kneser Graphs -/

section MetricDimensionPrelim

/-- Modulo-3 identity `⌊2(n + 1) / 3⌋ = ⌈2n / 3⌉` for natural numbers. -/
theorem floor_two_mul_add_one_div_three_eq_ceil (n : ℕ) :
    ⌊(2 * (n + 1) : ℚ) / 3⌋₊ = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  have h1 : ⌊(2 * (n + 1) : ℚ) / 3⌋₊ = 2 * (n + 1) / 3 := by
    have h := Nat.floor_div_eq_div (K := ℚ) (2 * (n + 1)) 3
    simpa [Nat.cast_mul, Nat.cast_add] using h
  have h2 : ⌈(2 * (n : ℚ)) / 3⌉₊ = (2 * n + 2) / 3 := by
    have h := ceil_nat_div_eq (a := 2 * n) (b := 3) (by omega)
    simpa [Nat.cast_mul] using h
  rw [h1, h2, Nat.mul_add, Nat.mul_one]

/-- Exact division formula `⌈2n / 3⌉ = (2 * n + 2) / 3`. -/
theorem ceil_two_mul_div_three_eq (n : ℕ) :
    ⌈(2 * (n : ℚ)) / 3⌉₊ = (2 * n + 2) / 3 := by
  have h := ceil_nat_div_eq (a := 2 * n) (b := 3) (by omega)
  simpa [Nat.cast_mul] using h

private def mkPairFin {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    {s : Finset (Fin n) // s.card = 2} :=
  ⟨{(⟨a, ha⟩ : Fin n), ⟨b, hb⟩}, Finset.card_pair (fun h ↦ hab (Fin.ext_iff.mp h))⟩

private lemma mkPairFin_mem_iff {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (x : Fin n) :
    x ∈ (mkPairFin a b ha hb hab).1 ↔ x.1 = a ∨ x.1 = b := by
  simp [mkPairFin, Fin.ext_iff]

/-- The explicit Bailey–Cameron resolving basis `S` of `J_{n,2}` and `K_{n,2}` on `Fin n`
(0-indexed), of cardinality `⌈2n / 3⌉` for `n ≥ 3`. -/
def baileyCameronSet (n : ℕ) : Finset {s : Finset (Fin n) // s.card = 2} :=
  Finset.univ.filter fun s ↦
    let t := n / 3
    (∃ j < t, ∃ h1 : 3 * j + 1 < n, ∃ h2 : 3 * j + 2 < n,
      s.1 = {(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} ∨
      s.1 = {(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩}) ∨
    (n % 3 = 1 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t < n,
      s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, h1⟩}) ∨
    (n % 3 = 2 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t + 1 < n,
      (s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, by omega⟩} ∨
       s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t + 1, h1⟩}))

/-- Definitional expansion of `baileyCameronSet`. -/
theorem baileyCameronSet_def (n : ℕ) :
    baileyCameronSet n = Finset.univ.filter fun s ↦
      let t := n / 3
      (∃ j < t, ∃ h1 : 3 * j + 1 < n, ∃ h2 : 3 * j + 2 < n,
        s.1 = {(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} ∨
        s.1 = {(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩}) ∨
      (n % 3 = 1 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t < n,
        s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, h1⟩}) ∨
      (n % 3 = 2 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t + 1 < n,
        (s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, by omega⟩} ∨
         s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t + 1, h1⟩})) := rfl

/-- Membership characterization for `baileyCameronSet n`. -/
@[simp, grind =]
theorem mem_baileyCameronSet_iff {n : ℕ} (s : {s : Finset (Fin n) // s.card = 2}) :
    s ∈ baileyCameronSet n ↔
      let t := n / 3
      (∃ j < t, ∃ h1 : 3 * j + 1 < n, ∃ h2 : 3 * j + 2 < n,
        s.1 = {(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} ∨
        s.1 = {(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩}) ∨
      (n % 3 = 1 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t < n,
        s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, h1⟩}) ∨
      (n % 3 = 2 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t + 1 < n,
        (s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, by omega⟩} ∨
         s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t + 1, h1⟩})) := by
  simp [baileyCameronSet]

private lemma mem_baileyCameronSet_of_pair {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b)
    (h : (∃ j < n / 3, (a = 3 * j ∧ b = 3 * j + 1) ∨ (a = 3 * j + 1 ∧ b = 3 * j + 2)) ∨
      (n % 3 = 1 ∧ 1 ≤ n / 3 ∧ a = 3 * (n / 3) - 2 ∧ b = 3 * (n / 3)) ∨
      (n % 3 = 2 ∧ 1 ≤ n / 3 ∧ a = 3 * (n / 3) - 2 ∧
        (b = 3 * (n / 3) ∨ b = 3 * (n / 3) + 1))) :
    mkPairFin a b ha hb hab ∈ baileyCameronSet n := by
  rw [mem_baileyCameronSet_iff]
  rcases h with ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hm, ht, rfl, rfl⟩ |
      ⟨hm, ht, rfl, rfl | rfl⟩
  · exact Or.inl ⟨j, hj, hb, by omega, Or.inl rfl⟩
  · exact Or.inl ⟨j, hj, ha, hb, Or.inr rfl⟩
  · exact Or.inr (Or.inl ⟨hm, ht, hb, rfl⟩)
  · exact Or.inr (Or.inr ⟨hm, ht, by omega, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨hm, ht, hb, Or.inr rfl⟩)

private lemma card_baileyCameronSet_base {n : ℕ} (hn : 3 ≤ n) :
    (baileyCameronSet n).card = (2 * n + 2) / 3 := by
  set t := n / 3
  have ht : 1 ≤ t := by omega
  let leftPair (j : Fin t) : {s : Finset (Fin n) // s.card = 2} :=
    mkPairFin (3 * j.1) (3 * j.1 + 1) (by have := j.isLt; omega) (by have := j.isLt; omega)
      (by omega)
  let rightPair (j : Fin t) : {s : Finset (Fin n) // s.card = 2} :=
    mkPairFin (3 * j.1 + 1) (3 * j.1 + 2) (by have := j.isLt; omega) (by have := j.isLt; omega)
      (by omega)
  have hleft_inj : Function.Injective leftPair := by
    intro j₁ j₂ h
    have hval := congrArg Subtype.val h
    have h0 : (⟨3 * j₁.1, by have := j₁.isLt; omega⟩ : Fin n) ∈ (leftPair j₂).1 := by
      rw [← hval]; simp [leftPair, mkPairFin]
    have h1 : 3 * j₁.1 = 3 * j₂.1 ∨ 3 * j₁.1 = 3 * j₂.1 + 1 := by
      simpa [leftPair, mkPairFin_mem_iff] using h0
    ext; omega
  have hright_inj : Function.Injective rightPair := by
    intro j₁ j₂ h
    have hval := congrArg Subtype.val h
    have h0 : (⟨3 * j₁.1 + 1, by have := j₁.isLt; omega⟩ : Fin n) ∈ (rightPair j₂).1 := by
      rw [← hval]; simp [rightPair, mkPairFin]
    have h1 : 3 * j₁.1 + 1 = 3 * j₂.1 + 1 ∨ 3 * j₁.1 + 1 = 3 * j₂.1 + 2 := by
      simpa [rightPair, mkPairFin_mem_iff] using h0
    ext; omega
  let base : Finset {s : Finset (Fin n) // s.card = 2} :=
    (Finset.univ.map ⟨leftPair, hleft_inj⟩) ∪ (Finset.univ.map ⟨rightPair, hright_inj⟩)
  have hdisj_lr : Disjoint
      (Finset.univ.map ⟨leftPair, hleft_inj⟩) (Finset.univ.map ⟨rightPair, hright_inj⟩) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hs1 hs2
    obtain ⟨j₁, rfl⟩ := hs1
    obtain ⟨j₂, heq⟩ := hs2
    have h0 : (⟨3 * j₁.1, by have := j₁.isLt; omega⟩ : Fin n) ∈ (leftPair j₁).1 := by
      simp [leftPair, mkPairFin]
    have hval := congrArg Subtype.val heq
    change (rightPair j₂).1 = (leftPair j₁).1 at hval
    rw [← hval] at h0
    have h1 : 3 * j₁.1 = 3 * j₂.1 + 1 ∨ 3 * j₁.1 = 3 * j₂.1 + 2 := by
      simpa [rightPair, mkPairFin_mem_iff] using h0
    omega
  have hbase_card : base.card = 2 * t := by
    dsimp only [base]
    rw [Finset.card_union_of_disjoint hdisj_lr, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmem_base : ∀ s, s ∈ base ↔ ∃ j < t, ∃ h1 : 3 * j + 1 < n, ∃ h2 : 3 * j + 2 < n,
      s.1 = {(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} ∨
      s.1 = {(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩} := by
    intro s
    simp only [base, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨j.1, j.isLt, by have := j.isLt; omega, by have := j.isLt; omega, Or.inl rfl⟩
      · exact ⟨j.1, j.isLt, by have := j.isLt; omega, by have := j.isLt; omega, Or.inr rfl⟩
    · rintro ⟨j, hj, h1, h2, heq | heq⟩
      · exact Or.inl ⟨⟨j, hj⟩, Subtype.ext heq.symm⟩
      · exact Or.inr ⟨⟨j, hj⟩, Subtype.ext heq.symm⟩
  have hnot_tail : ∀ {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b), 3 * t ≤ b →
      mkPairFin a b ha hb hab ∉ base := by
    intro a b ha hb hab hge hm
    rw [hmem_base] at hm
    obtain ⟨j, hj, h1, h2, heq | heq⟩ := hm
    · have h0 : (⟨b, hb⟩ : Fin n) ∈
          ({(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} : Finset (Fin n)) := by
        rw [← heq]; simp [mkPairFin]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0; omega
    · have h0 : (⟨b, hb⟩ : Fin n) ∈
          ({(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩} : Finset (Fin n)) := by
        rw [← heq]; simp [mkPairFin]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0; omega
  have ht_eq : n / 3 = t := rfl
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hrm | hrm | hrm
  · have hset : baileyCameronSet n = base := by
      ext s
      rw [mem_baileyCameronSet_iff, hmem_base]
      simp [ht_eq, hrm]
    rw [hset, hbase_card]; omega
  · have h3tm2 : 3 * t - 2 < n := by omega
    have h3t : 3 * t < n := by omega
    let p1 := mkPairFin (3 * t - 2) (3 * t) h3tm2 h3t (by omega)
    have hset : baileyCameronSet n = insert p1 base := by
      ext s
      rw [Finset.mem_insert, mem_baileyCameronSet_iff, hmem_base]
      simp only [ht_eq, hrm, OfNat.one_ne_ofNat, false_and, or_false, true_and, ht]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact Or.inr h
        · exact Or.inl (Subtype.ext h)
      · rintro (rfl | h)
        · exact Or.inr ⟨h3t, rfl⟩
        · exact Or.inl h
    rw [hset, Finset.card_insert_of_notMem (hnot_tail h3tm2 h3t (by omega) le_rfl), hbase_card]
    omega
  · have h3tm2 : 3 * t - 2 < n := by omega
    have h3t : 3 * t < n := by omega
    have h3tp1 : 3 * t + 1 < n := by omega
    let p1 := mkPairFin (3 * t - 2) (3 * t) h3tm2 h3t (by omega)
    let p2 := mkPairFin (3 * t - 2) (3 * t + 1) h3tm2 h3tp1 (by omega)
    have hne12 : p1 ≠ p2 := by
      intro h
      have h0 : (⟨3 * t, h3t⟩ : Fin n) ∈ p2.1 := by
        rw [← congrArg Subtype.val h]; simp [p1, mkPairFin]
      simp only [p2, mkPairFin_mem_iff] at h0; omega
    have hset : baileyCameronSet n = insert p1 (insert p2 base) := by
      ext s
      rw [Finset.mem_insert, Finset.mem_insert, mem_baileyCameronSet_iff, hmem_base]
      simp only [ht_eq, hrm, OfNat.ofNat_ne_one, false_and, false_or, true_and, ht]
      constructor
      · rintro (h | ⟨_, h | h⟩)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
      · rintro (rfl | rfl | h)
        · exact Or.inr ⟨h3tp1, Or.inl rfl⟩
        · exact Or.inr ⟨h3tp1, Or.inr rfl⟩
        · exact Or.inl h
    rw [hset, Finset.card_insert_of_notMem (fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      · exact hne12 h
      · exact hnot_tail h3tm2 h3t (by omega) le_rfl h),
      Finset.card_insert_of_notMem (hnot_tail h3tm2 h3tp1 (by omega) (by omega)), hbase_card]
    omega

/-- For `n ≥ 3`, the Bailey–Cameron resolving set has cardinality `⌈2n / 3⌉`. -/
theorem card_baileyCameronSet {n : ℕ} (hn : 3 ≤ n) :
    (baileyCameronSet n).card = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  rw [ceil_two_mul_div_three_eq, card_baileyCameronSet_base hn]

private lemma card_inter_eq_of_dist_johnson_eq {n : ℕ}
    {A B X : {s : Finset (Fin n) // s.card = 2}}
    (hd : (SimpleGraph.johnsonGraph (Fin n) 2).dist A X =
          (SimpleGraph.johnsonGraph (Fin n) 2).dist B X) :
    (A.1 ∩ X.1).card = (B.1 ∩ X.1).card := by
  rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph] at hd
  have hA : (A.1 ∩ X.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  have hB : (B.1 ∩ X.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
  omega

private lemma card_inter_pair_eq {α : Type*} [DecidableEq α] (S : Finset α) {c l : α}
    (hcl : c ≠ l) :
    (S ∩ ({c, l} : Finset α)).card =
      (if c ∈ S then 1 else 0) + (if l ∈ S then 1 else 0) := by
  by_cases hc : c ∈ S <;> by_cases hl : l ∈ S
  · have heq : S ∩ ({c, l} : Finset α) = {c, l} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [heq, Finset.card_pair hcl]; simp [hc, hl]
  · have heq : S ∩ ({c, l} : Finset α) = {c} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, h⟩ ↦ h.elim id fun h' ↦ (hl (h' ▸ hxS)).elim, fun h ↦ ⟨h ▸ hc, Or.inl h⟩⟩
    rw [heq, Finset.card_singleton]; simp [hc, hl]
  · have heq : S ∩ ({c, l} : Finset α) = {l} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, h⟩ ↦ h.elim (fun h' ↦ (hc (h' ▸ hxS)).elim) id,
        fun h ↦ ⟨h ▸ hl, Or.inr h⟩⟩
    rw [heq, Finset.card_singleton]; simp [hc, hl]
  · have heq : S ∩ ({c, l} : Finset α) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hxS (rfl | rfl) <;> contradiction
    rw [heq, Finset.card_empty]; simp [hc, hl]

private lemma mem_pair_card_inter_eq {n : ℕ} {A B : {s : Finset (Fin n) // s.card = 2}}
    {c l : Fin n} (hcl : c ≠ l)
    (heq : (A.1 ∩ ({c, l} : Finset (Fin n))).card =
           (B.1 ∩ ({c, l} : Finset (Fin n))).card) :
    (c ∈ A.1 ∧ c ∉ B.1 → l ∉ A.1 ∧ l ∈ B.1) ∧
      ((c ∈ A.1 ↔ c ∈ B.1) → (l ∈ A.1 ↔ l ∈ B.1)) := by
  rw [card_inter_pair_eq A.1 hcl, card_inter_pair_eq B.1 hcl] at heq
  refine ⟨fun ⟨hc1, hc2⟩ ↦ ?_, fun hiff ↦ ?_⟩
  · by_cases hlA : l ∈ A.1 <;> by_cases hlB : l ∈ B.1 <;> simp_all
  · by_cases hcA' : c ∈ A.1 <;> by_cases hlA : l ∈ A.1 <;> by_cases hlB : l ∈ B.1 <;>
      simp_all

private lemma mem_pair_not_both {n : ℕ} {A B : {s : Finset (Fin n) // s.card = 2}}
    {c l : Fin n} (hcl : c ≠ l)
    (heq : (A.1 ∩ ({c, l} : Finset (Fin n))).card =
           (B.1 ∩ ({c, l} : Finset (Fin n))).card)
    (hcB : c ∉ B.1) (hlB : l ∉ B.1) : c ∉ A.1 ∧ l ∉ A.1 := by
  rw [card_inter_pair_eq A.1 hcl, card_inter_pair_eq B.1 hcl] at heq
  by_cases hc : c ∈ A.1 <;> by_cases hl : l ∈ A.1 <;> simp_all

/-- For `n ≥ 4`, `baileyCameronSet n` is a metric generator of `johnsonGraph (Fin n) 2`. -/
theorem isMetricGenerator_johnsonGraph_two_baileyCameronSet {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) 2).IsMetricGenerator
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  rw [hconn.isMetricGenerator_iff_dist]
  intro A B hne
  by_contra hnot
  push Not at hnot
  set t := n / 3
  have ht : 1 ≤ t := by omega
  have heq_of_pair : ∀ (A' B' : {s : Finset (Fin n) // s.card = 2})
      (hdist : ∀ X ∈ baileyCameronSet n,
        (SimpleGraph.johnsonGraph (Fin n) 2).dist X A' =
          (SimpleGraph.johnsonGraph (Fin n) 2).dist X B')
      {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
      (hp : mkPairFin a b ha hb hab ∈ baileyCameronSet n),
      (A'.1 ∩ ({(⟨a, ha⟩ : Fin n), ⟨b, hb⟩} : Finset (Fin n))).card =
        (B'.1 ∩ ({(⟨a, ha⟩ : Fin n), ⟨b, hb⟩} : Finset (Fin n))).card := by
    intro A' B' hdist a b ha hb hab hp
    have hd := hdist (mkPairFin a b ha hb hab) hp
    rw [SimpleGraph.dist_comm (u := mkPairFin a b ha hb hab) (v := A'),
      SimpleGraph.dist_comm (u := mkPairFin a b ha hb hab) (v := B')] at hd
    exact card_inter_eq_of_dist_johnson_eq hd
  have hcenter_not : ∀ (j : ℕ) (hj : j < t) (A' B' : {s : Finset (Fin n) // s.card = 2}),
      (∀ X ∈ baileyCameronSet n,
        (SimpleGraph.johnsonGraph (Fin n) 2).dist X A' =
          (SimpleGraph.johnsonGraph (Fin n) 2).dist X B') →
      (⟨3 * j + 1, by omega⟩ : Fin n) ∈ A'.1 →
      (⟨3 * j + 1, by omega⟩ : Fin n) ∈ B'.1 := by
    intro j hj A' B' hdist hcA
    by_contra hcB
    let c : Fin n := ⟨3 * j + 1, by omega⟩
    let l0 : Fin n := ⟨3 * j, by omega⟩
    let l2 : Fin n := ⟨3 * j + 2, by omega⟩
    have hcl0 : c ≠ l0 := fun h ↦ by
      have h' := Fin.ext_iff.mp h; dsimp only [c, l0] at h'; omega
    have hcl2 : c ≠ l2 := fun h ↦ by
      have h' := Fin.ext_iff.mp h; dsimp only [c, l2] at h'; omega
    have hl02 : l0 ≠ l2 := fun h ↦ by
      have h' := Fin.ext_iff.mp h; dsimp only [l0, l2] at h'; omega
    have hp0_mem := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j) (b := 3 * j + 1)
      (by omega) (by omega) (by omega) (Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)
    have hp2_mem := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j + 1) (b := 3 * j + 2)
      (by omega) (by omega) (by omega) (Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩)
    have heq0 := heq_of_pair A' B' hdist (by omega) (by omega) (by omega) hp0_mem
    have heq2 := heq_of_pair A' B' hdist (by omega) (by omega) (by omega) hp2_mem
    rw [Finset.pair_comm] at heq0
    obtain ⟨hl0A, hl0B⟩ := (mem_pair_card_inter_eq hcl0 heq0).1 ⟨hcA, hcB⟩
    obtain ⟨hl2A, hl2B⟩ := (mem_pair_card_inter_eq hcl2 heq2).1 ⟨hcA, hcB⟩
    have hB_eq : B'.1 = {l0, l2} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hl0B (Finset.singleton_subset_iff.mpr hl2B))
        (by rw [B'.2, Finset.card_pair hl02])).symm
    have hex_A : ∃ x ∈ A'.1, x ≠ c := by
      obtain ⟨x, hxA, y, hyA, hxy⟩ := Finset.one_lt_card.mp (by rw [A'.2]; omega)
      by_cases hxc : x = c
      · exact ⟨y, hyA, fun hyc ↦ hxy (hxc.trans hyc.symm)⟩
      · exact ⟨x, hxA, hxc⟩
    obtain ⟨x, hxA, hxc⟩ := hex_A
    have hxn0 : x ≠ l0 := fun h ↦ hl0A (h ▸ hxA)
    have hxn2 : x ≠ l2 := fun h ↦ hl2A (h ▸ hxA)
    have hnot_B : ∀ z : Fin n, z.1 < 3 * j ∨ 3 * j + 2 < z.1 → z ∉ B'.1 := by
      intro z hz hmem
      rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> dsimp only [l0, l2] at hz <;> omega
    have hnot_block : x.1 < 3 * j ∨ 3 * j + 2 < x.1 := by
      have h0 : x.1 ≠ 3 * j := fun h ↦ hxn0 (Fin.ext h)
      have h1 : x.1 ≠ 3 * j + 1 := fun h ↦ hxc (Fin.ext h)
      have h2 : x.1 ≠ 3 * j + 2 := fun h ↦ hxn2 (Fin.ext h)
      omega
    by_cases hx3t : x.1 < 3 * t
    · set j' := x.1 / 3
      have hj' : j' < t := by omega
      have hjne : j' ≠ j := fun heq ↦ by subst heq; omega
      have hdisj_lt : 3 * j' + 2 < 3 * j ∨ 3 * j + 2 < 3 * j' := by omega
      have hj'3 : 3 * j' + 2 < n := by omega
      have hc'B : (⟨3 * j' + 1, by omega⟩ : Fin n) ∉ B'.1 :=
        hnot_B _ (by dsimp only; omega)
      have hl0'B : (⟨3 * j', by omega⟩ : Fin n) ∉ B'.1 :=
        hnot_B _ (by dsimp only; omega)
      have hl2'B : (⟨3 * j' + 2, by omega⟩ : Fin n) ∉ B'.1 :=
        hnot_B _ (by dsimp only; omega)
      have hp0' := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j') (b := 3 * j' + 1)
        (by omega) (by omega) (by omega) (Or.inl ⟨j', hj', Or.inl ⟨rfl, rfl⟩⟩)
      have hp2' := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j' + 1) (b := 3 * j' + 2)
        (by omega) (by omega) (by omega) (Or.inl ⟨j', hj', Or.inr ⟨rfl, rfl⟩⟩)
      have heq0' := heq_of_pair A' B' hdist (by omega) (by omega) (by omega) hp0'
      rw [Finset.pair_comm] at heq0'
      have hnot0 := mem_pair_not_both
        (fun h ↦ by have h' := Fin.ext_iff.mp h; dsimp only at h'; omega)
        heq0' hc'B hl0'B
      have heq2' := heq_of_pair A' B' hdist (by omega) (by omega) (by omega) hp2'
      have hnot2 := mem_pair_not_both
        (fun h ↦ by have h' := Fin.ext_iff.mp h; dsimp only at h'; omega)
        heq2' hc'B hl2'B
      have hmod3 : x.1 = 3 * j' ∨ x.1 = 3 * j' + 1 ∨ x.1 = 3 * j' + 2 := by omega
      rcases hmod3 with h | h | h
      · exact hnot0.2 ((Fin.ext h : x = ⟨3 * j', by omega⟩) ▸ hxA)
      · exact hnot0.1 ((Fin.ext h : x = ⟨3 * j' + 1, by omega⟩) ▸ hxA)
      · exact hnot2.2 ((Fin.ext h : x = ⟨3 * j' + 2, by omega⟩) ▸ hxA)
    · have h3tm2 : 3 * t - 2 < n := by omega
      have hc'B : (⟨3 * t - 2, h3tm2⟩ : Fin n) ∉ B'.1 := by
        by_cases hjt : j = t - 1
        · have hsub : 3 * t - 2 = 3 * j + 1 := by omega
          exact (Fin.ext hsub : (⟨3 * t - 2, h3tm2⟩ : Fin n) = c) ▸ hcB
        · exact hnot_B _ (by dsimp only; omega)
      have hrem : x.1 = 3 * t ∨ x.1 = 3 * t + 1 := by omega
      rcases hrem with h | h
      · have hmod_pos : n % 3 = 1 ∨ n % 3 = 2 := by omega
        have h3t : 3 * t < n := by omega
        have hp_tail := mem_baileyCameronSet_of_pair (n := n) (a := 3 * t - 2) (b := 3 * t)
          h3tm2 h3t (by omega) (by
            rcases hmod_pos with hm | hm
            · exact Or.inr (Or.inl ⟨hm, ht, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hm, ht, rfl, Or.inl rfl⟩))
        have hxtB : (⟨3 * t, h3t⟩ : Fin n) ∉ B'.1 := hnot_B _ (by dsimp only; omega)
        have hnot_t := mem_pair_not_both
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          (heq_of_pair A' B' hdist h3tm2 h3t (by omega) hp_tail) hc'B hxtB
        exact hnot_t.2 ((Fin.ext h : x = ⟨3 * t, h3t⟩) ▸ hxA)
      · have hmod2 : n % 3 = 2 := by omega
        have h3tp1 : 3 * t + 1 < n := by omega
        have hp_tail := mem_baileyCameronSet_of_pair (n := n) (a := 3 * t - 2) (b := 3 * t + 1)
          h3tm2 h3tp1 (by omega) (Or.inr (Or.inr ⟨hmod2, ht, rfl, Or.inr rfl⟩))
        have hxtB : (⟨3 * t + 1, h3tp1⟩ : Fin n) ∉ B'.1 := hnot_B _ (by dsimp only; omega)
        have hnot_t := mem_pair_not_both
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          (heq_of_pair A' B' hdist h3tm2 h3tp1 (by omega) hp_tail) hc'B hxtB
        exact hnot_t.2 ((Fin.ext h : x = ⟨3 * t + 1, h3tp1⟩) ▸ hxA)
  have hcenter_iff : ∀ j : ℕ, ∀ (hj : j < n / 3),
      ((⟨3 * j + 1, by omega⟩ : Fin n) ∈ A.1 ↔ (⟨3 * j + 1, by omega⟩ : Fin n) ∈ B.1) :=
    fun j hj ↦ ⟨hcenter_not j hj A B hnot,
      hcenter_not j hj B A (fun X hX ↦ (hnot X hX).symm)⟩
  have hmem_all : ∀ x : Fin n, x ∈ A.1 ↔ x ∈ B.1 := by
    intro x
    by_cases hx3t : x.1 < 3 * t
    · set j := x.1 / 3
      have hj : j < t := by omega
      have hj3 : 3 * j + 2 < n := by omega
      have hcenter : (⟨3 * j + 1, by omega⟩ : Fin n) ∈ A.1 ↔
          (⟨3 * j + 1, by omega⟩ : Fin n) ∈ B.1 := hcenter_iff j hj
      have hmod3 : x.1 = 3 * j ∨ x.1 = 3 * j + 1 ∨ x.1 = 3 * j + 2 := by omega
      rcases hmod3 with h | h | h
      · have hp0 := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j) (b := 3 * j + 1)
          (by omega) (by omega) (by omega) (Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)
        have heq0 := heq_of_pair A B hnot (by omega) (by omega) (by omega) hp0
        rw [Finset.pair_comm] at heq0
        have hiff := (mem_pair_card_inter_eq
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          heq0).2 hcenter
        exact (Fin.ext h : x = ⟨3 * j, by omega⟩) ▸ hiff
      · exact (Fin.ext h : x = ⟨3 * j + 1, by omega⟩) ▸ hcenter
      · have hp2 := mem_baileyCameronSet_of_pair (n := n) (a := 3 * j + 1) (b := 3 * j + 2)
          (by omega) (by omega) (by omega) (Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩)
        have heq2 := heq_of_pair A B hnot (by omega) (by omega) (by omega) hp2
        have hiff := (mem_pair_card_inter_eq
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          heq2).2 hcenter
        exact (Fin.ext h : x = ⟨3 * j + 2, by omega⟩) ▸ hiff
    · have hcenter := hcenter_iff (t - 1) (by omega)
      have hct : 3 * (t - 1) + 1 = 3 * t - 2 := by omega
      have h3tm2 : 3 * t - 2 < n := by omega
      have hcenter' : (⟨3 * t - 2, h3tm2⟩ : Fin n) ∈ A.1 ↔
          (⟨3 * t - 2, h3tm2⟩ : Fin n) ∈ B.1 := by
        simpa only [hct] using hcenter
      have hrem : x.1 = 3 * t ∨ x.1 = 3 * t + 1 := by omega
      rcases hrem with h | h
      · have hmod_pos : n % 3 = 1 ∨ n % 3 = 2 := by omega
        have h3t : 3 * t < n := by omega
        have hp_tail := mem_baileyCameronSet_of_pair (n := n) (a := 3 * t - 2) (b := 3 * t)
          h3tm2 h3t (by omega) (by
            rcases hmod_pos with hm | hm
            · exact Or.inr (Or.inl ⟨hm, ht, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hm, ht, rfl, Or.inl rfl⟩))
        have heq_t := heq_of_pair A B hnot h3tm2 h3t (by omega) hp_tail
        have hiff := (mem_pair_card_inter_eq
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          heq_t).2 hcenter'
        exact (Fin.ext h : x = ⟨3 * t, h3t⟩) ▸ hiff
      · have hmod2 : n % 3 = 2 := by omega
        have h3tp1 : 3 * t + 1 < n := by omega
        have hp_tail := mem_baileyCameronSet_of_pair (n := n) (a := 3 * t - 2) (b := 3 * t + 1)
          h3tm2 h3tp1 (by omega) (Or.inr (Or.inr ⟨hmod2, ht, rfl, Or.inr rfl⟩))
        have heq_t := heq_of_pair A B hnot h3tm2 h3tp1 (by omega) hp_tail
        have hiff := (mem_pair_card_inter_eq
          (fun h' ↦ by have h'' := Fin.ext_iff.mp h'; dsimp only at h''; omega)
          heq_t).2 hcenter'
        exact (Fin.ext h : x = ⟨3 * t + 1, h3tp1⟩) ▸ hiff
  exact hne (Subtype.ext (Finset.ext hmem_all))

/-- When `n ≥ 15`, any two vertices `A, B` of `J_{n,2}` or `K_{n,2}` admit a vertex `Y` in
`baileyCameronSet n` disjoint from both `A` and `B`. -/
theorem exists_mem_baileyCameronSet_disjoint {n : ℕ} (hn : 15 ≤ n)
    (A B : {s : Finset (Fin n) // s.card = 2}) :
    ∃ Y ∈ baileyCameronSet n, Disjoint A.1 Y.1 ∧ Disjoint B.1 Y.1 := by
  set t := n / 3
  have ht : 5 ≤ t := by omega
  let block : Fin t → Finset (Fin n) := fun j ↦
    {⟨3 * j.1, by have := j.isLt; omega⟩,
     ⟨3 * j.1 + 1, by have := j.isLt; omega⟩,
     ⟨3 * j.1 + 2, by have := j.isLt; omega⟩}
  have hnot_all : ¬ ∀ j : Fin t, ¬ Disjoint (A.1 ∪ B.1) (block j) := by
    intro hall
    have hex : ∀ j : Fin t, ∃ x, x ∈ A.1 ∪ B.1 ∧ x ∈ block j := fun j ↦
      Finset.not_disjoint_iff.mp (hall j)
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : f j₁ ∈ block j₁ := (hf j₁).2
      have h2 : f j₁ ∈ block j₂ := heq ▸ (hf j₂).2
      simp only [block, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
      ext; omega
    have hcard_ab : (A.1 ∪ B.1).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by rw [A.2, B.2])
    have hcard_fint : Fintype.card (Fin t) ≤ (A.1 ∪ B.1).card := by
      let g : Fin t → {x : Fin n // x ∈ A.1 ∪ B.1} := fun j ↦ ⟨f j, (hf j).1⟩
      have hginj : Function.Injective g := fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h)
      have hle := Fintype.card_le_of_injective g hginj
      simpa only [Fintype.card_coe] using hle
    rw [Fintype.card_fin] at hcard_fint
    omega
  push Not at hnot_all
  obtain ⟨j, hj_disj⟩ := hnot_all
  let Y : {s : Finset (Fin n) // s.card = 2} :=
    mkPairFin (3 * j.1) (3 * j.1 + 1) (by have := j.isLt; omega) (by have := j.isLt; omega)
      (by omega)
  have hY_sub : Y.1 ⊆ block j := by
    intro x hx
    simp only [Y, mkPairFin, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [block]
  have hdisj_AB : Disjoint (A.1 ∪ B.1) Y.1 := Disjoint.mono_right hY_sub hj_disj
  rw [Finset.disjoint_union_left] at hdisj_AB
  refine ⟨Y, mem_baileyCameronSet_of_pair (by have := j.isLt; omega) (by have := j.isLt; omega)
    (by omega) (Or.inl ⟨j.1, j.isLt, Or.inl ⟨rfl, rfl⟩⟩), hdisj_AB.1, hdisj_AB.2⟩

/-- For `n ≥ 5`, `baileyCameronSet n` is a metric generator of `kneserGraph (Fin n) 2`. -/
theorem isMetricGenerator_kneserGraph_two_baileyCameronSet {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) 2).IsMetricGenerator
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  have hconn := connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
  rw [hconn.isMetricGenerator_iff_dist]
  intro A B hne
  by_cases hA : A ∈ baileyCameronSet n
  · refine ⟨A, hA, ?_⟩
    rw [SimpleGraph.dist_self]
    exact (hconn.pos_dist_of_ne hne).ne
  · by_cases hB : B ∈ baileyCameronSet n
    · refine ⟨B, hB, ?_⟩
      rw [SimpleGraph.dist_self]
      exact (hconn.pos_dist_of_ne hne.symm).ne'
    · have hj_gen :=
        ((SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2)
          (by simpa using by omega)).isMetricGenerator_iff_dist
          (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2})).mp
          (isMetricGenerator_johnsonGraph_two_baileyCameronSet (by omega))
      obtain ⟨X, hX, hdj⟩ := hj_gen hne
      have hAX : A ≠ X := fun h ↦ hA (h ▸ hX)
      have hBX : B ≠ X := fun h ↦ hB (h ▸ hX)
      refine ⟨X, hX, ?_⟩
      rw [SimpleGraph.dist_comm (u := X) (v := A),
        SimpleGraph.dist_comm (u := X) (v := B),
        dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hAX,
        dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hBX]
      have hleA : (SimpleGraph.johnsonGraph (Fin n) 2).dist A X ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      have hleB : (SimpleGraph.johnsonGraph (Fin n) 2).dist B X ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      rw [SimpleGraph.dist_comm (u := X) (v := A),
        SimpleGraph.dist_comm (u := X) (v := B)] at hdj
      omega

end MetricDimensionPrelim

end Papers.arxiv_2605_06837

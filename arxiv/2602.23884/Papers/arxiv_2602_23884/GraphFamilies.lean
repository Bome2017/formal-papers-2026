module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandor E. Tuñón-Andrés,
   Alejandro Estrada-Moreno, and Juan A. Rodríguez-Velázquez, "The Equidistant Dimension of
   Corona Product Graphs", arXiv:2602.23884 (v1), https://arxiv.org/abs/2602.23884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2602_23884.GeneralBounds

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Equidistant Dimension of Corona Products over Classical Graph Families

Lean 4 formalization of the exact equidistant dimension formulas for Frucht--Harary corona products
`G.corona H` where the base graph `G` ranges over the eight classical families of `arXiv:2602.23884`
(`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`,
Subsection `\label{Sec:Computation}`, lines 751--808): complete graphs, complete bipartite graphs,
bistar (double-star) graphs, complete multipartite graphs, wheel graphs, hypercube graphs, path
graphs, and cycle graphs.

## Main declarations

- **Complete graphs ($K_n \odot H$)**: `equidistantDim_top_corona`,
  `toNat_equidistantDim_top_corona`, `equidistantDim_completeGraph_corona`,
  `toNat_equidistantDim_completeGraph_corona`.
- **Complete bipartite graphs ($K_{r, s} \odot H$)**:
  `equidistantDim_completeBipartiteGraph_corona_of_card_le`,
  `equidistantDim_completeBipartiteGraph_corona`,
  `toNat_equidistantDim_completeBipartiteGraph_corona`.
- **Bistar / double-star graphs ($K_2(r, s) \odot H$)**:
  `equidistantDim_doubleStar_corona`, `toNat_equidistantDim_doubleStar_corona`,
  `equidistantDim_bistar_partite_corona`, `toNat_equidistantDim_bistar_partite_corona`,
  `equidistantDim_doubleStar_corona_ne_pendant_formula`,
  `equidistantDim_doubleStar_one_one_corona_unit`.
- **Complete multipartite graphs ($K_{n_1, \ldots, n_p} \odot H$, $p \ge 3$)**:
  `equidistantDim_completeMultipartiteGraph_of_three_le_card_corona`,
  `equidistantDim_completeMultipartiteGraph_corona`,
  `toNat_equidistantDim_completeMultipartiteGraph_corona`.
- **Wheel graphs ($W_n \odot H$, $n \ge 4$)**:
  `equidistantDim_wheelGraph_corona`, `toNat_equidistantDim_wheelGraph_corona`,
  `equidistantDim_wheelGraph_order_corona`, `toNat_equidistantDim_wheelGraph_order_corona`.
- **Hypercube graphs ($Q_n \odot H$, $n \ge 1$)**:
  `equidistantDim_hypercubeGraph_corona`, `toNat_equidistantDim_hypercubeGraph_corona`.
- **Path graphs ($P_n \odot H$, $n \ge 1$)**:
  `equidistantDim_pathGraph_corona`, `toNat_equidistantDim_pathGraph_corona`.
- **Cycle graphs ($C_n \odot H$, $n \ge 1$)**:
  `equidistantDim_cycleGraph_corona`, `equidistantDim_cycleGraph_corona_div`,
  `toNat_equidistantDim_cycleGraph_corona`.

## Source correspondence

`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`:
- `\label{familieseqidim}` (i): `equidistantDim_top_corona`, `toNat_equidistantDim_top_corona`,
  `equidistantDim_completeGraph_corona`, `toNat_equidistantDim_completeGraph_corona`.
- `\label{familieseqidim}` (ii): `equidistantDim_completeBipartiteGraph_corona_of_card_le`,
  `equidistantDim_completeBipartiteGraph_corona`,
  `toNat_equidistantDim_completeBipartiteGraph_corona`.
- `\label{familieseqidim}` (iii): `equidistantDim_bistar_partite_corona`,
  `toNat_equidistantDim_bistar_partite_corona`, `equidistantDim_doubleStar_corona`,
  `toNat_equidistantDim_doubleStar_corona`,
  `equidistantDim_doubleStar_corona_ne_pendant_formula`,
  `equidistantDim_doubleStar_one_one_corona_unit`.
- `\label{familieseqidim}` (iv):
  `equidistantDim_completeMultipartiteGraph_of_three_le_card_corona`,
  `equidistantDim_completeMultipartiteGraph_corona`,
  `toNat_equidistantDim_completeMultipartiteGraph_corona`.
- `\label{familieseqidim}` (v): `equidistantDim_wheelGraph_corona`,
  `toNat_equidistantDim_wheelGraph_corona`, `equidistantDim_wheelGraph_order_corona`,
  `toNat_equidistantDim_wheelGraph_order_corona`.
- `\label{familieseqidim}` (vi): `equidistantDim_hypercubeGraph_corona`,
  `toNat_equidistantDim_hypercubeGraph_corona`.
- `\label{familieseqidim}` (vii): `equidistantDim_pathGraph_corona`,
  `toNat_equidistantDim_pathGraph_corona`.
- `\label{familieseqidim}` (viii): `equidistantDim_cycleGraph_corona`,
  `equidistantDim_cycleGraph_corona_div`, `toNat_equidistantDim_cycleGraph_corona`.

## Formalization Notes

In `arXiv:2602.23884` (`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`,
`\label{familieseqidim}`(iii) and proof line 793), the bistar $K_2(r, s)$ is introduced without an
explicit parameter convention and its proof states that $K_2(r, s)$ has partite sets of
cardinalities $r$ and $s$, giving $\xi(K_2(r, s) \odot H) = r \cdot \mathrm{n}(H) + s$
($1 \le r \le s$). Under the partite-set-size parameterization ($K_2(r, s)$ of order $r + s$ with
$r - 1$ and $s - 1$ pendant leaves, modeled by `doubleStar (r - 1) (s - 1)`), this formula holds as
stated (`equidistantDim_bistar_partite_corona`). Under the alternative pendant-leaf
parameterization ($r$ and $s$ pendant leaves attached to the two adjacent centers, order
$r + s + 2$, modeled directly by `doubleStar r s`), the partite sets have cardinalities $r + 1$ and
$s + 1$ and the equidistant dimension is $(r + 1)\mathrm{n}(H) + (s + 1)$
(`equidistantDim_doubleStar_corona`), which strictly exceeds $r \cdot \mathrm{n}(H) + s$
(`equidistantDim_doubleStar_corona_ne_pendant_formula`,
`equidistantDim_doubleStar_one_one_corona_unit`). In proof item (ii) (line 791),
$\xi(K_2(r, s) \odot H)$ is also a typographical slip for $\xi(K_{r, s} \odot H)$.
-/

@[expose] public section

namespace Papers.arxiv_2602_23884

open SimpleGraph

/-! ### 1. Complete Graphs -/

section CompleteGraph

variable {V W : Type*}

/-- For any finite type `V` with `2 ≤ Fintype.card V` and finite nonempty `W`, the equidistant
dimension of `(⊤ : SimpleGraph V).corona H` equals `Nat.card W + 1` when `Fintype.card V = 2` and
`Fintype.card V` otherwise. -/
theorem equidistantDim_top_corona [Fintype V] [Finite W] [Nonempty W]
    (hV : 2 ≤ Fintype.card V) (H : SimpleGraph W) :
    ((⊤ : SimpleGraph V).corona H).equidistantDim =
      if Fintype.card V = 2 then (Nat.card W : ℕ∞) + 1 else (Fintype.card V : ℕ∞) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := ⟨fun x y ↦ by
    by_cases h : x = y
    · exact h ▸ .refl _
    · exact Adj.reachable h⟩
  split_ifs with h2
  · have huniv_ncard : (Set.univ : Set V).ncard = 2 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, h2]
    obtain ⟨u, v, huv, huniv_eq⟩ := Set.ncard_eq_two.mp huniv_ncard
    let A : Set V := {u}
    let B : Set V := {v}
    have hdisj : Disjoint A B := Set.disjoint_singleton.mpr huv
    have hAB : A ∪ B = Set.univ := by
      rw [huniv_eq]
      ext z
      simp [A, B, or_comm]
    have hBip : (⊤ : SimpleGraph V).IsBipartiteWith A B := by
      refine ⟨hdisj, fun x y hxy ↦ ?_⟩
      rw [top_adj] at hxy
      have hx : x = u ∨ x = v := by
        have hx' : x ∈ ({u, v} : Set V) := huniv_eq ▸ Set.mem_univ x
        simpa using hx'
      have hy : y = u ∨ y = v := by
        have hy' : y ∈ ({u, v} : Set V) := huniv_eq ▸ Set.mem_univ y
        simpa using hy'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    have hcardA : A.ncard = 1 := Set.ncard_singleton u
    have hcardB : B.ncard = 1 := Set.ncard_singleton v
    rw [equidistantDim_corona_of_isBipartiteWith hconn hBip hAB (by omega) H, hcardA, hcardB]
    simp
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hvc0 : (⊤ : SimpleGraph V).emptyBisectorGraph.vertexCoverNum = 0 :=
      vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_top_of_three_le_card h3)
    rw [(equidistantDim_corona_eq_card_iff hconn).mpr (Or.inl hvc0), Nat.card_eq_fintype_card]

/-- Natural-number form of `equidistantDim_top_corona` for `2 ≤ Fintype.card V` and finite
nonempty `W`. -/
theorem toNat_equidistantDim_top_corona [Fintype V] [Finite W] [Nonempty W]
    (hV : 2 ≤ Fintype.card V) (H : SimpleGraph W) :
    ((⊤ : SimpleGraph V).corona H).equidistantDim.toNat =
      if Fintype.card V = 2 then Nat.card W + 1 else Fintype.card V := by
  rw [equidistantDim_top_corona hV H]
  split_ifs <;> norm_cast

/-- For `2 ≤ n` and finite nonempty `W`, the equidistant dimension of
`(⊤ : SimpleGraph (Fin n)).corona H` equals `Nat.card W + 1` if `n = 2` and `n` otherwise. -/
theorem equidistantDim_completeGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin n)).corona H).equidistantDim =
      if n = 2 then (Nat.card W : ℕ∞) + 1 else (n : ℕ∞) := by
  simpa [Fintype.card_fin] using equidistantDim_top_corona (V := Fin n) (by simpa using hn) H

/-- Natural-number form of `equidistantDim_completeGraph_corona` for `2 ≤ n` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_completeGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin n)).corona H).equidistantDim.toNat =
      if n = 2 then Nat.card W + 1 else n := by
  rw [equidistantDim_completeGraph_corona hn H]
  split_ifs <;> norm_cast

end CompleteGraph

/-! ### 2. Complete Bipartite Graphs -/

section CompleteBipartiteGraph

variable {A B W : Type*}

/-- For finite nonempty types `A, B, W` with `Nat.card A ≤ Nat.card B`, the equidistant dimension
of `(completeBipartiteGraph A B).corona H` equals `Nat.card A * Nat.card W + Nat.card B`. -/
theorem equidistantDim_completeBipartiteGraph_corona_of_card_le
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] [Finite W] [Nonempty W]
    (hle : Nat.card A ≤ Nat.card B) (H : SimpleGraph W) :
    ((completeBipartiteGraph A B).corona H).equidistantDim =
      (Nat.card A : ℕ∞) * (Nat.card W : ℕ∞) + (Nat.card B : ℕ∞) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty (A ⊕ B) := ⟨Sum.inl a₀⟩
  have hreach : ∀ x : A ⊕ B, (completeBipartiteGraph A B).Reachable x (Sum.inr b₀)
    | .inl a => Adj.reachable (by simp)
    | .inr b => (Adj.reachable
        (by simp : (completeBipartiteGraph A B).Adj (.inr b) (.inl a₀))).trans
        (Adj.reachable (by simp))
  have hconn : (completeBipartiteGraph A B).Connected :=
    ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  let SA : Set (A ⊕ B) := Set.range Sum.inl
  let SB : Set (A ⊕ B) := Set.range Sum.inr
  have hdisj : Disjoint SB SA := Set.disjoint_left.mpr <| by
    rintro _ ⟨b, rfl⟩ ⟨a, h⟩
    exact Sum.inl_ne_inr h
  have hBip : (completeBipartiteGraph A B).IsBipartiteWith SB SA := by
    refine ⟨hdisj, fun x y hxy ↦ ?_⟩
    rcases x with a | b <;> rcases y with a' | b' <;> simp at hxy
    · exact Or.inr ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inl ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
  have huniv : SB ∪ SA = Set.univ := by
    ext (a | b) <;> simp [SA, SB]
  have hcardA : SA.ncard = Nat.card A := by
    dsimp [SA]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
  have hcardB : SB.ncard = Nat.card B := by
    dsimp [SB]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
  rw [equidistantDim_corona_of_isBipartiteWith hconn hBip huniv (by omega) H, hcardA, hcardB]

/-- For `1 ≤ r`, `r ≤ s`, and finite nonempty `W`, the equidistant dimension of
`(completeBipartiteGraph (Fin r) (Fin s)).corona H` equals `r * Nat.card W + s`. -/
theorem equidistantDim_completeBipartiteGraph_corona [Finite W] [Nonempty W] {r s : ℕ}
    (hr : 1 ≤ r) (hs : r ≤ s) (H : SimpleGraph W) :
    ((completeBipartiteGraph (Fin r) (Fin s)).corona H).equidistantDim =
      (r : ℕ∞) * (Nat.card W : ℕ∞) + (s : ℕ∞) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hr.trans hs⟩⟩
  simpa [Nat.card_fin] using
    equidistantDim_completeBipartiteGraph_corona_of_card_le (A := Fin r) (B := Fin s)
      (by simpa [Nat.card_fin] using hs) H

/-- Natural-number form of `equidistantDim_completeBipartiteGraph_corona` for `1 ≤ r`, `r ≤ s`,
and finite nonempty `W`. -/
theorem toNat_equidistantDim_completeBipartiteGraph_corona [Finite W] [Nonempty W] {r s : ℕ}
    (hr : 1 ≤ r) (hs : r ≤ s) (H : SimpleGraph W) :
    ((completeBipartiteGraph (Fin r) (Fin s)).corona H).equidistantDim.toNat =
      r * Nat.card W + s := by
  rw [equidistantDim_completeBipartiteGraph_corona hr hs H]
  norm_cast

end CompleteBipartiteGraph

/-! ### 3. Bistar (Double-Star) Graphs -/

section Bistar

variable {W : Type*}

private def bistarSide {a b : ℕ} : Option (Fin a) ⊕ Option (Fin b) → Bool
  | .inl none => true
  | .inl (some _) => false
  | .inr none => false
  | .inr (some _) => true

/-- For all `a b : ℕ` with `a ≤ b` and finite nonempty `W`, the corona of `doubleStar a b` (`a`
pendant leaves at the left center and `b` pendant leaves at the right center, total order
`a + b + 2`) with `H` has equidistant dimension `(a + 1) * Nat.card W + (b + 1)`. -/
theorem equidistantDim_doubleStar_corona [Finite W] [Nonempty W] {a b : ℕ} (hab : a ≤ b)
    (H : SimpleGraph W) :
    ((doubleStar a b).corona H).equidistantDim =
      ((a + 1 : ℕ) : ℕ∞) * (Nat.card W : ℕ∞) + ((b + 1 : ℕ) : ℕ∞) := by
  let A : Set (Option (Fin a) ⊕ Option (Fin b)) := {x | bistarSide x = true}
  let B : Set (Option (Fin a) ⊕ Option (Fin b)) := {x | bistarSide x = false}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy ↦ by
    dsimp [A, B] at hx hy
    rw [hx] at hy
    cases hy
  have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    dsimp [A, B]
    cases bistarSide x <;> simp
  have hBip : (doubleStar a b).IsBipartiteWith A B := by
    refine ⟨hdisj, fun x y hxy ↦ ?_⟩
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
      simp [A, B, bistarSide] at hxy ⊢
  let fA : Option (Fin b) → Option (Fin a) ⊕ Option (Fin b)
    | none => .inl none
    | some j => .inr (some j)
  have hfA_inj : Function.Injective fA := by
    rintro (_ | j₁) (_ | j₂) h <;> simp_all [fA]
  have hfA_img : fA '' Set.univ = A := by
    ext x
    refine ⟨by rintro ⟨(_ | j), -, rfl⟩ <;> rfl, fun hx ↦ ?_⟩
    rcases x with (_ | i) | (_ | j)
    · exact ⟨none, trivial, rfl⟩
    · cases hx
    · cases hx
    · exact ⟨some j, trivial, rfl⟩
  have hcardA : A.ncard = b + 1 := by
    rw [← hfA_img, Set.ncard_image_of_injective _ hfA_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  let fB : Option (Fin a) → Option (Fin a) ⊕ Option (Fin b)
    | none => .inr none
    | some i => .inl (some i)
  have hfB_inj : Function.Injective fB := by
    rintro (_ | i₁) (_ | i₂) h <;> simp_all [fB]
  have hfB_img : fB '' Set.univ = B := by
    ext x
    refine ⟨by rintro ⟨(_ | i), -, rfl⟩ <;> rfl, fun hx ↦ ?_⟩
    rcases x with (_ | i) | (_ | j)
    · cases hx
    · exact ⟨some i, trivial, rfl⟩
    · exact ⟨none, trivial, rfl⟩
    · cases hx
  have hcardB : B.ncard = a + 1 := by
    rw [← hfB_img, Set.ncard_image_of_injective _ hfB_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  rw [equidistantDim_corona_of_isBipartiteWith (isTree_doubleStar a b).connected hBip huniv
    (by omega) H, hcardA, hcardB]

/-- Natural-number form of `equidistantDim_doubleStar_corona` for `a ≤ b` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_doubleStar_corona [Finite W] [Nonempty W] {a b : ℕ} (hab : a ≤ b)
    (H : SimpleGraph W) :
    ((doubleStar a b).corona H).equidistantDim.toNat = (a + 1) * Nat.card W + (b + 1) := by
  rw [equidistantDim_doubleStar_corona hab H]
  norm_cast

/-- Under the partite-set-size parameterization of the bistar (`doubleStar (r - 1) (s - 1)` of
order `r + s`, whose partite sets have cardinalities `r` and `s`), for `1 ≤ r`, `r ≤ s`, and
finite nonempty `W`, the equidistant dimension of `((doubleStar (r - 1) (s - 1)).corona H)` equals
`r * Nat.card W + s`. -/
theorem equidistantDim_bistar_partite_corona [Finite W] [Nonempty W] {r s : ℕ}
    (hr : 1 ≤ r) (hs : r ≤ s) (H : SimpleGraph W) :
    ((doubleStar (r - 1) (s - 1)).corona H).equidistantDim =
      (r : ℕ∞) * (Nat.card W : ℕ∞) + (s : ℕ∞) := by
  rw [equidistantDim_doubleStar_corona (by omega : r - 1 ≤ s - 1) H,
    Nat.sub_add_cancel hr, Nat.sub_add_cancel (hr.trans hs)]

/-- Natural-number form of `equidistantDim_bistar_partite_corona` for `1 ≤ r`, `r ≤ s`, and finite
nonempty `W`. -/
theorem toNat_equidistantDim_bistar_partite_corona [Finite W] [Nonempty W] {r s : ℕ}
    (hr : 1 ≤ r) (hs : r ≤ s) (H : SimpleGraph W) :
    ((doubleStar (r - 1) (s - 1)).corona H).equidistantDim.toNat = r * Nat.card W + s := by
  rw [equidistantDim_bistar_partite_corona hr hs H]
  norm_cast

/-- Under the pendant-leaf parameterization (`doubleStar r s` of order `r + s + 2` with `r ≤ s`),
the corona equidistant dimension is strictly larger than `r * Nat.card W + s` for every finite
nonempty `W` and graph `H : SimpleGraph W`. -/
theorem equidistantDim_doubleStar_corona_ne_pendant_formula [Finite W] [Nonempty W] {r s : ℕ}
    (hrs : r ≤ s) (H : SimpleGraph W) :
    ((doubleStar r s).corona H).equidistantDim ≠ (r : ℕ∞) * (Nat.card W : ℕ∞) + (s : ℕ∞) := by
  rw [equidistantDim_doubleStar_corona hrs H]
  have hw : 1 ≤ Nat.card W := Nat.card_pos
  have hne : (r + 1) * Nat.card W + (s + 1) ≠ r * Nat.card W + s := by
    rw [add_mul, one_mul]
    omega
  exact_mod_cast hne

/-- Concrete witness at `r = 1`, `s = 1`, `W = Unit`, `H = ⊥`: `(doubleStar 1 1).corona ⊥` (`P_4`
corona `K_1`, order `8`) has equidistant dimension `4`, whereas `1 * Nat.card Unit + 1 = 2`. -/
theorem equidistantDim_doubleStar_one_one_corona_unit :
    ((doubleStar 1 1).corona (⊥ : SimpleGraph Unit)).equidistantDim = 4 ∧
      ((doubleStar 1 1).corona (⊥ : SimpleGraph Unit)).equidistantDim ≠
        1 * (Nat.card Unit : ℕ∞) + 1 := by
  refine ⟨?_, equidistantDim_doubleStar_corona_ne_pendant_formula le_rfl (⊥ : SimpleGraph Unit)⟩
  rw [equidistantDim_doubleStar_corona le_rfl (⊥ : SimpleGraph Unit), Nat.card_unique]
  norm_num

end Bistar

/-! ### 4. Complete Multipartite Graphs -/

section CompleteMultipartiteGraph

variable {ι W : Type*} {Parts : ι → Type*}

/-- For any finite index type `ι` with `3 ≤ Fintype.card ι`, finite nonempty part types `Parts i`,
and finite nonempty `W`, the equidistant dimension of `(completeMultipartiteGraph Parts).corona H`
equals the total base order `∑ i, Nat.card (Parts i)`. -/
theorem equidistantDim_completeMultipartiteGraph_of_three_le_card_corona
    [Fintype ι] [∀ i, Finite (Parts i)] [Finite W] [Nonempty W]
    (hp : 3 ≤ Fintype.card ι) (hne : ∀ i, Nonempty (Parts i)) (H : SimpleGraph W) :
    ((completeMultipartiteGraph Parts).corona H).equidistantDim =
      ((∑ i : ι, Nat.card (Parts i) : ℕ) : ℕ∞) := by
  classical
  have : ∀ i, Fintype (Parts i) := fun i ↦ Fintype.ofFinite (Parts i)
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Σ i, Parts i) := ⟨⟨hι.some, (hne hι.some).some⟩⟩
  have hconn : (completeMultipartiteGraph Parts).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u.1 = v.1
    · have hlt : ({u.1} : Finset ι).card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_singleton, Finset.card_univ]
        omega
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_singleton] at hk
      let z : Σ i, Parts i := ⟨k, (hne k).some⟩
      have hadj1 : (completeMultipartiteGraph Parts).Adj u z := Ne.symm hk
      have hadj2 : (completeMultipartiteGraph Parts).Adj z v := fun h ↦ hk (h.trans huv.symm)
      exact hadj1.reachable.trans hadj2.reachable
    · exact Adj.reachable huv
  have hvc0 : (completeMultipartiteGraph Parts).emptyBisectorGraph.vertexCoverNum = 0 :=
    vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_completeMultipartite_eq_bot hp hne)
  rw [(equidistantDim_corona_eq_card_iff hconn).mpr (Or.inl hvc0)]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ (Nat.card_eq_fintype_card (α := Parts i)).symm

/-- For `3 ≤ p`, positive part sizes `n : Fin p → ℕ` (`∀ i, 1 ≤ n i`), and finite nonempty `W`,
the equidistant dimension of `(completeMultipartiteGraph (fun i ↦ Fin (n i))).corona H` equals
`∑ i, n i`. -/
theorem equidistantDim_completeMultipartiteGraph_corona [Finite W] [Nonempty W]
    {p : ℕ} {n : Fin p → ℕ} (hp : 3 ≤ p) (hn : ∀ i, 1 ≤ n i) (H : SimpleGraph W) :
    ((completeMultipartiteGraph (fun i : Fin p ↦ Fin (n i))).corona H).equidistantDim =
      ((∑ i : Fin p, n i : ℕ) : ℕ∞) := by
  have hne : ∀ i : Fin p, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  rw [equidistantDim_completeMultipartiteGraph_of_three_le_card_corona
    (by simpa [Fintype.card_fin] using hp) hne H]
  simp

/-- Natural-number form of `equidistantDim_completeMultipartiteGraph_corona` for `3 ≤ p`,
`∀ i, 1 ≤ n i`, and finite nonempty `W`. -/
theorem toNat_equidistantDim_completeMultipartiteGraph_corona [Finite W] [Nonempty W]
    {p : ℕ} {n : Fin p → ℕ} (hp : 3 ≤ p) (hn : ∀ i, 1 ≤ n i) (H : SimpleGraph W) :
    ((completeMultipartiteGraph (fun i : Fin p ↦ Fin (n i))).corona H).equidistantDim.toNat =
      ∑ i : Fin p, n i := by
  rw [equidistantDim_completeMultipartiteGraph_corona hp hn H, ENat.toNat_natCast]

end CompleteMultipartiteGraph

/-! ### 5. Wheel Graphs -/

section WheelGraph

variable {W : Type*}

private def wheelGraphIsoJoinCycle (m : ℕ) :
    wheelGraph m ≃g (⊤ : SimpleGraph Unit).join (cycleGraph m) where
  toFun
    | none => .inl ()
    | some i => .inr i
  invFun
    | .inl _ => none
    | .inr i => some i
  left_inv
    | none | some _ => rfl
  right_inv
    | .inl () | .inr _ => rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp

/-- For `3 ≤ m` and finite nonempty `W`, the wheel `wheelGraph m` (of order `m + 1`, consisting of
a hub joined to `cycleGraph m`) satisfies `((wheelGraph m).corona H).equidistantDim = m + 1`. -/
theorem equidistantDim_wheelGraph_corona [Finite W] [Nonempty W] {m : ℕ} (hm : 3 ≤ m)
    (H : SimpleGraph W) :
    ((wheelGraph m).corona H).equidistantDim = ((m + 1 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : NeZero m := ⟨by omega⟩
  have hniso : ∀ v : Fin m, ¬ (cycleGraph m).IsIsolated v := fun v hiso ↦
    hiso (v + 1) (TauCeti.cycleGraph_adj_add_one hm v)
  have hiso := Iso.coronaCongr (wheelGraphIsoJoinCycle m) (Iso.refl (G := H))
  rw [hiso.equidistantDim_eq, equidistantDim_join_corona (Or.inr hniso) H, Nat.card_unique,
    Nat.card_fin, add_comm]
  norm_cast

/-- Natural-number form of `equidistantDim_wheelGraph_corona` for `3 ≤ m` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_wheelGraph_corona [Finite W] [Nonempty W] {m : ℕ} (hm : 3 ≤ m)
    (H : SimpleGraph W) :
    ((wheelGraph m).corona H).equidistantDim.toNat = m + 1 := by
  rw [equidistantDim_wheelGraph_corona hm H, ENat.toNat_natCast]

/-- Order-indexed wheel formula: for `4 ≤ n` and finite nonempty `W`, the wheel `wheelGraph (n - 1)`
of order `n` satisfies `((wheelGraph (n - 1)).corona H).equidistantDim = n`. -/
theorem equidistantDim_wheelGraph_order_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph W) :
    ((wheelGraph (n - 1)).corona H).equidistantDim = (n : ℕ∞) := by
  rw [equidistantDim_wheelGraph_corona (by omega : 3 ≤ n - 1) H,
    Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- Natural-number form of `equidistantDim_wheelGraph_order_corona` for `4 ≤ n` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_wheelGraph_order_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph W) :
    ((wheelGraph (n - 1)).corona H).equidistantDim.toNat = n := by
  rw [equidistantDim_wheelGraph_order_corona hn H, ENat.toNat_natCast]

end WheelGraph

/-! ### 6. Hypercube Graphs -/

section HypercubeGraph

variable {W : Type*}

private def hypercubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j = true).card

private lemma hypercubeWeight_mod_two_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hypercubeWeight (Function.update x i (!x i)) % 2 = 1 - hypercubeWeight x % 2 := by
  set y := Function.update x i (!x i)
  cases hxi : x i
  · have hins : (Finset.univ.filter fun j : Fin n ↦ y j = true) =
        insert i (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
      ext j
      by_cases hji : j = i <;> simp_all [y]
    have hnotmem : i ∉ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    have hcard : hypercubeWeight y = hypercubeWeight x + 1 := by
      dsimp [hypercubeWeight]
      rw [hins, Finset.card_insert_of_notMem hnotmem]
    omega
  · have herase : (Finset.univ.filter fun j : Fin n ↦ y j = true) =
        (Finset.univ.filter fun j : Fin n ↦ x j = true).erase i := by
      ext j
      by_cases hji : j = i <;> simp_all [y]
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    have hcard : hypercubeWeight y + 1 = hypercubeWeight x := by
      dsimp [hypercubeWeight]
      rw [herase]
      exact Finset.card_erase_add_one hmem
    omega

/-- For `1 ≤ n` and finite nonempty `W`, the equidistant dimension of `(hypercubeGraph n).corona H`
equals `2 ^ (n - 1) * (Nat.card W + 1)`. -/
theorem equidistantDim_hypercubeGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((hypercubeGraph n).corona H).equidistantDim =
      ((2 ^ (n - 1) : ℕ) : ℕ∞) * ((Nat.card W : ℕ∞) + 1) := by
  let A : Set (Fin n → Bool) := {x | hypercubeWeight x % 2 = 0}
  let B : Set (Fin n → Bool) := {x | hypercubeWeight x % 2 = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at hx hy
    omega
  have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hBip : (hypercubeGraph n).IsBipartiteWith A B := by
    refine ⟨hdisj, fun x y hadj ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    have hmod := hypercubeWeight_mod_two_update_not x i
    simp only [A, B, Set.mem_ofPred_eq]
    omega
  let i₀ : Fin n := ⟨0, hn⟩
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hflip_inv : Function.Involutive flip := fun x ↦ by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hflip_img : flip '' A = B := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨flip y, ?_, hflip_inv y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [A, B, flip, Set.mem_ofPred_eq] at hx ⊢
      have := hypercubeWeight_mod_two_update_not x i₀
      omega
    · simp only [A, B, flip, Set.mem_ofPred_eq] at hy ⊢
      have := hypercubeWeight_mod_two_update_not y i₀
      omega
  have hBA_eq : B.ncard = A.ncard := by
    rw [← hflip_img, Set.ncard_image_of_injective A hflip_inv.injective]
  have hsum : A.ncard + B.ncard = 2 ^ n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B), huniv, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    ring
  have hcardA : A.ncard = 2 ^ (n - 1) := by omega
  have hcardB : B.ncard = 2 ^ (n - 1) := by omega
  rw [equidistantDim_corona_of_isBipartiteWith (connected_hypercubeGraph n) hBip huniv
    (by omega) H, hcardA, hcardB, mul_add, mul_one]

/-- Natural-number form of `equidistantDim_hypercubeGraph_corona` for `1 ≤ n` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_hypercubeGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((hypercubeGraph n).corona H).equidistantDim.toNat = 2 ^ (n - 1) * (Nat.card W + 1) := by
  rw [equidistantDim_hypercubeGraph_corona hn H]
  norm_cast

end HypercubeGraph

/-! ### 7. Path Graphs and Cycle Graphs -/

section PathAndCycleGraphs

variable {W : Type*}

private lemma ncard_fin_even (n : ℕ) :
    {i : Fin n | i.val % 2 = 0}.ncard = (n + 1) / 2 := by
  let f : Fin ((n + 1) / 2) → Fin n := fun k ↦ ⟨2 * k.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    omega)
  have hf_img : f '' Set.univ = {i : Fin n | i.val % 2 = 0} := by
    ext i
    refine ⟨by rintro ⟨k, -, rfl⟩; dsimp [f]; omega, fun hi ↦ ?_⟩
    dsimp at hi
    refine ⟨⟨i.val / 2, by omega⟩, trivial, Fin.ext ?_⟩
    dsimp [f]
    omega
  rw [← hf_img, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]

private lemma ncard_fin_odd (n : ℕ) :
    {i : Fin n | i.val % 2 = 1}.ncard = n / 2 := by
  let f : Fin (n / 2) → Fin n := fun k ↦ ⟨2 * k.val + 1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    omega)
  have hf_img : f '' Set.univ = {i : Fin n | i.val % 2 = 1} := by
    ext i
    refine ⟨by rintro ⟨k, -, rfl⟩; dsimp [f]; omega, fun hi ↦ ?_⟩
    dsimp at hi
    refine ⟨⟨i.val / 2, by omega⟩, trivial, Fin.ext ?_⟩
    dsimp [f]
    omega
  rw [← hf_img, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]

/-- For `1 ≤ n` and finite nonempty `W`, the equidistant dimension of `(pathGraph n).corona H`
equals `(n / 2) * Nat.card W + (n + 1) / 2`. -/
theorem equidistantDim_pathGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((pathGraph n).corona H).equidistantDim =
      ((n / 2 : ℕ) : ℕ∞) * (Nat.card W : ℕ∞) + (((n + 1) / 2 : ℕ) : ℕ∞) := by
  let A : Set (Fin n) := {i : Fin n | i.val % 2 = 0}
  let B : Set (Fin n) := {i : Fin n | i.val % 2 = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at hx hy
    omega
  have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ by
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hBip : (pathGraph n).IsBipartiteWith A B := by
    refine ⟨hdisj, fun u v hadj ↦ ?_⟩
    rw [pathGraph_adj] at hadj
    simp only [A, B, Set.mem_ofPred_eq]
    omega
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hcardA : A.ncard = (n + 1) / 2 := ncard_fin_even n
  have hcardB : B.ncard = n / 2 := ncard_fin_odd n
  rw [equidistantDim_corona_of_isBipartiteWith hconn hBip huniv (by omega) H, hcardA, hcardB]

/-- Natural-number form of `equidistantDim_pathGraph_corona` for `1 ≤ n` and finite nonempty `W`. -/
theorem toNat_equidistantDim_pathGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((pathGraph n).corona H).equidistantDim.toNat = (n / 2) * Nat.card W + (n + 1) / 2 := by
  rw [equidistantDim_pathGraph_corona hn H]
  norm_cast

/-- For `1 ≤ n` and finite nonempty `W`, the equidistant dimension of `(cycleGraph n).corona H`
equals `n` when `n % 2 = 1`, and `(n / 2) * (Nat.card W + 1)` when `n % 2 = 0`. -/
theorem equidistantDim_cycleGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((cycleGraph n).corona H).equidistantDim =
      if n % 2 = 1 then (n : ℕ∞) else ((n / 2 : ℕ) : ℕ∞) * ((Nat.card W : ℕ∞) + 1) := by
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hconn : (cycleGraph (2 * k + 1)).Connected := connected_cycleGraph_add_one
    have hvc0 : (cycleGraph (2 * k + 1)).emptyBisectorGraph.vertexCoverNum = 0 :=
      vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_cycleGraph_odd_eq_bot k)
    rw [(equidistantDim_corona_eq_card_iff hconn).mpr (Or.inl hvc0), Nat.card_fin]
  · have h2 : 2 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hconn : (cycleGraph n).Connected := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact connected_cycleGraph_add_one
    let A : Set (Fin n) := {i : Fin n | i.val % 2 = 0}
    let B : Set (Fin n) := {i : Fin n | i.val % 2 = 1}
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy ↦ by
      simp only [A, B, Set.mem_ofPred_eq] at hx hy
      omega
    have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ by
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
      omega
    have hstep_mod : ∀ u : Fin n, (u + 1).val % 2 = (u.val + 1) % 2 := fun u ↦ by
      have h1 : (1 : Fin n).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1]
      exact Nat.mod_mod_of_dvd (u.val + 1) ⟨n / 2, by omega⟩
    have hBip : (cycleGraph n).IsBipartiteWith A B := by
      refine ⟨hdisj, fun u v hadj ↦ ?_⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · have hm := hstep_mod u
        simp only [A, B, Set.mem_ofPred_eq]
        omega
      · have hm := hstep_mod v
        simp only [A, B, Set.mem_ofPred_eq]
        omega
    have hcardA : A.ncard = n / 2 := by
      rw [ncard_fin_even n]
      omega
    have hcardB : B.ncard = n / 2 := ncard_fin_odd n
    rw [equidistantDim_corona_of_isBipartiteWith hconn hBip huniv (by omega) H,
      hcardA, hcardB, mul_add, mul_one]

/-- Exact-division form of `equidistantDim_cycleGraph_corona` for `1 ≤ n` and finite nonempty `W`,
matching `n * (Nat.card W + 1) / 2` when `n % 2 = 0`. -/
theorem equidistantDim_cycleGraph_corona_div [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((cycleGraph n).corona H).equidistantDim =
      if n % 2 = 1 then (n : ℕ∞) else ((n * (Nat.card W + 1) / 2 : ℕ) : ℕ∞) := by
  rw [equidistantDim_cycleGraph_corona hn H]
  split_ifs with hodd
  · rfl
  · have hdiv : n * (Nat.card W + 1) / 2 = (n / 2) * (Nat.card W + 1) := by
      have hn2 : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn2]
      rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hdiv]
    norm_cast

/-- Natural-number form of `equidistantDim_cycleGraph_corona` for `1 ≤ n` and finite nonempty
`W`. -/
theorem toNat_equidistantDim_cycleGraph_corona [Finite W] [Nonempty W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) :
    ((cycleGraph n).corona H).equidistantDim.toNat =
      if n % 2 = 1 then n else n * (Nat.card W + 1) / 2 := by
  rw [equidistantDim_cycleGraph_corona_div hn H]
  split_ifs <;> norm_cast

end PathAndCycleGraphs

end Papers.arxiv_2602_23884

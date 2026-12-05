module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08502.Defs
public import Papers.arxiv_2603_08502.Preliminaries
public import Papers.arxiv_2603_08502.CyclesAndPaths
public import Papers.arxiv_2603_08502.VertexCoverSuspension

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Suspensions over Maximal Independent Sets of Cycles

This module formalizes Section 6 (`Suspensions over maximal independent sets: cycles`) of Takayuki
Hibi, Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"* (`arXiv:2603.08502v1`),
proved under standard Lean axioms.

Let $n \ge 4$ and let $\mathcal{C}$ be a maximal independent set of the cycle $C_n$ of cardinality
$c := |\mathcal{C}|$. Setting $\ell := n - 2c$:
1. The cardinality $c$ satisfies $\lceil n/3 \rceil \le c \le \lfloor n/2 \rfloor$, and the induced
   subgraph $C_n \setminus \mathcal{C}$ is isomorphic to the disjoint union of $\ell$ edges and
   $c - \ell = 3c - n$ isolated vertices, giving $\alpha(C_n \setminus \mathcal{C}) = c$,
   $P_{C_n \setminus \mathcal{C}}(x) = (1 + x)^{3c - n}(1 + 2x)^{n - 2c}$, and
   $\alpha(C_n(\mathcal{C})) = \lfloor n/2 \rfloor + 1$ if $c = \lfloor n/2 \rfloor$ and
   $\lfloor n/2 \rfloor$ otherwise.
2. In the exceptional case $n = 3$, every maximal independent set $\mathcal{C}$ of $C_3$ has
   size $1$, and its suspension $G = C_3(\mathcal{C})$ satisfies
   $P_G(x) = 1 + 4x + 2x^2$ and $h_G(t) = 1 + 2t - t^2$, so $G$ is not pseudo-Gorenstein$^{*}$.
3. For all $n \ge 3$, the $\mathcal{C}$-suspension $G = C_n(\mathcal{C})$ satisfies
   $\mathfrak{a}(G) = 0$, and for $n \ge 4$ its top $h$-polynomial coefficient is
   $$h_{\alpha(G)}(G) = \begin{cases}
     -a_n & \text{if } c = \lfloor n/2 \rfloor,\\
     \mathrm{sgn}(a_n) & \text{if } c = \lceil n/3 \rceil < \lfloor n/2 \rfloor,\\
     a_n & \text{if } \lceil n/3 \rceil < c < \lfloor n/2 \rfloor,
   \end{cases}$$
   where $a_n = (-1)^{\lfloor n/2 \rfloor} P_{C_n}(-1)$.
4. For $n \ge 4$, $C_n(\mathcal{C})$ is pseudo-Gorenstein$^{*}$ if and only if
   $n \equiv 0, 3 \pmod{12}$ with $c = \lceil n/3 \rceil$,
   $n \equiv 4, 7, 8, 11 \pmod{12}$ with $c = \lfloor n/2 \rfloor$, or
   $n \equiv 1, 2, 5, 10 \pmod{12}$ with $c \ne \lfloor n/2 \rfloor$.

## Main declarations

- **Structure of $C_n \setminus \mathcal{C}$ and $\alpha(C_n(\mathcal{C}))$**:
  `card_bounds_of_maximal_isIndepSet_cycleGraph`, `cycleGraph_induce_compl_iso`,
  `indepNum_cycleGraph_induce_compl`, `independencePolynomial_cycleGraph_induce_compl`,
  `indepNum_vertexSuspension_cycleGraph`.
- **Exceptional case $n = 3$**: `card_eq_one_of_maximal_isIndepSet_cycleThree`,
  `independencePolynomial_vertexSuspension_cycleThree`,
  `graphHPoly_vertexSuspension_cycleThree`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleThree`.
- **Independence polynomial, $\mathfrak{a}$-invariant, and top $h$-coefficient**:
  `independencePolynomial_vertexSuspension_cycleGraph`,
  `aInvariant_vertexSuspension_cycleGraph_eq_zero`,
  `hCoeff_vertexSuspension_cycleGraph_of_eq_half`,
  `hCoeff_vertexSuspension_cycleGraph_of_eq_ceil_third`,
  `hCoeff_vertexSuspension_cycleGraph_of_strict_between`,
  `hCoeff_vertexSuspension_cycleGraph`.
- **Classification and witnesses**: `isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_six`,
  `isPseudoGorensteinStar_vertexSuspension_cycleGraph_twelve`,
  `isPseudoGorensteinStar_vertexSuspension_cycleGraph_four`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_five`,
  `isPseudoGorensteinStar_vertexSuspension_cycleGraph_ten`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_three`.

## Source correspondence

Corresponds to Section 6 (`Suspensions over maximal independent sets: cycles`, lines 867–999) of
`main_paper1.tex`:
- `\label{rem:cycle-max-ind}`: `card_bounds_of_maximal_isIndepSet_cycleGraph`,
  `cycleGraph_induce_compl_iso`, `indepNum_cycleGraph_induce_compl`,
  `independencePolynomial_cycleGraph_induce_compl`, `indepNum_vertexSuspension_cycleGraph`.
- Exceptional $n = 3$ remark (lines 904–913):
  `card_eq_one_of_maximal_isIndepSet_cycleThree`,
  `independencePolynomial_vertexSuspension_cycleThree`,
  `graphHPoly_vertexSuspension_cycleThree`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleThree`.
- `\label{thm:suspension_cycle}`: `independencePolynomial_vertexSuspension_cycleGraph`,
  `aInvariant_vertexSuspension_cycleGraph_eq_zero`,
  `hCoeff_vertexSuspension_cycleGraph_of_eq_half`,
  `hCoeff_vertexSuspension_cycleGraph_of_eq_ceil_third`,
  `hCoeff_vertexSuspension_cycleGraph_of_strict_between`,
  `hCoeff_vertexSuspension_cycleGraph`.
- Section 6 Corollary (lines 975–999): `isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Structure of $C_n \setminus \mathcal{C}$ and Independence Number for $n \ge 4$ -/

section CycleComplStructure

private lemma cycleGraph_adj_iff_eq_sub_or_add {n : ℕ} [NeZero n] (hn : 4 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  rw [← h1, Fin.val_inj, Fin.val_inj]
  constructor
  · rintro (h | h) <;> rw [sub_eq_iff_eq_add] at h <;> [left; right] <;> rw [h] <;> abel
  · rintro (rfl | rfl) <;> [left; right] <;> abel

private lemma add_one_ne_self_of_four_le {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    v + 1 ≠ v := by
  intro h
  have h1 : (1 : Fin n) = 0 := by rw [← add_sub_cancel_left v 1, h, sub_self]
  have hval := congrArg Fin.val h1
  rw [(Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega)), Fin.val_zero] at hval
  exact one_ne_zero hval

private lemma add_one_notMem_of_isIndepSet {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    {x : Fin n} (hx : x ∈ C) : x + 1 ∉ C := fun hx1 ↦
  hC hx hx1 (add_one_ne_self_of_four_le hn x).symm
    ((cycleGraph_adj_iff_eq_sub_or_add hn x (x + 1)).mpr (Or.inr rfl))

private lemma sub_one_or_add_one_mem_of_maximal_isIndepSet {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    {v : Fin n} (hv : v ∉ C) : v - 1 ∈ C ∨ v + 1 ∈ C := by
  by_contra hnone
  rw [not_or] at hnone
  have hind : (SimpleGraph.cycleGraph n).IsIndepSet (insert v (C : Set (Fin n))) := by
    intro x hx y hy hxy hadj
    rw [Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rw [cycleGraph_adj_iff_eq_sub_or_add hn] at hadj
    rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
    · exact hxy rfl
    · rcases hadj with rfl | rfl <;> [exact hnone.1 hyC; exact hnone.2 hyC]
    · rcases hadj with h | h
      · exact hnone.2 (by rw [h, sub_add_cancel]; exact hxC)
      · exact hnone.1 (by rw [h, add_sub_cancel_right]; exact hxC)
    · exact hC.prop hxC hyC hxy ((cycleGraph_adj_iff_eq_sub_or_add hn x y).mpr hadj)
  exact hv (hC.le_of_ge hind (Set.subset_insert v _) (Set.mem_insert v _))

private def cycleGapLeft {n : ℕ} [NeZero n] (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ v ∉ C ∧ v + 1 ∉ C)

private def cycleGapRight {n : ℕ} [NeZero n] (C : Finset (Fin n)) : Finset (Fin n) :=
  (cycleGapLeft C).image (fun v ↦ v + 1)

private def cycleIsoVert {n : ℕ} [NeZero n] (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ v ∉ C ∧ v - 1 ∈ C ∧ v + 1 ∈ C)

private lemma mem_cycleGapLeft {n : ℕ} [NeZero n] (C : Finset (Fin n)) (v : Fin n) :
    v ∈ cycleGapLeft C ↔ v ∉ C ∧ v + 1 ∉ C := by
  simp [cycleGapLeft]

private lemma mem_cycleGapRight {n : ℕ} [NeZero n] (C : Finset (Fin n)) (w : Fin n) :
    w ∈ cycleGapRight C ↔ w ∉ C ∧ w - 1 ∉ C := by
  rw [cycleGapRight, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_cycleGapLeft] at hv
    exact ⟨hv.2, by simpa [add_sub_cancel_right] using hv.1⟩
  · rintro ⟨hw, hw1⟩
    exact ⟨w - 1, (mem_cycleGapLeft C (w - 1)).mpr
      ⟨hw1, by simpa [sub_add_cancel] using hw⟩, sub_add_cancel w 1⟩

private lemma mem_cycleIsoVert {n : ℕ} [NeZero n] (C : Finset (Fin n)) (v : Fin n) :
    v ∈ cycleIsoVert C ↔ v ∉ C ∧ v - 1 ∈ C ∧ v + 1 ∈ C := by
  simp [cycleIsoVert]

private lemma sub_one_mem_of_mem_cycleGapLeft {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    {v : Fin n} (hv : v ∈ cycleGapLeft C) : v - 1 ∈ C := by
  rw [mem_cycleGapLeft] at hv
  exact (sub_one_or_add_one_mem_of_maximal_isIndepSet hn hC hv.1).resolve_right hv.2

private lemma add_one_mem_of_mem_cycleGapRight {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    {w : Fin n} (hw : w ∈ cycleGapRight C) : w + 1 ∈ C := by
  rw [mem_cycleGapRight] at hw
  exact (sub_one_or_add_one_mem_of_maximal_isIndepSet hn hC hw.1).resolve_left hw.2

private lemma disjoint_cycleGapLeft_cycleGapRight {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    Disjoint (cycleGapLeft C) (cycleGapRight C) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  rw [mem_cycleGapLeft] at hvL
  rw [mem_cycleGapRight] at hvR
  exact (sub_one_or_add_one_mem_of_maximal_isIndepSet hn hC hvL.1).elim hvR.2 hvL.2

private lemma disjoint_cycleGapLeft_cycleIsoVert {n : ℕ} [NeZero n] (C : Finset (Fin n)) :
    Disjoint (cycleGapLeft C) (cycleIsoVert C) :=
  Finset.disjoint_left.mpr fun v hvL hvE ↦
    ((mem_cycleGapLeft C v).mp hvL).2 ((mem_cycleIsoVert C v).mp hvE).2.2

private lemma disjoint_cycleGapRight_cycleIsoVert {n : ℕ} [NeZero n] (C : Finset (Fin n)) :
    Disjoint (cycleGapRight C) (cycleIsoVert C) :=
  Finset.disjoint_left.mpr fun v hvR hvE ↦
    ((mem_cycleGapRight C v).mp hvR).2 ((mem_cycleIsoVert C v).mp hvE).2.1

private lemma union_cycleGap_eq_sdiff {n : ℕ} [NeZero n] (C : Finset (Fin n)) :
    cycleGapLeft C ∪ cycleGapRight C ∪ cycleIsoVert C = Finset.univ \ C := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_cycleGapLeft, mem_cycleGapRight, mem_cycleIsoVert]
  tauto

private lemma image_add_one_eq_union {n : ℕ} [NeZero n] (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    C.image (fun x : Fin n ↦ x + 1) = cycleGapLeft C ∪ cycleIsoVert C := by
  ext w
  rw [Finset.mem_image, Finset.mem_union, mem_cycleGapLeft, mem_cycleIsoVert]
  constructor
  · rintro ⟨x, hxC, rfl⟩
    have hx1 := add_one_notMem_of_isIndepSet hn hC.prop hxC
    by_cases hx2 : (x + 1) + 1 ∈ C
    · exact Or.inr ⟨hx1, by simpa [add_sub_cancel_right] using hxC, hx2⟩
    · exact Or.inl ⟨hx1, hx2⟩
  · rintro (⟨hw, hw1⟩ | ⟨hw, hw1, _⟩)
    · exact ⟨w - 1, (sub_one_or_add_one_mem_of_maximal_isIndepSet hn hC hw).resolve_right hw1,
        sub_add_cancel w 1⟩
    · exact ⟨w - 1, hw1, sub_add_cancel w 1⟩

private lemma card_eq_card_cycleGapLeft_add_card_cycleIsoVert {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    C.card = (cycleGapLeft C).card + (cycleIsoVert C).card := by
  rw [← Finset.card_image_of_injective C (add_left_injective 1), image_add_one_eq_union hn hC,
    Finset.card_union_of_disjoint (disjoint_cycleGapLeft_cycleIsoVert C)]

private lemma card_cycleGapRight_eq {n : ℕ} [NeZero n] (C : Finset (Fin n)) :
    (cycleGapRight C).card = (cycleGapLeft C).card :=
  Finset.card_image_of_injective (cycleGapLeft C) (add_left_injective 1)

private lemma univ_card_decomposition {n : ℕ} [NeZero n] (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    n = C.card + (2 * (cycleGapLeft C).card + (cycleIsoVert C).card) := by
  have hsdiff : (Finset.univ \ C).card + C.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), Finset.card_univ,
      Fintype.card_fin]
  have hpart :
      (Finset.univ \ C).card =
        (cycleGapLeft C).card + (cycleGapRight C).card + (cycleIsoVert C).card := by
    rw [← union_cycleGap_eq_sdiff C, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint (disjoint_cycleGapLeft_cycleGapRight hn hC)]
    exact Finset.disjoint_union_left.mpr
      ⟨disjoint_cycleGapLeft_cycleIsoVert C, disjoint_cycleGapRight_cycleIsoVert C⟩
  rw [hpart, card_cycleGapRight_eq C] at hsdiff
  omega

private lemma card_cycleGapLeft_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    (cycleGapLeft C).card = n - 2 * C.card := by
  have h1 := card_eq_card_cycleGapLeft_add_card_cycleIsoVert hn hC
  have h2 := univ_card_decomposition hn hC
  omega

private lemma card_cycleIsoVert_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    (cycleIsoVert C).card = 3 * C.card - n := by
  have h1 := card_eq_card_cycleGapLeft_add_card_cycleIsoVert hn hC
  have h2 := univ_card_decomposition hn hC
  omega

/-- For $n \ge 4$, any maximal independent set $C$ of $C_n$ satisfies
$\lceil n/3 \rceil \le |C| \le \lfloor n/2 \rfloor$. -/
theorem card_bounds_of_maximal_isIndepSet_cycleGraph {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    (n + 2) / 3 ≤ C.card ∧ C.card ≤ n / 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 := card_eq_card_cycleGapLeft_add_card_cycleIsoVert hn hC
  have h2 := univ_card_decomposition hn hC
  omega

private lemma disjointUnion_top_fin_two_adj {l : ℕ} (i₁ i₂ : Fin l) (k₁ k₂ : Fin 2) :
    (SimpleGraph.disjointUnion (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2)))).Adj
        ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ ↔
      i₁ = i₂ ∧ k₁ ≠ k₂ := by
  constructor
  · intro h
    obtain ⟨hij, h'⟩ :=
      (SimpleGraph.disjointUnion_adj (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2)))
        ⟨i₁, k₁⟩ ⟨i₂, k₂⟩).mp h
    dsimp only at hij h'
    subst hij
    exact ⟨rfl, h'⟩
  · rintro ⟨rfl, h⟩
    exact (SimpleGraph.disjointUnion_adj_mk_mk
      (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2))) i₁ k₁ k₂).mpr h

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> [left; right] <;> rfl

private def cycleComplMap {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C)
    (φE : Fin (3 * C.card - n) ≃ cycleIsoVert C) :
    ((_ : Fin (n - 2 * C.card)) × Fin 2) ⊕ Fin (3 * C.card - n) →
      ((C : Set (Fin n))ᶜ : Set (Fin n))
  | Sum.inl ⟨i, k⟩ =>
    if k = 0 then ⟨(φL i).1, ((mem_cycleGapLeft C (φL i).1).mp (φL i).2).1⟩
    else ⟨(φL i).1 + 1, ((mem_cycleGapLeft C (φL i).1).mp (φL i).2).2⟩
  | Sum.inr j => ⟨(φE j).1, ((mem_cycleIsoVert C (φE j).1).mp (φE j).2).1⟩

private def cycleComplInv {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C)
    (φE : Fin (3 * C.card - n) ≃ cycleIsoVert C)
    (v : ((C : Set (Fin n))ᶜ : Set (Fin n))) :
    ((_ : Fin (n - 2 * C.card)) × Fin 2) ⊕ Fin (3 * C.card - n) :=
  if hL : v.1 ∈ cycleGapLeft C then
    Sum.inl ⟨φL.symm ⟨v.1, hL⟩, 0⟩
  else if hE : v.1 ∈ cycleIsoVert C then
    Sum.inr (φE.symm ⟨v.1, hE⟩)
  else
    have hvR : v.1 ∈ cycleGapRight C := by
      have hmem : v.1 ∈ cycleGapLeft C ∪ cycleGapRight C ∪ cycleIsoVert C := by
        rw [union_cycleGap_eq_sdiff]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, v.2⟩
      simp only [Finset.mem_union] at hmem
      tauto
    have hv1L : v.1 - 1 ∈ cycleGapLeft C := by
      rw [mem_cycleGapRight] at hvR
      rw [mem_cycleGapLeft, sub_add_cancel]
      exact ⟨hvR.2, hvR.1⟩
    Sum.inl ⟨φL.symm ⟨v.1 - 1, hv1L⟩, 1⟩

private lemma not_adj_of_mem_cycleIsoVert {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} {v u : Fin n} (hv : v ∈ cycleIsoVert C) (hu : u ∉ C) :
    ¬ (SimpleGraph.cycleGraph n).Adj v u := by
  rw [cycleGraph_adj_iff_eq_sub_or_add hn]
  have hv' := (mem_cycleIsoVert C v).mp hv
  rintro (rfl | rfl) <;> [exact hu hv'.2.1; exact hu hv'.2.2]

private lemma cycleComplMap_inl_zero_one_adj_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C)
    (φE : Fin (3 * C.card - n) ≃ cycleIsoVert C)
    (i₁ i₂ : Fin (n - 2 * C.card)) :
    i₁ = i₂ ↔ ((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ).Adj
      (cycleComplMap C φL φE (Sum.inl ⟨i₁, 0⟩))
      (cycleComplMap C φL φE (Sum.inl ⟨i₂, 1⟩)) := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [SimpleGraph.induce_adj, cycleComplMap, ite_true, h10, ite_false,
    cycleGraph_adj_iff_eq_sub_or_add hn]
  constructor
  · rintro rfl; exact Or.inr rfl
  · rintro (h | h)
    · exfalso
      have hsub : (φL i₁).1 - 1 ∈ C := sub_one_mem_of_mem_cycleGapLeft hn hC (φL i₁).2
      rw [← h] at hsub
      exact ((mem_cycleGapLeft C (φL i₂).1).mp (φL i₂).2).2 hsub
    · exact φL.injective (Subtype.ext (add_right_cancel h).symm)

private lemma cycleComplMap_adj_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C)
    (φE : Fin (3 * C.card - n) ≃ cycleIsoVert C)
    (a b : ((_ : Fin (n - 2 * C.card)) × Fin 2) ⊕ Fin (3 * C.card - n)) :
    ((SimpleGraph.disjointUnion (fun _ : Fin (n - 2 * C.card) ↦
        (⊤ : SimpleGraph (Fin 2)))) ⊕g
      (⊥ : SimpleGraph (Fin (3 * C.card - n)))).Adj a b ↔
    ((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ).Adj
      (cycleComplMap C φL φE a) (cycleComplMap C φL φE b) := by
  rcases a with ⟨i₁, k₁⟩ | j₁ <;> rcases b with ⟨i₂, k₂⟩ | j₂
  · rcases fin_two_cases k₁ with rfl | rfl <;> rcases fin_two_cases k₂ with rfl | rfl
    · simp only [SimpleGraph.sum_adj_inl, disjointUnion_top_fin_two_adj, ne_eq,
        not_true_eq_false, and_false, SimpleGraph.induce_adj, cycleComplMap, ite_true,
        cycleGraph_adj_iff_eq_sub_or_add hn, false_iff]
      rintro (h | h)
      · have hsub : (φL i₁).1 - 1 ∈ C := sub_one_mem_of_mem_cycleGapLeft hn hC (φL i₁).2
        rw [← h] at hsub
        exact ((mem_cycleGapLeft C (φL i₂).1).mp (φL i₂).2).1 hsub
      · have hyR : (φL i₁).1 + 1 ∈ cycleGapRight C :=
          Finset.mem_image.mpr ⟨(φL i₁).1, (φL i₁).2, rfl⟩
        have hadd : (φL i₁).1 + 1 ∉ cycleGapLeft C :=
          Finset.disjoint_right.mp (disjoint_cycleGapLeft_cycleGapRight hn hC) hyR
        exact hadd (h ▸ (φL i₂).2)
    · rw [SimpleGraph.sum_adj_inl, disjointUnion_top_fin_two_adj]
      simpa using cycleComplMap_inl_zero_one_adj_iff hn hC φL φE i₁ i₂
    · rw [SimpleGraph.sum_adj_inl, disjointUnion_top_fin_two_adj,
        SimpleGraph.adj_comm ((SimpleGraph.cycleGraph n).induce _)]
      simpa [eq_comm] using cycleComplMap_inl_zero_one_adj_iff hn hC φL φE i₂ i₁
    · have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      simp only [SimpleGraph.sum_adj_inl, disjointUnion_top_fin_two_adj, ne_eq,
        not_true_eq_false, and_false, SimpleGraph.induce_adj, cycleComplMap,
        h10, ite_false, cycleGraph_adj_iff_eq_sub_or_add hn, false_iff]
      have hy1R : (φL i₁).1 + 1 ∈ cycleGapRight C :=
        Finset.mem_image.mpr ⟨(φL i₁).1, (φL i₁).2, rfl⟩
      rintro (h | h)
      · rw [add_sub_cancel_right] at h
        have hy2R : (φL i₂).1 + 1 ∈ cycleGapRight C :=
          Finset.mem_image.mpr ⟨(φL i₂).1, (φL i₂).2, rfl⟩
        exact Finset.disjoint_left.mp (disjoint_cycleGapLeft_cycleGapRight hn hC)
          (φL i₁).2 (h ▸ hy2R)
      · have hadd : ((φL i₁).1 + 1) + 1 ∈ C := add_one_mem_of_mem_cycleGapRight hn hC hy1R
        rw [← h] at hadd
        exact ((mem_cycleGapLeft C (φL i₂).1).mp (φL i₂).2).2 hadd
  · simp only [SimpleGraph.not_adj_sum_inl_inr, false_iff, SimpleGraph.induce_adj]
    intro hadj
    exact not_adj_of_mem_cycleIsoVert hn (φE j₂).2 (cycleComplMap C φL φE (Sum.inl ⟨i₁, k₁⟩)).2
      hadj.symm
  · refine ⟨fun h ↦ (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm).elim, fun hadj ↦ ?_⟩
    rw [SimpleGraph.induce_adj] at hadj
    exact (not_adj_of_mem_cycleIsoVert hn (φE j₁).2
      (cycleComplMap C φL φE (Sum.inl ⟨i₂, k₂⟩)).2 hadj).elim
  · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, SimpleGraph.induce_adj, false_iff]
    exact not_adj_of_mem_cycleIsoVert hn (φE j₁).2 (cycleComplMap C φL φE (Sum.inr j₂)).2

private def cycleComplIsoWithEquivs {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C)
    (φE : Fin (3 * C.card - n) ≃ cycleIsoVert C) :
    ((SimpleGraph.disjointUnion (fun _ : Fin (n - 2 * C.card) ↦
        (⊤ : SimpleGraph (Fin 2)))) ⊕g
      (⊥ : SimpleGraph (Fin (3 * C.card - n)))) ≃g
    ((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ) where
  toFun := cycleComplMap C φL φE
  invFun := cycleComplInv C φL φE
  left_inv := by
    rintro (⟨i, k⟩ | j)
    · rcases fin_two_cases k with rfl | rfl
      · simp [cycleComplMap, cycleComplInv, (φL i).2]
      · have hyR : (φL i).1 + 1 ∈ cycleGapRight C :=
          Finset.mem_image.mpr ⟨(φL i).1, (φL i).2, rfl⟩
        have hyNotL : (φL i).1 + 1 ∉ cycleGapLeft C :=
          Finset.disjoint_right.mp (disjoint_cycleGapLeft_cycleGapRight hn hC) hyR
        have hyNotE : (φL i).1 + 1 ∉ cycleIsoVert C :=
          Finset.disjoint_left.mp (disjoint_cycleGapRight_cycleIsoVert C) hyR
        dsimp only [cycleComplMap, cycleComplInv]
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
          dite_eq_right (fun h ↦ (hyNotL h).elim), dite_eq_right (fun h ↦ (hyNotE h).elim)]
        congr 2
        exact φL.symm_apply_eq.mpr (Subtype.ext (add_sub_cancel_right (φL i).1 1))
    · have hzNotL : (φE j).1 ∉ cycleGapLeft C :=
        Finset.disjoint_right.mp (disjoint_cycleGapLeft_cycleIsoVert C) (φE j).2
      simp [cycleComplMap, cycleComplInv, hzNotL, (φE j).2]
  right_inv := by
    rintro ⟨v, hv⟩
    dsimp only [cycleComplInv]
    split_ifs <;> [simp [cycleComplMap]; simp [cycleComplMap];
      exact Subtype.ext (by simp [cycleComplMap])]
  map_rel_iff' := @fun a b ↦ (cycleComplMap_adj_iff hn hC φL φE a b).symm

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the induced subgraph $C_n \setminus C$
is isomorphic to the disjoint union of $n - 2|C|$ edges and $3|C| - n$ isolated vertices. -/
theorem cycleGraph_induce_compl_iso {n : ℕ} (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    Nonempty (((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ) ≃g
      (SimpleGraph.disjointUnion (fun _ : Fin (n - 2 * C.card) ↦
        (⊤ : SimpleGraph (Fin 2)))) ⊕g
      (⊥ : SimpleGraph (Fin (3 * C.card - n)))) := by
  have : NeZero n := ⟨by omega⟩
  let φL : Fin (n - 2 * C.card) ≃ cycleGapLeft C :=
    ((cycleGapLeft C).orderIsoOfFin (card_cycleGapLeft_eq hn hC)).toEquiv
  let φE : Fin (3 * C.card - n) ≃ cycleIsoVert C :=
    ((cycleIsoVert C).orderIsoOfFin (card_cycleIsoVert_eq hn hC)).toEquiv
  exact ⟨(cycleComplIsoWithEquivs hn hC φL φE).symm⟩

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the independence number of
$C_n \setminus C$ equals $|C|$. -/
theorem indepNum_cycleGraph_induce_compl {n : ℕ} (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    ((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ).indepNum = C.card := by
  obtain ⟨e⟩ := cycleGraph_induce_compl_iso hn hC
  rw [SimpleGraph.indepNum_eq_of_iso e, indepNum_edges_add_isolated]
  have ⟨_, _⟩ := card_bounds_of_maximal_isIndepSet_cycleGraph hn hC
  omega

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the independence polynomial of
$C_n \setminus C$ is $(1 + x)^{3|C| - n} (1 + 2x)^{n - 2|C|}$. -/
theorem independencePolynomial_cycleGraph_induce_compl {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    ((SimpleGraph.cycleGraph n).induce (C : Set (Fin n))ᶜ).independencePolynomial =
      (1 + Polynomial.X) ^ (3 * C.card - n) *
        (1 + 2 * Polynomial.X) ^ (n - 2 * C.card) := by
  obtain ⟨e⟩ := cycleGraph_induce_compl_iso hn hC
  rw [e.independencePolynomial_eq, independencePolynomial_edges_add_isolated]

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the independence number of the
$C$-suspension $C_n(C)$ is $\lfloor n/2 \rfloor + 1$ when $|C| = \lfloor n/2 \rfloor$ and
$\lfloor n/2 \rfloor$ otherwise. -/
theorem indepNum_vertexSuspension_cycleGraph {n : ℕ} (hn : 4 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).indepNum =
      if C.card = n / 2 then n / 2 + 1 else n / 2 := by
  rw [indepNum_vertexSuspension, indepNum_cycleGraph (by omega),
    indepNum_cycleGraph_induce_compl hn hC]
  have ⟨_, hhi⟩ := card_bounds_of_maximal_isIndepSet_cycleGraph hn hC
  split_ifs <;> omega

end CycleComplStructure

/-! ### 2. Exceptional Case $n = 3$ -/

section ExceptionalCycleThree

/-- Every maximal independent set $C$ of $C_3$ has cardinality $1$. -/
theorem card_eq_one_of_maximal_isIndepSet_cycleThree {C : Finset (Fin 3)}
    (hC : Maximal (SimpleGraph.cycleGraph 3).IsIndepSet (C : Set (Fin 3))) :
    C.card = 1 := by
  have hle : C.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    by_contra hxy
    exact hC.prop hx hy hxy (by rw [SimpleGraph.cycleGraph_three_eq_top]; exact hxy)
  have hne : C ≠ ∅ := by
    rintro rfl
    have hind : (SimpleGraph.cycleGraph 3).IsIndepSet
        (insert (0 : Fin 3) ((∅ : Finset (Fin 3)) : Set (Fin 3))) := by
      simp [SimpleGraph.IsIndepSet]
    exact absurd (hC.le_of_ge hind (Set.subset_insert _ _) (Set.mem_insert _ _)) (by simp)
  exact Nat.le_antisymm hle (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))

private def cycleThreeComplIsoTop (a : Fin 3) :
    ((SimpleGraph.cycleGraph 3).induce (({a} : Finset (Fin 3)) : Set (Fin 3))ᶜ) ≃g
      (⊤ : SimpleGraph (Fin 2)) where
  toFun w := if w.1 = a + 1 then 0 else 1
  invFun k := if k = 0 then ⟨a + 1, by fin_cases a <;> decide⟩ else
    ⟨a + 2, by fin_cases a <;> decide⟩
  left_inv := fun ⟨x, hx⟩ ↦ by fin_cases a <;> fin_cases x <;> revert hx <;> decide
  right_inv k := by fin_cases a <;> fin_cases k <;> decide
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    fin_cases a <;> fin_cases x <;> fin_cases y <;> revert hx hy <;> decide

private lemma independencePolynomial_cycleThree :
    (SimpleGraph.cycleGraph 3).independencePolynomial = 1 + 3 * Polynomial.X := by
  have hp0 : (SimpleGraph.pathGraph 0).independencePolynomial = 1 := by
    have h0 : (SimpleGraph.pathGraph 0).indepFinsets = {∅} := by
      ext I; simp [SimpleGraph.mem_indepFinsets, SimpleGraph.IsIndepSet, Subsingleton.elim I ∅]
    rw [SimpleGraph.independencePolynomial_def, h0, Finset.sum_singleton, Finset.card_empty,
      pow_zero]
  have hp1 : (SimpleGraph.pathGraph 1).independencePolynomial = 1 + Polynomial.X := by
    have h1 : (SimpleGraph.pathGraph 1).indepFinsets = {∅, {0}} := by
      ext I
      rw [SimpleGraph.mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Finset.subset_singleton_iff.mp fun x _ ↦ by
        fin_cases x; exact Finset.mem_singleton_self 0, ?_⟩
      rintro (rfl | rfl) <;> simp [SimpleGraph.IsIndepSet]
    rw [SimpleGraph.independencePolynomial_def, h1, Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]
  rw [independencePolynomial_cycleGraph_add_three 0, independencePolynomial_pathGraph_add_two 0,
    hp0, hp1]
  ring

/-- For any maximal independent set $C$ of $C_3$, the independence polynomial of $C_3(C)$ is
$1 + 4x + 2x^2$. -/
theorem independencePolynomial_vertexSuspension_cycleThree {C : Finset (Fin 3)}
    (hC : Maximal (SimpleGraph.cycleGraph 3).IsIndepSet (C : Set (Fin 3))) :
    (vertexSuspension (SimpleGraph.cycleGraph 3) (C : Set (Fin 3))).independencePolynomial =
      1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (card_eq_one_of_maximal_isIndepSet_cycleThree hC)
  rw [independencePolynomial_vertexSuspension, independencePolynomial_cycleThree,
    (cycleThreeComplIsoTop a).independencePolynomial_eq, independencePolynomial_top_fin_two]
  ring

private lemma indepNum_vertexSuspension_cycleThree {C : Finset (Fin 3)}
    (hC : Maximal (SimpleGraph.cycleGraph 3).IsIndepSet (C : Set (Fin 3))) :
    (vertexSuspension (SimpleGraph.cycleGraph 3) (C : Set (Fin 3))).indepNum = 2 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (card_eq_one_of_maximal_isIndepSet_cycleThree hC)
  rw [indepNum_vertexSuspension, indepNum_cycleGraph (by decide),
    SimpleGraph.indepNum_eq_of_iso (cycleThreeComplIsoTop a),
    SimpleGraph.indepNum_top_of_nonempty]
  decide

/-- For any maximal independent set $C$ of $C_3$, the $h$-polynomial of $C_3(C)$ is
$1 + 2t - t^2$. -/
theorem graphHPoly_vertexSuspension_cycleThree {C : Finset (Fin 3)}
    (hC : Maximal (SimpleGraph.cycleGraph 3).IsIndepSet (C : Set (Fin 3))) :
    graphHPoly (vertexSuspension (SimpleGraph.cycleGraph 3) (C : Set (Fin 3))) =
      1 + 2 * Polynomial.X - Polynomial.X ^ 2 := by
  rw [graphHPoly_def, indepNum_vertexSuspension_cycleThree hC, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← PaperLib.SimpleGraph.coeff_independencePolynomial,
    independencePolynomial_vertexSuspension_cycleThree hC]
  have hc0 : (1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 0 = 1 := by
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hc1 : (1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 = 4 := by
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hc2 : (1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 2 := by
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [hc0, hc1, hc2]; simp only [map_one, map_ofNat]; ring

/-- For any maximal independent set $C$ of $C_3$, the $C$-suspension $C_3(C)$ is not
pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_cycleThree {C : Finset (Fin 3)}
    (hC : Maximal (SimpleGraph.cycleGraph 3).IsIndepSet (C : Set (Fin 3))) :
    ¬ IsPseudoGorensteinStar (vertexSuspension (SimpleGraph.cycleGraph 3) (C : Set (Fin 3))) := by
  rw [isPseudoGorensteinStar_iff, indepNum_vertexSuspension_cycleThree hC,
    independencePolynomial_vertexSuspension_cycleThree hC]
  norm_num

end ExceptionalCycleThree

/-! ### 3. Independence Polynomial, $\mathfrak{a}$-Invariant, and Top $h$-Coefficient -/

section TopHCoefficient

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the independence polynomial of
$C_n(C)$ is
$$P_{C_n(C)}(x) = P_{C_n}(x) + x (1 + x)^{3|C| - n} (1 + 2x)^{n - 2|C|}.$$ -/
theorem independencePolynomial_vertexSuspension_cycleGraph {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).independencePolynomial =
      (SimpleGraph.cycleGraph n).independencePolynomial +
        Polynomial.X * (1 + Polynomial.X) ^ (3 * C.card - n) *
          (1 + 2 * Polynomial.X) ^ (n - 2 * C.card) := by
  rw [independencePolynomial_vertexSuspension, independencePolynomial_cycleGraph_induce_compl hn hC,
    mul_assoc]

private lemma eval_neg_one_cycleGraph_of_three_mul {n c : ℕ} (hc : 2 ≤ c) (hn : n = 3 * c) :
    (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1) = 2 * (-1 : ℤ) ^ c := by
  subst hn
  rw [← cycleEvalNegOne_def, cycleEvalNegOne_mod_six (by omega)]
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h6 : (3 * (2 * m)) % 6 = 0 := by omega
    simp [← two_mul, h6, pow_mul]
  · have h6 : (3 * (2 * m + 1)) % 6 = 3 := by omega
    simp [h6, pow_add, pow_mul]

private lemma eval_neg_one_vertexSuspension_cycleGraph_of_three_mul {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (h3 : 3 * C.card = n) :
    (vertexSuspension (SimpleGraph.cycleGraph n)
        (C : Set (Fin n))).independencePolynomial.eval (-1) = (-1 : ℤ) ^ C.card := by
  have hc2 : 2 ≤ C.card := by omega
  rw [independencePolynomial_vertexSuspension_cycleGraph hn hC]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [show 3 * C.card - n = 0 by omega, show n - 2 * C.card = C.card by omega, pow_zero,
    mul_one, eval_neg_one_cycleGraph_of_three_mul hc2 h3.symm, show (1 + 2 * (-1 : ℤ)) =
      -1 by norm_num]
  ring

private lemma eval_neg_one_vertexSuspension_cycleGraph_of_ne_three_mul {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (h3 : 3 * C.card ≠ n) :
    (vertexSuspension (SimpleGraph.cycleGraph n)
        (C : Set (Fin n))).independencePolynomial.eval (-1) =
      (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1) := by
  have ⟨_, _⟩ := card_bounds_of_maximal_isIndepSet_cycleGraph hn hC
  have hpos : 3 * C.card - n ≠ 0 := by omega
  rw [independencePolynomial_vertexSuspension_cycleGraph hn hC]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, add_neg_cancel, zero_pow hpos, mul_zero, zero_mul, add_zero]

/-- For every $n \ge 3$ and maximal independent set $C$ of $C_n$, the $\mathfrak{a}$-invariant of
$C_n(C)$ is $0$. -/
theorem aInvariant_vertexSuspension_cycleGraph_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    aInvariant (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))) = 0 := by
  rw [aInvariant_eq_zero_iff]
  rcases eq_or_lt_of_le hn with rfl | h4
  · rw [independencePolynomial_vertexSuspension_cycleThree hC]; norm_num
  · by_cases h3 : 3 * C.card = n
    · rw [eval_neg_one_vertexSuspension_cycleGraph_of_three_mul h4 hC h3]
      exact pow_ne_zero _ (by decide)
    · rw [eval_neg_one_vertexSuspension_cycleGraph_of_ne_three_mul h4 hC h3,
        ← cycleEvalNegOne_def, cycleEvalNegOne_mod_six hn]
      split_ifs <;> decide

private lemma sign_two_mul_neg_one_pow (k : ℕ) :
    Int.sign (2 * (-1 : ℤ) ^ k) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [← two_mul, pow_mul, pow_add]

/-- Branch $c = \lfloor n/2 \rfloor$ of the top $h$-coefficient formula: when
$|C| = \lfloor n/2 \rfloor$ ($n \ge 4$), $h_{\alpha(C_n(C))}(C_n(C)) = -a_n$. -/
theorem hCoeff_vertexSuspension_cycleGraph_of_eq_half {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (hc : C.card = n / 2) :
    hCoeff (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n)))
      (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).indepNum =
      -cycleSignedValue n := by
  rw [hCoeff_indepNum_eq, indepNum_vertexSuspension_cycleGraph hn hC, ite_eq_left hc,
    eval_neg_one_vertexSuspension_cycleGraph_of_ne_three_mul hn hC (by omega),
    pow_succ', neg_one_mul, neg_mul, cycleSignedValue_def]

/-- Branch $c = \lceil n/3 \rceil < \lfloor n/2 \rfloor$ of the top $h$-coefficient formula: when
$|C| = (n + 2) / 3$ and $|C| < n / 2$ ($n \ge 4$),
$h_{\alpha(C_n(C))}(C_n(C)) = \mathrm{sgn}(a_n)$. -/
theorem hCoeff_vertexSuspension_cycleGraph_of_eq_ceil_third {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (hc : C.card = (n + 2) / 3) (hlt : C.card < n / 2) :
    hCoeff (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n)))
      (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).indepNum =
      Int.sign (cycleSignedValue n) := by
  rw [hCoeff_indepNum_eq, indepNum_vertexSuspension_cycleGraph hn hC, ite_eq_right (ne_of_lt hlt)]
  by_cases h3 : 3 * C.card = n
  · rw [eval_neg_one_vertexSuspension_cycleGraph_of_three_mul hn hC h3]
    have ha : cycleSignedValue n = 2 * (-1 : ℤ) ^ (n / 2 + C.card) := by
      rw [cycleSignedValue_def, eval_neg_one_cycleGraph_of_three_mul (by omega) h3.symm, pow_add]
      ring
    rw [ha, sign_two_mul_neg_one_pow, pow_add]
  · rw [eval_neg_one_vertexSuspension_cycleGraph_of_ne_three_mul hn hC h3,
      ← cycleSignedValue_def, cycleSignedValue_mod_twelve (by omega)]
    have hndiv3 : n % 3 ≠ 0 := by omega
    rcases (by omega :
        n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
        n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 10 ∨ n % 12 = 11) with
      h | h | h | h | h | h | h | h <;> simp [h]

/-- Branch $\lceil n/3 \rceil < c < \lfloor n/2 \rfloor$ of the top $h$-coefficient formula: when
$(n + 2) / 3 < |C| < n / 2$ ($n \ge 4$), $h_{\alpha(C_n(C))}(C_n(C)) = a_n$. -/
theorem hCoeff_vertexSuspension_cycleGraph_of_strict_between {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)))
    (hlo : (n + 2) / 3 < C.card) (hhi : C.card < n / 2) :
    hCoeff (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n)))
      (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).indepNum =
      cycleSignedValue n := by
  rw [hCoeff_indepNum_eq, indepNum_vertexSuspension_cycleGraph hn hC,
    ite_eq_right (ne_of_lt hhi),
    eval_neg_one_vertexSuspension_cycleGraph_of_ne_three_mul hn hC (by omega),
    ← cycleSignedValue_def]

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the top $h$-polynomial coefficient
of $C_n(C)$ is $-a_n$ if $|C| = \lfloor n/2 \rfloor$, $\mathrm{sgn}(a_n)$ if
$|C| = \lceil n/3 \rceil < \lfloor n/2 \rfloor$, and $a_n$ if
$\lceil n/3 \rceil < |C| < \lfloor n/2 \rfloor$. -/
theorem hCoeff_vertexSuspension_cycleGraph {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    hCoeff (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n)))
      (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))).indepNum =
      if C.card = n / 2 then -cycleSignedValue n
      else if C.card = (n + 2) / 3 then Int.sign (cycleSignedValue n)
      else cycleSignedValue n := by
  have ⟨hlo, hhi⟩ := card_bounds_of_maximal_isIndepSet_cycleGraph hn hC
  split_ifs with h1 h2
  · exact hCoeff_vertexSuspension_cycleGraph_of_eq_half hn hC h1
  · exact hCoeff_vertexSuspension_cycleGraph_of_eq_ceil_third hn hC h2 (lt_of_le_of_ne hhi h1)
  · exact hCoeff_vertexSuspension_cycleGraph_of_strict_between hn hC
      (lt_of_le_of_ne hlo (Ne.symm h2)) (lt_of_le_of_ne hhi h1)

end TopHCoefficient

/-! ### 4. Pseudo-Gorenstein$^{*}$ Classification and Concrete Witnesses -/

section ClassificationAndWitnesses

private lemma isPseudoGorensteinStar_iff_hCoeff_eq_one_of_aInvariant_eq_zero
    {V : Type*} [Finite V] (G : SimpleGraph V) (ha : aInvariant G = 0) :
    IsPseudoGorensteinStar G ↔ hCoeff G G.indepNum = 1 := by
  cases nonempty_fintype V
  have hm : rootMultiplicityNegOne G = 0 := by
    rw [aInvariant_eq_neg_rootMultiplicityNegOne] at ha; omega
  have hdeg : hPolyDegree G = G.indepNum := by rw [hPolyDegree_eq, hm, Nat.sub_zero]
  rw [isPseudoGorensteinStar_def, isPseudoGorenstein_iff, ← hCoeff_hPolyDegree, hdeg]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha⟩⟩

/-- For $n \ge 4$ and a maximal independent set $C$ of $C_n$, the suspension $C_n(C)$ is
pseudo-Gorenstein$^{*}$ if and only if
(a) $n \equiv 0, 3 \pmod{12}$ and $|C| = \lceil n/3 \rceil$,
(b) $n \equiv 4, 7, 8, 11 \pmod{12}$ and $|C| = \lfloor n/2 \rfloor$, or
(c) $n \equiv 1, 2, 5, 10 \pmod{12}$ and $|C| \ne \lfloor n/2 \rfloor$. -/
theorem isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n))) :
    IsPseudoGorensteinStar
        (vertexSuspension (SimpleGraph.cycleGraph n) (C : Set (Fin n))) ↔
      ((n % 12 = 0 ∨ n % 12 = 3) ∧ C.card = (n + 2) / 3) ∨
      ((n % 12 = 4 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 11) ∧ C.card = n / 2) ∨
      ((n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 10) ∧ C.card ≠ n / 2) := by
  rw [isPseudoGorensteinStar_iff_hCoeff_eq_one_of_aInvariant_eq_zero _
      (aInvariant_vertexSuspension_cycleGraph_eq_zero (by omega) hC),
    hCoeff_vertexSuspension_cycleGraph hn hC, cycleSignedValue_mod_twelve (by omega)]
  have hsign2 : Int.sign 2 = 1 := rfl
  rcases (by omega :
      (n % 12 = 0 ∨ n % 12 = 3) ∨ (n % 12 = 6 ∨ n % 12 = 9) ∨
      n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
      n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 10 ∨ n % 12 = 11) with
    (h | h) | (h | h) | h | h | h | h | h | h | h | h
  · have hlt : (n + 2) / 3 < n / 2 := by omega
    simp [h, hsign2]; omega
  · have hlt : (n + 2) / 3 < n / 2 := by omega
    simp [h, hsign2]; omega
  · by_cases h1 : C.card = n / 2
    · simp [h, h1]
    · by_cases h2 : C.card = (n + 2) / 3
      · simp [h, h2, show (n + 2) / 3 ≠ n / 2 from h2 ▸ h1, hsign2]
      · simp [h, h1, h2]
  · by_cases h1 : C.card = n / 2
    · simp [h, h1]
    · by_cases h2 : C.card = (n + 2) / 3
      · simp [h, h2, show (n + 2) / 3 ≠ n / 2 from h2 ▸ h1, hsign2]
      · simp [h, h1, h2]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

private lemma maximal_isIndepSet_of_finset {n : ℕ} (C : Finset (Fin n))
    (hind : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ (SimpleGraph.cycleGraph n).Adj u v)
    (hmax : ∀ v : Fin n, v ∉ C → ∃ u ∈ C, (SimpleGraph.cycleGraph n).Adj v u) :
    Maximal (SimpleGraph.cycleGraph n).IsIndepSet (C : Set (Fin n)) := by
  refine ⟨fun u hu v hv huv hadj ↦ hind u hu v hv huv hadj, fun s hs hsub v hv ↦ ?_⟩
  by_contra hvC
  obtain ⟨u, huC, hadj⟩ := hmax v hvC
  exact hs hv (hsub huC) (fun h ↦ hvC (h ▸ huC)) hadj

/-- Concrete witness: suspending $C_6$ over the maximal independent set $\{0, 3\}$ of size
$\lceil 6/3 \rceil = 2 < \lfloor 6/2 \rfloor = 3$ yields a graph that is not
pseudo-Gorenstein$^{*}$ (with $h_3(G) = \mathrm{sgn}(a_6) = -1$). -/
theorem not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_six :
    ¬ IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 6) (({0, 3} : Finset (Fin 6)) : Set (Fin 6))) := by
  rw [isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff (by decide)
    (maximal_isIndepSet_of_finset {0, 3} (by decide) (by decide))]
  decide

/-- Concrete witness for case (a): suspending $C_{12}$ over the maximal independent set
$\{0, 3, 6, 9\}$ of size $\lceil 12/3 \rceil = 4$ yields a pseudo-Gorenstein$^{*}$ graph. -/
theorem isPseudoGorensteinStar_vertexSuspension_cycleGraph_twelve :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 12)
        (({0, 3, 6, 9} : Finset (Fin 12)) : Set (Fin 12))) := by
  rw [isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff (by decide)
    (maximal_isIndepSet_of_finset {0, 3, 6, 9} (by decide) (by decide))]
  decide

/-- Concrete witness for case (b): suspending $C_4$ over the maximum independent set $\{0, 2\}$ of
size $\lfloor 4/2 \rfloor = 2$ yields a pseudo-Gorenstein$^{*}$ graph (even though $C_4$ itself is
not pseudo-Gorenstein$^{*}$). -/
theorem isPseudoGorensteinStar_vertexSuspension_cycleGraph_four :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 4) (({0, 2} : Finset (Fin 4)) : Set (Fin 4))) := by
  rw [isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff (by decide)
    (maximal_isIndepSet_of_finset {0, 2} (by decide) (by decide))]
  decide

/-- Concrete witness for case (c): suspending $C_5$ over the maximal independent set $\{0, 2\}$ of
size $\lfloor 5/2 \rfloor = 2$ destroys the pseudo-Gorenstein$^{*}$ property because
$|C| = \lfloor 5/2 \rfloor$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_five :
    ¬ IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 5) (({0, 2} : Finset (Fin 5)) : Set (Fin 5))) := by
  rw [isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff (by decide)
    (maximal_isIndepSet_of_finset {0, 2} (by decide) (by decide))]
  decide

/-- Positive witness for case (c): suspending $C_{10}$ over the maximal independent set
$\{0, 2, 5, 8\}$ of size $4 \ne \lfloor 10/2 \rfloor = 5$ preserves the pseudo-Gorenstein$^{*}$
property. -/
theorem isPseudoGorensteinStar_vertexSuspension_cycleGraph_ten :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 10)
        (({0, 2, 5, 8} : Finset (Fin 10)) : Set (Fin 10))) := by
  rw [isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff (by decide)
    (maximal_isIndepSet_of_finset {0, 2, 5, 8} (by decide) (by decide))]
  decide

/-- Concrete witness for the exceptional $n = 3$ case: suspending $C_3$ over $\{0\}$ yields a graph
that is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_three :
    ¬ IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 3) (({0} : Finset (Fin 3)) : Set (Fin 3))) :=
  not_isPseudoGorensteinStar_vertexSuspension_cycleThree
    (maximal_isIndepSet_of_finset {0} (by decide) (by decide))

end ClassificationAndWitnesses

end Papers.arxiv_2603_08502

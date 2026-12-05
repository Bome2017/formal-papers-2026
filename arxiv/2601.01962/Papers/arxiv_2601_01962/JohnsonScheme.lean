module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2601_01962.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 1): Johnson Association Scheme, Eberlein Polynomials, and Kneser Distance Map

Formalizes the association-scheme, orthogonal-polynomial, and metric-transfer foundations of
Section 4 of Finn A. Steinke and Luis M. B. Varona,
*"Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph powers"*
(`arXiv:2601.01962v1`):

1. **Johnson association scheme**: relation family `johnsonSchemeRel n k`,
   basis matrices `johnsonBasisMatrix n k`, Bose--Mesner span `johnsonBoseMesnerSpan n k`, proof
   that `johnsonSchemeRel n k` forms a symmetric $k$-class association scheme for `1 ≤ k` and
   `2 * k ≤ n`, and adjacency decomposition of `((johnsonGraphJ n k).graphPower p).adjMatrix ℝ`.
2. **Eberlein polynomials**: polynomial definition `eberleinPoly i x n k` via
   `Ring.choose`, evaluation at `x = 0` and `i = 0, 1`, complement symmetry
   `eberleinPoly i x n (n - k) = eberleinPoly i x n k`, and integer-argument `Nat.choose` formula.
3. **Kneser distance map**: distance transfer function
   `kneserDistMap n k`, identity `(kneserGraphK n k).dist A B = kneserDistMap n k
   ((johnsonGraphJ n k).dist A B)`, boundary values at `0` and `k`, preimage `kneserPreimage n k p`
   with non-contiguous witness `kneserPreimage 9 4 2 = {1, 4}`, and adjacency decomposition of
   `((kneserGraphK n k).graphPower p).adjMatrix ℝ`.

## Main declarations

- `johnsonSchemeRel`, `johnsonBasisMatrix`, `johnsonBoseMesnerSpan`,
  `isNClassAssociationScheme_johnsonSchemeRel`, `isSymmRelAssociationScheme_johnsonSchemeRel`,
  `adjMatrix_johnsonGraphJ_graphPower`
- `eberleinPoly`, `eberleinPoly_def`, `eberleinPoly_zero`, `eberleinPoly_at_zero`,
  `eberleinPoly_one`, `eberleinPoly_symm`, `eberleinPoly_natCast_eq_sum_choose`
- `kneserDistMap`, `dist_kneserGraphK_eq_kneserDistMap`, `kneserDistMap_zero`, `kneserDistMap_self`,
  `kneserPreimage`, `kneserPreimage_eq_filter_Icc`, `kneserPreimage_nine_four_two`,
  `adjMatrix_kneserGraphK_graphPower`

## Source correspondence

- `main.tex:533-543`: `johnsonSchemeRel`, `johnsonBasisMatrix`,
  `johnsonBoseMesnerSpan`, `isNClassAssociationScheme_johnsonSchemeRel`,
  `isSymmRelAssociationScheme_johnsonSchemeRel`, `adjMatrix_johnsonGraphJ_graphPower`.
- `main.tex:547-550`: `eberleinPoly`, `eberleinPoly_def`, `eberleinPoly_zero`,
  `eberleinPoly_at_zero`, `eberleinPoly_one`, `eberleinPoly_symm`,
  `eberleinPoly_natCast_eq_sum_choose`.
- `main.tex:556-566`: `kneserDistMap`, `dist_kneserGraphK_eq_kneserDistMap`.
- `main.tex:604-606`: `kneserDistMap_zero`, `kneserDistMap_self`,
  `kneserPreimage`, `kneserPreimage_eq_filter_Icc`, `kneserPreimage_nine_four_two`,
  `adjMatrix_kneserGraphK_graphPower`.

## Formalization notes

In Definition 10 (`main.tex:533-536`), nonemptiness of all $k + 1$ relation classes $J_0^{(n)},
\dots, J_k^{(n)}$ requires $2k \le n$ (`isNClassAssociationScheme_johnsonSchemeRel`); see
`Papers/arxiv_2601_01962/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_01962

open SimpleGraph

/-! ### 1. Finite Subset Helpers and Johnson Association Scheme -/

/-- Cardinality of the discrete interval `{r : Fin n | a ≤ r.val ∧ r.val < b}`. -/
theorem card_fin_interval {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ a ≤ r.val ∧ r.val < b).card = b - a := by
  let emb : Fin (b - a) ↪ Fin n :=
    ⟨fun j ↦ ⟨a + j.val, by omega⟩,
      fun x y h ↦ Fin.ext (by
        have hv : a + x.val = a + y.val := congrArg Fin.val h
        omega)⟩
  have hmap : (Finset.univ.filter fun r : Fin n ↦ a ≤ r.val ∧ r.val < b) =
      Finset.univ.map emb := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨r.val - a, by omega⟩, Fin.ext (Nat.add_sub_of_le ha)⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hv : a + j.val = r.val := congrArg Fin.val hj
    omega
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Cardinality `n.choose r` of the $r$-subset vertex type `{s : Finset (Fin n) // s.card = r}`. -/
theorem card_johnsonVertex (n r : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = r} = n.choose r := by
  have heq : Fintype.card {s : Finset (Fin n) // s.card = r} =
      Fintype.card {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard r} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard])
  rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- **Definition 10**: Relation $J_i^{(n)} = \{(A, B) \in \binom{[n]}{k} \times
\binom{[n]}{k} \mid |A \cap B| = k - i\}$ of the Johnson association scheme (`0 ≤ i ≤ k`). -/
def johnsonSchemeRel (n k : ℕ) (i : Fin (k + 1)) :
    Set ({s : Finset (Fin n) // s.card = k} × {s : Finset (Fin n) // s.card = k}) :=
  {AB | (AB.1.1 ∩ AB.2.1).card = k - i.val}

/-- Membership characterization for `johnsonSchemeRel`. -/
@[simp, grind =]
theorem mem_johnsonSchemeRel_iff {n k : ℕ} {i : Fin (k + 1)}
    {A B : {s : Finset (Fin n) // s.card = k}} :
    (A, B) ∈ johnsonSchemeRel n k i ↔ (A.1 ∩ B.1).card = k - i.val :=
  Iff.rfl

/-- Basis matrix $B_i^{(n)} \in \mathbb{R}^{\binom{n}{k} \times \binom{n}{k}}$ of the Johnson
association scheme (`main.tex:538-542`), equal to `1` when `|A ∩ B| = k - i` and `0` otherwise. -/
def johnsonBasisMatrix (n k : ℕ) (i : Fin (k + 1)) :
    Matrix {s : Finset (Fin n) // s.card = k} {s : Finset (Fin n) // s.card = k} ℝ :=
  Matrix.of fun A B ↦ if (A.1 ∩ B.1).card = k - i.val then 1 else 0

/-- Entry evaluation of `johnsonBasisMatrix` (`main.tex:538-542`). -/
@[simp, grind =]
theorem johnsonBasisMatrix_apply (n k : ℕ) (i : Fin (k + 1))
    (A B : {s : Finset (Fin n) // s.card = k}) :
    johnsonBasisMatrix n k i A B = if (A.1 ∩ B.1).card = k - i.val then 1 else 0 := by
  rfl

/-- Real Bose--Mesner span $\mathcal{B} = \mathrm{span}_{\mathbb{R}}\{B_i^{(n)}\}_{i=0}^k$ of the
Johnson association scheme (`main.tex:538`). -/
def johnsonBoseMesnerSpan (n k : ℕ) :
    Submodule ℝ (Matrix {s : Finset (Fin n) // s.card = k}
      {s : Finset (Fin n) // s.card = k} ℝ) :=
  Submodule.span ℝ (Set.range (johnsonBasisMatrix n k))

private def equivFourDisjointFinsets {n : ℕ} {A₁ A₂ A₃ A₄ : Finset (Fin n)}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h14 : Disjoint A₁ A₄)
    (h23 : Disjoint A₂ A₃) (h24 : Disjoint A₂ A₄) (h34 : Disjoint A₃ A₄)
    (hU : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Finset.univ) :
    Fin n ≃ ({x // x ∈ A₁} ⊕ {x // x ∈ A₂}) ⊕ ({x // x ∈ A₃} ⊕ {x // x ∈ A₄}) where
  toFun x :=
    if h1 : x ∈ A₁ then .inl (.inl ⟨x, h1⟩)
    else if h2 : x ∈ A₂ then .inl (.inr ⟨x, h2⟩)
    else if h3 : x ∈ A₃ then .inr (.inl ⟨x, h3⟩)
    else .inr (.inr ⟨x, by
      have hx := hU ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with ((h | h) | h) | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact h⟩)
  invFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (Sum.elim Subtype.val Subtype.val)
  left_inv x := by
    by_cases h1 : x ∈ A₁
    · simp [h1]
    · by_cases h2 : x ∈ A₂
      · simp [h1, h2]
      · by_cases h3 : x ∈ A₃ <;> simp [h1, h2, h3]
  right_inv := by
    rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩))
    · simp [hx]
    · simp [hx, Finset.disjoint_left.mp h12.symm hx]
    · simp [hx, Finset.disjoint_left.mp h13.symm hx, Finset.disjoint_left.mp h23.symm hx]
    · simp [Finset.disjoint_left.mp h14.symm hx, Finset.disjoint_left.mp h24.symm hx,
        Finset.disjoint_left.mp h34.symm hx]

private noncomputable def johnsonPairEquivOfInterEq {n k : ℕ}
    {A B A' B' : {s : Finset (Fin n) // s.card = k}}
    (hinter : (A.1 ∩ B.1).card = (A'.1 ∩ B'.1).card) :
    {Φ : {s : Finset (Fin n) // s.card = k} ≃ {s : Finset (Fin n) // s.card = k} //
      Φ A = A' ∧ Φ B = B' ∧ ∀ X Y, ((Φ X).1 ∩ (Φ Y).1).card = (X.1 ∩ Y.1).card} := by
  classical
  let P₁ := A.1 ∩ B.1
  let P₂ := A.1 \ B.1
  let P₃ := B.1 \ A.1
  let P₄ := (A.1 ∪ B.1)ᶜ
  let Q₁ := A'.1 ∩ B'.1
  let Q₂ := A'.1 \ B'.1
  let Q₃ := B'.1 \ A'.1
  let Q₄ := (A'.1 ∪ B'.1)ᶜ
  have hdisjP : Disjoint P₁ P₂ ∧ Disjoint P₁ P₃ ∧ Disjoint P₁ P₄ ∧
      Disjoint P₂ P₃ ∧ Disjoint P₂ P₄ ∧ Disjoint P₃ P₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [P₁, P₂, P₃, P₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hdisjQ : Disjoint Q₁ Q₂ ∧ Disjoint Q₁ Q₃ ∧ Disjoint Q₁ Q₄ ∧
      Disjoint Q₂ Q₃ ∧ Disjoint Q₂ Q₄ ∧ Disjoint Q₃ Q₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [Q₁, Q₂, Q₃, Q₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hUP : P₁ ∪ P₂ ∪ P₃ ∪ P₄ = Finset.univ := by
    ext x
    simp only [P₁, P₂, P₃, P₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hUQ : Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ = Finset.univ := by
    ext x
    simp only [Q₁, Q₂, Q₃, Q₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hc1 : Fintype.card {x // x ∈ P₁} = Fintype.card {x // x ∈ Q₁} := by
    simpa [Fintype.card_coe] using hinter
  have hc2 : Fintype.card {x // x ∈ P₂} = Fintype.card {x // x ∈ Q₂} := by
    simp only [Fintype.card_coe, P₂, Q₂]
    have hA := Finset.card_sdiff_add_card_inter A.1 B.1
    have hA' := Finset.card_sdiff_add_card_inter A'.1 B'.1
    rw [A.2] at hA
    rw [A'.2, ← hinter] at hA'
    omega
  have hc3 : Fintype.card {x // x ∈ P₃} = Fintype.card {x // x ∈ Q₃} := by
    simp only [Fintype.card_coe, P₃, Q₃]
    have hB := Finset.card_sdiff_add_card_inter B.1 A.1
    have hB' := Finset.card_sdiff_add_card_inter B'.1 A'.1
    rw [B.2, Finset.inter_comm B.1 A.1] at hB
    rw [B'.2, Finset.inter_comm B'.1 A'.1, ← hinter] at hB'
    omega
  have hc4 : Fintype.card {x // x ∈ P₄} = Fintype.card {x // x ∈ Q₄} := by
    simp only [Fintype.card_coe, P₄, Q₄, Finset.card_compl, Fintype.card_fin]
    have hAB := Finset.card_union_add_card_inter A.1 B.1
    have hAB' := Finset.card_union_add_card_inter A'.1 B'.1
    rw [A.2, B.2] at hAB
    rw [A'.2, B'.2, ← hinter] at hAB'
    omega
  let eP := equivFourDisjointFinsets hdisjP.1 hdisjP.2.1 hdisjP.2.2.1 hdisjP.2.2.2.1
    hdisjP.2.2.2.2.1 hdisjP.2.2.2.2.2 hUP
  let eQ := equivFourDisjointFinsets hdisjQ.1 hdisjQ.2.1 hdisjQ.2.2.1 hdisjQ.2.2.2.1
    hdisjQ.2.2.2.2.1 hdisjQ.2.2.2.2.2 hUQ
  let eSum := Equiv.sumCongr
    (Equiv.sumCongr (Fintype.equivOfCardEq hc1) (Fintype.equivOfCardEq hc2))
    (Equiv.sumCongr (Fintype.equivOfCardEq hc3) (Fintype.equivOfCardEq hc4))
  let π : Equiv.Perm (Fin n) := eP.trans (eSum.trans eQ.symm)
  have hπP₁ : ∀ x, x ∈ P₁ → π x ∈ Q₁ := fun x hx ↦ by
    simp [π, eP, eQ, eSum, equivFourDisjointFinsets, hx]
  have hπP₂ : ∀ x, x ∈ P₂ → π x ∈ Q₂ := fun x hx ↦ by
    have hnot1 : x ∉ P₁ := Finset.disjoint_left.mp hdisjP.1.symm hx
    simp [π, eP, eQ, eSum, equivFourDisjointFinsets, hnot1, hx]
  have hπP₃ : ∀ x, x ∈ P₃ → π x ∈ Q₃ := fun x hx ↦ by
    have hnot1 : x ∉ P₁ := Finset.disjoint_left.mp hdisjP.2.1.symm hx
    have hnot2 : x ∉ P₂ := Finset.disjoint_left.mp hdisjP.2.2.2.1.symm hx
    simp [π, eP, eQ, eSum, equivFourDisjointFinsets, hnot1, hnot2, hx]
  let Φ : {s : Finset (Fin n) // s.card = k} ≃ {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun X ↦ ⟨X.1.map π.toEmbedding, by rw [Finset.card_map, X.2]⟩
      invFun := fun Y ↦ ⟨Y.1.map π.symm.toEmbedding, by rw [Finset.card_map, Y.2]⟩
      left_inv := fun X ↦ Subtype.ext (by ext x; simp)
      right_inv := fun Y ↦ Subtype.ext (by ext x; simp) }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [A'.2, (Φ A).2])
    intro y hy
    change y ∈ A.1.map π.toEmbedding at hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hxA, rfl⟩
    by_cases hxB : x ∈ B.1
    · exact Finset.inter_subset_left (hπP₁ x (Finset.mem_inter.mpr ⟨hxA, hxB⟩))
    · exact Finset.sdiff_subset (hπP₂ x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
  · apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [B'.2, (Φ B).2])
    intro y hy
    change y ∈ B.1.map π.toEmbedding at hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hxB, rfl⟩
    by_cases hxA : x ∈ A.1
    · exact Finset.inter_subset_right (hπP₁ x (Finset.mem_inter.mpr ⟨hxA, hxB⟩))
    · exact Finset.sdiff_subset (hπP₃ x (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩))
  · intro X Y
    have hmap : (Φ X).1 ∩ (Φ Y).1 = (X.1 ∩ Y.1).map π.toEmbedding := by
      change (X.1.map π.toEmbedding) ∩ (Y.1.map π.toEmbedding) = (X.1 ∩ Y.1).map π.toEmbedding
      ext y
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
        have hx12 : x₁ = x₂ := π.injective heq.symm
        subst hx12
        exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    rw [hmap, Finset.card_map]

private lemma exists_pair_mem_johnsonSchemeRel {n k : ℕ} (hn : 2 * k ≤ n) (i : Fin (k + 1)) :
    (johnsonSchemeRel n k i).Nonempty := by
  have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  let A_set : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 0 ≤ r.val ∧ r.val < k
  have hA_card : A_set.card = k := by
    rw [card_fin_interval (Nat.zero_le k) (by omega), Nat.sub_zero]
  let B₁ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 0 ≤ r.val ∧ r.val < k - i.val
  let B₂ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ k ≤ r.val ∧ r.val < k + i.val
  have hB₁_card : B₁.card = k - i.val := by
    rw [card_fin_interval (Nat.zero_le _) (by omega), Nat.sub_zero]
  have hB₂_card : B₂.card = i.val := by
    rw [card_fin_interval (by omega) (by omega)]
    omega
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    omega
  let B_set : Finset (Fin n) := B₁ ∪ B₂
  have hB_card : B_set.card = k := by
    dsimp only [B_set]
    rw [Finset.card_union_of_disjoint hdisj, hB₁_card, hB₂_card]
    omega
  let A₀ : {s : Finset (Fin n) // s.card = k} := ⟨A_set, hA_card⟩
  let B₀ : {s : Finset (Fin n) // s.card = k} := ⟨B_set, hB_card⟩
  refine ⟨(A₀, B₀), ?_⟩
  rw [mem_johnsonSchemeRel_iff]
  have hinter : A₀.1 ∩ B₀.1 = B₁ := by
    ext r
    simp only [A₀, B₀, A_set, B_set, B₁, B₂, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hinter, hB₁_card]

/-- For `1 ≤ k` and `2 * k ≤ n`, the Johnson scheme `johnsonSchemeRel n k` is a $k$-class
association scheme (`\label{defn:10}`, satisfying `\label{defn:7}`). -/
theorem isNClassAssociationScheme_johnsonSchemeRel {n k : ℕ} (_hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsNClassAssociationScheme k (johnsonSchemeRel n k) := by
  rw [isNClassAssociationScheme_iff]
  refine ⟨exists_pair_mem_johnsonSchemeRel hn, ?_, ?_, ?_, ?_⟩
  · intro A B
    have hle : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    refine ⟨⟨k - (A.1 ∩ B.1).card, by omega⟩, ?_, ?_⟩
    · dsimp only
      rw [mem_johnsonSchemeRel_iff]
      dsimp
      omega
    · intro j hj
      rw [mem_johnsonSchemeRel_iff] at hj
      have hj_le : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      exact Fin.ext (by dsimp; omega)
  · ext ⟨A, B⟩
    simp only [johnsonSchemeRel, Fin.val_zero, Nat.sub_zero, Set.mem_ofPred_eq]
    refine ⟨fun hcard ↦ ?_, fun hAB ↦ by rw [hAB, Finset.inter_self, B.2]⟩
    have hsA : A.1 ∩ B.1 = A.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, A.2])
    have hsB : A.1 ∩ B.1 = B.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, B.2])
    exact Subtype.ext (hsA.symm.trans hsB)
  · intro i _
    refine ⟨i, ?_⟩
    ext ⟨A, B⟩
    simp [johnsonSchemeRel, Finset.inter_comm]
  · intro i j m
    obtain ⟨⟨A₀, B₀⟩, hm₀⟩ := exists_pair_mem_johnsonSchemeRel hn m
    rw [mem_johnsonSchemeRel_iff] at hm₀
    refine ⟨(Set.toFinite {Z : {s : Finset (Fin n) // s.card = k} |
        (A₀, Z) ∈ johnsonSchemeRel n k i ∧ (Z, B₀) ∈ johnsonSchemeRel n k j}).toFinset.card, ?_⟩
    intro A B hAB
    rw [mem_johnsonSchemeRel_iff] at hAB
    obtain ⟨Φ, hΦA, hΦB, hΦinter⟩ := johnsonPairEquivOfInterEq (hm₀.trans hAB.symm)
    refine Finset.card_bij (fun Z _ ↦ Φ.symm Z) (fun Z hZ ↦ ?_)
      (fun _ _ _ _ h ↦ Φ.symm.injective h) (fun W hW ↦ ⟨Φ W, ?_, by simp⟩)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_johnsonSchemeRel_iff] at hZ ⊢
      have hA' : A₀ = Φ.symm A := by rw [← hΦA, Φ.symm_apply_apply]
      have hB' : B₀ = Φ.symm B := by rw [← hΦB, Φ.symm_apply_apply]
      rw [hA', hB', ← hΦinter (Φ.symm A) (Φ.symm Z), ← hΦinter (Φ.symm Z) (Φ.symm B),
        Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact hZ
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_johnsonSchemeRel_iff] at hW ⊢
      rw [← hΦA, ← hΦB, hΦinter, hΦinter]
      exact hW

/-- For `1 ≤ k` and `2 * k ≤ n`, the Johnson scheme is a symmetric binary-relation association
scheme. -/
theorem isSymmRelAssociationScheme_johnsonSchemeRel {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsSymmRelAssociationScheme (0 : Fin (k + 1)) (johnsonSchemeRel n k) := by
  refine ⟨(isNClassAssociationScheme_johnsonSchemeRel hk hn).isRelAssociationScheme, fun i ↦ ?_⟩
  ext ⟨A, B⟩
  simp [johnsonSchemeRel, Finset.inter_comm]

/-- Adjacency matrix decomposition `A(J(n, k)^p) = ∑_{i=1}^p B_i^{(n)}` (`main.tex:588`). -/
theorem adjMatrix_johnsonGraphJ_graphPower {n k p : ℕ} (_hp_le : p ≤ k) :
    ((johnsonGraphJ n k).graphPower p).adjMatrix ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ i.val ∧ i.val ≤ p),
        johnsonBasisMatrix n k i := by
  ext A B
  rw [adjMatrix_apply, Matrix.sum_apply]
  have hinter_le : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  by_cases hadj : ((johnsonGraphJ n k).graphPower p).Adj A B
  · simp only [hadj, ↓reduceIte, johnsonBasisMatrix_apply]
    rw [graphPower_adj, SimpleGraph.edist_johnsonGraph, Nat.cast_le] at hadj
    have hd_pos : 1 ≤ k - (A.1 ∩ B.1).card := by
      by_contra h0
      have hcard : (A.1 ∩ B.1).card = k := by omega
      have hsA : A.1 ∩ B.1 = A.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, A.2])
      have hsB : A.1 ∩ B.1 = B.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, B.2])
      exact hadj.1 (Subtype.ext (hsA.symm.trans hsB))
    let i₀ : Fin (k + 1) := ⟨k - (A.1 ∩ B.1).card, by omega⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ 1 ≤ i.val ∧ i.val ≤ p) := by
      simp [i₀, hd_pos, hadj.2]
    rw [Finset.sum_eq_single i₀]
    · have hsub : (A.1 ∩ B.1).card = k - i₀.val := by dsimp [i₀]; omega
      simp [hsub]
    · intro i _ hne
      have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      have hval : (A.1 ∩ B.1).card ≠ k - i.val := by
        intro heq
        apply hne
        ext
        dsimp [i₀]
        omega
      simp [hval]
    · intro hnot
      exact absurd hi₀_mem hnot
  · simp only [hadj, ↓reduceIte, johnsonBasisMatrix_apply]
    rw [graphPower_adj, SimpleGraph.edist_johnsonGraph, Nat.cast_le] at hadj
    rw [eq_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hneq : (A.1 ∩ B.1).card ≠ k - i.val := by
      intro heq
      apply hadj
      refine ⟨?_, by omega⟩
      rintro rfl
      rw [Finset.inter_self, A.2] at heq
      omega
    simp [hneq]

/-! ### 2. Eberlein Polynomials -/

/-- **Definition 11**: The $i$-th Eberlein polynomial
$\mathcal{E}_i(x; n, k) = \sum_{t=0}^i (-1)^t \binom{x}{t} \binom{k - x}{i - t}
\binom{n - k - x}{i - t}$ for $x \in \mathbb{R}$ and $n, k \in \mathbb{N}$. -/
noncomputable def eberleinPoly (i : ℕ) (x : ℝ) (n k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (i + 1),
    (-1 : ℝ) ^ t * Ring.choose x t * Ring.choose ((k : ℝ) - x) (i - t) *
      Ring.choose ((n : ℝ) - (k : ℝ) - x) (i - t)

/-- Definitional unfolding of `eberleinPoly`. -/
theorem eberleinPoly_def (i : ℕ) (x : ℝ) (n k : ℕ) :
    eberleinPoly i x n k =
      ∑ t ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ t * Ring.choose x t * Ring.choose ((k : ℝ) - x) (i - t) *
          Ring.choose ((n : ℝ) - (k : ℝ) - x) (i - t) := by
  rfl

/-- Base case $\mathcal{E}_0(x; n, k) = 1$ (`main.tex:639`). -/
@[simp]
theorem eberleinPoly_zero (x : ℝ) (n k : ℕ) : eberleinPoly 0 x n k = 1 := by
  simp [eberleinPoly_def]

/-- Evaluation at $x = 0$: $\mathcal{E}_i(0; n, k) = \binom{k}{i} \binom{n - k}{i}$ for `k ≤ n`
(`main.tex:592`). -/
theorem eberleinPoly_at_zero {i n k : ℕ} (hk : k ≤ n) :
    eberleinPoly i 0 n k = (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
  rw [eberleinPoly_def, Finset.sum_eq_single 0]
  · have hnk : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk).symm
    simp [hnk, Ring.choose_natCast]
  · intro t _ ht0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    simp [Ring.choose_zero_succ]
  · simp

/-- Degree-`1` evaluation $\mathcal{E}_1(x; n, k) = (k - x)(n - k - x) - x$
(`\label{remark:4.3}`, `main.tex:601`). -/
theorem eberleinPoly_one (x : ℝ) (n k : ℕ) :
    eberleinPoly 1 x n k = ((k : ℝ) - x) * ((n : ℝ) - (k : ℝ) - x) - x := by
  rw [eberleinPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Ring.choose_zero_right, Nat.sub_zero, Ring.choose_one_right, one_mul,
    pow_one, Nat.sub_self, mul_one]
  ring

/-- Complement symmetry $\mathcal{E}_i(x; n, n - k) = \mathcal{E}_i(x; n, k)$ for `k ≤ n`. -/
theorem eberleinPoly_symm {i n k : ℕ} (x : ℝ) (hk : k ≤ n) :
    eberleinPoly i x n (n - k) = eberleinPoly i x n k := by
  rw [eberleinPoly_def, eberleinPoly_def]
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hnk, show (n : ℝ) - ((n : ℝ) - (k : ℝ)) - x = (k : ℝ) - x by ring]
  ring

/-- Combinatorial `Nat.choose` expression for `eberleinPoly i (j : ℝ) n k` whenever `j ≤ k`,
`j ≤ n - k`, and `k ≤ n`. -/
theorem eberleinPoly_natCast_eq_sum_choose {i j n k : ℕ} (hjk : j ≤ k) (hjnk : j ≤ n - k)
    (hk : k ≤ n) :
    eberleinPoly i (j : ℝ) n k =
      ∑ t ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ t * (j.choose t : ℝ) * ((k - j).choose (i - t) : ℝ) *
          ((n - k - j).choose (i - t) : ℝ) := by
  rw [eberleinPoly_def]
  have h1 : (k : ℝ) - (j : ℝ) = ((k - j : ℕ) : ℝ) := (Nat.cast_sub hjk).symm
  have h2 : (n : ℝ) - (k : ℝ) - (j : ℝ) = ((n - k - j : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hk, ← Nat.cast_sub hjnk]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast]

/-! ### 3. Kneser Distance Mapping -/

/-- Distance-transfer function $\delta_{n,k}(i) = \min\{2\lceil i/(n - 2k)\rceil,
2\lceil(k - i)/(n - 2k)\rceil + 1\}$ mapping Johnson distances to Kneser distances. -/
noncomputable def kneserDistMap (n k i : ℕ) : ℕ :=
  min (2 * ⌈((i : ℝ) / (n - 2 * k : ℝ))⌉₊) (2 * ⌈((k - i : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1)

/-- **Lemma 4.1**: For `1 ≤ k`, `2 * k < n`, and any $k$-subsets `A, B` of
`Fin n`, `(kneserGraphK n k).dist A B = kneserDistMap n k ((johnsonGraphJ n k).dist A B)`. -/
theorem dist_kneserGraphK_eq_kneserDistMap {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (A B : {s : Finset (Fin n) // s.card = k}) :
    (kneserGraphK n k).dist A B = kneserDistMap n k ((johnsonGraphJ n k).dist A B) := by
  have hx_le : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  rw [dist_kneserGraphK hk hn A B rfl, SimpleGraph.dist_johnsonGraph]
  dsimp only [kneserDistMap]
  rw [Nat.cast_sub hx_le, sub_sub_cancel]

/-- At distance `0`, `kneserDistMap n k 0 = 0`. -/
theorem kneserDistMap_zero {n k : ℕ} (_hn : 2 * k < n) : kneserDistMap n k 0 = 0 := by
  simp [kneserDistMap]

/-- At Johnson distance `k`, `kneserDistMap n k k = 1` for `1 ≤ k` and `2 * k < n`. -/
theorem kneserDistMap_self {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    kneserDistMap n k k = 1 := by
  dsimp only [kneserDistMap]
  simp only [sub_self, zero_div, Nat.ceil_zero, mul_zero, zero_add]
  have hden_pos : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
    have : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv_pos : 0 < (k : ℝ) / ((n : ℝ) - 2 * (k : ℝ)) := div_pos hk_pos hden_pos
  have hceil_pos : 1 ≤ ⌈((k : ℝ) / ((n : ℝ) - 2 * (k : ℝ)))⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
  omega

/-- Preimage $\delta_{n,k}^{-1}([p]) = \{i \in \{0, \dots, k\} \mid 1 \le \delta_{n,k}(i) \le p\}$
of Johnson distances mapping into `{1, …, p}` in `kneserGraphK n k`. -/
noncomputable def kneserPreimage (n k p : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p

/-- Equivalent presentation of `kneserPreimage n k p` over `Finset.Icc 1 k` since
`kneserDistMap n k 0 = 0`. -/
theorem kneserPreimage_eq_filter_Icc {n k p : ℕ} (hn : 2 * k < n) :
    kneserPreimage n k p =
      (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p := by
  ext i
  simp only [kneserPreimage, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun ⟨hlt, h1, hp⟩ ↦ ⟨⟨?_, Nat.lt_succ_iff.mp hlt⟩, h1, hp⟩,
    fun ⟨⟨h1i, hik⟩, h1, hp⟩ ↦ ⟨Nat.lt_succ_of_le hik, h1, hp⟩⟩
  by_contra hi0
  have h0 : i = 0 := by omega
  subst h0
  rw [kneserDistMap_zero hn] at h1
  omega

/-- **Remark 4.4**: Concrete non-contiguity witness showing that for
`(n, k, p) = (9, 4, 2)`, the preimage $\delta_{9,4}^{-1}([2])$ equals `{1, 4}`. -/
theorem kneserPreimage_nine_four_two : kneserPreimage 9 4 2 = {1, 4} := by
  have hd0 : kneserDistMap 9 4 0 = 0 := kneserDistMap_zero (by omega)
  have hd1 : kneserDistMap 9 4 1 = 2 := by dsimp only [kneserDistMap]; norm_num
  have hd2 : kneserDistMap 9 4 2 = 4 := by dsimp only [kneserDistMap]; norm_num
  have hd3 : kneserDistMap 9 4 3 = 3 := by dsimp only [kneserDistMap]; norm_num
  have hd4 : kneserDistMap 9 4 4 = 1 := kneserDistMap_self (by omega) (by omega)
  ext i
  simp only [kneserPreimage, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hlt, h1, h2⟩ ↦ ?_, ?_⟩
  · interval_cases i <;> simp_all
  · rintro (rfl | rfl) <;> simp [hd1, hd4]

/-- Adjacency matrix decomposition `A(K(n, k)^p) = ∑_{i ∈ δ_{n,k}^{-1}([p])} B_i^{(n)}`
(`main.tex:596`). -/
theorem adjMatrix_kneserGraphK_graphPower {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    ((kneserGraphK n k).graphPower p).adjMatrix ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ∈ kneserPreimage n k p),
        johnsonBasisMatrix n k i := by
  have hconn : (kneserGraphK n k).Connected :=
    SimpleGraph.connected_kneserGraph hk (by simpa using hn)
  ext A B
  rw [adjMatrix_apply, Matrix.sum_apply]
  have hinter_le : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  by_cases hadj : ((kneserGraphK n k).graphPower p).Adj A B
  · simp only [hadj, ↓reduceIte, johnsonBasisMatrix_apply]
    rw [graphPower_adj_iff_dist hconn, dist_kneserGraphK_eq_kneserDistMap hk hn,
      SimpleGraph.dist_johnsonGraph] at hadj
    let i₀ : Fin (k + 1) := ⟨k - (A.1 ∩ B.1).card, by omega⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter
        (fun i : Fin (k + 1) ↦ i.val ∈ kneserPreimage n k p) := by
      simp [i₀, kneserPreimage, hadj.1, hadj.2]
    rw [Finset.sum_eq_single i₀]
    · have hsub : (A.1 ∩ B.1).card = k - i₀.val := by dsimp [i₀]; omega
      simp [hsub]
    · intro i _ hne
      have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      have hval : (A.1 ∩ B.1).card ≠ k - i.val := fun heq ↦ hne (Fin.ext (by dsimp [i₀]; omega))
      simp [hval]
    · intro hnot
      exact absurd hi₀_mem hnot
  · simp only [hadj, ↓reduceIte, johnsonBasisMatrix_apply]
    rw [graphPower_adj_iff_dist hconn, dist_kneserGraphK_eq_kneserDistMap hk hn,
      SimpleGraph.dist_johnsonGraph] at hadj
    rw [eq_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kneserPreimage, Finset.mem_range] at hi
    have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hneq : (A.1 ∩ B.1).card ≠ k - i.val := by
      intro heq
      have hdist : k - (A.1 ∩ B.1).card = i.val := by omega
      exact hadj (hdist.symm ▸ hi.2)
    simp [hneq]


end Papers.arxiv_2601_01962

end

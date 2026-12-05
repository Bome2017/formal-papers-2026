module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.NumericalSemigroups
public import PaperLib.Combinatorics.Young.BetaSet
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Keith–Nath Young Diagrams and Hookset Characterization

This module formalizes the Keith–Nath Young diagram `Y_S` of a numerical set, the bijection
with integer partitions, the hook-length formulas and hookset criterion for numerical semigroups
(Proposition 2), and worked Examples 6 and 7 from Section 2.2 of Lorenzo Campioni, *Unrefinable
Partitions into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.numericalSetDiagram`,
  `Papers.arxiv_2601_10227.numericalSetEquivYoungDiagram`,
  `Papers.arxiv_2601_10227.youngDiagramEquivPartition`,
  `Papers.arxiv_2601_10227.numericalSetEquivPartition`: Keith–Nath Young diagram `Y_S` and
  equivalences with `YoungDiagram` and `Σ N : ℕ, N.Partition`.
- `Papers.arxiv_2601_10227.hookLength_firstCol_numericalSetDiagram`,
  `Papers.arxiv_2601_10227.hookLength_topRow_numericalSetDiagram`,
  `Papers.arxiv_2601_10227.hookLength_numericalSetDiagram`,
  `Papers.arxiv_2601_10227.exists_isNumericalSemigroup_iff_hookLength_mem_betaSet`: hook-length
  formulas and hookset criterion.
- `Papers.arxiv_2601_10227.firstColHooks_exampleSemigroup390`,
  `Papers.arxiv_2601_10227.topRowHooks_exampleSemigroup390`,
  `Papers.arxiv_2601_10227.rowLens_numericalSetDiagram_exampleSemigroup390`,
  `Papers.arxiv_2601_10227.hookLengths_diagram_exampleSemigroup390`: Examples 6 and 7.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:414-458` (Keith–Nath diagram, Example 6, Definition 10): `numericalSetDiagram`,
  `betaSet_numericalSetDiagram`, `numericalSetEquivYoungDiagram`, `youngDiagramEquivPartition`,
  `numericalSetEquivPartition`, `rowLens_numericalSetDiagram_exampleSemigroup390`.
- `main.tex:462-522` ( and Example 7): `hookLength_firstCol_numericalSetDiagram`,
  `hookLength_topRow_numericalSetDiagram`, `hookLength_numericalSetDiagram`,
  `exists_isNumericalSemigroup_iff_hookLength_mem_betaSet`, `firstColHooks_exampleSemigroup390`,
  `topRowHooks_exampleSemigroup390`, `hookLengths_diagram_exampleSemigroup390`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_10227

section KeithNathYoungDiagram

/-- The Keith–Nath Young diagram `Y_S` associated with a numerical set `S`, constructed from its
finite set of gaps `Sᶜ` as first-column hook lengths (`β`-set). -/
noncomputable def numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S) : YoungDiagram :=
  YoungDiagram.ofBetaSet (numericalSetGapsFinset hS)

theorem numericalSetDiagram_def {S : Set ℕ} (hS : IsNumericalSet S) :
    numericalSetDiagram hS = YoungDiagram.ofBetaSet (numericalSetGapsFinset hS) := by
  rfl

/-- The first-column hook-length set (`β`-set) of `Y_S` coincides with the gap set `Sᶜ`. -/
@[simp]
theorem betaSet_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S) :
    (numericalSetDiagram hS).betaSet = numericalSetGapsFinset hS :=
  YoungDiagram.betaSet_ofBetaSet fun _ hg ↦ pos_of_mem_numericalSetGapsFinset hS hg

/-- The number of rows of `Y_S` equals the genus `G(S)`. -/
@[simp]
theorem colLen_zero_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S) :
    (numericalSetDiagram hS).colLen 0 = numericalSetGenus S := by
  rw [numericalSetDiagram_def,
    YoungDiagram.colLen_zero_ofBetaSet (fun _ hg ↦ pos_of_mem_numericalSetGapsFinset hS hg),
    card_numericalSetGapsFinset]

@[simp]
theorem numericalSetDiagram_univ :
    numericalSetDiagram isNumericalSet_univ = ⊥ := by
  apply YoungDiagram.eq_of_betaSet_eq
  rw [betaSet_numericalSetDiagram, YoungDiagram.betaSet_bot]
  ext x
  simp

/-- Equivalence between numerical sets and Young diagrams sending `(S, hS)` to `Y_S` and a Young
diagram `μ` to the complement of `μ.betaSet`. -/
noncomputable def numericalSetEquivYoungDiagram :
    {S : Set ℕ // IsNumericalSet S} ≃ YoungDiagram where
  toFun S := numericalSetDiagram S.2
  invFun μ := ⟨(μ.betaSet : Set ℕ)ᶜ,
    isNumericalSet_iff.mpr ⟨fun h0 ↦ μ.zero_notMem_betaSet (Finset.mem_coe.mp h0), by simp⟩⟩
  left_inv S := by
    ext n
    simp [betaSet_numericalSetDiagram]
  right_inv μ := by
    apply YoungDiagram.eq_of_betaSet_eq
    rw [betaSet_numericalSetDiagram]
    ext x
    simp

@[simp]
theorem numericalSetEquivYoungDiagram_apply (S : {S : Set ℕ // IsNumericalSet S}) :
    numericalSetEquivYoungDiagram S = numericalSetDiagram S.2 := by
  rfl

@[simp]
theorem numericalSetEquivYoungDiagram_symm_apply (μ : YoungDiagram) :
    (numericalSetEquivYoungDiagram.symm μ : Set ℕ) = (μ.betaSet : Set ℕ)ᶜ := by
  rfl

/-- Equivalence between Young diagrams and integer partitions `Σ N : ℕ, N.Partition`. -/
def youngDiagramEquivPartition : YoungDiagram ≃ Σ N : ℕ, N.Partition where
  toFun μ := ⟨μ.card, TauCeti.shapePartition μ⟩
  invFun p := YoungDiagram.ofPartition p.2
  left_inv μ := TauCeti.ofPartition_shapePartition μ
  right_inv := by
    rintro ⟨N, ν⟩
    dsimp only
    obtain ⟨μ, hμ⟩ : ∃ μ : YoungDiagram, YoungDiagram.ofPartition ν = μ := ⟨_, rfl⟩
    have hN : N = μ.card := (hμ ▸ YoungDiagram.card_ofPartition ν).symm
    subst hN
    rw [hμ]
    congr 1
    exact YoungDiagram.ofPartition_injective ((TauCeti.ofPartition_shapePartition μ).trans hμ.symm)

@[simp]
theorem youngDiagramEquivPartition_apply (μ : YoungDiagram) :
    youngDiagramEquivPartition μ = ⟨μ.card, TauCeti.shapePartition μ⟩ := by
  rfl

@[simp]
theorem youngDiagramEquivPartition_symm_apply (p : Σ N : ℕ, N.Partition) :
    youngDiagramEquivPartition.symm p = YoungDiagram.ofPartition p.2 := by
  rfl

/-- Keith–Nath bijection between numerical sets and integer partitions `Σ N : ℕ, N.Partition`. -/
noncomputable def numericalSetEquivPartition :
    {S : Set ℕ // IsNumericalSet S} ≃ Σ N : ℕ, N.Partition :=
  numericalSetEquivYoungDiagram.trans youngDiagramEquivPartition

@[simp]
theorem numericalSetEquivPartition_apply (S : {S : Set ℕ // IsNumericalSet S}) :
    numericalSetEquivPartition S =
      ⟨(numericalSetDiagram S.2).card, TauCeti.shapePartition (numericalSetDiagram S.2)⟩ := by
  rfl

@[simp]
theorem numericalSetEquivPartition_symm_apply (p : Σ N : ℕ, N.Partition) :
    (numericalSetEquivPartition.symm p : Set ℕ) =
      ((YoungDiagram.ofPartition p.2).betaSet : Set ℕ)ᶜ := by
  rfl

/-- Order isomorphism enumerating the gaps of `S` in increasing order `s_1^c < ... < s_{G(S)}^c`. -/
noncomputable def sortedGaps {S : Set ℕ} (hS : IsNumericalSet S) :
    Fin (numericalSetGenus S) ≃o numericalSetGapsFinset hS :=
  (numericalSetGapsFinset hS).orderIsoOfFin (card_numericalSetGapsFinset hS)

@[simp]
theorem coe_sortedGaps_apply {S : Set ℕ} (hS : IsNumericalSet S)
    (i : Fin (numericalSetGenus S)) :
    (sortedGaps hS i : ℕ) =
      (numericalSetGapsFinset hS).orderEmbOfFin (card_numericalSetGapsFinset hS) i := by
  rfl

/-- The finite set `{0, s_1, ..., s_{n-1}} = S ∩ [0, F(S))` of elements of `S` strictly below
`F(S)` (empty when `S = ℕ`, where `F(S) = -1`). -/
noncomputable def smallElementsFinset {S : Set ℕ} (hS : IsNumericalSet S) : Finset ℕ :=
  Finset.range (numericalSetFrobenius S).toNat \ numericalSetGapsFinset hS

theorem smallElementsFinset_def {S : Set ℕ} (hS : IsNumericalSet S) :
    smallElementsFinset hS =
      Finset.range (numericalSetFrobenius S).toNat \ numericalSetGapsFinset hS := by
  rfl

@[simp]
theorem mem_smallElementsFinset_iff {S : Set ℕ} (hS : IsNumericalSet S) {k : ℕ} :
    k ∈ smallElementsFinset hS ↔ k < (numericalSetFrobenius S).toNat ∧ k ∈ S := by
  rw [smallElementsFinset_def, Finset.mem_sdiff, Finset.mem_range, mem_numericalSetGapsFinset_iff,
    not_not]

@[simp]
theorem smallElementsFinset_univ : smallElementsFinset isNumericalSet_univ = ∅ := by
  ext k
  simp

/-- Order isomorphism enumerating `smallElementsFinset hS` in increasing order
`0 = s_0 < s_1 < ... < s_{n-1}`. -/
noncomputable def sortedSmallElements {S : Set ℕ} (hS : IsNumericalSet S) :
    Fin (smallElementsFinset hS).card ≃o smallElementsFinset hS :=
  (smallElementsFinset hS).orderIsoOfFin rfl

@[simp]
theorem coe_sortedSmallElements_apply {S : Set ℕ} (hS : IsNumericalSet S)
    (j : Fin (smallElementsFinset hS).card) :
    (sortedSmallElements hS j : ℕ) = (smallElementsFinset hS).orderEmbOfFin rfl j := by
  rfl

private lemma orderEmbOfFin_apply_congr {B₁ B₂ : Finset ℕ} (hB : B₁ = B₂) {m₁ m₂ : ℕ}
    (h₁ : B₁.card = m₁) (h₂ : B₂.card = m₂) (x : Fin m₁) (y : Fin m₂) (hxy : x.1 = y.1) :
    B₁.orderEmbOfFin h₁ x = B₂.orderEmbOfFin h₂ y := by
  subst hB
  subst h₁
  subst h₂
  congr 1
  exact Fin.ext hxy

private lemma orderEmbOfFin_last_eq_max' (B : Finset ℕ) {m : ℕ} (hm : B.card = m)
    (hne : B.Nonempty) (hpos : 0 < m) :
    B.orderEmbOfFin hm ⟨m - 1, Nat.sub_lt hpos Nat.one_pos⟩ = B.max' hne := by
  apply le_antisymm (B.le_max' _ (B.orderEmbOfFin_mem hm _))
  apply Finset.max'_le B _ _ fun g hg ↦ ?_
  let idx : Fin m := (B.orderIsoOfFin hm).symm ⟨g, hg⟩
  have hg_eq : B.orderEmbOfFin hm idx = g :=
    congr_arg Subtype.val ((B.orderIsoOfFin hm).apply_symm_apply ⟨g, hg⟩)
  have hidx_lt : idx.1 < m := idx.2
  rw [← hg_eq]
  exact (B.orderEmbOfFin hm).monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))

private lemma card_filter_lt_orderEmbOfFin_eq {A : Finset ℕ} {m : ℕ} (hm : A.card = m)
    (x : ℕ) :
    (A.filter (· < x)).card =
      (Finset.univ.filter (fun i : Fin m ↦ A.orderEmbOfFin hm i < x)).card := by
  have hmap : A = Finset.univ.map (A.orderEmbOfFin hm).toEmbedding := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ⟨(A.orderIsoOfFin hm).symm ⟨a, ha⟩,
      congr_arg Subtype.val ((A.orderIsoOfFin hm).apply_symm_apply ⟨a, ha⟩)⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem A hm i⟩
  conv_lhs => rw [hmap, Finset.filter_map, Finset.card_map]
  rfl

private lemma lt_card_filter_lt_orderEmbOfFin_iff {A : Finset ℕ} {m : ℕ} (hm : A.card = m)
    (j : Fin m) (x : ℕ) :
    j.1 < (A.filter (· < x)).card ↔ A.orderEmbOfFin hm j < x := by
  rw [card_filter_lt_orderEmbOfFin_eq hm x]
  constructor
  · intro hlt
    by_contra! hge
    have hsub : Finset.univ.filter (fun i : Fin m ↦ A.orderEmbOfFin hm i < x) ⊆ Finset.Iio j :=
      fun i hi ↦ Finset.mem_Iio.mpr
        ((A.orderEmbOfFin hm).lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hge))
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    omega
  · intro hjx
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin m ↦ A.orderEmbOfFin hm i < x) :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        lt_of_le_of_lt ((A.orderEmbOfFin hm).le_iff_le.mpr (Finset.mem_Iic.mp hi)) hjx⟩
    have hle := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub)
    omega

private lemma card_filter_lt_orderEmbOfFin {A : Finset ℕ} {m : ℕ} (hm : A.card = m)
    (j : Fin m) :
    (A.filter (· < A.orderEmbOfFin hm j)).card = j.1 := by
  rw [card_filter_lt_orderEmbOfFin_eq hm]
  have hfilter : Finset.univ.filter (fun i : Fin m ↦
      A.orderEmbOfFin hm i < A.orderEmbOfFin hm j) = Finset.Iio j := by
    ext i; simp [(A.orderEmbOfFin hm).lt_iff_lt]
  rw [hfilter, Fin.card_Iio]

private lemma card_gaps_lt_add_card_small_lt {S : Set ℕ} (hS : IsNumericalSet S)
    (hproper : S ≠ Set.univ) {m : ℕ} (hm : m ≤ (numericalSetFrobenius S).toNat + 1) :
    ((numericalSetGapsFinset hS).filter (· < m)).card +
      ((smallElementsFinset hS).filter (· < m)).card = m := by
  have hF_not : (numericalSetFrobenius S).toNat ∉ S := numericalSetFrobenius_toNat_notMem hS hproper
  have hgaps : (numericalSetGapsFinset hS).filter (· < m) =
      Finset.range m ∩ numericalSetGapsFinset hS := by ext k; simp [and_comm]
  have hsmall : (smallElementsFinset hS).filter (· < m) =
      Finset.range m \ numericalSetGapsFinset hS := by
    ext k
    simp only [Finset.mem_filter, mem_smallElementsFinset_iff, Finset.mem_sdiff, Finset.mem_range,
      mem_numericalSetGapsFinset_iff, not_not]
    refine ⟨fun ⟨⟨_, hkS⟩, hkm⟩ ↦ ⟨hkm, hkS⟩, fun ⟨hkm, hkS⟩ ↦ ⟨⟨?_, hkS⟩, hkm⟩⟩
    by_contra! hge
    exact hF_not ((show k = (numericalSetFrobenius S).toNat by omega) ▸ hkS)
  rw [hgaps, hsmall, Finset.card_inter_add_card_sdiff, Finset.card_range]

/-- For `0 ≤ i < G(S)`, the first-column hook length of `Y_S` in row `G(S) - 1 - i` (the `i`-th
row from the bottom) equals the `i`-th gap of `S` in increasing order. -/
theorem hookLength_firstCol_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S)
    (i : Fin (numericalSetGenus S)) :
    (numericalSetDiagram hS).hookLength (numericalSetGenus S - 1 - i.1, 0) =
      (sortedGaps hS i : ℕ) := by
  have hcardB : (numericalSetGapsFinset hS).card = numericalSetGenus S :=
    card_numericalSetGapsFinset hS
  have hcard_beta : (numericalSetDiagram hS).betaSet.card = numericalSetGenus S := by
    rw [betaSet_numericalSetDiagram, hcardB]
  have hr_beta : numericalSetGenus S - 1 - i.1 < (numericalSetDiagram hS).betaSet.card := by omega
  have hb := YoungDiagram.betaDescElem_betaSet (numericalSetDiagram hS)
    ⟨numericalSetGenus S - 1 - i.1, hr_beta⟩
  rw [YoungDiagram.firstColHook_apply, YoungDiagram.betaDescElem_apply] at hb
  dsimp only at hb
  rw [← hb, coe_sortedGaps_apply]
  refine orderEmbOfFin_apply_congr (betaSet_numericalSetDiagram hS) rfl hcardB
    (Fin.rev ⟨numericalSetGenus S - 1 - i.1, hr_beta⟩) i ?_
  rw [Fin.val_rev]
  dsimp only
  omega

/-- In row `r : Fin G(S)` from the top, the first-column hook length of `Y_S` equals
`sortedGaps hS r.rev`. -/
theorem hookLength_firstCol_topDown_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S)
    (r : Fin (numericalSetGenus S)) :
    (numericalSetDiagram hS).hookLength (r.1, 0) = (sortedGaps hS r.rev : ℕ) := by
  have h := hookLength_firstCol_numericalSetDiagram hS r.rev
  have hidx : numericalSetGenus S - 1 - (r.rev : ℕ) = r.1 := by
    simp
    omega
  rwa [hidx] at h

private lemma rowLen_numericalSetDiagram_eq_card_filter {S : Set ℕ} (hS : IsNumericalSet S)
    {r : ℕ} (hr : r < numericalSetGenus S) :
    (numericalSetDiagram hS).rowLen r =
      ((smallElementsFinset hS).filter (· < (numericalSetDiagram hS).hookLength (r, 0))).card := by
  have hproper : S ≠ Set.univ := by
    rintro rfl
    simp at hr
  have hcardB : (numericalSetGapsFinset hS).card = numericalSetGenus S :=
    card_numericalSetGapsFinset hS
  have hrB : r < (numericalSetGapsFinset hS).card := hcardB.symm ▸ hr
  have hhook : (numericalSetDiagram hS).hookLength (r, 0) =
      (numericalSetGapsFinset hS).orderEmbOfFin hcardB (Fin.rev ⟨r, hr⟩) :=
    hookLength_firstCol_topDown_numericalSetDiagram hS ⟨r, hr⟩
  have hbeta_eq : YoungDiagram.betaDescElem (numericalSetGapsFinset hS) ⟨r, hrB⟩ =
      (numericalSetDiagram hS).hookLength (r, 0) := by
    rw [YoungDiagram.betaDescElem_apply, hhook]
    exact orderEmbOfFin_apply_congr rfl rfl hcardB _ _ (by simp [hcardB])
  have hb_mem : (numericalSetDiagram hS).hookLength (r, 0) ∈ numericalSetGapsFinset hS := by
    rw [hhook]
    exact (numericalSetGapsFinset hS).orderEmbOfFin_mem hcardB _
  have hneB : (numericalSetGapsFinset hS).Nonempty := ⟨_, hb_mem⟩
  have hb_le : (numericalSetDiagram hS).hookLength (r, 0) ≤ (numericalSetFrobenius S).toNat := by
    rw [numericalSetFrobenius_eq_max' hS hneB, Int.toNat_natCast]
    exact (numericalSetGapsFinset hS).le_max' _ hb_mem
  have hpart := card_gaps_lt_add_card_small_lt hS hproper (Nat.le_succ_of_le hb_le)
  have hgaps_lt :
      ((numericalSetGapsFinset hS).filter (· < (numericalSetDiagram hS).hookLength (r, 0))).card =
        numericalSetGenus S - 1 - r := by
    rw [hhook, card_filter_lt_orderEmbOfFin hcardB]
    simp
    omega
  have hrow : (numericalSetDiagram hS).rowLen r =
      (numericalSetDiagram hS).hookLength (r, 0) - (numericalSetGenus S - 1 - r) := by
    conv_lhs => rw [numericalSetDiagram_def, YoungDiagram.rowLen_ofBetaSet_lt _ hrB]
    rw [hbeta_eq, hcardB]
  omega

/-- The number of columns `rowLen 0` of `Y_S` equals `#(smallElementsFinset hS)`. -/
@[simp]
theorem rowLen_zero_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S) :
    (numericalSetDiagram hS).rowLen 0 = (smallElementsFinset hS).card := by
  by_cases hproper : S = Set.univ
  · subst hproper
    simp
  · have hGpos : 0 < numericalSetGenus S :=
      Nat.pos_of_ne_zero ((numericalSetGenus_eq_zero_iff hS).not.mpr hproper)
    rw [rowLen_numericalSetDiagram_eq_card_filter hS hGpos]
    have hcardB : (numericalSetGapsFinset hS).card = numericalSetGenus S :=
      card_numericalSetGapsFinset hS
    have hneB : (numericalSetGapsFinset hS).Nonempty := Finset.card_pos.mp (hcardB.symm ▸ hGpos)
    have hF_eq : (numericalSetDiagram hS).hookLength (0, 0) =
        (numericalSetFrobenius S).toNat := by
      rw [hookLength_firstCol_topDown_numericalSetDiagram hS ⟨0, hGpos⟩, coe_sortedGaps_apply,
        numericalSetFrobenius_eq_max' hS hneB, Int.toNat_natCast,
        ← orderEmbOfFin_last_eq_max' (numericalSetGapsFinset hS) hcardB hneB hGpos]
      exact orderEmbOfFin_apply_congr rfl hcardB hcardB _ _ (by simp)
    rw [hF_eq, Finset.filter_eq_self.mpr]
    intro k hk
    exact ((mem_smallElementsFinset_iff hS).mp hk).1

/-- Membership characterization for cells of `Y_S`: `(r, j) ∈ Y_S` if and only if `r < G(S)`,
`j < #(smallElementsFinset hS)`, and `s_j < h(r, 0)`. -/
theorem mem_numericalSetDiagram_iff {S : Set ℕ} (hS : IsNumericalSet S) {r j : ℕ} :
    (r, j) ∈ numericalSetDiagram hS ↔
      ∃ hj : j < (smallElementsFinset hS).card,
        r < numericalSetGenus S ∧
          (sortedSmallElements hS ⟨j, hj⟩ : ℕ) < (numericalSetDiagram hS).hookLength (r, 0) := by
  constructor
  · intro hmem
    have hr : r < numericalSetGenus S := by
      rw [← colLen_zero_numericalSetDiagram hS]
      exact YoungDiagram.lt_colLen_zero_of_mem hmem
    have hj_row : j < (numericalSetDiagram hS).rowLen r :=
      YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hj : j < (smallElementsFinset hS).card := by
      rw [← rowLen_zero_numericalSetDiagram hS]
      exact lt_of_lt_of_le hj_row ((numericalSetDiagram hS).rowLen_anti 0 r (Nat.zero_le r))
    refine ⟨hj, hr, ?_⟩
    rw [rowLen_numericalSetDiagram_eq_card_filter hS hr] at hj_row
    exact (lt_card_filter_lt_orderEmbOfFin_iff rfl ⟨j, hj⟩ _).mp hj_row
  · rintro ⟨hj, hr, hslt⟩
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_numericalSetDiagram_eq_card_filter hS hr]
    exact (lt_card_filter_lt_orderEmbOfFin_iff rfl ⟨j, hj⟩ _).mpr hslt

/-- Column-complement identity for `Y_S`: for `j < #(smallElementsFinset hS)`,
`colLen 0 + j - colLen j = s_j`, where `s_j` is the `j`-th element of `S` below `F(S)`. -/
theorem colLen_zero_add_sub_colLen_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S)
    (j : Fin (smallElementsFinset hS).card) :
    (numericalSetDiagram hS).colLen 0 + j.1 - (numericalSetDiagram hS).colLen j.1 =
      (sortedSmallElements hS j : ℕ) := by
  have hproper : S ≠ Set.univ := by
    rintro rfl
    have hj := j.2
    simp at hj
  have hcardB : (numericalSetGapsFinset hS).card = numericalSetGenus S :=
    card_numericalSetGapsFinset hS
  have hsj_mem : ((smallElementsFinset hS).orderEmbOfFin rfl j) ∈ smallElementsFinset hS :=
    (smallElementsFinset hS).orderEmbOfFin_mem rfl j
  rcases (mem_smallElementsFinset_iff hS).mp hsj_mem with ⟨hsj_lt_F, hsj_S⟩
  have hpart := card_gaps_lt_add_card_small_lt hS hproper
    (Nat.le_succ_of_le (Nat.le_of_lt hsj_lt_F))
  rw [card_filter_lt_orderEmbOfFin rfl j] at hpart
  set k : ℕ := ((numericalSetGapsFinset hS).filter
    (· < (smallElementsFinset hS).orderEmbOfFin rfl j)).card
  have hk_add : k + j.1 = (smallElementsFinset hS).orderEmbOfFin rfl j := hpart
  have hF_in_B : (numericalSetFrobenius S).toNat ∈ numericalSetGapsFinset hS :=
    (mem_numericalSetGapsFinset_iff hS).mpr (numericalSetFrobenius_toNat_notMem hS hproper)
  have hk_lt_G : k < numericalSetGenus S := by
    rw [← hcardB]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro hEq
    have hmem : (numericalSetFrobenius S).toNat ∈
        (numericalSetGapsFinset hS).filter
          (· < (smallElementsFinset hS).orderEmbOfFin rfl j) := by
      rwa [hEq]
    rw [Finset.mem_filter] at hmem
    omega
  have hiff_col : ∀ r : ℕ, r < (numericalSetDiagram hS).colLen j.1 ↔
      r < numericalSetGenus S - k := by
    intro r
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_numericalSetDiagram_iff hS]
    constructor
    · rintro ⟨hj', hr, hslt⟩
      have hjeq : (⟨j.1, hj'⟩ : Fin (smallElementsFinset hS).card) = j := Fin.ext rfl
      rw [hjeq, coe_sortedSmallElements_apply,
        hookLength_firstCol_topDown_numericalSetDiagram hS ⟨r, hr⟩, coe_sortedGaps_apply] at hslt
      have hnot_lt : ¬ (numericalSetGapsFinset hS).orderEmbOfFin hcardB (Fin.rev ⟨r, hr⟩) <
          (smallElementsFinset hS).orderEmbOfFin rfl j := not_lt.mpr hslt.le
      rw [← lt_card_filter_lt_orderEmbOfFin_iff hcardB] at hnot_lt
      have hrev_val : (Fin.rev (⟨r, hr⟩ : Fin (numericalSetGenus S)) : ℕ) =
          numericalSetGenus S - 1 - r := by
        simp
        omega
      rw [hrev_val] at hnot_lt
      omega
    · intro hr_lt
      have hr : r < numericalSetGenus S := by omega
      refine ⟨j.2, hr, ?_⟩
      rw [coe_sortedSmallElements_apply,
        hookLength_firstCol_topDown_numericalSetDiagram hS ⟨r, hr⟩, coe_sortedGaps_apply]
      have hrev_ge : k ≤ (Fin.rev (⟨r, hr⟩ : Fin (numericalSetGenus S)) : ℕ) := by
        simp
        omega
      have hnot_lt : ¬ (Fin.rev (⟨r, hr⟩ : Fin (numericalSetGenus S)) : ℕ) < k :=
        not_lt.mpr hrev_ge
      rw [lt_card_filter_lt_orderEmbOfFin_iff hcardB] at hnot_lt
      have hne_val : (smallElementsFinset hS).orderEmbOfFin rfl j ≠
          (numericalSetGapsFinset hS).orderEmbOfFin hcardB (Fin.rev ⟨r, hr⟩) := by
        intro hEq
        have hinB := hEq ▸ (numericalSetGapsFinset hS).orderEmbOfFin_mem hcardB (Fin.rev ⟨r, hr⟩)
        exact ((mem_numericalSetGapsFinset_iff hS).mp hinB) hsj_S
      exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne_val
  have hcol : (numericalSetDiagram hS).colLen j.1 = numericalSetGenus S - k := by
    apply le_antisymm
    · by_contra! hgt
      exact (lt_irrefl _) ((hiff_col _).mp hgt)
    · by_contra! hgt
      exact (lt_irrefl _) ((hiff_col _).mpr hgt)
  rw [colLen_zero_numericalSetDiagram hS, hcol, coe_sortedSmallElements_apply]
  omega

/-- Cell-hook formula for `Y_S`: for every column `j < #(smallElementsFinset hS)` and cell
`(r, j) ∈ Y_S`, its hook length equals `h(r, 0) - s_j`. -/
theorem hookLength_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S) (r : ℕ)
    (j : Fin (smallElementsFinset hS).card) (hc : (r, j.1) ∈ numericalSetDiagram hS) :
    (numericalSetDiagram hS).hookLength (r, j.1) =
      (numericalSetDiagram hS).hookLength (r, 0) - (sortedSmallElements hS j : ℕ) := by
  have hsub := YoungDiagram.firstColHook_sub_hookLength_eq hc
  have hle := YoungDiagram.hookLength_le_firstColHook hc
  rw [YoungDiagram.firstColHook_apply] at hsub hle
  rw [colLen_zero_add_sub_colLen_numericalSetDiagram hS j] at hsub
  omega

/-- For each column `0 ≤ j < #(smallElementsFinset hS)`, the hook length of the top cell `(0, j)`
of `Y_S` equals `F(S) - s_j`. -/
theorem hookLength_topRow_numericalSetDiagram {S : Set ℕ} (hS : IsNumericalSet S)
    (j : Fin (smallElementsFinset hS).card) :
    (numericalSetDiagram hS).hookLength (0, j.1) =
      (numericalSetFrobenius S).toNat - (sortedSmallElements hS j : ℕ) := by
  have hj0 : j.1 < (numericalSetDiagram hS).rowLen 0 := by
    rw [rowLen_zero_numericalSetDiagram hS]
    exact j.2
  have hc : (0, j.1) ∈ numericalSetDiagram hS := YoungDiagram.mem_iff_lt_rowLen.mpr hj0
  have hproper : S ≠ Set.univ := by
    rintro rfl
    have hj := j.2
    simp at hj
  have hGpos : 0 < numericalSetGenus S :=
    Nat.pos_of_ne_zero ((numericalSetGenus_eq_zero_iff hS).not.mpr hproper)
  have hcardB : (numericalSetGapsFinset hS).card = numericalSetGenus S :=
    card_numericalSetGapsFinset hS
  have hneB : (numericalSetGapsFinset hS).Nonempty := Finset.card_pos.mp (hcardB.symm ▸ hGpos)
  have h00 : (numericalSetDiagram hS).hookLength (0, 0) = (numericalSetFrobenius S).toNat := by
    rw [hookLength_firstCol_topDown_numericalSetDiagram hS ⟨0, hGpos⟩, coe_sortedGaps_apply,
      numericalSetFrobenius_eq_max' hS hneB, Int.toNat_natCast,
      ← orderEmbOfFin_last_eq_max' (numericalSetGapsFinset hS) hcardB hneB hGpos]
    exact orderEmbOfFin_apply_congr rfl hcardB hcardB _ _ (by simp)
  rw [hookLength_numericalSetDiagram hS 0 j hc, h00]

/-- A numerical set `S` is a numerical semigroup if and only if every hook length of `Y_S` appears
in the first column of `Y_S` (i.e. belongs to `(numericalSetDiagram hS).betaSet`). -/
theorem exists_isNumericalSemigroup_iff_hookLength_mem_betaSet {S : Set ℕ}
    (hS : IsNumericalSet S) :
    (∃ S' : AddSubmonoid ℕ, (S' : Set ℕ) = S ∧ S'.IsNumericalSemigroup) ↔
      ∀ c ∈ numericalSetDiagram hS,
        (numericalSetDiagram hS).hookLength c ∈ (numericalSetDiagram hS).betaSet := by
  rw [exists_addSubmonoid_isNumericalSemigroup_iff hS]
  constructor
  · rintro hadd ⟨r, j⟩ hc
    rcases (mem_numericalSetDiagram_iff hS).mp hc with ⟨hj, hr, hslt⟩
    rw [hookLength_numericalSetDiagram hS r ⟨j, hj⟩ hc, betaSet_numericalSetDiagram hS,
      mem_numericalSetGapsFinset_iff hS]
    intro hdiff_mem
    have hsj_mem : (sortedSmallElements hS ⟨j, hj⟩ : ℕ) ∈ S :=
      ((mem_smallElementsFinset_iff hS).mp (sortedSmallElements hS ⟨j, hj⟩).2).2
    have hsum_mem : ((numericalSetDiagram hS).hookLength (r, 0) -
        (sortedSmallElements hS ⟨j, hj⟩ : ℕ)) + (sortedSmallElements hS ⟨j, hj⟩ : ℕ) ∈ S :=
      hadd _ hdiff_mem _ hsj_mem
    rw [Nat.sub_add_cancel hslt.le] at hsum_mem
    have hr0_gap : (numericalSetDiagram hS).hookLength (r, 0) ∉ S := by
      rw [← mem_numericalSetGapsFinset_iff hS, ← betaSet_numericalSetDiagram hS,
        ← YoungDiagram.firstColHook_apply]
      exact YoungDiagram.firstColHook_mem_betaSet
        ((colLen_zero_numericalSetDiagram hS).symm ▸ hr)
    exact hr0_gap hsum_mem
  · intro hhooks a ha b hb
    by_contra hab_not
    have hab_gap : a + b ∈ numericalSetGapsFinset hS :=
      (mem_numericalSetGapsFinset_iff hS).mpr hab_not
    have hneB : (numericalSetGapsFinset hS).Nonempty := ⟨a + b, hab_gap⟩
    have hab_le_F : a + b ≤ (numericalSetFrobenius S).toNat := by
      rw [numericalSetFrobenius_eq_max' hS hneB, Int.toNat_natCast]
      exact (numericalSetGapsFinset hS).le_max' (a + b) hab_gap
    have hb_pos : 0 < b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact (hab_not (by simpa using ha)).elim
      · exact Nat.pos_of_ne_zero hb0
    have ha_small : a ∈ smallElementsFinset hS :=
      (mem_smallElementsFinset_iff hS).mpr ⟨by omega, ha⟩
    let j : Fin (smallElementsFinset hS).card := (sortedSmallElements hS).symm ⟨a, ha_small⟩
    have hsj : (sortedSmallElements hS j : ℕ) = a :=
      congr_arg Subtype.val ((sortedSmallElements hS).apply_symm_apply ⟨a, ha_small⟩)
    have hab_beta : a + b ∈ (numericalSetDiagram hS).betaSet := by
      rwa [betaSet_numericalSetDiagram hS]
    rcases YoungDiagram.mem_betaSet_iff.mp hab_beta with ⟨r, hr_col, hr_hook⟩
    rw [YoungDiagram.firstColHook_apply] at hr_hook
    have hr_lt : r < numericalSetGenus S := (colLen_zero_numericalSetDiagram hS) ▸ hr_col
    have hc : (r, j.1) ∈ numericalSetDiagram hS := by
      rw [mem_numericalSetDiagram_iff hS]
      refine ⟨j.2, hr_lt, ?_⟩
      have hjeq : (⟨j.1, j.2⟩ : Fin (smallElementsFinset hS).card) = j := rfl
      rw [hjeq, hsj, hr_hook]
      omega
    have hcell_beta := hhooks (r, j.1) hc
    rw [hookLength_numericalSetDiagram hS r j hc, hr_hook, hsj,
      show a + b - a = b by omega, betaSet_numericalSetDiagram hS,
      mem_numericalSetGapsFinset_iff hS] at hcell_beta
    exact hcell_beta hb

private lemma gapsFinset_exampleSemigroup390 :
    numericalSetGapsFinset isNumericalSet_exampleSemigroup390 =
      ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) := by
  ext n
  rw [mem_numericalSetGapsFinset_iff, SetLike.mem_coe, ← AddSubmonoid.mem_numericalGaps,
    numericalGaps_exampleSemigroup390]
  simp

private lemma smallElementsFinset_exampleSemigroup390 :
    smallElementsFinset isNumericalSet_exampleSemigroup390 =
      ({0, 3, 6, 8, 9, 11, 12} : Finset ℕ) := by
  rw [smallElementsFinset_def, gapsFinset_exampleSemigroup390,
    numericalSetFrobenius_coe isNumericalSemigroup_exampleSemigroup390,
    numericalFrobenius_exampleSemigroup390]
  decide

private lemma orderEmbOfFin_gaps_exampleSemigroup390 (i : Fin 7) :
    (numericalSetGapsFinset isNumericalSet_exampleSemigroup390).orderEmbOfFin
      (by rw [gapsFinset_exampleSemigroup390]; decide) i =
      ![1, 2, 4, 5, 7, 10, 13] i := by
  have hfun : ⇑((numericalSetGapsFinset isNumericalSet_exampleSemigroup390).orderEmbOfFin
      (by rw [gapsFinset_exampleSemigroup390]; decide)) = ![1, 2, 4, 5, 7, 10, 13] := by
    symm
    refine Finset.orderEmbOfFin_unique
      (by rw [gapsFinset_exampleSemigroup390]; decide)
      (fun k ↦ ?_) (fun a b hab ↦ ?_)
    · rw [gapsFinset_exampleSemigroup390]; fin_cases k <;> decide
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact congr_fun hfun i

private lemma orderEmbOfFin_small_exampleSemigroup390 (j : Fin 7) :
    (smallElementsFinset isNumericalSet_exampleSemigroup390).orderEmbOfFin
      (by rw [smallElementsFinset_exampleSemigroup390]; decide) j =
      ![0, 3, 6, 8, 9, 11, 12] j := by
  have hfun : ⇑((smallElementsFinset isNumericalSet_exampleSemigroup390).orderEmbOfFin
      (by rw [smallElementsFinset_exampleSemigroup390]; decide)) = ![0, 3, 6, 8, 9, 11, 12] := by
    symm
    refine Finset.orderEmbOfFin_unique
      (by rw [smallElementsFinset_exampleSemigroup390]; decide)
      (fun k ↦ ?_) (fun a b hab ↦ ?_)
    · rw [smallElementsFinset_exampleSemigroup390]; fin_cases k <;> decide
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact congr_fun hfun j

private lemma hookLength_firstCol_exampleSemigroup390 (r : Fin 7) :
    (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (r.1, 0) =
      ![1, 2, 4, 5, 7, 10, 13] r.rev := by
  have hG : numericalSetGenus (exampleSemigroup390 : Set ℕ) = 7 := by
    rw [numericalSetGenus_coe, numericalGenus_exampleSemigroup390]
  let r' : Fin (numericalSetGenus (exampleSemigroup390 : Set ℕ)) := ⟨r.1, r.2.trans_eq hG.symm⟩
  have h1 := hookLength_firstCol_topDown_numericalSetDiagram
    isNumericalSet_exampleSemigroup390 r'
  dsimp only [r'] at h1
  rw [h1, coe_sortedGaps_apply, ← orderEmbOfFin_gaps_exampleSemigroup390 r.rev]
  exact orderEmbOfFin_apply_congr rfl _ _ _ _ (by simp [hG])

/-- From top to bottom, the first-column hook lengths of `Y_S` for `S = ⟨3, 8⟩` are
`[13, 10, 7, 5, 4, 2, 1]`. -/
theorem firstColHooks_exampleSemigroup390 :
    List.ofFn (fun r : Fin 7 ↦
      (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (r.1, 0)) =
      [13, 10, 7, 5, 4, 2, 1] := by
  simp [List.ofFn_succ, hookLength_firstCol_exampleSemigroup390]

/-- From left to right, the top-row hook lengths of `Y_S` for `S = ⟨3, 8⟩` are
`[13, 10, 7, 5, 4, 2, 1]`. -/
theorem topRowHooks_exampleSemigroup390 :
    List.ofFn (fun j : Fin 7 ↦
      (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (0, j.1)) =
      [13, 10, 7, 5, 4, 2, 1] := by
  have hcard : (smallElementsFinset isNumericalSet_exampleSemigroup390).card = 7 := by
    rw [smallElementsFinset_exampleSemigroup390]; decide
  have hF : (numericalSetFrobenius (exampleSemigroup390 : Set ℕ)).toNat = 13 := by
    rw [numericalSetFrobenius_coe isNumericalSemigroup_exampleSemigroup390,
      numericalFrobenius_exampleSemigroup390]; rfl
  have hhook : ∀ j : Fin 7,
      (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (0, j.1) =
        13 - ![0, 3, 6, 8, 9, 11, 12] j := by
    intro j
    let j' : Fin (smallElementsFinset isNumericalSet_exampleSemigroup390).card :=
      ⟨j.1, j.2.trans_eq hcard.symm⟩
    have h1 := hookLength_topRow_numericalSetDiagram isNumericalSet_exampleSemigroup390 j'
    dsimp only [j'] at h1
    rw [h1, hF, coe_sortedSmallElements_apply, ← orderEmbOfFin_small_exampleSemigroup390 j]
    exact congr_arg (13 - ·) (orderEmbOfFin_apply_congr rfl _ _ _ _ rfl)
  simp [List.ofFn_succ, hhook]

/-- For `S = {0, 3, 6, 8, 9, 11, 12, 14, →}`, the row lengths of `Y_S` form the partition
`λ_S = (7, 5, 3, 2, 2, 1, 1)`. -/
theorem rowLens_numericalSetDiagram_exampleSemigroup390 :
    (numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLens = [7, 5, 3, 2, 2, 1, 1] := by
  have hcol0 : (numericalSetDiagram isNumericalSet_exampleSemigroup390).colLen 0 = 7 := by
    rw [colLen_zero_numericalSetDiagram, numericalSetGenus_coe, numericalGenus_exampleSemigroup390]
  have hlen : (numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLens.length = 7 := by
    have hcard := congr_arg Multiset.card
      (YoungDiagram.coe_rowLens (numericalSetDiagram isNumericalSet_exampleSemigroup390))
    rw [Multiset.coe_card, Multiset.card_map, Finset.card_val, Finset.card_range, hcol0] at hcard
    exact hcard
  refine List.ext_getElem (by rw [hlen]; rfl) fun i hi1 hi2 ↦ ?_
  have hi7 : i < 7 := hi1.trans_eq hlen
  have hgetD : (numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLens[i] =
      (numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLen i := by
    have hg := YoungDiagram.getD_rowLens (numericalSetDiagram isNumericalSet_exampleSemigroup390) i
    rwa [List.getD_eq_getElem _ _ hi1] at hg
  rw [hgetD, YoungDiagram.rowLen_eq_firstColHook_sub (hi7.trans_eq hcol0.symm),
    YoungDiagram.firstColHook_apply, hcol0]
  have hfi := hookLength_firstCol_exampleSemigroup390 ⟨i, hi7⟩
  dsimp only at hfi
  rw [hfi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma rowLen_diagram_exampleSemigroup390_nat (r : ℕ) :
    (numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLen r =
      [7, 5, 3, 2, 2, 1, 1].getD r 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_numericalSetDiagram_exampleSemigroup390]

private lemma hookLength_cell_exampleSemigroup390 {r j : ℕ} (hr : r < 7) (hj : j < 7)
    (hc : (r, j) ∈ numericalSetDiagram isNumericalSet_exampleSemigroup390) :
    (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (r, j) =
      [13, 10, 7, 5, 4, 2, 1].getD r 0 - [0, 3, 6, 8, 9, 11, 12].getD j 0 := by
  have hcard : (smallElementsFinset isNumericalSet_exampleSemigroup390).card = 7 := by
    rw [smallElementsFinset_exampleSemigroup390]; decide
  let j' : Fin (smallElementsFinset isNumericalSet_exampleSemigroup390).card :=
    ⟨j, hj.trans_eq hcard.symm⟩
  have h1 := hookLength_numericalSetDiagram isNumericalSet_exampleSemigroup390 r j' hc
  have hr0 := hookLength_firstCol_exampleSemigroup390 ⟨r, hr⟩
  have hrev : ![1, 2, 4, 5, 7, 10, 13] (⟨r, hr⟩ : Fin 7).rev =
      [13, 10, 7, 5, 4, 2, 1].getD r 0 := by
    interval_cases r <;> rfl
  have hsj : (sortedSmallElements isNumericalSet_exampleSemigroup390 j' : ℕ) =
      [0, 3, 6, 8, 9, 11, 12].getD j 0 := by
    have hsj_vec : (sortedSmallElements isNumericalSet_exampleSemigroup390 j' : ℕ) =
        ![0, 3, 6, 8, 9, 11, 12] ⟨j, hj⟩ := by
      rw [coe_sortedSmallElements_apply, ← orderEmbOfFin_small_exampleSemigroup390 ⟨j, hj⟩]
      exact orderEmbOfFin_apply_congr rfl _ _ _ _ rfl
    have hget : ∀ k : Fin 7, ![0, 3, 6, 8, 9, 11, 12] k = [0, 3, 6, 8, 9, 11, 12].getD k.1 0 := by
      intro k; fin_cases k <;> rfl
    exact hsj_vec.trans (hget ⟨j, hj⟩)
  change (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (r, j'.1) = _
  rw [h1, hr0, hrev, hsj]

/-- Full row-by-row hook lengths of `Y_S` for `S = ⟨3, 8⟩`:
`[[13, 10, 7, 5, 4, 2, 1], [10, 7, 4, 2, 1], [7, 4, 1], [5, 2], [4, 1], [2], [1]]`. -/
theorem hookLengths_diagram_exampleSemigroup390 :
    let Y := numericalSetDiagram isNumericalSet_exampleSemigroup390
    (List.range 7).map (fun r ↦ (List.range (Y.rowLen r)).map (fun j ↦ Y.hookLength (r, j))) =
      [[13, 10, 7, 5, 4, 2, 1], [10, 7, 4, 2, 1], [7, 4, 1], [5, 2], [4, 1], [2], [1]] := by
  dsimp only
  have hle7 : ∀ r ∈ List.range 7, [7, 5, 3, 2, 2, 1, 1].getD r 0 ≤ 7 := by decide
  have hrow : ∀ r ∈ List.range 7,
      (List.range ((numericalSetDiagram isNumericalSet_exampleSemigroup390).rowLen r)).map
          (fun j ↦ (numericalSetDiagram isNumericalSet_exampleSemigroup390).hookLength (r, j)) =
        (List.range ([7, 5, 3, 2, 2, 1, 1].getD r 0)).map
          (fun j ↦ [13, 10, 7, 5, 4, 2, 1].getD r 0 - [0, 3, 6, 8, 9, 11, 12].getD j 0) := by
    intro r hr_mem
    have hr : r < 7 := List.mem_range.mp hr_mem
    rw [rowLen_diagram_exampleSemigroup390_nat]
    refine List.map_congr_left fun j hj_mem ↦ ?_
    have hj : j < [7, 5, 3, 2, 2, 1, 1].getD r 0 := List.mem_range.mp hj_mem
    exact hookLength_cell_exampleSemigroup390 hr (lt_of_lt_of_le hj (hle7 r hr_mem))
      (YoungDiagram.mem_iff_lt_rowLen.mpr ((rowLen_diagram_exampleSemigroup390_nat r).symm ▸ hj))
  rw [List.map_congr_left hrow]
  decide

end KeithNathYoungDiagram

end Papers.arxiv_2601_10227

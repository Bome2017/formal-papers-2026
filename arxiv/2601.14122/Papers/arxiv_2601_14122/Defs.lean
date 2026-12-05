module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul,
   "$Q_p$-weighted zero-sum constants", arXiv:2601.14122, https://arxiv.org/abs/2601.14122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PrimePowerWeights
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# Definitions, Bounds, and Prime Quadratic-Residue Pillars

This module formalizes Section 1 of Krishnendu Paul and Shameek Paul,
*"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`), together with sequence-permutation,
sublist-extraction, zero-splitting, and external prime quadratic-residue zero-sum constants proved
from first principles under standard Lean axioms.

## Main declarations

- **Weight sets and quadratic cosets in `ZMod n` / `ZMod p`**:
  `zeroSet`, `oneSet`, `quadResidues`, `quadNonResidues`, `SameQuadCoset`, coset multiplication
  laws, pigeonhole coset lemmas on `3`, `5`, and `7` nonzero elements, and small-prime evaluations
  `quadResidues_three`, `quadResidues_five`, and `quadNonResidues_five`.
- **Reusable sublist, permutation, and zero-splitting helpers**:
  `sublistOfIndices`, `exists_equiv_fin_of_perm`, and `exists_perm_append_replicate_zero`.
- **Nonempty weighted and doubly-weighted zero-sum sequences**:
  `IsWeightedZeroSumSeq`, `IsDoublyWeightedZeroSumSeq`, monotonicity, concatenation, permutation
  invariance, `HasDoublyWeightedConsecSubseq`, `HasDoublyWeightedSubseq`,
  `HasDoublyWeightedSubseqLen`, and `HasWeightedSubseqLen`.
- **Sequence translation and mode reduction**:
  `translateSeq`, translation invariance of `(A, 1)`-weighted zero-sum sequences and subsequences,
  and `exists_translateSeq_zero_mode`.
- **Doubly-weighted and single-weighted zero-sum constants**:
  `constC`, `constD`, `constE`, `singleC`, `singleD`, `singleE`, bridges to
  `Module.weightedConsecZeroSum` and `Module.weightedDavenport`, general upper bounds
  `constC_le_sq` and `constE_le_two_mul_sub_one`, and threshold/monotonicity characterizations.
- **Cited zero-sum pillars proved under standard Lean axioms**:
  `constE_oneSet_oneSet`, `constC_three_oneSet_oneSet`, `singleD_quadResidues`,
  `singleC_quadResidues`, and `singleE_quadResidues`.

## Source correspondence

Corresponds to `Q_p_weighted.tex`, Section 1:
- Lines 52–57: weight sets `\mathbf{0}`, `\mathbf{1}`, `Q_p`, `N_p`, weighted and `(A, B)`-weighted
  zero-sum sequences, and sequence translation `S + x`.
-  (Observation 1.1) &  (Remark 1.2): translation invariance for
  `(A, \mathbf{1})`-weighted zero-sum sequences and translation so `0` has maximum multiplicity.
- Lines 70–85 (Definition 1.3 & `\eqref{ubzn}`): constants `C_{A,B}(n)`, `D_{A,B}(n)`,
  `E_{A,B}(n)`, `C_A(n)`, `D_A(n)`, `E_A(n)`, and upper bounds `C_{A,B}(n) \le n^2` and
  `D_{A,B}(n) \le E_{A,B}(n) \le 2n - 1`.
- Cited foundational constants from `\cite{AMP}`, `\cite{AR}`, `\cite{SKS1}`, and `\cite{KS}`:
  `D_{Q_p} = 3`, `C_{Q_p} = 3`, `E_{Q_p} = p + 2`, `E_{\mathbf{1},\mathbf{1}}(n) = 2n - 1`, and
  `C_{\mathbf{1},\mathbf{1}}(3) = 9`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_14122

/-! ### 1. Weight Sets and Quadratic Cosets in `ZMod n` and `ZMod p` -/

/-- The singleton zero weight set `\mathbf{0} = {0}` in `ZMod n`. -/
def zeroSet (n : ℕ) : Set (ZMod n) := {(0 : ZMod n)}

/-- The singleton unit weight set `\mathbf{1} = {1}` in `ZMod n`. -/
def oneSet (n : ℕ) : Set (ZMod n) := {(1 : ZMod n)}

/-- The set `Q_p = {x^2 : x ∈ U(p)}` of quadratic residues among units of `ZMod p`. -/
def quadResidues (p : ℕ) : Set (ZMod p) := ZMod.unitPowSet p 2

/-- The set `N_p = U(p) \ Q_p` of quadratic non-residues among units of `ZMod p`. -/
def quadNonResidues (p : ℕ) : Set (ZMod p) := {x : ZMod p | IsUnit x} \ quadResidues p

/-- Two elements `x, y : ZMod p` lie in the **same `Q_p`-coset** of `U(p)` if both belong to
`quadResidues p` or both belong to `quadNonResidues p`. -/
def SameQuadCoset {p : ℕ} (x y : ZMod p) : Prop :=
  (x ∈ quadResidues p ∧ y ∈ quadResidues p) ∨ (x ∈ quadNonResidues p ∧ y ∈ quadNonResidues p)

theorem zeroSet_def (n : ℕ) : zeroSet n = {(0 : ZMod n)} := rfl
theorem oneSet_def (n : ℕ) : oneSet n = {(1 : ZMod n)} := rfl
theorem quadResidues_def (p : ℕ) : quadResidues p = ZMod.unitPowSet p 2 := rfl
theorem quadNonResidues_def (p : ℕ) :
    quadNonResidues p = {x : ZMod p | IsUnit x} \ quadResidues p := rfl
theorem sameQuadCoset_def {p : ℕ} (x y : ZMod p) :
    SameQuadCoset x y = ((x ∈ quadResidues p ∧ y ∈ quadResidues p) ∨
      (x ∈ quadNonResidues p ∧ y ∈ quadNonResidues p)) := rfl

@[simp, grind =]
theorem mem_zeroSet_iff {n : ℕ} {x : ZMod n} : x ∈ zeroSet n ↔ x = 0 := Iff.rfl
@[simp, grind =]
theorem mem_oneSet_iff {n : ℕ} {x : ZMod n} : x ∈ oneSet n ↔ x = 1 := Iff.rfl
@[simp, grind =]
theorem mem_quadResidues_iff {p : ℕ} {x : ZMod p} :
    x ∈ quadResidues p ↔ ∃ u : (ZMod p)ˣ, (u : ZMod p) ^ 2 = x := Iff.rfl
@[simp, grind =]
theorem mem_quadNonResidues_iff {p : ℕ} {x : ZMod p} :
    x ∈ quadNonResidues p ↔ IsUnit x ∧ x ∉ quadResidues p := Iff.rfl
@[grind =]
theorem sameQuadCoset_iff {p : ℕ} {x y : ZMod p} :
    SameQuadCoset x y ↔ (x ∈ quadResidues p ∧ y ∈ quadResidues p) ∨
      (x ∈ quadNonResidues p ∧ y ∈ quadNonResidues p) := Iff.rfl

theorem zeroSet_nonempty (n : ℕ) : (zeroSet n).Nonempty := ⟨0, rfl⟩
theorem oneSet_nonempty (n : ℕ) : (oneSet n).Nonempty := ⟨1, rfl⟩

theorem one_mem_zeroSet_iff {n : ℕ} [Nontrivial (ZMod n)] :
    (1 : ZMod n) ∈ zeroSet n ↔ False := by simp
theorem zero_notMem_oneSet {n : ℕ} [Nontrivial (ZMod n)] :
    (0 : ZMod n) ∉ oneSet n := zero_ne_one
theorem one_mem_quadResidues (p : ℕ) : (1 : ZMod p) ∈ quadResidues p :=
  ZMod.one_mem_unitPowSet p 2

theorem quadResidues_nonempty (p : ℕ) : (quadResidues p).Nonempty := ⟨1, one_mem_quadResidues p⟩
theorem oneSet_subset_quadResidues (p : ℕ) : oneSet p ⊆ quadResidues p :=
  fun _ h ↦ h ▸ one_mem_quadResidues p
theorem quadResidues_subset_isUnit (p : ℕ) : quadResidues p ⊆ {x : ZMod p | IsUnit x} :=
  ZMod.unitPowSet_subset_isUnit p 2
theorem quadNonResidues_subset_isUnit (p : ℕ) : quadNonResidues p ⊆ {x : ZMod p | IsUnit x} :=
  Set.sdiff_subset

theorem zero_notMem_quadResidues {p : ℕ} [Nontrivial (ZMod p)] :
    (0 : ZMod p) ∉ quadResidues p := ZMod.zero_notMem_unitPowSet
theorem zero_notMem_quadNonResidues {p : ℕ} [Nontrivial (ZMod p)] :
    (0 : ZMod p) ∉ quadNonResidues p := fun h ↦ not_isUnit_zero h.1

theorem ne_zero_of_mem_quadResidues {p : ℕ} [Nontrivial (ZMod p)] {x : ZMod p}
    (hx : x ∈ quadResidues p) : x ≠ 0 := fun h ↦ zero_notMem_quadResidues (h ▸ hx)
theorem ne_zero_of_mem_quadNonResidues {p : ℕ} [Nontrivial (ZMod p)] {x : ZMod p}
    (hx : x ∈ quadNonResidues p) : x ≠ 0 := fun h ↦ zero_notMem_quadNonResidues (h ▸ hx)

theorem mul_mem_quadResidues {p : ℕ} {a b : ZMod p} (ha : a ∈ quadResidues p)
    (hb : b ∈ quadResidues p) : a * b ∈ quadResidues p := ZMod.mul_mem_unitPowSet ha hb

theorem inv_mem_quadResidues {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ∈ quadResidues p) :
    a⁻¹ ∈ quadResidues p := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ha with ⟨u, rfl⟩; exact ⟨u⁻¹, by rw [Units.val_inv_eq_inv_val, inv_pow]⟩

theorem sq_mem_quadResidues_of_ne_zero {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) :
    x ^ 2 ∈ quadResidues p := by
  have : Fact p.Prime := ⟨hp⟩; exact ⟨Units.mk0 x hx, by simp⟩

theorem mem_quadResidues_iff_isSquare {p : ℕ} (hp : p.Prime) {x : ZMod p} :
    x ∈ quadResidues p ↔ x ≠ 0 ∧ IsSquare x := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨hu ▸ pow_ne_zero 2 u.ne_zero, ⟨u, by rw [← hu]; ring⟩⟩, ?_⟩
  rintro ⟨hx, y, rfl⟩; exact ⟨Units.mk0 y fun h ↦ hx (by simp [h]), by simp [sq]⟩

theorem mem_quadNonResidues_iff_of_prime {p : ℕ} (hp : p.Prime) {x : ZMod p} :
    x ∈ quadNonResidues p ↔ x ≠ 0 ∧ x ∉ quadResidues p := by
  have : Fact p.Prime := ⟨hp⟩; simp [quadNonResidues, isUnit_iff_ne_zero]

theorem disjoint_quadResidues_quadNonResidues (p : ℕ) :
    Disjoint (quadResidues p) (quadNonResidues p) := disjoint_sdiff_self_right

theorem union_quadResidues_quadNonResidues {p : ℕ} (hp : p.Prime) :
    quadResidues p ∪ quadNonResidues p = {x : ZMod p | x ≠ 0} := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  ext x
  simp only [Set.mem_union, mem_quadNonResidues_iff, Set.mem_ofPred_eq, isUnit_iff_ne_zero]
  exact ⟨fun h ↦ h.elim ne_zero_of_mem_quadResidues And.left,
    fun hx ↦ if hq : x ∈ quadResidues p then Or.inl hq else Or.inr ⟨hx, hq⟩⟩

theorem mem_quadResidues_or_quadNonResidues_of_ne_zero {p : ℕ} (hp : p.Prime) {x : ZMod p}
    (hx : x ≠ 0) : x ∈ quadResidues p ∨ x ∈ quadNonResidues p :=
  (Set.ext_iff.mp (union_quadResidues_quadNonResidues hp) x).mpr hx

theorem neg_one_mem_quadResidues_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (-1 : ZMod p) ∈ quadResidues p ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_quadResidues_iff_isSquare hp, and_iff_right (neg_ne_zero.mpr one_ne_zero),
    ZMod.exists_sq_eq_neg_one_iff]
  have := hp.eq_two_or_odd.resolve_left hp2; omega

theorem neg_mem_quadResidues_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {a : ZMod p} (ha : a ∈ quadResidues p) : -a ∈ quadResidues p :=
  by simpa using mul_mem_quadResidues ((neg_one_mem_quadResidues_iff hp (by omega)).mpr hp4) ha

theorem natCard_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (quadResidues p) = (p - 1) / 2 := ZMod.natCard_unitPowSet_two_of_prime hp hp2

theorem ncard_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (quadResidues p).ncard = (p - 1) / 2 := by
  rw [← Nat.card_coe_set_eq, natCard_quadResidues hp hp2]

theorem ncard_quadNonResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (quadNonResidues p).ncard = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hunion := Set.ncard_union_eq (disjoint_quadResidues_quadNonResidues p)
    (Set.toFinite _) (Set.toFinite _)
  have hne0 : ({x : ZMod p | x ≠ 0} : Set (ZMod p)).ncard = p - 1 := by
    have hc : ({x : ZMod p | x ≠ 0} : Set (ZMod p)) = ({0} : Set (ZMod p))ᶜ := by ext; simp
    rw [hc, Set.ncard_compl ({0} : Set (ZMod p)), Nat.card_zmod, Set.ncard_singleton]
  rw [union_quadResidues_quadNonResidues hp, hne0, ncard_quadResidues hp hp2] at hunion
  have := hp.eq_two_or_odd.resolve_left hp2
  omega

theorem natCard_quadNonResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (quadNonResidues p) = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_coe_set_eq, ncard_quadNonResidues hp hp2]

theorem quadNonResidues_nonempty {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (quadNonResidues p).Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Set.ncard_pos (Set.toFinite _), ncard_quadNonResidues hp hp2]
  have := hp.two_le; omega

theorem mul_mem_quadNonResidues_of_quadResidues {p : ℕ} (hp : p.Prime) {a x : ZMod p}
    (ha : a ∈ quadNonResidues p) (hx : x ∈ quadResidues p) : a * x ∈ quadNonResidues p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_quadNonResidues_iff_of_prime hp] at ha ⊢
  have hx0 := ne_zero_of_mem_quadResidues hx
  refine ⟨mul_ne_zero ha.1 hx0, fun hmul ↦ ha.2 ?_⟩
  have hprod := mul_mem_quadResidues hmul (inv_mem_quadResidues hp hx)
  rwa [mul_assoc, mul_inv_cancel₀ hx0, mul_one] at hprod

theorem mul_mem_quadResidues_of_quadNonResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a x : ZMod p} (ha : a ∈ quadNonResidues p) (hx : x ∈ quadNonResidues p) :
    a * x ∈ quadResidues p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_quadNonResidues_iff_of_prime hp] at ha hx
  let ua : (ZMod p)ˣ := Units.mk0 a ha.1
  let ux : (ZMod p)ˣ := Units.mk0 x hx.1
  set H : Subgroup (ZMod p)ˣ := (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hidx : H.index = 2 := ZMod.index_powMonoidHom_two_of_prime hp hp2
  have hua : ua ∉ H := fun h ↦
    ha.2 (by simpa [quadResidues, ua] using ZMod.coe_mem_unitPowSet_iff.mpr h)
  have hux : ux ∉ H := fun h ↦
    hx.2 (by simpa [quadResidues, ux] using ZMod.coe_mem_unitPowSet_iff.mpr h)
  have hmul : ua * ux ∈ H :=
    (Subgroup.mul_mem_iff_of_index_two hidx).mpr ⟨fun h ↦ (hua h).elim, fun h ↦ (hux h).elim⟩
  have hcoe : ((ua * ux : (ZMod p)ˣ) : ZMod p) ∈ ZMod.unitPowSet p 2 :=
    ZMod.coe_mem_unitPowSet_iff.mpr hmul
  simpa [quadResidues, ua, ux] using hcoe

theorem sameQuadCoset_symm {p : ℕ} {x y : ZMod p} (h : SameQuadCoset x y) : SameQuadCoset y x :=
  h.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)

theorem sameQuadCoset_comm {p : ℕ} {x y : ZMod p} : SameQuadCoset x y ↔ SameQuadCoset y x :=
  ⟨sameQuadCoset_symm, sameQuadCoset_symm⟩

theorem sameQuadCoset_of_mem_quadResidues {p : ℕ} {x y : ZMod p}
    (hx : x ∈ quadResidues p) (hy : y ∈ quadResidues p) : SameQuadCoset x y :=
  Or.inl ⟨hx, hy⟩

theorem sameQuadCoset_of_mem_quadNonResidues {p : ℕ} {x y : ZMod p}
    (hx : x ∈ quadNonResidues p) (hy : y ∈ quadNonResidues p) : SameQuadCoset x y :=
  Or.inr ⟨hx, hy⟩

/-- Pigeonhole on `Q_p` vs `N_p`: among any `2 * m + 1` nonzero elements of `ZMod p`, at least
`m + 1` belong to `quadResidues p` or at least `m + 1` belong to `quadNonResidues p`. -/
theorem exists_subset_quadCoset_of_nonzero {p k m : ℕ} (hp : p.Prime) (hk : 2 * m + 1 ≤ k)
    (f : Fin k → ZMod p) (hf : ∀ i, f i ≠ 0) :
    (∃ J : Finset (Fin k), J.card = m + 1 ∧ ∀ i ∈ J, f i ∈ quadResidues p) ∨
      (∃ J : Finset (Fin k), J.card = m + 1 ∧ ∀ i ∈ J, f i ∈ quadNonResidues p) := by
  classical
  let Qset : Finset (Fin k) := Finset.univ.filter fun i ↦ f i ∈ quadResidues p
  let Nset : Finset (Fin k) := Finset.univ.filter fun i ↦ f i ∈ quadNonResidues p
  have hunion : Qset ∪ Nset = Finset.univ := by
    ext i
    simpa [Qset, Nset] using mem_quadResidues_or_quadNonResidues_of_ne_zero hp (hf i)
  have hcard_le : k ≤ Qset.card + Nset.card := by
    have h1 := Finset.card_union_le Qset Nset
    rwa [hunion, Finset.card_fin] at h1
  by_cases hQ : m + 1 ≤ Qset.card
  · obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hQ
    exact Or.inl ⟨J, hJcard, fun i hi ↦ (Finset.mem_filter.mp (hJsub hi)).2⟩
  · have hN : m + 1 ≤ Nset.card := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hN
    exact Or.inr ⟨J, hJcard, fun i hi ↦ (Finset.mem_filter.mp (hJsub hi)).2⟩

/-- Among any three nonzero elements in `ZMod p` (`p` prime), at least two lie in the same
`Q_p`-coset. -/
theorem exists_two_sameQuadCoset_of_three {p : ℕ} (hp : p.Prime) {x₁ x₂ x₃ : ZMod p}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) :
    SameQuadCoset x₁ x₂ ∨ SameQuadCoset x₁ x₃ ∨ SameQuadCoset x₂ x₃ := by
  rcases mem_quadResidues_or_quadNonResidues_of_ne_zero hp h₁ with hq₁ | hn₁ <;>
    rcases mem_quadResidues_or_quadNonResidues_of_ne_zero hp h₂ with hq₂ | hn₂ <;>
    rcases mem_quadResidues_or_quadNonResidues_of_ne_zero hp h₃ with hq₃ | hn₃
  · exact Or.inl (Or.inl ⟨hq₁, hq₂⟩)
  · exact Or.inl (Or.inl ⟨hq₁, hq₂⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨hq₁, hq₃⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hn₂, hn₃⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hq₂, hq₃⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨hn₁, hn₃⟩))
  · exact Or.inl (Or.inr ⟨hn₁, hn₂⟩)
  · exact Or.inl (Or.inr ⟨hn₁, hn₂⟩)

/-- Among any five nonzero elements of `ZMod p`, at least three lie in a common `Q_p`-coset. -/
theorem exists_three_sameQuadCoset_of_five {p : ℕ} (hp : p.Prime) {S : List (ZMod p)}
    (hlen : 5 ≤ S.length) (hno0 : ∀ x ∈ S, x ≠ 0) :
    ∃ J : Finset (Fin S.length), J.card = 3 ∧
      ((∀ i ∈ J, S[i] ∈ quadResidues p) ∨ (∀ i ∈ J, S[i] ∈ quadNonResidues p)) := by
  rcases exists_subset_quadCoset_of_nonzero (m := 2) hp hlen (fun i ↦ S[i])
    (fun i ↦ hno0 S[i] (List.getElem_mem i.2)) with ⟨J, hJ, hQ⟩ | ⟨J, hJ, hN⟩
  · exact ⟨J, hJ, Or.inl hQ⟩
  · exact ⟨J, hJ, Or.inr hN⟩

/-- Among any seven nonzero elements of `ZMod p`, at least four lie in a common `Q_p`-coset. -/
theorem exists_four_sameQuadCoset_of_seven {p : ℕ} (hp : p.Prime) {S : List (ZMod p)}
    (hlen : 7 ≤ S.length) (hno0 : ∀ x ∈ S, x ≠ 0) :
    ∃ J : Finset (Fin S.length), J.card = 4 ∧
      ((∀ i ∈ J, S[i] ∈ quadResidues p) ∨ (∀ i ∈ J, S[i] ∈ quadNonResidues p)) := by
  rcases exists_subset_quadCoset_of_nonzero (m := 3) hp hlen (fun i ↦ S[i])
    (fun i ↦ hno0 S[i] (List.getElem_mem i.2)) with ⟨J, hJ, hQ⟩ | ⟨J, hJ, hN⟩
  · exact ⟨J, hJ, Or.inl hQ⟩
  · exact ⟨J, hJ, Or.inr hN⟩

/-- Explicit evaluation `Q_3 = {1}`. -/
theorem quadResidues_three : quadResidues 3 = oneSet 3 := by
  ext x
  simp only [quadResidues, ZMod.mem_unitPowSet_iff, mem_oneSet_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ by subst hu; revert u; decide, fun h ↦ h ▸ ⟨1, by simp⟩⟩

/-- Explicit evaluation `Q_5 = {1, -1}`. -/
theorem quadResidues_five : quadResidues 5 = {(1 : ZMod 5), -1} := by
  ext x
  simp only [quadResidues, ZMod.mem_unitPowSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ by subst hu; revert u; decide, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨1, by simp⟩
  · exact ⟨(⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ), by decide⟩

/-- Explicit evaluation `N_5 = {2, -2}`. -/
theorem quadNonResidues_five : quadNonResidues 5 = {(2 : ZMod 5), -2} := by
  ext x
  simp only [quadNonResidues, quadResidues_five, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-! ### 2. Reusable Sublist, Permutation, and Zero-Splitting Helpers -/

/-- Order-preserving sublist extraction along a `Finset` of indices `J : Finset (Fin S.length)`. -/
def sublistOfIndices {α : Type*} (S : List α) (J : Finset (Fin S.length)) : List α :=
  (J.sort (· ≤ ·)).map S.get

theorem length_sublistOfIndices {α : Type*} (S : List α) (J : Finset (Fin S.length)) :
    (sublistOfIndices S J).length = J.card := by
  simp [sublistOfIndices]

theorem getElem_sublistOfIndices {α : Type*} (S : List α) (J : Finset (Fin S.length))
    (t : Fin J.card) :
    (sublistOfIndices S J)[t.1]'(by rw [length_sublistOfIndices]; exact t.2) =
      S[(J.orderEmbOfFin rfl t).1] := by
  simp [sublistOfIndices, Finset.orderEmbOfFin_apply]

theorem sublistOfIndices_sublist {α : Type*} (S : List α) (J : Finset (Fin S.length)) :
    List.Sublist (sublistOfIndices S J) S := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let e : Fin (sublistOfIndices S J).length ↪o Fin J.card :=
    (Fin.castOrderIso (length_sublistOfIndices S J)).toOrderEmbedding
  refine ⟨e.trans (J.orderEmbOfFin rfl), fun ix ↦ ?_⟩
  simp only [List.get_eq_getElem, RelEmbedding.coe_trans, Function.comp_apply]
  exact getElem_sublistOfIndices S J (e ix)

/-- Every permutation `S₁ ~ S₂` is witnessed by an index bijection
`σ : Fin S₁.length ≃ Fin S₂.length` matching entries `S₁[i] = S₂[σ i]`. -/
theorem exists_equiv_fin_of_perm {α : Type*} {S₁ S₂ : List α} (hp : S₁.Perm S₂) :
    ∃ σ : Fin S₁.length ≃ Fin S₂.length, ∀ i : Fin S₁.length, S₁[i] = S₂[σ i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl (Fin 0), fun i ↦ i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    let e : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    exact ⟨e, fun i ↦ Fin.cases rfl (fun j ↦ by simpa [e] using hσ j) i⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    change (y :: x :: l).get i = (x :: y :: l).get (Equiv.swap 0 1 i)
    rcases i with ⟨_ | _ | k, hi⟩
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : (⟨k + 2, hi⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have h1 : (⟨k + 2, hi⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      have hsw : Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hi⟩ = ⟨k + 2, hi⟩ :=
        Equiv.swap_apply_of_ne_of_ne h0 h1
      rw [hsw]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, hσ₁⟩; rcases ih₂ with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

/-- **Zero-extraction lemma**: if `x` occurs at least `k` times in `S`, then `S` is a permutation
of `T ++ List.replicate k x` for a list `T` with `T.length + k = S.length`,
`T.count x + k = S.count x`, and `T.count y = S.count y` for all `y ≠ x`. -/
theorem exists_perm_append_replicate {α : Type*} [DecidableEq α] {S : List α} (x : α) {k : ℕ}
    (hk : k ≤ S.count x) :
    ∃ T : List α, S.Perm (T ++ List.replicate k x) ∧ T.length + k = S.length ∧
      T.count x + k = S.count x ∧ ∀ y, y ≠ x → T.count y = S.count y := by
  induction k generalizing S with
  | zero => exact ⟨S, by simp, rfl, rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    have hx_mem : x ∈ S := List.count_pos_iff.mp (by omega)
    have hperm1 : S.Perm (x :: S.erase x) :=
      (List.cons_perm_iff_perm_erase.mpr ⟨hx_mem, .rfl⟩).symm
    have hcnt1 := hperm1.count_eq x
    simp only [List.count_cons_self] at hcnt1
    obtain ⟨T, hTp, hTlen, hTcnt0, hTcnty⟩ := ih (S := S.erase x) (by omega)
    have hlen1 := hperm1.length_eq
    simp only [List.length_cons] at hlen1
    refine ⟨T, ?_, by omega, by omega, fun y hy ↦ ?_⟩
    · change S.Perm (T ++ (x :: List.replicate k x))
      exact hperm1.trans ((List.Perm.cons x hTp).trans List.perm_middle.symm)
    · have h1 := hperm1.count_eq y
      rw [List.count_cons_of_ne (Ne.symm hy)] at h1
      exact (hTcnty y hy).trans h1.symm

/-- Specialization of `exists_perm_append_replicate` to `0 : ZMod n`, modeling `T = S - (0, …, 0)`
and `S ~ T + (0, …, 0)`. -/
theorem exists_perm_append_replicate_zero {n : ℕ} {S : List (ZMod n)} {k : ℕ}
    (hk : k ≤ S.count 0) :
    ∃ T : List (ZMod n), S.Perm (T ++ List.replicate k 0) ∧ T.length + k = S.length ∧
      T.count 0 + k = S.count 0 ∧ ∀ y : ZMod n, y ≠ 0 → T.count y = S.count y :=
  exists_perm_append_replicate 0 hk

/-! ### 3. Nonempty Weighted and Doubly-Weighted Zero-Sum Sequences -/

/-- A nonempty sequence `S` in `ZMod n` is an **`A`-weighted zero-sum sequence**. -/
def IsWeightedZeroSumSeq {n : ℕ} (A : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  S ≠ [] ∧ S.IsWeightedZeroSum A

/-- A nonempty sequence `S` in `ZMod n` is an **`(A, B)`-weighted zero-sum sequence** if there
exist weights `a_i ∈ A` and `b_i ∈ B` such that `∑ a_i S_i = 0` and `∑ b_i a_i = 0`. -/
def IsDoublyWeightedZeroSumSeq {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  S ≠ [] ∧ ∃ a b : Fin S.length → ZMod n,
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ ∑ i, a i * S[i] = 0 ∧ ∑ i, b i * a i = 0

theorem isWeightedZeroSumSeq_def {n : ℕ} (A : Set (ZMod n)) (S : List (ZMod n)) :
    IsWeightedZeroSumSeq A S = (S ≠ [] ∧ S.IsWeightedZeroSum A) := rfl
@[grind =] theorem isWeightedZeroSumSeq_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsWeightedZeroSumSeq A S ↔
      S ≠ [] ∧ ∃ a : Fin S.length → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i * S[i] = 0 := by
  simp [IsWeightedZeroSumSeq, List.isWeightedZeroSum_iff, smul_eq_mul]

theorem isDoublyWeightedZeroSumSeq_def {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) :
    IsDoublyWeightedZeroSumSeq A B S =
      (S ≠ [] ∧ ∃ a b : Fin S.length → ZMod n,
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ ∑ i, a i * S[i] = 0 ∧ ∑ i, b i * a i = 0) := rfl
@[grind =] theorem isDoublyWeightedZeroSumSeq_iff {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} : IsDoublyWeightedZeroSumSeq A B S ↔
      S ≠ [] ∧ ∃ a b : Fin S.length → ZMod n,
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ ∑ i, a i * S[i] = 0 ∧ ∑ i, b i * a i = 0 := Iff.rfl

@[simp] theorem not_isWeightedZeroSumSeq_nil {n : ℕ} (A : Set (ZMod n)) :
    ¬ IsWeightedZeroSumSeq A ([] : List (ZMod n)) := fun h ↦ h.1 rfl
@[simp] theorem not_isDoublyWeightedZeroSumSeq_nil {n : ℕ} (A B : Set (ZMod n)) :
    ¬ IsDoublyWeightedZeroSumSeq A B ([] : List (ZMod n)) := fun h ↦ h.1 rfl

theorem IsDoublyWeightedZeroSumSeq.ne_nil {n : ℕ} {A B : Set (ZMod n)} {S : List (ZMod n)}
    (h : IsDoublyWeightedZeroSumSeq A B S) : S ≠ [] := h.1
theorem IsWeightedZeroSumSeq.ne_nil {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)}
    (h : IsWeightedZeroSumSeq A S) : S ≠ [] := h.1
theorem IsDoublyWeightedZeroSumSeq.isWeightedZeroSumSeq {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} (h : IsDoublyWeightedZeroSumSeq A B S) : IsWeightedZeroSumSeq A S :=
  let ⟨hne, a, _, ha, _, hsum, _⟩ := h; ⟨hne, a, ha, by simpa [smul_eq_mul] using hsum⟩
theorem IsDoublyWeightedZeroSumSeq.isWeightedZeroSum {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} (h : IsDoublyWeightedZeroSumSeq A B S) : S.IsWeightedZeroSum A :=
  h.isWeightedZeroSumSeq.2

@[simp]
theorem isDoublyWeightedZeroSumSeq_zeroSet_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsDoublyWeightedZeroSumSeq A (zeroSet n) S ↔ IsWeightedZeroSumSeq A S := by
  rw [isDoublyWeightedZeroSumSeq_iff, isWeightedZeroSumSeq_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, _, ha, _, hsum, _⟩ ↦ ⟨a, ha, hsum⟩,
    fun ⟨a, ha, hsum⟩ ↦ ⟨a, fun _ ↦ 0, ha, fun _ ↦ rfl, hsum, by simp⟩⟩

theorem isDoublyWeightedZeroSumSeq_oneSet_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsDoublyWeightedZeroSumSeq A (oneSet n) S ↔
      S ≠ [] ∧ ∃ a : Fin S.length → ZMod n,
        (∀ i, a i ∈ A) ∧ ∑ i, a i * S[i] = 0 ∧ ∑ i, a i = 0 := by
  rw [isDoublyWeightedZeroSumSeq_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨a, ha, hsum, ha0⟩ ↦
    ⟨a, fun _ ↦ 1, ha, fun _ ↦ rfl, hsum, by simpa using ha0⟩⟩
  rintro ⟨a, b, ha, hb, hsum, hba⟩
  have hb1 : ∀ i, b i = 1 := fun i ↦ hb i
  exact ⟨a, ha, hsum, by simpa [hb1] using hba⟩

theorem isDoublyWeightedZeroSumSeq_oneSet_oneSet_iff {n : ℕ} {S : List (ZMod n)} :
    IsDoublyWeightedZeroSumSeq (oneSet n) (oneSet n) S ↔
      S ≠ [] ∧ S.sum = 0 ∧ n ∣ S.length := by
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, hsum, ha0⟩
    have ha1 : ∀ i, a i = 1 := fun i ↦ ha i
    exact ⟨by simpa [ha1, Fin.sum_univ_getElem] using hsum,
      (ZMod.natCast_eq_zero_iff S.length n).mp (by simpa [ha1] using ha0)⟩
  · rintro ⟨hs, hdvd⟩
    exact ⟨fun _ ↦ 1, fun _ ↦ rfl, by simpa [Fin.sum_univ_getElem] using hs,
      by simpa using (ZMod.natCast_eq_zero_iff S.length n).mpr hdvd⟩

theorem IsWeightedZeroSumSeq.mono {n : ℕ} {A₁ A₂ : Set (ZMod n)} (hA : A₁ ⊆ A₂)
    {S : List (ZMod n)} (hS : IsWeightedZeroSumSeq A₁ S) : IsWeightedZeroSumSeq A₂ S :=
  ⟨hS.1, hS.2.mono hA⟩

theorem IsDoublyWeightedZeroSumSeq.mono_left {n : ℕ} {A₁ A₂ B : Set (ZMod n)} (hA : A₁ ⊆ A₂)
    {S : List (ZMod n)} (hS : IsDoublyWeightedZeroSumSeq A₁ B S) :
    IsDoublyWeightedZeroSumSeq A₂ B S :=
  let ⟨hne, a, b, ha, hb, h1, h2⟩ := hS; ⟨hne, a, b, fun i ↦ hA (ha i), hb, h1, h2⟩

theorem IsDoublyWeightedZeroSumSeq.mono_right {n : ℕ} {A B₁ B₂ : Set (ZMod n)} (hB : B₁ ⊆ B₂)
    {S : List (ZMod n)} (hS : IsDoublyWeightedZeroSumSeq A B₁ S) :
    IsDoublyWeightedZeroSumSeq A B₂ S :=
  let ⟨hne, a, b, ha, hb, h1, h2⟩ := hS; ⟨hne, a, b, ha, fun i ↦ hB (hb i), h1, h2⟩

/-- Every `(A, 1)`-weighted zero-sum sequence is `(A, B)`-weighted zero-sum for any nonempty `B`
by choosing constant secondary weights `b_i = b_0 ∈ B`. -/
theorem isDoublyWeightedZeroSumSeq_of_oneSet_right {n : ℕ} {A B : Set (ZMod n)}
    (hB : B.Nonempty) {S : List (ZMod n)}
    (hS : IsDoublyWeightedZeroSumSeq A (oneSet n) S) : IsDoublyWeightedZeroSumSeq A B S := by
  rcases hB with ⟨b₀, hb₀⟩
  rcases isDoublyWeightedZeroSumSeq_oneSet_iff.mp hS with ⟨hne, a, ha, hsum, ha0⟩
  exact ⟨hne, a, fun _ ↦ b₀, ha, fun _ ↦ hb₀, hsum, by rw [← Finset.mul_sum, ha0, mul_zero]⟩

/-- Concatenation of two `(A, B)`-weighted zero-sum sequences is `(A, B)`-weighted zero-sum. -/
theorem IsDoublyWeightedZeroSumSeq.append {n : ℕ} {A B : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (h₁ : IsDoublyWeightedZeroSumSeq A B S₁) (h₂ : IsDoublyWeightedZeroSumSeq A B S₂) :
    IsDoublyWeightedZeroSumSeq A B (S₁ ++ S₂) := by
  rcases h₁ with ⟨hne₁, a₁, b₁, ha₁, hb₁, hsum₁, hba₁⟩
  rcases h₂ with ⟨_, a₂, b₂, ha₂, hb₂, hsum₂, hba₂⟩
  have hlen : ∀ i : Fin (S₁ ++ S₂).length, i.1 < S₁.length + S₂.length := fun i ↦
    by simpa [List.length_append] using i.2
  let a : Fin (S₁ ++ S₂).length → ZMod n := fun i ↦
    if h : i.1 < S₁.length then a₁ ⟨i.1, h⟩ else a₂ ⟨i.1 - S₁.length, by have := hlen i; omega⟩
  let b : Fin (S₁ ++ S₂).length → ZMod n := fun i ↦
    if h : i.1 < S₁.length then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - S₁.length, by have := hlen i; omega⟩
  refine ⟨List.append_ne_nil_of_left_ne_nil hne₁ S₂, a, b,
    fun i ↦ by by_cases hi : i.1 < S₁.length <;> simp [a, hi, ha₁, ha₂],
    fun i ↦ by by_cases hi : i.1 < S₁.length <;> simp [b, hi, hb₁, hb₂], ?_, ?_⟩
  · refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun i ↦ a (i.cast List.length_append.symm) * (S₁ ++ S₂)[i.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin S₁.length, a ((Fin.castAdd S₂.length i).cast List.length_append.symm) *
        (S₁ ++ S₂)[(Fin.castAdd S₂.length i).1] = ∑ i : Fin S₁.length, a₁ i * S₁[i] :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, i.2, List.getElem_append_left]
    have hr : ∑ j : Fin S₂.length, a ((Fin.natAdd S₁.length j).cast List.length_append.symm) *
        (S₁ ++ S₂)[(Fin.natAdd S₁.length j).1] = ∑ j : Fin S₂.length, a₂ j * S₂[j] :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hn : ¬ (S₁.length + j.1 < S₁.length) := by omega
        simp [a, hn, List.getElem_append_right]
    rw [hl, hr, hsum₁, hsum₂, add_zero]
  · refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun i ↦ b (i.cast List.length_append.symm) * a (i.cast List.length_append.symm))
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin S₁.length,
        b ((Fin.castAdd S₂.length i).cast List.length_append.symm) *
          a ((Fin.castAdd S₂.length i).cast List.length_append.symm) =
        ∑ i : Fin S₁.length, b₁ i * a₁ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, b, i.2]
    have hr : ∑ j : Fin S₂.length,
        b ((Fin.natAdd S₁.length j).cast List.length_append.symm) *
          a ((Fin.natAdd S₁.length j).cast List.length_append.symm) =
        ∑ j : Fin S₂.length, b₂ j * a₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hn : ¬ (S₁.length + j.1 < S₁.length) := by omega
        simp [a, b, hn]
    rw [hl, hr, hba₁, hba₂, add_zero]

/-- Permutation invariance of `IsWeightedZeroSum`. -/
theorem isWeightedZeroSum_of_perm {n : ℕ} {A : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (hp : S₁.Perm S₂) (h : S₁.IsWeightedZeroSum A) : S₂.IsWeightedZeroSum A := by
  rcases exists_equiv_fin_of_perm hp with ⟨σ, hσ⟩
  rcases h with ⟨a, ha, hsum⟩
  refine ⟨fun j ↦ a (σ.symm j), fun j ↦ ha _, ?_⟩
  exact (Fintype.sum_equiv σ.symm _ (fun i ↦ a i • S₁[i])
    fun j ↦ by simp [hσ (σ.symm j)]).trans hsum

theorem isWeightedZeroSum_perm_iff {n : ℕ} {A : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (hp : S₁.Perm S₂) : S₁.IsWeightedZeroSum A ↔ S₂.IsWeightedZeroSum A :=
  ⟨isWeightedZeroSum_of_perm hp, isWeightedZeroSum_of_perm hp.symm⟩

theorem isWeightedZeroSumSeq_perm_iff {n : ℕ} {A : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (hp : S₁.Perm S₂) : IsWeightedZeroSumSeq A S₁ ↔ IsWeightedZeroSumSeq A S₂ :=
  and_congr (not_congr ⟨fun h ↦ List.perm_nil.mp (h ▸ hp.symm),
    fun h ↦ List.perm_nil.mp (h ▸ hp)⟩) (isWeightedZeroSum_perm_iff hp)

/-- Permutation invariance of `IsDoublyWeightedZeroSumSeq`. -/
theorem IsDoublyWeightedZeroSumSeq.perm {n : ℕ} {A B : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (hp : S₁.Perm S₂) (h : IsDoublyWeightedZeroSumSeq A B S₁) :
    IsDoublyWeightedZeroSumSeq A B S₂ := by
  rcases exists_equiv_fin_of_perm hp with ⟨σ, hσ⟩
  rcases h with ⟨hne, a, b, ha, hb, hsum, hba⟩
  refine ⟨fun h0 ↦ hne (List.perm_nil.mp (h0 ▸ hp)),
    fun j ↦ a (σ.symm j), fun j ↦ b (σ.symm j), fun j ↦ ha _, fun j ↦ hb _, ?_, ?_⟩
  · exact (Fintype.sum_equiv σ.symm _ (fun i ↦ a i * S₁[i])
      fun j ↦ by simp [hσ (σ.symm j)]).trans hsum
  · exact (Fintype.sum_equiv σ.symm _ (fun i ↦ b i * a i) fun _ ↦ rfl).trans hba

theorem isDoublyWeightedZeroSumSeq_perm_iff {n : ℕ} {A B : Set (ZMod n)}
    {S₁ S₂ : List (ZMod n)} (hp : S₁.Perm S₂) :
    IsDoublyWeightedZeroSumSeq A B S₁ ↔ IsDoublyWeightedZeroSumSeq A B S₂ :=
  ⟨IsDoublyWeightedZeroSumSeq.perm hp, IsDoublyWeightedZeroSumSeq.perm hp.symm⟩

/-- Unit-scaling invariance for `IsDoublyWeightedZeroSumSeq`: multiplying every term of `S` by a
unit `u : (ZMod n)ˣ` preserves `(A, B)`-weighted zero-sums with the exact same weights. -/
theorem isDoublyWeightedZeroSumSeq_map_mul_unit_iff {n : ℕ} (u : (ZMod n)ˣ)
    {A B : Set (ZMod n)} {S : List (ZMod n)} :
    IsDoublyWeightedZeroSumSeq A B (S.map fun x ↦ (u : ZMod n) * x) ↔
      IsDoublyWeightedZeroSumSeq A B S := by
  have hsum_scale (a : Fin S.length → ZMod n) :
      ∑ i : Fin (S.map fun x ↦ (u : ZMod n) * x).length,
          a (i.cast (List.length_map _)) * (S.map fun x ↦ (u : ZMod n) * x)[i] =
        (u : ZMod n) * ∑ i : Fin S.length, a i * S[i] := by
    refine (Fintype.sum_equiv (finCongr (List.length_map _)) _
      (fun i : Fin S.length ↦ a i * ((u : ZMod n) * S[i])) fun i ↦ by simp).trans ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · rintro ⟨hne, a, b, ha, hb, h1, h2⟩
    refine ⟨by simpa using hne, fun i ↦ a (i.cast (List.length_map _).symm),
      fun i ↦ b (i.cast (List.length_map _).symm), fun i ↦ ha _, fun i ↦ hb _, ?_,
      (Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun _ ↦ rfl).trans h2⟩
    have h' := hsum_scale (fun i ↦ a (i.cast (List.length_map _).symm))
    exact (Units.mul_right_eq_zero u).mp (by simpa using h'.symm.trans h1)
  · rintro ⟨hne, a, b, ha, hb, h1, h2⟩
    refine ⟨by simpa using hne, fun i ↦ a (i.cast (List.length_map _)),
      fun i ↦ b (i.cast (List.length_map _)), fun i ↦ ha _, fun i ↦ hb _, ?_,
      (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun _ ↦ rfl).trans h2⟩
    dsimp only; rw [hsum_scale a, h1, mul_zero]

/-! ### 4. Subsequence Predicates and Sequence Translation -/

/-- `S` contains a **consecutive `(A, B)`-weighted zero-sum subsequence** (`T <:+: S`). -/
def HasDoublyWeightedConsecSubseq {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  ∃ T : List (ZMod n), T <:+: S ∧ IsDoublyWeightedZeroSumSeq A B T

/-- `S` contains an **`(A, B)`-weighted zero-sum subsequence** (`List.Sublist T S`). -/
def HasDoublyWeightedSubseq {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  ∃ T : List (ZMod n), List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T

/-- `S` contains an **`(A, B)`-weighted zero-sum subsequence of exact length `m`**. -/
def HasDoublyWeightedSubseqLen {n : ℕ} (A B : Set (ZMod n)) (m : ℕ) (S : List (ZMod n)) : Prop :=
  ∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T

/-- `S` contains an **`A`-weighted zero-sum subsequence of exact length `m`**. -/
def HasWeightedSubseqLen {n : ℕ} (A : Set (ZMod n)) (m : ℕ) (S : List (ZMod n)) : Prop :=
  ∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsWeightedZeroSumSeq A T

theorem hasDoublyWeightedConsecSubseq_def {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) :
    HasDoublyWeightedConsecSubseq A B S =
      (∃ T : List (ZMod n), T <:+: S ∧ IsDoublyWeightedZeroSumSeq A B T) := rfl
theorem hasDoublyWeightedSubseq_def {n : ℕ} (A B : Set (ZMod n)) (S : List (ZMod n)) :
    HasDoublyWeightedSubseq A B S =
      (∃ T : List (ZMod n), List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T) := rfl
theorem hasDoublyWeightedSubseqLen_def {n : ℕ} (A B : Set (ZMod n)) (m : ℕ) (S : List (ZMod n)) :
    HasDoublyWeightedSubseqLen A B m S =
      (∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T) :=
  rfl
theorem hasWeightedSubseqLen_def {n : ℕ} (A : Set (ZMod n)) (m : ℕ) (S : List (ZMod n)) :
    HasWeightedSubseqLen A m S =
      (∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsWeightedZeroSumSeq A T) := rfl

@[grind =] theorem hasDoublyWeightedConsecSubseq_iff {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} : HasDoublyWeightedConsecSubseq A B S ↔
      ∃ T : List (ZMod n), T <:+: S ∧ IsDoublyWeightedZeroSumSeq A B T := Iff.rfl
@[grind =] theorem hasDoublyWeightedSubseq_iff {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} : HasDoublyWeightedSubseq A B S ↔
      ∃ T : List (ZMod n), List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T := Iff.rfl
@[grind =] theorem hasDoublyWeightedSubseqLen_iff {n : ℕ} {A B : Set (ZMod n)} {m : ℕ}
    {S : List (ZMod n)} : HasDoublyWeightedSubseqLen A B m S ↔
      ∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsDoublyWeightedZeroSumSeq A B T :=
  Iff.rfl
@[grind =] theorem hasWeightedSubseqLen_iff {n : ℕ} {A : Set (ZMod n)} {m : ℕ}
    {S : List (ZMod n)} : HasWeightedSubseqLen A m S ↔
      ∃ T : List (ZMod n), T.length = m ∧ List.Sublist T S ∧ IsWeightedZeroSumSeq A T := Iff.rfl

@[simp] theorem not_hasDoublyWeightedConsecSubseq_nil {n : ℕ} (A B : Set (ZMod n)) :
    ¬ HasDoublyWeightedConsecSubseq A B ([] : List (ZMod n)) :=
  fun ⟨_, hinf, hT⟩ ↦ hT.ne_nil (List.sublist_nil.mp hinf.sublist)
@[simp] theorem not_hasDoublyWeightedSubseq_nil {n : ℕ} (A B : Set (ZMod n)) :
    ¬ HasDoublyWeightedSubseq A B ([] : List (ZMod n)) :=
  fun ⟨_, hsub, hT⟩ ↦ hT.ne_nil (List.sublist_nil.mp hsub)
@[simp] theorem not_hasDoublyWeightedSubseqLen_nil {n : ℕ} (A B : Set (ZMod n)) (m : ℕ) :
    ¬ HasDoublyWeightedSubseqLen A B m ([] : List (ZMod n)) :=
  fun ⟨_, _, hsub, hT⟩ ↦ hT.ne_nil (List.sublist_nil.mp hsub)

@[simp] theorem hasDoublyWeightedConsecSubseq_zeroSet_iff {n : ℕ} {A : Set (ZMod n)}
    {S : List (ZMod n)} :
    HasDoublyWeightedConsecSubseq A (zeroSet n) S ↔ S.HasWeightedConsecZeroSum A := by
  simp only [HasDoublyWeightedConsecSubseq, isDoublyWeightedZeroSumSeq_zeroSet_iff,
    IsWeightedZeroSumSeq, List.hasWeightedConsecZeroSum_iff]
  exact ⟨fun ⟨T, hinf, hne, hT⟩ ↦ ⟨T, hne, hinf, hT⟩, fun ⟨T, hne, hinf, hT⟩ ↦ ⟨T, hinf, hne, hT⟩⟩

@[simp] theorem hasDoublyWeightedSubseq_zeroSet_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    HasDoublyWeightedSubseq A (zeroSet n) S ↔ S.HasWeightedZeroSumSubseq A := by
  simp only [HasDoublyWeightedSubseq, isDoublyWeightedZeroSumSeq_zeroSet_iff,
    IsWeightedZeroSumSeq, List.hasWeightedZeroSumSubseq_iff]
  exact ⟨fun ⟨T, hsub, hne, hT⟩ ↦ ⟨T, hne, hsub, hT⟩, fun ⟨T, hne, hsub, hT⟩ ↦ ⟨T, hsub, hne, hT⟩⟩

@[simp] theorem hasDoublyWeightedSubseqLen_zeroSet_iff {n : ℕ} {A : Set (ZMod n)} {m : ℕ}
    {S : List (ZMod n)} :
    HasDoublyWeightedSubseqLen A (zeroSet n) m S ↔ HasWeightedSubseqLen A m S := by
  simp [HasDoublyWeightedSubseqLen, HasWeightedSubseqLen]

theorem HasDoublyWeightedConsecSubseq.hasDoublyWeightedSubseq {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} (h : HasDoublyWeightedConsecSubseq A B S) :
    HasDoublyWeightedSubseq A B S := let ⟨T, hinf, hT⟩ := h; ⟨T, hinf.sublist, hT⟩
theorem HasDoublyWeightedSubseqLen.hasDoublyWeightedSubseq {n : ℕ} {A B : Set (ZMod n)} {m : ℕ}
    {S : List (ZMod n)} (h : HasDoublyWeightedSubseqLen A B m S) :
    HasDoublyWeightedSubseq A B S := let ⟨T, _, hsub, hT⟩ := h; ⟨T, hsub, hT⟩
theorem HasDoublyWeightedConsecSubseq.of_isDoublyWeightedZeroSumSeq {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} (h : IsDoublyWeightedZeroSumSeq A B S) :
    HasDoublyWeightedConsecSubseq A B S := ⟨S, List.infix_refl S, h⟩
theorem HasDoublyWeightedSubseq.of_isDoublyWeightedZeroSumSeq {n : ℕ} {A B : Set (ZMod n)}
    {S : List (ZMod n)} (h : IsDoublyWeightedZeroSumSeq A B S) :
    HasDoublyWeightedSubseq A B S := ⟨S, List.Sublist.refl S, h⟩
theorem HasDoublyWeightedConsecSubseq.mono_infix {n : ℕ} {A B : Set (ZMod n)}
    {S₁ S₂ : List (ZMod n)} (hinf : S₁ <:+: S₂) (h : HasDoublyWeightedConsecSubseq A B S₁) :
    HasDoublyWeightedConsecSubseq A B S₂ := let ⟨T, hTinf, hT⟩ := h; ⟨T, hTinf.trans hinf, hT⟩
theorem HasDoublyWeightedSubseq.mono_sublist {n : ℕ} {A B : Set (ZMod n)}
    {S₁ S₂ : List (ZMod n)} (hsub : List.Sublist S₁ S₂) (h : HasDoublyWeightedSubseq A B S₁) :
    HasDoublyWeightedSubseq A B S₂ := let ⟨T, hTsub, hT⟩ := h; ⟨T, hTsub.trans hsub, hT⟩
theorem HasDoublyWeightedSubseqLen.mono_sublist {n : ℕ} {A B : Set (ZMod n)} {m : ℕ}
    {S₁ S₂ : List (ZMod n)} (hsub : List.Sublist S₁ S₂)
    (h : HasDoublyWeightedSubseqLen A B m S₁) : HasDoublyWeightedSubseqLen A B m S₂ :=
  let ⟨T, hlen, hTsub, hT⟩ := h; ⟨T, hlen, hTsub.trans hsub, hT⟩

theorem HasDoublyWeightedSubseq.perm_iff {n : ℕ} {A B : Set (ZMod n)} {S₁ S₂ : List (ZMod n)}
    (hp : S₁.Perm S₂) : HasDoublyWeightedSubseq A B S₁ ↔ HasDoublyWeightedSubseq A B S₂ := by
  suffices ∀ {L₁ L₂ : List (ZMod n)}, L₁.Perm L₂ →
      HasDoublyWeightedSubseq A B L₁ → HasDoublyWeightedSubseq A B L₂ from ⟨this hp, this hp.symm⟩
  intro _ _ hL ⟨T, hTsub, hT⟩
  obtain ⟨T', hT'perm, hT'sub⟩ := List.exists_perm_sublist hTsub hL
  exact ⟨T', hT'sub, hT.perm hT'perm.symm⟩

theorem HasDoublyWeightedSubseqLen.perm_iff {n : ℕ} {A B : Set (ZMod n)} {m : ℕ}
    {S₁ S₂ : List (ZMod n)} (hp : S₁.Perm S₂) :
    HasDoublyWeightedSubseqLen A B m S₁ ↔ HasDoublyWeightedSubseqLen A B m S₂ := by
  suffices ∀ {L₁ L₂ : List (ZMod n)}, L₁.Perm L₂ →
      HasDoublyWeightedSubseqLen A B m L₁ → HasDoublyWeightedSubseqLen A B m L₂ from
    ⟨this hp, this hp.symm⟩
  intro _ _ hL ⟨T, hlen, hTsub, hT⟩
  obtain ⟨T', hT'perm, hT'sub⟩ := List.exists_perm_sublist hTsub hL
  exact ⟨T', hT'perm.length_eq.trans hlen, hT'sub, hT.perm hT'perm.symm⟩

/-- The **translate** `S + x = (x_1 + x, …, x_k + x)` of a sequence `S` in `ZMod n` by `x`. -/
def translateSeq {n : ℕ} (S : List (ZMod n)) (x : ZMod n) : List (ZMod n) := S.map (· + x)
theorem translateSeq_def {n : ℕ} (S : List (ZMod n)) (x : ZMod n) :
    translateSeq S x = S.map (· + x) := rfl
@[simp] theorem length_translateSeq {n : ℕ} (S : List (ZMod n)) (x : ZMod n) :
    (translateSeq S x).length = S.length := List.length_map _
@[simp] theorem translateSeq_nil {n : ℕ} (x : ZMod n) :
    translateSeq ([] : List (ZMod n)) x = [] := rfl
@[simp] theorem translateSeq_eq_nil_iff {n : ℕ} {S : List (ZMod n)} {x : ZMod n} :
    translateSeq S x = [] ↔ S = [] := List.map_eq_nil_iff
@[simp] theorem translateSeq_zero {n : ℕ} (S : List (ZMod n)) : translateSeq S 0 = S := by
  simp [translateSeq]
@[simp] theorem translateSeq_translateSeq {n : ℕ} (S : List (ZMod n)) (x y : ZMod n) :
    translateSeq (translateSeq S x) y = translateSeq S (x + y) := by
  simp [translateSeq, List.map_map, Function.comp_def, add_assoc]
theorem translateSeq_neg_cancel {n : ℕ} (S : List (ZMod n)) (x : ZMod n) :
    translateSeq (translateSeq S x) (-x) = S := by simp [translateSeq_translateSeq]
theorem getElem_translateSeq {n : ℕ} (S : List (ZMod n)) (x : ZMod n) (i : ℕ)
    (hi : i < (translateSeq S x).length) :
    (translateSeq S x)[i] = S[i]'(by simpa using hi) + x := List.getElem_map _

theorem count_translateSeq {n : ℕ} (S : List (ZMod n)) (x y : ZMod n) :
    (translateSeq S x).count y = S.count (y - x) := by
  induction S with
  | nil => rfl
  | cons a tl ih =>
    rw [translateSeq_def, List.map_cons, List.count_cons, List.count_cons, ← translateSeq_def, ih]
    simp only [beq_iff_eq]
    split_ifs with h1 h2 <;> simp_all [eq_sub_iff_add_eq]

private lemma exists_sublist_of_sublist_translateSeq {n : ℕ} {S T' : List (ZMod n)} {x : ZMod n}
    (h : List.Sublist T' (translateSeq S x)) :
    ∃ T : List (ZMod n), List.Sublist T S ∧ translateSeq T x = T' :=
  ⟨translateSeq T' (-x), by simpa [translateSeq] using h.map (· + -x), by simp⟩

private lemma exists_infix_of_infix_translateSeq {n : ℕ} {S T' : List (ZMod n)} {x : ZMod n}
    (h : T' <:+: translateSeq S x) :
    ∃ T : List (ZMod n), T <:+: S ∧ translateSeq T x = T' :=
  ⟨translateSeq T' (-x), by simpa [translateSeq] using h.map (· + -x), by simp⟩

/-- **Translation invariance of `(A, 1)`-weighted zero-sum sequences**: if `S` is an
`(A, 1)`-weighted zero-sum sequence in `ZMod n`, then every translate `S + x` is also an
`(A, 1)`-weighted zero-sum sequence, since `∑ a_i (x_i + x) = ∑ a_i x_i + (∑ a_i) x`. -/
theorem IsDoublyWeightedZeroSumSeq.translateSeq {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)}
    (hS : IsDoublyWeightedZeroSumSeq A (oneSet n) S) (x : ZMod n) :
    IsDoublyWeightedZeroSumSeq A (oneSet n) (Papers.arxiv_2601_14122.translateSeq S x) := by
  rcases isDoublyWeightedZeroSumSeq_oneSet_iff.mp hS with ⟨hne, a, ha, hsum, ha0⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simpa using hne,
    fun i ↦ a (i.cast (length_translateSeq S x)), fun i ↦ ha _, ?_,
    (Fintype.sum_equiv (finCongr (length_translateSeq S x)) _
      (fun i : Fin S.length ↦ a i) fun _ ↦ rfl).trans ha0⟩
  refine (Fintype.sum_equiv (finCongr (length_translateSeq S x)) _
    (fun i : Fin S.length ↦ a i * (S[i] + x)) fun i ↦ ?_).trans ?_
  · simp only [Fin.getElem_fin, getElem_translateSeq, finCongr_apply, Fin.val_cast]
  · have hdistrib : ∑ i : Fin S.length, a i * (S[i] + x) =
        (∑ i : Fin S.length, a i * S[i]) + (∑ i : Fin S.length, a i) * x := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_add (a i) S[i] x
    rw [hdistrib, hsum, ha0, zero_mul, add_zero]

@[simp]
theorem isDoublyWeightedZeroSumSeq_translateSeq_iff {n : ℕ} {A : Set (ZMod n)}
    {S : List (ZMod n)} (x : ZMod n) :
    IsDoublyWeightedZeroSumSeq A (oneSet n) (translateSeq S x) ↔
      IsDoublyWeightedZeroSumSeq A (oneSet n) S :=
  ⟨fun h ↦ by simpa using h.translateSeq (-x), fun h ↦ h.translateSeq x⟩

@[simp]
theorem hasDoublyWeightedConsecSubseq_translateSeq_iff {n : ℕ} {A : Set (ZMod n)}
    {S : List (ZMod n)} (x : ZMod n) :
    HasDoublyWeightedConsecSubseq A (oneSet n) (translateSeq S x) ↔
      HasDoublyWeightedConsecSubseq A (oneSet n) S :=
  ⟨fun ⟨_, hinf, hT'⟩ ↦ let ⟨T, hTinf, hmap⟩ := exists_infix_of_infix_translateSeq hinf
    ⟨T, hTinf, (isDoublyWeightedZeroSumSeq_translateSeq_iff x).mp (hmap ▸ hT')⟩,
   fun ⟨T, hinf, hT⟩ ↦ ⟨translateSeq T x, hinf.map (· + x), hT.translateSeq x⟩⟩

@[simp]
theorem hasDoublyWeightedSubseq_translateSeq_iff {n : ℕ} {A : Set (ZMod n)}
    {S : List (ZMod n)} (x : ZMod n) :
    HasDoublyWeightedSubseq A (oneSet n) (translateSeq S x) ↔
      HasDoublyWeightedSubseq A (oneSet n) S :=
  ⟨fun ⟨_, hsub, hT'⟩ ↦ let ⟨T, hTsub, hmap⟩ := exists_sublist_of_sublist_translateSeq hsub
    ⟨T, hTsub, (isDoublyWeightedZeroSumSeq_translateSeq_iff x).mp (hmap ▸ hT')⟩,
   fun ⟨T, hsub, hT⟩ ↦ ⟨translateSeq T x, hsub.map (· + x), hT.translateSeq x⟩⟩

@[simp]
theorem hasDoublyWeightedSubseqLen_translateSeq_iff {n : ℕ} {A : Set (ZMod n)} {m : ℕ}
    {S : List (ZMod n)} (x : ZMod n) :
    HasDoublyWeightedSubseqLen A (oneSet n) m (translateSeq S x) ↔
      HasDoublyWeightedSubseqLen A (oneSet n) m S :=
  ⟨fun ⟨_, hlen, hsub, hT'⟩ ↦
    let ⟨T, hTsub, hmap⟩ := exists_sublist_of_sublist_translateSeq hsub
    ⟨T, by simpa [← hmap] using hlen, hTsub,
      (isDoublyWeightedZeroSumSeq_translateSeq_iff x).mp (hmap ▸ hT')⟩,
   fun ⟨T, hlen, hsub, hT⟩ ↦
    ⟨translateSeq T x, by simpa using hlen, hsub.map (· + x), hT.translateSeq x⟩⟩

/-- **Mode-translation reduction**: for any sequence `S` in `ZMod n` (`n ≠ 0`), there exists a
shift `x : ZMod n` such that `0` occurs at least as many times as any element in `S + x`. -/
theorem exists_translateSeq_zero_mode {n : ℕ} [NeZero n] (S : List (ZMod n)) :
    ∃ x : ZMod n, ∀ y : ZMod n, (translateSeq S x).count y ≤ (translateSeq S x).count 0 := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun z : ZMod n ↦ S.count z)
    Finset.univ_nonempty
  refine ⟨-m, fun y ↦ ?_⟩
  rw [count_translateSeq, count_translateSeq, zero_sub, neg_neg]
  exact hm (y - -m) (Finset.mem_univ _)

/-! ### 5. Doubly-Weighted and Single-Weighted Zero-Sum Constants -/

/-- The constant `C_{A,B}(n)`: the least positive integer `k` such that every sequence in `ZMod n`
of length `k` has a consecutive `(A, B)`-weighted zero-sum subsequence. -/
noncomputable def constC (n : ℕ) (A B : Set (ZMod n)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedConsecSubseq A B S}

/-- The constant `D_{A,B}(n)`: the least positive integer `k` such that every sequence in `ZMod n`
of length `k` has an `(A, B)`-weighted zero-sum subsequence. -/
noncomputable def constD (n : ℕ) (A B : Set (ZMod n)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseq A B S}

/-- The constant `E_{A,B}(n)`: the least positive integer `k` such that every sequence in `ZMod n`
of length `k` has an `(A, B)`-weighted zero-sum subsequence of length `n`. -/
noncomputable def constE (n : ℕ) (A B : Set (ZMod n)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseqLen A B n S}

/-- The single-weight consecutive zero-sum constant `C_A(n) = C_{A, 0}(n)`. -/
noncomputable def singleC (n : ℕ) (A : Set (ZMod n)) : ℕ := constC n A (zeroSet n)

/-- The single-weight Davenport constant `D_A(n) = D_{A, 0}(n)`. -/
noncomputable def singleD (n : ℕ) (A : Set (ZMod n)) : ℕ := constD n A (zeroSet n)

/-- The single-weight Erdős–Ginzburg–Ziv constant `E_A(n) = E_{A, 0}(n)`. -/
noncomputable def singleE (n : ℕ) (A : Set (ZMod n)) : ℕ := constE n A (zeroSet n)

theorem constC_def (n : ℕ) (A B : Set (ZMod n)) :
    constC n A B = sInf {k : ℕ | 0 < k ∧
      ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedConsecSubseq A B S} := rfl
theorem constD_def (n : ℕ) (A B : Set (ZMod n)) :
    constD n A B = sInf {k : ℕ | 0 < k ∧
      ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseq A B S} := rfl
theorem constE_def (n : ℕ) (A B : Set (ZMod n)) :
    constE n A B = sInf {k : ℕ | 0 < k ∧
      ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseqLen A B n S} := rfl
theorem singleC_def (n : ℕ) (A : Set (ZMod n)) : singleC n A = constC n A (zeroSet n) := rfl
theorem singleD_def (n : ℕ) (A : Set (ZMod n)) : singleD n A = constD n A (zeroSet n) := rfl
theorem singleE_def (n : ℕ) (A : Set (ZMod n)) : singleE n A = constE n A (zeroSet n) := rfl

/-- Bridge from `singleC` to `Module.weightedConsecZeroSum`. -/
theorem singleC_eq_weightedConsecZeroSum (n : ℕ) (A : Set (ZMod n)) :
    singleC n A = Module.weightedConsecZeroSum (ZMod n) (ZMod n) A := by
  simp [singleC, constC, Module.weightedConsecZeroSum_def]

/-- Bridge from `singleD` to `Module.weightedDavenport`. -/
theorem singleD_eq_weightedDavenport (n : ℕ) (A : Set (ZMod n)) :
    singleD n A = Module.weightedDavenport (ZMod n) (ZMod n) A := by
  simp [singleD, constD, Module.weightedDavenport_def]

/-- Consecutive prefix-sum pigeonhole in `ZMod n × ZMod n`: any sequence `S` of length at least
`n ^ 2` (`1 ≤ n`) with nonempty `A, B` has a consecutive `(A, B)`-weighted zero-sum subsequence. -/
theorem hasDoublyWeightedConsecSubseq_of_sq_le {n : ℕ} (hn : 1 ≤ n)
    {A B : Set (ZMod n)} (hA : A.Nonempty) (hB : B.Nonempty) {S : List (ZMod n)}
    (hS : n ^ 2 ≤ S.length) : HasDoublyWeightedConsecSubseq A B S := by
  have : NeZero n := ⟨by omega⟩
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  let pref : Fin (S.length + 1) → ZMod n × ZMod n := fun t ↦
    (a₀ * (S.take t.1).sum, (t.1 : ZMod n) * (b₀ * a₀))
  have hcard : Fintype.card (ZMod n × ZMod n) < Fintype.card (Fin (S.length + 1)) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; nlinarith
  obtain ⟨u, v, huv, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ x y : Fin (S.length + 1), x < y → pref x = pref y →
      HasDoublyWeightedConsecSubseq A B S by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact this u v hlt hpref
    · exact (huv rfl).elim
    · exact this v u hgt hpref.symm
  intro x y hxy heq
  have hxle : x.1 ≤ y.1 := hxy.le
  have hyle : y.1 ≤ S.length := Nat.le_of_lt_succ y.2
  let T : List (ZMod n) := (S.take y.1).drop x.1
  have hTlen : T.length = y.1 - x.1 := by simp [T, List.length_take_of_le hyle]
  have htake_split : S.take x.1 ++ T = S.take y.1 := by
    have h1 : (S.take y.1).take x.1 = S.take x.1 := by rw [List.take_take, Nat.min_eq_left hxle]
    rw [← h1]; exact List.take_append_drop x.1 (S.take y.1)
  have heq1 : a₀ * (S.take x.1).sum = a₀ * (S.take y.1).sum := congrArg Prod.fst heq
  have heq2 : (x.1 : ZMod n) * (b₀ * a₀) = (y.1 : ZMod n) * (b₀ * a₀) := congrArg Prod.snd heq
  have hsumT : a₀ * T.sum = 0 := by
    have hmul : a₀ * (S.take x.1).sum + a₀ * T.sum = a₀ * (S.take y.1).sum := by
      rw [← mul_add, ← List.sum_append, htake_split]
    exact add_left_cancel (by rw [add_zero, hmul]; exact heq1.symm)
  refine ⟨T, ⟨S.take x.1, S.drop y.1, by rw [htake_split, List.take_append_drop]⟩,
    by rw [← List.length_pos_iff, hTlen]; omega,
    fun _ ↦ a₀, fun _ ↦ b₀, fun _ ↦ ha₀, fun _ ↦ hb₀, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    have hsum' : ∑ i : Fin T.length, T[i] = T.sum := by simp [Fin.sum_univ_getElem]
    rw [hsum', hsumT]
  · have hbaT : (T.length : ZMod n) * (b₀ * a₀) = 0 := by
      rw [hTlen, Nat.cast_sub hxle, sub_mul, heq2, sub_self]
    simpa using hbaT

/-- By the Erdős–Ginzburg–Ziv theorem, any sequence `S` in `ZMod n` (`1 ≤ n`) of length at least
`2 * n - 1` with nonempty `A, B` has an `(A, B)`-weighted zero-sum subsequence of length `n`. -/
theorem hasDoublyWeightedSubseqLen_of_two_mul_sub_one_le {n : ℕ} (hn : 1 ≤ n)
    {A B : Set (ZMod n)} (hA : A.Nonempty) (hB : B.Nonempty) {S : List (ZMod n)}
    (hS : 2 * n - 1 ≤ S.length) : HasDoublyWeightedSubseqLen A B n S := by
  have : NeZero n := ⟨by omega⟩
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  have hcard : 2 * n - 1 ≤ (Finset.univ : Finset (Fin S.length)).card := by simpa using hS
  obtain ⟨J, _, hJcard, hJsum⟩ := ZMod.erdos_ginzburg_ziv (fun i : Fin S.length ↦ S[i]) hcard
  let T := sublistOfIndices S J
  have hTlen : T.length = n := (length_sublistOfIndices S J).trans hJcard
  have hTsum : ∑ t : Fin T.length, T[t] = 0 := by
    let e1 : Fin T.length ≃ Fin J.card := finCongr (length_sublistOfIndices S J)
    have hs1 : ∑ t : Fin T.length, T[t] = ∑ t : Fin J.card, S[(J.orderEmbOfFin rfl t).1] :=
      Fintype.sum_equiv e1 _ _ fun t ↦ getElem_sublistOfIndices S J (e1 t)
    have hs2 : ∑ t : Fin J.card, S[(J.orderEmbOfFin rfl t).1] = ∑ i ∈ J, S[i] := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
      rw [Finset.sum_map]; rfl
    exact (hs1.trans hs2).trans hJsum
  exact ⟨T, hTlen, sublistOfIndices_sublist S J, by rw [← List.length_pos_iff, hTlen]; omega,
    fun _ ↦ a₀, fun _ ↦ b₀, fun _ ↦ ha₀, fun _ ↦ hb₀,
    by rw [← Finset.mul_sum, hTsum, mul_zero], by simp [hTlen]⟩

private abbrev ThresholdBundle {α : Type*} (P : List α → Prop) (m : ℕ) : Prop :=
  0 < m ∧ (∀ S : List α, m ≤ S.length → P S) ∧
    (∀ k, m ≤ k ↔ 0 < k ∧ ∀ S : List α, S.length = k → P S) ∧
    (∀ k, k < m ↔ ∃ S : List α, S.length = k ∧ ¬ P S) ∧
    (∀ k, m = k ↔ 0 < k ∧ (∀ S : List α, S.length = k → P S) ∧
      (∃ S : List α, S.length = k - 1 ∧ ¬ P S))

private lemma sInf_threshold {α : Type*} {P : List α → Prop} (h0 : ¬ P [])
    (hpref : ∀ {S₁ S₂ : List α}, S₁ <+: S₂ → P S₁ → P S₂)
    {M : ℕ} (hM : 0 < M) (hall : ∀ S : List α, S.length = M → P S) :
    ThresholdBundle P (sInf {k : ℕ | 0 < k ∧ ∀ S : List α, S.length = k → P S}) := by
  set s : Set ℕ := {k : ℕ | 0 < k ∧ ∀ S : List α, S.length = k → P S}
  have hmem : 0 < sInf s ∧ ∀ S : List α, S.length = sInf s → P S :=
    Nat.sInf_mem (s := s) ⟨M, hM, hall⟩
  have hge : ∀ S : List α, sInf s ≤ S.length → P S := fun S hS ↦
    hpref (List.take_prefix (sInf s) S) (hmem.2 _ (List.length_take_of_le hS))
  have hle_iff : ∀ k, sInf s ≤ k ↔ 0 < k ∧ ∀ S : List α, S.length = k → P S := fun k ↦
    ⟨fun hk ↦ ⟨hmem.1.trans_le hk, fun _ hS ↦ hge _ (hk.trans_eq hS.symm)⟩, Nat.sInf_le (s := s)⟩
  have hlt_iff : ∀ k, k < sInf s ↔ ∃ S : List α, S.length = k ∧ ¬ P S := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨fun _ ↦ ⟨[], rfl, h0⟩, fun _ ↦ hmem.1⟩
    · rw [← not_le, hle_iff k]; push Not; exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩
  refine ⟨hmem.1, hge, hle_iff, hlt_iff, fun k ↦ ⟨?_, fun ⟨hk, ha, hex⟩ ↦ ?_⟩⟩
  · rintro rfl; exact ⟨hmem.1, hmem.2, (hlt_iff (sInf s - 1)).mp (by have := hmem.1; omega)⟩
  · have := (hle_iff k).mpr ⟨hk, ha⟩; have := (hlt_iff (k - 1)).mpr hex; omega

private lemma constC_bundle {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ThresholdBundle (HasDoublyWeightedConsecSubseq A B) (constC n A B) :=
  sInf_threshold (not_hasDoublyWeightedConsecSubseq_nil A B)
    (fun hp h ↦ h.mono_infix hp.isInfix) (M := n ^ 2) (by positivity)
    (fun _ hS ↦ hasDoublyWeightedConsecSubseq_of_sq_le hn hA hB hS.ge)

private lemma constD_bundle {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ThresholdBundle (HasDoublyWeightedSubseq A B) (constD n A B) :=
  sInf_threshold (not_hasDoublyWeightedSubseq_nil A B)
    (fun hp h ↦ h.mono_sublist hp.sublist) (M := 2 * n - 1) (by omega)
    (fun _ hS ↦
      (hasDoublyWeightedSubseqLen_of_two_mul_sub_one_le hn hA hB hS.ge).hasDoublyWeightedSubseq)

private lemma constE_bundle {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ThresholdBundle (HasDoublyWeightedSubseqLen A B n) (constE n A B) :=
  sInf_threshold (not_hasDoublyWeightedSubseqLen_nil A B n)
    (fun hp h ↦ h.mono_sublist hp.sublist) (M := 2 * n - 1) (by omega)
    (fun _ hS ↦ hasDoublyWeightedSubseqLen_of_two_mul_sub_one_le hn hA hB hS.ge)

theorem constC_pos {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : 0 < constC n A B := (constC_bundle hn hA hB).1
theorem constD_pos {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : 0 < constD n A B := (constD_bundle hn hA hB).1
theorem constE_pos {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : 0 < constE n A B := (constE_bundle hn hA hB).1

theorem hasDoublyWeightedConsecSubseq_of_constC_le {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {S : List (ZMod n)} (h : constC n A B ≤ S.length) :
    HasDoublyWeightedConsecSubseq A B S := (constC_bundle hn hA hB).2.1 S h
theorem hasDoublyWeightedSubseq_of_constD_le {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {S : List (ZMod n)} (h : constD n A B ≤ S.length) :
    HasDoublyWeightedSubseq A B S := (constD_bundle hn hA hB).2.1 S h
theorem hasDoublyWeightedSubseqLen_of_constE_le {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {S : List (ZMod n)} (h : constE n A B ≤ S.length) :
    HasDoublyWeightedSubseqLen A B n S := (constE_bundle hn hA hB).2.1 S h

theorem constC_le_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constC n A B ≤ k ↔
      0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedConsecSubseq A B S :=
  (constC_bundle hn hA hB).2.2.1 k
theorem lt_constC_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    k < constC n A B ↔
      ∃ S : List (ZMod n), S.length = k ∧ ¬ HasDoublyWeightedConsecSubseq A B S :=
  (constC_bundle hn hA hB).2.2.2.1 k
theorem constC_eq_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constC n A B = k ↔
      0 < k ∧ (∀ S : List (ZMod n), S.length = k → HasDoublyWeightedConsecSubseq A B S) ∧
        (∃ S : List (ZMod n), S.length = k - 1 ∧ ¬ HasDoublyWeightedConsecSubseq A B S) :=
  (constC_bundle hn hA hB).2.2.2.2 k

theorem constD_le_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constD n A B ≤ k ↔
      0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseq A B S :=
  (constD_bundle hn hA hB).2.2.1 k
theorem lt_constD_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    k < constD n A B ↔
      ∃ S : List (ZMod n), S.length = k ∧ ¬ HasDoublyWeightedSubseq A B S :=
  (constD_bundle hn hA hB).2.2.2.1 k
theorem constD_eq_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constD n A B = k ↔
      0 < k ∧ (∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseq A B S) ∧
        (∃ S : List (ZMod n), S.length = k - 1 ∧ ¬ HasDoublyWeightedSubseq A B S) :=
  (constD_bundle hn hA hB).2.2.2.2 k

theorem constE_le_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constE n A B ≤ k ↔
      0 < k ∧ ∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseqLen A B n S :=
  (constE_bundle hn hA hB).2.2.1 k
theorem lt_constE_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    k < constE n A B ↔
      ∃ S : List (ZMod n), S.length = k ∧ ¬ HasDoublyWeightedSubseqLen A B n S :=
  (constE_bundle hn hA hB).2.2.2.1 k
theorem constE_eq_iff {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    constE n A B = k ↔
      0 < k ∧ (∀ S : List (ZMod n), S.length = k → HasDoublyWeightedSubseqLen A B n S) ∧
        (∃ S : List (ZMod n), S.length = k - 1 ∧ ¬ HasDoublyWeightedSubseqLen A B n S) :=
  (constE_bundle hn hA hB).2.2.2.2 k

/-- Upper bound `C_{A,B}(n) ≤ n^2`. -/
theorem constC_le_sq {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constC n A B ≤ n ^ 2 :=
  (constC_le_iff hn hA hB).mpr
    ⟨by positivity, fun _ hS ↦ hasDoublyWeightedConsecSubseq_of_sq_le hn hA hB hS.ge⟩

/-- Upper bound `E_{A,B}(n) ≤ 2n - 1`. -/
theorem constE_le_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constE n A B ≤ 2 * n - 1 :=
  (constE_le_iff hn hA hB).mpr
    ⟨by omega, fun _ hS ↦ hasDoublyWeightedSubseqLen_of_two_mul_sub_one_le hn hA hB hS.ge⟩

/-- Lower bound `n ≤ E_{A,B}(n)`. -/
theorem self_le_constE {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : n ≤ constE n A B := by
  obtain ⟨T, hTlen, hTsub, _⟩ := hasDoublyWeightedSubseqLen_of_constE_le hn hA hB
    (S := List.replicate (constE n A B) 0) (by simp)
  simpa [hTlen] using hTsub.length_le

/-- Comparison `D_{A,B}(n) ≤ C_{A,B}(n)`. -/
theorem constD_le_constC {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constD n A B ≤ constC n A B :=
  (constD_le_iff hn hA hB).mpr ⟨constC_pos hn hA hB,
    fun _ hS ↦ (hasDoublyWeightedConsecSubseq_of_constC_le hn hA hB hS.ge).hasDoublyWeightedSubseq⟩

/-- Comparison `D_{A,B}(n) ≤ E_{A,B}(n)`. -/
theorem constD_le_constE {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constD n A B ≤ constE n A B :=
  (constD_le_iff hn hA hB).mpr ⟨constE_pos hn hA hB,
    fun _ hS ↦ (hasDoublyWeightedSubseqLen_of_constE_le hn hA hB hS.ge).hasDoublyWeightedSubseq⟩

theorem constC_antitone {n : ℕ} (hn : 1 ≤ n) {A₁ A₂ B₁ B₂ : Set (ZMod n)}
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    constC n A₂ B₂ ≤ constC n A₁ B₁ :=
  (constC_le_iff hn (hA₁.mono hA) (hB₁.mono hB)).mpr ⟨constC_pos hn hA₁ hB₁, fun _ hS ↦
    let ⟨T, hinf, hT⟩ := hasDoublyWeightedConsecSubseq_of_constC_le hn hA₁ hB₁ hS.ge
    ⟨T, hinf, (hT.mono_left hA).mono_right hB⟩⟩
theorem constD_antitone {n : ℕ} (hn : 1 ≤ n) {A₁ A₂ B₁ B₂ : Set (ZMod n)}
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    constD n A₂ B₂ ≤ constD n A₁ B₁ :=
  (constD_le_iff hn (hA₁.mono hA) (hB₁.mono hB)).mpr ⟨constD_pos hn hA₁ hB₁, fun _ hS ↦
    let ⟨T, hsub, hT⟩ := hasDoublyWeightedSubseq_of_constD_le hn hA₁ hB₁ hS.ge
    ⟨T, hsub, (hT.mono_left hA).mono_right hB⟩⟩
theorem constE_antitone {n : ℕ} (hn : 1 ≤ n) {A₁ A₂ B₁ B₂ : Set (ZMod n)}
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    constE n A₂ B₂ ≤ constE n A₁ B₁ :=
  (constE_le_iff hn (hA₁.mono hA) (hB₁.mono hB)).mpr ⟨constE_pos hn hA₁ hB₁, fun _ hS ↦
    let ⟨T, hlen, hsub, hT⟩ := hasDoublyWeightedSubseqLen_of_constE_le hn hA₁ hB₁ hS.ge
    ⟨T, hlen, hsub, (hT.mono_left hA).mono_right hB⟩⟩

/-- For any nonempty `B`, `C_A(n) ≤ C_{A,B}(n) ≤ C_{A, 1}(n)` (and similarly for `D`, `E`). -/
theorem singleC_le_constC {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : singleC n A ≤ constC n A B :=
  (constC_le_iff hn hA (zeroSet_nonempty n)).mpr ⟨constC_pos hn hA hB, fun _ hS ↦
    let ⟨T, hinf, hT⟩ := hasDoublyWeightedConsecSubseq_of_constC_le hn hA hB hS.ge
    ⟨T, hinf, isDoublyWeightedZeroSumSeq_zeroSet_iff.mpr hT.isWeightedZeroSumSeq⟩⟩
theorem singleD_le_constD {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : singleD n A ≤ constD n A B :=
  (constD_le_iff hn hA (zeroSet_nonempty n)).mpr ⟨constD_pos hn hA hB, fun _ hS ↦
    let ⟨T, hsub, hT⟩ := hasDoublyWeightedSubseq_of_constD_le hn hA hB hS.ge
    ⟨T, hsub, isDoublyWeightedZeroSumSeq_zeroSet_iff.mpr hT.isWeightedZeroSumSeq⟩⟩
theorem singleE_le_constE {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : singleE n A ≤ constE n A B :=
  (constE_le_iff hn hA (zeroSet_nonempty n)).mpr ⟨constE_pos hn hA hB, fun _ hS ↦
    let ⟨T, hlen, hsub, hT⟩ := hasDoublyWeightedSubseqLen_of_constE_le hn hA hB hS.ge
    ⟨T, hlen, hsub, isDoublyWeightedZeroSumSeq_zeroSet_iff.mpr hT.isWeightedZeroSumSeq⟩⟩

theorem constC_le_oneSet {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constC n A B ≤ constC n A (oneSet n) :=
  (constC_le_iff hn hA hB).mpr ⟨constC_pos hn hA (oneSet_nonempty n), fun _ hS ↦
    let ⟨T, hinf, hT⟩ := hasDoublyWeightedConsecSubseq_of_constC_le hn hA (oneSet_nonempty n) hS.ge
    ⟨T, hinf, isDoublyWeightedZeroSumSeq_of_oneSet_right hB hT⟩⟩
theorem constD_le_oneSet {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constD n A B ≤ constD n A (oneSet n) :=
  (constD_le_iff hn hA hB).mpr ⟨constD_pos hn hA (oneSet_nonempty n), fun _ hS ↦
    let ⟨T, hsub, hT⟩ := hasDoublyWeightedSubseq_of_constD_le hn hA (oneSet_nonempty n) hS.ge
    ⟨T, hsub, isDoublyWeightedZeroSumSeq_of_oneSet_right hB hT⟩⟩
theorem constE_le_oneSet {n : ℕ} (hn : 1 ≤ n) {A B : Set (ZMod n)}
    (hA : A.Nonempty) (hB : B.Nonempty) : constE n A B ≤ constE n A (oneSet n) :=
  (constE_le_iff hn hA hB).mpr ⟨constE_pos hn hA (oneSet_nonempty n), fun _ hS ↦
    let ⟨T, hlen, hsub, hT⟩ :=
      hasDoublyWeightedSubseqLen_of_constE_le hn hA (oneSet_nonempty n) hS.ge
    ⟨T, hlen, hsub, isDoublyWeightedZeroSumSeq_of_oneSet_right hB hT⟩⟩

/-! ### 6. Cited Foundational Zero-Sum Constants Proved under standard Lean axioms -/

/-- **Unweighted Erdős–Ginzburg–Ziv constant `E_{1,1}(n) = 2n - 1`** (`n ≥ 2`). -/
theorem constE_oneSet_oneSet {n : ℕ} (hn : 2 ≤ n) :
    constE n (oneSet n) (oneSet n) = 2 * n - 1 := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm (constE_le_two_mul_sub_one hn1 (oneSet_nonempty n) (oneSet_nonempty n))
  suffices 2 * n - 2 < constE n (oneSet n) (oneSet n) by omega
  rw [lt_constE_iff hn1 (oneSet_nonempty n) (oneSet_nonempty n)]
  let S : List (ZMod n) := List.replicate (n - 1) 0 ++ List.replicate (n - 1) 1
  refine ⟨S, by simp [S]; omega, ?_⟩
  rintro ⟨T, hTlen, hTsub, hTw⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_oneSet_iff] at hTw
  obtain ⟨T₁, T₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hTsub
  have hlen₁ : T₁.length ≤ n - 1 := by simpa using hsub₁.length_le
  have hlen₂ : T₂.length ≤ n - 1 := by simpa using hsub₂.length_le
  have hT₁_eq : T₁ = List.replicate T₁.length (0 : ZMod n) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hsub₁.subset hx)⟩
  have hT₂_eq : T₂ = List.replicate T₂.length (1 : ZMod n) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hsub₂.subset hx)⟩
  have hlen_sum : T₁.length + T₂.length = n := by simpa using hTlen
  have hsum : (T₁ ++ T₂).sum = (T₂.length : ZMod n) := by
    rw [List.sum_append, hT₁_eq, hT₂_eq, List.sum_replicate, List.sum_replicate]; simp
  rw [hsum] at hTw
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    ((ZMod.natCast_eq_zero_iff T₂.length n).mp hTw.2.1)

/-- **Exact evaluation `C_{1,1}(3) = 9`**. -/
theorem constC_three_oneSet_oneSet : constC 3 (oneSet 3) (oneSet 3) = 9 := by
  apply le_antisymm
  · simpa using constC_le_sq (by decide : 1 ≤ 3) (oneSet_nonempty 3) (oneSet_nonempty 3)
  · suffices 8 < constC 3 (oneSet 3) (oneSet 3) by omega
    rw [lt_constC_iff (by decide : 1 ≤ 3) (oneSet_nonempty 3) (oneSet_nonempty 3)]
    let S : List (ZMod 3) := [0, 0, 1, 0, 0, 1, 0, 0]
    refine ⟨S, rfl, ?_⟩
    rintro ⟨T, ⟨L, R, hLR⟩, hTw⟩
    rw [isDoublyWeightedZeroSumSeq_oneSet_oneSet_iff] at hTw
    rcases hTw with ⟨hne, hTsum, hdvd⟩
    have hlen : L.length + T.length ≤ 8 := by
      have := congrArg List.length hLR
      simp only [List.length_append, S, List.length_cons, List.length_nil] at this; omega
    have hTpos : 0 < T.length := List.length_pos_iff.mpr hne
    have hT_eq : T = (S.drop L.length).take T.length := by
      rw [← hLR, List.append_assoc, List.drop_left, List.take_left]
    rcases (by omega : T.length = 3 ∨ T.length = 6) with hTl | hTl
    · let i : Fin 6 := ⟨L.length, by omega⟩
      have hcheck : ∀ j : Fin 6, ((S.drop j.1).take 3).sum ≠ 0 := by decide
      have hTeq3 : T = (S.drop L.length).take 3 := by rw [hT_eq, hTl]
      exact hcheck i (by change ((S.drop L.length).take 3).sum = 0; rwa [← hTeq3])
    · let i : Fin 3 := ⟨L.length, by omega⟩
      have hcheck : ∀ j : Fin 3, ((S.drop j.1).take 6).sum ≠ 0 := by decide
      have hTeq6 : T = (S.drop L.length).take 6 := by rw [hT_eq, hTl]
      exact hcheck i (by change ((S.drop L.length).take 6).sum = 0; rwa [← hTeq6])

/-- For every odd prime `p`, there exist nonzero `x, y : ZMod p` such that `[x, y]` has no
`Q_p`-weighted zero-sum subsequence. -/
theorem exists_pair_not_hasWeightedZeroSumSubseq_quadResidues {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    ∃ x y : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧
      ¬ ([x, y] : List (ZMod p)).HasWeightedZeroSumSubseq (quadResidues p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpair_iff (x y : ZMod p) (hx : x ≠ 0) (hy : y ≠ 0) :
      ([x, y] : List (ZMod p)).HasWeightedZeroSumSubseq (quadResidues p) ↔
        ∃ a ∈ quadResidues p, ∃ b ∈ quadResidues p, a * x + b * y = 0 := by
    refine ⟨fun ⟨T, hne, hsub, hT⟩ ↦ ?_, fun ⟨a, ha, b, hb, hab⟩ ↦
      ⟨[x, y], by simp, .refl _,
        List.isWeightedZeroSum_pair.mpr ⟨a, ha, b, hb, by simpa [smul_eq_mul] using hab⟩⟩⟩
    cases hsub with
    | cons _ hsub' =>
      rcases List.sublist_singleton.mp hsub' with rfl | rfl
      · exact (hne rfl).elim
      · rcases List.isWeightedZeroSum_singleton.mp hT with ⟨b, hb, hby⟩
        exact (mul_ne_zero (ne_zero_of_mem_quadResidues hb) hy (by simpa using hby)).elim
    | cons_cons _ hsub' =>
      rcases List.sublist_singleton.mp hsub' with rfl | rfl
      · rcases List.isWeightedZeroSum_singleton.mp hT with ⟨a, ha, hax⟩
        exact (mul_ne_zero (ne_zero_of_mem_quadResidues ha) hx (by simpa using hax)).elim
      · simpa [List.isWeightedZeroSum_pair, smul_eq_mul] using hT
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
  · obtain ⟨y, hy⟩ := quadNonResidues_nonempty hp hp2
    have hy0 := ne_zero_of_mem_quadNonResidues hy
    refine ⟨1, y, one_ne_zero, hy0, fun h ↦ ?_⟩
    rcases (hpair_iff 1 y one_ne_zero hy0).mp h with ⟨a, ha, b, hb, hsum⟩
    have hb0 := ne_zero_of_mem_quadResidues hb
    have hyeq : y = (-a) * b⁻¹ := by
      have h1 : b * y = -a := eq_neg_of_add_eq_zero_right (by simpa using hsum)
      rw [← h1, mul_comm b y, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    exact hy.2 (hyeq ▸ mul_mem_quadResidues
      (neg_mem_quadResidues_of_mod_four_eq_one hp hp1 ha) (inv_mem_quadResidues hp hb))
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_⟩
    rcases (hpair_iff 1 1 one_ne_zero one_ne_zero).mp h with ⟨a, ha, b, hb, hsum⟩
    have hb0 := ne_zero_of_mem_quadResidues hb
    have hneg1 : (-1 : ZMod p) = a * b⁻¹ := by
      have h2 : a = -b := eq_neg_of_add_eq_zero_left (by simpa using hsum)
      rw [h2, neg_mul, mul_inv_cancel₀ hb0]
    have hp1 := (neg_one_mem_quadResidues_iff hp hp2).mp
      (hneg1 ▸ mul_mem_quadResidues ha (inv_mem_quadResidues hp hb))
    omega

private lemma hasWeightedConsecZeroSum_quadResidues_five_of_len_three
    {S : List (ZMod 5)} (hS : S.length = 3) :
    S.HasWeightedConsecZeroSum (quadResidues 5) := by
  rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
  · cases hS
  · cases hS
  · cases hS
  · clear hS
    by_cases h0 : (0 : ZMod 5) ∈ ([x, y, z] : List (ZMod 5))
    · exact List.hasWeightedConsecZeroSum_of_zero_mem (quadResidues_nonempty 5) h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
      rcases h0 with ⟨hx, hy, hz⟩
      have hcases :
          (∃ a ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)),
            ∃ b ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)), a * x + b * y = 0) ∨
          (∃ b ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)),
            ∃ c ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)), b * y + c * z = 0) ∨
          (∃ a ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)),
            ∃ b ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)),
            ∃ c ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)), a * x + b * y + c * z = 0) := by
        revert x y z hx hy hz; decide
      rw [quadResidues_five]
      rcases hcases with ⟨a, ha, b, hb, hab⟩ | ⟨b, hb, c, hc, hbc⟩ | ⟨a, ha, b, hb, c, hc, habc⟩
      · exact ⟨[x, y], by simp, ⟨[], [z], rfl⟩,
          List.isWeightedZeroSum_pair.mpr ⟨a, ha, b, hb, by simpa [smul_eq_mul] using hab⟩⟩
      · exact ⟨[y, z], by simp, ⟨[x], [], rfl⟩,
          List.isWeightedZeroSum_pair.mpr ⟨b, hb, c, hc, by simpa [smul_eq_mul] using hbc⟩⟩
      · exact ⟨[x, y, z], by simp, List.infix_refl _,
          List.isWeightedZeroSum_triple.mpr
            ⟨a, ha, b, hb, c, hc, by simpa [smul_eq_mul] using habc⟩⟩
  · simp only [List.length_cons] at hS; omega

/-- **Mondal–Paul–Paul (`C_{Q_p} = 3`)**: for every odd prime `p`,
`singleC p (quadResidues p) = 3`. -/
theorem singleC_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    singleC p (quadResidues p) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [singleC_eq_weightedConsecZeroSum]
  apply le_antisymm
  · rw [Module.weightedConsecZeroSum_le_iff (quadResidues_nonempty p)]
    refine ⟨by decide, fun S hS ↦ ?_⟩
    by_cases hp3 : p = 3
    · subst hp3
      have hc3 : Module.weightedConsecZeroSum (ZMod 3) (ZMod 3) (quadResidues 3) = 3 := by
        rw [quadResidues_three, oneSet_def, ZMod.weightedConsecZeroSum_one 3]
      exact Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le
        (quadResidues_nonempty 3) (by rw [hc3, hS])
    · by_cases hp5 : p = 5
      · subst hp5; exact hasWeightedConsecZeroSum_quadResidues_five_of_len_three hS
      · have hp7 : 7 ≤ p := by
          have := hp.eq_two_or_odd.resolve_left hp2; have := hp.two_le; omega
        by_cases h0 : (0 : ZMod p) ∈ S
        · exact List.hasWeightedConsecZeroSum_of_zero_mem (quadResidues_nonempty p) h0
        · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum
            (by rw [← List.length_pos_iff, hS]; decide) ?_
          let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
          have hsub : (e.symm : ZMod (p ^ 1) →+* ZMod p) =
              ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) := Subsingleton.elim _ _
          have hpow : e.symm '' ZMod.unitPowSet (p ^ 1) 2 = quadResidues p := by
            have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
            change (e.symm : ZMod (p ^ 1) →+* ZMod p) '' ZMod.unitPowSet (p ^ 1) 2 =
              ZMod.unitPowSet p 2
            rw [hsub]; exact ZMod.castHom_image_unitPowSet_eq (dvd_pow_self p one_ne_zero)
          have hunits : 3 ≤ Nat.card {i : Fin (S.map e).length // IsUnit (S.map e)[i]} := by
            have hall : ∀ i : Fin (S.map e).length, IsUnit (S.map e)[i] := fun i ↦ by
              have hne : S[i.1]'(by simpa using i.2) ≠ 0 :=
                fun h ↦ h0 (h ▸ List.getElem_mem _)
              simpa [List.getElem_map] using (isUnit_iff_ne_zero.mpr hne).map e.toRingHom
            have hequiv : {i : Fin (S.map e).length // IsUnit (S.map e)[i]} ≃
                Fin (S.map e).length := Equiv.subtypeUnivEquiv hall
            rw [Nat.card_eq_fintype_card, Fintype.card_congr hequiv, Fintype.card_fin,
              List.length_map, hS]
          have h1 := ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 1 hunits
          have h2 := (List.isWeightedZeroSum_map_ringEquiv_iff e.symm).mpr h1
          have hmap : (S.map e).map e.symm = S := by simp [List.map_map, Function.comp_def]
          rwa [hmap, hpow] at h2
  · suffices 2 < Module.weightedConsecZeroSum (ZMod p) (ZMod p) (quadResidues p) by omega
    rw [Module.lt_weightedConsecZeroSum_iff (quadResidues_nonempty p)]
    obtain ⟨x, y, _, _, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
    exact ⟨[x, y], rfl, fun h ↦ hno h.hasWeightedZeroSumSubseq⟩

/-- **Adhikari–Molla–Paul (`D_{Q_p} = 3`)**: for every odd prime `p`,
`singleD p (quadResidues p) = 3`. -/
theorem singleD_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    singleD p (quadResidues p) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · rw [singleD_eq_weightedDavenport, ← singleC_quadResidues hp hp2,
      singleC_eq_weightedConsecZeroSum]
    exact Module.weightedDavenport_le_weightedConsecZeroSum (ZMod p) (ZMod p)
      (quadResidues_nonempty p)
  · rw [singleD_eq_weightedDavenport]
    suffices 2 < Module.weightedDavenport (ZMod p) (ZMod p) (quadResidues p) by omega
    rw [Module.lt_weightedDavenport_iff (quadResidues_nonempty p)]
    obtain ⟨x, y, _, _, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
    exact ⟨[x, y], rfl, hno⟩

/-- **Adhikari–Rath (`E_{Q_p} = p + 2`)**: for every odd prime `p`,
`singleE p (quadResidues p) = p + 2`. -/
theorem singleE_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    singleE p (quadResidues p) = p + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3_le : 3 ≤ p := by
    have := hp.eq_two_or_odd.resolve_left hp2; have := hp.two_le; omega
  rw [singleE_def]
  apply le_antisymm
  · rw [constE_le_iff (by omega) (quadResidues_nonempty p) (zeroSet_nonempty p)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    classical
    let f₁ : MvPolynomial (Fin S.length) (ZMod p) :=
      ∑ i : Fin S.length, MvPolynomial.C S[i] * MvPolynomial.X i ^ 2
    let f₂ : MvPolynomial (Fin S.length) (ZMod p) :=
      ∑ i : Fin S.length, MvPolynomial.X i ^ (p - 1)
    have hdeg₁ : f₁.totalDegree ≤ 2 :=
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_X_pow i 2).le)
    have hdeg₂ : f₂.totalDegree ≤ p - 1 :=
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i (p - 1)).le
    have hcard_fin : Fintype.card (Fin S.length) = p + 2 := (Fintype.card_fin S.length).trans hS
    have hdeg_lt : f₁.totalDegree + f₂.totalDegree < Fintype.card (Fin S.length) := by omega
    let Sol := {x : Fin S.length → ZMod p //
      MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0}
    let zeroSol : Sol := ⟨0, by simp [f₁, map_sum],
      by simp [f₂, map_sum, zero_pow (by omega : p - 1 ≠ 0)]⟩
    have hpos : 0 < Fintype.card Sol := @Fintype.card_pos Sol _ ⟨zeroSol⟩
    have hdvd : p ∣ Fintype.card Sol := char_dvd_card_solutions_of_add_lt p hdeg_lt
    obtain ⟨b, hb_ne⟩ := Fintype.exists_ne_of_one_lt_card
      (hp.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)) zeroSol
    let J : Finset (Fin S.length) := Finset.univ.filter fun i ↦ b.1 i ≠ 0
    have hJne : J.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hb_ne (Subtype.ext h) : b.1 ≠ 0)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hJcard_dvd : p ∣ J.card := by
      rw [← CharP.cast_eq_zero_iff (ZMod p) p, ← Finset.sum_boole]
      have hev2 := b.2.2
      simp only [f₂, map_sum, map_pow, MvPolynomial.eval_X] at hev2
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hev2
      by_cases hi : b.1 i = 0
      · simp [hi, zero_pow (by omega : p - 1 ≠ 0)]
      · simp [hi, ZMod.pow_card_sub_one_eq_one hi]
    have hJle : J.card ≤ p + 2 := (Finset.card_le_univ J).trans_eq hcard_fin
    have hJpos : 0 < J.card := hJne.card_pos
    have hJcard : J.card = p := by
      rcases hJcard_dvd with ⟨_ | _ | k, hk⟩ <;> [omega; omega; nlinarith]
    let T := sublistOfIndices S J
    have hTlen : T.length = p := (length_sublistOfIndices S J).trans hJcard
    rw [hasDoublyWeightedSubseqLen_zeroSet_iff]
    refine ⟨T, hTlen, sublistOfIndices_sublist S J, by rw [← List.length_pos_iff, hTlen]; omega, ?_⟩
    let eT : Fin T.length ≃ Fin J.card := finCongr (length_sublistOfIndices S J)
    refine ⟨fun t ↦ (b.1 (J.orderEmbOfFin rfl (eT t))) ^ 2, fun t ↦
      sq_mem_quadResidues_of_ne_zero hp
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J rfl (eT t))).2, ?_⟩
    simp only [smul_eq_mul]
    have hs1 : ∑ t : Fin T.length, (b.1 (J.orderEmbOfFin rfl (eT t))) ^ 2 * T[t] =
        ∑ t : Fin J.card, (b.1 (J.orderEmbOfFin rfl t)) ^ 2 * S[(J.orderEmbOfFin rfl t).1] :=
      Fintype.sum_equiv eT _ _ fun t ↦ congrArg _ (getElem_sublistOfIndices S J (eT t))
    have hs2 : ∑ t : Fin J.card,
          (b.1 (J.orderEmbOfFin rfl t)) ^ 2 * S[(J.orderEmbOfFin rfl t).1] =
        ∑ i ∈ J, (b.1 i) ^ 2 * S[i] := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
      rw [Finset.sum_map]; rfl
    have hs3 : ∑ i ∈ J, (b.1 i) ^ 2 * S[i] = ∑ i : Fin S.length, S[i] * (b.1 i) ^ 2 := by
      have hsub : ∑ i ∈ J, (b.1 i) ^ 2 * S[i] = ∑ i : Fin S.length, (b.1 i) ^ 2 * S[i] := by
        refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
        have hb0 : b.1 i = 0 := by simpa [J] using hiJ
        simp [hb0]
      exact hsub.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have hev1 : ∑ i : Fin S.length, S[i] * (b.1 i) ^ 2 = 0 := by simpa [f₁, map_sum] using b.2.1
    exact ((hs1.trans hs2).trans hs3).trans hev1
  · suffices p + 1 < constE p (quadResidues p) (zeroSet p) by omega
    rw [lt_constE_iff (by omega) (quadResidues_nonempty p) (zeroSet_nonempty p)]
    obtain ⟨x, y, _, _, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
    let S : List (ZMod p) := List.replicate (p - 1) 0 ++ [x, y]
    refine ⟨S, by simp [S]; omega, ?_⟩
    rw [hasDoublyWeightedSubseqLen_zeroSet_iff]
    rintro ⟨T, hTlen, hTsub, _, a, ha, hsum⟩
    obtain ⟨T₁, T₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hTsub
    have hlen₁ : T₁.length ≤ p - 1 := by simpa using hsub₁.length_le
    have hlen₂ : 1 ≤ T₂.length := by
      have : T₁.length + T₂.length = p := by simpa using hTlen
      omega
    let a₂ : Fin T₂.length → ZMod p := fun j ↦
      a ((Fin.natAdd T₁.length j).cast List.length_append.symm)
    refine hno ⟨T₂, List.length_pos_iff.mp (by omega), hsub₂, a₂, fun _ ↦ ha _, ?_⟩
    have hsplit : ∑ i : Fin (T₁ ++ T₂).length, a i • (T₁ ++ T₂)[i] =
        (∑ i : Fin T₁.length,
          a ((Fin.castAdd T₂.length i).cast List.length_append.symm) • T₁[i]) +
        (∑ j : Fin T₂.length, a₂ j • T₂[j]) := by
      refine (Fintype.sum_equiv (finCongr List.length_append) _
        (fun k ↦ a (k.cast List.length_append.symm) • (T₁ ++ T₂)[k.1]) fun _ ↦ rfl).trans ?_
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [a₂, List.getElem_append_right]
    have hz1 : ∑ i : Fin T₁.length,
        a ((Fin.castAdd T₂.length i).cast List.length_append.symm) • T₁[i] = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hzero : T₁[i] = 0 := List.eq_of_mem_replicate (hsub₁.subset (List.getElem_mem i.2))
        rw [hzero, smul_zero]
    rwa [hsplit, hz1, zero_add] at hsum

end Papers.arxiv_2601_14122

end

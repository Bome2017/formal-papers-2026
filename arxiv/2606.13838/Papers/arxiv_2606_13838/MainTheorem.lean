module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Papers.arxiv_2606_13838.AutomorphismConjugacy
public import Papers.arxiv_2606_13838.CutOrder
public import Papers.arxiv_2606_13838.CutReduction
public import Papers.arxiv_2606_13838.InvariantBurnsHale
public import Papers.arxiv_2606_13838.PingPongAction
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Countable and General Automorphism-Invariant Bi-Orderings on Free Products

This file completes the formalization of Alonso–Rivas (`arXiv:2606.13838`) under standard Lean
axioms, proving:

1. **Cut conjugacy and Theorem 3.1(ii)**: using the `1/2`-integer-fixing
   homeomorphism `widetildeRhoConj f g` from Lemma 3.12 (`AutomorphismConjugacy.lean`), we prove
   that `widetildeRhoConj f g` conjugates `cutRho A B` to `cutRho A B ∘ (f ∗ g)`, hence preserves
   `cutPositiveCone A B` and `cutBiOrder A B`. This yields the full countable Theorem 3.1
   (`exists_biOrder_coprod_extending_invariant_of_countable`).
2. **Theorem 1.1 and Vinogradov's and Passman's corollaries**: combining the
   countable construction with the compactness transfer theorem from `InvariantBurnsHale.lean`,
   arbitrary bi-ordered groups `(A, ≤)` and `(B, ≤)` admit a bi-invariant linear order on `A ∗ B`
   extending both factor orders and invariant under every product order-automorphism `f ∗ g`
   (`exists_biOrder_coprod_extending_invariant`), yielding Vinogradov's theorem
   (`isBiOrderable_coprod`) and Passman's arbitrary-cardinality left-orderability corollary
   (`isLeftOrderable_coprod`).
3. **Intended-domain non-vacuity witnesses**: explicit non-abelian bi-ordered witnesses on
   `TauCeti.HeisenbergGroup ℚ ∗ Multiplicative ℚ` (countable, Theorem 3.1) and
   `TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ` (uncountable, Theorem 1.1) with non-trivial
   outer scaling automorphisms on both factors.

## Main declarations

- `Papers.arxiv_2606_13838.cutRho_conj_coprodCongr`,
  `Papers.arxiv_2606_13838.cutPositiveCone_coprodCongr_iff`,
  `Papers.arxiv_2606_13838.cutBiOrder_coprodCongr_le_iff`,
  `Papers.arxiv_2606_13838.exists_biPositiveCone_coprod_extending_invariant_of_countable_factors`,
  `Papers.arxiv_2606_13838.exists_biOrder_coprod_extending_invariant_of_countable`:
  Theorem 3.1(ii) and full Theorem 3.1.
- `Papers.arxiv_2606_13838.exists_biPositiveCone_coprod_extending_invariant`,
  `Papers.arxiv_2606_13838.exists_biOrder_coprod_extending_invariant`,
  `Papers.arxiv_2606_13838.exists_biOrder_coprod_extending_invariant_pair`:
  Theorem 1.1.
- `Papers.arxiv_2606_13838.isBiOrderable_coprod`,
  `Papers.arxiv_2606_13838.isLeftOrderable_coprod`:
  Vinogradov's bi-orderability theorem and Passman's left-orderability corollary.
- `Papers.arxiv_2606_13838.nonvacuity_countable_heisenberg_rat_coprod`,
  `Papers.arxiv_2606_13838.nonvacuity_heisenberg_real_coprod`,
  `Papers.arxiv_2606_13838.nonvacuity_isBiOrderable_heisenberg_coprod`:
  non-vacuity witnesses on genuine non-abelian countable and uncountable domains.

## Source correspondence

Corresponds to `Biorders_V6.tex`:
- Theorem 3.1 (`\label{teo main 2}`, lines 432–439) and proof of item (ii) (lines 762–764):
  `cutRho_conj_coprodCongr`, `cutPositiveCone_coprodCongr_iff`,
  `cutBiOrder_coprodCongr_le_iff`, `exists_biOrder_coprod_extending_invariant_of_countable`.
- Section 4 proof of Theorem 1.1 (`\label{teo main}`, lines 266–268, 817–820):
  `exists_biPositiveCone_coprod_extending_invariant`,
  `exists_biOrder_coprod_extending_invariant`,
  `exists_biOrder_coprod_extending_invariant_pair`, `isBiOrderable_coprod`.
- Passman remark on left-orderability (Remark 1.2, lines 273–274): `isLeftOrderable_coprod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Function
open scoped Monoid.Coprod

/-! ### Cut conjugacy and Theorem 3.1(ii) in the countable case -/

section CountableTheorem31

private lemma coprodCongr_eq_coprodMap {A B : Type*} [Group A] [Group B]
    (f : A ≃* A) (g : B ≃* B) (w : A ∗ B) :
    MulEquiv.coprodCongr f g w = Monoid.Coprod.map f.toMonoidHom g.toMonoidHom w := by
  have hhom : (MulEquiv.coprodCongr f g : A ∗ B ≃* A ∗ B).toMonoidHom =
      Monoid.Coprod.map f.toMonoidHom g.toMonoidHom := by
    refine Monoid.Coprod.hom_ext ?_ ?_ <;> ext <;> simp [MulEquiv.coprodCongr]
  exact DFunLike.congr_fun hhom w

private lemma coprodCongr_inl {A B : Type*} [Group A] [Group B]
    (f : A ≃* A) (g : B ≃* B) (a : A) :
    MulEquiv.coprodCongr f g (Monoid.Coprod.inl a) = Monoid.Coprod.inl (f a) := by
  simp [MulEquiv.coprodCongr]

private lemma coprodCongr_inr {A B : Type*} [Group A] [Group B]
    (f : A ≃* A) (g : B ≃* B) (b : B) :
    MulEquiv.coprodCongr f g (Monoid.Coprod.inr b) = Monoid.Coprod.inr (g b) := by
  simp [MulEquiv.coprodCongr]

section CountableConjugacy

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private lemma widetildeRhoConj_conj_cutRho_inl (f : A ≃*o A) (g : B ≃*o B)
    (a : A) (x : ℝ) :
    widetildeRhoConj f g (cutRho A B (Monoid.Coprod.inl a) ((widetildeRhoConj f g).symm x)) =
      cutRho A B (Monoid.Coprod.inl (f a)) x := by
  have h0_symm : (widetildeRhoConj f g).symm 0 = 0 :=
    (widetildeRhoConj f g).symm_apply_eq.mpr (widetildeRhoConj_apply_zero f g).symm
  have hle0 : 0 ≤ (widetildeRhoConj f g).symm x ↔ 0 ≤ x := by
    calc 0 ≤ (widetildeRhoConj f g).symm x
        ↔ (widetildeRhoConj f g).symm 0 ≤ (widetildeRhoConj f g).symm x := by rw [h0_symm]
      _ ↔ 0 ≤ x := (widetildeRhoConj f g).symm.le_iff_le
  rw [cutRho_inl, cutRho_inl]
  by_cases hx : 0 ≤ x
  · rw [cutRhoA_apply_of_nonneg a (hle0.mpr hx), cutRhoA_apply_of_nonneg (f a) hx]
    have hconj := widetildeRhoConj_conj f g (Monoid.Coprod.inl a) x
    rwa [widetildeRho_inl, coprodCongr_inl, widetildeRho_inl] at hconj
  · have hx_lt : x ≤ 0 := le_of_not_ge hx
    have hsymm_le : (widetildeRhoConj f g).symm x ≤ 0 :=
      le_of_not_ge (fun h ↦ hx (hle0.mp h))
    rw [cutRhoA_apply_of_nonpos a hsymm_le, cutRhoA_apply_of_nonpos (f a) hx_lt,
      (widetildeRhoConj f g).apply_symm_apply]

private lemma widetildeRhoConj_conj_cutRho_inr (f : A ≃*o A) (g : B ≃*o B)
    (b : B) (x : ℝ) :
    widetildeRhoConj f g (cutRho A B (Monoid.Coprod.inr b) ((widetildeRhoConj f g).symm x)) =
      cutRho A B (Monoid.Coprod.inr (g b)) x := by
  have hhalf_symm : (widetildeRhoConj f g).symm (1 / 2) = 1 / 2 :=
    (widetildeRhoConj f g).symm_apply_eq.mpr (widetildeRhoConj_apply_one_half f g).symm
  have hle_half : 1 / 2 ≤ (widetildeRhoConj f g).symm x ↔ 1 / 2 ≤ x := by
    calc 1 / 2 ≤ (widetildeRhoConj f g).symm x
        ↔ (widetildeRhoConj f g).symm (1 / 2) ≤ (widetildeRhoConj f g).symm x := by
          rw [hhalf_symm]
      _ ↔ 1 / 2 ≤ x := (widetildeRhoConj f g).symm.le_iff_le
  rw [cutRho_inr, cutRho_inr]
  by_cases hx : 1 / 2 ≤ x
  · rw [cutRhoB_apply_of_half_le b (hle_half.mpr hx), cutRhoB_apply_of_half_le (g b) hx]
    have hconj := widetildeRhoConj_conj f g (Monoid.Coprod.inr b) x
    rwa [widetildeRho_inr, coprodCongr_inr, widetildeRho_inr] at hconj
  · have hx_le : x ≤ 1 / 2 := le_of_not_ge hx
    have hsymm_le : (widetildeRhoConj f g).symm x ≤ 1 / 2 :=
      le_of_not_ge (fun h ↦ hx (hle_half.mp h))
    rw [cutRhoB_apply_of_le_half b hsymm_le, cutRhoB_apply_of_le_half (g b) hx_le,
      (widetildeRhoConj f g).apply_symm_apply]

/-- **Cut conjugacy (Section 3.1, proof of Theorem 3.1(ii))**: the `1/2`-integer-fixing
order-automorphism `widetildeRhoConj f g` conjugates the cut representation `cutRho A B` to
`cutRho A B ∘ (f ∗ g)`. -/
theorem cutRho_conj_coprodCongr (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) (x : ℝ) :
    widetildeRhoConj f g (cutRho A B w ((widetildeRhoConj f g).symm x)) =
      cutRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w) x := by
  have hhom :
      (MulAut.conj (widetildeRhoConj f g)).toMonoidHom.comp (cutRho A B) =
        (cutRho A B).comp (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)).toMonoidHom := by
    refine Monoid.Coprod.hom_ext ?_ ?_
    · ext a y
      change widetildeRhoConj f g (cutRho A B (Monoid.Coprod.inl a)
        ((widetildeRhoConj f g).symm y)) = cutRho A B (MulEquiv.coprodCongr (f : A ≃* A)
          (g : B ≃* B) (Monoid.Coprod.inl a)) y
      rw [coprodCongr_inl]
      exact widetildeRhoConj_conj_cutRho_inl f g a y
    · ext b y
      change widetildeRhoConj f g (cutRho A B (Monoid.Coprod.inr b)
        ((widetildeRhoConj f g).symm y)) = cutRho A B (MulEquiv.coprodCongr (f : A ≃* A)
          (g : B ≃* B) (Monoid.Coprod.inr b)) y
      rw [coprodCongr_inr]
      exact widetildeRhoConj_conj_cutRho_inr f g b y
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom w) x

/-- Product-map form of cut conjugacy. -/
theorem cutRho_conj_coprodMap (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) (x : ℝ) :
    widetildeRhoConj f g (cutRho A B w ((widetildeRhoConj f g).symm x)) =
      cutRho A B (Monoid.Coprod.map f.toMonoidHom g.toMonoidHom w) x := by
  rw [← coprodCongr_eq_coprodMap]
  exact cutRho_conj_coprodCongr f g w x

/-- **Theorem 3.1(ii), positive-cone form**: `cutPositiveCone A B` is invariant under every
product order-automorphism `f ∗ g`. -/
theorem cutPositiveCone_coprodCongr_iff (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) :
    MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w ∈ cutPositiveCone A B ↔
      w ∈ cutPositiveCone A B :=
  cutPositiveCone_conj_invariant_of_orderIso (cutRho_conj_coprodCongr f g) w

/-- Product-map invariance of `cutPositiveCone A B`. -/
theorem cutPositiveCone_coprodMap_iff (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) :
    Monoid.Coprod.map f.toMonoidHom g.toMonoidHom w ∈ cutPositiveCone A B ↔
      w ∈ cutPositiveCone A B := by
  rw [← coprodCongr_eq_coprodMap]
  exact cutPositiveCone_coprodCongr_iff f g w

end CountableConjugacy

section CountableBiOrderInvariance

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [MulRightStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
  [MulRightStrictMono B]

/-- **Theorem 3.1(ii), weak-inequality form**: `f ∗ g` preserves the weak order `cutBiOrder A B`. -/
theorem cutBiOrder_coprodCongr_le_iff (f : A ≃*o A) (g : B ≃*o B) (w₁ w₂ : A ∗ B) :
    (cutBiOrder A B).le (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₁)
      (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₂) ↔
      (cutBiOrder A B).le w₁ w₂ := by
  let φ : A ∗ B ≃* A ∗ B := MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)
  change (cutBiOrder A B).le (φ w₁) (φ w₂) ↔ (cutBiOrder A B).le w₁ w₂
  rw [cutBiOrder_le_iff, cutBiOrder_le_iff, φ.injective.eq_iff, ← map_inv, ← map_mul]
  exact or_congr_right (cutPositiveCone_coprodCongr_iff f g (w₁⁻¹ * w₂))

/-- **Theorem 3.1(ii), strict-inequality form**: `f ∗ g` strictly preserves `cutBiOrder A B`. -/
theorem cutBiOrder_coprodCongr_lt_iff (f : A ≃*o A) (g : B ≃*o B) (w₁ w₂ : A ∗ B) :
    (cutBiOrder A B).lt (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₁)
      (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₂) ↔
      (cutBiOrder A B).lt w₁ w₂ := by
  let φ : A ∗ B ≃* A ∗ B := MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)
  change (cutBiOrder A B).lt (φ w₁) (φ w₂) ↔ (cutBiOrder A B).lt w₁ w₂
  rw [cutBiOrder_lt_iff, cutBiOrder_lt_iff, ← map_inv, ← map_mul]
  exact cutPositiveCone_coprodCongr_iff f g (w₁⁻¹ * w₂)

/-- `f ∗ g` is strictly monotone for `cutBiOrder A B`. -/
theorem cutBiOrder_coprodCongr_strictMono (f : A ≃*o A) (g : B ≃*o B) :
    @StrictMono (A ∗ B) (A ∗ B) (cutBiOrder A B).toPreorder (cutBiOrder A B).toPreorder
      (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)) :=
  fun _ _ h ↦ (cutBiOrder_coprodCongr_lt_iff f g _ _).mpr h

/-- **Theorem 3.1 (`\label{teo main 2}`, full countable theorem)**: if `(A, ≤)` and `(B, ≤)` are
countable bi-ordered groups, then `A ∗ B` admits a bi-invariant linear order extending the factor
orders on `A` and `B` and simultaneously invariant under every product order-automorphism
`f ∗ g` (`f : A ≃*o A`, `g : B ≃*o B`). -/
theorem exists_biOrder_coprod_extending_invariant_of_countable :
    ∃ l : LinearOrder (A ∗ B),
      @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      @MulRightStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) ∧
      (∀ (f : A ≃*o A) (g : B ≃*o B) (w₁ w₂ : A ∗ B),
        l.le (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₁)
          (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₂) ↔ l.le w₁ w₂) :=
  ⟨cutBiOrder A B,
    cutBiOrder_mulLeftStrictMono,
    cutBiOrder_mulRightStrictMono,
    cutBiOrder_inl_le_iff,
    cutBiOrder_inr_le_iff,
    cutBiOrder_coprodCongr_le_iff⟩

/-- **Theorem 3.1 (`\label{teo main 2}`, fixed-automorphism form)** for given `f : A ≃*o A` and
`g : B ≃*o B`. -/
theorem exists_biOrder_coprod_extending_invariant_of_countable_pair
    (f : A ≃*o A) (g : B ≃*o B) :
    ∃ l : LinearOrder (A ∗ B),
      @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      @MulRightStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) ∧
      @StrictMono (A ∗ B) (A ∗ B) l.toPreorder l.toPreorder
        (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)) :=
  ⟨cutBiOrder A B,
    cutBiOrder_mulLeftStrictMono,
    cutBiOrder_mulRightStrictMono,
    cutBiOrder_inl_le_iff,
    cutBiOrder_inr_le_iff,
    cutBiOrder_coprodCongr_strictMono f g⟩

end CountableBiOrderInvariance

/-- **Theorem 3.1 (`\label{teo main 2}`, positive-cone form for arbitrary countable subgroups)**:
every pair of countable subgroups `(H_A, H_B)` of bi-ordered groups `(A, B)` admits a bi-positive
cone on `↥H_A ∗ ↥H_B` extending the factor orders and invariant under all product
order-automorphisms `↥H_A ≃*o ↥H_A` and `↥H_B ≃*o ↥H_B`. -/
theorem exists_biPositiveCone_coprod_extending_invariant_of_countable_factors
    {A B : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A] [MulRightStrictMono A]
    [Group B] [LinearOrder B] [MulLeftStrictMono B] [MulRightStrictMono B]
    (H_A : Subgroup A) [Countable H_A] (H_B : Subgroup B) [Countable H_B] :
    ∃ P₀ : Set (↥H_A ∗ ↥H_B),
      Group.IsBiPositiveCone P₀ ∧
      (∀ a : ↥H_A, Monoid.Coprod.inl a ∈ P₀ ↔ (1 : ↥H_A) < a) ∧
      (∀ b : ↥H_B, Monoid.Coprod.inr b ∈ P₀ ↔ (1 : ↥H_B) < b) ∧
      (∀ (f' : ↥H_A ≃*o ↥H_A) (g' : ↥H_B ≃*o ↥H_B) (w : ↥H_A ∗ ↥H_B),
        Monoid.Coprod.map f'.toMonoidHom g'.toMonoidHom w ∈ P₀ ↔ w ∈ P₀) := by
  let _ := subgroup_mulLeftStrictMono H_A
  let _ := subgroup_mulRightStrictMono H_A
  let _ := subgroup_mulLeftStrictMono H_B
  let _ := subgroup_mulRightStrictMono H_B
  exact ⟨cutPositiveCone H_A H_B,
    isBiPositiveCone_cutPositiveCone,
    cutPositiveCone_inl_iff,
    cutPositiveCone_inr_iff,
    cutPositiveCone_coprodMap_iff⟩

end CountableTheorem31

/-! ### Theorem 1.1 (general cardinality), Vinogradov's theorem, and Passman's corollary -/

section MainResults

/-- **Theorem 1.1 (`\label{teo main}`, positive-cone form)**: for arbitrary bi-ordered groups
`(A, ≤)` and `(B, ≤)`, `A ∗ B` admits a bi-positive cone extending the positive cones of `A`
and `B` and invariant under all product order-automorphisms `f ∗ g`. -/
theorem exists_biPositiveCone_coprod_extending_invariant
    {A B : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A] [MulRightStrictMono A]
    [Group B] [LinearOrder B] [MulLeftStrictMono B] [MulRightStrictMono B] :
    ∃ P : Set (A ∗ B),
      Group.IsBiPositiveCone P ∧
      (∀ a : A, Monoid.Coprod.inl a ∈ P ↔ (1 : A) < a) ∧
      (∀ b : B, Monoid.Coprod.inr b ∈ P ↔ (1 : B) < b) ∧
      (∀ (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B),
        Monoid.Coprod.map f.toMonoidHom g.toMonoidHom w ∈ P ↔ w ∈ P) :=
  exists_biPositiveCone_coprod_extending_invariant_of_countable fun H_A _ H_B _ ↦
    exists_biPositiveCone_coprod_extending_invariant_of_countable_factors H_A H_B

/-- **Theorem 1.1**: if `(A, ≤)` and `(B, ≤)` are bi-ordered groups, then
`A ∗ B` admits a bi-invariant linear order extending both factor orders and simultaneously
invariant under the induced automorphism `f ∗ g` for every `f : A ≃*o A` and `g : B ≃*o B`. -/
theorem exists_biOrder_coprod_extending_invariant
    {A B : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A] [MulRightStrictMono A]
    [Group B] [LinearOrder B] [MulLeftStrictMono B] [MulRightStrictMono B] :
    ∃ l : LinearOrder (A ∗ B),
      @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      @MulRightStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) ∧
      (∀ (f : A ≃*o A) (g : B ≃*o B) (w₁ w₂ : A ∗ B),
        l.le (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₁)
          (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w₂) ↔ l.le w₁ w₂) := by
  obtain ⟨P, hP, hP_inl, hP_inr, hP_inv⟩ :=
    exists_biPositiveCone_coprod_extending_invariant (A := A) (B := B)
  refine ⟨hP.isLeftPositiveCone.linearOrder,
    hP.isLeftPositiveCone.mulLeftStrictMono,
    hP.mulRightStrictMono,
    fun a₁ a₂ ↦ ?_,
    fun b₁ b₂ ↦ ?_,
    fun f g w₁ w₂ ↦ ?_⟩
  · rw [hP.isLeftPositiveCone.linearOrder_le_iff, Monoid.Coprod.inl_injective.eq_iff,
      ← map_inv, ← map_mul, hP_inl, le_iff_eq_or_lt]
    exact or_congr_right ⟨fun h ↦ by simpa using mul_lt_mul_left h a₁,
      fun h ↦ by simpa using mul_lt_mul_left h a₁⁻¹⟩
  · rw [hP.isLeftPositiveCone.linearOrder_le_iff, Monoid.Coprod.inr_injective.eq_iff,
      ← map_inv, ← map_mul, hP_inr, le_iff_eq_or_lt]
    exact or_congr_right ⟨fun h ↦ by simpa using mul_lt_mul_left h b₁,
      fun h ↦ by simpa using mul_lt_mul_left h b₁⁻¹⟩
  · let φ : A ∗ B ≃* A ∗ B := MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)
    change hP.isLeftPositiveCone.linearOrder.le (φ w₁) (φ w₂) ↔
      hP.isLeftPositiveCone.linearOrder.le w₁ w₂
    rw [hP.isLeftPositiveCone.linearOrder_le_iff, hP.isLeftPositiveCone.linearOrder_le_iff,
      φ.injective.eq_iff, ← map_inv, ← map_mul]
    refine or_congr_right ?_
    change φ (w₁⁻¹ * w₂) ∈ P ↔ w₁⁻¹ * w₂ ∈ P
    rw [coprodCongr_eq_coprodMap]
    exact hP_inv f g (w₁⁻¹ * w₂)

/-- **Theorem 1.1 (`\label{teo main}`, fixed-automorphism form)**: for arbitrary bi-ordered
groups `(A, ≤)`, `(B, ≤)` and order-preserving automorphisms `f : A ≃*o A`, `g : B ≃*o B`,
there exists a bi-invariant linear order on `A ∗ B` extending the factor orders such that `f ∗ g`
is strictly monotone. -/
theorem exists_biOrder_coprod_extending_invariant_pair
    {A B : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A] [MulRightStrictMono A]
    [Group B] [LinearOrder B] [MulLeftStrictMono B] [MulRightStrictMono B]
    (f : A ≃*o A) (g : B ≃*o B) :
    ∃ l : LinearOrder (A ∗ B),
      @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      @MulRightStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) ∧
      @StrictMono (A ∗ B) (A ∗ B) l.toPreorder l.toPreorder
        (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)) := by
  obtain ⟨l, hL, hR, hinl, hinr, hinv⟩ :=
    exists_biOrder_coprod_extending_invariant (A := A) (B := B)
  refine ⟨l, hL, hR, hinl, hinr, fun w₁ w₂ hlt ↦ ?_⟩
  let _ := l
  exact lt_iff_not_ge.mpr fun hle ↦ lt_irrefl w₁ (hlt.trans_le ((hinv f g w₂ w₁).mp hle))

/-- **Vinogradov's Theorem**: the free product `A ∗ B` of two bi-orderable groups is
bi-orderable. -/
theorem isBiOrderable_coprod {A B : Type*} [Group A] [Group B]
    (hA : Group.IsBiOrderable A) (hB : Group.IsBiOrderable B) :
    Group.IsBiOrderable (A ∗ B) := by
  obtain ⟨lA, hAL, hAR⟩ := Group.isBiOrderable_iff.mp hA
  obtain ⟨lB, hBL, hBR⟩ := Group.isBiOrderable_iff.mp hB
  let _ := lA
  let _ := lB
  obtain ⟨l, hL, hR, -⟩ := exists_biOrder_coprod_extending_invariant (A := A) (B := B)
  exact Group.isBiOrderable_iff.mpr ⟨l, hL, hR⟩

private lemma countable_subgroup_closure_finset {G : Type*} [Group G] (F : Finset G) :
    Countable ↥(Subgroup.closure (F : Set G)) := by
  let eval : List (F × Bool) → G := fun l ↦
    List.prod (l.map fun p ↦ if p.2 then p.1.1 else p.1.1⁻¹)
  let K : Subgroup G :=
    { carrier := Set.range eval
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp [eval, List.map_append, List.prod_append]⟩
      one_mem' := ⟨[], by simp [eval]⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        refine ⟨(l.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
        induction l with
        | nil => simp [eval]
        | cons hd tl ih =>
          simp only [eval, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.prod_append] at ih ⊢
          rw [ih]
          cases hd.2 <;> simp }
  have hle : Subgroup.closure (F : Set G) ≤ K := Subgroup.closure_le K |>.mpr fun g hg ↦
    ⟨[(⟨g, hg⟩, true)], by simp [eval]⟩
  have hsurj : Function.Surjective
      (fun l : List (F × Bool) ↦
        let _ := Classical.propDecidable
        if h : eval l ∈ Subgroup.closure (F : Set G) then
          (⟨eval l, h⟩ : Subgroup.closure (F : Set G))
        else 1) := by
    rintro ⟨x, hx⟩
    obtain ⟨l, hl⟩ := hle hx
    refine ⟨l, ?_⟩
    dsimp only
    split_ifs with hmem
    · exact Subtype.ext hl
    · exact absurd (hl ▸ hx) hmem
  exact hsurj.countable

/-- **Passman's Theorem (Remark 1.2 & Corollary 3.5)**: the free product `A ∗ B` of two
left-orderable groups is left-orderable, proved by localizing each finite subset `F ⊆ (A ∗ B) \ {1}`
into a countable factor product `↥H_A ∗ ↥H_B` and applying `exists_leftOrder_coprod_extending`. -/
theorem isLeftOrderable_coprod {A B : Type*} [Group A] [Group B]
    (hA : Group.IsLeftOrderable A) (hB : Group.IsLeftOrderable B) :
    Group.IsLeftOrderable (A ∗ B) := by
  rw [Group.isLeftOrderable_iff_finset_subsemigroup]
  intro F h1_notMem
  let H : Subgroup (A ∗ B) := Subgroup.closure (F : Set (A ∗ B))
  have _ : Countable H := countable_subgroup_closure_finset F
  obtain ⟨H_A, H_B, hH_A, hH_B, hle⟩ := exists_countable_factor_subgroups_of_countable_coprod H
  have _ : Countable H_A := hH_A
  have _ : Countable H_B := hH_B
  obtain ⟨lA, hAL⟩ := Group.isLeftOrderable_iff.mp (hA.subgroup H_A)
  obtain ⟨lB, hBL⟩ := Group.isLeftOrderable_iff.mp (hB.subgroup H_B)
  let _ := lA
  let _ := lB
  obtain ⟨l, hL, -⟩ := exists_leftOrder_coprod_extending (A := ↥H_A) (B := ↥H_B)
  let _ := l
  let ι : ↥H_A ∗ ↥H_B →* A ∗ B := Monoid.Coprod.map H_A.subtype H_B.subtype
  have hι_inj : Injective ι :=
    coprodMap_injective H_A.subtype_injective H_B.subtype_injective
  let P_H : Subsemigroup (↥H_A ∗ ↥H_B) :=
    { carrier := {u : ↥H_A ∗ ↥H_B | (1 : ↥H_A ∗ ↥H_B) < u}
      mul_mem' := fun {u₁ u₂} hu₁ hu₂ ↦
        lt_trans hu₁ (by simpa [mul_one] using hL.elim u₁ hu₂) }
  refine ⟨P_H.map ι, ?_, fun w hw ↦ ?_⟩
  · rintro ⟨u, hu, heq⟩
    have hu1 : u = 1 := hι_inj (heq.trans (map_one ι).symm)
    subst hu1
    exact lt_irrefl (1 : ↥H_A ∗ ↥H_B) hu
  · obtain ⟨u, hu_eq⟩ := hle (Subgroup.subset_closure hw)
    have hu1 : u ≠ 1 := fun h ↦ h1_notMem (by rw [h, map_one] at hu_eq; rwa [← hu_eq] at hw)
    rcases lt_trichotomy (1 : ↥H_A ∗ ↥H_B) u with hpos | heq1 | hneg
    · exact Or.inl ⟨u, hpos, hu_eq⟩
    · exact absurd heq1.symm hu1
    · refine Or.inr ⟨u⁻¹, ?_, ?_⟩
      · change (1 : ↥H_A ∗ ↥H_B) < u⁻¹
        simpa [mul_inv_cancel] using hL.elim u⁻¹ hneg
      · dsimp only [ι]
        rw [map_inv]
        exact congrArg Inv.inv hu_eq

end MainResults

/-! ### Intended-domain non-vacuity witnesses -/

section NonVacuity

@[instance_reducible]
private def heisenbergLexLinearOrder (R : Type*) [LinearOrder R] :
    LinearOrder (TauCeti.HeisenbergGroup R) :=
  LinearOrder.lift' TauCeti.HeisenbergGroup.toLexTriple
    TauCeti.HeisenbergGroup.toLexTriple_injective

private lemma heisenbergLex_mulLeftStrictMono (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    @MulLeftStrictMono (TauCeti.HeisenbergGroup R) _ (heisenbergLexLinearOrder R).toLT := by
  let _ := heisenbergLexLinearOrder R
  refine ⟨fun c a b hab ↦ ?_⟩
  change (c * a).toLexTriple < (c * b).toLexTriple
  change a.toLexTriple < b.toLexTriple at hab
  simp only [TauCeti.HeisenbergGroup.toLexTriple_apply, Prod.Lex.toLex_lt_toLex,
    TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z] at hab ⊢
  rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
  · exact Or.inl ((add_lt_add_iff_left c.x).mpr hx)
  · exact Or.inr ⟨congrArg (c.x + ·) hx, Or.inl ((add_lt_add_iff_left c.y).mpr hy)⟩
  · exact Or.inr ⟨congrArg (c.x + ·) hx, Or.inr ⟨congrArg (c.y + ·) hy,
      hy ▸ (add_lt_add_iff_right (c.x * b.y)).mpr ((add_lt_add_iff_left c.z).mpr hz)⟩⟩

private lemma heisenbergLex_mulRightStrictMono (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    @MulRightStrictMono (TauCeti.HeisenbergGroup R) _ (heisenbergLexLinearOrder R).toLT := by
  let _ := heisenbergLexLinearOrder R
  refine ⟨fun c a b hab ↦ ?_⟩
  change (a * c).toLexTriple < (b * c).toLexTriple
  change a.toLexTriple < b.toLexTriple at hab
  simp only [TauCeti.HeisenbergGroup.toLexTriple_apply, Prod.Lex.toLex_lt_toLex,
    TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z] at hab ⊢
  rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
  · exact Or.inl ((add_lt_add_iff_right c.x).mpr hx)
  · exact Or.inr ⟨congrArg (· + c.x) hx, Or.inl ((add_lt_add_iff_right c.y).mpr hy)⟩
  · exact Or.inr ⟨congrArg (· + c.x) hx, Or.inr ⟨congrArg (· + c.y) hy,
      hx ▸ (add_lt_add_iff_right (b.x * c.y)).mpr ((add_lt_add_iff_right c.z).mpr hz)⟩⟩

private def heisenbergScaleMulEquiv (R : Type*) [Field R] [CharZero R] :
    TauCeti.HeisenbergGroup R ≃* TauCeti.HeisenbergGroup R where
  toFun a := ⟨2 * a.x, 3 * a.y, 6 * a.z⟩
  invFun a := ⟨a.x / 2, a.y / 3, a.z / 6⟩
  left_inv a := TauCeti.HeisenbergGroup.ext (by ring) (by ring) (by ring)
  right_inv a := TauCeti.HeisenbergGroup.ext (by ring) (by ring) (by ring)
  map_mul' a b := by
    refine TauCeti.HeisenbergGroup.ext ?_ ?_ ?_
    · simp only [TauCeti.HeisenbergGroup.mul_x]; ring
    · simp only [TauCeti.HeisenbergGroup.mul_y]; ring
    · simp only [TauCeti.HeisenbergGroup.mul_z]; ring

private lemma heisenbergScale_le_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : TauCeti.HeisenbergGroup R) :
    (heisenbergLexLinearOrder R).le (heisenbergScaleMulEquiv R a) (heisenbergScaleMulEquiv R b) ↔
      (heisenbergLexLinearOrder R).le a b := by
  let _ := heisenbergLexLinearOrder R
  change (heisenbergScaleMulEquiv R a).toLexTriple ≤
    (heisenbergScaleMulEquiv R b).toLexTriple ↔ a.toLexTriple ≤ b.toLexTriple
  simp only [TauCeti.HeisenbergGroup.toLexTriple_apply, Prod.Lex.toLex_le_toLex,
    heisenbergScaleMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  have h2 : (0 : R) < 2 := by positivity
  have h3 : (0 : R) < 3 := by positivity
  have h6 : (0 : R) < 6 := by positivity
  simp only [mul_lt_mul_iff_right₀ h2, mul_lt_mul_iff_right₀ h3,
    mul_le_mul_iff_right₀ h6, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false]

private lemma heisenbergLex_le_iff (R : Type*) [LinearOrder R]
    (a b : TauCeti.HeisenbergGroup R) :
    (heisenbergLexLinearOrder R).le a b ↔ a.toLexTriple ≤ b.toLexTriple :=
  Iff.rfl

private def mulScaleOrderIso (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Multiplicative R ≃*o Multiplicative R where
  toFun x := .ofAdd (2 * x.toAdd)
  invFun x := .ofAdd (x.toAdd / 2)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    simp [mul_div_cancel_left₀ _ (two_ne_zero : (2 : R) ≠ 0)]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    simp [mul_div_cancel₀ _ (two_ne_zero : (2 : R) ≠ 0)]
  map_mul' x y := by simp [mul_add]
  map_le_map_iff' {x y} := by
    change (2 * x.toAdd : R) ≤ 2 * y.toAdd ↔ x.toAdd ≤ y.toAdd
    exact mul_le_mul_iff_right₀ (by positivity : (0 : R) < 2)

/-- **Intended-domain non-vacuity for Theorem 3.1**: on the countable
non-abelian bi-ordered group `A = TauCeti.HeisenbergGroup ℚ` and countable bi-ordered group
`B = Multiplicative ℚ`, there exist a bi-order on `A ∗ B` and non-trivial outer
order-automorphisms `f : A ≃*o A` and `g : B ≃*o B` satisfying all conclusions of Theorem 3.1. -/
theorem nonvacuity_countable_heisenberg_rat_coprod :
    ∃ (lA : LinearOrder (TauCeti.HeisenbergGroup ℚ)),
      @MulLeftStrictMono _ _ lA.toLT ∧ @MulRightStrictMono _ _ lA.toLT ∧
      ∃ l : LinearOrder (TauCeti.HeisenbergGroup ℚ ∗ Multiplicative ℚ),
        let _ := lA
        ∃ (f : TauCeti.HeisenbergGroup ℚ ≃*o TauCeti.HeisenbergGroup ℚ)
          (g : Multiplicative ℚ ≃*o Multiplicative ℚ),
          @MulLeftStrictMono _ _ l.toLT ∧ @MulRightStrictMono _ _ l.toLT ∧
          ¬ Group.IsCommTransitive (TauCeti.HeisenbergGroup ℚ) ∧
          (f : TauCeti.HeisenbergGroup ℚ → TauCeti.HeisenbergGroup ℚ) ≠ id ∧
          (g : Multiplicative ℚ → Multiplicative ℚ) ≠ id ∧
          l.lt 1 (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genZ) ∧
          l.lt (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genY)
            (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genX) ∧
          l.lt 1 (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℚ))) ∧
          (∀ w₁ w₂, l.le (MulEquiv.coprodCongr (f : _ ≃* _) (g : _ ≃* _) w₁)
            (MulEquiv.coprodCongr (f : _ ≃* _) (g : _ ≃* _) w₂) ↔ l.le w₁ w₂) := by
  let lA := heisenbergLexLinearOrder ℚ
  let _ := lA
  have hAL := heisenbergLex_mulLeftStrictMono ℚ
  have hAR := heisenbergLex_mulRightStrictMono ℚ
  have _ : Countable (TauCeti.HeisenbergGroup ℚ) :=
    TauCeti.HeisenbergGroup.equivProd.injective.countable
  have _ : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  obtain ⟨l, hL, hR, hinl, hinr, hinv⟩ :=
    exists_biOrder_coprod_extending_invariant_of_countable
      (A := TauCeti.HeisenbergGroup ℚ) (B := Multiplicative ℚ)
  let _ := l
  let f : TauCeti.HeisenbergGroup ℚ ≃*o TauCeti.HeisenbergGroup ℚ :=
    { toMulEquiv := heisenbergScaleMulEquiv ℚ
      map_le_map_iff' := heisenbergScale_le_iff ℚ _ _ }
  let g := mulScaleOrderIso ℚ
  refine ⟨lA, hAL, hAR, l, f, g, hL, hR, TauCeti.HeisenbergGroup.not_isCommTransitive, ?_, ?_,
    ?_, ?_, ?_, fun w₁ w₂ ↦ hinv f g w₁ w₂⟩
  · intro hf
    have h1 := congrArg TauCeti.HeisenbergGroup.x (congrFun hf TauCeti.HeisenbergGroup.genX)
    norm_num [f, heisenbergScaleMulEquiv] at h1
  · intro hg
    have h1 := congrArg Multiplicative.toAdd (congrFun hg (Multiplicative.ofAdd (1 : ℚ)))
    norm_num [g, mulScaleOrderIso] at h1
  · rw [← map_one (Monoid.Coprod.inl : TauCeti.HeisenbergGroup ℚ →* _)]
    refine lt_iff_le_and_ne.mpr ⟨(hinl 1 _).mpr ?_, fun h ↦ ?_⟩
    · rw [show lA.le 1 TauCeti.HeisenbergGroup.genZ ↔
        (1 : TauCeti.HeisenbergGroup ℚ).toLexTriple ≤
          TauCeti.HeisenbergGroup.genZ.toLexTriple from heisenbergLex_le_iff ℚ _ _]
      simp [Prod.Lex.toLex_le_toLex]
    · have hz := congrArg TauCeti.HeisenbergGroup.z (Monoid.Coprod.inl_injective h)
      norm_num at hz
  · refine lt_iff_le_and_ne.mpr ⟨(hinl _ _).mpr ?_, fun h ↦ ?_⟩
    · rw [show lA.le TauCeti.HeisenbergGroup.genY TauCeti.HeisenbergGroup.genX ↔
        TauCeti.HeisenbergGroup.genY.toLexTriple ≤
          TauCeti.HeisenbergGroup.genX.toLexTriple from heisenbergLex_le_iff ℚ _ _]
      simp [Prod.Lex.toLex_le_toLex]
    · have hx := congrArg TauCeti.HeisenbergGroup.x (Monoid.Coprod.inl_injective h)
      norm_num at hx
  · rw [← map_one (Monoid.Coprod.inr : Multiplicative ℚ →* _)]
    refine lt_iff_le_and_ne.mpr ⟨(hinr 1 _).mpr ?_, fun h ↦ ?_⟩
    · change (0 : ℚ) ≤ 1
      norm_num
    · have h1 := congrArg Multiplicative.toAdd (Monoid.Coprod.inr_injective h)
      norm_num at h1

/-- **Intended-domain non-vacuity for Theorem 1.1**: on the uncountable
non-abelian bi-ordered group `A = TauCeti.HeisenbergGroup ℝ` and uncountable bi-ordered group
`B = Multiplicative ℝ`, there exist a bi-order on `A ∗ B` and non-trivial outer
order-automorphisms `f : A ≃*o A` and `g : B ≃*o B` satisfying all conclusions of Theorem 1.1. -/
theorem nonvacuity_heisenberg_real_coprod :
    ∃ (lA : LinearOrder (TauCeti.HeisenbergGroup ℝ)),
      @MulLeftStrictMono _ _ lA.toLT ∧ @MulRightStrictMono _ _ lA.toLT ∧
      ∃ l : LinearOrder (TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ),
        let _ := lA
        ∃ (f : TauCeti.HeisenbergGroup ℝ ≃*o TauCeti.HeisenbergGroup ℝ)
          (g : Multiplicative ℝ ≃*o Multiplicative ℝ),
          @MulLeftStrictMono _ _ l.toLT ∧ @MulRightStrictMono _ _ l.toLT ∧
          ¬ Group.IsCommTransitive (TauCeti.HeisenbergGroup ℝ) ∧
          (f : TauCeti.HeisenbergGroup ℝ → TauCeti.HeisenbergGroup ℝ) ≠ id ∧
          (g : Multiplicative ℝ → Multiplicative ℝ) ≠ id ∧
          l.lt 1 (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genZ) ∧
          l.lt (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genY)
            (Monoid.Coprod.inl TauCeti.HeisenbergGroup.genX) ∧
          l.lt 1 (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℝ))) ∧
          (∀ w₁ w₂, l.le (MulEquiv.coprodCongr (f : _ ≃* _) (g : _ ≃* _) w₁)
            (MulEquiv.coprodCongr (f : _ ≃* _) (g : _ ≃* _) w₂) ↔ l.le w₁ w₂) := by
  let lA := heisenbergLexLinearOrder ℝ
  let _ := lA
  have hAL := heisenbergLex_mulLeftStrictMono ℝ
  have hAR := heisenbergLex_mulRightStrictMono ℝ
  obtain ⟨l, hL, hR, hinl, hinr, hinv⟩ :=
    exists_biOrder_coprod_extending_invariant
      (A := TauCeti.HeisenbergGroup ℝ) (B := Multiplicative ℝ)
  let _ := l
  let f : TauCeti.HeisenbergGroup ℝ ≃*o TauCeti.HeisenbergGroup ℝ :=
    { toMulEquiv := heisenbergScaleMulEquiv ℝ
      map_le_map_iff' := heisenbergScale_le_iff ℝ _ _ }
  let g := mulScaleOrderIso ℝ
  refine ⟨lA, hAL, hAR, l, f, g, hL, hR, TauCeti.HeisenbergGroup.not_isCommTransitive, ?_, ?_,
    ?_, ?_, ?_, fun w₁ w₂ ↦ hinv f g w₁ w₂⟩
  · intro hf
    have h1 := congrArg TauCeti.HeisenbergGroup.x (congrFun hf TauCeti.HeisenbergGroup.genX)
    norm_num [f, heisenbergScaleMulEquiv] at h1
  · intro hg
    have h1 := congrArg Multiplicative.toAdd (congrFun hg (Multiplicative.ofAdd (1 : ℝ)))
    norm_num [g, mulScaleOrderIso] at h1
  · rw [← map_one (Monoid.Coprod.inl : TauCeti.HeisenbergGroup ℝ →* _)]
    refine lt_iff_le_and_ne.mpr ⟨(hinl 1 _).mpr ?_, fun h ↦ ?_⟩
    · rw [show lA.le 1 TauCeti.HeisenbergGroup.genZ ↔
        (1 : TauCeti.HeisenbergGroup ℝ).toLexTriple ≤
          TauCeti.HeisenbergGroup.genZ.toLexTriple from heisenbergLex_le_iff ℝ _ _]
      simp [Prod.Lex.toLex_le_toLex]
    · have hz := congrArg TauCeti.HeisenbergGroup.z (Monoid.Coprod.inl_injective h)
      norm_num at hz
  · refine lt_iff_le_and_ne.mpr ⟨(hinl _ _).mpr ?_, fun h ↦ ?_⟩
    · rw [show lA.le TauCeti.HeisenbergGroup.genY TauCeti.HeisenbergGroup.genX ↔
        TauCeti.HeisenbergGroup.genY.toLexTriple ≤
          TauCeti.HeisenbergGroup.genX.toLexTriple from heisenbergLex_le_iff ℝ _ _]
      simp [Prod.Lex.toLex_le_toLex]
    · have hx := congrArg TauCeti.HeisenbergGroup.x (Monoid.Coprod.inl_injective h)
      norm_num at hx
  · rw [← map_one (Monoid.Coprod.inr : Multiplicative ℝ →* _)]
    refine lt_iff_le_and_ne.mpr ⟨(hinr 1 _).mpr ?_, fun h ↦ ?_⟩
    · change (0 : ℝ) ≤ 1
      norm_num
    · have h1 := congrArg Multiplicative.toAdd (Monoid.Coprod.inr_injective h)
      norm_num at h1

/-- Non-vacuity of Vinogradov's theorem on non-abelian countable and uncountable free products. -/
theorem nonvacuity_isBiOrderable_heisenberg_coprod :
    Group.IsBiOrderable (TauCeti.HeisenbergGroup ℤ ∗ Multiplicative ℤ) ∧
    Group.IsBiOrderable (TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ) :=
  ⟨isBiOrderable_coprod TauCeti.HeisenbergGroup.isBiOrderable
      Group.isBiOrderable_multiplicative_int,
    isBiOrderable_coprod TauCeti.HeisenbergGroup.isBiOrderable
      (Group.isBiOrderable_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩)⟩

end NonVacuity

end Papers.arxiv_2606_13838

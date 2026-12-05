module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, "From
   Lie--Rinehart Algebras to $F$-Manifold Algebras", arXiv:2608.12802 (v1),
   https://arxiv.org/abs/2608.12802v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Papers.arxiv_2608_12802.Construction
public import Papers.arxiv_2608_12802.SymmetricPoisson

import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# First-Order and Higher Truncations of Symmetric Poisson Algebras

This module compares the direct-sum $F$-manifold algebra `FManifoldCarrier A L` associated to a
Lie--Rinehart algebra `(A, L)` with quotients of the symmetric Poisson algebra
`SymmetricAlgebra A L` by powers of the positive-degree ideal `posDegIdeal A L`, and extracts the
associated Lie--Rinehart and $F$-manifold structures from degree-`-1` graded Poisson algebras.

## Main declarations

- **First-order truncation**:
  `quotientPosDegIdealSqAlgEquiv`, `quotientPosDegIdealSqAlgEquiv_mk`,
  `quotientPosDegIdealSqAlgEquiv_symm_apply`, `quotientPosDegIdealSqAlgEquiv_symm_mk`,
  `isPoissonIdeal_posDegIdeal_sq_iff`, `isPoissonIdeal_posDegIdeal_sq_iff_anchor`,
  `isPoissonIdeal_posDegIdeal_sq_iff_isPoissonBracket`.
- **Higher truncations and non-Poisson quotient criterion**:
  `linearPoissonBracket_prod_algebraMap`, `isPoissonIdeal_posDegIdeal_pow_iff`,
  `contractionMap_injective_of_pos_rank`,
  `contractionMap_lieRinehartDiff_eq_zero_iff_anchor_eq_zero`,
  `isPoissonIdeal_posDegIdeal_pow_iff_anchor_eq_zero`,
  `not_isPoissonIdeal_posDegIdeal_pow_of_anchor_ne_zero`.
- **Degree-`-1` graded Poisson algebras**:
  `instModuleGradeZeroGradeOne`, `instIsScalarTowerGradeZeroGradeOne`,
  `gradedLieRinehartStructure`, `gradedLieRinehartStructure_anchor_apply`,
  `gradedLieRinehartStructure_bracket_apply`, `semidirectBracket_gradedLieRinehartStructure`.

## Source correspondence

From `From_Lie-Rinehart_Algebras_to_F-Manifold_Algebras_final.tex`
(Section 3, `sec:ideal`):
- `\label{thm:first-order-truncation}`: `quotientPosDegIdealSqAlgEquiv`,
  `quotientPosDegIdealSqAlgEquiv_mk`, `quotientPosDegIdealSqAlgEquiv_symm_apply`,
  `quotientPosDegIdealSqAlgEquiv_symm_mk`, `isPoissonIdeal_posDegIdeal_sq_iff`,
  `isPoissonIdeal_posDegIdeal_sq_iff_anchor`, `isPoissonIdeal_posDegIdeal_sq_iff_isPoissonBracket`.
- `\label{prop:higher-truncations}`: `linearPoissonBracket_prod_algebraMap`,
  `isPoissonIdeal_posDegIdeal_pow_iff`, `contractionMap_injective_of_pos_rank`,
  `contractionMap_lieRinehartDiff_eq_zero_iff_anchor_eq_zero`,
  `isPoissonIdeal_posDegIdeal_pow_iff_anchor_eq_zero`.
- `\label{rem:coisotropic-not-poisson}` (non-Poisson quotient criterion):
  `not_isPoissonIdeal_posDegIdeal_pow_of_anchor_ne_zero`.
- `\label{rem:graded-poisson}`: `gradedLieRinehartStructure`,
  `semidirectBracket_gradedLieRinehartStructure`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2608_12802

/-! ### 1. First-Order Truncation `Sym_A(L) / I^2 ≃ A ⊕ L` -/

section FirstOrderTruncation

/-- Canonical `A`-algebra isomorphism identifying the first-order truncation
`SymmetricAlgebra A L ⧸ posDegIdeal A L ^ 2` with the square-zero extension
`FManifoldCarrier A L`. -/
noncomputable def quotientPosDegIdealSqAlgEquiv
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    (SymmetricAlgebra A L ⧸ posDegIdeal A L ^ 2) ≃ₐ[A] FManifoldCarrier A L :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (posDegIdeal A L ^ 2)
      (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L))
      (fun w hw ↦ by
        have hfst : ∀ z ∈ posDegIdeal A L,
            (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L) z).fst = 0 := by
          intro z hz
          rw [posDegIdeal_eq_span_ι] at hz
          induction hz using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨X, rfl⟩ := hx
            simp
          | zero => simp
          | add x y _ _ ihx ihy => simp [ihx, ihy]
          | smul p x _ ihx => simp [smul_eq_mul, ihx]
        rw [pow_two] at hw
        refine Submodule.mul_induction_on hw (fun x hx y hy ↦ ?_) (fun u v hu hv ↦ ?_)
        · rw [map_mul]
          ext
          · simp [hfst x hx, hfst y hy]
          · simp [hfst x hx, hfst y hy]
        · rw [map_add, hu, hv, add_zero]))
    { toFun := fun x ↦ Ideal.Quotient.mk (posDegIdeal A L ^ 2)
        (algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change Ideal.Quotient.mk (posDegIdeal A L ^ 2)
            (algebraMap A (SymmetricAlgebra A L) (x.fst * y.fst) +
              SymmetricAlgebra.ι A L (x.fst • y.snd + y.fst • x.snd)) =
          Ideal.Quotient.mk (posDegIdeal A L ^ 2)
            ((algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd) *
              (algebraMap A (SymmetricAlgebra A L) y.fst + SymmetricAlgebra.ι A L y.snd))
        rw [Ideal.Quotient.eq]
        have hdiff :
            (algebraMap A (SymmetricAlgebra A L) (x.fst * y.fst) +
                SymmetricAlgebra.ι A L (x.fst • y.snd + y.fst • x.snd)) -
              (algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd) *
                (algebraMap A (SymmetricAlgebra A L) y.fst + SymmetricAlgebra.ι A L y.snd) =
              -(SymmetricAlgebra.ι A L x.snd * SymmetricAlgebra.ι A L y.snd) := by
          simp only [map_mul, map_add, map_smul, Algebra.smul_def]
          ring
        rw [hdiff, pow_two]
        refine (posDegIdeal A L * posDegIdeal A L).neg_mem (Ideal.mul_mem_mul ?_ ?_)
        · rw [posDegIdeal_eq_span_ι]
          exact Ideal.subset_span ⟨x.snd, rfl⟩
        · rw [posDegIdeal_eq_span_ι]
          exact Ideal.subset_span ⟨y.snd, rfl⟩
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [FManifoldCarrier.add_fst, FManifoldCarrier.add_snd, map_add]
        abel
      commutes' := fun a ↦ by
        simp only [FManifoldCarrier.algebraMap_apply, map_zero, add_zero]
        rfl }
    (by
      ext x
      · simp only [AlgHom.coe_comp, AlgHom.coe_mk, Function.comp_apply, AlgHom.id_apply]
        change (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L)
            (algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd)).fst =
          x.fst
        simp
      · simp only [AlgHom.coe_comp, AlgHom.coe_mk, Function.comp_apply, AlgHom.id_apply]
        change (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L)
            (algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd)).snd =
          x.snd
        simp)
    (by
      refine Ideal.Quotient.algHom_ext A (SymmetricAlgebra.algHom_ext (LinearMap.ext fun X ↦ ?_))
      change Ideal.Quotient.mk (posDegIdeal A L ^ 2)
          (algebraMap A (SymmetricAlgebra A L)
            (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L)
              (SymmetricAlgebra.ι A L X)).fst +
           SymmetricAlgebra.ι A L
            (SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L)
              (SymmetricAlgebra.ι A L X)).snd) =
        Ideal.Quotient.mk (posDegIdeal A L ^ 2) (SymmetricAlgebra.ι A L X)
      rw [SymmetricAlgebra.lift_ι_apply]
      simp)

/-- Evaluation of `quotientPosDegIdealSqAlgEquiv A L` on a quotient coset. -/
@[simp, grind =]
theorem quotientPosDegIdealSqAlgEquiv_mk
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (p : SymmetricAlgebra A L) :
    quotientPosDegIdealSqAlgEquiv A L (Ideal.Quotient.mk (posDegIdeal A L ^ 2) p) =
      SymmetricAlgebra.lift (FManifoldCarrier.inrLinearMap A L) p :=
  rfl

/-- Evaluation of `(quotientPosDegIdealSqAlgEquiv A L).symm` on an element of
`FManifoldCarrier A L`. -/
@[simp, grind =]
theorem quotientPosDegIdealSqAlgEquiv_symm_apply
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (x : FManifoldCarrier A L) :
    (quotientPosDegIdealSqAlgEquiv A L).symm x =
      Ideal.Quotient.mk (posDegIdeal A L ^ 2)
        (algebraMap A (SymmetricAlgebra A L) x.fst + SymmetricAlgebra.ι A L x.snd) :=
  rfl

/-- Evaluation of `(quotientPosDegIdealSqAlgEquiv A L).symm` on a pair `⟨a, X⟩`. -/
@[simp, grind =]
theorem quotientPosDegIdealSqAlgEquiv_symm_mk
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (a : A) (X : L) :
    (quotientPosDegIdealSqAlgEquiv A L).symm ⟨a, X⟩ =
      Ideal.Quotient.mk (posDegIdeal A L ^ 2)
        (algebraMap A (SymmetricAlgebra A L) a + SymmetricAlgebra.ι A L X) :=
  rfl

end FirstOrderTruncation

/-! ### 2. Higher Truncations, Contraction Maps, and Poisson Ideal Criteria -/

section HigherTruncations

private lemma linearPoissonBracket_finset_prod_algebraMap
    {R A L ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L] [DecidableEq ι]
    (S : LieRinehartStructure R A L) (s : Finset ι) (X : ι → L) (a : A) :
    linearPoissonBracket S (∏ i ∈ s, SymmetricAlgebra.ι A L (X i))
        (algebraMap A (SymmetricAlgebra A L) a) =
      ∑ i ∈ s, S.anchor (X i) a • ∏ j ∈ s.erase i, SymmetricAlgebra.ι A L (X j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [← map_one (algebraMap A (SymmetricAlgebra A L)),
      linearPoissonBracket_algebraMap_algebraMap]
  | @insert b s hb ih =>
    have hsmul :
        algebraMap A (SymmetricAlgebra A L) (S.anchor (X b) a) *
            ∏ x ∈ s, SymmetricAlgebra.ι A L (X x) =
          S.anchor (X b) a • ∏ x ∈ s, SymmetricAlgebra.ι A L (X x) :=
      (Algebra.smul_def _ _).symm
    rw [Finset.prod_insert hb, (isPoissonBracket_linearPoissonBracket S).leibniz_left,
      linearPoissonBracket_ι_algebraMap, ih, Finset.sum_insert hb, Finset.erase_insert hb,
      hsmul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hbi : b ≠ i := (ne_of_mem_of_not_mem hi hb).symm
    have herase : ((insert b s).erase i).erase b = s.erase i := by
      ext x
      by_cases hxb : x = b <;> simp [hxb, hb]
    rw [mul_smul_comm, ← Finset.mul_prod_erase ((insert b s).erase i)
        (fun j ↦ SymmetricAlgebra.ι A L (X j))
        (Finset.mem_erase.mpr ⟨hbi, Finset.mem_insert_self b s⟩),
      herase]

/-- The linear Poisson bracket `{X_1 ⋯ X_n, a}` in `SymmetricAlgebra A L` equals the contraction
`j_n(d_L a)(X_1 ⋯ X_n)`. -/
theorem linearPoissonBracket_prod_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (n : ℕ) (X : Fin n → L) (a : A) :
    linearPoissonBracket S (∏ i : Fin n, SymmetricAlgebra.ι A L (X i))
        (algebraMap A (SymmetricAlgebra A L) a) =
      (contractionMap A L n (lieRinehartDiff S a)
        ⟨∏ i : Fin n, SymmetricAlgebra.ι A L (X i),
          prod_ι_mem_homogeneousSubmodule n X⟩ : SymmetricAlgebra A L) := by
  rw [contractionMap_prod]
  simpa only [lieRinehartDiff_apply] using
    linearPoissonBracket_finset_prod_algebraMap S Finset.univ X a

private lemma list_map_prod_eq_fin_prod
    {M : Type*} [CommMonoid M] {α : Type*} (f : α → M) (l : List α) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i.1] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.length_cons, Fin.prod_univ_succ]
    rfl

private lemma linearPoissonBracket_algebraMap_smul
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a b : A) (g : SymmetricAlgebra A L) :
    linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) (b • g) =
      b • linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) g := by
  rw [Algebra.smul_def, (isPoissonBracket_linearPoissonBracket S).leibniz_right,
    linearPoissonBracket_algebraMap_algebraMap, zero_mul, zero_add, ← Algebra.smul_def]

/-- For `n ≥ 1`, `posDegIdeal A L ^ n` is a Poisson ideal of `SymmetricAlgebra A L` if and only
if `contractionMap A L n (lieRinehartDiff S a) = 0` for every `a : A`. -/
theorem isPoissonIdeal_posDegIdeal_pow_iff
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) {n : ℕ} (hn : 1 ≤ n) :
    (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ n) ↔
      ∀ a : A, contractionMap A L n (lieRinehartDiff S a) = 0 := by
  have hP := isPoissonBracket_linearPoissonBracket S
  rw [LinearMap.isPoissonIdeal_iff]
  refine ⟨fun hI a ↦ ?_, fun hc f ↦ ?_⟩
  · ext p
    rcases p with ⟨p, hp⟩
    change (contractionMap A L n (lieRinehartDiff S a) ⟨p, hp⟩ : SymmetricAlgebra A L) = 0
    have hp_span : p ∈ Submodule.span A
        {q | ∃ l : List L, l.length = n ∧ (l.map (SymmetricAlgebra.ι A L)).prod = q} := by
      rwa [← TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span]
    have hmain : ∀ u, u ∈ Submodule.span A
          {q | ∃ l : List L, l.length = n ∧ (l.map (SymmetricAlgebra.ι A L)).prod = q} →
        ∀ hu : u ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n,
          (contractionMap A L n (lieRinehartDiff S a) ⟨u, hu⟩ : SymmetricAlgebra A L) = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ (fun _ ↦ by simp)
        (fun x y hx hy ihx ihy hxy ↦ ?_) (fun b x hx ihx hbx ↦ ?_) hu
      · rintro _ ⟨l, rfl, rfl⟩ hu'
        set X : Fin l.length → L := fun i ↦ l[i.1]
        have hsub : (⟨(l.map (SymmetricAlgebra.ι A L)).prod, hu'⟩ :
            TauCeti.SymmetricAlgebra.homogeneousSubmodule A L l.length) =
            ⟨∏ i : Fin l.length, SymmetricAlgebra.ι A L (X i),
              prod_ι_mem_homogeneousSubmodule l.length X⟩ :=
          Subtype.ext (list_map_prod_eq_fin_prod _ l)
        rw [hsub, ← linearPoissonBracket_prod_algebraMap S l.length X a, hP.skew, neg_eq_zero]
        have hmem_pow :
            (∏ i : Fin l.length, SymmetricAlgebra.ι A L (X i)) ∈ posDegIdeal A L ^ l.length :=
          homogeneousSubmodule_le_posDegIdeal_pow le_rfl (prod_ι_mem_homogeneousSubmodule _ X)
        have hbr_pow :
            linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
              (∏ i : Fin l.length, SymmetricAlgebra.ι A L (X i)) ∈
              posDegIdeal A L ^ l.length :=
          hI _ _ hmem_pow
        have hbr_deg :
            linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
                (∏ i : Fin l.length, SymmetricAlgebra.ι A L (X i)) ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (l.length - 1) := by
          simpa only [zero_add] using
            linearPoissonBracket_mem_homogeneousSubmodule S (SetLike.algebraMap_mem_graded _ a)
              (prod_ι_mem_homogeneousSubmodule l.length X)
        have hlt : l.length - 1 < l.length := Nat.sub_lt hn Nat.zero_lt_one
        have hdec := (mem_posDegIdeal_pow_iff_decompose l.length _).mp hbr_pow (l.length - 1) hlt
        rwa [DirectSum.decompose_of_mem_same _ hbr_deg] at hdec
      · have hx' : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L n) x).mpr hx
        have hy' : y ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L n) y).mpr hy
        have hadd : (⟨x + y, hxy⟩ :
            TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [hadd, map_add, Submodule.coe_add, ihx hx', ihy hy', add_zero]
      · have hx' : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L n) x).mpr hx
        have hsmul : (⟨b • x, hbx⟩ :
            TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n) = b • ⟨x, hx'⟩ := rfl
        rw [hsmul, map_smul, SetLike.val_smul, ihx hx', smul_zero]
    exact hmain p hp_span hp
  · have hf_mem : f ∈ hP.poissonIdealizer (posDegIdeal A L ^ n) := by
      induction f using SymmetricAlgebra.induction with
      | algebraMap a =>
        rw [hP.mem_poissonIdealizer_iff]
        intro g hg
        have hg' : g ∈ (posDegIdeal A L ^ n).restrictScalars A := hg
        rw [posDegIdeal_pow_eq_iSup] at hg'
        refine Submodule.iSup_induction _ (motive := fun g ↦
          linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) g ∈ posDegIdeal A L ^ n)
          hg' (fun m x hx ↦ Submodule.iSup_induction _ (motive := fun x ↦
            linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) x ∈ posDegIdeal A L ^ n)
            hx (fun hm x hx ↦ ?_) (by simp) (fun u v hu hv ↦ ?_))
          (by simp) (fun u v hu hv ↦ ?_)
        · rcases eq_or_lt_of_le hm with rfl | hlt
          · rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hx
            refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_)
              (fun b u _ hu ↦ ?_) hx
            · rintro _ ⟨l, rfl, rfl⟩
              rw [list_map_prod_eq_fin_prod]
              set X : Fin l.length → L := fun i ↦ l[i.1]
              rw [hP.skew, linearPoissonBracket_prod_algebraMap, hc a, LinearMap.zero_apply,
                ZeroMemClass.coe_zero, neg_zero]
              exact Ideal.zero_mem _
            · rw [map_add]
              exact Ideal.add_mem _ hu hv
            · rw [linearPoissonBracket_algebraMap_smul, Algebra.smul_def]
              exact Ideal.mul_mem_left _ _ hu
          · have hdeg :
                linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) x ∈
                  TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (0 + m - 1) :=
              linearPoissonBracket_mem_homogeneousSubmodule S (SetLike.algebraMap_mem_graded _ a) hx
            have hle : n ≤ 0 + m - 1 := by omega
            exact homogeneousSubmodule_le_posDegIdeal_pow hle hdeg
        · rw [map_add]
          exact Ideal.add_mem _ hu hv
        · rw [map_add]
          exact Ideal.add_mem _ hu hv
      | ι X =>
        rw [hP.mem_poissonIdealizer_iff]
        intro g hg
        have hg' : g ∈ (posDegIdeal A L ^ n).restrictScalars A := hg
        rw [posDegIdeal_pow_eq_iSup] at hg'
        refine Submodule.iSup_induction _ (motive := fun g ↦
          linearPoissonBracket S (SymmetricAlgebra.ι A L X) g ∈ posDegIdeal A L ^ n)
          hg' (fun m x hx ↦ Submodule.iSup_induction _ (motive := fun x ↦
            linearPoissonBracket S (SymmetricAlgebra.ι A L X) x ∈ posDegIdeal A L ^ n)
            hx (fun hm x hx ↦ ?_) (by simp) (fun u v hu hv ↦ ?_))
          (by simp) (fun u v hu hv ↦ ?_)
        · have hbr := linearPoissonBracket_mem_homogeneousSubmodule S
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X) hx
          rw [Nat.add_sub_cancel_left] at hbr
          exact homogeneousSubmodule_le_posDegIdeal_pow hm hbr
        · rw [map_add]
          exact Ideal.add_mem _ hu hv
        · rw [map_add]
          exact Ideal.add_mem _ hu hv
      | add f₁ f₂ ih₁ ih₂ => exact Subalgebra.add_mem _ ih₁ ih₂
      | mul f₁ f₂ ih₁ ih₂ => exact Subalgebra.mul_mem _ ih₁ ih₂
    exact hP.mem_poissonIdealizer_iff.mp hf_mem

end HigherTruncations

/-! ### 3. First-Order Truncation Equivalence with $F$-Manifold Leibnizator -/

section FirstOrderEquiv

/-- The ideal `posDegIdeal A L ^ 2` is a Poisson ideal of `SymmetricAlgebra A L` if and only if
the Hertling--Manin defect tensor of `semidirectBracket S` vanishes on `inlAlgHom R A L a`,
`inrLinearMap A L X`, and `inrLinearMap A L Y` for all `a : A` and `X, Y : L`. -/
theorem isPoissonIdeal_posDegIdeal_sq_iff
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ 2) ↔
      ∀ (a : A) (X Y : L),
        LinearMap.hertlingManinDefect (semidirectBracket S)
          (FManifoldCarrier.inlAlgHom R A L a)
          (FManifoldCarrier.inrLinearMap A L X)
          (FManifoldCarrier.inrLinearMap A L Y) = 0 := by
  rw [isPoissonIdeal_posDegIdeal_pow_iff S (by omega)]
  refine ⟨fun h a X Y ↦ ?_, fun h a ↦ ?_⟩
  · have hmem : SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 :=
      SetLike.mul_mem_graded
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L Y)
    have h2 := congrArg (fun f ↦
        (f ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, hmem⟩ :
          SymmetricAlgebra A L)) (h a)
    have hprod : SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y =
        ∏ i : Fin 2, SymmetricAlgebra.ι A L (![X, Y] i) := by
      simp [Fin.prod_univ_two]
    have hcon := contractionMap_prod 2 (lieRinehartDiff S a) ![X, Y]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      lieRinehartDiff_apply] at hcon
    have herase0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have herase1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton] at hcon
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      ← map_smul, ← map_add] at hcon
    have hsub : (⟨∏ i : Fin 2, SymmetricAlgebra.ι A L (![X, Y] i),
        prod_ι_mem_homogeneousSubmodule 2 ![X, Y]⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
        ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, hmem⟩ :=
      Subtype.ext hprod.symm
    have hzero : (contractionMap A L 2 (lieRinehartDiff S a)
        ⟨∏ i : Fin 2, SymmetricAlgebra.ι A L (![X, Y] i),
          prod_ι_mem_homogeneousSubmodule 2 ![X, Y]⟩ : SymmetricAlgebra A L) = 0 := by
      rw [hsub]
      exact h2
    rw [hcon] at hzero
    have hL : S.anchor X a • Y + S.anchor Y a • X = 0 :=
      SymmetricAlgebra.ι_injective A L (hzero.trans (map_zero _).symm)
    rw [FManifoldCarrier.inlAlgHom_apply, FManifoldCarrier.inrLinearMap_apply,
      FManifoldCarrier.inrLinearMap_apply, leibnizator_formula, hL]
    rfl
  · ext p
    rcases p with ⟨p, hp⟩
    change (contractionMap A L 2 (lieRinehartDiff S a) ⟨p, hp⟩ : SymmetricAlgebra A L) = 0
    have hp_span : p ∈ Submodule.span A
        {q | ∃ l : List L, l.length = 2 ∧ (l.map (SymmetricAlgebra.ι A L)).prod = q} := by
      rwa [← TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span]
    have hmain : ∀ u, u ∈ Submodule.span A
          {q | ∃ l : List L, l.length = 2 ∧ (l.map (SymmetricAlgebra.ι A L)).prod = q} →
        ∀ hu : u ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2,
          (contractionMap A L 2 (lieRinehartDiff S a) ⟨u, hu⟩ : SymmetricAlgebra A L) = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ (fun h0 ↦ ?_)
        (fun x y hx hy ihx ihy hxy ↦ ?_) (fun b x hx ihx hbx ↦ ?_) hu
      · rintro _ ⟨l, hl, rfl⟩ _
        rcases l with _ | ⟨X, _ | ⟨Y, _ | ⟨Z, l'⟩⟩⟩
        · simp only [List.length_nil] at hl
          omega
        · simp only [List.length_cons, List.length_nil] at hl
          omega
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hprod : SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y =
              ∏ i : Fin 2, SymmetricAlgebra.ι A L (![X, Y] i) := by
            simp [Fin.prod_univ_two]
          have hcon := contractionMap_prod 2 (lieRinehartDiff S a) ![X, Y]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, lieRinehartDiff_apply] at hcon
          have herase0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
          have herase1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
          rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton] at hcon
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
            ← map_smul, ← map_add] at hcon
          have hdef := h a X Y
          rw [FManifoldCarrier.inlAlgHom_apply, FManifoldCarrier.inrLinearMap_apply,
            FManifoldCarrier.inrLinearMap_apply, leibnizator_formula] at hdef
          have hL : S.anchor X a • Y + S.anchor Y a • X = 0 := congrArg FManifoldCarrier.snd hdef
          rw [hL, map_zero] at hcon
          have hsub : (⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y,
              (SetLike.ext_iff.mp
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L 2) _).mpr
                (Submodule.subset_span ⟨[X, Y], rfl, by simp⟩)⟩ :
              TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
              ⟨∏ i : Fin 2, SymmetricAlgebra.ι A L (![X, Y] i),
                prod_ι_mem_homogeneousSubmodule 2 ![X, Y]⟩ :=
            Subtype.ext hprod
          rw [hsub, hcon]
        · simp only [List.length_cons] at hl
          omega
      · have hz : (⟨0, h0⟩ : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) = 0 := rfl
        rw [hz, map_zero, ZeroMemClass.coe_zero]
      · have hx' : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L 2) x).mpr hx
        have hy' : y ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L 2) y).mpr hy
        have hadd : (⟨x + y, hxy⟩ :
            TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [hadd, map_add, Submodule.coe_add, ihx hx', ihy hy', add_zero]
      · have hx' : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 :=
          (SetLike.ext_iff.mp
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span A L 2) x).mpr hx
        have hsmul : (⟨b • x, hbx⟩ :
            TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) = b • ⟨x, hx'⟩ := rfl
        rw [hsmul, map_smul, SetLike.val_smul, ihx hx', smul_zero]
    exact hmain p hp_span hp

/-- The ideal `posDegIdeal A L ^ 2` is a Poisson ideal of `SymmetricAlgebra A L` if and only if
`S.anchor Y a • X + S.anchor X a • Y = 0` for all `a : A` and `X, Y : L`. -/
theorem isPoissonIdeal_posDegIdeal_sq_iff_anchor
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ 2) ↔
      ∀ (a : A) (X Y : L), S.anchor Y a • X + S.anchor X a • Y = 0 := by
  rw [isPoissonIdeal_posDegIdeal_sq_iff]
  refine forall₃_congr fun a X Y ↦ ?_
  rw [FManifoldCarrier.inlAlgHom_apply, FManifoldCarrier.inrLinearMap_apply,
    FManifoldCarrier.inrLinearMap_apply, leibnizator_formula, add_comm (S.anchor X a • Y)]
  exact ⟨fun h ↦ congrArg FManifoldCarrier.snd h, fun h ↦ FManifoldCarrier.ext rfl h⟩

/-- The ideal `posDegIdeal A L ^ 2` is a Poisson ideal of `SymmetricAlgebra A L` if and only if
`semidirectBracket S` is a Poisson bracket on `FManifoldCarrier A L`. -/
theorem isPoissonIdeal_posDegIdeal_sq_iff_isPoissonBracket
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ 2) ↔
      (semidirectBracket S).IsPoissonBracket := by
  rw [isPoissonIdeal_posDegIdeal_sq_iff_anchor, isPoissonBracket_semidirectBracket_iff]
  exact ⟨fun h a Y Z ↦ by rw [add_comm]; exact h a Y Z,
    fun h a X Y ↦ by rw [add_comm]; exact h a X Y⟩

end FirstOrderEquiv

/-! ### 4. Injectivity of Contraction Maps for Finite Projective Modules -/

section ProjectiveInjectivity

private lemma exists_primeCompl_smul_eq_one_tmul
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (p : Ideal A) [p.IsPrime] (z : Localization.AtPrime p ⊗[A] L) :
    ∃ (s : p.primeCompl) (y : L), s.1 • z = (1 : Localization.AtPrime p) ⊗ₜ[A] y := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl c
    refine ⟨s, r • y, ?_⟩
    calc
      s.1 • (IsLocalization.mk' (Localization.AtPrime p) r s ⊗ₜ[A] y)
        = (s.1 • IsLocalization.mk' (Localization.AtPrime p) r s) ⊗ₜ[A] y :=
          (TensorProduct.smul_tmul' _ _ _).symm
      _ = (algebraMap A (Localization.AtPrime p) r) ⊗ₜ[A] y := by
          rw [Algebra.smul_def, IsLocalization.mk'_spec']
      _ = (r • (1 : Localization.AtPrime p)) ⊗ₜ[A] y := by
          rw [Algebra.smul_def, mul_one]
      _ = (1 : Localization.AtPrime p) ⊗ₜ[A] (r • y) :=
          TensorProduct.smul_tmul r (1 : Localization.AtPrime p) y
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨s₁, y₁, h₁⟩ := ih₁
    obtain ⟨s₂, y₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, s₂.1 • y₁ + s₁.1 • y₂, ?_⟩
    rw [smul_add, Submonoid.coe_mul, mul_comm s₁.1 s₂.1, mul_smul, h₁,
      mul_comm s₂.1 s₁.1, mul_smul, h₂, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

/-- For a finite projective `A`-module `L` of positive constant rank over a characteristic-zero
field `𝕜`, the contraction map `contractionMap A L n` is injective for every `n ≥ 1`. -/
theorem contractionMap_injective_of_pos_rank
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module A L] [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hr : 0 < r) (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (contractionMap A L n) := by
  rcases r with _ | m
  · exact absurd hr (Nat.lt_irrefl 0)
  rw [injective_iff_map_eq_zero]
  intro α hα
  ext X
  refine eq_zero_of_localization (α X) fun p hp ↦ ?_
  have hp_prime : p.IsPrime := hp.isPrime
  let q : PrimeSpectrum A := ⟨p, hp_prime⟩
  let Aₚ := Localization.AtPrime p
  let Lₚ := Aₚ ⊗[A] L
  have hfree : Module.Free Aₚ Lₚ :=
    (Module.mem_freeLocus_iff_tensor q Aₚ).mp (Module.freeLocus_eq_univ.ge (Set.mem_univ q))
  have hnt : Nontrivial Aₚ := IsLocalization.AtPrime.nontrivial Aₚ p
  let b₀ := Module.Free.chooseBasis Aₚ Lₚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex Aₚ Lₚ) = m + 1 := by
    rw [← Module.finrank_eq_card_basis b₀, ← Module.rankAtStalk_eq_finrank_tensorProduct q, hrank q]
  let b : Module.Basis (Fin (m + 1)) Aₚ Lₚ := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  choose sᵢ yᵢ hsᵢ using fun i : Fin (m + 1) ↦ exists_primeCompl_smul_eq_one_tmul p (b i)
  let s : p.primeCompl := ∏ i : Fin (m + 1), sᵢ i
  let y : Fin (m + 1) → L := fun i ↦ (∏ j ∈ Finset.univ.erase i, (sᵢ j).1) • yᵢ i
  have hsy : ∀ i : Fin (m + 1), s.1 • b i = (1 : Aₚ) ⊗ₜ[A] y i := fun i ↦ by
    have hprod : s.1 = (∏ j ∈ Finset.univ.erase i, (sᵢ j).1) * (sᵢ i).1 := by
      have hcoe : s.1 = ∏ j : Fin (m + 1), (sᵢ j).1 :=
        map_prod p.primeCompl.subtype sᵢ Finset.univ
      rw [hcoe, ← Finset.prod_erase_mul Finset.univ (fun j ↦ (sᵢ j).1) (Finset.mem_univ i)]
    rw [hprod, mul_smul, hsᵢ i, TensorProduct.tmul_smul]
  let ψ : L →ₗ[A] MvPolynomial (Fin (m + 1)) Aₚ :=
    { toFun := fun Z ↦
        SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι Aₚ Lₚ ((1 : Aₚ) ⊗ₜ[A] Z))
      map_add' := fun Z₁ Z₂ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun a Z ↦ by
        rw [RingHom.id_apply, TensorProduct.tmul_smul,
          ← IsScalarTower.algebraMap_smul Aₚ a ((1 : Aₚ) ⊗ₜ[A] Z), map_smul, map_smul,
          IsScalarTower.algebraMap_smul] }
  let Φ : SymmetricAlgebra A L →ₐ[A] MvPolynomial (Fin (m + 1)) Aₚ := SymmetricAlgebra.lift ψ
  have hΦ_ι : ∀ i : Fin (m + 1),
      Φ (SymmetricAlgebra.ι A L (y i)) =
        MvPolynomial.C (algebraMap A Aₚ s.1) * MvPolynomial.X i := fun i ↦ by
    simp only [Φ, SymmetricAlgebra.lift_ι_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hsy i, ← IsScalarTower.algebraMap_smul Aₚ s.1 (b i), map_smul, map_smul,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.smul_eq_C_mul]
  have hyi_zero : ∀ i : Fin (m + 1), algebraMap A Aₚ (α (y i)) = 0 := fun i ↦ by
    have hcon0 : (contractionMap A L n α
        ⟨∏ _ : Fin n, SymmetricAlgebra.ι A L (y i),
          prod_ι_mem_homogeneousSubmodule n (fun _ ↦ y i)⟩ : SymmetricAlgebra A L) = 0 := by
      rw [hα, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    rw [contractionMap_prod] at hcon0
    have hsum : (∑ k : Fin n, α (y i) •
          ∏ j ∈ Finset.univ.erase k, SymmetricAlgebra.ι A L (y i)) =
        n • (α (y i) • SymmetricAlgebra.ι A L (y i) ^ (n - 1)) := by
      have hterm : ∀ k : Fin n,
          (∏ j ∈ Finset.univ.erase k, SymmetricAlgebra.ι A L (y i)) =
            SymmetricAlgebra.ι A L (y i) ^ (n - 1) := fun k ↦ by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin]
    rw [hsum] at hcon0
    have hΦ0 := congrArg Φ hcon0
    rw [map_zero, map_nsmul, map_smul, map_pow, hΦ_ι i,
      ← IsScalarTower.algebraMap_smul Aₚ (α (y i))] at hΦ0
    have hpoly : n • (algebraMap A Aₚ (α (y i)) •
          (MvPolynomial.C (algebraMap A Aₚ s.1) * MvPolynomial.X i) ^ (n - 1)) =
        MvPolynomial.C (((n : ℕ) : Aₚ) * algebraMap A Aₚ (α (y i)) *
          (algebraMap A Aₚ s.1) ^ (n - 1)) * MvPolynomial.X i ^ (n - 1) := by
      rw [nsmul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_pow, ← map_pow,
        ← MvPolynomial.C_eq_natCast,
        ← mul_assoc (MvPolynomial.C (algebraMap A Aₚ (α (y i)))),
        ← MvPolynomial.C_mul,
        ← mul_assoc (MvPolynomial.C ((n : ℕ) : Aₚ)),
        ← MvPolynomial.C_mul, ← mul_assoc]
    rw [hpoly, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq_zero] at hΦ0
    have hn_unit : IsUnit ((n : ℕ) : Aₚ) := by
      have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using (Ne.isUnit hn_ne).map ((algebraMap A Aₚ).comp (algebraMap 𝕜 A))
    have hs_unit : IsUnit ((algebraMap A Aₚ s.1) ^ (n - 1)) :=
      (IsLocalization.map_units Aₚ s).pow (n - 1)
    exact hn_unit.mul_right_eq_zero.mp (hs_unit.mul_left_eq_zero.mp hΦ0)
  have hs_unit : IsUnit (algebraMap A Aₚ s.1) := IsLocalization.map_units Aₚ s
  have hdecomp : (1 : Aₚ) ⊗ₜ[A] X = ∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • b i :=
    (b.sum_repr ((1 : Aₚ) ⊗ₜ[A] X)).symm
  have hsX : s.1 • ((1 : Aₚ) ⊗ₜ[A] X) =
      ∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • ((1 : Aₚ) ⊗ₜ[A] y i) := by
    calc
      s.1 • ((1 : Aₚ) ⊗ₜ[A] X)
        = s.1 • ∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • b i := by
          conv_lhs => rw [hdecomp]
      _ = ∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • (s.1 • b i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      _ = ∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • ((1 : Aₚ) ⊗ₜ[A] y i) := by
          simp_rw [hsy]
  let αₚ : Lₚ →ₗ[Aₚ] Aₚ :=
    (TensorProduct.AlgebraTensorModule.rid A Aₚ Aₚ).toLinearMap ∘ₗ α.baseChange Aₚ
  have hαₚ_tmul : ∀ Z : L, αₚ ((1 : Aₚ) ⊗ₜ[A] Z) = algebraMap A Aₚ (α Z) := fun Z ↦ by
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  have hαₚ_sX : αₚ (s.1 • ((1 : Aₚ) ⊗ₜ[A] X)) = algebraMap A Aₚ s.1 * algebraMap A Aₚ (α X) := by
    rw [← IsScalarTower.algebraMap_smul Aₚ s.1 ((1 : Aₚ) ⊗ₜ[A] X), map_smul, hαₚ_tmul,
      smul_eq_mul]
  have hαₚ_rhs :
      αₚ (∑ i : Fin (m + 1), b.repr ((1 : Aₚ) ⊗ₜ[A] X) i • ((1 : Aₚ) ⊗ₜ[A] y i)) = 0 := by
    simp only [map_sum, map_smul, hαₚ_tmul, hyi_zero, smul_zero, Finset.sum_const_zero]
  have hmul0 : algebraMap A Aₚ s.1 * algebraMap A Aₚ (α X) = 0 := by
    rw [← hαₚ_sX, hsX, hαₚ_rhs]
  exact hs_unit.mul_right_eq_zero.mp hmul0

/-- For a finite projective `A`-module `L` of positive constant rank over a characteristic-zero
field `𝕜` and `n ≥ 1`, `contractionMap A L n (lieRinehartDiff S a) = 0` for all `a : A` if and
only if `S.anchor = 0`. -/
theorem contractionMap_lieRinehartDiff_eq_zero_iff_anchor_eq_zero
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hr : 0 < r) (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure 𝕜 A L) {n : ℕ} (hn : 1 ≤ n) :
    (∀ a : A, contractionMap A L n (lieRinehartDiff S a) = 0) ↔ S.anchor = 0 := by
  have hinj := contractionMap_injective_of_pos_rank (𝕜 := 𝕜) (A := A) (L := L) hr hrank hn
  simp_rw [map_eq_zero_iff (contractionMap A L n) hinj]
  refine ⟨fun h ↦ ?_, fun h a ↦ by ext X; simp [h]⟩
  ext X a
  exact LinearMap.congr_fun (h a) X

/-- For a finite projective `A`-module `L` of positive constant rank over a characteristic-zero
field `𝕜` and `n ≥ 1`, `posDegIdeal A L ^ n` is a Poisson ideal of `SymmetricAlgebra A L` if
and only if `S.anchor = 0`. -/
theorem isPoissonIdeal_posDegIdeal_pow_iff_anchor_eq_zero
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hr : 0 < r) (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure 𝕜 A L) {n : ℕ} (hn : 1 ≤ n) :
    (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ n) ↔ S.anchor = 0 :=
  (isPoissonIdeal_posDegIdeal_pow_iff S hn).trans
    (contractionMap_lieRinehartDiff_eq_zero_iff_anchor_eq_zero hr hrank S hn)

/-- If `L` is a finite projective `A`-module of positive constant rank over a characteristic-zero
field `𝕜` and `S.anchor ≠ 0`, then `posDegIdeal A L ^ n` is not a Poisson ideal for any
`n ≥ 1`. -/
theorem not_isPoissonIdeal_posDegIdeal_pow_of_anchor_ne_zero
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hr : 0 < r) (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure 𝕜 A L) (hanc : S.anchor ≠ 0) :
    ∀ n : ℕ, 1 ≤ n → ¬ (linearPoissonBracket S).IsPoissonIdeal (posDegIdeal A L ^ n) :=
  fun n hn hI ↦
    hanc ((isPoissonIdeal_posDegIdeal_pow_iff_anchor_eq_zero hr hrank S (n := n) hn).mp hI)

end ProjectiveInjectivity

/-! ### 5. Lie--Rinehart and $F$-Manifold Structures from Graded Poisson Algebras -/

section GradedPoisson

/-- Module structure on the degree-`1` piece `C 1` over the degree-`0` subalgebra `C 0` of a
`ℕ`-graded `R`-algebra `B`. -/
instance instModuleGradeZeroGradeOne
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C] :
    Module (C 0) (C 1) where
  smul a X := ⟨a.1 * X.1, by simpa only [zero_add] using SetLike.GradedMul.mul_mem a.2 X.2⟩
  one_smul X := Subtype.ext (one_mul X.1)
  mul_smul a b X := Subtype.ext (mul_assoc a.1 b.1 X.1)
  smul_zero a := Subtype.ext (mul_zero a.1)
  smul_add a X Y := Subtype.ext (mul_add a.1 X.1 Y.1)
  add_smul a b X := Subtype.ext (add_mul a.1 b.1 X.1)
  zero_smul X := Subtype.ext (zero_mul X.1)

/-- Scalar tower compatibility `IsScalarTower R (C 0) (C 1)` for a `ℕ`-graded `R`-algebra. -/
instance instIsScalarTowerGradeZeroGradeOne
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C] :
    IsScalarTower R (C 0) (C 1) where
  smul_assoc r a X := Subtype.ext (smul_mul_assoc r a.1 X.1)

/-- The Lie--Rinehart structure `(C 0, C 1)` induced by a degree-`-1` Poisson bracket `PB` on a
`ℕ`-graded commutative `R`-algebra `B = ⨁_{m ≥ 0} C m` with `{C 0, C 0} = 0`. -/
def gradedLieRinehartStructure
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C]
    (PB : B →ₗ[R] B →ₗ[R] B) (hPB : PB.IsPoissonBracket)
    (hdeg : ∀ (p q : ℕ), ∀ x ∈ C p, ∀ y ∈ C q, PB x y ∈ C (p + q - 1))
    (h00 : ∀ x ∈ C 0, ∀ y ∈ C 0, PB x y = 0) :
    LieRinehartStructure R (C 0) (C 1) where
  anchor :=
    { toFun := fun X ↦
        { toFun := fun a ↦ ⟨PB X.1 a.1, hdeg 1 0 X.1 X.2 a.1 a.2⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (PB X.1) a.1 b.1)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (PB X.1) r a.1)
          map_one_eq_zero' := Subtype.ext (hPB.apply_one_right X.1)
          leibniz' := fun a b ↦ Subtype.ext <| by
            change PB X.1 (a.1 * b.1) = a.1 * PB X.1 b.1 + b.1 * PB X.1 a.1
            rw [hPB.leibniz_right, mul_comm (PB X.1 a.1) b.1, add_comm] }
      map_add' := fun X Y ↦ Derivation.ext fun a ↦ Subtype.ext (by simp)
      map_smul' := fun a X ↦ Derivation.ext fun b ↦ Subtype.ext <| by
        change PB (a.1 * X.1) b.1 = a.1 * PB X.1 b.1
        rw [hPB.leibniz_left, h00 a.1 a.2 b.1 b.2, zero_mul, add_zero] }
  bracket :=
    LinearMap.mk₂ R
      (fun X Y : C 1 ↦ ⟨PB X.1 Y.1, hdeg 1 1 X.1 X.2 Y.1 Y.2⟩)
      (fun X₁ X₂ Y ↦ Subtype.ext (by simp))
      (fun r X Y ↦ Subtype.ext (by simp))
      (fun X Y₁ Y₂ ↦ Subtype.ext (by simp))
      (fun r X Y ↦ Subtype.ext (by simp))
  bracket_self X := Subtype.ext (hPB.apply_self X.1)
  bracket_jacobi X Y Z := Subtype.ext (hPB.leibniz_bracket X.1 Y.1 Z.1)
  bracket_smul_right X Y a := Subtype.ext <| by
    change PB X.1 (a.1 * Y.1) = a.1 * PB X.1 Y.1 + PB X.1 a.1 * Y.1
    rw [hPB.leibniz_right, add_comm]
  anchor_bracket X Y := Derivation.ext fun a ↦ Subtype.ext <| by
    change PB (PB X.1 Y.1) a.1 = PB X.1 (PB Y.1 a.1) - PB Y.1 (PB X.1 a.1)
    exact eq_sub_of_add_eq (hPB.leibniz_bracket X.1 Y.1 a.1).symm

/-- Evaluation of the anchor of `gradedLieRinehartStructure`. -/
@[simp, grind =]
theorem gradedLieRinehartStructure_anchor_apply
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C]
    (PB : B →ₗ[R] B →ₗ[R] B) (hPB : PB.IsPoissonBracket)
    (hdeg : ∀ (p q : ℕ), ∀ x ∈ C p, ∀ y ∈ C q, PB x y ∈ C (p + q - 1))
    (h00 : ∀ x ∈ C 0, ∀ y ∈ C 0, PB x y = 0)
    (X : C 1) (a : C 0) :
    (gradedLieRinehartStructure C PB hPB hdeg h00).anchor X a =
      ⟨PB X.1 a.1, hdeg 1 0 X.1 X.2 a.1 a.2⟩ :=
  rfl

/-- Evaluation of the Lie bracket of `gradedLieRinehartStructure`. -/
@[simp, grind =]
theorem gradedLieRinehartStructure_bracket_apply
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C]
    (PB : B →ₗ[R] B →ₗ[R] B) (hPB : PB.IsPoissonBracket)
    (hdeg : ∀ (p q : ℕ), ∀ x ∈ C p, ∀ y ∈ C q, PB x y ∈ C (p + q - 1))
    (h00 : ∀ x ∈ C 0, ∀ y ∈ C 0, PB x y = 0)
    (X Y : C 1) :
    (gradedLieRinehartStructure C PB hPB hdeg h00).bracket X Y =
      ⟨PB X.1 Y.1, hdeg 1 1 X.1 X.2 Y.1 Y.2⟩ :=
  rfl

/-- The semidirect bracket on `FManifoldCarrier (C 0) (C 1)` associated with
`gradedLieRinehartStructure` has explicit formula
`[⟨a, X⟩, ⟨b, Y⟩] = ⟨PB a Y - PB b X, PB X Y⟩` and makes `FManifoldCarrier (C 0) (C 1)` an
$F$-manifold algebra. -/
theorem semidirectBracket_gradedLieRinehartStructure
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : ℕ → Submodule R B) [GradedAlgebra C]
    (PB : B →ₗ[R] B →ₗ[R] B) (hPB : PB.IsPoissonBracket)
    (hdeg : ∀ (p q : ℕ), ∀ x ∈ C p, ∀ y ∈ C q, PB x y ∈ C (p + q - 1))
    (h00 : ∀ x ∈ C 0, ∀ y ∈ C 0, PB x y = 0) :
    (∀ (a b : C 0) (X Y : C 1),
      semidirectBracket (gradedLieRinehartStructure C PB hPB hdeg h00) ⟨a, X⟩ ⟨b, Y⟩ =
        ⟨⟨PB a.1 Y.1 - PB b.1 X.1,
          (C 0).sub_mem (hdeg 0 1 a.1 a.2 Y.1 Y.2) (hdeg 0 1 b.1 b.2 X.1 X.2)⟩,
         ⟨PB X.1 Y.1, hdeg 1 1 X.1 X.2 Y.1 Y.2⟩⟩) ∧
      (semidirectBracket (gradedLieRinehartStructure C PB hPB hdeg h00)).IsFManifoldAlgebra := by
  refine ⟨fun a b X Y ↦ ?_, isFManifoldAlgebra_semidirectBracket _⟩
  refine FManifoldCarrier.ext (Subtype.ext ?_) rfl
  change PB X.1 b.1 - PB Y.1 a.1 = PB a.1 Y.1 - PB b.1 X.1
  rw [hPB.skew a.1 Y.1, hPB.skew b.1 X.1]
  ring

end GradedPoisson

end Papers.arxiv_2608_12802

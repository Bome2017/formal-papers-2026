module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15294.RationalCanonicalTypes
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Balanced Bilinear Forms and Orthogonal Group Bounds over `𝔽₂`

This module formalizes the dimension count for symmetric balanced bilinear forms, the symmetric
centralizer dimension, the orthogonal group cardinality bound over `𝔽₂`, and the conjugation fiber
identities for symmetric matrices of fixed rational canonical type under standard Lean axioms
(`arXiv:2607.15294`):

* Polynomial-balanced bilinear forms (`IsPolyBalanced`, `symmPolyBalancedSubmodule`) and the
  equivalence `isPolyBalanced_iff_X_smul`.
* Dimension and cardinality of symmetric balanced bilinear forms and symmetric matrix centralizers
  (`finrank_symmBalancedSubmodule`, `natCard_symmBalancedSubmodule`,
  `finrank_symmCentralizerSubmodule`, `card_symm_commuting_eq_two_pow`).
* Upper bound `|O_n(𝔽₂)| ≤ 2 ^ Nat.choose n 2` on the orthogonal group over `𝔽₂`
  (`natCard_orthogonalGroup_zmod2_le`).
* Symmetric conjugation set `symmConjFinset`, its quotient identity `card_symmConjFinset_eq`, and
  its upper bounds `card_symmConjFinset_le` and `card_symmConjFinset_le_two_pow`.

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Subsections 5.2 and 5.3 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open Polynomial
open scoped Matrix

/-! ## Polynomial-balanced bilinear forms -/

/-- A `𝔽₂`-bilinear form `B` on an `𝔽₂[X]`-module `V` is polynomial-balanced if
`B (p • u) v = B u (p • v)` for every `p ∈ 𝔽₂[X]` and `u, v ∈ V`. -/
def IsPolyBalanced {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] (B : LinearMap.BilinForm (ZMod 2) V) : Prop :=
  ∀ p : Polynomial (ZMod 2), ∀ u v : V, B (p • u) v = B u (p • v)

/-- Definitional unfolding of `IsPolyBalanced`. -/
theorem isPolyBalanced_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] :
    IsPolyBalanced (V := V) =
      fun B ↦ ∀ p : Polynomial (ZMod 2), ∀ u v : V, B (p • u) v = B u (p • v) := by
  rfl

/-- Characterization of `IsPolyBalanced`. -/
@[simp]
theorem isPolyBalanced_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] {B : LinearMap.BilinForm (ZMod 2) V} :
    IsPolyBalanced B ↔ ∀ p : Polynomial (ZMod 2), ∀ u v : V, B (p • u) v = B u (p • v) := by
  rfl

/-- A `𝔽₂`-bilinear form on an `𝔽₂[X]`-module is polynomial-balanced iff multiplication by `X`
is self-adjoint with respect to `B`. -/
theorem isPolyBalanced_iff_X_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) V]
    {B : LinearMap.BilinForm (ZMod 2) V} :
    IsPolyBalanced B ↔
      ∀ u v : V, B ((X : Polynomial (ZMod 2)) • u) v = B u ((X : Polynomial (ZMod 2)) • v) := by
  refine ⟨fun h u v ↦ h X u v, fun hX p u v ↦ ?_⟩
  induction p using Polynomial.induction_on' generalizing u v with
  | add p q hp hq =>
    simp only [add_smul, map_add, LinearMap.add_apply]
    rw [hp u v, hq u v]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hpow : ∀ (k : ℕ) (x y : V),
        B ((X : Polynomial (ZMod 2)) ^ k • x) y = B x ((X : Polynomial (ZMod 2)) ^ k • y) := by
      intro k
      induction k with
      | zero =>
        intro x y
        simp
      | succ k ih =>
        intro x y
        rw [pow_succ, mul_smul, ih, hX, ← mul_smul, mul_comm X (X ^ k), ← pow_succ]
    rw [mul_smul, mul_smul, Polynomial.C_eq_algebraMap, algebraMap_smul, algebraMap_smul]
    simp only [map_smul, LinearMap.smul_apply, hpow n u v]

/-- The submodule of symmetric polynomial-balanced bilinear forms on an `𝔽₂[X]`-module `V`. -/
def symmPolyBalancedSubmodule (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] :
    Submodule (ZMod 2) (LinearMap.BilinForm (ZMod 2) V) where
  carrier := {B | B.IsSymm ∧ IsPolyBalanced B}
  zero_mem' := ⟨LinearMap.BilinForm.isSymm_zero, fun _ _ _ ↦ by simp⟩
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, fun p u v ↦ by simp [h₁.2 p u v, h₂.2 p u v]⟩
  smul_mem' c {B} h :=
    ⟨h.1.smul c, fun p u v ↦ by simp [h.2 p u v]⟩

/-- Definitional unfolding of `symmPolyBalancedSubmodule`. -/
theorem symmPolyBalancedSubmodule_def (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] :
    (symmPolyBalancedSubmodule V : Set (LinearMap.BilinForm (ZMod 2) V)) =
      {B | B.IsSymm ∧ IsPolyBalanced B} := by
  rfl

/-- Membership in `symmPolyBalancedSubmodule V`. -/
@[simp]
theorem mem_symmPolyBalancedSubmodule_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module (Polynomial (ZMod 2)) V] {B : LinearMap.BilinForm (ZMod 2) V} :
    B ∈ symmPolyBalancedSubmodule V ↔ B.IsSymm ∧ IsPolyBalanced B := by
  rfl

/-! ## Dimension of symmetric balanced forms and symmetric centralizers -/

private abbrev PrimQuot (φ : MonicIrreducibleF2) (a : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))

private def polyBalancedBilinSubmodule (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [Module (Polynomial (ZMod 2)) M₁]
    [AddCommGroup M₂] [Module (ZMod 2) M₂] [Module (Polynomial (ZMod 2)) M₂] :
    Submodule (ZMod 2) (M₁ →ₗ[ZMod 2] M₂ →ₗ[ZMod 2] ZMod 2) where
  carrier := {L | ∀ p : Polynomial (ZMod 2), ∀ x : M₁, ∀ y : M₂, L (p • x) y = L x (p • y)}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' {L₁ L₂} h₁ h₂ p x y := by simp [h₁ p x y, h₂ p x y]
  smul_mem' c {L} h p x y := by simp [h p x y]

private noncomputable def symmBalancedEquivAEval {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    symmBalancedSubmodule (Matrix.toLin' T) ≃ₗ[ZMod 2]
      symmPolyBalancedSubmodule (Module.AEval' (Matrix.toLin' T)) :=
  let e := Module.AEval'.of (Matrix.toLin' T)
  { toFun := fun B ↦
      ⟨LinearMap.BilinForm.congr e B.1, by
        have hB := mem_symmBalancedSubmodule_iff.mp B.2
        refine mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩
        · exact hB.1.eq (e.symm u) (e.symm v)
        · rw [isPolyBalanced_iff_X_smul]
          intro u v
          rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.congr_apply,
            Module.AEval'.of_symm_X_smul, Module.AEval'.of_symm_X_smul]
          exact (isBalancedBilinForm_iff.mp hB.2) (e.symm u) (e.symm v)⟩
    invFun := fun B' ↦
      ⟨LinearMap.BilinForm.congr e.symm B'.1, by
        have hB' := mem_symmPolyBalancedSubmodule_iff.mp B'.2
        refine mem_symmBalancedSubmodule_iff.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩
        · exact hB'.1.eq (e u) (e v)
        · rw [isBalancedBilinForm_iff]
          intro u v
          rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.congr_apply,
            LinearEquiv.symm_symm, ← Module.AEval'.X_smul_of, ← Module.AEval'.X_smul_of]
          exact hB'.2 (X : Polynomial (ZMod 2)) (e u) (e v)⟩
    left_inv := fun B ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
    right_inv := fun B' ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
    map_add' := fun B₁ B₂ ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
    map_smul' := fun c B ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp) }

private noncomputable def symmPolyBalancedCongr {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module (Polynomial (ZMod 2)) V]
    [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Module (Polynomial (ZMod 2)) W]
    [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) W]
    (e : V ≃ₗ[Polynomial (ZMod 2)] W) :
    symmPolyBalancedSubmodule V ≃ₗ[ZMod 2] symmPolyBalancedSubmodule W where
  toFun B :=
    ⟨LinearMap.BilinForm.congr (e.restrictScalars (ZMod 2)) B.1, by
      have hB := mem_symmPolyBalancedSubmodule_iff.mp B.2
      refine mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun u v ↦ ?_⟩, fun p u v ↦ ?_⟩
      · exact hB.1.eq (e.symm u) (e.symm v)
      · rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.congr_apply]
        change B.1 (e.symm (p • u)) (e.symm v) = B.1 (e.symm u) (e.symm (p • v))
        rw [e.symm.map_smul, e.symm.map_smul]
        exact hB.2 p (e.symm u) (e.symm v)⟩
  invFun B' :=
    ⟨LinearMap.BilinForm.congr (e.symm.restrictScalars (ZMod 2)) B'.1, by
      have hB' := mem_symmPolyBalancedSubmodule_iff.mp B'.2
      refine mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun u v ↦ ?_⟩, fun p u v ↦ ?_⟩
      · exact hB'.1.eq (e u) (e v)
      · rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.congr_apply]
        change B'.1 (e (p • u)) (e v) = B'.1 (e u) (e (p • v))
        rw [e.map_smul, e.map_smul]
        exact hB'.2 p (e u) (e v)⟩
  left_inv B := Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
  right_inv B' := Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
  map_add' B₁ B₂ := Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)
  map_smul' c B := Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ by simp)

private theorem sum_fin_prod_split {N : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Fin N → Fin N → α) :
    (∑ a : Fin N, ∑ b : Fin N, F a b) =
      (∑ a : Fin N, F a a) + ∑ p : UpperPair N, (F p.1.1 p.1.2 + F p.1.2 p.1.1) := by
  classical
  have hsplit : ∀ a b : Fin N, F a b =
      (if a = b then F a b else 0) + (if a < b then F a b else 0) +
        (if b < a then F a b else 0) := fun a b ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt.ne, hlt, lt_asymm hlt]
    · simp
    · simp [hgt.ne', hgt, lt_asymm hgt]
  calc
    (∑ a : Fin N, ∑ b : Fin N, F a b)
        = ∑ a : Fin N, ∑ b : Fin N,
            ((if a = b then F a b else 0) + (if a < b then F a b else 0) +
              (if b < a then F a b else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsplit a b
    _ = (∑ a : Fin N, ∑ b : Fin N, if a = b then F a b else 0) +
          ((∑ x : Fin N × Fin N, if x.1 < x.2 then F x.1 x.2 else 0) +
            (∑ x : Fin N × Fin N, if x.2 < x.1 then F x.1 x.2 else 0)) := by
          simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
          abel
    _ = (∑ a : Fin N, F a a) + ∑ p : UpperPair N, (F p.1.1 p.1.2 + F p.1.2 p.1.1) := by
          congr 1
          · exact Finset.sum_congr rfl fun a _ ↦ by simp
          · rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
                (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
                (fun _ _ ↦ rfl)
            · rw [← Finset.sum_filter]
              refine Finset.sum_bij
                (fun x hx ↦ ⟨(x.2, x.1), (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ by
                  have h' := congrArg Subtype.val h
                  exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
                (fun p _ ↦ ⟨(p.1.2, p.1.1),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, by ext <;> rfl⟩)
                (fun _ _ ↦ rfl)

private def piBilinFromBlocks {N : ℕ} (M : Fin N → Type*)
    [∀ a, AddCommGroup (M a)] [∀ a, Module (ZMod 2) (M a)]
    [∀ a, Module (Polynomial (ZMod 2)) (M a)]
    (D : ∀ a : Fin N, symmPolyBalancedSubmodule (M a))
    (O : ∀ p : UpperPair N, polyBalancedBilinSubmodule (M p.1.1) (M p.1.2)) :
    symmPolyBalancedSubmodule (∀ a : Fin N, M a) :=
  ⟨LinearMap.mk₂ (ZMod 2)
    (fun x y ↦
      (∑ a : Fin N, (D a).1 (x a) (y a)) +
        ∑ p : UpperPair N,
          ((O p).1 (x p.1.1) (y p.1.2) + (O p).1 (y p.1.1) (x p.1.2)))
    (fun x₁ x₂ y ↦ by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_add])
    (fun x y₁ y₂ ↦ by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_add]),
    by
      refine mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun x y ↦ ?_⟩, fun q x y ↦ ?_⟩
      · simp only [LinearMap.mk₂_apply]
        congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ (D a).2.1.eq (x a) (y a)
        · exact Finset.sum_congr rfl fun p _ ↦ add_comm _ _
      · simp only [LinearMap.mk₂_apply, Pi.smul_apply]
        congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ (D a).2.2 q (x a) (y a)
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [(O p).2 q (x p.1.1) (y p.1.2), ← (O p).2 q (y p.1.1) (x p.1.2)]⟩

private theorem piBilinFromBlocks_apply {N : ℕ} (M : Fin N → Type*)
    [∀ a, AddCommGroup (M a)] [∀ a, Module (ZMod 2) (M a)]
    [∀ a, Module (Polynomial (ZMod 2)) (M a)]
    (D : ∀ a : Fin N, symmPolyBalancedSubmodule (M a))
    (O : ∀ p : UpperPair N, polyBalancedBilinSubmodule (M p.1.1) (M p.1.2))
    (x y : ∀ a : Fin N, M a) :
    (piBilinFromBlocks M D O).1 x y =
      (∑ a : Fin N, (D a).1 (x a) (y a)) +
        ∑ p : UpperPair N,
          ((O p).1 (x p.1.1) (y p.1.2) + (O p).1 (y p.1.1) (x p.1.2)) :=
  rfl

private def symmPolyBalancedPiEquiv {N : ℕ} (M : Fin N → Type*)
    [∀ a, AddCommGroup (M a)] [∀ a, Module (ZMod 2) (M a)]
    [∀ a, Module (Polynomial (ZMod 2)) (M a)] :
    symmPolyBalancedSubmodule (∀ a : Fin N, M a) ≃ₗ[ZMod 2]
      (∀ a : Fin N, symmPolyBalancedSubmodule (M a)) ×
        (∀ p : UpperPair N, polyBalancedBilinSubmodule (M p.1.1) (M p.1.2)) where
  toFun B :=
    (fun a ↦
      ⟨LinearMap.BilinForm.comp B.1 (LinearMap.single (ZMod 2) M a)
          (LinearMap.single (ZMod 2) M a), by
        have hB := mem_symmPolyBalancedSubmodule_iff.mp B.2
        refine mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun u v ↦ ?_⟩, fun p u v ↦ ?_⟩
        · exact hB.1.eq (Pi.single a u) (Pi.single a v)
        · simp only [LinearMap.BilinForm.comp_apply, LinearMap.coe_single, Pi.single_smul]
          exact hB.2 p (Pi.single a u) (Pi.single a v)⟩,
     fun p ↦
      ⟨LinearMap.compl₁₂ B.1 (LinearMap.single (ZMod 2) M p.1.1)
          (LinearMap.single (ZMod 2) M p.1.2), by
        have hB := mem_symmPolyBalancedSubmodule_iff.mp B.2
        intro q u v
        simp only [LinearMap.compl₁₂_apply, LinearMap.coe_single, Pi.single_smul]
        exact hB.2 q (Pi.single p.1.1 u) (Pi.single p.1.2 v)⟩)
  invFun DO := piBilinFromBlocks M DO.1 DO.2
  left_inv B := Subtype.ext (LinearMap.BilinForm.ext fun x y ↦ by
    have hB := (mem_symmPolyBalancedSubmodule_iff.mp B.2).1
    have hx : x = ∑ a : Fin N, Pi.single a (x a) := (Finset.univ_sum_single x).symm
    have hy : y = ∑ b : Fin N, Pi.single b (y b) := (Finset.univ_sum_single y).symm
    rw [piBilinFromBlocks_apply]
    conv_rhs => rw [hx, hy]
    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right]
    conv_rhs => rw [Finset.sum_comm]
    rw [sum_fin_prod_split (fun a b ↦ B.1 (Pi.single a (x a)) (Pi.single b (y b)))]
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.compl₁₂_apply, LinearMap.coe_single]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact hB.eq _ _)
  right_inv DO := by
    refine Prod.ext (funext fun a ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ ?_))
      (funext fun a ↦ Subtype.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_))
    · simp only [LinearMap.BilinForm.comp_apply, LinearMap.coe_single, piBilinFromBlocks_apply]
      have hdiag : (∑ b : Fin N, (DO.1 b).1 (Pi.single a u b) (Pi.single a v b)) =
          (DO.1 a).1 u v := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hoff : (∑ p : UpperPair N,
          ((DO.2 p).1 (Pi.single a u p.1.1) (Pi.single a v p.1.2) +
            (DO.2 p).1 (Pi.single a v p.1.1) (Pi.single a u p.1.2))) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have h1 : (DO.2 p).1 (Pi.single a u p.1.1) (Pi.single a v p.1.2) = 0 := by
          by_cases hp1 : p.1.1 = a
          · simp [Pi.single_eq_of_ne (hp1 ▸ p.2).ne']
          · simp [Pi.single_eq_of_ne hp1]
        have h2 : (DO.2 p).1 (Pi.single a v p.1.1) (Pi.single a u p.1.2) = 0 := by
          by_cases hp1 : p.1.1 = a
          · simp [Pi.single_eq_of_ne (hp1 ▸ p.2).ne']
          · simp [Pi.single_eq_of_ne hp1]
        rw [h1, h2, add_zero]
      rw [hdiag, hoff, add_zero]
    · simp only [LinearMap.compl₁₂_apply, LinearMap.coe_single, piBilinFromBlocks_apply]
      have hdiag : (∑ b : Fin N, (DO.1 b).1 (Pi.single a.1.1 u b) (Pi.single a.1.2 v b)) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hb : b = a.1.1
        · simp [Pi.single_eq_of_ne (hb ▸ a.2).ne]
        · simp [Pi.single_eq_of_ne hb]
      have hoff : (∑ p : UpperPair N,
          ((DO.2 p).1 (Pi.single a.1.1 u p.1.1) (Pi.single a.1.2 v p.1.2) +
            (DO.2 p).1 (Pi.single a.1.2 v p.1.1) (Pi.single a.1.1 u p.1.2))) =
          (DO.2 a).1 u v := by
        rw [Finset.sum_eq_single a]
        · have hrev : (DO.2 a).1 (Pi.single a.1.2 v a.1.1) (Pi.single a.1.1 u a.1.2) = 0 := by
            simp [Pi.single_eq_of_ne a.2.ne]
          simp [hrev]
        · intro p _ hpa
          have h1 : (DO.2 p).1 (Pi.single a.1.1 u p.1.1) (Pi.single a.1.2 v p.1.2) = 0 := by
            by_cases hp1 : p.1.1 = a.1.1
            · simp [Pi.single_eq_of_ne (fun h ↦ hpa (Subtype.ext (Prod.ext hp1 h)))]
            · simp [Pi.single_eq_of_ne hp1]
          have h2 : (DO.2 p).1 (Pi.single a.1.2 v p.1.1) (Pi.single a.1.1 u p.1.2) = 0 := by
            by_cases hp1 : p.1.1 = a.1.2
            · simp [Pi.single_eq_of_ne (a.2.trans (hp1 ▸ p.2)).ne']
            · simp [Pi.single_eq_of_ne hp1]
          rw [h1, h2, add_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hdiag, hoff, zero_add]
  map_add' _ _ := by
    refine Prod.ext (funext fun a ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ ?_))
      (funext fun p ↦ Subtype.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_))
    · simp [LinearMap.BilinForm.comp_apply]
    · simp [LinearMap.compl₁₂_apply]
  map_smul' _ _ := by
    refine Prod.ext (funext fun a ↦ Subtype.ext (LinearMap.BilinForm.ext fun u v ↦ ?_))
      (funext fun p ↦ Subtype.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_))
    · simp [LinearMap.BilinForm.comp_apply]
    · simp [LinearMap.compl₁₂_apply]

private theorem smul_mk_primQuot (φ : MonicIrreducibleF2) (a : ℕ) (p q : Polynomial (ZMod 2)) :
    p • Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) q =
      Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) (p * q) :=
  rfl

private theorem one_primQuot (φ : MonicIrreducibleF2) (a : ℕ) :
    (1 : PrimQuot φ a) =
      Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) 1 :=
  rfl

private noncomputable def primQuotDualLift (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (ℓ : LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap)) :
    PrimQuot φ a →ₗ[ZMod 2] (PrimQuot ψ b →ₗ[ZMod 2] ZMod 2) :=
  let J : Ideal (Polynomial (ZMod 2)) := Ideal.span {φ.1 ^ a}
  let Φ₀ : Polynomial (ZMod 2) →ₗ[ZMod 2] (PrimQuot ψ b →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun p ↦ ℓ.1 ∘ₗ Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) p
      map_add' := fun p q ↦ by rw [map_add, LinearMap.comp_add]
      map_smul' := fun c p ↦ by rw [map_smul, LinearMap.comp_smul, RingHom.id_apply] }
  ((J.restrictScalars (ZMod 2)).liftQ Φ₀ fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    change ℓ.1 ∘ₗ Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a * q) = 0
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      show ℓ.1 ∘ₗ Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a) = 0 from ℓ.2,
      LinearMap.zero_comp]).comp
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) J).symm.toLinearMap

private theorem primQuotDualLift_mk (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (ℓ : LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap))
    (p : Polynomial (ZMod 2)) (y : PrimQuot ψ b) :
    primQuotDualLift φ ψ a b ℓ
      (Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) p) y =
      ℓ.1 (p • y) :=
  rfl

private theorem polyBalancedBilinToKerDual_mem_ker (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (B : polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b)) :
    B.1 (1 : PrimQuot φ a) ∈
      LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap) := by
  have hker : ∀ y : PrimQuot ψ b,
      (Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap
        (B.1 (1 : PrimQuot φ a)) y = 0 := by
    intro y
    rw [LinearMap.dualMap_apply, Algebra.lsmul_coe]
    dsimp only
    rw [← B.2 (φ.1 ^ a) 1 y]
    have h0 : (φ.1 ^ a) • (1 : PrimQuot φ a) = 0 := by
      rw [one_primQuot, smul_mk_primQuot, mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [h0, map_zero, LinearMap.zero_apply]
  exact LinearMap.mem_ker.mpr (LinearMap.ext hker)

private noncomputable def polyBalancedBilinToKerDual (φ ψ : MonicIrreducibleF2) (a b : ℕ) :
    polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b) →ₗ[ZMod 2]
      LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap) where
  toFun B := ⟨B.1 (1 : PrimQuot φ a), polyBalancedBilinToKerDual_mem_ker φ ψ a b B⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def kerDualToPolyBalancedBilin (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (ℓ : LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap)) :
    polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b) :=
  ⟨primQuotDualLift φ ψ a b ℓ, fun q x y ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x
    rw [← hp, smul_mk_primQuot, primQuotDualLift_mk, primQuotDualLift_mk, mul_comm q p,
      mul_smul]⟩

private theorem kerDualToPolyBalancedBilin_left_inv (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (B : polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b)) :
    kerDualToPolyBalancedBilin φ ψ a b (polyBalancedBilinToKerDual φ ψ a b B) = B := by
  refine Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x
  change primQuotDualLift φ ψ a b (polyBalancedBilinToKerDual φ ψ a b B) x y = B.1 x y
  rw [← hp, primQuotDualLift_mk]
  change B.1 (1 : PrimQuot φ a) (p • y) =
    B.1 (Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) p) y
  rw [← B.2 p 1 y, one_primQuot, smul_mk_primQuot, mul_one]

private theorem kerDualToPolyBalancedBilin_right_inv (φ ψ : MonicIrreducibleF2) (a b : ℕ)
    (ℓ : LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap)) :
    polyBalancedBilinToKerDual φ ψ a b (kerDualToPolyBalancedBilin φ ψ a b ℓ) = ℓ := by
  refine Subtype.ext (LinearMap.ext fun y ↦ ?_)
  change primQuotDualLift φ ψ a b ℓ (1 : PrimQuot φ a) y = ℓ.1 y
  rw [one_primQuot, primQuotDualLift_mk, one_smul]

private noncomputable def polyBalancedBilinEquivKerDual (φ ψ : MonicIrreducibleF2) (a b : ℕ) :
    polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b) ≃ₗ[ZMod 2]
      LinearMap.ker ((Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)).dualMap) where
  toFun := polyBalancedBilinToKerDual φ ψ a b
  invFun := kerDualToPolyBalancedBilin φ ψ a b
  left_inv := kerDualToPolyBalancedBilin_left_inv φ ψ a b
  right_inv := kerDualToPolyBalancedBilin_right_inv φ ψ a b
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private theorem finrank_polyBalancedBilin (φ ψ : MonicIrreducibleF2) (a b : ℕ) :
    Module.finrank (ZMod 2) (polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot ψ b)) =
      if ψ = φ then φ.1.natDegree * min a b else 0 := by
  have hfin : Module.Finite (ZMod 2) (PrimQuot ψ b) :=
    moduleFinite_quotient_span_of_ne_zero (pow_ne_zero b ψ.ne_zero)
  let f : PrimQuot ψ b →ₗ[ZMod 2] PrimQuot ψ b :=
    Algebra.lsmul (ZMod 2) (ZMod 2) (PrimQuot ψ b) (φ.1 ^ a)
  rw [(polyBalancedBilinEquivKerDual φ ψ a b).finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker f.dualMap
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h1
  have hker : Module.finrank (ZMod 2) (LinearMap.ker f.dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker f) := by omega
  rw [hker, finrank_ker_pow_smul_quotient]

private def symmPolyBalancedPrimQuotEquiv (φ : MonicIrreducibleF2) (a : ℕ) :
    symmPolyBalancedSubmodule (PrimQuot φ a) ≃ₗ[ZMod 2]
      polyBalancedBilinSubmodule (PrimQuot φ a) (PrimQuot φ a) where
  toFun B := ⟨B.1, (mem_symmPolyBalancedSubmodule_iff.mp B.2).2⟩
  invFun B :=
    ⟨B.1, mem_symmPolyBalancedSubmodule_iff.mpr ⟨⟨fun x y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hp : Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) p =
          p • (1 : PrimQuot φ a) := by rw [one_primQuot, smul_mk_primQuot, mul_one]
      have hq : Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) q =
          q • (1 : PrimQuot φ a) := by rw [one_primQuot, smul_mk_primQuot, mul_one]
      rw [hp, hq, B.2 p 1 (q • 1), ← mul_smul, mul_comm p q, mul_smul, ← B.2 q 1 (p • 1)]⟩, B.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_symmPolyBalanced_primQuot (φ : MonicIrreducibleF2) (a : ℕ) :
    Module.finrank (ZMod 2) (symmPolyBalancedSubmodule (PrimQuot φ a)) =
      φ.1.natDegree * a := by
  rw [(symmPolyBalancedPrimQuotEquiv φ a).finrank_eq, finrank_polyBalancedBilin]
  simp

private theorem finrank_symmPolyBalanced_pi {N : ℕ}
    (φ_fn : Fin N → MonicIrreducibleF2) (exp_fn : Fin N → ℕ) :
    Module.finrank (ZMod 2)
        (symmPolyBalancedSubmodule (∀ a : Fin N, PrimQuot (φ_fn a) (exp_fn a))) =
      (∑ a : Fin N, (φ_fn a).1.natDegree * exp_fn a) +
        ∑ p : UpperPair N,
          (if φ_fn p.1.2 = φ_fn p.1.1 then
            (φ_fn p.1.1).1.natDegree * min (exp_fn p.1.1) (exp_fn p.1.2) else 0) := by
  classical
  let M : Fin N → Type := fun a ↦ PrimQuot (φ_fn a) (exp_fn a)
  have hfinM : ∀ a : Fin N, Module.Finite (ZMod 2) (M a) :=
    fun a ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ (φ_fn a).ne_zero)
  have hfinS : ∀ a : Fin N, Module.Finite (ZMod 2) (symmPolyBalancedSubmodule (M a)) :=
    fun a ↦ inferInstance
  have hfinP : ∀ p : UpperPair N,
      Module.Finite (ZMod 2) (polyBalancedBilinSubmodule (M p.1.1) (M p.1.2)) :=
    fun p ↦ inferInstance
  rw [(symmPolyBalancedPiEquiv M).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype]
  dsimp only [M]
  simp_rw [finrank_symmPolyBalanced_primQuot, finrank_polyBalancedBilin]

private theorem two_mul_split_upperPair {N : ℕ} (f : Fin N → Fin N → ℕ)
    (hfsymm : ∀ a b : Fin N, f a b = f b a) :
    2 * ((∑ a : Fin N, f a a) + ∑ p : UpperPair N, f p.1.1 p.1.2) =
      (∑ a : Fin N, f a a) + ∑ a : Fin N, ∑ b : Fin N, f a b := by
  have hpair : (∑ p : UpperPair N, (f p.1.1 p.1.2 + f p.1.2 p.1.1)) =
      2 * ∑ p : UpperPair N, f p.1.1 p.1.2 := by
    have hcongr : (∑ p : UpperPair N, (f p.1.1 p.1.2 + f p.1.2 p.1.1)) =
        ∑ p : UpperPair N, 2 * f p.1.1 p.1.2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hfsymm p.1.2 p.1.1, two_mul]
    rw [hcongr, ← Finset.mul_sum]
  rw [sum_fin_prod_split f, hpair]
  ring

private theorem sum_diag_parts {n N : ℕ} (Λ : RationalCanonicalType n)
    (σ : Fin N ≃ Σ φ : Λ.partSize.support, Fin (Λ.sortedParts φ.1).length) :
    (∑ a : Fin N, (σ a).1.1.1.natDegree * (Λ.sortedParts (σ a).1.1)[(σ a).2]) = n := by
  rw [Fintype.sum_equiv σ _ (fun x ↦ x.1.1.1.natDegree * (Λ.sortedParts x.1.1)[x.2])
    (fun _ ↦ rfl), Fintype.sum_sigma]
  have hinner : ∀ φ : Λ.partSize.support,
      (∑ i : Fin (Λ.sortedParts φ.1).length, φ.1.1.natDegree * (Λ.sortedParts φ.1)[i]) =
        φ.1.1.natDegree * Λ.partSize φ.1 := by
    intro φ
    rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_def, ← Λ.sum_sortedParts]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  simp_rw [hinner]
  refine Eq.trans ?_ Λ.sum_deg_mul_size
  rw [Finset.univ_eq_attach, Finsupp.sum]
  exact Finset.sum_attach Λ.partSize.support fun φ ↦ φ.1.natDegree * Λ.partSize φ

private theorem sum_full_parts {n N : ℕ} (Λ : RationalCanonicalType n)
    (σ : Fin N ≃ Σ φ : Λ.partSize.support, Fin (Λ.sortedParts φ.1).length) :
    (∑ a : Fin N, ∑ b : Fin N,
      if (σ b).1.1 = (σ a).1.1 then
        (σ a).1.1.1.natDegree * min (Λ.sortedParts (σ a).1.1)[(σ a).2]
          (Λ.sortedParts (σ b).1.1)[(σ b).2]
      else 0) = centralizerDim Λ := by
  classical
  have hrew :
      (∑ a : Fin N, ∑ b : Fin N,
        if (σ b).1.1 = (σ a).1.1 then
          (σ a).1.1.1.natDegree * min (Λ.sortedParts (σ a).1.1)[(σ a).2]
            (Λ.sortedParts (σ b).1.1)[(σ b).2]
        else 0) =
      ∑ x : (Σ φ : Λ.partSize.support, Fin (Λ.sortedParts φ.1).length),
        ∑ y : (Σ φ : Λ.partSize.support, Fin (Λ.sortedParts φ.1).length),
          if y.1.1 = x.1.1 then
            x.1.1.1.natDegree * min (Λ.sortedParts x.1.1)[x.2] (Λ.sortedParts y.1.1)[y.2]
          else 0 := by
    refine Fintype.sum_equiv σ _ _ fun a ↦ ?_
    exact Fintype.sum_equiv σ _ _ fun b ↦ rfl
  rw [hrew, centralizerDim_eq_sum_min Λ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sigma]
  have hψ : ∀ ψ : Λ.partSize.support,
      (∑ j : Fin (Λ.sortedParts ψ.1).length,
        if ψ.1 = φ.1 then
          φ.1.1.natDegree * min (Λ.sortedParts φ.1)[i] (Λ.sortedParts ψ.1)[j]
        else 0) =
      if ψ = φ then
        φ.1.1.natDegree * ∑ j : Fin (Λ.sortedParts φ.1).length,
          min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j]
      else 0 := by
    intro ψ
    by_cases h : ψ = φ
    · subst h
      simp only [↓reduceIte, Finset.mul_sum]
    · have hne : ψ.1 ≠ φ.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  simp only [hψ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem finrank_symmPolyBalanced_rationalCanonicalModel {n : ℕ}
    (Λ : RationalCanonicalType n) :
    Module.finrank (ZMod 2) (symmPolyBalancedSubmodule (RationalCanonicalModel Λ)) =
      symmBalancedDim Λ := by
  classical
  let ι := Σ φ : Λ.partSize.support, Fin (Λ.sortedParts φ.1).length
  let N := Fintype.card ι
  let σ : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let φ_fn : Fin N → MonicIrreducibleF2 := fun a ↦ (σ a).1.1
  let exp_fn : Fin N → ℕ := fun a ↦ (Λ.sortedParts (σ a).1.1)[(σ a).2]
  let eFlat : RationalCanonicalModel Λ ≃ₗ[Polynomial (ZMod 2)]
      (∀ a : Fin N, PrimQuot (φ_fn a) (exp_fn a)) :=
    (LinearEquiv.piCurry (Polynomial (ZMod 2))
      (fun (φ : Λ.partSize.support) (i : Fin (Λ.sortedParts φ.1).length) ↦
        PrimQuot φ.1 (Λ.sortedParts φ.1)[i])).symm.trans
      ((LinearEquiv.piCongrLeft (Polynomial (ZMod 2))
        (fun x : ι ↦ PrimQuot x.1.1 (Λ.sortedParts x.1.1)[x.2]) σ).symm)
  let S := Module.finrank (ZMod 2) (symmPolyBalancedSubmodule (RationalCanonicalModel Λ))
  have hS : S =
      (∑ a : Fin N, (φ_fn a).1.natDegree * exp_fn a) +
        ∑ p : UpperPair N,
          (if φ_fn p.1.2 = φ_fn p.1.1 then
            (φ_fn p.1.1).1.natDegree * min (exp_fn p.1.1) (exp_fn p.1.2) else 0) := by
    dsimp only [S]
    rw [(symmPolyBalancedCongr eFlat).finrank_eq, finrank_symmPolyBalanced_pi]
  let f : Fin N → Fin N → ℕ := fun a b ↦
    if φ_fn b = φ_fn a then (φ_fn a).1.natDegree * min (exp_fn a) (exp_fn b) else 0
  have hfsymm : ∀ a b : Fin N, f a b = f b a := fun a b ↦ by
    dsimp [f]
    split_ifs with h₁ h₂ h₂
    · rw [h₁, min_comm]
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rfl
  have hfdiag : ∀ a : Fin N, f a a = (φ_fn a).1.natDegree * exp_fn a := fun a ↦ by
    simp only [f, ↓reduceIte, min_self]
  have hdiag_sum :
      (∑ a : Fin N, f a a) = ∑ a : Fin N, (φ_fn a).1.natDegree * exp_fn a :=
    Finset.sum_congr rfl fun a _ ↦ hfdiag a
  have hdiag : (∑ a : Fin N, (φ_fn a).1.natDegree * exp_fn a) = n := sum_diag_parts Λ σ
  have hfull : (∑ a : Fin N, ∑ b : Fin N, f a b) = centralizerDim Λ := sum_full_parts Λ σ
  have h2S : 2 * S = n + centralizerDim Λ := by
    rw [hS, ← hdiag_sum]
    change 2 * ((∑ a : Fin N, f a a) + ∑ p : UpperPair N, f p.1.1 p.1.2) = n + centralizerDim Λ
    rw [two_mul_split_upperPair f hfsymm, hdiag_sum, hdiag, hfull]
  rw [← two_mul_symmBalancedDim Λ] at h2S
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h2S

/-- For `T ∈ M_n(𝔽₂)` of rational canonical type `Λ`, the space of symmetric `T`-balanced bilinear
forms on `𝔽₂^n` has `𝔽₂`-dimension `symmBalancedDim Λ`. -/
theorem finrank_symmBalancedSubmodule {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    Module.finrank (ZMod 2) (symmBalancedSubmodule (Matrix.toLin' T)) = symmBalancedDim Λ := by
  rcases hasRationalCanonicalType_iff.mp hT with ⟨e⟩
  rw [(symmBalancedEquivAEval T).finrank_eq, (symmPolyBalancedCongr e).finrank_eq]
  exact finrank_symmPolyBalanced_rationalCanonicalModel Λ

/-- The number of symmetric `T`-balanced bilinear forms on `𝔽₂^n` equals `2 ^ symmBalancedDim Λ`. -/
theorem natCard_symmBalancedSubmodule {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    Nat.card (symmBalancedSubmodule (Matrix.toLin' T)) = 2 ^ symmBalancedDim Λ := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_symmBalancedSubmodule hT,
    Nat.card_eq_fintype_card, ZMod.card]

/-- For a symmetric matrix `X ∈ M_n(𝔽₂)` of rational canonical type `Λ`, the symmetric matrix
centralizer `symmCentralizerSubmodule X` has `𝔽₂`-dimension `symmBalancedDim Λ`. -/
theorem finrank_symmCentralizerSubmodule {n : ℕ} {X : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hXsymm : X.IsSymm) (hX : HasRationalCanonicalType X Λ) :
    Module.finrank (ZMod 2) (symmCentralizerSubmodule X) = symmBalancedDim Λ := by
  let e : symmCentralizerSubmodule X ≃ₗ[ZMod 2] symmBalancedSubmodule (Matrix.toLin' X) :=
    { toFun := fun Y ↦
        ⟨Matrix.toBilin' Y.1, by
          have hY := mem_symmCentralizerSubmodule_iff.mp Y.2
          refine mem_symmBalancedSubmodule_iff.mpr ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr hY.1,
            isBalancedBilinForm_iff.mpr fun u v ↦ ?_⟩
          simp only [Matrix.toBilin'_apply', Matrix.toLin'_apply]
          calc
            (X *ᵥ u) ⬝ᵥ (Y.1 *ᵥ v)
                = (Xᵀ *ᵥ u) ⬝ᵥ (Y.1 *ᵥ v) := by rw [hXsymm.eq]
            _ = (u ᵥ* X) ⬝ᵥ (Y.1 *ᵥ v) := by rw [Matrix.mulVec_transpose]
            _ = u ⬝ᵥ (X *ᵥ (Y.1 *ᵥ v)) := (Matrix.dotProduct_mulVec u X (Y.1 *ᵥ v)).symm
            _ = u ⬝ᵥ ((X * Y.1) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = u ⬝ᵥ ((Y.1 * X) *ᵥ v) := by rw [← hY.2]
            _ = u ⬝ᵥ (Y.1 *ᵥ (X *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]⟩
      invFun := fun B ↦
        ⟨LinearMap.BilinForm.toMatrix' B.1, by
          have hB := mem_symmBalancedSubmodule_iff.mp B.2
          refine mem_symmCentralizerSubmodule_iff.mpr
            ⟨LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hB.1, ?_⟩
          have hcomp : B.1.compLeft (Matrix.toLin' X) = B.1.compRight (Matrix.toLin' X) :=
            LinearMap.BilinForm.ext fun u v ↦ (isBalancedBilinForm_iff.mp hB.2) u v
          have hcomp' : B.1.compLeft (Matrix.toLin' Xᵀ) = B.1.compRight (Matrix.toLin' X) := by
            rw [hXsymm.eq]
            exact hcomp
          have hmat := congrArg LinearMap.BilinForm.toMatrix' hcomp'
          rw [← LinearMap.BilinForm.mul_toMatrix', ← LinearMap.BilinForm.toMatrix'_mul] at hmat
          exact hmat.symm⟩
      left_inv := fun Y ↦ Subtype.ext (LinearMap.BilinForm.toMatrix'_toBilin' Y.1)
      right_inv := fun B ↦ Subtype.ext (Matrix.toBilin'_toMatrix' B.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add Matrix.toBilin' _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul Matrix.toBilin' _ _) }
  rw [e.finrank_eq, finrank_symmBalancedSubmodule hX]

/-- The number of symmetric matrices `Y ∈ M_n(𝔽₂)` commuting with a symmetric matrix `X` of
rational canonical type `Λ` is `2 ^ symmBalancedDim Λ`. -/
theorem card_symm_commuting_eq_two_pow {n : ℕ} {X : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hXsymm : X.IsSymm) (hX : HasRationalCanonicalType X Λ) :
    (Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) (ZMod 2) ↦
      Y.IsSymm ∧ Y * X = X * Y).card = 2 ^ symmBalancedDim Λ := by
  classical
  let e : {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y ∈ (Finset.univ.filter fun Y ↦
      Y.IsSymm ∧ Y * X = X * Y)} ≃ symmCentralizerSubmodule X :=
    Equiv.subtypeEquivRight fun Y ↦ by simp [mem_symmCentralizerSubmodule_iff]
  have hcard : (Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) (ZMod 2) ↦
      Y.IsSymm ∧ Y * X = X * Y).card = Nat.card (symmCentralizerSubmodule X) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 2),
    finrank_symmCentralizerSubmodule hXsymm hX, Nat.card_eq_fintype_card, ZMod.card]

/-! ## Orthogonal group cardinality bound over `𝔽₂` -/

private abbrev OrthonormalRows (n k : ℕ) : Type :=
  {v : Fin k → (Fin n → ZMod 2) // ∀ i j : Fin k, v i ⬝ᵥ v j = if i = j then 1 else 0}

private theorem card_orthonormal_ext_le {n k : ℕ} (hk : k < n) (v : OrthonormalRows n k) :
    Nat.card {w : Fin n → ZMod 2 // (∀ i : Fin k, v.1 i ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1} ≤
      2 ^ (n - k - 1) := by
  classical
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun w i ↦ v.1 i ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ funext fun i ↦ dotProduct_add (v.1 i) w₁ w₂
      map_smul' := fun c w ↦ funext fun i ↦ dotProduct_smul c (v.1 i) w }
  have hL_surj : Function.Surjective L := by
    intro y
    refine ⟨∑ j : Fin k, y j • v.1 j, funext fun i ↦ ?_⟩
    dsimp [L]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin k,
        (∑ a : Fin n, v.1 i a * (y j * v.1 j a)) = if i = j then y j else 0 := by
      intro j
      have hmul : ∀ a : Fin n, v.1 i a * (y j * v.1 j a) = y j * (v.1 i a * v.1 j a) := by
        intro a; ring
      simp_rw [hmul, ← Finset.mul_sum]
      have hv := v.2 i j
      dsimp only [dotProduct] at hv
      rw [hv]
      split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hL_range : Module.finrank (ZMod 2) (LinearMap.range L) = k := by
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fin_fun]
  have hL_rk := LinearMap.finrank_range_add_finrank_ker L
  rw [hL_range, Module.finrank_fin_fun] at hL_rk
  have hkerL : Module.finrank (ZMod 2) (LinearMap.ker L) = n - k := by omega
  let s : LinearMap.ker L →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ ∑ a : Fin n, w.1 a
      map_add' := fun w₁ w₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
  have hzmod2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hdot_self : ∀ w : Fin n → ZMod 2, w ⬝ᵥ w = ∑ a : Fin n, w a := fun w ↦
    Finset.sum_congr rfl fun a _ ↦ by rcases hzmod2 (w a) with h | h <;> simp [h]
  let eExt : {w : Fin n → ZMod 2 // (∀ i : Fin k, v.1 i ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1} ≃
      {w : LinearMap.ker L // s w = 1} :=
    { toFun := fun w ↦ ⟨⟨w.1, LinearMap.mem_ker.mpr (funext w.2.1)⟩, by
        simpa [s, hdot_self] using w.2.2⟩
      invFun := fun w ↦ ⟨w.1.1, fun i ↦ congr_fun (LinearMap.mem_ker.mp w.1.2) i, by
        simpa [s, hdot_self] using w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eExt]
  by_cases hs : s = 0
  · have hempty : IsEmpty {w : LinearMap.ker L // s w = 1} :=
      ⟨fun w ↦ by have h1 := w.2; simp [hs] at h1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · have hne : ∃ w₀ : LinearMap.ker L, s w₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs (LinearMap.ext hall)
    rcases hne with ⟨w₀, hw₀⟩
    have hw₀_one : s w₀ = 1 := by
      rcases hzmod2 (s w₀) with h | h
      · exact absurd h hw₀
      · exact h
    have hs_surj : Function.Surjective s := fun c ↦ ⟨c • w₀, by
      rw [map_smul, hw₀_one, smul_eq_mul, mul_one]⟩
    have hs_range : Module.finrank (ZMod 2) (LinearMap.range s) = 1 := by
      rw [LinearMap.range_eq_top.mpr hs_surj, finrank_top, Module.finrank_self]
    have hs_rk := LinearMap.finrank_range_add_finrank_ker s
    rw [hs_range, hkerL] at hs_rk
    have hkers : Module.finrank (ZMod 2) (LinearMap.ker s) = n - k - 1 := by omega
    let eAff : {w : LinearMap.ker L // s w = 1} ≃ LinearMap.ker s :=
      { toFun := fun w ↦ ⟨w.1 - w₀, by
          rw [LinearMap.mem_ker, map_sub, w.2, hw₀_one, sub_self]⟩
        invFun := fun u ↦ ⟨u.1 + w₀, by
          rw [map_add, LinearMap.mem_ker.mp u.2, zero_add, hw₀_one]⟩
        left_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 w₀)
        right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 w₀) }
    rw [Nat.card_congr eAff, Module.natCard_eq_pow_finrank (K := ZMod 2), hkers,
      Nat.card_eq_fintype_card, ZMod.card]

private theorem card_orthonormalRows_le {n k : ℕ} (hk : k ≤ n) :
    Nat.card (OrthonormalRows n k) ≤ 2 ^ ∑ i ∈ Finset.range k, (n - i - 1) := by
  induction k with
  | zero =>
    have hsub : Subsingleton (OrthonormalRows n 0) :=
      ⟨fun u v ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    have hne : Nonempty (OrthonormalRows n 0) :=
      ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [Nat.card_unique]
    simp
  | succ k ih =>
    have hkn : k < n := hk
    have hk_le : k ≤ n := Nat.le_of_lt hk
    let eStep : OrthonormalRows n (k + 1) ≃
        Σ v : OrthonormalRows n k,
          {w : Fin n → ZMod 2 // (∀ i : Fin k, v.1 i ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1} :=
      { toFun := fun u ↦
          ⟨⟨Fin.init u.1, fun i j ↦ by
              simpa [Fin.init] using u.2 i.castSucc j.castSucc⟩,
            ⟨u.1 (Fin.last k),
              fun i ↦ by
                have hne : i.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i).ne
                simpa [Fin.init, hne] using u.2 i.castSucc (Fin.last k),
              by simpa using u.2 (Fin.last k) (Fin.last k)⟩⟩
        invFun := fun vw ↦
          ⟨Fin.snoc vw.1.1 vw.2.1, fun i j ↦ by
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, ↓reduceIte]
                exact vw.2.2.2
              | cast j' =>
                have hne : Fin.last k ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
                rw [dotProduct_comm]
                exact vw.2.2.1 j'
            | cast i' =>
              induction j using Fin.lastCases with
              | last =>
                have hne : i'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i').ne
                simp only [Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte]
                exact vw.2.2.1 i'
              | cast j' =>
                simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
                exact vw.1.2 i' j'⟩
        left_inv := fun u ↦ Subtype.ext (Fin.snoc_init_self u.1)
        right_inv := fun vw ↦ by
          rcases vw with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
          have h1 :
              Fin.init (Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) v w) = v :=
            funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin n → ZMod 2) w v i
          refine Sigma.ext (Subtype.ext h1) ?_
          refine (Subtype.heq_iff_coe_eq fun x ↦ by dsimp only; rw [h1]).mpr ?_
          exact Fin.snoc_last (α := fun _ ↦ Fin n → ZMod 2) w v }
    classical
    rw [Nat.card_congr eStep, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ v : OrthonormalRows n k,
        Fintype.card {w : Fin n → ZMod 2 //
          (∀ i : Fin k, v.1 i ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1}) ≤
        ∑ _v : OrthonormalRows n k, 2 ^ (n - k - 1) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      exact card_orthonormal_ext_le hkn v
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    calc
      Nat.card (OrthonormalRows n k) * 2 ^ (n - k - 1)
          ≤ (2 ^ ∑ i ∈ Finset.range k, (n - i - 1)) * 2 ^ (n - k - 1) :=
            Nat.mul_le_mul_right _ (ih hk_le)
      _ = 2 ^ ∑ i ∈ Finset.range (k + 1), (n - i - 1) := by
          rw [← pow_add, Finset.sum_range_succ]

/-- The orthogonal group `Matrix.orthogonalGroup (Fin n) (ZMod 2)` has cardinality at most
`2 ^ Nat.choose n 2`. -/
theorem natCard_orthogonalGroup_zmod2_le (n : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) ≤ 2 ^ Nat.choose n 2 := by
  let f : Matrix.orthogonalGroup (Fin n) (ZMod 2) → OrthonormalRows n n := fun A ↦
    ⟨fun i ↦ A.1 i, fun i j ↦ by
      have hmul : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) (ZMod 2)).mp A.2
      have hij := congr_fun₂ hmul i j
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij⟩
  have hinj : Function.Injective f := fun A₁ A₂ h ↦ by
    ext i j
    exact congr_fun (congr_fun (congrArg Subtype.val h) i) j
  have hle : Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) ≤
      Nat.card (OrthonormalRows n n) :=
    Nat.card_le_card_of_injective f hinj
  refine hle.trans ((card_orthonormalRows_le (le_refl n)).trans_eq ?_)
  congr 1
  have hsub : (∑ i ∈ Finset.range n, (n - i - 1)) = ∑ i ∈ Finset.range n, id (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ ↦ Nat.sub_right_comm n i 1
  rw [hsub, Finset.sum_range_reflect id n]
  dsimp only [id]
  rw [Finset.sum_range_id, Nat.choose_two_right]

/-! ## Symmetric conjugation set and counting bounds -/

/-- The finite set of `g ∈ GL_n(𝔽₂)` conjugating `T` into a symmetric matrix `g⁻¹ T g`. -/
def symmConjFinset {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Finset (GL (Fin n) (ZMod 2)) :=
  Finset.univ.filter fun g : GL (Fin n) (ZMod 2) ↦
    ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T * (↑g : Matrix (Fin n) (Fin n) (ZMod 2))).IsSymm

/-- Definitional unfolding of `symmConjFinset`. -/
theorem symmConjFinset_def {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    symmConjFinset T = Finset.univ.filter fun g : GL (Fin n) (ZMod 2) ↦
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
        (↑g : Matrix (Fin n) (Fin n) (ZMod 2))).IsSymm := by
  rfl

/-- Membership in `symmConjFinset T`. -/
@[simp]
theorem mem_symmConjFinset_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {g : GL (Fin n) (ZMod 2)} :
    g ∈ symmConjFinset T ↔
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
        (↑g : Matrix (Fin n) (Fin n) (ZMod 2))).IsSymm := by
  simp [symmConjFinset]

/-- Every symmetric representative of rational canonical type `Λ` is obtained from exactly
`|glCentralizer T|` elements of `symmConjFinset T`. -/
theorem card_symmConjFinset_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    (symmConjFinset T).card = symmTypeCount Λ * Nat.card (glCentralizer T) := by
  classical
  have hrep : ∀ X : symmTypeFinset Λ, ∃ g₀ : GL (Fin n) (ZMod 2),
      (↑g₀⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
        (↑g₀ : Matrix (Fin n) (Fin n) (ZMod 2)) = X.1 := fun X ↦
    (hasRationalCanonicalType_iff_exists_gl_conj hT).mp (mem_symmTypeFinset_iff.mp X.2).2
  choose g₀ hg₀ using hrep
  let e : symmConjFinset T ≃ symmTypeFinset Λ × glCentralizer T :=
    { toFun := fun g ↦
        let X : Matrix (Fin n) (Fin n) (ZMod 2) :=
          (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
            (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2))
        have hXsymm : X.IsSymm := mem_symmConjFinset_iff.mp g.2
        have hXtype : HasRationalCanonicalType X Λ :=
          (hasRationalCanonicalType_iff_exists_gl_conj hT).mpr ⟨g.1, rfl⟩
        let X' : symmTypeFinset Λ := ⟨X, mem_symmTypeFinset_iff.mpr ⟨hXsymm, hXtype⟩⟩
        let c : GL (Fin n) (ZMod 2) := g.1 * (g₀ X')⁻¹
        have hc : c ∈ glCentralizer T := by
          rw [mem_glCentralizer_iff]
          have h0 : (↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
              (↑(g₀ X') : Matrix (Fin n) (Fin n) (ZMod 2)) = X := hg₀ X'
          calc
            (↑c : Matrix (Fin n) (Fin n) (ZMod 2)) * T
                = (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    ((↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T) := by
                  simp [c, mul_assoc]
            _ = (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  (((↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
                    (↑(g₀ X') : Matrix (Fin n) (Fin n) (ZMod 2))) *
                    (↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) := by simp [mul_assoc]
            _ = (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  (X * (↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) := by rw [h0]
            _ = ((↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) * T *
                  ((↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    (↑(g₀ X')⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) := by simp [X, mul_assoc]
            _ = T * (↑c : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [c]
        (X', ⟨c, hc⟩)
      invFun := fun Xc ↦
        let g : GL (Fin n) (ZMod 2) := Xc.2.1 * g₀ Xc.1
        have hg : g ∈ symmConjFinset T := by
          rw [mem_symmConjFinset_iff]
          have hc : (↑Xc.2.1 : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
              T * (↑Xc.2.1 : Matrix (Fin n) (Fin n) (ZMod 2)) :=
            mem_glCentralizer_iff.mp Xc.2.2
          have hconj : (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
              (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = Xc.1.1 := by
            calc
              (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
                  (↑g : Matrix (Fin n) (Fin n) (ZMod 2))
                  = (↑(g₀ Xc.1)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                      ((↑Xc.2.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                        (T * (↑Xc.2.1 : Matrix (Fin n) (Fin n) (ZMod 2)))) *
                      (↑(g₀ Xc.1) : Matrix (Fin n) (Fin n) (ZMod 2)) := by
                    simp [g, mul_assoc]
              _ = (↑(g₀ Xc.1)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    ((↑Xc.2.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                      ((↑Xc.2.1 : Matrix (Fin n) (Fin n) (ZMod 2)) * T)) *
                    (↑(g₀ Xc.1) : Matrix (Fin n) (Fin n) (ZMod 2)) := by rw [← hc]
              _ = (↑(g₀ Xc.1)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
                    (↑(g₀ Xc.1) : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [← mul_assoc]
              _ = Xc.1.1 := hg₀ Xc.1
          rw [hconj]
          exact (mem_symmTypeFinset_iff.mp Xc.1.2).1
        ⟨g, hg⟩
      left_inv := fun g ↦ Subtype.ext (by simp)
      right_inv := fun Xc ↦ by
        rcases Xc with ⟨X, ⟨c, hc⟩⟩
        have hc' : (↑c : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
            T * (↑c : Matrix (Fin n) (Fin n) (ZMod 2)) := mem_glCentralizer_iff.mp hc
        have hXeq : (↑(c * g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
            (↑(c * g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2)) = X.1 := by
          calc
            (↑(c * g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
                (↑(c * g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2))
                = (↑(g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    ((↑c⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                      (T * (↑c : Matrix (Fin n) (Fin n) (ZMod 2)))) *
                    (↑(g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [mul_assoc]
            _ = (↑(g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  ((↑c⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    ((↑c : Matrix (Fin n) (Fin n) (ZMod 2)) * T)) *
                  (↑(g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2)) := by rw [← hc']
            _ = (↑(g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
                  (↑(g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [← mul_assoc]
            _ = X.1 := hg₀ X
        have hXsub : (⟨(↑(c * g₀ X)⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
            (↑(c * g₀ X) : Matrix (Fin n) (Fin n) (ZMod 2)),
            by rw [hXeq]; exact X.2⟩ : symmTypeFinset Λ) = X := Subtype.ext hXeq
        refine Prod.ext hXsub (Subtype.ext ?_)
        dsimp only
        rw [hXsub]
        simp }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
    ← symmTypeCount_def, ← Nat.card_eq_fintype_card]

private noncomputable def formOfConj {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    (g : symmConjFinset T) : symmBalancedSubmodule (Matrix.toLin' T) :=
  let M : Matrix (Fin n) (Fin n) (ZMod 2) :=
    (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ * (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))
  ⟨Matrix.toBilin' M, by
    refine mem_symmBalancedSubmodule_iff.mpr ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr ?_,
      isBalancedBilinForm_iff.mpr fun u v ↦ ?_⟩
    · ext i j
      simp [M, Matrix.mul_apply, mul_comm]
    · have hsym : ((↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
          (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2))).IsSymm := mem_symmConjFinset_iff.mp g.2
      let X : Matrix (Fin n) (Fin n) (ZMod 2) :=
        (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T * (↑g.1 : Matrix (Fin n) (Fin n) (ZMod 2))
      have hXT : (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
          X * (↑g.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [X, mul_assoc]
      simp only [Matrix.toBilin'_apply', Matrix.toLin'_apply, M]
      let Ginv : Matrix (Fin n) (Fin n) (ZMod 2) := ↑g.1⁻¹
      change (T *ᵥ u) ⬝ᵥ ((Ginvᵀ * Ginv) *ᵥ v) = u ⬝ᵥ ((Ginvᵀ * Ginv) *ᵥ (T *ᵥ v))
      calc
        (T *ᵥ u) ⬝ᵥ ((Ginvᵀ * Ginv) *ᵥ v)
            = (T *ᵥ u) ⬝ᵥ (Ginvᵀ *ᵥ (Ginv *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
        _ = ((T *ᵥ u) ᵥ* Ginvᵀ) ⬝ᵥ (Ginv *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
        _ = (Ginv *ᵥ (T *ᵥ u)) ⬝ᵥ (Ginv *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = ((Ginv * T) *ᵥ u) ⬝ᵥ (Ginv *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = ((X * Ginv) *ᵥ u) ⬝ᵥ (Ginv *ᵥ v) := by rw [hXT]
        _ = (X *ᵥ (Ginv *ᵥ u)) ⬝ᵥ (Ginv *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        _ = (Xᵀ *ᵥ (Ginv *ᵥ u)) ⬝ᵥ (Ginv *ᵥ v) := by rw [hsym.eq]
        _ = ((Ginv *ᵥ u) ᵥ* X) ⬝ᵥ (Ginv *ᵥ v) := by rw [Matrix.mulVec_transpose]
        _ = (Ginv *ᵥ u) ⬝ᵥ (X *ᵥ (Ginv *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (Ginv *ᵥ u) ⬝ᵥ ((X * Ginv) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = (Ginv *ᵥ u) ⬝ᵥ ((Ginv * T) *ᵥ v) := by rw [← hXT]
        _ = (Ginv *ᵥ u) ⬝ᵥ (Ginv *ᵥ (T *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
        _ = (u ᵥ* Ginvᵀ) ⬝ᵥ (Ginv *ᵥ (T *ᵥ v)) := by rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Ginvᵀ *ᵥ (Ginv *ᵥ (T *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = u ⬝ᵥ ((Ginvᵀ * Ginv) *ᵥ (T *ᵥ v)) := by rw [Matrix.mulVec_mulVec]⟩

/-- The size of `symmConjFinset T` is bounded above by
`2 ^ symmBalancedDim Λ * Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2))`. -/
theorem card_symmConjFinset_le {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    (symmConjFinset T).card ≤
      2 ^ symmBalancedDim Λ * Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) := by
  classical
  have : Finite (LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun B u v ↦ B u v) fun B₁ B₂ h ↦
      LinearMap.BilinForm.ext fun u v ↦ congr_fun (congr_fun h u) v
  have : Fintype (symmBalancedSubmodule (Matrix.toLin' T)) := Fintype.ofFinite _
  let eFib : symmConjFinset T ≃
      Σ B : symmBalancedSubmodule (Matrix.toLin' T),
        {g : symmConjFinset T // formOfConj g = B} :=
    { toFun := fun g ↦ ⟨formOfConj g, ⟨g, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨B, ⟨g, hg⟩⟩ ↦ by subst hg; rfl }
  have hfib_le : ∀ B : symmBalancedSubmodule (Matrix.toLin' T),
      Fintype.card {g : symmConjFinset T // formOfConj g = B} ≤
        Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) := by
    intro B
    by_cases hne : Nonempty {g : symmConjFinset T // formOfConj g = B}
    · rcases hne with ⟨⟨g₀, hg₀⟩⟩
      let φ : {g : symmConjFinset T // formOfConj g = B} →
          Matrix.orthogonalGroup (Fin n) (ZMod 2) := fun g ↦
        ⟨(↑(g₀.1⁻¹ * g.1.1) : Matrix (Fin n) (Fin n) (ZMod 2)), by
          rw [Matrix.mem_orthogonalGroup_iff']
          have hform : formOfConj g.1 = formOfConj g₀ := g.2.trans hg₀.symm
          have hmat : (↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
              (↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) =
              (↑g₀.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                (↑g₀.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) := by
            apply Matrix.toBilin'.injective
            exact congrArg Subtype.val hform
          calc
            (↑(g₀.1⁻¹ * g.1.1) : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                (↑(g₀.1⁻¹ * g.1.1) : Matrix (Fin n) (Fin n) (ZMod 2))
                = (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                    ((↑g₀.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                      (↑g₀.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) *
                    (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
                  simp [Matrix.transpose_mul, mul_assoc]
            _ = (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                  ((↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ *
                    (↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2))) *
                  (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by rw [← hmat]
            _ = ((↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2)))ᵀ *
                  ((↑g.1.1⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *
                    (↑g.1.1 : Matrix (Fin n) (Fin n) (ZMod 2))) := by
                  rw [Matrix.transpose_mul]
                  simp only [mul_assoc]
            _ = 1 := by simp⟩
      have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ by
        have h1 : (↑(g₀.1⁻¹ * g₁.1.1) : Matrix (Fin n) (Fin n) (ZMod 2)) =
            ↑(g₀.1⁻¹ * g₂.1.1) := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (mul_left_cancel (Units.ext h1)))
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective φ hφ_inj
    · have hempty : IsEmpty {g : symmConjFinset T // formOfConj g = B} := not_nonempty_iff.mp hne
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
  rw [← Fintype.card_coe, Fintype.card_congr eFib, Fintype.card_sigma]
  have hsum : (∑ B : symmBalancedSubmodule (Matrix.toLin' T),
      Fintype.card {g : symmConjFinset T // formOfConj g = B}) ≤
      ∑ _B : symmBalancedSubmodule (Matrix.toLin' T),
        Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) :=
    Finset.sum_le_sum fun B _ ↦ hfib_le B
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    natCard_symmBalancedSubmodule hT]

/-- The size of `symmConjFinset T` is bounded above by
`2 ^ (symmBalancedDim Λ + Nat.choose n 2)`. -/
theorem card_symmConjFinset_le_two_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    (symmConjFinset T).card ≤ 2 ^ (symmBalancedDim Λ + Nat.choose n 2) := by
  calc
    (symmConjFinset T).card
        ≤ 2 ^ symmBalancedDim Λ * Nat.card (Matrix.orthogonalGroup (Fin n) (ZMod 2)) :=
          card_symmConjFinset_le hT
    _ ≤ 2 ^ symmBalancedDim Λ * 2 ^ Nat.choose n 2 :=
        Nat.mul_le_mul_left _ (natCard_orthogonalGroup_zmod2_le n)
    _ = 2 ^ (symmBalancedDim Λ + Nat.choose n 2) := (pow_add 2 _ _).symm

end Papers.arxiv_2607_15294

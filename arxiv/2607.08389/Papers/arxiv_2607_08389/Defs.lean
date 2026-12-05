module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Basic Theory of $q$-Pre-Lie Algebras (Section 2.1, Core Theory)

This module formalizes the core definitions and representation-theoretic characterizations of
Section 2.1 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`),
built directly on `PaperLib`'s bilinear multiplication operators (`LinearMap.commBracket`,
`LinearMap.leftMul`, `LinearMap.IsLeftSymmetric`, `LinearMap.IsLieAdmissible`, `LinearMap.BilinLie`)
and Mathlib's `LieAlgebra`, `LieModule`, and `LeftPreLieAlgebra`.

## Main declarations

* `IsQPreLie`, `IsCompatibleQPreLie`, `IsInvariantBilinearForm`: core definitions of $q$-pre-Lie
  algebras (`q ≠ 0`), compatible $q$-pre-Lie structures on a Lie algebra, and invariant bilinear
  forms.
* `isQPreLie_one_iff_isLeftSymmetric`, `not_isQPreLie_zero`, `isQPreLie_ne_one_iff`,
  `isQPreLie_neg_one_iff`: specialization to $1$-pre-Lie, impossibility of $q = 0$, $q \ne 1$,
  and $-1$-pre-Lie (anti-pre-Lie) algebras.
* `isQPreLie_iff_isAssociative_of_comm`, `isQPreLie_iff_isAssociative_of_comm'`: for `q ≠ 0`, a
  commutative multiplication is $q$-pre-Lie iff it is associative.
* `IsQPreLie.isLieAdmissible`, `leftMulScaledHom`, `isQPreLie_iff_lieModule`: Remark 2.2(3)
  automatic Lie-admissibility and Proposition `\ref{1/qLcirc}` characterization via `(A, q L_∘)`
  being a representation of the associated commutator Lie algebra.
* `exists_nondegenerate_invariantForm_iff`: Proposition `\ref{repequi}` equivalence between a
  nondegenerate invariant bilinear form and a `LieModuleEquiv` between `(A, q L_∘)` and
  `(A*, ad*)` over `BilinLie (commBracket mul)`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Section 2.1
  (`arXiv:2607.08389v3`, lines 354–475), labels `\label{q-pre-Lie-1}`, `\label{repequi}` (Remark
  2.2(5) `\label{trivial}` `halfBracketMul` is
  formalized in `Constructions.lean`).
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap

section CoreDefs

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Definition of a $q$-pre-Lie algebra:
`q ≠ 0`, `q • (a ∘ (b ∘ c) - b ∘ (a ∘ c)) = [a, b] ∘ c`, and
`(q - 1) • ([a, b] ∘ c + [b, c] ∘ a + [c, a] ∘ b) = 0`. -/
def IsQPreLie (q : k) (mul : A →ₗ[k] A →ₗ[k] A) : Prop :=
  q ≠ 0 ∧
  (∀ a b c : A,
    q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
  (∀ a b c : A,
    (q - 1) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
      mul (commBracket mul c a) b) = 0)

/-- Definitional unfolding of `IsQPreLie`. -/
theorem isQPreLie_def (q : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQPreLie q mul ↔
      q ≠ 0 ∧
      (∀ a b c : A,
        q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
      (∀ a b c : A,
        (q - 1) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
          mul (commBracket mul c a) b) = 0) :=
  Iff.rfl

/-- Evaluation form of `IsQPreLie`. -/
@[simp] theorem isQPreLie_iff (q : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQPreLie q mul ↔
      q ≠ 0 ∧
      (∀ a b c : A,
        q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
      (∀ a b c : A,
        (q - 1) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
          mul (commBracket mul c a) b) = 0) :=
  Iff.rfl

/-- Nonvanishing scalar condition `q ≠ 0` extracted from `IsQPreLie`. -/
theorem IsQPreLie.ne_zero {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQPreLie q mul) : q ≠ 0 :=
  h.1

/-- First $q$-pre-Lie identity extracted from `IsQPreLie`. -/
theorem IsQPreLie.eq_one {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQPreLie q mul)
    (a b c : A) :
    q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c :=
  h.2.1 a b c

/-- Second $q$-pre-Lie identity extracted from `IsQPreLie`. -/
theorem IsQPreLie.eq_two {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQPreLie q mul)
    (a b c : A) :
    (q - 1) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
      mul (commBracket mul c a) b) = 0 :=
  h.2.2 a b c

/-- Over a nontrivial commutative ring `k`, a $1$-pre-Lie algebra is precisely a left-symmetric
(left pre-Lie) algebra. -/
theorem isQPreLie_one_iff_isLeftSymmetric [Nontrivial k] (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQPreLie (1 : k) mul ↔ IsLeftSymmetric mul := by
  rw [isQPreLie_iff, isLeftSymmetric_iff]
  constructor
  · intro ⟨_, h1, _⟩ a b c
    have h := h1 a b c
    simp only [one_smul, commBracket_apply, map_sub, LinearMap.sub_apply] at h
    rw [← sub_eq_zero]
    calc
      mul (mul a b) c - mul a (mul b c) - (mul (mul b a) c - mul b (mul a c)) =
          (mul (mul a b) c - mul (mul b a) c) - (mul a (mul b c) - mul b (mul a c)) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  · intro h
    refine ⟨one_ne_zero, fun a b c ↦ ?_, fun a b c ↦ by rw [sub_self, zero_smul]⟩
    have h' := sub_eq_zero.mpr (h a b c)
    simp only [one_smul, commBracket_apply, map_sub, LinearMap.sub_apply]
    rw [← sub_eq_zero]
    calc
      mul a (mul b c) - mul b (mul a c) - (mul (mul a b) c - mul (mul b a) c) =
          -((mul (mul a b) c - mul a (mul b c)) - (mul (mul b a) c - mul b (mul a c))) := by abel
      _ = 0 := by rw [h', neg_zero]

/-- Any Mathlib `LeftPreLieAlgebra k B` over a nontrivial commutative ring `k` is a $1$-pre-Lie
algebra. -/
theorem leftPreLieAlgebra_isQPreLie_one [Nontrivial k] {B : Type*} [LeftPreLieRing B]
    [LeftPreLieAlgebra k B] : IsQPreLie (1 : k) (LinearMap.mul k B) :=
  (isQPreLie_one_iff_isLeftSymmetric _).mpr LeftPreLieAlgebra.isLeftSymmetric_mul

/-- No bilinear multiplication can be a $0$-pre-Lie algebra (`q ∈ k^\times`). -/
theorem not_isQPreLie_zero (mul : A →ₗ[k] A →ₗ[k] A) : ¬ IsQPreLie (0 : k) mul :=
  fun h ↦ h.ne_zero rfl

/-- For field scalars `q ≠ 0` and `q ≠ 1`, the second $q$-pre-Lie identity drops `q - 1`
(Remark 2.2(2)). -/
theorem isQPreLie_ne_one_iff {F : Type*} [Field F] [Module F A] {q : F} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (mul : A →ₗ[F] A →ₗ[F] A) :
    IsQPreLie q mul ↔
      (∀ a b c : A,
        q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
      (∀ a b c : A,
        mul (commBracket mul a b) c + mul (commBracket mul b c) a +
          mul (commBracket mul c a) b = 0) := by
  rw [isQPreLie_iff]
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, fun a b c ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hq0, h1, fun a b c ↦ ?_⟩⟩
  · exact (smul_eq_zero_iff_right hq1').mp (h2 a b c)
  · exact (smul_eq_zero_iff_right hq1').mpr (h2 a b c)

/-- Over a field with `(2 : F) ≠ 0`, a `-1`-pre-Lie algebra is precisely an anti-pre-Lie
algebra (`\cite{LB}`). -/
theorem isQPreLie_neg_one_iff {F : Type*} [Field F] [Module F A] (h2 : (2 : F) ≠ 0)
    (mul : A →ₗ[F] A →ₗ[F] A) :
    IsQPreLie (-1 : F) mul ↔
      (∀ a b c : A,
        -(mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
      (∀ a b c : A,
        mul (commBracket mul a b) c + mul (commBracket mul b c) a +
          mul (commBracket mul c a) b = 0) := by
  have hne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have : (2 : F) = 0 := by rw [show (2 : F) = 1 - (-1) by ring, h, sub_self]
    exact h2 this
  rw [isQPreLie_ne_one_iff hne0 hne1 mul]
  simp only [neg_smul, one_smul]

/-- A compatible $q$-pre-Lie algebra structure on a Lie algebra `(L, [·, ·])` is a bilinear
product `mul` satisfying `IsQPreLie q mul` whose commutator bracket agrees with `[·, ·]`. -/
def IsCompatibleQPreLie {L : Type*} [LieRing L] [LieAlgebra k L]
    (q : k) (mul : L →ₗ[k] L →ₗ[k] L) : Prop :=
  IsQPreLie q mul ∧ ∀ x y : L, commBracket mul x y = ⁅x, y⁆

/-- Definitional unfolding of `IsCompatibleQPreLie`. -/
theorem isCompatibleQPreLie_def {L : Type*} [LieRing L] [LieAlgebra k L]
    (q : k) (mul : L →ₗ[k] L →ₗ[k] L) :
    IsCompatibleQPreLie q mul ↔
      IsQPreLie q mul ∧ ∀ x y : L, commBracket mul x y = ⁅x, y⁆ :=
  Iff.rfl

/-- Characterization of `IsCompatibleQPreLie`. -/
@[simp] theorem isCompatibleQPreLie_iff {L : Type*} [LieRing L] [LieAlgebra k L]
    (q : k) (mul : L →ₗ[k] L →ₗ[k] L) :
    IsCompatibleQPreLie q mul ↔
      IsQPreLie q mul ∧ ∀ x y : L, mul x y - mul y x = ⁅x, y⁆ :=
  Iff.rfl

/-- Extract the underlying `IsQPreLie` condition from `IsCompatibleQPreLie`. -/
theorem IsCompatibleQPreLie.isQPreLie {L : Type*} [LieRing L] [LieAlgebra k L]
    {q : k} {mul : L →ₗ[k] L →ₗ[k] L} (h : IsCompatibleQPreLie q mul) :
    IsQPreLie q mul :=
  h.1

/-- Nonvanishing scalar condition `q ≠ 0` extracted from `IsCompatibleQPreLie`. -/
theorem IsCompatibleQPreLie.ne_zero {L : Type*} [LieRing L] [LieAlgebra k L]
    {q : k} {mul : L →ₗ[k] L →ₗ[k] L} (h : IsCompatibleQPreLie q mul) :
    q ≠ 0 :=
  h.isQPreLie.ne_zero

/-- An invariant bilinear form on `(A, mul)` satisfies `q • B(a ∘ b, c) = -B(b, [a, c])`. -/
def IsInvariantBilinearForm (q : k) (mul : A →ₗ[k] A →ₗ[k] A)
    (B : LinearMap.BilinForm k A) : Prop :=
  ∀ a b c : A, q • B (mul a b) c = -B b (commBracket mul a c)

/-- Definitional unfolding of `IsInvariantBilinearForm`. -/
theorem isInvariantBilinearForm_def (q : k) (mul : A →ₗ[k] A →ₗ[k] A)
    (B : LinearMap.BilinForm k A) :
    IsInvariantBilinearForm q mul B ↔
      ∀ a b c : A, q • B (mul a b) c = -B b (commBracket mul a c) :=
  Iff.rfl

/-- Evaluation characterization of `IsInvariantBilinearForm`. -/
@[simp] theorem isInvariantBilinearForm_iff (q : k) (mul : A →ₗ[k] A →ₗ[k] A)
    (B : LinearMap.BilinForm k A) :
    IsInvariantBilinearForm q mul B ↔
      ∀ a b c : A, q • B (mul a b) c = -B b (commBracket mul a c) :=
  Iff.rfl

end CoreDefs

section CommutativeChar

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Proposition (Section 2.1): When `q ≠ 0` and `mul` is commutative, `(A, mul)` is a $q$-pre-Lie
algebra if and only if `(A, mul)` is associative. -/
theorem isQPreLie_iff_isAssociative_of_comm {q : k} (hq : q ≠ 0)
    (mul : A →ₗ[k] A →ₗ[k] A) (hcomm : ∀ a b : A, mul a b = mul b a) :
    IsQPreLie q mul ↔ IsAssociative mul := by
  have hbr : ∀ a b : A, commBracket mul a b = 0 := fun a b ↦ by
    rw [commBracket_apply, hcomm a b, sub_self]
  rw [isQPreLie_iff, isAssociative_iff]
  constructor
  · intro ⟨_, h1, _⟩ a b c
    have h := h1 c a b
    rw [hbr c a, map_zero, LinearMap.zero_apply, smul_eq_zero] at h
    rcases h with rfl | hsub
    · exact absurd rfl hq
    · have hc : mul c (mul a b) = mul a (mul c b) := sub_eq_zero.mp hsub
      calc
        mul (mul a b) c = mul c (mul a b) := hcomm _ _
        _ = mul a (mul c b) := hc
        _ = mul a (mul b c) := by rw [hcomm c b]
  · intro hass
    refine ⟨hq, fun a b c ↦ ?_, fun a b c ↦ by simp [hbr]⟩
    rw [hbr a b, map_zero, LinearMap.zero_apply]
    have hdiff : mul a (mul b c) - mul b (mul a c) = 0 := by
      rw [← hass a b c, hcomm a b, hass b a c, sub_self]
    rw [hdiff, smul_zero]

/-- Unbundled form of the commutative characterization: a commutative multiplication is
$q$-pre-Lie if and only if `q ≠ 0` and `(A, mul)` is associative. -/
theorem isQPreLie_iff_isAssociative_of_comm' {q : k} (mul : A →ₗ[k] A →ₗ[k] A)
    (hcomm : ∀ a b : A, mul a b = mul b a) :
    IsQPreLie q mul ↔ q ≠ 0 ∧ IsAssociative mul :=
  ⟨fun h ↦ ⟨h.ne_zero, (isQPreLie_iff_isAssociative_of_comm h.ne_zero mul hcomm).mp h⟩,
   fun ⟨hq, hass⟩ ↦ (isQPreLie_iff_isAssociative_of_comm hq mul hcomm).mpr hass⟩

end CommutativeChar

section LieModuleCharacterization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Every $q$-pre-Lie algebra is automatically Lie-admissible
(Remark 2.2(3) and Proposition `\ref{1/qLcirc}`). -/
theorem IsQPreLie.isLieAdmissible {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQPreLie q mul) :
    IsLieAdmissible mul := by
  intro a b c
  have h1 : ∀ x y z : A,
      q • (mul x (mul y z) - mul y (mul x z)) = mul (commBracket mul x y) z :=
    h.eq_one
  have hsum :
      q • cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) a b c =
        (1 - q) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
          mul (commBracket mul c a) b) := by
    have ha := h1 a b c
    have hb := h1 b c a
    have hc := h1 c a b
    have hkey :
        q • cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) a b c =
          (q • (mul a (mul b c) - mul b (mul a c)) +
            q • (mul b (mul c a) - mul c (mul b a)) +
            q • (mul c (mul a b) - mul a (mul c b))) -
            q • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
              mul (commBracket mul c a) b) := by
      simp only [cyclicSum_apply, smul_add, commBracket_apply, map_sub, LinearMap.sub_apply,
        smul_sub]
      abel
    rw [hkey, ha, hb, hc, sub_smul, one_smul]
  have h2 := h.eq_two a b c
  have h1q : (1 - q) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
      mul (commBracket mul c a) b) = 0 := by
    rw [show (1 - q : k) = -(q - 1) by ring, neg_smul, h2, neg_zero]
  rw [h1q, smul_eq_zero] at hsum
  exact hsum.resolve_left h.ne_zero

/-- For a $q$-pre-Lie algebra `(A, mul)`, the scaled left multiplication `q • L_∘` is a Lie
algebra homomorphism from the associated commutator Lie algebra `BilinLie (commBracket mul)`
into `Module.End k A` (Proposition `\ref{1/qLcirc}`). -/
def leftMulScaledHom {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (hqpre : IsQPreLie q mul) :
    let := BilinLie.lieRing (commBracket_self mul) hqpre.isLieAdmissible
    let := BilinLie.lieAlgebra (commBracket_self mul) hqpre.isLieAdmissible
    BilinLie (commBracket mul) →ₗ⁅k⁆ Module.End k A :=
  let := BilinLie.lieRing (commBracket_self mul) hqpre.isLieAdmissible
  let := BilinLie.lieAlgebra (commBracket_self mul) hqpre.isLieAdmissible
  { toFun := fun a ↦ q • leftMul mul (ofBilinLie (commBracket mul) a)
    map_add' := fun a b ↦ by rw [map_add, leftMul_add, smul_add]
    map_smul' := fun r a ↦ by
      rw [RingHom.id_apply, map_smul, leftMul_smul, smul_comm r q]
    map_lie' := fun {a b} ↦ by
      ext c
      change q • mul (ofBilinLie (commBracket mul) ⁅a, b⁆) c =
        q • mul (ofBilinLie (commBracket mul) a)
          (q • mul (ofBilinLie (commBracket mul) b) c) -
        q • mul (ofBilinLie (commBracket mul) b)
          (q • mul (ofBilinLie (commBracket mul) a) c)
      rw [ofBilinLie_lie, map_smul, map_smul, ← smul_sub, ← smul_sub, hqpre.eq_one] }

/-- Evaluation formula for `leftMulScaledHom`. -/
@[simp] theorem leftMulScaledHom_apply {q : k} {mul : A →ₗ[k] A →ₗ[k] A}
    (hqpre : IsQPreLie q mul) (a : BilinLie (commBracket mul)) (b : A) :
    leftMulScaledHom hqpre a b = q • mul (ofBilinLie (commBracket mul) a) b := by
  unfold leftMulScaledHom
  rfl

/-- Characterization (Proposition `\ref{1/qLcirc}`): for `q ≠ 0`, `(A, mul)` is a $q$-pre-Lie
algebra if and only if `(A, [·, ·])` is a Lie algebra and `(A, q L_∘)` is a representation
of it. -/
theorem isQPreLie_iff_lieModule {q : k} (hq : q ≠ 0) (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQPreLie q mul ↔
      IsLieAdmissible mul ∧
        ∀ a b c : A,
          q • mul (commBracket mul a b) c =
            q • mul a (q • mul b c) - q • mul b (q • mul a c) := by
  constructor
  · intro h
    refine ⟨h.isLieAdmissible, fun a b c ↦ ?_⟩
    have h1 := h.eq_one a b c
    calc
      q • mul (commBracket mul a b) c =
          q • (q • (mul a (mul b c) - mul b (mul a c))) := by rw [h1]
      _ = q • mul a (q • mul b c) - q • mul b (q • mul a c) := by
          simp only [map_smul, smul_sub]
  · intro ⟨hlie, hrep⟩
    have h1 : ∀ a b c : A,
        q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c := by
      intro a b c
      have hr := hrep a b c
      rw [map_smul, map_smul, ← smul_sub, ← smul_sub] at hr
      exact smul_right_injective A hq hr.symm
    refine ⟨hq, h1, fun a b c ↦ ?_⟩
    have hcyc := hlie a b c
    have hzero :
        q • cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) a b c = 0 := by
      rw [hcyc, smul_zero]
    have hkey :
        q • cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) a b c =
          (q • (mul a (mul b c) - mul b (mul a c)) +
            q • (mul b (mul c a) - mul c (mul b a)) +
            q • (mul c (mul a b) - mul a (mul c b))) -
            q • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
              mul (commBracket mul c a) b) := by
      simp only [cyclicSum_apply, smul_add, commBracket_apply, map_sub, LinearMap.sub_apply,
        smul_sub]
      abel
    rw [hkey, h1 a b c, h1 b c a, h1 c a b] at hzero
    have h1q : (1 - q) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
        mul (commBracket mul c a) b) = 0 := by
      rw [sub_smul, one_smul]
      exact hzero
    rw [show (q - 1 : k) = -(1 - q) by ring, neg_smul, h1q, neg_zero]

/-- Proposition `\ref{repequi}`: For a finite-dimensional $q$-pre-Lie algebra `(A, mul)`, there
exists a nondegenerate invariant bilinear form on `(A, mul)` if and only if the scaled
left-multiplication representation `(A, q L_∘)` is isomorphic to the coadjoint representation
`(A*, ad*)` of the associated Lie algebra `BilinLie (commBracket mul)`. -/
theorem exists_nondegenerate_invariantForm_iff [FiniteDimensional k A]
    {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (hqpre : IsQPreLie q mul) :
    (∃ B : LinearMap.BilinForm k A, B.Nondegenerate ∧ IsInvariantBilinearForm q mul B) ↔
      let := BilinLie.lieRing (commBracket_self mul) hqpre.isLieAdmissible
      let := BilinLie.lieAlgebra (commBracket_self mul) hqpre.isLieAdmissible
      let := LieRingModule.compLieHom A (leftMulScaledHom hqpre)
      let := LieModule.compLieHom A (leftMulScaledHom hqpre)
      Nonempty
        (A ≃ₗ⁅k, BilinLie (commBracket mul)⁆ Module.Dual k (BilinLie (commBracket mul))) := by
  let _ := BilinLie.lieRing (commBracket_self mul) hqpre.isLieAdmissible
  let _ := BilinLie.lieAlgebra (commBracket_self mul) hqpre.isLieAdmissible
  let _ := LieRingModule.compLieHom A (leftMulScaledHom hqpre)
  let _ := LieModule.compLieHom A (leftMulScaledHom hqpre)
  constructor
  · rintro ⟨B, hBnd, hBinv⟩
    let φ₀ : A ≃ₗ[k] Module.Dual k A := B.toDual hBnd
    let ψ : Module.Dual k A ≃ₗ[k] Module.Dual k (BilinLie (commBracket mul)) :=
      { toFun := fun f ↦ f.comp (ofBilinLie (commBracket mul)).toLinearMap
        invFun := fun g ↦ g.comp (toBilinLie (commBracket mul)).toLinearMap
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : A ≃ₗ[k] Module.Dual k (BilinLie (commBracket mul)) := φ₀.trans ψ
    refine ⟨{
      toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := e.map_smul
      map_lie' := fun {x a} ↦ by
        ext y
        change B (q • mul (ofBilinLie (commBracket mul) x) a) (ofBilinLie (commBracket mul) y) =
          -B a (ofBilinLie (commBracket mul) ⁅x, y⁆)
        rw [map_smul, LinearMap.smul_apply, ofBilinLie_lie]
        exact hBinv (ofBilinLie (commBracket mul) x) a (ofBilinLie (commBracket mul) y) }⟩
  · rintro ⟨φ⟩
    let B : LinearMap.BilinForm k A :=
      { toFun := fun a ↦ (φ a).comp (toBilinLie (commBracket mul)).toLinearMap
        map_add' := fun a₁ a₂ ↦ by
          ext b
          simp
        map_smul' := fun r a ↦ by
          ext b
          simp }
    have hBl : B.SeparatingLeft := fun a ha ↦ by
      apply φ.injective
      ext y
      have h' := ha (ofBilinLie (commBracket mul) y)
      change (φ a) (toBilinLie (commBracket mul) (ofBilinLie (commBracket mul) y)) = 0 at h'
      rw [toBilinLie_ofBilinLie] at h'
      simpa using h'
    have hBr : B.SeparatingRight := fun c hc ↦ by
      by_contra hc0
      obtain ⟨f₀, hf₀⟩ := Module.Projective.exists_dual_ne_zero k hc0
      let f : Module.Dual k (BilinLie (commBracket mul)) :=
        f₀.comp (ofBilinLie (commBracket mul)).toLinearMap
      have h0 : B (φ.symm f) c = 0 := hc (φ.symm f)
      have h1 : B (φ.symm f) c = f (toBilinLie (commBracket mul) c) := by
        simp [B]
      rw [h1] at h0
      exact hf₀ (by simpa [f] using h0)
    refine ⟨B, ⟨hBl, hBr⟩, fun a b c ↦ ?_⟩
    have hlieEq := φ.map_lie (toBilinLie (commBracket mul) a) b
    have hpt := LinearMap.congr_fun hlieEq (toBilinLie (commBracket mul) c)
    simpa [B, LieRingModule.compLieHom_apply, leftMulScaledHom_apply, Module.Dual.lie_apply,
      toBilinLie_bracket] using hpt

end LieModuleCharacterization

section AlgEquiv

/-- Algebraic isomorphism predicate between two bilinear multiplications `(A, mulA)` and
`(B, mulB)` over `k`. -/
def IsQPreLieAlgEquiv {k A B : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (mulA : A →ₗ[k] A →ₗ[k] A) (mulB : B →ₗ[k] B →ₗ[k] B) :
    Prop :=
  ∃ e : A ≃ₗ[k] B, ∀ x y : A, e (mulA x y) = mulB (e x) (e y)

/-- Definitional unfolding of `IsQPreLieAlgEquiv`. -/
theorem isQPreLieAlgEquiv_def {k A B : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (mulA : A →ₗ[k] A →ₗ[k] A) (mulB : B →ₗ[k] B →ₗ[k] B) :
    IsQPreLieAlgEquiv mulA mulB ↔
      ∃ e : A ≃ₗ[k] B, ∀ x y : A, e (mulA x y) = mulB (e x) (e y) :=
  Iff.rfl

/-- Evaluation form of `IsQPreLieAlgEquiv`. -/
@[simp] theorem isQPreLieAlgEquiv_iff {k A B : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (mulA : A →ₗ[k] A →ₗ[k] A) (mulB : B →ₗ[k] B →ₗ[k] B) :
    IsQPreLieAlgEquiv mulA mulB ↔
      ∃ e : A ≃ₗ[k] B, ∀ x y : A, e (mulA x y) = mulB (e x) (e y) :=
  Iff.rfl

end AlgEquiv

end Papers.arxiv_2607_08389

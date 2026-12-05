module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Minimal Projections, Weak*-Continuous Operators, and Weak* Projection Constants

This module develops the general operator-theoretic preliminaries for minimal projections onto
subspaces of normed spaces, weak*-continuous operators and projections on continuous dual spaces
`StrongDual 𝕜 X`, coordinate coding of finite-rank weak*-continuous operators by vectors in the
predual `X`, and the equality between the weak* projection constant and the ordinary relative
projection constant of any finite-dimensional subspace `W ⊆ StrongDual 𝕜 X` via the principle of
local reflexivity.

## Main declarations

- `Papers.arxiv_2604_10771.isMinimalProjection`: predicate that `P : X →L[𝕜] M` is a continuous
  linear retraction onto `M` attaining `‖P‖ₑ = M.relativeProjectionConstant`, together with
  optimality characterization `isMinimalProjection_iff_forall_norm_le`, real-norm extraction
  `isMinimalProjection_norm_eq_toReal`, boundary evaluations on `⊥` and `⊤`, and isometric
  transport `conjProjection`, `conjProjection_isMinimalProjection_iff`,
  `exists_isMinimalProjection_iff`, and `existsUnique_isMinimalProjection_iff`.
- `Papers.arxiv_2604_10771.isWeakStarContinuous`: weak*-to-weak* continuity of a bounded linear
  operator `T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X`, with `@[simp]` continuity of Banach
  transposes `isWeakStarContinuous_precomp` and closure under `0`, `id`, `+`, `-`, scalar
  multiplication, composition, and finite sums.
- `Papers.arxiv_2604_10771.isWeakStarContinuousProjection`,
  `Papers.arxiv_2604_10771.isWeakStarMinimalProjection`: weak*-continuous retractions and
  weak*-continuous minimal projections onto a subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)`.
- `Papers.arxiv_2604_10771.isWeakStarContinuous_subtypeL_comp_iff_basis`,
  `Papers.arxiv_2604_10771.isWeakStarContinuous_subtypeL_comp_iff_exists_basis`,
  `Papers.arxiv_2604_10771.isWeakStarContinuousProjection_iff_basis`: representation of
  weak*-continuous operators `Q : StrongDual 𝕜 X →L[𝕜] W` onto finite-dimensional dual subspaces in
  the form `Q g = ∑ i, g (φ i) • b i` for predual vectors `φ : ι → X`.
- `Papers.arxiv_2604_10771.weakStarProjectionConstant`: weak* relative projection constant
  `λ_{w*}(W, X*)` in `ℝ≥0∞`.
- `Papers.arxiv_2604_10771.weakStarProjectionConstant_eq_relativeProjectionConstant`: equality
  `λ_{w*}(W, X*) = λ(W, X*)` for every finite-dimensional subspace `W` of `StrongDual 𝕜 X` over
  `𝕜 ∈ {ℝ, ℂ}`, proved via `LinearIsometry.exists_continuousLinearMap_of_doubleDual_norm_le_mul`.

## Source correspondence

Corresponds to `main.tex`:
- Introduction (`lines 95–100`): `isMinimalProjection`, `isMinimalProjection_iff_forall_norm_le`,
  `conjProjection_isMinimalProjection_iff`.
- Weak* projection constant (`lines 178–187`): `isWeakStarContinuous`,
  `isWeakStarContinuousProjection`, `isWeakStarMinimalProjection`, `weakStarProjectionConstant`,
  `relativeProjectionConstant_le_weakStarProjectionConstant`.
- `\label{prop:wstar-equals-lambda}` (Proposition 2.1, `lines 190–242`):
  `exists_isWeakStarContinuousProjection_norm_le_mul`,
  `weakStarProjectionConstant_eq_relativeProjectionConstant`.
- `\label{lem:wstar-coded}` (general predual weak* coding underlying Lemma 2.2 and Section 3,
  `lines 246–267`): `isWeakStarContinuous_subtypeL_comp_iff_basis`,
  `isWeakStarContinuous_subtypeL_comp_iff_exists_basis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module NormedSpace Set
open scoped BigOperators ENNReal NNReal

/-! ### Minimal projections onto subspaces and isometric transport -/

section MinimalSeminormed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator `P : X →L[𝕜] M` is a **minimal projection** onto a subspace
`M : Submodule 𝕜 X` if `P` restricts to the identity on `M` and its extended operator norm attains
`M.relativeProjectionConstant`. -/
def isMinimalProjection (M : Submodule 𝕜 X) (P : X →L[𝕜] M) : Prop :=
  (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant

/-- Definitional unfolding of `isMinimalProjection`. -/
theorem isMinimalProjection_def (M : Submodule 𝕜 X) (P : X →L[𝕜] M) :
    isMinimalProjection M P = ((∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant) :=
  (rfl)

/-- Defining equivalence for `isMinimalProjection`. -/
@[simp, grind =]
theorem isMinimalProjection_iff {M : Submodule 𝕜 X} {P : X →L[𝕜] M} :
    isMinimalProjection M P ↔ (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant :=
  Iff.rfl

/-- Every minimal projection `P : X →L[𝕜] M` fixes all elements of `M`. -/
theorem isMinimalProjection_apply_eq {M : Submodule 𝕜 X} {P : X →L[𝕜] M}
    (hP : isMinimalProjection M P) (y : M) : P y = y :=
  hP.1 y

/-- The extended operator norm of a minimal projection onto `M` equals
`M.relativeProjectionConstant`. -/
theorem isMinimalProjection_enorm_eq {M : Submodule 𝕜 X} {P : X →L[𝕜] M}
    (hP : isMinimalProjection M P) : ‖P‖ₑ = M.relativeProjectionConstant :=
  hP.2

/-- The real operator norm of a minimal projection onto `M` equals
`M.relativeProjectionConstant.toReal`. -/
theorem isMinimalProjection_norm_eq_toReal {M : Submodule 𝕜 X} {P : X →L[𝕜] M}
    (hP : isMinimalProjection M P) : ‖P‖ = M.relativeProjectionConstant.toReal := by
  rw [← isMinimalProjection_enorm_eq hP, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg P)]

/-- A minimal projection onto `M` has operator norm at most that of any continuous linear
retraction onto `M`. -/
theorem isMinimalProjection_norm_le_of_retraction {M : Submodule 𝕜 X} {P Q : X →L[𝕜] M}
    (hP : isMinimalProjection M P) (hQ : ∀ y : M, Q y = y) : ‖P‖ ≤ ‖Q‖ := by
  have hle : ‖P‖ₑ ≤ ‖Q‖ₑ := by
    rw [isMinimalProjection_enorm_eq hP]
    exact M.relativeProjectionConstant_le_of_retraction Q hQ
  rw [← ofReal_norm, ← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg Q)).mp hle

/-- Optimality characterization of `isMinimalProjection`: `P` is a minimal projection onto `M` if
and only if `P` is a continuous linear retraction onto `M` whose operator norm is less than or
equal to that of every continuous linear retraction `Q : X →L[𝕜] M`. -/
theorem isMinimalProjection_iff_forall_norm_le {M : Submodule 𝕜 X} {P : X →L[𝕜] M} :
    isMinimalProjection M P ↔
      (∀ y : M, P y = y) ∧ ∀ Q : X →L[𝕜] M, (∀ y : M, Q y = y) → ‖P‖ ≤ ‖Q‖ := by
  constructor
  · intro hP
    exact ⟨isMinimalProjection_apply_eq hP,
      fun Q hQ ↦ isMinimalProjection_norm_le_of_retraction hP hQ⟩
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, le_antisymm ?_ (M.relativeProjectionConstant_le_of_retraction P hP)⟩
    rw [M.le_relativeProjectionConstant_iff]
    intro Q hQ
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmin Q hQ)

/-- The zero operator is a minimal projection onto the zero subspace `⊥`. -/
theorem isMinimalProjection_zero_bot :
    isMinimalProjection (⊥ : Submodule 𝕜 X) (0 : X →L[𝕜] (⊥ : Submodule 𝕜 X)) := by
  refine ⟨fun _ ↦ Subsingleton.elim _ _, ?_⟩
  rw [Submodule.relativeProjectionConstant_bot, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

end MinimalSeminormed

section MinimalNormed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- On a nontrivial normed space `X`, the identity operator corestricted to `⊤ : Submodule 𝕜 X` is
a minimal projection onto `⊤`. -/
theorem isMinimalProjection_id_top [Nontrivial X] :
    isMinimalProjection (⊤ : Submodule 𝕜 X)
      ((ContinuousLinearMap.id 𝕜 X).codRestrict ⊤ fun _ ↦ Submodule.mem_top) := by
  let P : X →L[𝕜] (⊤ : Submodule 𝕜 X) :=
    (ContinuousLinearMap.id 𝕜 X).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  have hP_retract : ∀ y : (⊤ : Submodule 𝕜 X), P y = y := fun _ ↦ Subtype.ext rfl
  refine ⟨hP_retract, ?_⟩
  rw [Submodule.relativeProjectionConstant_top]
  refine le_antisymm ?_ ?_
  · have hP_le : ‖P‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        exact le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hP_le
  · have h1 : (1 : ℝ≥0∞) = (⊤ : Submodule 𝕜 X).relativeProjectionConstant :=
      Submodule.relativeProjectionConstant_top.symm
    rw [h1]
    exact Submodule.relativeProjectionConstant_le_of_retraction P hP_retract

end MinimalNormed

section Transport

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Conjugation by a linear isometric equivalence `U : X ≃ₗᵢ[𝕜] Y` transports continuous linear
operators `X →L[𝕜] M` isometrically onto `Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap`. -/
def conjProjection (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) :
    (X →L[𝕜] M) ≃ₗᵢ[𝕜] (Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap) :=
  let eM : M ≃ₗᵢ[𝕜] M.map U.toLinearEquiv.toLinearMap := U.submoduleMap M
  { toFun := fun P ↦
      eM.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    invFun := fun Q ↦
      eM.symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp U.toLinearIsometry.toContinuousLinearMap)
    left_inv := fun P ↦ by
      ext x
      change (U.symm (U (P (U.symm (U x)))) : X) = (P x : X)
      simp
    right_inv := fun Q ↦ by
      ext y
      change (U (U.symm (Q (U (U.symm y)))) : Y) = (Q y : Y)
      simp
    map_add' := fun P₁ P₂ ↦ by
      ext y
      simp
    map_smul' := fun c P ↦ by
      ext y
      simp
    norm_map' := fun P ↦ by
      let Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap :=
        eM.toLinearIsometry.toContinuousLinearMap.comp
          (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
      change ‖Q‖ = ‖P‖
      refine le_antisymm ?_ ?_
      · refine Q.opNorm_le_bound (norm_nonneg P) fun y ↦ ?_
        calc ‖Q y‖ = ‖eM (P (U.symm y))‖ := rfl
          _ = ‖P (U.symm y)‖ := eM.norm_map _
          _ ≤ ‖P‖ * ‖U.symm y‖ := P.le_opNorm _
          _ = ‖P‖ * ‖y‖ := by rw [U.symm.norm_map]
      · refine P.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_
        have hx : P x = eM.symm (Q (U x)) := by simp [Q]
        calc ‖P x‖ = ‖Q (U x)‖ := by rw [hx, eM.symm.norm_map]
          _ ≤ ‖Q‖ * ‖U x‖ := Q.le_opNorm (U x)
          _ = ‖Q‖ * ‖x‖ := by rw [U.norm_map] }

/-- Defining formula for `conjProjection`. -/
theorem conjProjection_def (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) (P : X →L[𝕜] M) :
    conjProjection U M P =
      (U.submoduleMap M).toLinearIsometry.toContinuousLinearMap.comp
        (P.comp U.symm.toLinearIsometry.toContinuousLinearMap) :=
  (rfl)

/-- Coordinate evaluation of `conjProjection` in the ambient space `Y`. -/
@[simp, grind =]
theorem coe_conjProjection_apply (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) (P : X →L[𝕜] M) (y : Y) :
    (conjProjection U M P y : Y) = U (P (U.symm y)) :=
  (rfl)

/-- Coordinate evaluation of `(conjProjection U M).symm` in `X`. -/
@[simp, grind =]
theorem coe_conjProjection_symm_apply (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X)
    (Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap) (x : X) :
    ((conjProjection U M).symm Q x : X) = U.symm (Q (U x)) :=
  (rfl)

/-- `conjProjection U M P` is a retraction onto `M.map U` if and only if `P` is a retraction onto
`M`. -/
theorem forall_conjProjection_eq_self_iff (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) (P : X →L[𝕜] M) :
    (∀ z : M.map U.toLinearEquiv.toLinearMap, conjProjection U M P z = z) ↔ ∀ y : M, P y = y := by
  constructor
  · intro h y
    have hz : conjProjection U M P (U.submoduleMap M y) = U.submoduleMap M y :=
      h (U.submoduleMap M y)
    apply Subtype.ext
    have hval := congrArg (fun w : M.map U.toLinearEquiv.toLinearMap ↦ U.symm (w : Y)) hz
    simpa using hval
  · rintro h ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change U (P (U.symm (U y))) = U y
    rw [U.symm_apply_apply]
    exact congrArg U (congrArg Subtype.val (h ⟨y, hy⟩))

/-- Isometric transport of `isMinimalProjection` along `U : X ≃ₗᵢ[𝕜] Y`. -/
theorem conjProjection_isMinimalProjection_iff (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X)
    (P : X →L[𝕜] M) :
    isMinimalProjection (M.map U.toLinearEquiv.toLinearMap) (conjProjection U M P) ↔
      isMinimalProjection M P := by
  rw [isMinimalProjection_iff_forall_norm_le,
    isMinimalProjection_iff_forall_norm_le, forall_conjProjection_eq_self_iff U M P]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h Q hQ
    have hQ' : ∀ z : M.map U.toLinearEquiv.toLinearMap, conjProjection U M Q z = z :=
      (forall_conjProjection_eq_self_iff U M Q).mpr hQ
    simpa [LinearIsometryEquiv.norm_map] using h (conjProjection U M Q) hQ'
  · intro h Q hQ
    let P₀ : X →L[𝕜] M := (conjProjection U M).symm Q
    have hQ_eq : conjProjection U M P₀ = Q := (conjProjection U M).apply_symm_apply Q
    have hP₀ : ∀ y : M, P₀ y = y :=
      (forall_conjProjection_eq_self_iff U M P₀).mp (hQ_eq.symm ▸ hQ)
    calc ‖conjProjection U M P‖ = ‖P‖ := (conjProjection U M).norm_map P
      _ ≤ ‖P₀‖ := h P₀ hP₀
      _ = ‖Q‖ := (conjProjection U M).symm.norm_map Q

/-- Symmetric form of isometric transport for `isMinimalProjection` on an operator
`Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap`. -/
theorem isMinimalProjection_map_iff (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X)
    (Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap) :
    isMinimalProjection (M.map U.toLinearEquiv.toLinearMap) Q ↔
      isMinimalProjection M ((conjProjection U M).symm Q) := by
  simpa using (conjProjection_isMinimalProjection_iff U M ((conjProjection U M).symm Q))

/-- Existence of a minimal projection is invariant under linear isometric equivalence of ambient
spaces. -/
theorem exists_isMinimalProjection_iff (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) :
    (∃ Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap,
      isMinimalProjection (M.map U.toLinearEquiv.toLinearMap) Q) ↔
      ∃ P : X →L[𝕜] M, isMinimalProjection M P :=
  (conjProjection U M).toEquiv.symm.exists_congr (isMinimalProjection_map_iff U M)

/-- Unique existence of a minimal projection is invariant under linear isometric equivalence of
ambient spaces. -/
theorem existsUnique_isMinimalProjection_iff (U : X ≃ₗᵢ[𝕜] Y) (M : Submodule 𝕜 X) :
    (∃! Q : Y →L[𝕜] M.map U.toLinearEquiv.toLinearMap,
      isMinimalProjection (M.map U.toLinearEquiv.toLinearMap) Q) ↔
      ∃! P : X →L[𝕜] M, isMinimalProjection M P :=
  (conjProjection U M).toEquiv.symm.existsUnique_congr (isMinimalProjection_map_iff U M)

end Transport

/-! ### Weak*-continuous operators and projections on `StrongDual 𝕜 X` -/

section WeakStar

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded linear operator `T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X` is **weak*-continuous** if
its induced map `WeakDual 𝕜 X → WeakDual 𝕜 X` is continuous for the weak* topology. -/
def isWeakStarContinuous (T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) : Prop :=
  Continuous (fun φ : WeakDual 𝕜 X ↦ StrongDual.toWeakDual (T (WeakDual.toStrongDual φ)))

/-- Definitional unfolding of `isWeakStarContinuous`. -/
theorem isWeakStarContinuous_def (T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
    isWeakStarContinuous T =
      Continuous (fun φ : WeakDual 𝕜 X ↦ StrongDual.toWeakDual (T (WeakDual.toStrongDual φ))) :=
  (rfl)

/-- Defining equivalence for `isWeakStarContinuous`. -/
@[grind =]
theorem isWeakStarContinuous_iff {T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X} :
    isWeakStarContinuous T ↔
      Continuous (fun φ : WeakDual 𝕜 X ↦ StrongDual.toWeakDual (T (WeakDual.toStrongDual φ))) :=
  Iff.rfl

/-- Pointwise evaluation criterion for `isWeakStarContinuous`: `T` is weak*-continuous if and only
if `φ ↦ (T φ) x` is continuous on `WeakDual 𝕜 X` for every `x : X`. -/
theorem isWeakStarContinuous_iff_forall_eval {T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X} :
    isWeakStarContinuous T ↔
      ∀ x : X, Continuous (fun φ : WeakDual 𝕜 X ↦ T (WeakDual.toStrongDual φ) x) :=
  ⟨fun hT x ↦ (WeakDual.eval_continuous x).comp hT, WeakDual.continuous_of_continuous_eval⟩

/-- Every Banach transpose `ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X`
of a bounded operator `S : X →L[𝕜] X` is weak*-continuous. -/
@[simp]
theorem isWeakStarContinuous_precomp (S : X →L[𝕜] X) :
    isWeakStarContinuous (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :=
  WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.eval_continuous (S x)

/-- The zero operator on `StrongDual 𝕜 X` is weak*-continuous. -/
@[simp]
theorem isWeakStarContinuous_zero :
    isWeakStarContinuous (0 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :=
  WeakDual.continuous_of_continuous_eval fun _ ↦ continuous_const

/-- The identity operator on `StrongDual 𝕜 X` is weak*-continuous. -/
@[simp]
theorem isWeakStarContinuous_id :
    isWeakStarContinuous (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) :=
  WeakDual.continuous_of_continuous_eval WeakDual.eval_continuous

/-- Sum of two weak*-continuous operators on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_add {T₁ T₂ : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X}
    (h₁ : isWeakStarContinuous T₁) (h₂ : isWeakStarContinuous T₂) :
    isWeakStarContinuous (T₁ + T₂) := by
  rw [isWeakStarContinuous_iff_forall_eval] at h₁ h₂ ⊢
  exact fun x ↦ (h₁ x).add (h₂ x)

/-- Negation of a weak*-continuous operator on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_neg {T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X}
    (hT : isWeakStarContinuous T) : isWeakStarContinuous (-T) := by
  rw [isWeakStarContinuous_iff_forall_eval] at hT ⊢
  exact fun x ↦ (hT x).neg

/-- Difference of two weak*-continuous operators on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_sub {T₁ T₂ : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X}
    (h₁ : isWeakStarContinuous T₁) (h₂ : isWeakStarContinuous T₂) :
    isWeakStarContinuous (T₁ - T₂) := by
  rw [isWeakStarContinuous_iff_forall_eval] at h₁ h₂ ⊢
  exact fun x ↦ (h₁ x).sub (h₂ x)

/-- Scalar multiple of a weak*-continuous operator on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_smul (c : 𝕜) {T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X}
    (hT : isWeakStarContinuous T) : isWeakStarContinuous (c • T) := by
  rw [isWeakStarContinuous_iff_forall_eval] at hT ⊢
  exact fun x ↦ (hT x).const_smul c

/-- Composition of two weak*-continuous operators on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_comp {T₁ T₂ : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X}
    (h₁ : isWeakStarContinuous T₁) (h₂ : isWeakStarContinuous T₂) :
    isWeakStarContinuous (T₁.comp T₂) := by
  change Continuous
    ((fun φ : WeakDual 𝕜 X ↦ StrongDual.toWeakDual (T₁ (WeakDual.toStrongDual φ))) ∘
      (fun φ : WeakDual 𝕜 X ↦ StrongDual.toWeakDual (T₂ (WeakDual.toStrongDual φ))))
  exact Continuous.comp h₁ h₂

/-- Finite sum of weak*-continuous operators on `StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_sum {ι : Type*} (s : Finset ι)
    (F : ι → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)
    (hF : ∀ i ∈ s, isWeakStarContinuous (F i)) :
    isWeakStarContinuous (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeakStarContinuous_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end WeakStar

section WeakStarDefs

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator `Q : StrongDual 𝕜 X →L[𝕜] W` is a **weak*-continuous projection**
onto `W : Submodule 𝕜 (StrongDual 𝕜 X)` if `Q` fixes every `w : W` and `W.subtypeL.comp Q` is
weak*-continuous on `StrongDual 𝕜 X`. -/
def isWeakStarContinuousProjection (W : Submodule 𝕜 (StrongDual 𝕜 X))
    (Q : StrongDual 𝕜 X →L[𝕜] W) : Prop :=
  (∀ w : W, Q w = w) ∧ isWeakStarContinuous (W.subtypeL.comp Q)

/-- Definitional unfolding of `isWeakStarContinuousProjection`. -/
theorem isWeakStarContinuousProjection_def (W : Submodule 𝕜 (StrongDual 𝕜 X))
    (Q : StrongDual 𝕜 X →L[𝕜] W) :
    isWeakStarContinuousProjection W Q =
      ((∀ w : W, Q w = w) ∧ isWeakStarContinuous (W.subtypeL.comp Q)) :=
  (rfl)

/-- Defining equivalence for `isWeakStarContinuousProjection`. -/
@[simp, grind =]
theorem isWeakStarContinuousProjection_iff {W : Submodule 𝕜 (StrongDual 𝕜 X)}
    {Q : StrongDual 𝕜 X →L[𝕜] W} :
    isWeakStarContinuousProjection W Q ↔
      (∀ w : W, Q w = w) ∧ isWeakStarContinuous (W.subtypeL.comp Q) :=
  Iff.rfl

/-- A continuous linear operator `Q : StrongDual 𝕜 X →L[𝕜] W` is a **weak*-continuous minimal
projection** onto `W : Submodule 𝕜 (StrongDual 𝕜 X)` if `Q` is a minimal projection onto `W` and
`W.subtypeL.comp Q` is weak*-continuous on `StrongDual 𝕜 X`. -/
def isWeakStarMinimalProjection (W : Submodule 𝕜 (StrongDual 𝕜 X))
    (Q : StrongDual 𝕜 X →L[𝕜] W) : Prop :=
  isMinimalProjection W Q ∧ isWeakStarContinuous (W.subtypeL.comp Q)

/-- Definitional unfolding of `isWeakStarMinimalProjection`. -/
theorem isWeakStarMinimalProjection_def (W : Submodule 𝕜 (StrongDual 𝕜 X))
    (Q : StrongDual 𝕜 X →L[𝕜] W) :
    isWeakStarMinimalProjection W Q =
      (isMinimalProjection W Q ∧ isWeakStarContinuous (W.subtypeL.comp Q)) :=
  (rfl)

/-- Defining equivalence for `isWeakStarMinimalProjection`. -/
@[simp, grind =]
theorem isWeakStarMinimalProjection_iff {W : Submodule 𝕜 (StrongDual 𝕜 X)}
    {Q : StrongDual 𝕜 X →L[𝕜] W} :
    isWeakStarMinimalProjection W Q ↔
      isMinimalProjection W Q ∧ isWeakStarContinuous (W.subtypeL.comp Q) :=
  Iff.rfl

/-- Every weak*-continuous minimal projection onto `W` is a weak*-continuous projection onto
`W`. -/
theorem isWeakStarMinimalProjection_isWeakStarContinuousProjection
    {W : Submodule 𝕜 (StrongDual 𝕜 X)} {Q : StrongDual 𝕜 X →L[𝕜] W}
    (hQ : isWeakStarMinimalProjection W Q) : isWeakStarContinuousProjection W Q :=
  ⟨isMinimalProjection_apply_eq hQ.1, hQ.2⟩

private theorem continuous_sum_weakDual {ι : Type*} (s : Finset ι)
    (f : ι → WeakDual 𝕜 X → 𝕜) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ψ : WeakDual 𝕜 X ↦ ∑ i ∈ s, f i ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun ψ : WeakDual 𝕜 X ↦ ∑ i ∈ insert a s, f i ψ) =
        fun ψ ↦ f a ψ + ∑ i ∈ s, f i ψ := by
      ext ψ
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weak* coding of finite-rank dual operators in a given basis.** For any subspace
`W : Submodule 𝕜 (StrongDual 𝕜 X)` equipped with a finite basis `b : Module.Basis ι 𝕜 W` and any
continuous linear operator `Q : StrongDual 𝕜 X →L[𝕜] W`, the operator `W.subtypeL.comp Q` is
weak*-continuous if and only if there exist predual vectors `φ : ι → X` such that
`Q g = ∑ i : ι, g (φ i) • b i` for every `g : StrongDual 𝕜 X`. -/
theorem isWeakStarContinuous_subtypeL_comp_iff_basis {ι : Type*} [Fintype ι]
    {W : Submodule 𝕜 (StrongDual 𝕜 X)} (b : Module.Basis ι 𝕜 W)
    (Q : StrongDual 𝕜 X →L[𝕜] W) :
    isWeakStarContinuous (W.subtypeL.comp Q) ↔
      ∃ φ : ι → X, ∀ g : StrongDual 𝕜 X, Q g = ∑ i : ι, g (φ i) • b i := by
  constructor
  · intro hQ
    have : FiniteDimensional 𝕜 W := Module.Finite.of_basis b
    let evalX : X → W →ₗ[𝕜] 𝕜 := fun x ↦
      (ContinuousLinearMap.apply 𝕜 𝕜 x).toLinearMap.comp W.subtype
    have hsep : ∀ (d : ℕ) (K : Submodule 𝕜 W), Module.finrank 𝕜 K ≤ d →
        ∃ (m : ℕ) (y : Fin m → X), K ⊓ (⨅ k : Fin m, LinearMap.ker (evalX (y k))) = ⊥ := by
      intro d
      induction d with
      | zero =>
        intro K hK
        have hbot : K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hK)
        exact ⟨0, Fin.elim0, by simp [hbot]⟩
      | succ d ih =>
        intro K hK
        by_cases hKbot : K = ⊥
        · exact ⟨0, Fin.elim0, by simp [hKbot]⟩
        · obtain ⟨w, hwK, hw0⟩ := K.exists_mem_ne_zero_of_ne_bot hKbot
          have hw_coe : (w : StrongDual 𝕜 X) ≠ 0 := fun h0 ↦ hw0 (Subtype.ext h0)
          have hex_x : ∃ x₀ : X, (w : StrongDual 𝕜 X) x₀ ≠ 0 := by
            by_contra! hall
            exact hw_coe (ContinuousLinearMap.ext hall)
          obtain ⟨x₀, hx₀⟩ := hex_x
          let K' : Submodule 𝕜 W := K ⊓ LinearMap.ker (evalX x₀)
          have hlt : K' < K := by
            refine lt_of_le_of_ne inf_le_left fun heq ↦ hx₀ ?_
            have hwK' : w ∈ K' := heq ▸ hwK
            exact hwK'.2
          have hdim : Module.finrank 𝕜 K' ≤ d :=
            Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hK)
          obtain ⟨m, y, hy⟩ := ih K' hdim
          let y' : Fin (m + 1) → X := Fin.cons (α := fun _ ↦ X) x₀ y
          refine ⟨m + 1, y', ?_⟩
          have hiInf : (⨅ k : Fin (m + 1), LinearMap.ker (evalX (y' k))) =
              LinearMap.ker (evalX x₀) ⊓ ⨅ k : Fin m, LinearMap.ker (evalX (y k)) := by
            refine le_antisymm ?_ ?_
            · exact le_inf (iInf_le _ 0) (le_iInf fun k ↦ iInf_le _ k.succ)
            · refine le_iInf fun k ↦ ?_
              refine Fin.cases ?_ ?_ k
              · exact inf_le_left
              · intro j
                exact inf_le_right.trans (iInf_le _ j)
          rw [hiInf, ← inf_assoc]
          exact hy
    obtain ⟨m, y, htop⟩ := hsep (Module.finrank 𝕜 W) ⊤ (_root_.finrank_top 𝕜 W).le
    let Ey : W →ₗ[𝕜] Fin m → 𝕜 := LinearMap.pi fun k : Fin m ↦ evalX (y k)
    have hEy_inj : Injective Ey := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi]
      simpa using htop
    have hEy_dual_surj : Surjective Ey.dualMap := LinearMap.dualMap_surjective_of_injective hEy_inj
    have hcoord_cont : ∀ i : ι,
        Continuous (fun ψ : WeakDual 𝕜 X ↦ b.coord i (Q (WeakDual.toStrongDual ψ))) := by
      intro i
      obtain ⟨α, hα⟩ := hEy_dual_surj (b.coord i)
      have hα_eq : ∀ w : W, b.coord i w =
          ∑ k : Fin m, (w : StrongDual 𝕜 X) (y k) * α (Pi.single k 1) := by
        intro w
        have hw_pi : Ey w = ∑ k : Fin m, (Ey w k) • Pi.single k (1 : 𝕜) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        calc b.coord i w = Ey.dualMap α w := by rw [hα]
          _ = α (Ey w) := rfl
          _ = α (∑ k : Fin m, (Ey w k) • Pi.single k (1 : 𝕜)) := congrArg α hw_pi
          _ = ∑ k : Fin m, (w : StrongDual 𝕜 X) (y k) * α (Pi.single k 1) := by
              simp [map_sum, map_smul, smul_eq_mul, Ey, evalX]
      have hfun : (fun ψ : WeakDual 𝕜 X ↦ b.coord i (Q (WeakDual.toStrongDual ψ))) =
          fun ψ : WeakDual 𝕜 X ↦
            ∑ k : Fin m,
              ((W.subtypeL.comp Q) (WeakDual.toStrongDual ψ) (y k)) * α (Pi.single k 1) := by
        ext ψ
        exact hα_eq (Q (WeakDual.toStrongDual ψ))
      rw [hfun]
      exact continuous_sum_weakDual Finset.univ _ fun k _ ↦
        (isWeakStarContinuous_iff_forall_eval.mp hQ (y k)).mul continuous_const
    have hex_φ : ∀ i : ι, ∃ φ_i : X, ∀ g : StrongDual 𝕜 X, b.coord i (Q g) = g φ_i := by
      intro i
      let li : StrongDual 𝕜 (WeakDual 𝕜 X) :=
        { toLinearMap := (b.coord i).comp (Q.toLinearMap.comp WeakDual.toStrongDual.toLinearMap)
          cont := hcoord_cont i }
      obtain ⟨φ_i, hφ_i⟩ := WeakDual.exists_forall_apply_eq_apply li
      exact ⟨φ_i, fun g ↦ hφ_i (StrongDual.toWeakDual g)⟩
    choose φ hφ using hex_φ
    refine ⟨φ, fun g ↦ ?_⟩
    conv_lhs => rw [← b.sum_repr (Q g)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change b.coord i (Q g) • b i = g (φ i) • b i
    rw [hφ i g]
  · rintro ⟨φ, hφ⟩
    rw [isWeakStarContinuous_iff_forall_eval]
    intro x
    have hfun : (fun ψ : WeakDual 𝕜 X ↦ (W.subtypeL.comp Q) (WeakDual.toStrongDual ψ) x) =
        fun ψ : WeakDual 𝕜 X ↦ ∑ i : ι, ψ (φ i) * (b i : StrongDual 𝕜 X) x := by
      ext ψ
      change (Q (WeakDual.toStrongDual ψ) : StrongDual 𝕜 X) x = _
      rw [hφ (WeakDual.toStrongDual ψ)]
      simp
    rw [hfun]
    exact continuous_sum_weakDual Finset.univ _ fun i _ ↦
      (WeakDual.eval_continuous (φ i)).mul continuous_const

/-- **Existential-basis weak* coding of finite-rank dual operators.** For any finite-dimensional
subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)` and `Q : StrongDual 𝕜 X →L[𝕜] W`, the operator
`W.subtypeL.comp Q` is weak*-continuous if and only if there exist a `𝕜`-basis
`b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W` and predual vectors
`φ : Fin (Module.finrank 𝕜 W) → X` such that `Q g = ∑ i, g (φ i) • b i` for all `g`. -/
theorem isWeakStarContinuous_subtypeL_comp_iff_exists_basis
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W]
    (Q : StrongDual 𝕜 X →L[𝕜] W) :
    isWeakStarContinuous (W.subtypeL.comp Q) ↔
      ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W)
        (φ : Fin (Module.finrank 𝕜 W) → X),
        ∀ g : StrongDual 𝕜 X, Q g = ∑ i, g (φ i) • b i := by
  constructor
  · intro hQ
    let b := Module.finBasis 𝕜 W
    obtain ⟨φ, hφ⟩ := (isWeakStarContinuous_subtypeL_comp_iff_basis b Q).mp hQ
    exact ⟨b, φ, hφ⟩
  · rintro ⟨b, φ, hφ⟩
    exact (isWeakStarContinuous_subtypeL_comp_iff_basis b Q).mpr ⟨φ, hφ⟩

/-- **Basis biorthogonality characterization of weak*-continuous projections.** Given a finite
basis `b : Module.Basis ι 𝕜 W`, an operator `Q : StrongDual 𝕜 X →L[𝕜] W` is a weak*-continuous
projection onto `W` if and only if there exist predual vectors `φ : ι → X` biorthogonal to `b`
(`(b i) (φ i) = 1` and `(b i) (φ j) = 0` for `i ≠ j`) such that
`Q g = ∑ j : ι, g (φ j) • b j` for all `g : StrongDual 𝕜 X`. -/
theorem isWeakStarContinuousProjection_iff_basis {ι : Type*} [Fintype ι]
    {W : Submodule 𝕜 (StrongDual 𝕜 X)} (b : Module.Basis ι 𝕜 W)
    (Q : StrongDual 𝕜 X →L[𝕜] W) :
    isWeakStarContinuousProjection W Q ↔
      ∃ φ : ι → X,
        (∀ i : ι, (b i : StrongDual 𝕜 X) (φ i) = 1) ∧
        (∀ i j : ι, i ≠ j → (b i : StrongDual 𝕜 X) (φ j) = 0) ∧
        ∀ g : StrongDual 𝕜 X, Q g = ∑ j : ι, g (φ j) • b j := by
  classical
  rw [isWeakStarContinuousProjection_iff, isWeakStarContinuous_subtypeL_comp_iff_basis b Q]
  constructor
  · rintro ⟨hretract, φ, hφ⟩
    have hcoeff : ∀ i j : ι,
        (b i : StrongDual 𝕜 X) (φ j) = if i = j then 1 else 0 := by
      intro i j
      have hbi : ∑ k : ι, ((b i : StrongDual 𝕜 X) (φ k)) • b k = b i := by
        rw [← hφ (b i : StrongDual 𝕜 X), hretract (b i)]
      have hrepr := congrArg (fun w : W ↦ b.repr w j) hbi
      simpa [Finsupp.single_apply] using hrepr
    exact ⟨φ, fun i ↦ by simpa using hcoeff i i,
      fun i j hij ↦ by simpa [hij] using hcoeff i j, hφ⟩
  · rintro ⟨φ, hdiag, hoff, hφ⟩
    refine ⟨fun w ↦ ?_, φ, hφ⟩
    conv_rhs => rw [← b.sum_repr w]
    rw [hφ (w : StrongDual 𝕜 X)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let evφj : W →ₗ[𝕜] 𝕜 := (ContinuousLinearMap.apply 𝕜 𝕜 (φ j)).toLinearMap.comp W.subtype
    have heval : (w : StrongDual 𝕜 X) (φ j) = b.repr w j := by
      change evφj w = b.repr w j
      conv_lhs => rw [← b.sum_repr w]
      rw [map_sum]
      calc ∑ i : ι, evφj (b.repr w i • b i)
          = ∑ i : ι, b.repr w i * (b i : StrongDual 𝕜 X) (φ j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [evφj, smul_eq_mul]
        _ = b.repr w j * (b j : StrongDual 𝕜 X) (φ j) :=
              Finset.sum_eq_single j
                (fun i _ hij ↦ by rw [hoff i j hij, mul_zero])
                (fun hj ↦ absurd (Finset.mem_univ j) hj)
        _ = b.repr w j := by rw [hdiag j, mul_one]
    rw [heval]

/-- The **weak* projection constant** `λ_{w*}(W, X*) ∈ ℝ≥0∞` of a subspace
`W : Submodule 𝕜 (StrongDual 𝕜 X)`: the infimum in `ℝ≥0∞` of `‖Q‖ₑ` over all weak*-continuous
projections `Q : StrongDual 𝕜 X →L[𝕜] W`. -/
noncomputable def weakStarProjectionConstant (W : Submodule 𝕜 (StrongDual 𝕜 X)) : ℝ≥0∞ :=
  ⨅ Q : {Q : StrongDual 𝕜 X →L[𝕜] W // isWeakStarContinuousProjection W Q},
    ‖(Q : StrongDual 𝕜 X →L[𝕜] W)‖ₑ

/-- Defining formula for `weakStarProjectionConstant`. -/
theorem weakStarProjectionConstant_def (W : Submodule 𝕜 (StrongDual 𝕜 X)) :
    weakStarProjectionConstant W =
      ⨅ Q : {Q : StrongDual 𝕜 X →L[𝕜] W // isWeakStarContinuousProjection W Q},
        ‖(Q : StrongDual 𝕜 X →L[𝕜] W)‖ₑ :=
  (rfl)

/-- Any weak*-continuous projection `Q` onto `W` bounds `weakStarProjectionConstant W` from above
by `‖Q‖ₑ`. -/
theorem weakStarProjectionConstant_le_of_projection {W : Submodule 𝕜 (StrongDual 𝕜 X)}
    (Q : StrongDual 𝕜 X →L[𝕜] W) (hQ : isWeakStarContinuousProjection W Q) :
    weakStarProjectionConstant W ≤ ‖Q‖ₑ := by
  rw [weakStarProjectionConstant_def]
  exact iInf_le
    (fun P : {P : StrongDual 𝕜 X →L[𝕜] W // isWeakStarContinuousProjection W P} ↦
      ‖(P : StrongDual 𝕜 X →L[𝕜] W)‖ₑ)
    ⟨Q, hQ⟩

/-- Lower bound characterization for `weakStarProjectionConstant`. -/
theorem le_weakStarProjectionConstant_iff {W : Submodule 𝕜 (StrongDual 𝕜 X)} {c : ℝ≥0∞} :
    c ≤ weakStarProjectionConstant W ↔
      ∀ Q : StrongDual 𝕜 X →L[𝕜] W, isWeakStarContinuousProjection W Q → c ≤ ‖Q‖ₑ := by
  rw [weakStarProjectionConstant_def, le_iInf_iff]
  exact ⟨fun h Q hQ ↦ h ⟨Q, hQ⟩, fun h ⟨Q, hQ⟩ ↦ h Q hQ⟩

/-- Strict upper bound characterization for `weakStarProjectionConstant`. -/
theorem weakStarProjectionConstant_lt_iff {W : Submodule 𝕜 (StrongDual 𝕜 X)} {c : ℝ≥0∞} :
    weakStarProjectionConstant W < c ↔
      ∃ Q : StrongDual 𝕜 X →L[𝕜] W, isWeakStarContinuousProjection W Q ∧ ‖Q‖ₑ < c := by
  rw [weakStarProjectionConstant_def, iInf_lt_iff]
  exact ⟨fun ⟨⟨Q, hQ⟩, hlt⟩ ↦ ⟨Q, hQ, hlt⟩, fun ⟨Q, hQ, hlt⟩ ↦ ⟨⟨Q, hQ⟩, hlt⟩⟩

/-- For every subspace `W` of `StrongDual 𝕜 X`, the relative projection constant is at most the
weak* projection constant: `λ(W, X*) ≤ λ_{w*}(W, X*)`. -/
theorem relativeProjectionConstant_le_weakStarProjectionConstant
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) :
    W.relativeProjectionConstant ≤ weakStarProjectionConstant W := by
  rw [le_weakStarProjectionConstant_iff]
  intro Q hQ
  exact W.relativeProjectionConstant_le_of_retraction Q hQ.1

end WeakStarDefs

/-! ### Local reflexivity approximation and equality `λ_{w*}(W, X*) = λ(W, X*)` -/

section LocalReflexivity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Weak* regularization of projections onto finite-dimensional dual subspaces.** Given a
finite-dimensional subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)`, a continuous linear retraction
`Q : StrongDual 𝕜 X →L[𝕜] W`, and `ε > 0`, the principle of local reflexivity produces a
weak*-continuous projection `Q̃ : StrongDual 𝕜 X →L[𝕜] W` with `‖Q̃‖ ≤ (1 + ε) * ‖Q‖`. -/
theorem exists_isWeakStarContinuousProjection_norm_le_mul
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W]
    (Q : StrongDual 𝕜 X →L[𝕜] W) (hQ : ∀ w : W, Q w = w) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q' : StrongDual 𝕜 X →L[𝕜] W,
      isWeakStarContinuousProjection W Q' ∧ ‖Q'‖ ≤ (1 + ε) * ‖Q‖ := by
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 W) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap : Module.Dual 𝕜 W ≃ₗ[𝕜] StrongDual 𝕜 W)
  let Qstar : StrongDual 𝕜 W →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.precomp 𝕜 Q
  let E : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := LinearMap.range Qstar.toLinearMap
  have : FiniteDimensional 𝕜 E := LinearMap.finiteDimensional_range Qstar.toLinearMap
  obtain ⟨T, hT_bounds, hTW, -⟩ :=
    E.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual_norm_le_mul W hε
  let S : StrongDual 𝕜 W →L[𝕜] X := T.comp Qstar.rangeRestrict
  have hS_norm : ‖S‖ ≤ (1 + ε) * ‖Q‖ := by
    refine S.opNorm_le_bound (by positivity) fun ψ ↦ ?_
    have hTψ : ‖T (Qstar.rangeRestrict ψ)‖ ≤ (1 + ε) * ‖Qstar ψ‖ :=
      (hT_bounds (Qstar.rangeRestrict ψ)).1
    have hQψ : ‖Qstar ψ‖ ≤ ‖Q‖ * ‖ψ‖ :=
      (Qstar.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right Q.norm_precomp_le (norm_nonneg ψ))
    calc ‖S ψ‖ = ‖T (Qstar.rangeRestrict ψ)‖ := rfl
      _ ≤ (1 + ε) * ‖Qstar ψ‖ := hTψ
      _ ≤ (1 + ε) * (‖Q‖ * ‖ψ‖) := by gcongr
      _ = (1 + ε) * ‖Q‖ * ‖ψ‖ := by ring
  let JW : W ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 W) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := W))
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  let Sstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 W) :=
    ContinuousLinearMap.precomp 𝕜 S
  let Q' : StrongDual 𝕜 X →L[𝕜] W :=
    JW.symm.toLinearIsometry.toContinuousLinearMap.comp Sstar
  have hJW_Q' : ∀ g : StrongDual 𝕜 X, JW (Q' g) = Sstar g :=
    fun g ↦ JW.apply_symm_apply (Sstar g)
  refine ⟨Q', ⟨fun f ↦ ?_, ?_⟩, ?_⟩
  · apply JW.injective
    rw [hJW_Q' (f : StrongDual 𝕜 X)]
    ext ψ
    calc Sstar (f : StrongDual 𝕜 X) ψ
        = (f : StrongDual 𝕜 X) (T (Qstar.rangeRestrict ψ)) := rfl
      _ = (Qstar.rangeRestrict ψ : StrongDual 𝕜 (StrongDual 𝕜 X)) (f : StrongDual 𝕜 X) :=
          hTW (Qstar.rangeRestrict ψ) (f : StrongDual 𝕜 X) f.2
      _ = ψ (Q (f : StrongDual 𝕜 X)) := rfl
      _ = ψ f := by rw [hQ f]
      _ = JW f ψ := rfl
  · rw [isWeakStarContinuous_iff_forall_eval]
    intro x
    let evx : StrongDual 𝕜 W := (ContinuousLinearMap.apply 𝕜 𝕜 x).comp W.subtypeL
    have hfun : (fun φ : WeakDual 𝕜 X ↦ (W.subtypeL.comp Q') (WeakDual.toStrongDual φ) x) =
        fun φ : WeakDual 𝕜 X ↦ φ (S evx) := by
      ext φ
      calc ((Q' (WeakDual.toStrongDual φ) : W) : StrongDual 𝕜 X) x
          = evx (Q' (WeakDual.toStrongDual φ)) := rfl
        _ = JW (Q' (WeakDual.toStrongDual φ)) evx := rfl
        _ = Sstar (WeakDual.toStrongDual φ) evx := by rw [hJW_Q']
        _ = φ (S evx) := rfl
    rw [hfun]
    exact WeakDual.eval_continuous (S evx)
  · refine Q'.opNorm_le_bound (by positivity) fun g ↦ ?_
    change ‖JW.symm (Sstar g)‖ ≤ (1 + ε) * ‖Q‖ * ‖g‖
    rw [JW.symm.norm_map]
    refine (Sstar g).opNorm_le_bound (by positivity) fun ψ ↦ ?_
    calc ‖Sstar g ψ‖ = ‖g (S ψ)‖ := rfl
      _ ≤ ‖g‖ * ‖S ψ‖ := g.le_opNorm (S ψ)
      _ ≤ ‖g‖ * (‖S‖ * ‖ψ‖) := by
          gcongr
          exact S.le_opNorm ψ
      _ ≤ ‖g‖ * ((1 + ε) * ‖Q‖ * ‖ψ‖) := by gcongr
      _ = (1 + ε) * ‖Q‖ * ‖g‖ * ‖ψ‖ := by ring

/-- **Equality of weak* and ordinary projection constants on finite-dimensional dual subspaces.**
Over `𝕜 ∈ {ℝ, ℂ}`, every finite-dimensional subspace `W` of `StrongDual 𝕜 X` satisfies
`weakStarProjectionConstant W = W.relativeProjectionConstant`. -/
theorem weakStarProjectionConstant_eq_relativeProjectionConstant
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W] :
    weakStarProjectionConstant W = W.relativeProjectionConstant := by
  refine le_antisymm ?_ (relativeProjectionConstant_le_weakStarProjectionConstant W)
  rw [W.le_relativeProjectionConstant_iff]
  intro Q hQ
  rcases eq_or_lt_of_le (norm_nonneg Q) with hQ0 | hQpos
  · obtain ⟨Q', hQ', hQ'norm⟩ :=
      exists_isWeakStarContinuousProjection_norm_le_mul W Q hQ one_pos
    have hQ'0 : ‖Q'‖ ≤ 0 := by simpa [← hQ0] using hQ'norm
    refine (weakStarProjectionConstant_le_of_projection Q' hQ').trans ?_
    rw [← ofReal_norm, ← ofReal_norm, ← hQ0]
    exact ENNReal.ofReal_le_ofReal hQ'0
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hε : 0 < (δ : ℝ) / ‖Q‖ := div_pos hδ_real hQpos
    obtain ⟨Q', hQ', hQ'norm⟩ :=
      exists_isWeakStarContinuousProjection_norm_le_mul W Q hQ hε
    have hmul : (1 + (δ : ℝ) / ‖Q‖) * ‖Q‖ = ‖Q‖ + (δ : ℝ) := by
      field_simp [hQpos.ne']
    refine (weakStarProjectionConstant_le_of_projection Q' hQ').trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    calc ENNReal.ofReal ‖Q'‖
        ≤ ENNReal.ofReal (‖Q‖ + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (hQ'norm.trans_eq hmul)
      _ = ENNReal.ofReal ‖Q‖ + ENNReal.ofReal (δ : ℝ) :=
          ENNReal.ofReal_add (norm_nonneg Q) hδ_real.le
      _ = ENNReal.ofReal ‖Q‖ + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]

end LocalReflexivity

end Papers.arxiv_2604_10771

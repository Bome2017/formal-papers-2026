module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2601_17105.LowOrderFlows
public import Papers.arxiv_2601_17105.QuaternionicTimeSymmetry

import Mathlib.Tactic.Ring

/-!
# SU(3)-Covariant Flows and Complex-Pair / Real-Quadruple Component Systems

This module formalizes Sections 5 and 7.1 of Jean-Pierre Magnot, *"A Lorentzian
SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`),
under standard Lean axioms:

1. **Ring-equivariance and `SU(3)`-covariance (`Section 5.1`, `Section 7.1`)**:
   - Covariance of `ncKdVFlow`, `SatisfiesNCKP2`, and the stationary Boussinesq equation under
     ring automorphisms intertwining `D` and `d` (`ncKdVFlow_mapRingEquiv`,
     `satisfiesNCKP2_mapRingEquiv`, `ncBoussinesq_mapRingEquiv`), specialized to the `SU(3)`
     color conjugation action `su3ColorAction g` on `M₃(ℂ)` and `su3SpinColorAction g` on
     `ASpin ⊗[ℂ] M₃(ℂ)` (`\eqref{eq:SU3-KdV}`, `\eqref{eq:SU3-KP2}`, `\eqref{eq:SU3-Boussinesq}`,
     `\eqref{eq:su3-kdv}`).
   - Lie algebra `IsSu3LieAlg` (`Uᴴ = -U` and `tr(U) = 0`) on `M₃(ℂ)` (`Section 7.1`): invariance
     under `su3ColorAction g` (`IsSu3LieAlg_su3ColorAction`), closure under Lie brackets and
     commuting derivations, and preservation under the skew-symmetric matrix KdV evolution
     (while the symmetrized anticommutator `3 (U ∂_x U + (∂_x U) U)` in eq. (7.1) fails
     both anti-Hermiticity and tracelessness; see `ErrataCounterexamples.lean`).
2. **Quaternionic decomposition into complex pairs (`Section 5.2`, `\eqref{eq:complex-pair-KdV}`)**:
   - Explicit `ℝ`-linear isomorphism `quatToComplexPair : ℍ[ℝ] ≃ₗ[ℝ] ℂ × ℂ` decomposing
     `U = U₀ + U₁ j` (`U₀, U₁ ∈ ℂ`), componentwise derivations `quatLiftDeriv` and
     `complexLiftDeriv`, exact equivalence `ncKdVFlow_complexPair_iff` of quaternionic
     noncommutative KdV with the coupled complex-pair system `\eqref{eq:complex-pair-KdV}`,
     and recovery of classical complex KdV on the slice `U₁ = 0`
     (`ncKdVFlow_complexPair_slice_snd_zero`).
3. **Real-quadruple component decomposition (`Section 5.3`, `\eqref{eq:real-quadruple-KdV}`)**:
   - Exact equivalence `ncKdVFlow_realQuad_iff` of `ncKdVFlow` over any commutative coefficient
     ring `R` (`QuaternionAlgebra R (-1) 0 (-1)`) with the 4-component real KdV system
     `\eqref{eq:real-quadruple-KdV}` for `(A₀, B₀, A₁, B₁)`, and recovery of classical scalar
     KdV on the real slice `B₀ = A₁ = B₁ = 0` (`ncKdVFlow_realQuad_slice`).

## Main declarations

* `ncKdVFlow_mapRingEquiv`, `satisfiesNCKP2_mapRingEquiv`, `su3ColorRingEquiv`,
  `su3SpinColorAction`, `ncKdVFlow_su3ColorAction`, `ncKdVFlow_su3SpinColorAction`
* `IsSu3LieAlg`, `IsSu3LieAlg_su3ColorAction`, `IsSu3LieAlg_lie`,
  `conjTranspose_anticomm_deriv_of_isSu3LieAlg`, `trace_anticomm_deriv_of_isSu3LieAlg`
* `quatToComplexPair`, `quatLiftDeriv`, `complexLiftDeriv`, `ncKdVFlow_complexPair_iff`,
  `ncKdVFlow_complexPair_slice_snd_zero`
* `ncKdVFlow_realQuad_iff`, `ncKdVFlow_realQuad_slice`

## Source correspondence

* `main_1_.tex`:
  - Section 5.1 (lines 735–799, `\eqref{eq:SU3-KdV}`, `\eqref{eq:SU3-KP2}`,
    `\eqref{eq:SU3-Boussinesq}`): `ncKdVFlow_mapRingEquiv`, `satisfiesNCKP2_mapRingEquiv`,
    `su3SpinColorAction`, `ncKdVFlow_su3SpinColorAction`.
  - Section 5.2 (lines 800–837, `\eqref{eq:complex-pair-KdV}`): `quatToComplexPair`,
    `ncKdVFlow_complexPair_iff`, `ncKdVFlow_complexPair_slice_snd_zero`.
  - Section 5.3 (lines 838–892, `\eqref{eq:real-quadruple-KdV}`): `ncKdVFlow_realQuad_iff`,
    `ncKdVFlow_realQuad_slice`.
  - Section 7.1 (lines 1032–1066, eq. (7.1)): `su3ColorRingEquiv`,
    `ncKdVFlow_su3ColorAction`, `IsSu3LieAlg`, `IsSu3LieAlg_su3ColorAction` (see
    `Papers/arxiv_2601_17105/ErrataCounterexamples.lean` and `README.md#formalization-notes`
    for the formal counterexample showing that `3 (U ∂_x U + (∂_x U) U)` is Hermitian rather than
    anti-Hermitian and need not be traceless for `U ∈ 𝔰𝔲(3)`).
-/

@[expose] public section

open scoped Matrix Quaternion TensorProduct

namespace Papers.arxiv_2601_17105

/-! ### 1. Ring-Equivariance and `SU(3)`-Covariance of Low-Order Flows (`Sections 5.1, 7.1`) -/

section SU3Covariance

/-- Covariance of `ncKdVFlow` under any ring isomorphism `φ : A ≃+* B` intertwining `D` with `D'`
and `d` with `d'` (`Section 5.1`, `\eqref{eq:SU3-KdV}`). -/
theorem ncKdVFlow_mapRingEquiv {A B : Type*} [Ring A] [Ring B]
    {D : RingDerivation A} {D' : RingDerivation B}
    {d : RingDerivation A} {d' : RingDerivation B}
    (φ : A ≃+* B) (hD : ∀ a : A, φ (D a) = D' (φ a)) (hd : ∀ a : A, φ (d a) = d' (φ a))
    (U : A) :
    ncKdVFlow (D := D) d U ↔ ncKdVFlow (D := D') d' (φ U) := by
  have hD3 : φ ((D^[3]) U) = (D'^[3]) (φ U) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hD]
  rw [ncKdVFlow_def, ncKdVFlow_def, ← φ.injective.eq_iff, hd U, map_add, hD3, map_nsmul,
    map_add, map_mul, map_mul, hD U]

/-- Covariance of `SatisfiesNCKP2` under any ring isomorphism `φ : A ≃+* B` intertwining `D, d₂, d₃`
(`Section 5.1`, `\eqref{eq:SU3-KP2}`). -/
theorem satisfiesNCKP2_mapRingEquiv {A B : Type*} [Ring A] [Ring B]
    {D : RingDerivation A} {D' : RingDerivation B}
    {d₂ d₃ : RingDerivation A} {d₂' d₃' : RingDerivation B}
    (φ : A ≃+* B) (hD : ∀ a : A, φ (D a) = D' (φ a))
    (hd₂ : ∀ a : A, φ (d₂ a) = d₂' (φ a)) (hd₃ : ∀ a : A, φ (d₃ a) = d₃' (φ a))
    (U W : A) :
    SatisfiesNCKP2 (D := D) d₂ d₃ U W ↔ SatisfiesNCKP2 (D := D') d₂' d₃' (φ U) (φ W) := by
  have hD2 : ∀ X : A, φ ((D^[2]) X) = (D'^[2]) (φ X) := fun X ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hD]
  have hD3 : ∀ X : A, φ ((D^[3]) X) = (D'^[3]) (φ X) := fun X ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hD]
  simp only [satisfiesNCKP2_def, ← φ.injective.eq_iff, map_nsmul, map_sub, map_add, map_mul,
    hd₂, hd₃, hD, hD2, hD3]

/-- Ring automorphism `M₃(ℂ) ≃+* M₃(ℂ)` induced by `SU(3)` conjugation `M ↦ g M gᴴ`
(`Section 7.1`). -/
def su3ColorRingEquiv (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ ≃+* Matrix (Fin 3) (Fin 3) ℂ where
  toFun := su3ColorAction g
  invFun := su3ColorAction g⁻¹
  left_inv M := by rw [← su3ColorAction_mul, inv_mul_cancel, su3ColorAction_one]
  right_inv M := by rw [← su3ColorAction_mul, mul_inv_cancel, su3ColorAction_one]
  map_mul' A B := map_mul (su3ColorAction g) A B
  map_add' A B := map_add (su3ColorAction g) A B

@[simp]
theorem su3ColorRingEquiv_apply (g : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3ColorRingEquiv g M = g.1 * M * star g.1 :=
  su3ColorAction_apply g M

/-- `SU(3)`-covariance of the matrix KdV evolution on `M₃(ℂ)`
(`Section 7.1`, `\eqref{eq:su3-kdv}`). -/
theorem ncKdVFlow_su3ColorAction (g : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    {D d : RingDerivation (Matrix (Fin 3) (Fin 3) ℂ)}
    (hD : ∀ M, su3ColorAction g (D M) = D (su3ColorAction g M))
    (hd : ∀ M, su3ColorAction g (d M) = d (su3ColorAction g M))
    (U : Matrix (Fin 3) (Fin 3) ℂ) :
    ncKdVFlow (D := D) d U ↔ ncKdVFlow (D := D) d (su3ColorAction g U) :=
  ncKdVFlow_mapRingEquiv (su3ColorRingEquiv g) hD hd U

/-- `SU(3)` action `U ↦ (1 ⊗ g) U (1 ⊗ g⁻¹)` on the composite spin-color algebra
`SpinColorAlg ASpin (Matrix (Fin 3) (Fin 3) ℂ)` (`Section 5.1`, line 765). -/
noncomputable def su3SpinColorAction (ASpin : Type*) [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin]
    (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    SpinColorAlg ASpin (Matrix (Fin 3) (Fin 3) ℂ) ≃⋆ₐ[ℂ]
      SpinColorAlg ASpin (Matrix (Fin 3) (Fin 3) ℂ) :=
  let uCol : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩
  { toFun := spinColorUnitaryAction (1, uCol)
    invFun := spinColorUnitaryAction (1, uCol⁻¹)
    left_inv := fun x ↦ by
      rw [← spinColorUnitaryAction_mul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
      exact spinColorUnitaryAction_one x
    right_inv := fun x ↦ by
      rw [← spinColorUnitaryAction_mul, Prod.mk_mul_mk, one_mul, mul_inv_cancel]
      exact spinColorUnitaryAction_one x
    map_mul' := fun x y ↦ map_mul (spinColorUnitaryAction (1, uCol)) x y
    map_add' := fun x y ↦ map_add (spinColorUnitaryAction (1, uCol)) x y
    map_smul' := fun z x ↦ map_smul (spinColorUnitaryAction (1, uCol)) z x
    map_star' := fun x ↦ map_star (spinColorUnitaryAction (1, uCol)) x }

@[simp]
theorem su3SpinColorAction_tmul {ASpin : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin]
    (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) (a : ASpin) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3SpinColorAction ASpin g (a ⊗ₜ[ℂ] M) = a ⊗ₜ[ℂ] (g.1 * M * star g.1) := by
  simp [su3SpinColorAction]

/-- `SU(3)`-covariance of `\eqref{eq:SU3-KdV}` on `ASpin ⊗[ℂ] M₃(ℂ)` (`Section 5.1`, line 765):
if `D` and `d` intertwine `su3SpinColorAction ASpin g`, then `U ↦ (1 ⊗ g) U (1 ⊗ g⁻¹)` maps
solutions of `ncKdVFlow` to solutions. -/
theorem ncKdVFlow_su3SpinColorAction {ASpin : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin]
    (g : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    {D d : RingDerivation (SpinColorAlg ASpin (Matrix (Fin 3) (Fin 3) ℂ))}
    (hD : ∀ x, su3SpinColorAction ASpin g (D x) = D (su3SpinColorAction ASpin g x))
    (hd : ∀ x, su3SpinColorAction ASpin g (d x) = d (su3SpinColorAction ASpin g x))
    (U : SpinColorAlg ASpin (Matrix (Fin 3) (Fin 3) ℂ)) :
    ncKdVFlow (D := D) d U ↔ ncKdVFlow (D := D) d (su3SpinColorAction ASpin g U) :=
  ncKdVFlow_mapRingEquiv (su3SpinColorAction ASpin g).toRingEquiv hD hd U

end SU3Covariance

/-! ### 2. Lie Algebra `𝔰𝔲(3)` Properties (`Section 7.1`) -/

section SU3LieAlgebra

/-- Membership predicate `U ∈ 𝔰𝔲(3)` (`Section 7.1`, line 1040): `U` is anti-Hermitian
(`Uᴴ = -U`) and traceless (`tr(U) = 0`). -/
def IsSu3LieAlg (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  star U = -U ∧ Matrix.trace U = 0

theorem isSu3LieAlg_def (U : Matrix (Fin 3) (Fin 3) ℂ) :
    IsSu3LieAlg U ↔ star U = -U ∧ Matrix.trace U = 0 :=
  Iff.rfl

/-- `IsSu3LieAlg` is invariant under the adjoint `SU(3)` action `U ↦ g U gᴴ` (`Section 7.1`). -/
theorem isSu3LieAlg_su3ColorAction (g : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : IsSu3LieAlg U) :
    IsSu3LieAlg (su3ColorAction g U) := by
  refine ⟨?_, ?_⟩
  · rw [← map_star (su3ColorAction g), hU.1, map_neg]
  · simp only [su3ColorAction_apply]
    have hg : star g.1 * g.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1)
    calc
      Matrix.trace (g.1 * U * star g.1) = Matrix.trace (star g.1 * (g.1 * U)) :=
        Matrix.trace_mul_comm (g.1 * U) (star g.1)
      _ = Matrix.trace ((star g.1 * g.1) * U) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace U := by rw [hg, Matrix.one_mul]
      _ = 0 := hU.2

/-- `IsSu3LieAlg` is closed under the matrix commutator `[U, V] = U * V - V * U`. -/
theorem isSu3LieAlg_lie {U V : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : IsSu3LieAlg U) (hV : IsSu3LieAlg V) :
    IsSu3LieAlg (U * V - V * U) := by
  refine ⟨?_, ?_⟩
  · simp only [star_sub, star_mul, hU.1, hV.1, neg_mul, mul_neg, neg_neg, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm U V, sub_self]

/-- For `U ∈ 𝔰𝔲(3)` and a `star`-commuting derivation `D`, the anticommutator
`U * D U + D U * U` is **Hermitian** (`star X = +X`), not anti-Hermitian (`Section 7.1`). -/
theorem star_anticomm_deriv_of_isSu3LieAlg
    {D : RingDerivation (Matrix (Fin 3) (Fin 3) ℂ)}
    (hD_star : ∀ M, D (star M) = star (D M))
    {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : IsSu3LieAlg U) :
    star (U * D U + D U * U) = U * D U + D U * U := by
  have hDU : star (D U) = -D U := by
    rw [← hD_star U, hU.1, map_neg]
  simp only [star_add, star_mul, hU.1, hDU, neg_mul, mul_neg, neg_neg, add_comm]

/-- For `U ∈ 𝔰𝔲(3)` and a trace-commuting derivation `D`, the trace of `U * D U + D U * U`
equals `2 * Matrix.trace (U * D U)`, which is generically nonzero (`Section 7.1`). -/
theorem trace_anticomm_deriv_of_isSu3LieAlg
    (D : RingDerivation (Matrix (Fin 3) (Fin 3) ℂ)) (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (U * D U + D U * U) = 2 * Matrix.trace (U * D U) := by
  rw [Matrix.trace_add, Matrix.trace_mul_comm (D U) U, two_mul]

end SU3LieAlgebra

/-! ### 3. Quaternionic Decomposition into Complex Pairs (`Section 5.2`) -/

section ComplexPairDecomposition

/-- Explicit `ℝ`-linear isomorphism `ℍ[ℝ] ≃ₗ[ℝ] ℂ × ℂ` encoding a quaternion
`q = (q.re + q.imI i) + (q.imJ + q.imK i) j` as the complex pair `(U₀, U₁)`
(`Section 5.2.1`, lines 808–815). -/
def quatToComplexPair : ℍ[ℝ] ≃ₗ[ℝ] ℂ × ℂ where
  toFun q := (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩)
  invFun p := ⟨p.1.re, p.1.im, p.2.re, p.2.im⟩
  left_inv q := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' p q := by ext <;> rfl
  map_smul' r q := by ext <;> simp [Complex.ext_iff]

@[simp]
theorem quatToComplexPair_apply_fst (q : ℍ[ℝ]) :
    (quatToComplexPair q).1 = ⟨q.re, q.imI⟩ :=
  rfl

@[simp]
theorem quatToComplexPair_apply_snd (q : ℍ[ℝ]) :
    (quatToComplexPair q).2 = ⟨q.imJ, q.imK⟩ :=
  rfl

/-- Inverse formula `quatToComplexPair.symm (U₀, U₁) = U₀ + U₁ * j` (`Section 5.2.1`, line 808). -/
theorem quatToComplexPair_symm_eq_add_mul_j (U₀ U₁ : ℂ) :
    quatToComplexPair.symm (U₀, U₁) =
      (⟨U₀.re, U₀.im, 0, 0⟩ : ℍ[ℝ]) +
        (⟨U₁.re, U₁.im, 0, 0⟩ : ℍ[ℝ]) * Quaternion.basisJ ℝ := by
  ext <;> simp [quatToComplexPair]

/-- Lift an `ℝ`-derivation `D` on `ℝ` componentwise to `ℍ[ℝ]` (`Section 5.2`). -/
def quatRealLiftDeriv (D : RingDerivation ℝ) : RingDerivation ℍ[ℝ] where
  toFun q := ⟨D q.re, D q.imI, D q.imJ, D q.imK⟩
  map_zero' := by ext <;> exact D.map_zero
  map_add' p q := by ext <;> exact D.map_add _ _
  leibniz' p q := by
    ext <;> simp [D.leibniz] <;> ring

@[simp]
theorem quatRealLiftDeriv_re (D : RingDerivation ℝ) (q : ℍ[ℝ]) :
    (quatRealLiftDeriv D q).re = D q.re := rfl

@[simp]
theorem quatRealLiftDeriv_imI (D : RingDerivation ℝ) (q : ℍ[ℝ]) :
    (quatRealLiftDeriv D q).imI = D q.imI := rfl

@[simp]
theorem quatRealLiftDeriv_imJ (D : RingDerivation ℝ) (q : ℍ[ℝ]) :
    (quatRealLiftDeriv D q).imJ = D q.imJ := rfl

@[simp]
theorem quatRealLiftDeriv_imK (D : RingDerivation ℝ) (q : ℍ[ℝ]) :
    (quatRealLiftDeriv D q).imK = D q.imK := rfl

/-- Lift an `ℝ`-derivation `D` on `ℝ` componentwise to `ℂ` (`Section 5.2`). -/
def complexRealLiftDeriv (D : RingDerivation ℝ) : RingDerivation ℂ where
  toFun z := ⟨D z.re, D z.im⟩
  map_zero' := Complex.ext D.map_zero D.map_zero
  map_add' z w := Complex.ext (D.map_add _ _) (D.map_add _ _)
  leibniz' z w :=
    Complex.ext (by simp [D.leibniz]; ring) (by simp [D.leibniz]; ring)

@[simp]
theorem complexRealLiftDeriv_re (D : RingDerivation ℝ) (z : ℂ) :
    (complexRealLiftDeriv D z).re = D z.re := rfl

@[simp]
theorem complexRealLiftDeriv_im (D : RingDerivation ℝ) (z : ℂ) :
    (complexRealLiftDeriv D z).im = D z.im := rfl

private theorem quat_re_three {R : Type*} [CommRing R] : (3 : ℍ[R]).re = 3 := rfl
private theorem quat_imI_three {R : Type*} [CommRing R] : (3 : ℍ[R]).imI = 0 := rfl
private theorem quat_imJ_three {R : Type*} [CommRing R] : (3 : ℍ[R]).imJ = 0 := rfl
private theorem quat_imK_three {R : Type*} [CommRing R] : (3 : ℍ[R]).imK = 0 := rfl

/-- **Coupled complex-pair KdV system** (`Section 5.2.1`, `\eqref{eq:complex-pair-KdV}`):
under `U = U₀ + U₁ j` (`(U₀, U₁) = quatToComplexPair U`), `ncKdVFlow` on `ℍ[ℝ]` is equivalent
to the coupled complex system
- `d U₀ = D³(U₀) + 6 U₀ D(U₀) - 3 (U₁ star (D U₁) + D U₁ star U₁)`,
- `d U₁ = D³(U₁) + 3 (U₀ D(U₁) + U₁ star (D U₀) + D(U₀) U₁ + D(U₁) star U₀)`. -/
theorem ncKdVFlow_complexPair_iff (D d : RingDerivation ℝ) (U : ℍ[ℝ]) :
    ncKdVFlow (D := quatRealLiftDeriv D) (quatRealLiftDeriv d) U ↔
      let U₀ := (quatToComplexPair U).1
      let U₁ := (quatToComplexPair U).2
      let Dc := complexRealLiftDeriv D
      let dc := complexRealLiftDeriv d
      dc U₀ = (Dc^[3]) U₀ + 6 • (U₀ * Dc U₀) -
          3 • (U₁ * star (Dc U₁) + Dc U₁ * star U₁) ∧
        dc U₁ = (Dc^[3]) U₁ +
          3 • (U₀ * Dc U₁ + U₁ * star (Dc U₀) + Dc U₀ * U₁ + Dc U₁ * star U₀) := by
  rcases U with ⟨a₀, b₀, a₁, b₁⟩
  rw [ncKdVFlow_def, QuaternionAlgebra.ext_iff]
  dsimp only [quatToComplexPair, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [Complex.ext_iff, Complex.ext_iff]
  simp only [quatRealLiftDeriv_re, smul_add, nsmul_eq_mul, Nat.cast_ofNat, QuaternionAlgebra.re_add,
    Quaternion.re_mul, quatRealLiftDeriv_imI, quatRealLiftDeriv_imJ, quatRealLiftDeriv_imK,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, complexRealLiftDeriv_re, RCLike.star_def,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, complexRealLiftDeriv_im,
    Complex.im_ofNat, Complex.mul_im, zero_mul, sub_zero, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, Complex.sub_im, Complex.add_im, add_zero,
    quat_re_three, quat_imI_three, quat_imJ_three, quat_imK_three]
  constructor
  · rintro ⟨hre, himI, himJ, himK⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      { (first | rw [hre] | rw [himI] | rw [himJ] | rw [himK]); ring }
  · rintro ⟨⟨hre, himI⟩, ⟨himJ, himK⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      { (first | rw [hre] | rw [himI] | rw [himJ] | rw [himK]); ring }

/-- **Complex KdV slice embedding** (`Section 5.2.1`, line 830): setting the second complex
component `U₁ = 0` embeds classical complex KdV `dc U₀ = D³(U₀) + 6 U₀ D(U₀)` into the
quaternionic KdV system. -/
theorem ncKdVFlow_complexPair_slice_snd_zero (D d : RingDerivation ℝ) (U₀ : ℂ) :
    ncKdVFlow (D := quatRealLiftDeriv D) (quatRealLiftDeriv d)
        (quatToComplexPair.symm (U₀, 0)) ↔
      complexRealLiftDeriv d U₀ =
        ((complexRealLiftDeriv D)^[3]) U₀ + 6 • (U₀ * complexRealLiftDeriv D U₀) := by
  rw [ncKdVFlow_complexPair_iff]
  dsimp only
  have h1 : (quatToComplexPair (quatToComplexPair.symm (U₀, (0 : ℂ)))).1 = U₀ :=
    congrArg Prod.fst (quatToComplexPair.apply_symm_apply (U₀, 0))
  have h2 : (quatToComplexPair (quatToComplexPair.symm (U₀, (0 : ℂ)))).2 = 0 :=
    congrArg Prod.snd (quatToComplexPair.apply_symm_apply (U₀, 0))
  rw [h1, h2]
  constructor
  · intro h
    simpa [star_zero, mul_zero, zero_mul, add_zero, sub_zero] using h.1
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [star_zero, mul_zero, zero_mul, add_zero, sub_zero] using h
    · have h0 : complexRealLiftDeriv D 0 = 0 := (complexRealLiftDeriv D).map_zero
      have hd0 : complexRealLiftDeriv d 0 = 0 := (complexRealLiftDeriv d).map_zero
      simp [h0, hd0]

end ComplexPairDecomposition

/-! ### 4. Real-Quadruple Component Decomposition (`Section 5.3`) -/

section RealQuadrupleDecomposition

/-- Lift an additive derivation `D` on a commutative ring `R` componentwise to the quaternion
algebra `ℍ[R] = QuaternionAlgebra R (-1) 0 (-1)` (`Section 5.3`). -/
def quatCommLiftDeriv {R : Type*} [CommRing R] (D : RingDerivation R) : RingDerivation ℍ[R] where
  toFun q := ⟨D q.re, D q.imI, D q.imJ, D q.imK⟩
  map_zero' := by ext <;> exact D.map_zero
  map_add' p q := by ext <;> exact D.map_add _ _
  leibniz' p q := by
    ext <;> simp [D.leibniz] <;> ring

@[simp]
theorem quatCommLiftDeriv_re {R : Type*} [CommRing R] (D : RingDerivation R) (q : ℍ[R]) :
    (quatCommLiftDeriv D q).re = D q.re := rfl

@[simp]
theorem quatCommLiftDeriv_imI {R : Type*} [CommRing R] (D : RingDerivation R) (q : ℍ[R]) :
    (quatCommLiftDeriv D q).imI = D q.imI := rfl

@[simp]
theorem quatCommLiftDeriv_imJ {R : Type*} [CommRing R] (D : RingDerivation R) (q : ℍ[R]) :
    (quatCommLiftDeriv D q).imJ = D q.imJ := rfl

@[simp]
theorem quatCommLiftDeriv_imK {R : Type*} [CommRing R] (D : RingDerivation R) (q : ℍ[R]) :
    (quatCommLiftDeriv D q).imK = D q.imK := rfl

/-- **Real-quadruple KdV component system** (`Section 5.3.1`, `\eqref{eq:real-quadruple-KdV}`):
writing `U = A₀ + B₀ i + A₁ j + B₁ k ∈ ℍ[R]` over any commutative differential ring `(R, D, d)`,
`ncKdVFlow` is equivalent to the four coupled component equations
- `d A₀ = D³(A₀) + 6 (A₀ D A₀ - B₀ D B₀ - A₁ D A₁ - B₁ D B₁)`,
- `d B₀ = D³(B₀) + 6 (A₀ D B₀ + B₀ D A₀)`,
- `d A₁ = D³(A₁) + 6 (A₀ D A₁ + A₁ D A₀)`,
- `d B₁ = D³(B₁) + 6 (A₀ D B₁ + B₁ D A₀)`. -/
theorem ncKdVFlow_realQuad_iff {R : Type*} [CommRing R] (D d : RingDerivation R) (U : ℍ[R]) :
    ncKdVFlow (D := quatCommLiftDeriv D) (quatCommLiftDeriv d) U ↔
      d U.re = (D^[3]) U.re +
          6 • (U.re * D U.re - U.imI * D U.imI - U.imJ * D U.imJ - U.imK * D U.imK) ∧
        d U.imI = (D^[3]) U.imI + 6 • (U.re * D U.imI + U.imI * D U.re) ∧
        d U.imJ = (D^[3]) U.imJ + 6 • (U.re * D U.imJ + U.imJ * D U.re) ∧
        d U.imK = (D^[3]) U.imK + 6 • (U.re * D U.imK + U.imK * D U.re) := by
  rw [ncKdVFlow_def, QuaternionAlgebra.ext_iff]
  dsimp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  simp only [quatCommLiftDeriv_re, smul_add, nsmul_eq_mul, Nat.cast_ofNat,
    QuaternionAlgebra.re_add, Quaternion.re_mul, quatCommLiftDeriv_imI, quatCommLiftDeriv_imJ,
    quatCommLiftDeriv_imK, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    quat_re_three, quat_imI_three, quat_imJ_three, quat_imK_three]
  constructor
  · rintro ⟨hre, himI, himJ, himK⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      { (first | rw [hre] | rw [himI] | rw [himJ] | rw [himK]); ring }
  · rintro ⟨hre, himI, himJ, himK⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      { (first | rw [hre] | rw [himI] | rw [himJ] | rw [himK]); ring }

/-- **Classical scalar KdV slice** (`Section 5.3.2`, line 875): restricting to the real slice
`B₀ = A₁ = B₁ = 0` (`U = ⟨A₀, 0, 0, 0⟩`) reduces `\eqref{eq:real-quadruple-KdV}` to the
classical scalar KdV equation `d A₀ = D³(A₀) + 6 A₀ D(A₀)`. -/
theorem ncKdVFlow_realQuad_slice {R : Type*} [CommRing R] (D d : RingDerivation R) (A₀ : R) :
    ncKdVFlow (D := quatCommLiftDeriv D) (quatCommLiftDeriv d) (⟨A₀, 0, 0, 0⟩ : ℍ[R]) ↔
      d A₀ = (D^[3]) A₀ + 6 • (A₀ * D A₀) := by
  rw [ncKdVFlow_realQuad_iff]
  simp

end RealQuadrupleDecomposition

end Papers.arxiv_2601_17105

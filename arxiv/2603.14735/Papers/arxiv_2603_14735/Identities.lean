module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, Hao Fang, "On transposed
   Poisson conformal algebras", arXiv:2603.14735 (v1), https://arxiv.org/abs/2603.14735v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14735.Defs
import Mathlib.Tactic.Abel

/-!
# Identities, Hom-Lie Twist, and Poisson Compatibility for Transposed Poisson Conformal Algebras

This module establishes the fundamental trilinear and quaternary identities for transposed Poisson
conformal algebras, the induced Hom-Lie conformal algebra under left zeroth multiplication, and the
characterization of simultaneous Poisson and transposed Poisson conformal algebra structures.

## Main declarations

- `IsTPCA.eqs_pure`, `IsTPCA.equ_pure`, `IsTPCA.eqs`, `IsTPCA.equ`, `IsTPCA.ss1`: fundamental
  identities valid over an arbitrary commutative ring `R`.
- `IsTPCA.isHomLieConformal_leftZerothEnd`: Hom-Lie conformal algebra structure
  `(A, [·_λ ·], α_h)` induced by `α_h(x) = h ∘_{(0)} x` over any commutative ring `R`.
- `IsTPCA.eqh_pure`, `IsTPCA.eqh`, `IsTPCA.eqw`, `IsTPCA.eql`, `IsTPCA.ss2`: fundamental
  identities holding whenever `2` is invertible in `R`.
- `isPoissonConformal_and_isTPCA_iff`: necessary and sufficient compatibility conditions for a
  triple `(A, ∘_λ, [·_λ ·])` to be simultaneously a Poisson conformal algebra and a transposed
  Poisson conformal algebra when `2` is invertible in `R`.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Sections 3.2, 3.4, 3.5):
  - Theorem 3.5: `IsTPCA.eqh`, `IsTPCA.eqw`, `IsTPCA.eqs`, `IsTPCA.equ`,
    `IsTPCA.eql`, `IsTPCA.ss1`, `IsTPCA.ss2` (and pure-spectral forms `eqh_pure`, `eqs_pure`,
    `equ_pure`).
  - Proposition 3.7 (lines 658–665): `IsTPCA.isHomLieConformal_leftZerothEnd`.
  - Proposition 3.8 (lines 686–692): `isPoissonConformal_and_isTPCA_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra

/-! ### 1. Fundamental TPCA Identities Over Arbitrary Commutative Rings -/

section ArbitraryCommRingIdentities

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Pure-spectral form of the cyclic transposed Jacobi-type identity for a TPCA:
`[(h ∘_Φ [x_Ξ y])_{Φ + Ψ} z] - [x_Ξ (h ∘_Φ [y_{Ψ - Ξ} z])] + [y_{Ψ - Ξ} (h ∘_Φ [x_Ξ z])] = 0`.
-/
theorem IsTPCA.eqs_pure {σ : Type*} {circ br : ConformalProd R A} (h : IsTPCA circ br)
    (Φ Ψ Ξ : MvPolynomial σ R) (uh ux uy uz : ConformalSpace R σ A) :
    br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz -
      br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz)) +
      br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz)) = 0 := by
  rcases isTPCA_iff.mp h with ⟨_, hlie, htl⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie with ⟨hskew, hjac⟩
  set S := br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz -
    br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz)) +
    br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz))
  set U := br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) -
    br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
    br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz)
  -- Step 1: Id1 (S + U = 0)
  have h1a := htl.evalAt_pure Φ Ψ uh (br.evalAt (C Ξ) ux uy) uz
  have h1b := htl.evalAt_pure Φ Ξ uh ux (br.evalAt (C (Ψ - Ξ)) uy uz)
  have h1c := htl.evalAt_pure Φ (Ψ - Ξ) uh uy (br.evalAt (C Ξ) ux uz)
  have hjac0 := hjac.evalAt_pure Ξ (Ψ - Ξ) ux uy uz
  have hξ : Ξ + (Ψ - Ξ) = Ψ := by ring
  rw [hξ] at hjac0
  have hId1 : S + U = 0 := by
    calc
      S + U = (br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz +
            br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz)) -
          (br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
            br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz))) +
          (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz) +
            br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz))) := by
        dsimp [S, U]; abel
      _ = (2 : ℕ) • circ.evalAt (C Φ) uh (br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) uz) -
          (2 : ℕ) • circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy uz)) +
          (2 : ℕ) • circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux uz)) := by
        rw [← h1a, ← h1b, ← h1c]
      _ = (2 : ℕ) • circ.evalAt (C Φ) uh
            (br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) uz -
              br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy uz) +
              br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux uz)) := by
        rw [← smul_sub, ← smul_add, ← map_sub, ← map_add]
      _ = 0 := by
        have hz : br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) uz -
            br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy uz) +
            br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux uz) = 0 := by
          rw [hjac0]; abel
        rw [hz, map_zero, smul_zero]
  -- Step 2: Id2 ((2 : ℕ) • S + U = 0)
  have hjA := hjac.evalAt_pure Ξ (Ψ - Ξ) ux uy (circ.evalAt (C Φ) uh uz)
  rw [hξ] at hjA
  have htA := congr_arg (br.evalAt (C Ξ) ux) (htl.evalAt_pure Φ (Ψ - Ξ) uh uy uz)
  rw [map_nsmul, map_add] at htA
  have hjB := hjac.evalAt_pure (Φ + Ξ) (Ψ - Ξ) (circ.evalAt (C Φ) uh ux) uy uz
  have hφξ : (Φ + Ξ) + (Ψ - Ξ) = Φ + Ψ := by ring
  rw [hφξ] at hjB
  have htB := congr_arg (br.evalAt (C (Ψ - Ξ)) uy) (htl.evalAt_pure Φ Ξ uh ux uz)
  rw [map_nsmul, map_add] at htB
  have hjC := hjac.evalAt_pure (Φ + (Ψ - Ξ)) Ξ (circ.evalAt (C Φ) uh uy) ux uz
  have hφψ : (Φ + (Ψ - Ξ)) + Ξ = Φ + Ψ := by ring
  rw [hφψ] at hjC
  have hskewC : br.evalAt (C (Φ + Ψ))
      (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) ux) uz =
      -br.evalAt (C (Φ + Ψ)) (br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh uy)) uz := by
    have hcongr := ConformalProd.evalAt_congr_left br br
      (P₁ := C (Φ + (Ψ - Ξ))) (P₂ := -Polynomial.X - C Ξ) (Q := C (Φ + Ψ))
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
            Polynomial.eval₂_C, Polynomial.C_add, Polynomial.C_sub]; ring)
      (circ.evalAt (C Φ) uh uy) ux uz
    rw [hcongr, hskew.evalAt_neg_partial_sub (C Ξ) (circ.evalAt (C Φ) uh uy) ux,
      map_neg, LinearMap.neg_apply]
  have htC := congr_arg ((br.evalAt (C (Φ + Ψ))).flip uz) (htl.evalAt_pure Φ Ξ uh ux uy)
  rw [map_nsmul ((br.evalAt (C (Φ + Ψ))).flip uz),
    map_add ((br.evalAt (C (Φ + Ψ))).flip uz)] at htC
  dsimp only [LinearMap.flip_apply] at htC
  have hId2 : (2 : ℕ) • S + U = 0 := by
    have eA : br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) -
        (2 : ℕ) • br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz)) =
        -br.evalAt (C Ξ) ux (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) uz) -
          br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh uz)) := by
      rw [htA]
      have hjA' : br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) =
          br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh uz)) -
            br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh uz)) :=
        eq_sub_of_add_eq hjA.symm
      rw [hjA']; abel
    have eB : -br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
        (2 : ℕ) • br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz)) =
        -br.evalAt (C (Φ + Ψ)) (br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) uy) uz +
          br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh uz)) := by
      rw [hjB, htB]; abel
    have eC : br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz) +
        (2 : ℕ) • br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz =
        br.evalAt (C (Φ + Ψ)) (br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) uy) uz +
          br.evalAt (C Ξ) ux (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) uz) := by
      rw [hjC, hskewC, htC]; abel
    calc
      (2 : ℕ) • S + U =
          (br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) -
            (2 : ℕ) • br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz))) +
          (-br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
            (2 : ℕ) • br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz))) +
          (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz) +
            (2 : ℕ) • br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz) := by
        dsimp [S, U]; rw [two_nsmul]; abel
      _ = 0 := by rw [eA, eB, eC]; abel
  calc
    S = ((2 : ℕ) • S + U) - (S + U) := by rw [two_nsmul]; abel
    _ = 0 := by rw [hId2, hId1, sub_zero]

/-- Pure-spectral form of the dual cyclic Jacobi-type identity for a TPCA:
`[[x_Ξ y]_Ψ (h ∘_Φ z)] - [(h ∘_Φ x)_{Φ + Ξ} [y_{Ψ - Ξ} z]] + [(h ∘_Φ y)_{Φ + Ψ - Ξ} [x_Ξ z]] = 0`.
-/
theorem IsTPCA.equ_pure {σ : Type*} {circ br : ConformalProd R A} (h : IsTPCA circ br)
    (Φ Ψ Ξ : MvPolynomial σ R) (uh ux uy uz : ConformalSpace R σ A) :
    br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) -
      br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
      br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz) = 0 := by
  rcases isTPCA_iff.mp h with ⟨_, hlie, htl⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie with ⟨_, hjac⟩
  have h1a := htl.evalAt_pure Φ Ψ uh (br.evalAt (C Ξ) ux uy) uz
  have h1b := htl.evalAt_pure Φ Ξ uh ux (br.evalAt (C (Ψ - Ξ)) uy uz)
  have h1c := htl.evalAt_pure Φ (Ψ - Ξ) uh uy (br.evalAt (C Ξ) ux uz)
  have hjac0 := hjac.evalAt_pure Ξ (Ψ - Ξ) ux uy uz
  have hξ : Ξ + (Ψ - Ξ) = Ψ := by ring
  rw [hξ] at hjac0
  have hsum : (br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz -
      br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz)) +
      br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz))) +
      (br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz) -
        br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
        br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz)) = 0 := by
    calc
      _ = (br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uy)) uz +
            br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) (circ.evalAt (C Φ) uh uz)) -
          (br.evalAt (C (Φ + Ξ)) (circ.evalAt (C Φ) uh ux) (br.evalAt (C (Ψ - Ξ)) uy uz) +
            br.evalAt (C Ξ) ux (circ.evalAt (C Φ) uh (br.evalAt (C (Ψ - Ξ)) uy uz))) +
          (br.evalAt (C (Φ + (Ψ - Ξ))) (circ.evalAt (C Φ) uh uy) (br.evalAt (C Ξ) ux uz) +
            br.evalAt (C (Ψ - Ξ)) uy (circ.evalAt (C Φ) uh (br.evalAt (C Ξ) ux uz))) := by abel
      _ = (2 : ℕ) • circ.evalAt (C Φ) uh
            (br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) uz -
              br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy uz) +
              br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux uz)) := by
        rw [← h1a, ← h1b, ← h1c, ← smul_sub, ← smul_add, ← map_sub, ← map_add]
      _ = 0 := by
        have hz : br.evalAt (C Ψ) (br.evalAt (C Ξ) ux uy) uz -
            br.evalAt (C Ξ) ux (br.evalAt (C (Ψ - Ξ)) uy uz) +
            br.evalAt (C (Ψ - Ξ)) uy (br.evalAt (C Ξ) ux uz) = 0 := by
          rw [hjac0]; abel
        rw [hz, map_zero, smul_zero]
  rw [h.eqs_pure Φ Ψ Ξ uh ux uy uz, zero_add] at hsum
  exact hsum

/-- Cyclic transposed Jacobi-type identity in `ConformalSpace R (Fin 3) A`:
`[(h ∘_λ [x_γ y])_{λ + μ} z] + [(h ∘_λ [y_{μ - γ} z])_{-∂ - γ} x] +`
`[(h ∘_λ [z_{-∂ - γ} x])_{-∂ - μ + γ} y] = 0`. -/
theorem IsTPCA.eqs {circ br : ConformalProd R A} (h : IsTPCA circ br) (h₀ x y z : A) :
    br.evalAt (lam₃ R + mu₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (br.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
            (ConformalSpace.ofVal R (Fin 3) y)))
        (ConformalSpace.ofVal R (Fin 3) z) +
      br.evalAt (-partial₃ R - gam₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (br.evalAt (mu₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) y)
            (ConformalSpace.ofVal R (Fin 3) z)))
        (ConformalSpace.ofVal R (Fin 3) x) +
      br.evalAt (-partial₃ R - mu₃ R + gam₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (br.evalAt (-partial₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) z)
            (ConformalSpace.ofVal R (Fin 3) x)))
        (ConformalSpace.ofVal R (Fin 3) y) = 0 := by
  have hskew := (ConformalProd.isLieConformal_iff.mp (isTPCA_iff.mp h).2.1).1
  have hp1 : -partial₃ R - gam₃ R = -Polynomial.X - gam₃ R := by rw [partial₃_def]
  have hp2 : -partial₃ R - mu₃ R + gam₃ R = -Polynomial.X - (mu₃ R - gam₃ R) := by
    rw [partial₃_def]; ring
  rw [hp1, hp2,
    hskew.evalAt_neg_partial_sub (gam₃ R),
    hskew.evalAt_neg_partial_sub (gam₃ R),
    map_neg, map_neg, LinearMap.neg_apply,
    hskew.evalAt_neg_partial_sub (mu₃ R - gam₃ R), neg_neg]
  have hpure := h.eqs_pure (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (ConformalSpace.ofVal R (Fin 3) h₀) (ConformalSpace.ofVal R (Fin 3) x)
    (ConformalSpace.ofVal R (Fin 3) y) (ConformalSpace.ofVal R (Fin 3) z)
  simp only [Polynomial.C_add, Polynomial.C_sub, ← lam₃_def, ← mu₃_def, ← gam₃_def] at hpure
  rw [← sub_eq_add_neg]
  exact hpure

/-- Dual cyclic transposed Jacobi-type identity in `ConformalSpace R (Fin 3) A`:
`[[x_γ y]_μ (h ∘_λ z)] + [[y_{μ - γ} z]_{-∂ - λ - γ} (h ∘_λ x)] +`
`[[z_{-∂ - γ} x]_{-∂ - λ - μ + γ} (h ∘_λ y)] = 0`. -/
theorem IsTPCA.equ {circ br : ConformalProd R A} (h : IsTPCA circ br) (h₀ x y z : A) :
    br.evalAt (mu₃ R)
        (br.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
          (ConformalSpace.ofVal R (Fin 3) y))
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) z)) +
      br.evalAt (-partial₃ R - lam₃ R - gam₃ R)
        (br.evalAt (mu₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) y)
          (ConformalSpace.ofVal R (Fin 3) z))
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) x)) +
      br.evalAt (-partial₃ R - lam₃ R - mu₃ R + gam₃ R)
        (br.evalAt (-partial₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) z)
          (ConformalSpace.ofVal R (Fin 3) x))
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) y)) = 0 := by
  have hskew := (ConformalProd.isLieConformal_iff.mp (isTPCA_iff.mp h).2.1).1
  have hp1 : -partial₃ R - lam₃ R - gam₃ R = -Polynomial.X - (lam₃ R + gam₃ R) := by
    rw [partial₃_def]; ring
  have hp2 : -partial₃ R - gam₃ R = -Polynomial.X - gam₃ R := by rw [partial₃_def]
  have hp3 : -partial₃ R - lam₃ R - mu₃ R + gam₃ R =
      -Polynomial.X - (lam₃ R + (mu₃ R - gam₃ R)) := by
    rw [partial₃_def]; ring
  rw [hp1, hp2, hp3,
    hskew.evalAt_neg_partial_sub (lam₃ R + gam₃ R),
    hskew.evalAt_neg_partial_sub (gam₃ R),
    map_neg, LinearMap.neg_apply,
    hskew.evalAt_neg_partial_sub (lam₃ R + (mu₃ R - gam₃ R)), neg_neg]
  have hpure := h.equ_pure (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (ConformalSpace.ofVal R (Fin 3) h₀) (ConformalSpace.ofVal R (Fin 3) x)
    (ConformalSpace.ofVal R (Fin 3) y) (ConformalSpace.ofVal R (Fin 3) z)
  simp only [Polynomial.C_add, Polynomial.C_sub, ← lam₃_def, ← mu₃_def, ← gam₃_def] at hpure
  rw [← sub_eq_add_neg]
  exact hpure

/-- Quaternary commutator-product identity in `ConformalSpace R (Fin 3) A`:
`[(u ∘_λ x)_μ (v ∘_γ y)] + [(v ∘_γ x)_{γ + μ - λ} (u ∘_λ y)] = 2 (u ∘_λ v) ∘_{λ + γ} [x_{μ - λ} y]`.
-/
theorem IsTPCA.ss1 {circ br : ConformalProd R A} (h : IsTPCA circ br) (u v x y : A) :
    br.evalAt (mu₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) u)
          (ConformalSpace.ofVal R (Fin 3) x))
        (circ.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) v)
          (ConformalSpace.ofVal R (Fin 3) y)) +
      br.evalAt (gam₃ R + mu₃ R - lam₃ R)
        (circ.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) v)
          (ConformalSpace.ofVal R (Fin 3) x))
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) u)
          (ConformalSpace.ofVal R (Fin 3) y)) =
      (2 : ℕ) • circ.evalAt (lam₃ R + gam₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) u)
          (ConformalSpace.ofVal R (Fin 3) v))
        (br.evalAt (mu₃ R - lam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
          (ConformalSpace.ofVal R (Fin 3) y)) := by
  rcases isTPCA_iff.mp h with ⟨hca, _, htl⟩
  have hassoc := (ConformalProd.isCommAssociative_iff.mp hca).2
  set Λ : MvPolynomial (Fin 3) R := MvPolynomial.X 0
  set M : MvPolynomial (Fin 3) R := MvPolynomial.X 1
  set Γ : MvPolynomial (Fin 3) R := MvPolynomial.X 2
  set U := ConformalSpace.ofVal R (Fin 3) u
  set V := ConformalSpace.ofVal R (Fin 3) v
  set X₀ := ConformalSpace.ofVal R (Fin 3) x
  set Y₀ := ConformalSpace.ofVal R (Fin 3) y
  have ha1 := hassoc.evalAt_pure Λ Γ U V (br.evalAt (C (M - Λ)) X₀ Y₀)
  have ha2 := hassoc.evalAt_pure Λ Γ U V X₀
  have ha3 := hassoc.evalAt_pure Λ Γ U V Y₀
  have hq0 := congr_arg (fun w ↦ (2 : ℕ) • circ.evalAt (C Λ) U w)
    (htl.evalAt_pure Γ (M - Λ) V X₀ Y₀)
  rw [map_nsmul, map_add, smul_add] at hq0
  have hq1a := htl.evalAt_pure Λ (Γ + (M - Λ)) U (circ.evalAt (C Γ) V X₀) Y₀
  have hq1b := htl.evalAt_pure Λ (M - Λ) U X₀ (circ.evalAt (C Γ) V Y₀)
  have hq2 := htl.evalAt_pure (Λ + Γ) (M - Λ) (circ.evalAt (C Λ) U V) X₀ Y₀
  have hr1 : Λ + (Γ + (M - Λ)) = Γ + M := by ring
  have hr2 : (Λ + Γ) + (M - Λ) = Γ + M := by ring
  have hr3 : Λ + (M - Λ) = M := by ring
  have hr4 : Γ + (M - Λ) = Γ + M - Λ := by ring
  rw [hr1] at hq1a
  rw [hr2, ← ha2, ← ha3] at hq2
  rw [hr3] at hq1b
  rw [hq1a, hq1b, ha1, hr4] at hq0
  have hdiff : br.evalAt (C M) (circ.evalAt (C Λ) U X₀) (circ.evalAt (C Γ) V Y₀) +
      br.evalAt (C (Γ + M - Λ)) (circ.evalAt (C Γ) V X₀) (circ.evalAt (C Λ) U Y₀) =
      (2 : ℕ) • circ.evalAt (C (Λ + Γ)) (circ.evalAt (C Λ) U V) (br.evalAt (C (M - Λ)) X₀ Y₀) := by
    have hq0' : (2 : ℕ) • circ.evalAt (C (Λ + Γ)) (circ.evalAt (C Λ) U V)
          (br.evalAt (C (M - Λ)) X₀ Y₀) +
        (br.evalAt (C (Γ + M)) (circ.evalAt (C Λ) U (circ.evalAt (C Γ) V X₀)) Y₀ +
          br.evalAt (C (M - Λ)) X₀ (circ.evalAt (C Λ) U (circ.evalAt (C Γ) V Y₀))) =
        (br.evalAt (C M) (circ.evalAt (C Λ) U X₀) (circ.evalAt (C Γ) V Y₀) +
          br.evalAt (C (Γ + M - Λ)) (circ.evalAt (C Γ) V X₀) (circ.evalAt (C Λ) U Y₀)) +
        (br.evalAt (C (Γ + M)) (circ.evalAt (C Λ) U (circ.evalAt (C Γ) V X₀)) Y₀ +
          br.evalAt (C (M - Λ)) X₀ (circ.evalAt (C Λ) U (circ.evalAt (C Γ) V Y₀))) := by
      calc _ = (2 : ℕ) • ((2 : ℕ) • circ.evalAt (C (Λ + Γ)) (circ.evalAt (C Λ) U V)
            (br.evalAt (C (M - Λ)) X₀ Y₀)) := by rw [← hq2, ← two_nsmul]
        _ = _ := by rw [hq0]; abel
    exact (add_right_cancel hq0').symm
  dsimp only [Λ, M, Γ, U, V, X₀, Y₀] at hdiff
  simpa only [Polynomial.C_add, Polynomial.C_sub, ← lam₃_def, ← mu₃_def, ← gam₃_def] using hdiff

/-- In any transposed Poisson conformal algebra `(A, ∘_λ, [·_λ ·])` over an arbitrary commutative
ring `R`, for any `h₀ ∈ A`, the endomorphism `α_{h₀}(x) = (h₀ ∘_λ x)|_{λ = 0}`
(`circ.leftZerothEnd h₀`) defines a Hom-Lie conformal algebra `(A, [·_λ ·], α_{h₀})`. -/
theorem IsTPCA.isHomLieConformal_leftZerothEnd {circ br : ConformalProd R A}
    (h : IsTPCA circ br) (h₀ : A) :
    IsHomLieConformal br (circ.leftZerothEnd h₀) := by
  have hskew := (ConformalProd.isLieConformal_iff.mp (isTPCA_iff.mp h).2.1).1
  refine isHomLieConformal_iff.mpr ⟨hskew, fun x y z ↦ ?_⟩
  let φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![0, MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (h.equ h₀ x y z)
  rw [map_add, map_add, map_zero,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hm
  simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg, map_lam₃, map_mu₃,
    map_gam₃, map_partial₃, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ConformalSpace.mapSpec_ofVal, map_zero, Polynomial.C_add] at hm
  have hsub1 : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 0) =
      (mu₂ R : (MvPolynomial (Fin 2) R)[X]) := by rw [mu₂_def]; ring
  have hp1 : -Polynomial.X - 0 - C (MvPolynomial.X 0) = -Polynomial.X - lam₂ R := by
    rw [lam₂_def]; ring
  have hp2 : -Polynomial.X - 0 - (C (MvPolynomial.X 0) + C (MvPolynomial.X 1)) +
      C (MvPolynomial.X 0) = -Polynomial.X - mu₂ R := by
    rw [mu₂_def]; ring
  rw [hsub1, hp1, hp2, ← lam₂_def, ← mu₂_def,
    ConformalProd.evalAt_zero_ofVal, ConformalProd.evalAt_zero_ofVal,
    ConformalProd.evalAt_zero_ofVal,
    hskew.evalAt_neg_partial_sub (lam₂ R),
    hskew.evalAt_neg_partial_sub (lam₂ R),
    map_neg, LinearMap.neg_apply,
    hskew.evalAt_neg_partial_sub (mu₂ R), neg_neg,
    ← ConformalProd.leftZerothEnd_apply, ← ConformalProd.leftZerothEnd_apply,
    ← ConformalProd.leftZerothEnd_apply] at hm
  symm
  calc _ = _ - 0 := (sub_zero _).symm
    _ = _ := by rw [← hm]; abel

end ArbitraryCommRingIdentities

/-! ### 2. Fundamental Identities and Poisson Compatibility Over Rings With `2` Invertible -/

section InvertibleTwoIdentities

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A] [Module R A]
  [Module R[X] A] [IsScalarTower R R[X] A]

private lemma eq_zero_of_two_nsmul_eq_zero {M : Type*} [AddCommGroup M] [Module R M] {u : M}
    (hu : (2 : ℕ) • u = 0) : u = 0 := by
  have h2 : (2 : R) • u = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
    exact hu
  calc
    u = ⅟(2 : R) • ((2 : R) • u) := (invOf_smul_smul (2 : R) u).symm
    _ = 0 := by rw [h2, smul_zero]

private lemma eq_of_two_nsmul_eq {M : Type*} [AddCommGroup M] [Module R M] {u v : M}
    (h : (2 : ℕ) • u = (2 : ℕ) • v) : u = v :=
  sub_eq_zero.mp <| eq_zero_of_two_nsmul_eq_zero (R := R) (by rw [smul_sub, h, sub_self])

/-- Pure-spectral form of the cyclic product-bracket identity for a TPCA over a ring with `2`
invertible: `u ∘_Φ [v_Ψ w] - v ∘_Ψ [u_Φ w] + [u_Φ v] ∘_{Φ + Ψ} w = 0`. -/
theorem IsTPCA.eqh_pure {σ : Type*} {circ br : ConformalProd R A} (h : IsTPCA circ br)
    (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    circ.evalAt (C Φ) u (br.evalAt (C Ψ) v w) -
      circ.evalAt (C Ψ) v (br.evalAt (C Φ) u w) +
      circ.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) u v) w = 0 := by
  rcases isTPCA_iff.mp h with ⟨hca, _, htl⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  have e1 := htl.evalAt_pure Φ Ψ u v w
  have e2 := htl.evalAt_pure Ψ Φ v u w
  have e3 := h.dual_leibniz_pure Φ (Φ + Ψ) u v w
  have hadd : Ψ + Φ = Φ + Ψ := add_comm Ψ Φ
  have hsub : (Φ + Ψ) - Φ = Ψ := by ring
  rw [hadd] at e2
  rw [hsub] at e3
  have hcongr : br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) u v) w =
      br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Ψ) v u) w := by
    rw [← hcomm.evalAt_neg_partial_sub (C Φ) v u]
    exact ConformalProd.evalAt_congr_left circ br
      (P₁ := -Polynomial.X - C Φ) (P₂ := C Ψ) (Q := C (Φ + Ψ))
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
            Polynomial.eval₂_C, Polynomial.C_add]) v u w
  refine eq_zero_of_two_nsmul_eq_zero (R := R) ?_
  rw [smul_add, smul_sub, e1, e2, e3, hcongr]
  abel

/-- Cyclic product-bracket identity in `ConformalSpace R (Fin 2) A` when `2` is invertible:
`x ∘_λ [y_μ z] + y ∘_μ [z_{-∂ - λ} x] + z ∘_{-∂ - λ - μ} [x_λ y] = 0`. -/
theorem IsTPCA.eqh {circ br : ConformalProd R A} (h : IsTPCA circ br) (x y z : A) :
    circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) +
      circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (br.evalAt (-partial₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) z)
          (ConformalSpace.ofVal R (Fin 2) x)) +
      circ.evalAt (-partial₂ R - lam₂ R - mu₂ R) (ConformalSpace.ofVal R (Fin 2) z)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y)) = 0 := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, _⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  have hskew := (ConformalProd.isLieConformal_iff.mp hlie).1
  have hp1 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
  have hp2 : -Polynomial.X - lam₂ R - mu₂ R = -Polynomial.X - (lam₂ R + mu₂ R) := by ring
  rw [hp1, hp2,
    hskew.evalAt_neg_partial_sub (lam₂ R), map_neg,
    hcomm.evalAt_neg_partial_sub (lam₂ R + mu₂ R), ← sub_eq_add_neg]
  simpa only [Polynomial.C_add, ← lam₂_def, ← mu₂_def] using
    h.eqh_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
      (ConformalSpace.ofVal R (Fin 2) x) (ConformalSpace.ofVal R (Fin 2) y)
      (ConformalSpace.ofVal R (Fin 2) z)

/-- Dual cyclic bracket-product identity in `ConformalSpace R (Fin 2) A` when `2` is invertible:
`[x_λ y] ∘_μ z + [y_{μ - λ} z] ∘_{-∂ - λ} x + [z_{-∂ - λ} x] ∘_{-∂ - μ + λ} y = 0`. -/
theorem IsTPCA.eqw {circ br : ConformalProd R A} (h : IsTPCA circ br) (x y z : A) :
    circ.evalAt (mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) +
      circ.evalAt (-partial₂ R - lam₂ R)
        (br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z))
        (ConformalSpace.ofVal R (Fin 2) x) +
      circ.evalAt (-partial₂ R - mu₂ R + lam₂ R)
        (br.evalAt (-partial₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) z)
          (ConformalSpace.ofVal R (Fin 2) x))
        (ConformalSpace.ofVal R (Fin 2) y) = 0 := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, _⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  have hskew := (ConformalProd.isLieConformal_iff.mp hlie).1
  have hp1 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
  have hp2 : -partial₂ R - mu₂ R + lam₂ R = -Polynomial.X - (mu₂ R - lam₂ R) := by
    rw [partial₂_def]; ring
  rw [hp1, hp2,
    hcomm.evalAt_neg_partial_sub (lam₂ R),
    hskew.evalAt_neg_partial_sub (lam₂ R),
    hcomm.evalAt_neg_partial_sub (mu₂ R - lam₂ R), map_neg]
  have hpure := h.eqh_pure (MvPolynomial.X 0) (MvPolynomial.X 1 - MvPolynomial.X 0)
    (ConformalSpace.ofVal R (Fin 2) x) (ConformalSpace.ofVal R (Fin 2) y)
    (ConformalSpace.ofVal R (Fin 2) z)
  have hsum : MvPolynomial.X 0 + (MvPolynomial.X 1 - MvPolynomial.X 0) =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) := by ring
  rw [hsum] at hpure
  simp only [Polynomial.C_sub, ← lam₂_def, ← mu₂_def] at hpure
  rw [← hpure]
  abel

/-- Cyclic bracket-square identity in `ConformalSpace R (Fin 3) A` when `2` is invertible:
`[h_λ x] ∘_{λ + γ} [y_{μ - γ} z] + [h_λ y] ∘_{λ + μ - γ} [z_{-∂ - γ} x] +`
`[h_λ z] ∘_{-∂ - μ} [x_γ y] = 0`. -/
theorem IsTPCA.eql {circ br : ConformalProd R A} (h : IsTPCA circ br) (h₀ x y z : A) :
    circ.evalAt (lam₃ R + gam₃ R)
        (br.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) x))
        (br.evalAt (mu₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) y)
          (ConformalSpace.ofVal R (Fin 3) z)) +
      circ.evalAt (lam₃ R + mu₃ R - gam₃ R)
        (br.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) y))
        (br.evalAt (-partial₃ R - gam₃ R) (ConformalSpace.ofVal R (Fin 3) z)
          (ConformalSpace.ofVal R (Fin 3) x)) +
      circ.evalAt (-partial₃ R - mu₃ R)
        (br.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) h₀)
          (ConformalSpace.ofVal R (Fin 3) z))
        (br.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
          (ConformalSpace.ofVal R (Fin 3) y)) = 0 := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, htl⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  have hskew := (ConformalProd.isLieConformal_iff.mp hlie).1
  set Λ : MvPolynomial (Fin 3) R := MvPolynomial.X 0
  set M : MvPolynomial (Fin 3) R := MvPolynomial.X 1
  set Γ : MvPolynomial (Fin 3) R := MvPolynomial.X 2
  set H := ConformalSpace.ofVal R (Fin 3) h₀
  set X₀ := ConformalSpace.ofVal R (Fin 3) x
  set Y₀ := ConformalSpace.ofVal R (Fin 3) y
  set Z₀ := ConformalSpace.ofVal R (Fin 3) z
  have hp1 : -partial₃ R - gam₃ R = -Polynomial.X - C Γ := by rw [partial₃_def, gam₃_def]
  have hp2 : -partial₃ R - mu₃ R = -Polynomial.X - C M := by rw [partial₃_def, mu₃_def]
  have hr1 : lam₃ R + mu₃ R - gam₃ R = C (Λ + (M - Γ)) := by
    rw [lam₃_def, mu₃_def, gam₃_def, Polynomial.C_add, Polynomial.C_sub]; ring
  rw [hp1, hp2, hr1, lam₃_def, mu₃_def, gam₃_def,
    hskew.evalAt_neg_partial_sub (C Γ), map_neg,
    hcomm.evalAt_neg_partial_sub (C M), ← Polynomial.C_add, ← Polynomial.C_sub]
  refine eq_zero_of_two_nsmul_eq_zero (R := R) ?_
  have d1 := h.dual_leibniz_pure Λ (Λ + Γ) H X₀ (br.evalAt (C (M - Γ)) Y₀ Z₀)
  have d2 := h.dual_leibniz_pure Λ (Λ + (M - Γ)) H Y₀ (br.evalAt (C Γ) X₀ Z₀)
  have d3 := htl.evalAt_pure M Λ (br.evalAt (C Γ) X₀ Y₀) H Z₀
  have hs1 : (Λ + Γ) - Λ = Γ := by ring
  have hs2 : (Λ + (M - Γ)) - Λ = M - Γ := by ring
  have hs3 : M + Λ = Λ + M := add_comm M Λ
  rw [hs1] at d1
  rw [hs2] at d2
  rw [hs3] at d3
  have hcongr : br.evalAt (C (Λ + M)) (circ.evalAt (C M) (br.evalAt (C Γ) X₀ Y₀) H) Z₀ =
      br.evalAt (C (Λ + M)) (circ.evalAt (C Λ) H (br.evalAt (C Γ) X₀ Y₀)) Z₀ := by
    rw [← hcomm.evalAt_neg_partial_sub (C Λ) (br.evalAt (C Γ) X₀ Y₀) H]
    exact (ConformalProd.evalAt_congr_left circ br
      (P₁ := -Polynomial.X - C Λ) (P₂ := C M) (Q := C (Λ + M))
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
            Polynomial.eval₂_C, Polynomial.C_add])
      (br.evalAt (C Γ) X₀ Y₀) H Z₀).symm
  rw [hcongr] at d3
  have heqh := congr_arg (br.evalAt (C Λ) H) (h.eqh_pure Γ (M - Γ) X₀ Y₀ Z₀)
  have hs4 : Γ + (M - Γ) = M := by ring
  rw [hs4, map_add, map_sub, map_zero] at heqh
  have heqs := h.eqs_pure Λ M Γ H X₀ Y₀ Z₀
  rw [smul_add, smul_add, smul_neg, d1, d2, d3]
  calc _ = (br.evalAt (C (Λ + M)) (circ.evalAt (C Λ) H (br.evalAt (C Γ) X₀ Y₀)) Z₀ -
        br.evalAt (C Γ) X₀ (circ.evalAt (C Λ) H (br.evalAt (C (M - Γ)) Y₀ Z₀)) +
        br.evalAt (C (M - Γ)) Y₀ (circ.evalAt (C Λ) H (br.evalAt (C Γ) X₀ Z₀))) +
      (br.evalAt (C Λ) H (circ.evalAt (C Γ) X₀ (br.evalAt (C (M - Γ)) Y₀ Z₀)) -
        br.evalAt (C Λ) H (circ.evalAt (C (M - Γ)) Y₀ (br.evalAt (C Γ) X₀ Z₀)) +
        br.evalAt (C Λ) H (circ.evalAt (C M) (br.evalAt (C Γ) X₀ Y₀) Z₀)) := by abel
    _ = 0 := by rw [heqs, heqh, add_zero]

/-- Quaternary associator-bracket identity in `ConformalSpace R (Fin 3) A` when `2` is invertible:
`x ∘_{μ - λ} [u_λ (v ∘_γ y)] + [(v ∘_γ x)_{γ + μ - λ} u] ∘_{γ + μ} y =`
`(u ∘_λ v) ∘_{λ + γ} [x_{μ - λ} y]`. -/
theorem IsTPCA.ss2 {circ br : ConformalProd R A} (h : IsTPCA circ br) (u v x y : A) :
    circ.evalAt (mu₃ R - lam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
        (br.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) u)
          (circ.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) v)
            (ConformalSpace.ofVal R (Fin 3) y))) +
      circ.evalAt (gam₃ R + mu₃ R)
        (br.evalAt (gam₃ R + mu₃ R - lam₃ R)
          (circ.evalAt (gam₃ R) (ConformalSpace.ofVal R (Fin 3) v)
            (ConformalSpace.ofVal R (Fin 3) x))
          (ConformalSpace.ofVal R (Fin 3) u))
        (ConformalSpace.ofVal R (Fin 3) y) =
      circ.evalAt (lam₃ R + gam₃ R)
        (circ.evalAt (lam₃ R) (ConformalSpace.ofVal R (Fin 3) u)
          (ConformalSpace.ofVal R (Fin 3) v))
        (br.evalAt (mu₃ R - lam₃ R) (ConformalSpace.ofVal R (Fin 3) x)
          (ConformalSpace.ofVal R (Fin 3) y)) := by
  rcases isTPCA_iff.mp h with ⟨hca, _, htl⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca with ⟨hcomm, hassoc⟩
  set Λ : MvPolynomial (Fin 3) R := MvPolynomial.X 0
  set M : MvPolynomial (Fin 3) R := MvPolynomial.X 1
  set Γ : MvPolynomial (Fin 3) R := MvPolynomial.X 2
  set U := ConformalSpace.ofVal R (Fin 3) u
  set V := ConformalSpace.ofVal R (Fin 3) v
  set X₀ := ConformalSpace.ofVal R (Fin 3) x
  set Y₀ := ConformalSpace.ofVal R (Fin 3) y
  refine eq_of_two_nsmul_eq (R := R) ?_
  have hss1 := h.ss1 u v x y
  simp only [lam₃_def, mu₃_def, gam₃_def, ← Polynomial.C_add, ← Polynomial.C_sub] at hss1 ⊢
  have hf5 := htl.evalAt_pure (M - Λ) Λ X₀ U (circ.evalAt (C Γ) V Y₀)
  have hr1 : (M - Λ) + Λ = M := by ring
  rw [hr1] at hf5
  have hcongr1 : br.evalAt (C M) (circ.evalAt (C (M - Λ)) X₀ U) (circ.evalAt (C Γ) V Y₀) =
      br.evalAt (C M) (circ.evalAt (C Λ) U X₀) (circ.evalAt (C Γ) V Y₀) := by
    rw [← hcomm.evalAt_neg_partial_sub (C Λ) X₀ U]
    exact ConformalProd.evalAt_congr_left circ br
      (P₁ := C (M - Λ)) (P₂ := -Polynomial.X - C Λ) (Q := C M)
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
            Polynomial.eval₂_C, Polynomial.C_sub])
      X₀ U (circ.evalAt (C Γ) V Y₀)
  rw [hcongr1] at hf5
  have hf6 := h.dual_leibniz_pure (Γ + M - Λ) (Γ + M) (circ.evalAt (C Γ) V X₀) U Y₀
  have hr2 : (Γ + M) - (Γ + M - Λ) = Λ := by ring
  rw [hr2] at hf6
  have hass : circ.evalAt (C (M - Λ)) X₀ (circ.evalAt (C Γ) V Y₀) =
      circ.evalAt (C (Γ + M - Λ)) (circ.evalAt (C Γ) V X₀) Y₀ := by
    rw [hassoc.evalAt_pure (M - Λ) Γ X₀ V Y₀, ← hcomm.evalAt_neg_partial_sub (C (M - Λ)) V X₀]
    have hr3 : (M - Λ) + Γ = Γ + M - Λ := by ring
    rw [hr3]
    exact ConformalProd.evalAt_congr_left circ circ
      (P₁ := -Polynomial.X - C (M - Λ)) (P₂ := C Γ) (Q := C (Γ + M - Λ))
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
            Polynomial.eval₂_C, Polynomial.C_add, Polynomial.C_sub])
      V X₀ Y₀
  rw [smul_add, hf5, hf6, hass, ← hss1]
  abel

/-- Let `(A, ∘_λ)` be a commutative associative conformal algebra and `(A, [·_λ ·])` be a Lie
conformal algebra over a commutative ring `R` with `2` invertible. Then `(A, ∘_λ, [·_λ ·])` is
simultaneously a Poisson conformal algebra and a transposed Poisson conformal algebra if and only
if `a ∘_λ [b_μ c] = 0`, `[b_{μ - λ} a] ∘_μ c = 0`, and `[(a ∘_λ b)_{λ + μ} c] = 0` for all
`a, b, c ∈ A`. -/
theorem isPoissonConformal_and_isTPCA_iff {circ br : ConformalProd R A}
    (hca : circ.IsCommAssociative) (hlie : br.IsLieConformal) :
    (IsPoissonConformal circ br ∧ IsTPCA circ br) ↔
      ∀ a b c : A,
        circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c)) = 0 ∧
        circ.evalAt (mu₂ R)
          (br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) a))
          (ConformalSpace.ofVal R (Fin 2) c) = 0 ∧
        br.evalAt (lam₂ R + mu₂ R)
          (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) b))
          (ConformalSpace.ofVal R (Fin 2) c) = 0 := by
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  have hskew := (ConformalProd.isLieConformal_iff.mp hlie).1
  constructor
  · rintro ⟨hpca, htpca⟩ a b c
    have hp := (isPoissonConformal_iff.mp hpca).2.2
    have htl := (isTPCA_iff.mp htpca).2.2
    -- Step 1: prove [b_{μ - λ} a] ∘_μ c = 0 for all a, b, c
    have hz2 : ∀ x y z : A,
        circ.evalAt (mu₂ R)
          (br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) y)
            (ConformalSpace.ofVal R (Fin 2) x))
          (ConformalSpace.ofVal R (Fin 2) z) = 0 := by
      intro x y z
      set X₀ := ConformalSpace.ofVal R (Fin 2) x
      set Y₀ := ConformalSpace.ofVal R (Fin 2) y
      set Z₀ := ConformalSpace.ofVal R (Fin 2) z
      have hd := htpca.dual_leibniz x y z
      have hp1 := hp.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1 - MvPolynomial.X 0) X₀ Y₀ Z₀
      have hp2 := hp.evalAt_pure (MvPolynomial.X 1 - MvPolynomial.X 0) (MvPolynomial.X 0) Y₀ X₀ Z₀
      have heqh := htpca.eqh_pure (MvPolynomial.X 0) (MvPolynomial.X 1 - MvPolynomial.X 0) X₀ Y₀ Z₀
      have hs1 : MvPolynomial.X 0 + (MvPolynomial.X 1 - MvPolynomial.X 0) =
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) := by ring
      have hs2 : (MvPolynomial.X 1 - MvPolynomial.X 0) + MvPolynomial.X 0 =
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) := by ring
      rw [hs1] at hp1 heqh
      rw [hs2] at hp2
      simp only [Polynomial.C_sub, ← lam₂_def, ← mu₂_def] at hp1 hp2 heqh
      rw [hp1, hp2, two_nsmul] at hd
      calc circ.evalAt (mu₂ R) (br.evalAt (mu₂ R - lam₂ R) Y₀ X₀) Z₀
        = ((circ.evalAt (mu₂ R) (br.evalAt (lam₂ R) X₀ Y₀) Z₀ +
              circ.evalAt (mu₂ R) (br.evalAt (lam₂ R) X₀ Y₀) Z₀) -
            ((circ.evalAt (mu₂ R) (br.evalAt (lam₂ R) X₀ Y₀) Z₀ +
                circ.evalAt (mu₂ R - lam₂ R) Y₀ (br.evalAt (lam₂ R) X₀ Z₀)) -
              (circ.evalAt (mu₂ R) (br.evalAt (mu₂ R - lam₂ R) Y₀ X₀) Z₀ +
                circ.evalAt (lam₂ R) X₀ (br.evalAt (mu₂ R - lam₂ R) Y₀ Z₀)))) -
          (circ.evalAt (lam₂ R) X₀ (br.evalAt (mu₂ R - lam₂ R) Y₀ Z₀) -
            circ.evalAt (mu₂ R - lam₂ R) Y₀ (br.evalAt (lam₂ R) X₀ Z₀) +
            circ.evalAt (mu₂ R) (br.evalAt (lam₂ R) X₀ Y₀) Z₀) := by abel
        _ = 0 := by rw [sub_eq_zero.mpr hd, heqh, sub_zero]
    -- Step 2: deduce [x_λ y] ∘_{λ + μ} z = 0 for all x, y, z
    have hz2_sum : ∀ x y z : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y))
          (ConformalSpace.ofVal R (Fin 2) z) = 0 := by
      intro x y z
      let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
        MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
      have hm := congr_arg (ConformalSpace.mapSpec φ) (hz2 y x z)
      rw [map_zero, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hm
      simp only [φ, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hm
      have hsub : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 1) =
          (lam₂ R : (MvPolynomial (Fin 2) R)[X]) := by rw [lam₂_def]; ring
      rw [hsub, ← lam₂_def, ← mu₂_def] at hm
      exact hm
    -- Step 3: deduce a ∘_λ [b_μ c] = 0 and [(a ∘_λ b)_{λ + μ} c] = 0
    have heqh0 := htpca.eqh_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
      (ConformalSpace.ofVal R (Fin 2) a) (ConformalSpace.ofVal R (Fin 2) b)
      (ConformalSpace.ofVal R (Fin 2) c)
    simp only [Polynomial.C_add, ← lam₂_def, ← mu₂_def] at heqh0
    rw [hz2_sum a b c, add_zero] at heqh0
    have hsym : circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c)) := (sub_eq_zero.mp heqh0).symm
    let ψ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1]
    have hd_pca := congr_arg (ConformalSpace.mapSpec ψ)
      ((isConformalLeibniz_iff_dual hcomm hskew).mp hp a b c)
    rw [map_add, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt] at hd_pca
    simp only [ψ, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hd_pca
    have hsub2 : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 0) =
        (mu₂ R : (MvPolynomial (Fin 2) R)[X]) := by rw [mu₂_def]; ring
    rw [hsub2, ← lam₂_def, ← mu₂_def, hsym] at hd_pca
    have hp_bac := hp.evalAt_pure (MvPolynomial.X 1) (MvPolynomial.X 0)
      (ConformalSpace.ofVal R (Fin 2) b) (ConformalSpace.ofVal R (Fin 2) a)
      (ConformalSpace.ofVal R (Fin 2) c)
    have hcomm_xy : MvPolynomial.X 1 + MvPolynomial.X 0 =
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) := add_comm _ _
    rw [hcomm_xy] at hp_bac
    simp only [Polynomial.C_add, ← lam₂_def, ← mu₂_def] at hp_bac
    have hz2_mu := congr_arg (ConformalSpace.mapSpec ψ) (hz2 a b c)
    rw [map_zero, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hz2_mu
    simp only [ψ, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hz2_mu
    rw [hsub2, ← lam₂_def, ← mu₂_def] at hz2_mu
    rw [hz2_mu, zero_add] at hp_bac
    have htl_abc := isTransposedConformalLeibniz_iff.mp htl a b c
    rw [hd_pca, hp_bac, two_nsmul] at htl_abc
    have hz1 : circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) = 0 := by
      set z1 := circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c))
      calc z1 = ((z1 + z1) + z1) - (z1 + z1) := by abel
        _ = 0 := by rw [← htl_abc, sub_self]
    have hz3 : br.evalAt (lam₂ R + mu₂ R)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) = 0 := by
      rw [hd_pca, hz1, add_zero]
    exact ⟨hz1, hz2 a b c, hz3⟩
  · intro hz
    have hbr_circ : ∀ a b c : A,
        br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) c)) = 0 := by
      intro a b c
      have h3 := (hz a c b).2.2
      have hsp := congr_arg (eval2Spec (lam₂ R) (-partial₂ R - lam₂ R - mu₂ R)) h3
      rw [map_zero, eval2Spec_evalAt_left circ br
        (P := lam₂ R) (P' := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (by simp) a c b] at hsp
      have hp1 : lam₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -Polynomial.X - mu₂ R := by
        rw [partial₂_def]; ring
      rw [hp1, hskew.evalAt_neg_partial_sub (mu₂ R), neg_eq_zero] at hsp
      exact hsp
    have hz2_sum : ∀ a b c : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) b))
          (ConformalSpace.ofVal R (Fin 2) c) = 0 := by
      intro a b c
      let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
        MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
      have hm := congr_arg (ConformalSpace.mapSpec φ) (hz b a c).2.1
      rw [map_zero, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hm
      simp only [φ, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hm
      have hsub : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 1) =
          (lam₂ R : (MvPolynomial (Fin 2) R)[X]) := by rw [lam₂_def]; ring
      rw [hsub, ← lam₂_def, ← mu₂_def] at hm
      exact hm
    have hbr_circ_lam : ∀ a b c : A,
        br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c)) = 0 := by
      intro a b c
      let sw : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
        MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]
      have hm := congr_arg (ConformalSpace.mapSpec sw) (hbr_circ b a c)
      rw [map_zero, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hm
      simpa [sw, ← lam₂_def, ← mu₂_def] using hm
    refine ⟨isPoissonConformal_iff.mpr ⟨hca, hlie, isConformalLeibniz_iff.mpr fun a b c ↦ ?_⟩,
      isTPCA_iff.mpr ⟨hca, hlie, isTransposedConformalLeibniz_iff.mpr fun a b c ↦ ?_⟩⟩
    · have hcirc_br : circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) c)) = 0 := by
        let sw : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
          MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]
        have hm := congr_arg (ConformalSpace.mapSpec sw) (hz b a c).1
        rw [map_zero, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt] at hm
        simpa [sw, ← lam₂_def, ← mu₂_def] using hm
      rw [hbr_circ_lam a b c, hz2_sum a b c, hcirc_br, add_zero]
    · rw [(hz a b c).1, (hz a b c).2.2, hbr_circ a b c, smul_zero, add_zero]

end InvertibleTwoIdentities

end Papers.arxiv_2603_14735

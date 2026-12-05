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

public import PaperLib.Algebra.Vertex.ConformalAlgebra.Virasoro
import Mathlib.Tactic.Abel

/-!
# Transposed Poisson Conformal Algebras: Definitions, Dual Rule, and `n`-th Product Formula

This module formalizes the core definitions and mode characterizations of transposed Poisson
conformal algebras over an arbitrary commutative ring `R`, together with their dual form and
divided-power `n`-th product equivalence.

## Main declarations

- `IsTransposedConformalLeibniz`, `IsTransposedConformalLeibniz.evalAt_pure`,
  `isTransposedConformalLeibniz_of_span`: transposed conformal Leibniz rule, pure-spectral
  multilinear extension, and `R[∂]`-generator reduction.
- `IsNoncommTPCA`, `IsTPCA`, `IsTPCA.isNoncommTPCA`: noncommutative and commutative transposed
  Poisson conformal algebras.
- `isTransposedConformalLeibniz_iff_dual`, `IsTPCA.dual_leibniz`,
  `IsTPCA.dual_leibniz_pure`: equivalence with the dual transposed conformal Leibniz rule under
  commutativity and skew-symmetry.
- `isTransposedConformalLeibniz_iff_coeffProd`, `IsTransposedConformalLeibniz.divPowProd`,
  `isTransposedConformalLeibniz_iff_divPowProd`: polynomial-coefficient and divided-power `n`-th
  product characterizations.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 3.1):
  - Definition 3.1: `IsTransposedConformalLeibniz`, `IsNoncommTPCA`, `IsTPCA`.
  - Remark 3.2: `isTransposedConformalLeibniz_iff_dual`, `IsTPCA.dual_leibniz`,
    `IsTPCA.dual_leibniz_pure`.
  - Equation (3.3): `isTransposedConformalLeibniz_iff_coeffProd`,
    `IsTransposedConformalLeibniz.divPowProd`, `isTransposedConformalLeibniz_iff_divPowProd`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra

/-! ### 1. Transposed Conformal Leibniz Rule and Dual Form -/

section BasicDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- The *transposed conformal Leibniz rule*
`2 (a ∘_λ [b_μ c]) = [(a ∘_λ b)_{λ + μ} c] + [b_μ (a ∘_λ c)]` in `A[λ, μ]`. -/
def IsTransposedConformalLeibniz (circ br : ConformalProd R A) : Prop :=
  ∀ a b c : A,
    (2 : ℕ) • circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
      (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (ConformalSpace.ofVal R (Fin 2) c)) =
    br.evalAt (lam₂ R + mu₂ R)
      (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) b))
      (ConformalSpace.ofVal R (Fin 2) c) +
    br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
      (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) c))

theorem isTransposedConformalLeibniz_def (circ br : ConformalProd R A) :
    IsTransposedConformalLeibniz circ br = ∀ a b c : A,
      (2 : ℕ) • circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      br.evalAt (lam₂ R + mu₂ R)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c)) := by rfl

@[simp, grind =]
theorem isTransposedConformalLeibniz_iff {circ br : ConformalProd R A} :
    IsTransposedConformalLeibniz circ br ↔ ∀ a b c : A,
      (2 : ℕ) • circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      br.evalAt (lam₂ R + mu₂ R)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c)) := Iff.rfl

/-- Pure-spectral multilinear extension of `IsTransposedConformalLeibniz` to arbitrary elements of
`ConformalSpace R σ A`. -/
theorem IsTransposedConformalLeibniz.evalAt_pure {σ : Type*} {circ br : ConformalProd R A}
    (h : IsTransposedConformalLeibniz circ br) (Φ Ψ : MvPolynomial σ R)
    (u v w : ConformalSpace R σ A) :
    (2 : ℕ) • circ.evalAt (C Φ) u (br.evalAt (C Ψ) v w) =
      br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) u v) w +
        br.evalAt (C Ψ) v (circ.evalAt (C Φ) u w) := by
  refine lift_pure3
    (F := fun x y z ↦ (2 : ℕ) • circ.evalAt (C Φ) x (br.evalAt (C Ψ) y z))
    (G := fun x y z ↦ br.evalAt (C (Φ + Ψ)) (circ.evalAt (C Φ) x y) z +
      br.evalAt (C Ψ) y (circ.evalAt (C Φ) x z))
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_nsmul]
      congr 2; ac_rfl)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_add]
      congr 1 <;> (congr 2; ac_rfl))
    (fun x y z ↦ ?_) u v w
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval ![Φ, Ψ]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (isTransposedConformalLeibniz_iff.mp h x y z)
  rw [map_nsmul, map_add, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt] at hm
  simpa [φ, Polynomial.C_add] using hm

/-- Generator reduction for `IsTransposedConformalLeibniz` on an `R[∂]`-generating set `S`. -/
theorem isTransposedConformalLeibniz_of_span {circ br : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (2 : ℕ) • circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      br.evalAt (lam₂ R + mu₂ R)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c))) :
    IsTransposedConformalLeibniz circ br :=
  isTransposedConformalLeibniz_iff.mpr <|
    trilinear_fin2_eq_of_span ((isStandardTrilinear_right circ br).nsmul 2)
      ((isStandardTrilinear_left circ br).add (isStandardTrilinear_flip circ br)) hS h

/-- A *noncommutative transposed Poisson conformal algebra* `(A, ∘_λ, [·_λ ·])` consists of an
associative conformal product `circ` and a Lie conformal bracket `br` satisfying
`IsTransposedConformalLeibniz circ br`. -/
def IsNoncommTPCA (circ br : ConformalProd R A) : Prop :=
  circ.IsAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br

theorem isNoncommTPCA_def (circ br : ConformalProd R A) :
    IsNoncommTPCA circ br =
      (circ.IsAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br) := by rfl

@[simp, grind =]
theorem isNoncommTPCA_iff {circ br : ConformalProd R A} :
    IsNoncommTPCA circ br ↔
      circ.IsAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br := Iff.rfl

/-- A *transposed Poisson conformal algebra* (TPCA) `(A, ∘_λ, [·_λ ·])` consists of a commutative
associative conformal product `circ` and a Lie conformal bracket `br` satisfying
`IsTransposedConformalLeibniz circ br`. -/
def IsTPCA (circ br : ConformalProd R A) : Prop :=
  circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br

theorem isTPCA_def (circ br : ConformalProd R A) :
    IsTPCA circ br =
      (circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br) := by rfl

@[simp, grind =]
theorem isTPCA_iff {circ br : ConformalProd R A} :
    IsTPCA circ br ↔
      circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsTransposedConformalLeibniz circ br := Iff.rfl

/-- Every transposed Poisson conformal algebra is a noncommutative TPCA. -/
theorem IsTPCA.isNoncommTPCA {circ br : ConformalProd R A} (h : IsTPCA circ br) :
    IsNoncommTPCA circ br := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, htl⟩
  exact isNoncommTPCA_iff.mpr ⟨(ConformalProd.isCommAssociative_iff.mp hca).2, hlie, htl⟩

/-- When `circ` is commutative and `br` is skew-symmetric, the transposed conformal Leibniz rule
`2 (a ∘_λ [b_μ c]) = [(a ∘_λ b)_{λ + μ} c] + [b_μ (a ∘_λ c)]` is equivalent to its dual form
`2 ([a_λ b] ∘_μ c) = [a_λ (b ∘_{μ - λ} c)] - [b_{μ - λ} (a ∘_λ c)]`. -/
theorem isTransposedConformalLeibniz_iff_dual {circ br : ConformalProd R A}
    (hcomm : circ.IsCommutative) (hskew : br.IsSkewSymmetric) :
    IsTransposedConformalLeibniz circ br ↔
      ∀ a b c : A,
        (2 : ℕ) • circ.evalAt (mu₂ R)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) b))
          (ConformalSpace.ofVal R (Fin 2) c) =
        br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c)) -
        br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) c)) := by
  constructor
  · intro h a b c
    have hsp := congr_arg (eval2Spec (-partial₂ R - mu₂ R) (lam₂ R))
      (isTransposedConformalLeibniz_iff.mp h c a b)
    rw [map_nsmul, map_add,
      eval2Spec_evalAt_right circ br
        (P := -partial₂ R - mu₂ R) (Q := lam₂ R) (Q' := lam₂ R)
        (by simp) c a b,
      eval2Spec_evalAt_left circ br
        (P := -partial₂ R - mu₂ R) (P' := -partial₂ R - lam₂ R) (Q := lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg]; ring) c a b,
      eval2Spec_evalAt_right_swap br circ
        (P := -partial₂ R - mu₂ R) (P' := -partial₂ R - (mu₂ R - lam₂ R)) (Q := lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) a c b] at hsp
    have hp1 : -partial₂ R - mu₂ R = -Polynomial.X - mu₂ R := by rw [partial₂_def]
    have hp2 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
    have hp3 : -partial₂ R - mu₂ R + lam₂ R = -Polynomial.X - (mu₂ R - lam₂ R) := by
      rw [partial₂_def]; ring
    have hp4 : -partial₂ R - (mu₂ R - lam₂ R) = -Polynomial.X - (mu₂ R - lam₂ R) := by
      rw [partial₂_def]
    rw [hp3, hp1, hp2, hp4,
      hcomm.evalAt_neg_partial_sub (mu₂ R),
      hcomm.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (mu₂ R - lam₂ R),
      hcomm.evalAt_neg_partial_sub (mu₂ R - lam₂ R),
      neg_add_eq_sub] at hsp
    exact hsp
  · intro hd
    refine isTransposedConformalLeibniz_iff.mpr fun a b c ↦ ?_
    let shift : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1]
    have hshift := congr_arg (ConformalSpace.mapSpec shift) (hd b c a)
    rw [map_nsmul, map_sub, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt] at hshift
    simp only [shift, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hshift
    have hsub : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 0) =
        (C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) R)[X]) := by ring
    rw [hsub, ← lam₂_def, ← mu₂_def] at hshift
    have hsp := congr_arg (eval2Spec (mu₂ R) (-partial₂ R - lam₂ R - mu₂ R)) hshift
    rw [map_nsmul, map_sub,
      eval2Spec_evalAt_left br circ
        (P := mu₂ R) (P' := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
        (by simp) b c a,
      eval2Spec_evalAt_right br circ
        (P := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) b c a,
      eval2Spec_evalAt_right_swap br circ
        (P := mu₂ R) (P' := -partial₂ R - lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) c b a] at hsp
    have hp1 : mu₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -Polynomial.X - lam₂ R := by
      rw [partial₂_def]; ring
    have hp2 : -partial₂ R - lam₂ R - mu₂ R = -Polynomial.X - (lam₂ R + mu₂ R) := by
      rw [partial₂_def]; ring
    have hp3 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
    rw [hp1, hp2, hp3,
      hcomm.evalAt_neg_partial_sub (lam₂ R),
      hcomm.evalAt_neg_partial_sub (lam₂ R),
      hcomm.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (lam₂ R + mu₂ R),
      sub_neg_eq_add, add_comm] at hsp
    exact hsp

/-- Dual transposed conformal Leibniz rule for any TPCA:
`2 ([a_λ b] ∘_μ c) = [a_λ (b ∘_{μ - λ} c)] - [b_{μ - λ} (a ∘_λ c)]`. -/
theorem IsTPCA.dual_leibniz {circ br : ConformalProd R A} (h : IsTPCA circ br) (a b c : A) :
    (2 : ℕ) • circ.evalAt (mu₂ R)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) b))
      (ConformalSpace.ofVal R (Fin 2) c) =
    br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (ConformalSpace.ofVal R (Fin 2) c)) -
    br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
      (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) c)) := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, htl⟩
  exact (isTransposedConformalLeibniz_iff_dual
    (ConformalProd.isCommAssociative_iff.mp hca).1
    (ConformalProd.isLieConformal_iff.mp hlie).1).mp htl a b c

/-- Pure-spectral multilinear dual transposed conformal Leibniz rule for any TPCA:
`2 ([u_Φ v] ∘_Ψ w) = [u_Φ (v ∘_{Ψ - Φ} w)] - [v_{Ψ - Φ} (u ∘_Φ w)]`. -/
theorem IsTPCA.dual_leibniz_pure {σ : Type*} {circ br : ConformalProd R A}
    (h : IsTPCA circ br) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    (2 : ℕ) • circ.evalAt (C Ψ) (br.evalAt (C Φ) u v) w =
      br.evalAt (C Φ) u (circ.evalAt (C (Ψ - Φ)) v w) -
        br.evalAt (C (Ψ - Φ)) v (circ.evalAt (C Φ) u w) := by
  refine lift_pure3
    (F := fun x y z ↦ (2 : ℕ) • circ.evalAt (C Ψ) (br.evalAt (C Φ) x y) z)
    (G := fun x y z ↦ br.evalAt (C Φ) x (circ.evalAt (C (Ψ - Φ)) y z) -
      br.evalAt (C (Ψ - Φ)) y (circ.evalAt (C Φ) x z))
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp [map_add, smul_add])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_nsmul]
      congr 2; ac_rfl)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_sub]
      congr 1 <;> (congr 2; ac_rfl))
    (fun x y z ↦ ?_) u v w
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval ![Φ, Ψ]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (h.dual_leibniz x y z)
  rw [map_nsmul, map_sub, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt] at hm
  simpa [φ, Polynomial.map_sub, Polynomial.C_sub] using hm

end BasicDefs

/-! ### 2. Divided-Power `n`-th Product Characterization -/

section ModeFormula

private def idx2 (n m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 m

private lemma idx2_decomp (d : Fin 2 →₀ ℕ) : d = idx2 (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp [idx2]

private lemma idx2_inj {n₁ m₁ n₂ m₂ : ℕ} :
    idx2 n₁ m₁ = idx2 n₂ m₂ ↔ n₁ = n₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hn, hm⟩ ↦ by rw [hn, hm]⟩
  · have h0 := DFunLike.congr_fun h 0
    simpa [idx2] using h0
  · have h1 := DFunLike.congr_fun h 1
    simpa [idx2] using h1

section CommRingModes

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

private lemma coeff_specSMul_ofVal {σ : Type*} (s : MvPolynomial σ R) (a : A) (d : σ →₀ ℕ) :
    (ConformalSpace.specSMul s (ConformalSpace.ofVal R σ a)).coeff d = s.coeff d • a := by
  classical
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [ConformalSpace.specSMul_add, ConformalSpace.coeff_add, Finsupp.add_apply, hp, hq,
      ← add_smul]
    rfl
  | monomial d₀ r =>
    rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero,
      ConformalSpace.coeff_single, MvPolynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs <;> simp

private lemma evalPolyModuleAt_fin2_X (i : Fin 2) (j : ℕ) (a : A) :
    evalPolyModuleAt (C (MvPolynomial.X i : MvPolynomial (Fin 2) R))
        (PolynomialModule.single R[X] j a) =
      ConformalSpace.single R (Finsupp.single i j) a := by
  rw [evalPolyModuleAt_single, ← Polynomial.C_pow, ConformalSpace.paramEnd_C,
    ConformalSpace.ofVal_def]
  have hx : (MvPolynomial.X i : MvPolynomial (Fin 2) R) ^ j =
      MvPolynomial.monomial (Finsupp.single i j) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hx, ConformalSpace.specSMul_monomial_single, add_zero, one_smul]

private lemma coeff_idx2_evalAt_lam_mu (c₁ c₂ : ConformalProd R A) (a b c : A) (n m : ℕ) :
    (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
      (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (ConformalSpace.ofVal R (Fin 2) c))).coeff (idx2 n m) =
      c₁.coeffProd n a (c₂.coeffProd m b c) := by
  rw [c₂.evalAt_ofVal, c₂.coeffProd_apply]
  induction c₂ b c using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply, PolynomialModule.coeff_add,
      Finsupp.add_apply, map_add, hx, hy]
  | single k w =>
    rw [mu₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.ofVal_def, c₁.evalAt_single, zero_add,
      c₁.coeffProd_apply]
    by_cases hkm : k = m
    · subst hkm
      simp only [PolynomialModule.coeff_single, Finsupp.single_eq_same]
      induction c₁ a w using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply,
          PolynomialModule.coeff_add, Finsupp.add_apply, hx, hy]
      | single j z =>
        rw [lam₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.specSMul_monomial_single, one_smul,
          add_comm (Finsupp.single 1 k), ConformalSpace.coeff_single, PolynomialModule.coeff_single]
        change Finsupp.single (idx2 j k) z (idx2 n k) = Finsupp.single j z n
        by_cases hjn : j = n
        · subst hjn; simp
        · have hne : idx2 j k ≠ idx2 n k := fun h ↦ hjn (idx2_inj.mp h).1
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hjn)]
    · rw [PolynomialModule.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hkm), c₁.map_zero_right,
        PolynomialModule.coeff_zero, Finsupp.zero_apply]
      induction c₁ a w using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
      | single j z =>
        rw [lam₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.specSMul_monomial_single, one_smul,
          add_comm (Finsupp.single 1 k), ConformalSpace.coeff_single]
        change Finsupp.single (idx2 j k) z (idx2 n m) = 0
        have hne : idx2 j k ≠ idx2 n m := fun h ↦ hkm (idx2_inj.mp h).2
        exact Finsupp.single_eq_of_ne (Ne.symm hne)

private lemma coeff_idx2_evalAt_mu_lam (c₁ c₂ : ConformalProd R A) (a b c : A) (n m : ℕ) :
    (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
      (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) c))).coeff (idx2 n m) =
      c₂.coeffProd m b (c₁.coeffProd n a c) := by
  rw [c₁.evalAt_ofVal, c₁.coeffProd_apply]
  induction c₁ a c using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply, PolynomialModule.coeff_add,
      Finsupp.add_apply, map_add, hx, hy]
  | single j w =>
    rw [lam₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.ofVal_def, c₂.evalAt_single, zero_add,
      c₂.coeffProd_apply]
    by_cases hjn : j = n
    · subst hjn
      simp only [PolynomialModule.coeff_single, Finsupp.single_eq_same]
      induction c₂ b w using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply,
          PolynomialModule.coeff_add, Finsupp.add_apply, hx, hy]
      | single k z =>
        rw [mu₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.specSMul_monomial_single, one_smul,
          ConformalSpace.coeff_single, PolynomialModule.coeff_single]
        change Finsupp.single (idx2 j k) z (idx2 j m) = Finsupp.single k z m
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : idx2 j k ≠ idx2 j m := fun h ↦ hkm (idx2_inj.mp h).2
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hkm)]
    · rw [PolynomialModule.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hjn), c₂.map_zero_right,
        PolynomialModule.coeff_zero, Finsupp.zero_apply]
      induction c₂ b w using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
      | single k z =>
        rw [mu₂_def, evalPolyModuleAt_fin2_X, ConformalSpace.specSMul_monomial_single, one_smul,
          ConformalSpace.coeff_single]
        change Finsupp.single (idx2 j k) z (idx2 n m) = 0
        have hne : idx2 j k ≠ idx2 n m := fun h ↦ hjn (idx2_inj.mp h).1
        exact Finsupp.single_eq_of_ne (Ne.symm hne)

private lemma mvPoly_X0_mul_add_pow_coeff (j k n m : ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ j *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ k).coeff (idx2 n m) =
      if j ≤ n ∧ k = n + m - j then (Nat.choose k (n - j) : R) else 0 := by
  rw [add_pow, Finset.mul_sum, ← MvPolynomial.lcoeff_apply, map_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      MvPolynomial.lcoeff R (idx2 n m)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ j *
          ((MvPolynomial.X 0) ^ i * (MvPolynomial.X 1) ^ (k - i) *
            (Nat.choose k i : MvPolynomial (Fin 2) R))) =
        if i = n - j ∧ j ≤ n ∧ k = n + m - j then (Nat.choose k (n - j) : R) else 0 := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ j *
        ((MvPolynomial.X 0) ^ i * (MvPolynomial.X 1) ^ (k - i) *
          (Nat.choose k i : MvPolynomial (Fin 2) R)) =
        MvPolynomial.monomial (idx2 (j + i) (k - i)) (Nat.choose k i : R) := by
      have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ j * (MvPolynomial.X 0) ^ i =
          MvPolynomial.monomial (Finsupp.single 0 (j + i)) 1 := by
        rw [← pow_add, MvPolynomial.X_pow_eq_monomial]
      have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (k - i) =
          MvPolynomial.monomial (Finsupp.single 1 (k - i)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hc : (Nat.choose k i : MvPolynomial (Fin 2) R) =
          MvPolynomial.monomial 0 (Nat.choose k i : R) := by
        rw [← MvPolynomial.C_eq_natCast]; rfl
      rw [← mul_assoc, ← mul_assoc, h0, h1, hc, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, one_mul, add_zero]
      rfl
    rw [hmon, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases heq : idx2 (j + i) (k - i) = idx2 n m
    · rcases idx2_inj.mp heq with ⟨hji, hki⟩
      have hjn : j ≤ n := by omega
      have hin : i = n - j := by omega
      have hknm : k = n + m - j := by omega
      rw [heq]
      simp [hin, hjn, hknm]
    · have hcond : ¬(i = n - j ∧ j ≤ n ∧ k = n + m - j) := by
        rintro ⟨rfl, hjn, rfl⟩
        exact heq (idx2_inj.mpr ⟨by omega, by omega⟩)
      simp [heq, hcond]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjk : j ≤ n ∧ k = n + m - j
  · rcases hjk with ⟨hjn, rfl⟩
    have hmem : n - j ∈ Finset.range (n + m - j + 1) := Finset.mem_range.mpr (by omega)
    simp [hjn, hmem]
  · simp [hjk]

private lemma coeff_idx2_evalAt_left_sum (c₁ c₂ : ConformalProd R A) (a b c : A) (n m : ℕ) :
    (c₂.evalAt (lam₂ R + mu₂ R)
      (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) b))
      (ConformalSpace.ofVal R (Fin 2) c)).coeff (idx2 n m) =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose (n + m - j) (n - j) • c₂.coeffProd (n + m - j) (c₁.coeffProd j a b) c := by
  rw [c₁.evalAt_ofVal]
  suffices hq : ∀ q : PolynomialModule R[X] A,
      (c₂.evalAt (lam₂ R + mu₂ R) (evalPolyModuleAt (lam₂ R) q)
        (ConformalSpace.ofVal R (Fin 2) c)).coeff (idx2 n m) =
        ∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + m - j) (n - j) • c₂.coeffProd (n + m - j) (q.coeff j) c by
    simpa [ConformalProd.coeffProd_apply] using hq (c₁ a b)
  intro q
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, ConformalSpace.coeff_add, Finsupp.add_apply, hx, hy,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PolynomialModule.coeff_add, Finsupp.add_apply, map_add, LinearMap.add_apply, smul_add]
  | single j₀ w =>
    nth_rw 2 [lam₂_def]
    rw [evalPolyModuleAt_fin2_X, ConformalSpace.ofVal_def, c₂.evalAt_single, add_zero]
    have hrhs : (∑ j ∈ Finset.range (n + 1),
        Nat.choose (n + m - j) (n - j) •
          c₂.coeffProd (n + m - j) ((PolynomialModule.single R[X] j₀ w).coeff j) c) =
        if j₀ ≤ n then
          Nat.choose (n + m - j₀) (n - j₀) • (c₂ w c).coeff (n + m - j₀)
        else 0 := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          Nat.choose (n + m - j) (n - j) •
            c₂.coeffProd (n + m - j) ((PolynomialModule.single R[X] j₀ w).coeff j) c =
            if j = j₀ then Nat.choose (n + m - j₀) (n - j₀) • (c₂ w c).coeff (n + m - j₀)
            else 0 := by
        intro j _
        by_cases hjj : j = j₀
        · subst hjj; simp [ConformalProd.coeffProd_apply]
        · rw [PolynomialModule.coeff_single, Finsupp.single_eq_of_ne hjj]
          simp [hjj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hrhs]
    suffices hp : ∀ p : PolynomialModule R[X] A,
        (ConformalSpace.specSMul (MvPolynomial.monomial (Finsupp.single 0 j₀) 1)
          (evalPolyModuleAt (lam₂ R + mu₂ R) p)).coeff (idx2 n m) =
          if j₀ ≤ n then Nat.choose (n + m - j₀) (n - j₀) • p.coeff (n + m - j₀) else 0 from
      hp (c₂ w c)
    intro p
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, ConformalSpace.coeff_add, Finsupp.add_apply, hx, hy,
        PolynomialModule.coeff_add, Finsupp.add_apply]
      split_ifs <;> simp [smul_add]
    | single k₀ z =>
      rw [evalPolyModuleAt_single, lam₂_def, mu₂_def, ← Polynomial.C_add, ← Polynomial.C_pow,
        ConformalSpace.paramEnd_C, ← ConformalSpace.specSMul_mul, coeff_specSMul_ofVal]
      have hmon : (MvPolynomial.monomial (Finsupp.single 0 j₀) (1 : R) : MvPolynomial (Fin 2) R) =
          (MvPolynomial.X 0) ^ j₀ := MvPolynomial.X_pow_eq_monomial.symm
      rw [hmon, mvPoly_X0_mul_add_pow_coeff]
      by_cases hjn : j₀ ≤ n <;> by_cases hk : k₀ = n + m - j₀
      · subst hk
        simp [hjn, Nat.cast_smul_eq_nsmul]
      · simp [hjn, hk]
      · simp [hjn]
      · simp [hjn]

/-- Polynomial-coefficient characterization of `IsTransposedConformalLeibniz` over any commutative
ring `R`. -/
theorem isTransposedConformalLeibniz_iff_coeffProd {circ br : ConformalProd R A} :
    IsTransposedConformalLeibniz circ br ↔
      ∀ a b c : A, ∀ n m : ℕ,
        (2 : ℕ) • circ.coeffProd n a (br.coeffProd m b c) =
          ∑ j ∈ Finset.range (n + 1),
            Nat.choose (n + m - j) (n - j) • br.coeffProd (n + m - j) (circ.coeffProd j a b) c +
          br.coeffProd m b (circ.coeffProd n a c) := by
  rw [isTransposedConformalLeibniz_iff]
  refine ⟨fun h a b c n m ↦ ?_, fun h a b c ↦ ?_⟩
  · have hnm := congr_arg (fun u ↦ u.coeff (idx2 n m)) (h a b c)
    rw [ConformalSpace.coeff_nsmul, ConformalSpace.coeff_add, Finsupp.nsmul_apply,
      Finsupp.add_apply, coeff_idx2_evalAt_lam_mu, coeff_idx2_evalAt_left_sum,
      coeff_idx2_evalAt_mu_lam] at hnm
    exact hnm
  · ext d
    rw [idx2_decomp d, ConformalSpace.coeff_nsmul, ConformalSpace.coeff_add, Finsupp.nsmul_apply,
      Finsupp.add_apply, coeff_idx2_evalAt_lam_mu, coeff_idx2_evalAt_left_sum,
      coeff_idx2_evalAt_mu_lam]
    exact h a b c (d 0) (d 1)

private lemma nat_factorial_choose_rearrange {n m j : ℕ} (hj : j ≤ n) :
    n.factorial * m.factorial * Nat.choose (n + m - j) (n - j) =
      Nat.choose n j * (n + m - j).factorial * j.factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hj
  have hle : n - j ≤ n + m - j := by omega
  have hsub : n + m - j - (n - j) = m := by omega
  have h2 := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at h2
  calc
    n.factorial * m.factorial * Nat.choose (n + m - j) (n - j)
      = (Nat.choose n j * j.factorial * (n - j).factorial) * m.factorial *
          Nat.choose (n + m - j) (n - j) := by rw [← h1]
    _ = Nat.choose n j * (Nat.choose (n + m - j) (n - j) * (n - j).factorial * m.factorial) *
          j.factorial := by ring
    _ = Nat.choose n j * (n + m - j).factorial * j.factorial := by rw [h2]

private lemma divPowProd_eq_smul_coeffProd (c : ConformalProd R A) (n : ℕ) (a b : A) :
    c.divPowProd n a b = (n.factorial : R) • c.coeffProd n a b := by
  rw [ConformalProd.divPowProd_def, LinearMap.smul_apply, LinearMap.smul_apply]

private lemma factorial_mul_coeffProd_identity (circ br : ConformalProd R A)
    (a b c : A) (n m : ℕ) :
    ((n.factorial * m.factorial : ℕ) : R) •
        ((2 : ℕ) • circ.coeffProd n a (br.coeffProd m b c)) =
      (2 : ℕ) • circ.divPowProd n a (br.divPowProd m b c) ∧
    ((n.factorial * m.factorial : ℕ) : R) •
        (∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + m - j) (n - j) • br.coeffProd (n + m - j) (circ.coeffProd j a b) c +
          br.coeffProd m b (circ.coeffProd n a c)) =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose n j • br.divPowProd (n + m - j) (circ.divPowProd j a b) c +
        br.divPowProd m b (circ.divPowProd n a c) := by
  constructor
  · rw [smul_comm _ (2 : ℕ), Nat.cast_mul, mul_smul, divPowProd_eq_smul_coeffProd,
      divPowProd_eq_smul_coeffProd, (circ.coeffProd n a).map_smul]
  · rw [smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Nat.cast_smul_eq_nsmul R (Nat.choose (n + m - j) (n - j)), ← mul_smul,
        ← Nat.cast_mul, nat_factorial_choose_rearrange hjle, Nat.cast_mul, Nat.cast_mul,
        mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, divPowProd_eq_smul_coeffProd,
        divPowProd_eq_smul_coeffProd, LinearMap.map_smul₂]
    · rw [Nat.cast_mul, mul_comm (n.factorial : R), mul_smul, divPowProd_eq_smul_coeffProd,
        divPowProd_eq_smul_coeffProd, (br.coeffProd m b).map_smul]

/-- In any (noncommutative) transposed Poisson conformal algebra over an arbitrary commutative
ring `R`, the divided-power `n`-th products satisfy
`2 (a_{(n)} (b_{[m]} c)) = ∑_{j = 0}^n C(n, j) (a_{(j)} b)_{[n + m - j]} c + b_{[m]} (a_{(n)} c)`.
-/
theorem IsTransposedConformalLeibniz.divPowProd {circ br : ConformalProd R A}
    (h : IsTransposedConformalLeibniz circ br) (a b c : A) (n m : ℕ) :
    (2 : ℕ) • circ.divPowProd n a (br.divPowProd m b c) =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose n j • br.divPowProd (n + m - j) (circ.divPowProd j a b) c +
      br.divPowProd m b (circ.divPowProd n a c) := by
  rcases factorial_mul_coeffProd_identity circ br a b c n m with ⟨hL, hR⟩
  rw [← hL, ← hR, isTransposedConformalLeibniz_iff_coeffProd.mp h a b c n m]

end CommRingModes

section CharZeroFieldModes

variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [Module K[X] A]
  [IsScalarTower K K[X] A]

/-- Equivalence over characteristic-zero fields: `IsTransposedConformalLeibniz circ br` holds if
and only if the divided-power `n`-th product identity holds for all `a, b, c ∈ A` and `n, m ∈ ℕ`. -/
theorem isTransposedConformalLeibniz_iff_divPowProd {circ br : ConformalProd K A} :
    IsTransposedConformalLeibniz circ br ↔
      ∀ a b c : A, ∀ n m : ℕ,
        (2 : ℕ) • circ.divPowProd n a (br.divPowProd m b c) =
          ∑ j ∈ Finset.range (n + 1),
            Nat.choose n j • br.divPowProd (n + m - j) (circ.divPowProd j a b) c +
          br.divPowProd m b (circ.divPowProd n a c) := by
  refine ⟨fun h ↦ h.divPowProd, fun hd ↦ isTransposedConformalLeibniz_iff_coeffProd.mpr ?_⟩
  intro a b c n m
  rcases factorial_mul_coeffProd_identity circ br a b c n m with ⟨hL, hR⟩
  have hne : ((n.factorial * m.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero m))
  have heq : ((n.factorial * m.factorial : ℕ) : K) •
      ((2 : ℕ) • circ.coeffProd n a (br.coeffProd m b c)) =
      ((n.factorial * m.factorial : ℕ) : K) •
        (∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + m - j) (n - j) • br.coeffProd (n + m - j) (circ.coeffProd j a b) c +
          br.coeffProd m b (circ.coeffProd n a c)) := by
    rw [hL, hR, hd a b c n m]
  calc
    (2 : ℕ) • circ.coeffProd n a (br.coeffProd m b c)
      = (((n.factorial * m.factorial : ℕ) : K))⁻¹ •
          (((n.factorial * m.factorial : ℕ) : K) •
            ((2 : ℕ) • circ.coeffProd n a (br.coeffProd m b c))) :=
        (inv_smul_smul₀ hne _).symm
    _ = (((n.factorial * m.factorial : ℕ) : K))⁻¹ •
          (((n.factorial * m.factorial : ℕ) : K) •
            (∑ j ∈ Finset.range (n + 1),
              Nat.choose (n + m - j) (n - j) • br.coeffProd (n + m - j) (circ.coeffProd j a b) c +
              br.coeffProd m b (circ.coeffProd n a c))) := by rw [heq]
    _ = _ := inv_smul_smul₀ hne _

end CharZeroFieldModes

end ModeFormula

end Papers.arxiv_2603_14735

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
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Compatible Noncommutative TPCA Equations on `Vir` and `W(a, b)`

This module introduces compatible (noncommutative) transposed Poisson conformal algebra structures
over a fixed Lie conformal algebra `(A, br)`, classifies all such structures on the Virasoro Lie
conformal algebra `Vir`, derives the `30`-equation polynomial system characterizing `W(a, b)`
compatibility, and reduces it to the `a = 2` polynomial ansatz.

## Main declarations

- `IsCompatibleNoncommTPCA`, `IsCompatibleTPCA`,
  `IsCompatibleTPCA.isCompatibleNoncommTPCA`: compatible (noncommutative) TPCA structures over a
  given Lie conformal algebra.
- `eq_C_C_of_virasoro_assoc_eq`, `isCompatibleTPCA_virasoroBracket_mkRank1_const`,
  `isCompatibleNoncommTPCA_virasoroBracket_iff`, `isCompatibleTPCA_virasoroBracket_iff`,
  `isCompatibleTPCA_virasoroBracket_iff_noncomm`: complete classification on `Vir`.
- `IsWabCoeffEqs`, `isCompatibleNoncommTPCA_wabBracket_mkRank2_iff`: the `30`-equation polynomial
  system for rank-`2` conformal products on `W(a, b)` and its equivalence with
  `IsCompatibleNoncommTPCA`.
- `IsWabCoeffEqs.case_a_ne_two`, `IsWabCoeffEqs.mkRank2_eq_zero_of_ne_two`,
  `IsWabCoeffEqs.case_a_eq_two`: dichotomy between `a ≠ 2` (vanishing) and `a = 2`
  (`∂`-independent reduced ansatz).

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 5, lines 1008–1264):
  - Definition 5.1 (lines 1008–1010): `IsCompatibleNoncommTPCA`, `IsCompatibleTPCA`.
  - Proposition 5.2 & Equation `(5.1)`: `eq_C_C_of_virasoro_assoc_eq`,
    `isCompatibleNoncommTPCA_virasoroBracket_iff`, `isCompatibleTPCA_virasoroBracket_iff`.
  - Equations `(5.4)`–`(5.33)` (`\label{yyy8}`–`\label{yyy37}`): `IsWabCoeffEqs`,
    `isCompatibleNoncommTPCA_wabBracket_mkRank2_iff`.
  - Lemma 5.3 (`\label{lems1}`, Cases `(A1)` and `(A2)`): `IsWabCoeffEqs.case_a_ne_two`,
    `IsWabCoeffEqs.mkRank2_eq_zero_of_ne_two`, `IsWabCoeffEqs.case_a_eq_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra

/-! ### 1. Compatible (Noncommutative) TPCA Structures -/

section CompatibleDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- A *compatible noncommutative TPCA structure* over a Lie conformal algebra `(A, br)` is a
conformal `λ`-product `circ` such that `(A, circ, br)` forms a noncommutative TPCA. -/
def IsCompatibleNoncommTPCA (br circ : ConformalProd R A) : Prop :=
  IsNoncommTPCA circ br

theorem isCompatibleNoncommTPCA_def (br circ : ConformalProd R A) :
    IsCompatibleNoncommTPCA br circ = IsNoncommTPCA circ br := by rfl

@[simp, grind =]
theorem isCompatibleNoncommTPCA_iff {br circ : ConformalProd R A} :
    IsCompatibleNoncommTPCA br circ ↔ IsNoncommTPCA circ br := Iff.rfl

/-- A *compatible TPCA structure* over a Lie conformal algebra `(A, br)` is a conformal `λ`-product
`circ` such that `(A, circ, br)` forms a commutative TPCA. -/
def IsCompatibleTPCA (br circ : ConformalProd R A) : Prop :=
  IsTPCA circ br

theorem isCompatibleTPCA_def (br circ : ConformalProd R A) :
    IsCompatibleTPCA br circ = IsTPCA circ br := by rfl

@[simp, grind =]
theorem isCompatibleTPCA_iff {br circ : ConformalProd R A} :
    IsCompatibleTPCA br circ ↔ IsTPCA circ br := Iff.rfl

/-- Every compatible TPCA structure is a compatible noncommutative TPCA structure. -/
theorem IsCompatibleTPCA.isCompatibleNoncommTPCA {br circ : ConformalProd R A}
    (h : IsCompatibleTPCA br circ) : IsCompatibleNoncommTPCA br circ :=
  h.isNoncommTPCA

end CompatibleDefs

/-! ### 2. Bivariate Polynomial Specializations and Functional Equations -/

section PolyFunctionalEquations

variable {R : Type*} [CommRing R]

private lemma poly1_ringHom_ext {S : Type*} [CommRing S] {f g : R[X] →+* S}
    (hR : ∀ r : R, f (C r) = g (C r)) (hX : f X = g X) (p : R[X]) : f p = g p := by
  refine RingHom.congr_fun ?_ p
  apply Polynomial.ringHom_ext'
  · ext r; exact hR r
  · exact hX

private lemma poly2_ringHom_ext {S : Type*} [CommRing S] {f g : R[X][X] →+* S}
    (hR : ∀ r : R, f (C (C r)) = g (C (C r))) (hCX : f (C X) = g (C X))
    (hX : f X = g X) (P : R[X][X]) : f P = g P := by
  refine RingHom.congr_fun ?_ P
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext r; exact hR r
    · exact hCX
  · exact hX

/-- Evaluation of a `∂`-independent polynomial `p.map C ∈ R[∂][λ]` under `polyEval2 D P`. -/
theorem polyEval2_map_C {σ : Type*} (D P : (MvPolynomial σ R)[X]) (p : R[X]) :
    polyEval2 D P (p.map Polynomial.C) =
      p.eval₂ (Polynomial.C.comp MvPolynomial.C) (P.eval₂ Polynomial.C D) :=
  poly1_ringHom_ext (f := (polyEval2 D P).comp (Polynomial.mapRingHom Polynomial.C))
    (g := Polynomial.eval₂RingHom (Polynomial.C.comp MvPolynomial.C) (P.eval₂ Polynomial.C D))
    (fun _ ↦ by simp) (by simp) p

private def specFin2 {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S) :
    (MvPolynomial (Fin 2) R)[X] →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom φ ![Λ₀, M₀]) D₀

private def bivarSubst {S : Type*} [CommRing S] (φ : R →+* S) (U V : S) : R[X][X] →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ U) V

private lemma specFin2_X {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S) :
    specFin2 φ D₀ Λ₀ M₀ Polynomial.X = D₀ := by simp [specFin2]
private lemma specFin2_lam₂ {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S) :
    specFin2 φ D₀ Λ₀ M₀ (lam₂ R) = Λ₀ := by simp [specFin2, lam₂_def]
private lemma specFin2_mu₂ {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S) :
    specFin2 φ D₀ Λ₀ M₀ (mu₂ R) = M₀ := by simp [specFin2, mu₂_def]
private lemma specFin2_C_C {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S) (r : R) :
    specFin2 φ D₀ Λ₀ M₀ (C (MvPolynomial.C r)) = φ r := by simp [specFin2]

private lemma specFin2_polyEval2 {S : Type*} [CommRing S] (φ : R →+* S) (D₀ Λ₀ M₀ : S)
    (D P : (MvPolynomial (Fin 2) R)[X]) (f : R[X][X]) :
    specFin2 φ D₀ Λ₀ M₀ (polyEval2 D P f) =
      bivarSubst φ (specFin2 φ D₀ Λ₀ M₀ D)
        (specFin2 φ D₀ Λ₀ M₀ (P.eval₂ Polynomial.C D)) f :=
  poly2_ringHom_ext (f := (specFin2 φ D₀ Λ₀ M₀).comp (polyEval2 D P))
    (fun _ ↦ by simp [bivarSubst, specFin2_C_C]) (by simp [bivarSubst]) (by simp [bivarSubst]) f

private lemma bivarSubst_id (f : R[X][X]) :
    bivarSubst (Polynomial.C.comp Polynomial.C) (C (X : R[X])) X f = f :=
  poly2_ringHom_ext (g := RingHom.id R[X][X])
    (fun _ ↦ by simp [bivarSubst]) (by simp [bivarSubst]) (by simp [bivarSubst]) f

private lemma bivarSubst_map_C {S : Type*} [CommRing S] (φ : R →+* S) (U V : S) (p : R[X]) :
    bivarSubst φ U V (p.map Polynomial.C) = p.eval₂ φ V :=
  poly1_ringHom_ext (f := (bivarSubst φ U V).comp (Polynomial.mapRingHom Polynomial.C))
    (g := Polynomial.eval₂RingHom φ V) (fun _ ↦ by simp [bivarSubst]) (by simp [bivarSubst]) p

private lemma eval₂_CC_X_eq_map_C (p : R[X]) :
    p.eval₂ (Polynomial.C.comp Polynomial.C) (X : R[X][X]) = p.map Polynomial.C :=
  poly1_ringHom_ext (f := Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) X)
    (g := Polynomial.mapRingHom C) (fun _ ↦ by simp) (by simp) p

private def diagNeg (f : R[X][X]) : R[X] :=
  bivarSubst Polynomial.C (-X) X f

private lemma bivarSubst_lift_R_X (u v : R[X]) (f : R[X][X]) :
    bivarSubst (Polynomial.C.comp Polynomial.C) (u.map C) (v.map C) f =
      (bivarSubst Polynomial.C u v f).map Polynomial.C :=
  poly2_ringHom_ext (g := (Polynomial.mapRingHom Polynomial.C).comp (bivarSubst Polynomial.C u v))
    (fun _ ↦ by simp [bivarSubst]) (by simp [bivarSubst]) (by simp [bivarSubst]) f

private lemma bivarSubst_neg_X_X (f : R[X][X]) :
    bivarSubst (Polynomial.C.comp Polynomial.C) (-X) X f = (diagNeg f).map Polynomial.C := by
  simpa [diagNeg] using bivarSubst_lift_R_X (-X) X f

variable (R) in
private def swapPoly : R[X][X] →+* R[X][X] :=
  bivarSubst (Polynomial.C.comp Polynomial.C) X (C X)

private lemma swapPoly_involutive (f : R[X][X]) : swapPoly R (swapPoly R f) = f :=
  poly2_ringHom_ext (f := (swapPoly R).comp (swapPoly R)) (g := RingHom.id R[X][X])
    (fun _ ↦ by simp [swapPoly, bivarSubst]) (by simp [swapPoly, bivarSubst])
    (by simp [swapPoly, bivarSubst]) f

private lemma swapPoly_C_X : swapPoly R (C (X : R[X])) = (X : R[X][X]) := by
  simp [swapPoly, bivarSubst]

private lemma swapPoly_map_C (p : R[X]) : swapPoly R (p.map Polynomial.C) = C p := by
  rw [swapPoly, bivarSubst_map_C]
  exact poly1_ringHom_ext (f := Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (C X))
    (g := Polynomial.C) (fun _ ↦ by simp) (by simp) p

/-- Over an integral domain `R`, any polynomial `f(∂, λ) ∈ R[∂, λ]` satisfying
`f(∂ + λ, μ) f(∂, λ) = f(-λ - μ, λ) f(∂, λ + μ)` in `R[λ, μ][∂]` is a constant `C (C c)`. -/
theorem eq_C_C_of_virasoro_assoc_eq [IsDomain R] {f : R[X][X]}
    (hf : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) f * polyEval2 Polynomial.X (lam₂ R) f =
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) f * polyEval2 Polynomial.X (lam₂ R + mu₂ R) f) :
    ∃ c : R, f = C (C c) := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · have hmu0 := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X 0) hf
    simp only [map_mul, map_add, map_neg, map_sub, specFin2_polyEval2, specFin2_X, specFin2_lam₂,
      specFin2_mu₂, eval₂_C_lam₂, eval₂_C_mu₂, Polynomial.eval₂_add, add_zero, sub_zero,
      bivarSubst_id, bivarSubst_neg_X_X] at hmu0
    have hlam0 := congr_arg (bivarSubst Polynomial.C X 0) (mul_right_cancel₀ hf0 hmu0)
    have hlhs0 : bivarSubst Polynomial.C X 0
        (bivarSubst (Polynomial.C.comp Polynomial.C) (C X + X) 0 f) =
        bivarSubst Polynomial.C X 0 f :=
      poly2_ringHom_ext (f := (bivarSubst Polynomial.C X 0).comp
        (bivarSubst (Polynomial.C.comp Polynomial.C) (C X + X) 0))
        (fun _ ↦ by simp [bivarSubst]) (by simp [bivarSubst]) (by simp [bivarSubst]) f
    have hev0 : ∀ q : R[X], q.eval₂ Polynomial.C (0 : R[X]) = C (q.eval 0) := fun q ↦
      poly1_ringHom_ext (f := Polynomial.eval₂RingHom Polynomial.C 0)
        (g := Polynomial.C.comp (Polynomial.evalRingHom 0)) (fun _ ↦ by simp) (by simp) q
    rw [hlhs0, bivarSubst_map_C, hev0] at hlam0
    let c : R := (diagNeg f).eval 0
    have hf_at_zero : bivarSubst (Polynomial.C.comp Polynomial.C) (C X) 0 f = C (C c) := by
      have hcomp : bivarSubst (Polynomial.C.comp Polynomial.C) (C X) 0 f =
          C (bivarSubst Polynomial.C X 0 f) :=
        poly2_ringHom_ext (g := Polynomial.C.comp (bivarSubst Polynomial.C X 0))
          (fun _ ↦ by simp [bivarSubst]) (by simp [bivarSubst]) (by simp [bivarSubst]) f
      rw [hcomp, hlam0]
    let ψ : R[X][X] →+* R[X][X] := bivarSubst (Polynomial.C.comp Polynomial.C) (C X + X) (-X)
    have hψ_inv : ψ (ψ f) = f :=
      poly2_ringHom_ext (f := ψ.comp ψ) (g := RingHom.id R[X][X])
        (fun _ ↦ by simp [ψ, bivarSubst]) (by simp [ψ, bivarSubst]) (by simp [ψ, bivarSubst]) f
    have hanti := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X (-X)) hf
    simp only [map_mul, map_add, map_neg, map_sub, specFin2_polyEval2, specFin2_X, specFin2_lam₂,
      specFin2_mu₂, eval₂_C_lam₂, eval₂_C_mu₂, Polynomial.eval₂_add, sub_neg_eq_add,
      neg_add_cancel, add_neg_cancel, bivarSubst_id, hf_at_zero] at hanti
    have h0X : bivarSubst (Polynomial.C.comp Polynomial.C) 0 X f =
        (bivarSubst Polynomial.C 0 X f).map C := by simpa using bivarSubst_lift_R_X 0 X f
    change ψ f * f = bivarSubst (Polynomial.C.comp Polynomial.C) 0 X f * C (C c) at hanti
    rw [h0X, ← Polynomial.map_C, ← Polynomial.map_mul] at hanti
    have hsw_anti := congr_arg (swapPoly R) hanti
    rw [map_mul, swapPoly_map_C] at hsw_anti
    have hψf_ne : swapPoly R (ψ f) ≠ 0 := fun h0 ↦ hf0 (by
      rw [← hψ_inv, ← swapPoly_involutive (ψ f), h0, map_zero, map_zero])
    have hsf_ne : swapPoly R f ≠ 0 := fun h0 ↦ hf0 (by rw [← swapPoly_involutive f, h0, map_zero])
    have hdeg := congr_arg Polynomial.natDegree hsw_anti
    rw [Polynomial.natDegree_mul hψf_ne hsf_ne, Polynomial.natDegree_C] at hdeg
    have hsf_deg : (swapPoly R f).natDegree = 0 := by omega
    let p : R[X] := (swapPoly R f).coeff 0
    have hfp : f = p.map C := by
      calc f = swapPoly R (swapPoly R f) := (swapPoly_involutive f).symm
        _ = swapPoly R (C p) := by rw [← Polynomial.eq_C_of_natDegree_eq_zero hsf_deg]
        _ = p.map C := by rw [← swapPoly_map_C, swapPoly_involutive]
    have hp_ne : p ≠ 0 := fun hp0 ↦ hf0 (by simp [hfp, hp0])
    have hp_eq := congr_arg (specFin2 Polynomial.C 0 X 0) hf
    rw [hfp] at hp_eq
    simp only [map_mul, map_add, specFin2_polyEval2, bivarSubst_map_C, eval₂_C_mu₂, eval₂_C_lam₂,
      Polynomial.eval₂_add, specFin2_mu₂, specFin2_lam₂, add_zero, Polynomial.eval₂_C_X,
      hev0] at hp_eq
    let c₀ : R := p.eval 0
    have hpc : p = C c₀ := (mul_right_cancel₀ hp_ne hp_eq).symm
    exact ⟨c₀, by rw [hfp, hpc, Polynomial.map_C]⟩

private lemma eq_map_C_of_linear_partial [IsDomain R] (u v : R[X]) (c₁ : R) (g : R[X][X])
    (p : R[X])
    (h : (C (X : R[X]) + u.map C) * g = (C (C c₁) * C (X : R[X]) + v.map C) * p.map C) :
    g = (C c₁ * p).map C ∧ (u * C c₁ - v) * p = 0 := by
  have hsw := congr_arg (swapPoly R) h
  rw [← Polynomial.map_C (f := Polynomial.C) (a := c₁)] at hsw
  simp only [map_mul, map_add, swapPoly_C_X, swapPoly_map_C] at hsw
  let G : R[X][X] := swapPoly R g
  have hrhs : (C (C c₁) * X + C v) * C p = C (C c₁ * p) * X + C (v * p) := by
    rw [add_mul, mul_right_comm, ← Polynomial.C_mul, ← Polynomial.C_mul]
  change (X + C u) * G = (C (C c₁) * X + C v) * C p at hsw; rw [hrhs] at hsw
  have hdegG : G.natDegree = 0 := by
    by_cases hG : G = 0
    · simp [hG]
    · have hXCu_c1 : (X + C u : R[X][X]).coeff 1 ≠ 0 := by simp [one_ne_zero]
      have hXCu_deg : (X + C u : R[X][X]).natDegree = 1 :=
        le_antisymm ((Polynomial.natDegree_add_le _ _).trans (by simp))
          (Polynomial.le_natDegree_of_ne_zero hXCu_c1)
      have hm := Polynomial.natDegree_mul
        (fun (h0 : X + C u = 0) ↦ hXCu_c1 (by rw [h0, Polynomial.coeff_zero])) hG
      have hle := Polynomial.natDegree_linear_le (a := C c₁ * p) (b := v * p)
      rw [hXCu_deg, hsw] at hm; omega
  have hGC : G = C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegG
  have hsub' : C (G.coeff 0) * X + C (u * G.coeff 0) = C (C c₁ * p) * X + C (v * p) := by
    have hsub : (X + C u) * C (G.coeff 0) = C (C c₁ * p) * X + C (v * p) := by rwa [← hGC]
    simpa only [add_mul, mul_comm (X : R[X][X]) (C _), ← Polynomial.C_mul] using hsub
  have hq1 : G.coeff 0 = C c₁ * p := by simpa using congr_arg (fun P : R[X][X] ↦ P.coeff 1) hsub'
  have hq0 : u * G.coeff 0 = v * p := by simpa using congr_arg (fun P : R[X][X] ↦ P.coeff 0) hsub'
  exact ⟨(swapPoly_involutive g).symm.trans (by
      change swapPoly R G = _; rw [hGC, hq1, ← swapPoly_map_C, swapPoly_involutive]),
    by rw [sub_mul, mul_assoc, ← hq1, hq0, sub_self]⟩

end PolyFunctionalEquations

/-! ### 3. Compatible TPCA Structures on the Virasoro Conformal Algebra -/

section VirasoroClassification

private lemma two_nsmul_paramEnd {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Module R[X] A] [IsScalarTower R R[X] A] (Q : (MvPolynomial σ R)[X])
    (u : ConformalSpace R σ A) :
    (2 : ℕ) • ConformalSpace.paramEnd Q u = ConformalSpace.paramEnd (2 * Q) u := by
  rw [two_smul, two_mul, map_add, LinearMap.add_apply]

/-- Over any commutative ring `R`, `L ∘_λ L = c L` (`mkRank1 (C (C c))`) defines a compatible
commutative TPCA structure on the Virasoro Lie conformal algebra `(R[X], virasoroBracket R)`. -/
theorem isCompatibleTPCA_virasoroBracket_mkRank1_const {R : Type*} [CommRing R] (c : R) :
    IsCompatibleTPCA (virasoroBracket R) (mkRank1 (C (C c))) := by
  rw [isCompatibleTPCA_iff, isTPCA_iff, ConformalProd.isCommAssociative_iff]
  refine ⟨⟨isCommutative_of_span span_singleton_one ?_,
      isAssociative_of_span span_singleton_one ?_⟩,
    isLieConformal_virasoroBracket, isTransposedConformalLeibniz_of_span span_singleton_one ?_⟩
  · rintro x rfl y rfl
    rw [ConformalProd.op_def, mkRank1_one_one, PolynomialModule.comp_smul,
      PolynomialModule.comp_single, pow_zero, one_smul, Polynomial.C_comp]
  · rintro x rfl y rfl z rfl
    simp only [mkRank1_evalAt_one, ConformalProd.evalAt_paramEnd_right,
      ConformalProd.evalAt_paramEnd_left, polyEval2_C_C, Polynomial.eval₂_C]
  · rintro x rfl y rfl z rfl
    simp only [virasoroBracket_def, mkRank1_evalAt_one, ConformalProd.evalAt_paramEnd_right,
      ConformalProd.evalAt_paramEnd_left, eval₂_C_polyEval2, two_nsmul_paramEnd,
      ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add]
    rw [paramEnd_ofVal_one_inj]
    simp only [polyEval2_C_C, map_add, map_mul, map_ofNat, polyEval2_C_X, polyEval2_outer_X,
      eval₂_C_lam₂, eval₂_C_mu₂, Polynomial.eval₂_add]
    ring

/-- Over an integral domain `R`, a conformal `λ`-product `circ` on `Vir = R[∂] L` is a compatible
noncommutative TPCA structure over `virasoroBracket R` if and only if `circ = mkRank1 (C (C c))`
(`L ∘_λ L = c L`) for some `c ∈ R`. -/
theorem isCompatibleNoncommTPCA_virasoroBracket_iff {R : Type*} [CommRing R] [IsDomain R]
    {circ : ConformalProd R R[X]} :
    IsCompatibleNoncommTPCA (virasoroBracket R) circ ↔ ∃ c : R, circ = mkRank1 (C (C c)) := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸
    (isCompatibleTPCA_virasoroBracket_mkRank1_const c).isCompatibleNoncommTPCA⟩
  rcases isNoncommTPCA_iff.mp (isCompatibleNoncommTPCA_iff.mp h) with ⟨hassoc, _, _⟩
  let f : R[X][X] := PolynomialModule.equivPolynomialSelf (circ 1 1)
  have hcf : circ = mkRank1 f := eq_mkRank1 circ
  have h111 := ConformalProd.isAssociative_iff.mp hassoc 1 1 1
  rw [hcf] at h111
  simp only [mkRank1_evalAt_one, ConformalProd.evalAt_paramEnd_right,
    ConformalProd.evalAt_paramEnd_left, eval₂_C_polyEval2, ← mul_apply_eq_comp, ← map_mul] at h111
  have hneg : -(lam₂ R + mu₂ R) = -lam₂ R - mu₂ R := by ring
  rw [hneg, paramEnd_ofVal_one_inj] at h111
  rcases eq_C_C_of_virasoro_assoc_eq h111 with ⟨c, hfc⟩
  exact ⟨c, hcf.trans (hfc ▸ rfl)⟩

/-- Over an integral domain `R`, a conformal `λ`-product `circ` on `Vir = R[∂] L` is a compatible
TPCA structure over `virasoroBracket R` if and only if `circ = mkRank1 (C (C c))` (`L ∘_λ L = c L`)
for some `c ∈ R`. -/
theorem isCompatibleTPCA_virasoroBracket_iff {R : Type*} [CommRing R] [IsDomain R]
    {circ : ConformalProd R R[X]} :
    IsCompatibleTPCA (virasoroBracket R) circ ↔ ∃ c : R, circ = mkRank1 (C (C c)) :=
  ⟨fun h ↦ isCompatibleNoncommTPCA_virasoroBracket_iff.mp h.isCompatibleNoncommTPCA,
    fun ⟨c, hc⟩ ↦ hc ▸ isCompatibleTPCA_virasoroBracket_mkRank1_const c⟩

/-- Every compatible noncommutative TPCA structure on `Vir` over an integral domain is
automatically commutative. -/
theorem isCompatibleTPCA_virasoroBracket_iff_noncomm {R : Type*} [CommRing R] [IsDomain R]
    {circ : ConformalProd R R[X]} :
    IsCompatibleTPCA (virasoroBracket R) circ ↔
      IsCompatibleNoncommTPCA (virasoroBracket R) circ := by
  rw [isCompatibleTPCA_virasoroBracket_iff, isCompatibleNoncommTPCA_virasoroBracket_iff]

end VirasoroClassification

/-! ### 4. The `30`-Equation `W(a, b)` Polynomial System -/

/-- The `30` polynomial equations in `(MvPolynomial (Fin 2) R)[X]` characterizing when the rank-`2`
tuple `(f₁, f₂, g₁, g₂, h₁, h₂, q₁, q₂)` defines a compatible noncommutative TPCA structure on
`W(a, b)`. -/
structure IsWabCoeffEqs {R : Type*} [CommRing R] (a b : R) (C₀ : Rank2Coeffs R) : Prop where
  /-- `L`-coeff of `L ∘_λ (L ∘_μ L) = (L ∘_λ L) ∘_{λ + μ} L`. -/
  yyy8 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₁
  /-- `M`-coeff of `L ∘_λ (L ∘_μ L) = (L ∘_λ L) ∘_{λ + μ} L`. -/
  yyy9 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₂
  /-- `L`-coeff of `L ∘_λ (L ∘_μ M) = (L ∘_λ L) ∘_{λ + μ} M`. -/
  yyy10 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₁
  /-- `M`-coeff of `L ∘_λ (L ∘_μ M) = (L ∘_λ L) ∘_{λ + μ} M`. -/
  yyy11 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₂
  /-- `L`-coeff of `L ∘_λ (M ∘_μ L) = (L ∘_λ M) ∘_{λ + μ} L`. -/
  yyy12 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₁
  /-- `M`-coeff of `L ∘_λ (M ∘_μ L) = (L ∘_λ M) ∘_{λ + μ} L`. -/
  yyy13 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₂
  /-- `L`-coeff of `L ∘_λ (M ∘_μ M) = (L ∘_λ M) ∘_{λ + μ} M`. -/
  yyy14 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₁
  /-- `M`-coeff of `L ∘_λ (M ∘_μ M) = (L ∘_λ M) ∘_{λ + μ} M`. -/
  yyy15 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R) C₀.f₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₂
  /-- `L`-coeff of `M ∘_λ (L ∘_μ L) = (M ∘_λ L) ∘_{λ + μ} L`. -/
  yyy16 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₁
  /-- `M`-coeff of `M ∘_λ (L ∘_μ L) = (M ∘_λ L) ∘_{λ + μ} L`. -/
  yyy17 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.f₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₂
  /-- `L`-coeff of `M ∘_λ (L ∘_μ M) = (M ∘_λ L) ∘_{λ + μ} M`. -/
  yyy18 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₁
  /-- `M`-coeff of `M ∘_λ (L ∘_μ M) = (M ∘_λ L) ∘_{λ + μ} M`. -/
  yyy19 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.g₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₂
  /-- `L`-coeff of `M ∘_λ (M ∘_μ L) = (M ∘_λ M) ∘_{λ + μ} L`. -/
  yyy20 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₁
  /-- `M`-coeff of `M ∘_λ (M ∘_μ L) = (M ∘_λ M) ∘_{λ + μ} L`. -/
  yyy21 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.h₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.f₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.h₂
  /-- `L`-coeff of `M ∘_λ (M ∘_μ M) = (M ∘_λ M) ∘_{λ + μ} M`. -/
  yyy22 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₁ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₁ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₁
  /-- `M`-coeff of `M ∘_λ (M ∘_μ M) = (M ∘_λ M) ∘_{λ + μ} M`. -/
  yyy23 : polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R) C₀.h₂ +
      polyEval2 (Polynomial.X + lam₂ R) (mu₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.g₂ +
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₂ * polyEval2 Polynomial.X (lam₂ R + mu₂ R) C₀.q₂
  /-- `L`-coeff of transposed Leibniz on `(L, L, L)`. -/
  yyy24 : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) C₀.f₁ =
    (Polynomial.X + 2 * lam₂ R + 2 * mu₂ R) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ +
      (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.f₁
  /-- `M`-coeff of transposed Leibniz on `(L, L, L)`. -/
  yyy25 : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) C₀.f₂ =
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) -
        C (MvPolynomial.C b)) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₂ +
      (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.f₂
  /-- `L`-coeff of transposed Leibniz on `(L, L, M)`. -/
  yyy26 : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.g₁
  /-- `M`-coeff of transposed Leibniz on `(L, L, M)`. -/
  yyy27 : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    (Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) + C (MvPolynomial.C b)) *
        polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.f₁ +
      (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.g₂
  /-- `L`-coeff of transposed Leibniz on `(L, M, L)`. -/
  yyy28 : 2 * ((C (MvPolynomial.C a) - 1) * (Polynomial.X + lam₂ R) +
      C (MvPolynomial.C a) * mu₂ R - C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.g₁ =
    (Polynomial.X + 2 * lam₂ R + 2 * mu₂ R) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁
  /-- `M`-coeff of transposed Leibniz on `(L, M, L)`. -/
  yyy29 : 2 * ((C (MvPolynomial.C a) - 1) * (Polynomial.X + lam₂ R) +
      C (MvPolynomial.C a) * mu₂ R - C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.g₂ =
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) -
        C (MvPolynomial.C b)) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₂ +
      ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * mu₂ R -
        C (MvPolynomial.C b)) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.f₁
  /-- `M`-coeff of transposed Leibniz on `(L, M, M)`. -/
  yyy30 : (Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) + C (MvPolynomial.C b)) *
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.g₁ +
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * mu₂ R -
      C (MvPolynomial.C b)) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.g₁ = 0
  /-- `L`-coeff of transposed Leibniz on `(M, L, L)`. -/
  yyy31 : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) C₀.h₁ =
    (Polynomial.X + 2 * lam₂ R + 2 * mu₂ R) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ +
      (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.h₁
  /-- `M`-coeff of transposed Leibniz on `(M, L, L)`. -/
  yyy32 : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) C₀.h₂ =
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) -
        C (MvPolynomial.C b)) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₂ +
      (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.h₂
  /-- `L`-coeff of transposed Leibniz on `(M, L, M)`. -/
  yyy33 : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.q₁
  /-- `M`-coeff of transposed Leibniz on `(M, L, M)`. -/
  yyy34 : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    (Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) + C (MvPolynomial.C b)) *
        polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.h₁ +
      (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.q₂
  /-- `L`-coeff of transposed Leibniz on `(M, M, L)`. -/
  yyy35 : 2 * ((C (MvPolynomial.C a) - 1) * (Polynomial.X + lam₂ R) +
      C (MvPolynomial.C a) * mu₂ R - C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.q₁ =
    (Polynomial.X + 2 * lam₂ R + 2 * mu₂ R) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁
  /-- `M`-coeff of transposed Leibniz on `(M, M, L)`. -/
  yyy36 : 2 * ((C (MvPolynomial.C a) - 1) * (Polynomial.X + lam₂ R) +
      C (MvPolynomial.C a) * mu₂ R - C (MvPolynomial.C b)) *
      polyEval2 Polynomial.X (lam₂ R) C₀.q₂ =
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) -
        C (MvPolynomial.C b)) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₂ +
      ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * mu₂ R -
        C (MvPolynomial.C b)) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.h₁
  /-- `M`-coeff of transposed Leibniz on `(M, M, M)`. -/
  yyy37 : (Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) + C (MvPolynomial.C b)) *
      polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) C₀.q₁ +
    ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * mu₂ R -
      C (MvPolynomial.C b)) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) C₀.q₁ = 0

section WabEquivalence

variable {R : Type*} [CommRing R]

private lemma conformalSpace_prod_decomp {σ : Type*} (U : ConformalSpace R σ (R[X] × R[X])) :
    ConformalSpace.mapLinear (LinearMap.inl R[X] R[X] R[X])
        (ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X]) U) +
      ConformalSpace.mapLinear (LinearMap.inr R[X] R[X] R[X])
        (ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X]) U) = U := by
  induction U using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; nth_rw 3 [← hx]; nth_rw 3 [← hy]; abel
  | single m a => rcases a with ⟨p, q⟩; simp [← ConformalSpace.single_add]

private lemma conformalSpace_prod_eq_iff {σ : Type*} {U V : ConformalSpace R σ (R[X] × R[X])} :
    U = V ↔
      ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X]) U =
        ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X]) V ∧
      ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X]) U =
        ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X]) V :=
  ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h₁, h₂⟩ ↦ by
    rw [← conformalSpace_prod_decomp U, ← conformalSpace_prod_decomp V, h₁, h₂]⟩

private lemma mapLinear_fst_genL : ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X])
    (ConformalSpace.ofVal R (Fin 2) (genL R)) = ConformalSpace.ofVal R (Fin 2) 1 := by
  simp [genL_def]
private lemma mapLinear_fst_genM : ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X])
    (ConformalSpace.ofVal R (Fin 2) (genM R)) = 0 := by simp [genM_def]
private lemma mapLinear_snd_genL : ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X])
    (ConformalSpace.ofVal R (Fin 2) (genL R)) = 0 := by simp [genL_def]
private lemma mapLinear_snd_genM : ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X])
    (ConformalSpace.ofVal R (Fin 2) (genM R)) = ConformalSpace.ofVal R (Fin 2) 1 := by
  simp [genM_def]
private lemma paramEnd_comp_one (A B : (MvPolynomial (Fin 2) R)[X])
    (u : ConformalSpace R (Fin 2) R[X]) :
    ConformalSpace.paramEnd A (ConformalSpace.paramEnd B u) = ConformalSpace.paramEnd (A * B) u :=
  by rw [← mul_apply_eq_comp, ← map_mul]
private lemma paramEnd_add_one (A B : (MvPolynomial (Fin 2) R)[X])
    (u : ConformalSpace R (Fin 2) R[X]) :
    ConformalSpace.paramEnd A u + ConformalSpace.paramEnd B u =
      ConformalSpace.paramEnd (A + B) u := by rw [← LinearMap.add_apply, ← map_add]
private lemma zero_eq_paramEnd_ofVal_one_iff {Q : (MvPolynomial (Fin 2) R)[X]} :
    (0 : ConformalSpace R (Fin 2) R[X]) =
        ConformalSpace.paramEnd Q (ConformalSpace.ofVal R (Fin 2) (1 : R[X])) ↔ 0 = Q := by
  rw [← paramEnd_ofVal_one_inj (σ := Fin 2), map_zero, LinearMap.zero_apply]

/-- Over any commutative ring `R`, `mkRank2 C₀` is a compatible noncommutative TPCA structure on
`W(a, b)` if and only if `C₀` satisfies the `30`-equation polynomial system `IsWabCoeffEqs a b C₀`.
-/
theorem isCompatibleNoncommTPCA_wabBracket_mkRank2_iff (a b : R) (C₀ : Rank2Coeffs R) :
    IsCompatibleNoncommTPCA (wabBracket a b) (mkRank2 C₀) ↔ IsWabCoeffEqs a b C₀ := by
  rw [isCompatibleNoncommTPCA_iff, isNoncommTPCA_iff]
  have hassoc_gen : (mkRank2 C₀).IsAssociative ↔
      ∀ x ∈ ({genL R, genM R} : Set (R[X] × R[X])), ∀ y ∈ ({genL R, genM R} : Set (R[X] × R[X])),
      ∀ z ∈ ({genL R, genM R} : Set (R[X] × R[X])),
        (mkRank2 C₀).evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          ((mkRank2 C₀).evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
            (ConformalSpace.ofVal R (Fin 2) z)) =
        (mkRank2 C₀).evalAt (lam₂ R + mu₂ R)
          ((mkRank2 C₀).evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y)) (ConformalSpace.ofVal R (Fin 2) z) :=
    ⟨fun h x _ y _ z _ ↦ ConformalProd.isAssociative_iff.mp h x y z,
      isAssociative_of_span span_genL_genM⟩
  have hleib_gen : IsTransposedConformalLeibniz (mkRank2 C₀) (wabBracket a b) ↔
      ∀ x ∈ ({genL R, genM R} : Set (R[X] × R[X])), ∀ y ∈ ({genL R, genM R} : Set (R[X] × R[X])),
      ∀ z ∈ ({genL R, genM R} : Set (R[X] × R[X])),
        (2 : ℕ) • (mkRank2 C₀).evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          ((wabBracket a b).evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
            (ConformalSpace.ofVal R (Fin 2) z)) =
        (wabBracket a b).evalAt (lam₂ R + mu₂ R)
          ((mkRank2 C₀).evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y)) (ConformalSpace.ofVal R (Fin 2) z) +
        (wabBracket a b).evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          ((mkRank2 C₀).evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) z)) :=
    ⟨fun h x _ y _ z _ ↦ isTransposedConformalLeibniz_iff.mp h x y z,
      isTransposedConformalLeibniz_of_span span_genL_genM⟩
  have hneg : -(lam₂ R + mu₂ R) = -lam₂ R - mu₂ R := by ring
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    conformalSpace_prod_eq_iff, mkRank2_evalAt_genL_genL, mkRank2_evalAt_genL_genM,
    mkRank2_evalAt_genM_genL, mkRank2_evalAt_genM_genM, wabBracket_evalAt_genL_genL,
    wabBracket_evalAt_genL_genM, wabBracket_evalAt_genM_genL, wabBracket_evalAt_genM_genM,
    LinearMap.map_add, LinearMap.add_apply, LinearMap.map_zero,
    ConformalProd.evalAt_paramEnd_left, ConformalProd.evalAt_paramEnd_right, eval₂_C_polyEval2,
    hneg, smul_zero, map_nsmul, ConformalSpace.mapLinear_paramEnd, mapLinear_fst_genL,
    mapLinear_fst_genM, mapLinear_snd_genL, mapLinear_snd_genM, add_zero, zero_add,
    two_nsmul_paramEnd, paramEnd_comp_one, paramEnd_add_one, paramEnd_ofVal_one_inj,
    zero_eq_paramEnd_ofVal_one_iff, Polynomial.eval₂_sub, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat, eval₂_C_mu₂, true_and] at hassoc_gen hleib_gen
  rw [hassoc_gen, hleib_gen]
  constructor
  · rintro ⟨⟨⟨⟨⟨hy8, hy9⟩, hy10, hy11⟩, ⟨hy12, hy13⟩, hy14, hy15⟩,
        ⟨⟨⟨hy16, hy17⟩, hy18, hy19⟩, ⟨hy20, hy21⟩, hy22, hy23⟩⟩, _,
        ⟨⟨⟨⟨l24, l25⟩, l26, l27⟩, ⟨l28, l29⟩, l30⟩,
        ⟨⟨⟨l31, l32⟩, l33, l34⟩, ⟨l35, l36⟩, l37⟩⟩⟩
    exact ⟨hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hy16, hy17, hy18, hy19, hy20, hy21, hy22,
      hy23, by linear_combination l24, by linear_combination l25, by linear_combination l26,
      by linear_combination l27, by linear_combination l28, by linear_combination l29,
      by linear_combination -l30, by linear_combination l31, by linear_combination l32,
      by linear_combination l33, by linear_combination l34, by linear_combination l35,
      by linear_combination l36, by linear_combination -l37⟩
  · intro hs
    exact ⟨⟨⟨⟨⟨hs.yyy8, hs.yyy9⟩, hs.yyy10, hs.yyy11⟩, ⟨hs.yyy12, hs.yyy13⟩, hs.yyy14, hs.yyy15⟩,
        ⟨⟨⟨hs.yyy16, hs.yyy17⟩, hs.yyy18, hs.yyy19⟩, ⟨hs.yyy20, hs.yyy21⟩, hs.yyy22, hs.yyy23⟩⟩,
      isLieConformal_wabBracket a b,
      ⟨⟨⟨⟨by linear_combination hs.yyy24, by linear_combination hs.yyy25⟩,
          by linear_combination hs.yyy26, by linear_combination hs.yyy27⟩,
        ⟨by linear_combination hs.yyy28, by linear_combination hs.yyy29⟩,
        by linear_combination -hs.yyy30⟩,
      ⟨⟨⟨by linear_combination hs.yyy31, by linear_combination hs.yyy32⟩,
          by linear_combination hs.yyy33, by linear_combination hs.yyy34⟩,
        ⟨by linear_combination hs.yyy35, by linear_combination hs.yyy36⟩,
        by linear_combination -hs.yyy37⟩⟩⟩

end WabEquivalence

/-! ### 5. Dichotomy Between `a ≠ 2` and `a = 2` -/

section Lemma53

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma solve_yyy26_like {a b : R} {g : R[X][X]}
    (h : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 Polynomial.X (lam₂ R) g =
      (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) g) :
    g = 0 := by
  have h0 := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X 0) h
  simp only [map_mul, map_add, map_ofNat, specFin2_polyEval2, specFin2_X, specFin2_lam₂,
    specFin2_mu₂, specFin2_C_C, eval₂_C_lam₂, add_zero, mul_zero, RingHom.comp_apply,
    bivarSubst_id] at h0
  have hlin : (C (X : R[X]) + (2 * X + 2 * C b : R[X]).map C) * g =
      (C (C (0 : R)) * C (X : R[X]) + (0 : R[X]).map C) * (0 : R[X]).map C := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_zero, map_zero, zero_mul, mul_zero, add_zero]
    linear_combination h0
  simpa using (eq_map_C_of_linear_partial (2 * X + 2 * C b) 0 0 g 0 hlin).1

private lemma solve_yyy24_like {f : R[X][X]}
    (h : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) f =
      (Polynomial.X + 2 * lam₂ R + 2 * mu₂ R) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) f +
        (Polynomial.X + 2 * mu₂ R) * polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) f) :
    f = (diagNeg f).map C := by
  have h0 := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X 0) h
  simp only [map_mul, map_add, map_neg, map_sub, map_ofNat, specFin2_polyEval2, specFin2_X,
    specFin2_lam₂, specFin2_mu₂, eval₂_C_lam₂, add_zero, sub_zero, mul_zero, bivarSubst_id,
    bivarSubst_neg_X_X] at h0
  have hlin : (C (X : R[X]) + (2 * X : R[X]).map C) * f =
      (C (C (1 : R)) * C (X : R[X]) + (2 * X : R[X]).map C) * (diagNeg f).map C := by
    simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, map_one, one_mul]
    linear_combination h0
  simpa using (eq_map_C_of_linear_partial (2 * X) (2 * X) 1 f (diagNeg f) hlin).1

private lemma solve_yyy27_like {a b : R} {p : R[X]} {v : R[X][X]}
    (h : 2 * (Polynomial.X + lam₂ R + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
        polyEval2 Polynomial.X (lam₂ R) v =
      (Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) + C (MvPolynomial.C b)) *
          polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) (p.map C) +
        (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
          polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) v) :
    v = p.map C ∧ C (2 - a) * X * p = 0 := by
  have h0 := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X 0) h
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, specFin2_polyEval2, specFin2_X,
    specFin2_lam₂, specFin2_mu₂, specFin2_C_C, eval₂_C_lam₂, add_zero, sub_zero, mul_zero,
    RingHom.comp_apply, bivarSubst_id, bivarSubst_map_C, eval₂_CC_X_eq_map_C] at h0
  have hlin : (C (X : R[X]) + (2 * X + C b : R[X]).map C) * v =
      (C (C (1 : R)) * C (X : R[X]) + (C a * X + C b : R[X]).map C) * p.map C := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C,
      Polynomial.map_X, map_one, one_mul]
    linear_combination h0
  rcases eq_map_C_of_linear_partial (2 * X + C b) (C a * X + C b) 1 v p hlin with ⟨hv, hann⟩
  have hsub : (2 * X + C b) * C (1 : R) - (C a * X + C b) = C (2 - a) * X := by
    simp only [map_one, mul_one, Polynomial.C_sub, Polynomial.C_ofNat]; ring
  exact ⟨by simpa using hv, hsub ▸ hann⟩

private lemma solve_yyy25_like {a b : R} {f : R[X][X]}
    (h : 2 * (Polynomial.X + lam₂ R + 2 * mu₂ R) * polyEval2 Polynomial.X (lam₂ R) f =
      ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * (lam₂ R + mu₂ R) -
          C (MvPolynomial.C b)) * polyEval2 (-lam₂ R - mu₂ R) (lam₂ R) f +
        (Polynomial.X + C (MvPolynomial.C a) * mu₂ R + C (MvPolynomial.C b)) *
          polyEval2 (Polynomial.X + mu₂ R) (lam₂ R) f) :
    f = (C (a - 1) * diagNeg f).map C ∧
      ((2 * X - C b) * C (a - 1) - (C a * X - C b)) * diagNeg f = 0 := by
  have h0 := congr_arg (specFin2 (Polynomial.C.comp Polynomial.C) (C X) X 0) h
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_ofNat, specFin2_polyEval2,
    specFin2_X, specFin2_lam₂, specFin2_mu₂, specFin2_C_C, eval₂_C_lam₂, add_zero, sub_zero,
    mul_zero, RingHom.comp_apply, bivarSubst_id, bivarSubst_neg_X_X] at h0
  have hlin : (C (X : R[X]) + (2 * X - C b : R[X]).map C) * f =
      (C (C (a - 1)) * C (X : R[X]) + (C a * X - C b : R[X]).map C) * (diagNeg f).map C := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C,
      Polynomial.map_X, Polynomial.C_sub, map_one]
    linear_combination h0
  exact eq_map_C_of_linear_partial (2 * X - C b) (C a * X - C b) (a - 1) f (diagNeg f) hlin

private lemma solve_zmy_core {a b : R} {C₀ : Rank2Coeffs R} (h : IsWabCoeffEqs a b C₀) :
    ∃ (c₀ : R) (p : R[X]),
      C₀.g₁ = 0 ∧ C₀.q₁ = 0 ∧
      C₀.q₂ = C (C c₀) ∧ C₀.h₁ = C (C c₀) ∧ (2 - a) * c₀ = 0 ∧
      C₀.f₁ = p.map C ∧ C₀.g₂ = p.map C ∧ C (2 - a) * X * p = 0 ∧
      C₀.f₂ = (C (a - 1) * diagNeg C₀.f₂).map C ∧
      ((2 * X - C b) * C (a - 1) - (C a * X - C b)) * diagNeg C₀.f₂ = 0 ∧
      C₀.h₂ = (C (a - 1) * diagNeg C₀.h₂).map C ∧
      ((2 * X - C b) * C (a - 1) - (C a * X - C b)) * diagNeg C₀.h₂ = 0 := by
  have hg₁ : C₀.g₁ = 0 := solve_yyy26_like h.yyy26
  have hq₁ : C₀.q₁ = 0 := solve_yyy26_like h.yyy33
  have hy23 := h.yyy23
  simp only [hq₁, map_zero, zero_mul, zero_add] at hy23
  rcases eq_C_C_of_virasoro_assoc_eq hy23 with ⟨c₀, hq₂⟩
  have hh₁_diag : C₀.h₁ = (diagNeg C₀.h₁).map C := solve_yyy24_like h.yyy31
  have hy34 := h.yyy34; rw [hh₁_diag, hq₂] at hy34
  rcases solve_yyy27_like hy34 with ⟨hq2_eq, hc0_ann⟩
  have hh₁ : C₀.h₁ = C (C c₀) := hh₁_diag.trans hq2_eq.symm
  have hc0_rel : (2 - a) * c₀ = 0 := by
    have hph : diagNeg C₀.h₁ = C c₀ :=
      Polynomial.map_injective C Polynomial.C_injective (by simpa using hq2_eq.symm)
    rw [hph, mul_right_comm, ← Polynomial.C_mul] at hc0_ann
    simpa using congr_arg (fun P : R[X] ↦ P.coeff 1) hc0_ann
  have hf₁ : C₀.f₁ = (diagNeg C₀.f₁).map C := solve_yyy24_like h.yyy24
  have hy27 := h.yyy27; rw [hf₁] at hy27
  rcases solve_yyy27_like hy27 with ⟨hg₂, hp_rel⟩
  rcases solve_yyy25_like h.yyy25 with ⟨hf₂, hf₂_rel⟩
  rcases solve_yyy25_like h.yyy32 with ⟨hh₂, hh₂_rel⟩
  exact ⟨c₀, diagNeg C₀.f₁, hg₁, hq₁, hq₂, hh₁, hc0_rel, hf₁, hg₂, hp_rel,
    hf₂, hf₂_rel, hh₂, hh₂_rel⟩

/-- Over an integral domain `R`, if `a ≠ 2`, then any solution `C₀` to `IsWabCoeffEqs a b C₀` has
all eight structure polynomials equal to `0`. -/
theorem IsWabCoeffEqs.case_a_ne_two {a b : R} {C₀ : Rank2Coeffs R} (ha : a ≠ 2)
    (h : IsWabCoeffEqs a b C₀) :
    C₀.f₁ = 0 ∧ C₀.f₂ = 0 ∧ C₀.g₁ = 0 ∧ C₀.g₂ = 0 ∧
      C₀.h₁ = 0 ∧ C₀.h₂ = 0 ∧ C₀.q₁ = 0 ∧ C₀.q₂ = 0 := by
  rcases solve_zmy_core h with ⟨c₀, p, hg₁, hq₁, hq₂, hh₁, hc0_rel, hf₁, hg₂, hp_rel,
    hf₂, hf₂_rel, hh₂, hh₂_rel⟩
  have h2a : (2 : R) - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hc0 : c₀ = 0 := (mul_eq_zero.mp hc0_rel).resolve_left h2a
  have h2aX_ne : (C (2 - a) * X : R[X]) ≠ 0 := fun h0 ↦
    h2a (by simpa using congr_arg (fun P : R[X] ↦ P.coeff 1) h0)
  have hp0 : p = 0 := (mul_eq_zero.mp hp_rel).resolve_left h2aX_ne
  have hw_ne : ((2 * X - C b) * C (a - 1) - (C a * X - C b) : R[X]) ≠ 0 := by
    intro h0
    have hc1 := congr_arg (fun P : R[X] ↦ P.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, mul_one,
      sub_zero, Polynomial.coeff_zero] at hc1
    exact sub_ne_zero.mpr ha (by linear_combination hc1)
  have hs0 : diagNeg C₀.f₂ = 0 := (mul_eq_zero.mp hf₂_rel).resolve_left hw_ne
  have hl0 : diagNeg C₀.h₂ = 0 := (mul_eq_zero.mp hh₂_rel).resolve_left hw_ne
  rw [hs0] at hf₂; rw [hl0] at hh₂
  simp [hf₁, hg₂, hp0, hf₂, hh₂, hg₁, hq₁, hh₁, hq₂, hc0]

/-- When `a ≠ 2` over an integral domain `R`, every solution `C₀` to `IsWabCoeffEqs a b C₀`
determines the zero conformal product `mkRank2 C₀ = 0`. -/
theorem IsWabCoeffEqs.mkRank2_eq_zero_of_ne_two {a b : R} {C₀ : Rank2Coeffs R} (ha : a ≠ 2)
    (h : IsWabCoeffEqs a b C₀) :
    mkRank2 C₀ = 0 := by
  rcases h.case_a_ne_two ha with ⟨hf₁, hf₂, hg₁, hg₂, hh₁, hh₂, hq₁, hq₂⟩
  refine conformalProd_eq_of_span span_genL_genM ?_
  rintro x (rfl | rfl) y (rfl | rfl) <;> simp [hf₁, hf₂, hg₁, hg₂, hh₁, hh₂, hq₁, hq₂]

/-- Over an integral domain `R`, when `a = 2`, any solution `C₀` to `IsWabCoeffEqs 2 b C₀`
satisfies `g₁ = q₁ = 0`, `h₁ = q₂ = c₀`, `f₁ = g₂ = p(λ)`, `f₂ = s(λ)`, and `h₂ = l(λ)` for some
`c₀ ∈ R` and `p, s, l ∈ R[λ]`. -/
theorem IsWabCoeffEqs.case_a_eq_two {b : R} {C₀ : Rank2Coeffs R}
    (h : IsWabCoeffEqs (2 : R) b C₀) :
    ∃ (c₀ : R) (p s l : R[X]),
      C₀.g₁ = 0 ∧ C₀.q₁ = 0 ∧
      C₀.h₁ = C (C c₀) ∧ C₀.q₂ = C (C c₀) ∧
      C₀.f₁ = p.map C ∧ C₀.g₂ = p.map C ∧
      C₀.f₂ = s.map C ∧ C₀.h₂ = l.map C := by
  rcases solve_zmy_core h with ⟨c₀, p, hg₁, hq₁, hq₂, hh₁, _, hf₁, hg₂, _, hf₂, _, hh₂, _⟩
  have h21 : ((2 : R) - 1) = 1 := by ring
  exact ⟨c₀, p, diagNeg C₀.f₂, diagNeg C₀.h₂, hg₁, hq₁, hh₁, hq₂, hf₁, hg₂,
    by simpa [h21] using hf₂, by simpa [h21] using hh₂⟩

end Lemma53

end Papers.arxiv_2603_14735

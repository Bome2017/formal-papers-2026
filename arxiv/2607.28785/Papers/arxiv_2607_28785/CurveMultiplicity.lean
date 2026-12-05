module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2607_28785.LocalMultiplicity

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Smooth-Curve Intersection Multiplicity and `RTildePoly` Invariance

This module proves that along a regular real-analytic branch `γ` of `{F = 0}` through a smooth
real point `z₀`, the local algebraic intersection multiplicity `localMult F G p` coincides with
the univariate analytic vanishing order `analyticOrderNatAt (G ∘ γ) t₀`, and deduces that
replacing `RPoly` by `RTildePoly = RPoly - qBoundPoly * QPoly` preserves local intersection
multiplicity with `QPoly` at every real point.

## Main declarations

* `localQuotientEquivOfAlgEquiv`: `ℂ`-algebra isomorphism of local quotients induced by a
  polynomial automorphism mapping `maxIdealAt p` to `maxIdealAt q`.
* `localMult_eq_analyticOrderNatAt`: equality `localMult F G p = analyticOrderNatAt (G ∘ γ) t₀`
  along a regular real-analytic curve `γ` with `F ∘ γ = 0`.
* `localMult_real_eq_of_sub_mul`: equality of local intersection multiplicities for `(QPoly, RPoly)`
  and `(QPoly, RTildePoly)` at every real point.

## Source correspondence

* Section `\label{sec:reduction}` (`\eqref{eq:BKK}`): `localMult_real_eq_of_sub_mul`.
* Section `\label{sec:oval}` (`Lemma \label{lem:oval}`): `localMult_eq_analyticOrderNatAt`.

## Formalization Notes

None.
-/

public section

open Filter MvPolynomial
open scoped Topology

namespace Papers.arxiv_2607_28785

/-- Polynomial algebra automorphisms sending `maxIdealAt p` to `maxIdealAt q` induce
`ℂ`-algebra isomorphisms on local quotients. -/
noncomputable def localQuotientEquivOfAlgEquiv
    (e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    {p q : Fin 2 → ℂ} (hpq : Ideal.map (e : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (maxIdealAt p) = maxIdealAt q) (F G : MvPolynomial (Fin 2) ℂ) :
    localQuotient F G p ≃ₐ[ℂ] localQuotient (e F) (e G) q := by
  let R := MvPolynomial (Fin 2) ℂ
  let Ap := Localization.AtPrime (maxIdealAt p)
  let Aq := Localization.AtPrime (maxIdealAt q)
  have hM : (maxIdealAt p).primeCompl.map (e : R →* R) = (maxIdealAt q).primeCompl := by
    ext y; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, MonoidHom.coe_ofClass]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem; apply hx
      rw [← hpq, Ideal.mem_map_iff_of_surjective (e : R →+* R) e.surjective] at hmem
      rcases hmem with ⟨x', hx', heq⟩; rwa [← e.injective heq]
    · intro hy; refine ⟨e.symm y, fun hmem ↦ hy ?_, e.apply_symm_apply y⟩
      rw [← hpq]; simpa using Ideal.mem_map_of_mem (e : R →+* R) hmem
  let eLoc : Ap ≃+* Aq := IsLocalization.ringEquivOfRingEquiv Ap Aq e.toRingEquiv hM
  have heLoc_map : ∀ r : R, eLoc (algebraMap R Ap r) = algebraMap R Aq (e r) := fun r ↦
    IsLocalization.ringEquivOfRingEquiv_eq _ _
  have hIJ : Ideal.map (eLoc : Ap →+* Aq)
      (Ideal.span {algebraMap R Ap F, algebraMap R Ap G}) =
      Ideal.span {algebraMap R Aq (e F), algebraMap R Aq (e G)} := by
    rw [Ideal.map_span, Set.image_pair]
    change Ideal.span {eLoc (algebraMap R Ap F), eLoc (algebraMap R Ap G)} =
      Ideal.span {algebraMap R Aq (e F), algebraMap R Aq (e G)}
    rw [heLoc_map F, heLoc_map G]
  exact
    { toRingEquiv := Ideal.quotientEquiv _ _ eLoc hIJ.symm
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply ℂ Ap (localQuotient F G p),
          IsScalarTower.algebraMap_apply ℂ Aq (localQuotient (e F) (e G) q),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
        change Ideal.Quotient.mk _ (eLoc (algebraMap R Ap (algebraMap ℂ R c))) =
          Ideal.Quotient.mk _ (algebraMap R Aq (algebraMap ℂ R c))
        rw [heLoc_map, e.commutes] }

private noncomputable def swapEquiv :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ where
  toRingEquiv := (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
  commutes' := (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).commutes

private theorem swapEquiv_apply (F : MvPolynomial (Fin 2) ℂ) :
    swapEquiv F = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F := rfl

private theorem pderiv_one_swapEquiv (F : MvPolynomial (Fin 2) ℂ) :
    pderiv 1 (swapEquiv F) = swapEquiv (pderiv 0 F) := by
  have h1 : (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 := rfl
  rw [swapEquiv_apply, swapEquiv_apply]
  conv_lhs => rw [h1]
  exact pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 F

private noncomputable def shearEquiv (Φ : MvPolynomial (Fin 2) ℂ)
    (hΦ : MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ) Φ = Φ ∧
      MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 - Φ) Φ = Φ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun := MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ)
  invFun := MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 - Φ)
  left_inv F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P j hP => fin_cases j <;> simp [map_mul, hP, hΦ.2]
  right_inv F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P j hP => fin_cases j <;> simp [map_mul, hP, hΦ.1]
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := AlgHom.commutes _

private theorem dvd_sub_substX1 (Φ P : MvPolynomial (Fin 2) ℂ) :
    (X 1 - Φ) ∣ P - MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add A B hA hB =>
    rw [map_add]
    rw [show A + B - (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ) A +
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ) B) =
        (A - MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ) A) +
        (B - MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ) B) by ring]
    exact dvd_add hA hB
  | mul_X A i hA =>
    fin_cases i
    · rw [map_mul, aeval_X]
      have hid : A * X (0 : Fin 2) -
          MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A *
            (if (0 : Fin 2) = 0 then X 0 else Φ) =
          (A - MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A) * X 0 := by
        simp; ring
      change X 1 - Φ ∣ A * X (0 : Fin 2) -
        MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A *
          (if (0 : Fin 2) = 0 then X 0 else Φ)
      rw [hid]
      exact dvd_mul_of_dvd_left hA _
    · rw [map_mul, aeval_X]
      have hid : A * X (1 : Fin 2) -
          MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A *
            (if (1 : Fin 2) = 0 then X 0 else Φ) =
          (A - MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A) * X 1 +
          MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A * (X 1 - Φ) := by
        simp; ring
      change X 1 - Φ ∣ A * X (1 : Fin 2) -
        MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else Φ) A *
          (if (1 : Fin 2) = 0 then X 0 else Φ)
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_left _ _)

private theorem hasDerivAt_eval_comp {P : MvPolynomial (Fin 2) ℂ} {f₁ f₂ : ℝ → ℂ}
    {f₁' f₂' : ℂ} {t₀ : ℝ} (hf₁ : HasDerivAt f₁ f₁' t₀) (hf₂ : HasDerivAt f₂ f₂' t₀) :
    HasDerivAt (fun t ↦ eval ![f₁ t, f₂ t] P)
      (eval ![f₁ t₀, f₂ t₀] (pderiv 0 P) * f₁' + eval ![f₁ t₀, f₂ t₀] (pderiv 1 P) * f₂') t₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add A B hA hB => simp only [map_add]; convert hA.add hB using 1; ring
  | mul_X A i hA =>
    fin_cases i
    · change HasDerivAt (fun t ↦ eval ![f₁ t, f₂ t] (A * X (0 : Fin 2)))
        (eval ![f₁ t₀, f₂ t₀] (pderiv 0 (A * X (0 : Fin 2))) * f₁' +
          eval ![f₁ t₀, f₂ t₀] (pderiv 1 (A * X (0 : Fin 2))) * f₂') t₀
      have hf : HasDerivAt (fun t ↦ eval ![f₁ t, f₂ t] A * f₁ t)
          ((eval ![f₁ t₀, f₂ t₀] (pderiv 0 A) * f₁' +
            eval ![f₁ t₀, f₂ t₀] (pderiv 1 A) * f₂') * f₁ t₀ +
            eval ![f₁ t₀, f₂ t₀] A * f₁') t₀ :=
        HasDerivAt.mul hA hf₁
      have heqFun : (fun t ↦ eval ![f₁ t, f₂ t] (A * X (0 : Fin 2))) =
          fun t ↦ eval ![f₁ t, f₂ t] A * f₁ t := by
        ext t; simp [map_mul, eval_X]
      rw [heqFun]
      convert hf using 1
      have hpd0 : pderiv (0 : Fin 2) (A * X (0 : Fin 2)) = pderiv 0 A * X 0 + A := by
        rw [pderiv_mul, pderiv_X_self, mul_one]
      have hpd1 : pderiv (1 : Fin 2) (A * X (0 : Fin 2)) = pderiv 1 A * X 0 := by
        simp; ring
      rw [hpd0, hpd1]
      simp only [map_add, map_mul, eval_X, Matrix.cons_val_zero]
      ring
    · change HasDerivAt (fun t ↦ eval ![f₁ t, f₂ t] (A * X (1 : Fin 2)))
        (eval ![f₁ t₀, f₂ t₀] (pderiv 0 (A * X (1 : Fin 2))) * f₁' +
          eval ![f₁ t₀, f₂ t₀] (pderiv 1 (A * X (1 : Fin 2))) * f₂') t₀
      have hf : HasDerivAt (fun t ↦ eval ![f₁ t, f₂ t] A * f₂ t)
          ((eval ![f₁ t₀, f₂ t₀] (pderiv 0 A) * f₁' +
            eval ![f₁ t₀, f₂ t₀] (pderiv 1 A) * f₂') * f₂ t₀ +
            eval ![f₁ t₀, f₂ t₀] A * f₂') t₀ :=
        HasDerivAt.mul hA hf₂
      have heqFun : (fun t ↦ eval ![f₁ t, f₂ t] (A * X (1 : Fin 2))) =
          fun t ↦ eval ![f₁ t, f₂ t] A * f₂ t := by
        ext t; simp [map_mul, eval_X]
      rw [heqFun]
      convert hf using 1
      have hpd0 : pderiv (0 : Fin 2) (A * X (1 : Fin 2)) = pderiv 0 A * X 1 := by
        simp; ring
      have hpd1 : pderiv (1 : Fin 2) (A * X (1 : Fin 2)) = pderiv 1 A * X 1 + A := by
        rw [pderiv_mul, pderiv_X_self, mul_one]
      rw [hpd0, hpd1]
      simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

private theorem analyticAt_ofReal_comp {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t : ℝ ↦ (f t : ℂ)) x :=
  (Complex.ofRealCLM.analyticAt (f x)).comp hf

private theorem analyticAt_eval_real_comp (P : MvPolynomial (Fin 2) ℂ) {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : AnalyticAt ℝ f₁ x) (hf₂ : AnalyticAt ℝ f₂ x) :
    AnalyticAt ℝ (fun t : ℝ ↦ eval ![(f₁ t : ℂ), (f₂ t : ℂ)] P) x := by
  refine AnalyticAt.aeval_mvPolynomial (fun j ↦ ?_) P
  fin_cases j
  · exact analyticAt_ofReal_comp hf₁
  · exact analyticAt_ofReal_comp hf₂

private theorem exists_analytic_diff_mul (P : MvPolynomial (Fin 2) ℂ) {y φ : ℝ → ℝ}
    (hy : AnalyticAt ℝ y 0) (hφ : AnalyticAt ℝ φ 0) :
    ∃ H : ℝ → ℂ, AnalyticAt ℝ H 0 ∧
      ∀ t : ℝ, eval ![(t : ℂ), (y t : ℂ)] P - eval ![(t : ℂ), (φ t : ℂ)] P =
        ((y t - φ t : ℝ) : ℂ) * H t := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, analyticAt_const, fun t ↦ by simp⟩
  | add A B hA hB =>
    rcases hA with ⟨HA, hHA, eqA⟩; rcases hB with ⟨HB, hHB, eqB⟩
    refine ⟨HA + HB, hHA.add hHB, fun t ↦ ?_⟩
    simp only [map_add, Pi.add_apply]; linear_combination eqA t + eqB t
  | mul_X A i hA =>
    rcases hA with ⟨HA, hHA, eqA⟩
    fin_cases i
    · refine ⟨fun t ↦ HA t * (t : ℂ), hHA.mul (analyticAt_ofReal_comp analyticAt_id), fun t ↦ ?_⟩
      dsimp only
      have h0y : eval ![(t : ℂ), (y t : ℂ)] (A * X (0 : Fin 2)) =
          eval ![(t : ℂ), (y t : ℂ)] A * (t : ℂ) := by
        simp [map_mul, eval_X]
      have h0φ : eval ![(t : ℂ), (φ t : ℂ)] (A * X (0 : Fin 2)) =
          eval ![(t : ℂ), (φ t : ℂ)] A * (t : ℂ) := by
        simp [map_mul, eval_X]
      change eval ![(t : ℂ), (y t : ℂ)] (A * X (0 : Fin 2)) -
        eval ![(t : ℂ), (φ t : ℂ)] (A * X (0 : Fin 2)) = _
      rw [h0y, h0φ]
      linear_combination (t : ℂ) * eqA t
    · refine ⟨fun t ↦ HA t * (y t : ℂ) + eval ![(t : ℂ), (φ t : ℂ)] A,
        (hHA.mul (analyticAt_ofReal_comp hy)).add
          (analyticAt_eval_real_comp A analyticAt_id hφ), fun t ↦ ?_⟩
      dsimp only
      have h1y : eval ![(t : ℂ), (y t : ℂ)] (A * X (1 : Fin 2)) =
          eval ![(t : ℂ), (y t : ℂ)] A * (y t : ℂ) := by
        simp [map_mul, eval_X]
      have h1φ : eval ![(t : ℂ), (φ t : ℂ)] (A * X (1 : Fin 2)) =
          eval ![(t : ℂ), (φ t : ℂ)] A * (φ t : ℂ) := by
        simp [map_mul, eval_X]
      change eval ![(t : ℂ), (y t : ℂ)] (A * X (1 : Fin 2)) -
        eval ![(t : ℂ), (φ t : ℂ)] (A * X (1 : Fin 2)) = _
      have heqA := eqA t
      rw [Complex.ofReal_sub] at heqA
      rw [h1y, h1φ, Complex.ofReal_sub]
      linear_combination (y t : ℂ) * heqA

private theorem eval_sum_C_mul_X_pow (c : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).eval z =
      ∑ i ∈ Finset.range n, c i * z ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]

private theorem iteratedDeriv_eval_polynomial_real (p : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ ↦ p.eval (x : ℂ)) 0 = (m.factorial : ℂ) * p.coeff m := by
  let N := max (p.natDegree + 1) (m + 1)
  have hN : p.natDegree < N := by omega
  have hm : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hfun : (fun x : ℝ ↦ p.eval (x : ℂ)) =
      ∑ j ∈ Finset.range N, fun x : ℝ ↦ (x ^ j : ℝ) • p.coeff j := by
    ext x; rw [Polynomial.eval_eq_sum_range' hN, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  have hterm : ∀ j : ℕ,
      iteratedDeriv m (fun x : ℝ ↦ (x ^ j : ℝ) • p.coeff j) 0 =
        if j = m then (m.factorial : ℂ) * p.coeff m else 0 := by
    intro j; rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_fun_pow_zero]
    by_cases hjm : m = j
    · subst hjm
      simp only [↓reduceIte, Complex.real_smul, Complex.ofReal_natCast]
    · have hne : j ≠ m := Ne.symm hjm
      simp only [hjm, ↓reduceIte, hne, Nat.cast_zero, zero_smul]
  have hsum_deriv : ∀ M : ℕ,
      iteratedDeriv m (∑ j ∈ Finset.range M, fun x : ℝ ↦ (x ^ j : ℝ) • p.coeff j) 0 =
        ∑ j ∈ Finset.range M, if j = m then (m.factorial : ℂ) * p.coeff m else 0 := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have hsm1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ ∑ j ∈ Finset.range M, (x ^ j : ℝ) • p.coeff j) :=
        ContDiff.sum fun j _ ↦ by fun_prop
      have hsm1' : ContDiff ℝ ⊤ (∑ j ∈ Finset.range M, fun x : ℝ ↦ (x ^ j : ℝ) • p.coeff j) := by
        convert hsm1 using 1
        ext x
        simp only [Finset.sum_apply]
      have hsm2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x ^ M : ℝ) • p.coeff M) := by fun_prop
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        iteratedDeriv_add (hsm1'.contDiffAt.of_le le_top) (hsm2.contDiffAt.of_le le_top),
        ih, hterm M]
  rw [hfun, hsum_deriv N, Finset.sum_ite_eq']
  simp [hm]

private noncomputable def axisQuotientBasis (k : ℕ) :
    Module.Basis (Fin k) ℂ
      (MvPolynomial (Fin 2) ℂ ⧸
        (Ideal.span {X 1, X 0 ^ k} : Ideal (MvPolynomial (Fin 2) ℂ))) := by
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 1, X 0 ^ k}
  refine Module.Basis.mk (v := fun j : Fin k ↦ Ideal.Quotient.mk I (X 0 ^ (j : ℕ))) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc j
    have hmem : (∑ a : Fin k, C (c a) * X 0 ^ (a : ℕ)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hc]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
        (MvPolynomial (Fin 2) ℂ ⧸ I), Ideal.Quotient.algebraMap_eq, ← map_mul]
      rfl
    rcases Ideal.mem_span_pair.mp hmem with ⟨A, B, hAB⟩
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 (j : ℕ)
    have hLHS : (∑ a : Fin k, C (c a) * X 0 ^ (a : ℕ) : MvPolynomial (Fin 2) ℂ).coeff m =
        c j := by
      rw [coeff_sum]
      have hterm : ∀ a : Fin k,
          (C (c a) * X 0 ^ (a : ℕ) : MvPolynomial (Fin 2) ℂ).coeff m =
            if a = j then c j else 0 := by
        intro a; rw [C_mul_X_pow_eq_monomial, coeff_monomial]
        have heq_iff : Finsupp.single (0 : Fin 2) (a : ℕ) = m ↔ a = j := by
          refine ⟨fun heq ↦ Fin.ext (by simpa [m] using DFunLike.congr_fun heq 0),
            fun h ↦ by subst h; rfl⟩
        simp only [heq_iff]
        split_ifs with heq
        · subst heq; rfl
        · rfl
      simp_rw [hterm]
      simp
    have hRHS1 : (A * X 1).coeff m = 0 := by
      by_contra hne
      obtain ⟨ma, _, m1, hm1, hm_eq⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul A (X 1) (mem_support_iff.mpr hne))
      have hx1 : m1 = Finsupp.single 1 1 := by symm; simpa [X] using hm1
      have h1 := DFunLike.congr_fun hm_eq 1; simp [m, hx1] at h1
    have hRHS2 : (B * X 0 ^ k).coeff m = 0 := by
      by_contra hne
      obtain ⟨mb, _, mk, hmk, hm_eq⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul B (X 0 ^ k) (mem_support_iff.mpr hne))
      have hxk : mk = Finsupp.single 0 k := by
        have : (X 0 ^ k : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 k) 1 := by
          rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
        symm; simpa [this] using hmk
      have h0 := DFunLike.congr_fun hm_eq 0
      simp only [m, hxk, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte] at h0
      omega
    have hzero : (A * X 1 + B * X 0 ^ k).coeff m = 0 := by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hRHS1, hRHS2,
        add_zero]
    rw [hAB, hLHS] at hzero; exact hzero
  · intro x _
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [F.as_sum, map_sum]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hsplit : monomial m (F.coeff m) =
        C (F.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]
    have hsmul : Ideal.Quotient.mk I (C (F.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1)) =
        F.coeff m • Ideal.Quotient.mk I (X 0 ^ m 0 * X 1 ^ m 1) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
        (MvPolynomial (Fin 2) ℂ ⧸ I), Ideal.Quotient.algebraMap_eq, ← map_mul]
      rfl
    rw [hsplit, mul_assoc, hsmul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hm1 : m 1 = 0
    · simp only [hm1, pow_zero, mul_one]
      by_cases hm0 : m 0 < k
      · exact Submodule.subset_span ⟨⟨m 0, hm0⟩, rfl⟩
      · have hmem : (X 0 ^ (m 0) : MvPolynomial (Fin 2) ℂ) ∈ I := by
          rw [← Nat.sub_add_cancel (by omega : k ≤ m 0), pow_add]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]; exact Submodule.zero_mem _
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hm1; rw [hb, pow_succ]
      have hmem : X 0 ^ (m 0) * (X 1 ^ b * X 1) ∈ I :=
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]; exact Submodule.zero_mem _

private theorem deriv_pair {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f t₀) (hg : DifferentiableAt ℝ g t₀) :
    deriv (fun t ↦ (f t, g t)) t₀ = (deriv f t₀, deriv g t₀) := by
  change fderiv ℝ (fun t ↦ (f t, g t)) t₀ 1 = (deriv f t₀, deriv g t₀)
  rw [(hf.hasDerivAt.hasFDerivAt.prodMk hg.hasDerivAt.hasFDerivAt).fderiv]; simp

private theorem pderiv_one_X_zero_pow (n : ℕ) :
    pderiv 1 (X 0 ^ n : MvPolynomial (Fin 2) ℂ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pderiv_mul, ih, pderiv_X_of_ne zero_ne_one, mul_zero, zero_mul, add_zero]

private theorem pderiv_one_aeval_X_zero (p : Polynomial ℂ) :
    pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, pderiv_mul, pderiv_C, zero_mul,
      zero_add, pderiv_one_X_zero_pow, mul_zero]

private theorem eval_zero_aeval_X_zero (p : Polynomial ℂ) :
    eval 0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, eval_C, map_pow, eval_X,
      Pi.zero_apply, Polynomial.eval_monomial]

private theorem aeval_shear_aeval_X_zero (Φ : MvPolynomial (Fin 2) ℂ) (p : Polynomial ℂ) :
    MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ)
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ∧
    MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 - Φ)
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p := by
  constructor <;>
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp

private theorem eval_zero_QF_ne_zero {F Φ QF RF : MvPolynomial (Fin 2) ℂ} {k : ℕ}
    (hF : F = (X 1 - Φ) * QF + X 0 ^ (k + 1) * RF)
    (hpF1 : eval 0 (pderiv 1 F) ≠ 0) (hΦ0 : eval 0 Φ = 0) (hΦ1 : pderiv 1 Φ = 0) :
    eval 0 QF ≠ 0 := by
  have hpd : pderiv 1 F = (1 - pderiv 1 Φ) * QF + (X 1 - Φ) * pderiv 1 QF +
      (pderiv 1 (X 0 ^ (k + 1)) * RF + X 0 ^ (k + 1) * pderiv 1 RF) := by
    rw [hF]; simp only [map_add, map_sub, pderiv_mul, pderiv_X_self]
  have hev := congrArg (eval 0) hpd
  have hX10 : pderiv 1 (X 0 ^ (k + 1) : MvPolynomial (Fin 2) ℂ) = 0 :=
    pderiv_one_X_zero_pow (k + 1)
  have hX0k : eval 0 (X 0 ^ (k + 1) : MvPolynomial (Fin 2) ℂ) = 0 := by
    rw [map_pow, eval_X, Pi.zero_apply, zero_pow (Nat.succ_ne_zero k)]
  simp only [map_add, map_sub, map_mul, hΦ1, sub_zero, one_mul, eval_X, Pi.zero_apply,
    hΦ0, sub_self, zero_mul, add_zero, hX10, zero_add, hX0k] at hev
  rwa [← hev]

private theorem span_eq_shear_of_decomp (F G Φ QF RF QG UG : MvPolynomial (Fin 2) ℂ) (k : ℕ)
    (hF : F = (X 1 - Φ) * QF + X 0 ^ (k + 1) * RF)
    (hG : G = (X 1 - Φ) * QG + X 0 ^ k * UG)
    (hQF : eval 0 QF ≠ 0) (hUG : eval 0 UG ≠ 0) :
    Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) F,
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) G} =
      Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) (X 1 - Φ),
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) (X 0 ^ k)} := by
  let W : MvPolynomial (Fin 2) ℂ := QF * UG - X 0 * QG * RF
  have hW_ne : eval 0 W ≠ 0 := by
    simp only [W, map_sub, map_mul, eval_X, Pi.zero_apply, zero_mul, sub_zero]
    exact mul_ne_zero hQF hUG
  let A := Localization.AtPrime (maxIdealAt 0)
  let ι := algebraMap (MvPolynomial (Fin 2) ℂ) A
  have huQF : IsUnit (ι QF) :=
    IsLocalization.map_units A
      (⟨QF, fun h ↦ hQF ((mem_maxIdealAt_iff QF).mp h)⟩ : (maxIdealAt 0).primeCompl)
  have huW : IsUnit (ι W) :=
    IsLocalization.map_units A
      (⟨W, fun h ↦ hW_ne ((mem_maxIdealAt_iff W).mp h)⟩ : (maxIdealAt 0).primeCompl)
  have hid_W : QF * G - QG * F = X 0 ^ k * W := by
    rw [hF, hG]
    change QF * ((X 1 - Φ) * QG + X 0 ^ k * UG) - QG * ((X 1 - Φ) * QF + X 0 ^ (k + 1) * RF) =
      X 0 ^ k * (QF * UG - X 0 * QG * RF)
    ring
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le]
  · rintro x (rfl | rfl)
    · rw [hF, map_add, map_mul, map_mul, pow_succ, map_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))) ?_
      have hxk : ι (X 0 ^ k) ∈ Ideal.span {ι (X 1 - Φ), ι (X 0 ^ k)} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hxrf : ι (X 0 ^ k) * ι (X 0) * ι RF ∈ Ideal.span {ι (X 1 - Φ), ι (X 0 ^ k)} :=
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hxk)
      exact hxrf
    · rw [hG, map_add, map_mul, map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · have hXk : ι (X 0 ^ k) ∈ Ideal.span {ι F, ι G} := by
      rcases huW with ⟨uW, huW_eq⟩
      have h1 : ι (X 0 ^ k) = (uW⁻¹ : Aˣ) * (ι QF * ι G - ι QG * ι F) := by
        have h2 : ι (X 0 ^ k) * (uW : A) = ι QF * ι G - ι QG * ι F := by
          rw [huW_eq, ← map_mul, ← hid_W]; simp [map_sub, map_mul]
        calc ι (X 0 ^ k) = (uW⁻¹ : Aˣ) * (ι (X 0 ^ k) * (uW : A)) := by
              rw [mul_left_comm, Units.inv_mul, mul_one]
          _ = (uW⁻¹ : Aˣ) * (ι QF * ι G - ι QG * ι F) := by rw [h2]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
    rintro x (rfl | rfl)
    · rcases huQF with ⟨uQF, huQF_eq⟩
      have h1 : ι (X 1 - Φ) = (uQF⁻¹ : Aˣ) * (ι F - ι (X 0) * ι RF * ι (X 0 ^ k)) := by
        have h2 : ι (X 1 - Φ) * (uQF : A) = ι F - ι (X 0) * ι RF * ι (X 0 ^ k) := by
          rw [huQF_eq, ← map_mul]
          rw [show (X 1 - Φ) * QF = F - X 0 * RF * X 0 ^ k by rw [hF]; ring]
          simp [map_sub, map_mul]
        calc ι (X 1 - Φ) = (uQF⁻¹ : Aˣ) * (ι (X 1 - Φ) * (uQF : A)) := by
              rw [mul_left_comm, Units.inv_mul, mul_one]
          _ = (uQF⁻¹ : Aˣ) * (ι F - ι (X 0) * ι RF * ι (X 0 ^ k)) := by rw [h2]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.mul_mem_left _ _ hXk))
    · exact hXk

private noncomputable def localQuotient_shear_axis_equiv (k : ℕ) (Φ : MvPolynomial (Fin 2) ℂ)
    (hΦ0 : eval 0 Φ = 0)
    (hΦ_inv : MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ) Φ = Φ ∧
      MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 - Φ) Φ = Φ) :
    (MvPolynomial (Fin 2) ℂ ⧸
        (Ideal.span {X 1, X 0 ^ k} : Ideal (MvPolynomial (Fin 2) ℂ))) ≃ₐ[ℂ]
      localQuotient (X 1 - Φ) (X 0 ^ k) 0 := by
  let sh := shearEquiv Φ hΦ_inv
  have hsh_max : Ideal.map (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (maxIdealAt 0) = maxIdealAt 0 := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
    · rw [maxIdealAt_def, Ideal.span_le]
      rintro y (rfl | rfl)
      · change sh (X 0 - C ((0 : Fin 2 → ℂ) 0)) ∈ maxIdealAt 0
        rw [mem_maxIdealAt_iff]; simp [sh, shearEquiv]
      · change sh (X 1 - C ((0 : Fin 2 → ℂ) 1)) ∈ maxIdealAt 0
        rw [mem_maxIdealAt_iff]
        have himg : sh (X 1 - C ((0 : Fin 2 → ℂ) 1)) = X 1 + Φ := by
          simp [sh, shearEquiv]
        rw [himg, map_add, eval_X, Pi.zero_apply, zero_add, hΦ0]
    · rw [maxIdealAt_def, Ideal.span_le]
      rintro y (rfl | rfl)
      · have h0mem : X 0 - C ((0 : Fin 2 → ℂ) 0) ∈ maxIdealAt 0 := by
          rw [mem_maxIdealAt_iff]; simp
        have himg := Ideal.mem_map_of_mem
          (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) h0mem
        have hsh0 : (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
            (X 0 - C ((0 : Fin 2 → ℂ) 0)) = X 0 - C ((0 : Fin 2 → ℂ) 0) := by
          simp [sh, shearEquiv]
        rwa [hsh0] at himg
      · have hmem : X 1 - Φ ∈ maxIdealAt 0 := by
          rw [mem_maxIdealAt_iff, map_sub, eval_X, Pi.zero_apply, hΦ0, sub_self]
        have himg := Ideal.mem_map_of_mem
          (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) hmem
        have hsh1 : (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) (X 1 - Φ) =
            X 1 - C ((0 : Fin 2 → ℂ) 1) := by
          have hs1 : (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) (X 1) =
              X 1 + Φ := by
            change MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ) (X 1) =
              X 1 + Φ
            simp
          have hsΦ : (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) Φ = Φ := hΦ_inv.1
          rw [map_sub, hs1, hsΦ]; simp
        have himg' : X 1 - C ((0 : Fin 2 → ℂ) 1) ∈
            Ideal.map (sh : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) (maxIdealAt 0) := by
          rwa [← hsh1]
        exact himg'
  have hsh_X0k : sh (X 0 ^ k) = X 0 ^ k := by simp [sh, shearEquiv]
  have hsh_X1Φ : sh (X 1 - Φ) = X 1 := by
    change MvPolynomial.aeval (fun j : Fin 2 ↦ if j = 0 then X 0 else X 1 + Φ) (X 1 - Φ) = X 1
    simp [hΦ_inv.1]
  have hmax_le : maxIdealAt 0 ^ k ≤
      (Ideal.span {X 1, X 0 ^ k} : Ideal (MvPolynomial (Fin 2) ℂ)) := by
    have h0_mem : ∀ n : ℕ, ∀ P : MvPolynomial (Fin 2) ℂ,
        P ∈ maxIdealAt 0 ^ n → ∀ m ∈ P.support, n ≤ m 0 + m 1 := by
      intro n
      induction n with
      | zero => intro P _ m _; exact Nat.zero_le _
      | succ n ih =>
        intro P hP m hm
        rw [pow_succ] at hP
        refine Submodule.mul_induction_on hP ?_ ?_ m hm
        · intro a ha b hb m' hm'
          rw [mem_maxIdealAt_iff] at hb
          have hb_sp : b ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) ℂ)) := by
            have hmem : b ∈ maxIdealAt 0 := (mem_maxIdealAt_iff b).mpr hb
            rw [maxIdealAt_def] at hmem; simpa using hmem
          rcases Ideal.mem_span_pair.mp hb_sp with ⟨p, q, rfl⟩
          rw [show a * (p * X 0 + q * X 1) = a * p * X 0 + a * q * X 1 by ring] at hm'
          rcases Finset.mem_union.mp (support_add hm') with hm0 | hm1'
          · obtain ⟨m1, hm1, m0, hm0', rfl⟩ :=
              Finset.mem_add.mp (MvPolynomial.support_mul (a * p) (X 0) hm0)
            obtain ⟨ma, hma, _, _, rfl⟩ :=
              Finset.mem_add.mp (MvPolynomial.support_mul a p hm1)
            have hx0 : m0 = Finsupp.single 0 1 := by symm; simpa [X] using hm0'
            subst hx0; have hka := ih a ha ma hma; simp; omega
          · obtain ⟨m1, hm1, m1', hm1'', rfl⟩ :=
              Finset.mem_add.mp (MvPolynomial.support_mul (a * q) (X 1) hm1')
            obtain ⟨ma, hma, _, _, rfl⟩ :=
              Finset.mem_add.mp (MvPolynomial.support_mul a q hm1)
            have hx1 : m1' = Finsupp.single 1 1 := by symm; simpa [X] using hm1''
            subst hx1; have hka := ih a ha ma hma; simp; omega
        · intro x y hx hy m' hm'
          rcases Finset.mem_union.mp (support_add hm') with hmx | hmy
          · exact hx m' hmx
          · exact hy m' hmy
    intro P hP; rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hsplit : monomial m (P.coeff m) = C (P.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]
    rw [hsplit, mul_assoc]; refine Ideal.mul_mem_left _ _ ?_
    by_cases hm1 : m 1 = 0
    · have hle := h0_mem k P hP m hm; rw [hm1, add_zero] at hle; rw [hm1, pow_zero, mul_one,
        ← Nat.sub_add_cancel hle, pow_add]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hm1; rw [hb, pow_succ]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have hmap_span : Ideal.map
      (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)))
      (Ideal.span {X 1, X 0 ^ k}) =
      Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) (X 1),
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt 0)) (X 0 ^ k)} := by
    rw [Ideal.map_span, Set.image_pair]
  have e2 : localQuotient (X 1 - Φ) (X 0 ^ k) 0 ≃ₐ[ℂ] localQuotient (X 1) (X 0 ^ k) 0 := by
    have heq := localQuotientEquivOfAlgEquiv sh hsh_max (X 1 - Φ) (X 0 ^ k)
    rwa [hsh_X1Φ, hsh_X0k] at heq
  have e3 : (MvPolynomial (Fin 2) ℂ ⧸
        (Ideal.span {X 1, X 0 ^ k} : Ideal (MvPolynomial (Fin 2) ℂ))) ≃ₐ[ℂ]
      localQuotient (X 1) (X 0 ^ k) 0 := by
    have heq := quotientEquivLocQuotient 0 k (Ideal.span {X 1, X 0 ^ k}) hmax_le
    rwa [hmap_span] at heq
  exact e3.trans e2.symm

private theorem X_pow_dvd_of_natCast_le_order (p : Polynomial ℂ) (n : ℕ)
    (han : AnalyticAt ℝ (fun x : ℝ ↦ p.eval (x : ℂ)) 0)
    (hle : (n : ℕ∞) ≤ analyticOrderAt (fun x : ℝ ↦ p.eval (x : ℂ)) 0) :
    Polynomial.X ^ n ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]; intro j hj
  have hderiv0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hle j hj
  rw [iteratedDeriv_eval_polynomial_real] at hderiv0
  exact (mul_eq_zero.mp hderiv0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

private theorem localMult_eq_analyticOrderNatAt_origin_one {F G : MvPolynomial (Fin 2) ℂ}
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (_hpF : eval 0 F = 0) (hpF1 : eval 0 (pderiv 1 F) ≠ 0)
    (hγ : AnalyticAt ℝ γ t₀) (hγ0 : γ t₀ = (0, 0)) (hγ' : deriv γ t₀ ≠ 0)
    (hγF : ∀ᶠ t in 𝓝 t₀, eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] F = 0)
    (hγG : 1 ≤ analyticOrderNatAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀) :
    FiniteDimensional ℂ (localQuotient F G 0) ∧
      localMult F G 0 =
        analyticOrderNatAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀ := by
  let γ₁ : ℝ → ℝ := fun t ↦ (γ t).1
  let γ₂ : ℝ → ℝ := fun t ↦ (γ t).2
  have hγ1 : AnalyticAt ℝ γ₁ t₀ := analyticAt_fst.comp hγ
  have hγ2 : AnalyticAt ℝ γ₂ t₀ := analyticAt_snd.comp hγ
  have hγ1_0 : γ₁ t₀ = 0 := congrArg Prod.fst hγ0
  have hγ2_0 : γ₂ t₀ = 0 := congrArg Prod.snd hγ0
  have hderiv_pair : deriv γ t₀ = (deriv γ₁ t₀, deriv γ₂ t₀) :=
    deriv_pair hγ1.differentiableAt hγ2.differentiableAt
  have hγ1' : deriv γ₁ t₀ ≠ 0 := by
    intro hzero
    have hγ2' : deriv γ₂ t₀ ≠ 0 := fun h2 ↦ hγ' (by rw [hderiv_pair, hzero, h2]; rfl)
    have hd_comp : HasDerivAt (fun t ↦ eval ![(γ₁ t : ℂ), (γ₂ t : ℂ)] F)
        (eval 0 (pderiv 0 F) * ((deriv γ₁ t₀ : ℝ) : ℂ) +
          eval 0 (pderiv 1 F) * ((deriv γ₂ t₀ : ℝ) : ℂ)) t₀ := by
      have hev0 : ![(γ₁ t₀ : ℂ), (γ₂ t₀ : ℂ)] = 0 := by
        ext i; fin_cases i <;> simp [hγ1_0, hγ2_0]
      rw [← hev0]
      have hcr1 : HasDerivAt (fun t ↦ (γ₁ t : ℂ)) ((deriv γ₁ t₀ : ℝ) : ℂ) t₀ := by
        simpa only [Complex.real_smul, mul_one] using
          (hγ1.differentiableAt (x := t₀)).hasDerivAt.smul_const (1 : ℂ)
      have hcr2 : HasDerivAt (fun t ↦ (γ₂ t : ℂ)) ((deriv γ₂ t₀ : ℝ) : ℂ) t₀ := by
        simpa only [Complex.real_smul, mul_one] using
          (hγ2.differentiableAt (x := t₀)).hasDerivAt.smul_const (1 : ℂ)
      exact hasDerivAt_eval_comp hcr1 hcr2
    have hd_zero : deriv (fun t ↦ eval ![(γ₁ t : ℂ), (γ₂ t : ℂ)] F) t₀ = 0 := by
      rw [EventuallyEq.deriv_eq (by filter_upwards [hγF] with t ht; exact ht), deriv_const]
    rw [hd_comp.deriv, hzero, Complex.ofReal_zero, mul_zero, zero_add] at hd_zero
    exact hpF1 ((mul_eq_zero.mp hd_zero).resolve_right (Complex.ofReal_ne_zero.mpr hγ2'))
  let ψ : ℝ → ℝ := hγ1.hasStrictDerivAt.localInverse γ₁ (deriv γ₁ t₀) t₀ hγ1'
  have hψ : AnalyticAt ℝ ψ 0 := by simpa [ψ, hγ1_0] using hγ1.analyticAt_localInverse hγ1'
  have hψ0 : ψ 0 = t₀ := by
    simpa [ψ, hγ1_0] using HasStrictFDerivAt.localInverse_apply_image
      (hγ1.hasStrictDerivAt.hasStrictFDerivAt_equiv hγ1')
  have hψ_right : ∀ᶠ x in 𝓝 (0 : ℝ), γ₁ (ψ x) = x := by
    simpa [ψ, hγ1_0] using HasStrictFDerivAt.eventually_right_inverse
      (hγ1.hasStrictDerivAt.hasStrictFDerivAt_equiv hγ1')
  have hψ' : deriv ψ 0 ≠ 0 := by
    have hstrict : HasStrictDerivAt ψ (deriv γ₁ t₀)⁻¹ 0 := by
      simpa [ψ, hγ1_0] using HasStrictDerivAt.to_localInverse (hγ1.hasStrictDerivAt) hγ1'
    rw [hstrict.hasDerivAt.deriv]; exact inv_ne_zero hγ1'
  let y : ℝ → ℝ := γ₂ ∘ ψ
  have hy : AnalyticAt ℝ y 0 := hγ2.comp_of_eq hψ hψ0
  have hy0 : y 0 = 0 := by simp [y, hψ0, hγ2_0]
  have hγF0 : ∀ᶠ t in 𝓝 (ψ 0), eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] F = 0 := hψ0 ▸ hγF
  have hyF : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), eval ![(x : ℂ), (y x : ℂ)] F = 0 := by
    filter_upwards [hψ_right, hψ.continuousAt.eventually hγF0] with x hx1 hxF
    change eval ![(γ₁ (ψ x) : ℂ), (γ₂ (ψ x) : ℂ)] F = 0 at hxF
    rw [hx1] at hxF; exact hxF
  set k := analyticOrderNatAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀
  have hk_ne_top :
      analyticOrderAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀ ≠ ⊤ := by
    intro htop
    have hk0 : k = 0 := by dsimp [k, analyticOrderNatAt]; rw [htop]; rfl
    omega
  have hyG_order : analyticOrderAt (fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] G) 0 = k := by
    have hcomp : analyticOrderAt (fun x : ℝ ↦ eval ![(γ₁ (ψ x) : ℂ), (γ₂ (ψ x) : ℂ)] G) 0 =
        analyticOrderAt (fun t : ℝ ↦ eval ![(γ₁ t : ℂ), (γ₂ t : ℂ)] G) t₀ := by
      have := analyticOrderAt_comp_of_deriv_ne_zero
        (f := fun t : ℝ ↦ eval ![(γ₁ t : ℂ), (γ₂ t : ℂ)] G) hψ hψ'
      rwa [hψ0] at this
    rw [← Nat.cast_analyticOrderNatAt hk_ne_top] at hcomp; rw [← hcomp]
    exact analyticOrderAt_congr (by filter_upwards [hψ_right] with x hx1; simp [y, hx1])
  obtain ⟨Ry, hRy, hy_taylor⟩ := hy.exists_eventuallyEq_sum_add_pow_mul (k + 1)
  let c : ℕ → ℝ := fun i ↦ iteratedDeriv i y 0 / i.factorial
  let φFun : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (k + 1), c i * x ^ i
  let φ : Polynomial ℂ :=
    ∑ i ∈ Finset.range (k + 1), Polynomial.C ((c i : ℝ) : ℂ) * Polynomial.X ^ i
  have hφ_eval : ∀ x : ℝ, (φFun x : ℂ) = φ.eval (x : ℂ) := fun x ↦ by
    rw [eval_sum_C_mul_X_pow]
    simp only [φFun, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  have hφ0 : φ.eval 0 = 0 := by
    have h0 : φFun 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases i with _ | i <;> simp [c, hy0, zero_pow]
    rw [← Complex.ofReal_zero, ← hφ_eval 0, h0, Complex.ofReal_zero]
  have hφFun : AnalyticAt ℝ φFun 0 := by fun_prop
  have hy_sub_φ : ∀ᶠ x in 𝓝 (0 : ℝ), y x - φFun x = x ^ (k + 1) * Ry x := by
    filter_upwards [hy_taylor] with x hx
    have hsum : (∑ i ∈ Finset.range (k + 1), (x ^ i / i.factorial) • iteratedDeriv i y 0) =
        φFun x := Finset.sum_congr rfl fun i _ ↦ by simp only [c, smul_eq_mul]; ring
    rw [hsum] at hx; linear_combination hx
  let Φ : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) φ
  let substX1 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then X 0 else Φ)
  let toUniv : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else φ)
  have htoUniv_eval : ∀ (P : MvPolynomial (Fin 2) ℂ) (x : ℝ),
      (toUniv P).eval (x : ℂ) = eval ![(x : ℂ), (φFun x : ℂ)] P := by
    intro P x; induction P using MvPolynomial.induction_on with
    | C a => simp [toUniv]
    | add A B hA hB => simp [map_add, hA, hB]
    | mul_X A i hA => fin_cases i <;> simp [toUniv, map_mul, hA, hφ_eval]
  have htoUniv_aeval : ∀ P : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (toUniv P) = substX1 P := by
    intro P; induction P using MvPolynomial.induction_on with
    | C a => simp [toUniv, substX1]
    | add A B hA hB => simp [map_add, hA, hB]
    | mul_X A i hA => fin_cases i <;> simp [toUniv, substX1, map_mul, hA, Φ]
  have han_univ : ∀ P : MvPolynomial (Fin 2) ℂ,
      AnalyticAt ℝ (fun x : ℝ ↦ (toUniv P).eval (x : ℂ)) 0 := fun P ↦ by
    simp_rw [htoUniv_eval]; exact analyticAt_eval_real_comp P analyticAt_id hφFun
  have horder_diff : ∀ P : MvPolynomial (Fin 2) ℂ,
      ((k + 1 : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] P -
          (toUniv P).eval (x : ℂ)) 0 := by
    intro P; obtain ⟨HP, hHP, eqP⟩ := exists_analytic_diff_mul P hy hφFun
    have han_diff : AnalyticAt ℝ
        (fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] P - (toUniv P).eval (x : ℂ)) 0 :=
      (analyticAt_eval_real_comp P analyticAt_id hy).sub (han_univ P)
    rw [natCast_le_analyticOrderAt han_diff]
    refine ⟨fun x : ℝ ↦ ((Ry x : ℝ) : ℂ) * HP x, (analyticAt_ofReal_comp hRy).mul hHP, ?_⟩
    filter_upwards [hy_sub_φ] with x hx
    rw [htoUniv_eval, eqP x, hx, Complex.ofReal_mul, Complex.ofReal_pow, sub_zero,
      Complex.real_smul, Complex.ofReal_pow, mul_assoc]
  have hdvd_F : Polynomial.X ^ (k + 1) ∣ toUniv F := by
    refine X_pow_dvd_of_natCast_le_order (toUniv F) (k + 1) (han_univ F) ?_
    have hcongr : (fun x : ℝ ↦ (toUniv F).eval (x : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
        -(fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] F - (toUniv F).eval (x : ℂ)) := by
      filter_upwards [hyF] with x hx; simp [hx]
    rw [analyticOrderAt_congr hcongr, analyticOrderAt_neg]; exact horder_diff F
  rcases hdvd_F with ⟨rF_poly, hrF_poly⟩
  obtain ⟨QF, hQF⟩ := dvd_sub_substX1 Φ F
  have hF_decomp : F = (X 1 - Φ) * QF +
      X 0 ^ (k + 1) * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) rF_poly := by
    have hsub : substX1 F =
        X 0 ^ (k + 1) * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) rF_poly := by
      rw [← htoUniv_aeval, hrF_poly, map_mul, map_pow, Polynomial.aeval_X]
    linear_combination hQF + hsub
  have horder_G : analyticOrderAt (fun x : ℝ ↦ (toUniv G).eval (x : ℂ)) 0 = k := by
    have hfun : (fun x : ℝ ↦ (toUniv G).eval (x : ℂ)) =
        (fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] G) +
          (fun x : ℝ ↦ -(eval ![(x : ℂ), (y x : ℂ)] G - (toUniv G).eval (x : ℂ))) := by
      ext x; dsimp; ring
    rw [hfun]
    have hlt : analyticOrderAt (fun x : ℝ ↦ eval ![(x : ℂ), (y x : ℂ)] G) 0 <
        analyticOrderAt (fun x : ℝ ↦ -(eval ![(x : ℂ), (y x : ℂ)] G -
          (toUniv G).eval (x : ℂ))) 0 := by
      rw [hyG_order, ← Pi.neg_def, analyticOrderAt_neg]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) (horder_diff G)
    rw [analyticOrderAt_add_eq_left_of_lt hlt, hyG_order]
  have hdvd_G : Polynomial.X ^ k ∣ toUniv G :=
    X_pow_dvd_of_natCast_le_order (toUniv G) k (han_univ G) (le_of_eq horder_G.symm)
  rcases hdvd_G with ⟨uG_poly, huG_poly⟩
  obtain ⟨QG, hQG⟩ := dvd_sub_substX1 Φ G
  have hG_decomp : G = (X 1 - Φ) * QG +
      X 0 ^ k * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) uG_poly := by
    have hsub : substX1 G =
        X 0 ^ k * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) uG_poly := by
      rw [← htoUniv_aeval, huG_poly, map_mul, map_pow, Polynomial.aeval_X]
    linear_combination hQG + hsub
  have hΦ0 : eval 0 Φ = 0 := by rw [eval_zero_aeval_X_zero φ, hφ0]
  have hQF_ne : eval 0 QF ≠ 0 :=
    eval_zero_QF_ne_zero hF_decomp hpF1 hΦ0 (pderiv_one_aeval_X_zero φ)
  have hUG_ne : eval 0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) uG_poly) ≠ 0 := by
    rw [eval_zero_aeval_X_zero uG_poly, ← Polynomial.coeff_zero_eq_eval_zero]
    have hcoeff : uG_poly.coeff 0 = (toUniv G).coeff k := by
      rw [huG_poly, Polynomial.coeff_X_pow_mul']
      simp
    rw [hcoeff]
    have hGk := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (han_univ G)).mp horder_G).2
    rw [iteratedDeriv_eval_polynomial_real] at hGk
    exact right_ne_zero_of_mul hGk
  have hspan_eq := span_eq_shear_of_decomp F G Φ QF _ QG _ k hF_decomp hG_decomp hQF_ne hUG_ne
  let eTotal := (localQuotient_shear_axis_equiv k Φ hΦ0 (aeval_shear_aeval_X_zero Φ φ)).trans
    (localQuotientEquivOfIdealEq hspan_eq).symm
  have := (axisQuotientBasis k).finiteDimensional_of_finite
  refine ⟨Module.Finite.equiv eTotal.toLinearEquiv, ?_⟩
  rw [localMult_def, ← eTotal.toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (axisQuotientBasis k), Fintype.card_fin]

private theorem localMult_eq_analyticOrderNatAt_origin {F G : MvPolynomial (Fin 2) ℂ}
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hpF : eval 0 F = 0)
    (hgrad : eval 0 (pderiv 0 F) ≠ 0 ∨ eval 0 (pderiv 1 F) ≠ 0)
    (hγ : AnalyticAt ℝ γ t₀) (hγ0 : γ t₀ = (0, 0)) (hγ' : deriv γ t₀ ≠ 0)
    (hγF : ∀ᶠ t in 𝓝 t₀, eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] F = 0)
    (hγG : 1 ≤ analyticOrderNatAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀) :
    FiniteDimensional ℂ (localQuotient F G 0) ∧
      localMult F G 0 =
        analyticOrderNatAt (fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G) t₀ := by
  rcases hgrad with h0 | h1
  · let γs : ℝ → ℝ × ℝ := fun t ↦ ((γ t).2, (γ t).1)
    have hγs : AnalyticAt ℝ γs t₀ := (analyticAt_snd.comp hγ).prod (analyticAt_fst.comp hγ)
    have hγs0 : γs t₀ = (0, 0) := by
      simp [γs, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0]
    have hγs' : deriv γs t₀ ≠ 0 := by
      have hd0 : deriv γ t₀ =
          (deriv (fun t ↦ (γ t).1) t₀, deriv (fun t ↦ (γ t).2) t₀) :=
        deriv_pair (analyticAt_fst.comp hγ).differentiableAt
          (analyticAt_snd.comp hγ).differentiableAt
      have hds : deriv γs t₀ =
          (deriv (fun t ↦ (γ t).2) t₀, deriv (fun t ↦ (γ t).1) t₀) :=
        deriv_pair (analyticAt_snd.comp hγ).differentiableAt
          (analyticAt_fst.comp hγ).differentiableAt
      rw [hds]
      intro hzero; apply hγ'
      rw [hd0]
      exact Prod.ext (Prod.ext_iff.mp hzero).2 (Prod.ext_iff.mp hzero).1
    have heval_swap : ∀ (P : MvPolynomial (Fin 2) ℂ) (t : ℝ),
        eval ![((γs t).1 : ℂ), ((γs t).2 : ℂ)] (swapEquiv P) =
          eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] P := by
      intro P t; rw [swapEquiv_apply, eval_rename]
      have hvec : (![((γs t).1 : ℂ), ((γs t).2 : ℂ)] ∘ Equiv.swap (0 : Fin 2) 1) =
          ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] := by ext i; fin_cases i <;> rfl
      rw [hvec]
    have hγsF : ∀ᶠ t in 𝓝 t₀, eval ![((γs t).1 : ℂ), ((γs t).2 : ℂ)] (swapEquiv F) = 0 := by
      filter_upwards [hγF] with t ht; rwa [heval_swap]
    have hγsG_eq : (fun t ↦ eval ![((γs t).1 : ℂ), ((γs t).2 : ℂ)] (swapEquiv G)) =
        fun t ↦ eval ![((γ t).1 : ℂ), ((γ t).2 : ℂ)] G := funext (heval_swap G)
    have h0swap : ((0 : Fin 2 → ℂ) ∘ Equiv.swap (0 : Fin 2) 1) = 0 := by ext i; rfl
    have hpFs : eval 0 (swapEquiv F) = 0 := by
      rw [swapEquiv_apply, eval_rename, h0swap, hpF]
    have hpFs1 : eval 0 (pderiv 1 (swapEquiv F)) ≠ 0 := by
      rw [pderiv_one_swapEquiv, swapEquiv_apply, eval_rename, h0swap]; exact h0
    have hswap_max : Ideal.map (swapEquiv : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
        (maxIdealAt 0) = maxIdealAt 0 := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
      · rw [maxIdealAt_def, Ideal.span_le]
        rintro y (rfl | rfl)
        · change swapEquiv (X 0 - C ((0 : Fin 2 → ℂ) 0)) ∈ maxIdealAt 0
          rw [mem_maxIdealAt_iff, swapEquiv_apply, eval_rename, h0swap]; simp
        · change swapEquiv (X 1 - C ((0 : Fin 2 → ℂ) 1)) ∈ maxIdealAt 0
          rw [mem_maxIdealAt_iff, swapEquiv_apply, eval_rename, h0swap]; simp
      · rw [maxIdealAt_def, Ideal.span_le]
        rintro y (rfl | rfl)
        · have h1mem : X 1 - C ((0 : Fin 2 → ℂ) 1) ∈ maxIdealAt 0 := by
            rw [mem_maxIdealAt_iff]; simp
          have himg := Ideal.mem_map_of_mem
            (swapEquiv : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) h1mem
          have hs : (swapEquiv : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
              (X 1 - C ((0 : Fin 2 → ℂ) 1)) = X 0 - C ((0 : Fin 2 → ℂ) 0) := by
            simp [swapEquiv_apply]
          rwa [hs] at himg
        · have h0mem : X 0 - C ((0 : Fin 2 → ℂ) 0) ∈ maxIdealAt 0 := by
            rw [mem_maxIdealAt_iff]; simp
          have himg := Ideal.mem_map_of_mem
            (swapEquiv : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ) h0mem
          have hs : (swapEquiv : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
              (X 0 - C ((0 : Fin 2 → ℂ) 0)) = X 1 - C ((0 : Fin 2 → ℂ) 1) := by
            simp [swapEquiv_apply]
          rwa [hs] at himg
    have hres := localMult_eq_analyticOrderNatAt_origin_one hpFs hpFs1 hγs hγs0 hγs' hγsF
      (hγsG_eq ▸ hγG)
    have heq := (localQuotientEquivOfAlgEquiv swapEquiv hswap_max F G).toLinearEquiv
    have : FiniteDimensional ℂ (localQuotient (swapEquiv F) (swapEquiv G) 0) := hres.1
    refine ⟨Module.Finite.equiv heq.symm, ?_⟩
    rw [localMult_def, heq.finrank_eq, ← localMult_def, hres.2, hγsG_eq]
  · exact localMult_eq_analyticOrderNatAt_origin_one hpF h1 hγ hγ0 hγ' hγF hγG

/-- Along a regular real-analytic branch `γ` of `{F = 0}` through a smooth real point `z₀`,
the local intersection multiplicity `localMult F G p` equals the univariate analytic vanishing
order of `G ∘ γ` at `t₀`. -/
theorem localMult_eq_analyticOrderNatAt {F G : MvPolynomial (Fin 2) ℂ} {z₀ : ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hpF : eval (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) F = 0)
    (hgrad : eval (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) (pderiv 0 F) ≠ 0 ∨
      eval (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) (pderiv 1 F) ≠ 0)
    (hγ : AnalyticAt ℝ γ t₀) (hγ0 : γ t₀ = z₀) (hγ' : deriv γ t₀ ≠ 0)
    (hγF : ∀ᶠ t in 𝓝 t₀,
      eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ)) F = 0)
    (hγG : 1 ≤ analyticOrderNatAt
      (fun t ↦ eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ)) G) t₀) :
    FiniteDimensional ℂ
      (localQuotient F G (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ))) ∧
      localMult F G (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) =
        analyticOrderNatAt
          (fun t ↦ eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ)) G) t₀ := by
  let p : Fin 2 → ℂ := fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)
  let γ₀ : ℝ → ℝ × ℝ := fun t ↦ ((γ t).1 - z₀.1, (γ t).2 - z₀.2)
  have hγ₀ : AnalyticAt ℝ γ₀ t₀ :=
    ((analyticAt_fst.comp hγ).sub analyticAt_const).prod
      ((analyticAt_snd.comp hγ).sub analyticAt_const)
  have hγ₀_0 : γ₀ t₀ = (0, 0) := by simp [γ₀, hγ0]
  have hγ₀' : deriv γ₀ t₀ ≠ 0 := by
    have hd1 : deriv (fun t ↦ (γ t).1 - z₀.1) t₀ = deriv (fun t ↦ (γ t).1) t₀ :=
      (((analyticAt_fst.comp hγ).differentiableAt.hasDerivAt).sub_const z₀.1).deriv
    have hd2 : deriv (fun t ↦ (γ t).2 - z₀.2) t₀ = deriv (fun t ↦ (γ t).2) t₀ :=
      (((analyticAt_snd.comp hγ).differentiableAt.hasDerivAt).sub_const z₀.2).deriv
    have hd_orig : deriv γ t₀ = (deriv (fun t ↦ (γ t).1) t₀, deriv (fun t ↦ (γ t).2) t₀) :=
      deriv_pair (analyticAt_fst.comp hγ).differentiableAt
        (analyticAt_snd.comp hγ).differentiableAt
    have hd_sub : deriv γ₀ t₀ =
        (deriv (fun t ↦ (γ t).1 - z₀.1) t₀, deriv (fun t ↦ (γ t).2 - z₀.2) t₀) :=
      deriv_pair ((analyticAt_fst.comp hγ).differentiableAt.sub_const z₀.1)
        ((analyticAt_snd.comp hγ).differentiableAt.sub_const z₀.2)
    rw [hd_sub, hd1, hd2, ← hd_orig]
    exact hγ'
  have hev_shift : ∀ (P : MvPolynomial (Fin 2) ℂ) (t : ℝ),
      eval ![((γ₀ t).1 : ℂ), ((γ₀ t).2 : ℂ)] (shiftEquiv p P) =
        eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ)) P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C a => rw [shiftEquiv_C, eval_C, eval_C]
    | add A B hA hB => rw [map_add, map_add, map_add, hA, hB]
    | mul_X A i hA =>
      simp only [map_mul, shiftEquiv_X, map_add, eval_C, eval_X, hA]
      fin_cases i <;> simp [γ₀, p]
  have hpF0 : eval 0 (shiftEquiv p F) = 0 := by rw [eval_zero_shiftEquiv]; exact hpF
  have hgrad0 : eval 0 (pderiv 0 (shiftEquiv p F)) ≠ 0 ∨
      eval 0 (pderiv 1 (shiftEquiv p F)) ≠ 0 := by
    rw [pderiv_shiftEquiv, pderiv_shiftEquiv, eval_zero_shiftEquiv, eval_zero_shiftEquiv]
    exact hgrad
  have hγ₀F : ∀ᶠ t in 𝓝 t₀, eval ![((γ₀ t).1 : ℂ), ((γ₀ t).2 : ℂ)] (shiftEquiv p F) = 0 := by
    filter_upwards [hγF] with t ht; rwa [hev_shift]
  have hγ₀G_eq : (fun t ↦ eval ![((γ₀ t).1 : ℂ), ((γ₀ t).2 : ℂ)] (shiftEquiv p G)) =
      fun t ↦ eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ)) G :=
    funext (hev_shift G)
  have hres := localMult_eq_analyticOrderNatAt_origin hpF0 hgrad0 hγ₀ hγ₀_0 hγ₀' hγ₀F
    (hγ₀G_eq ▸ hγG)
  have hmax0 : Ideal.map (shiftEquiv p : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (maxIdealAt p) = maxIdealAt 0 := by
    rw [map_shiftEquiv_maxIdealAt, maxIdealAt_def]; simp
  have heq := (localQuotientEquivOfAlgEquiv (shiftEquiv p) hmax0 F G).toLinearEquiv
  have : FiniteDimensional ℂ (localQuotient (shiftEquiv p F) (shiftEquiv p G) 0) := hres.1
  refine ⟨Module.Finite.equiv heq.symm, ?_⟩
  rw [localMult_def, heq.finrank_eq, ← localMult_def, hres.2, hγ₀G_eq]

/-- Replacing `RPoly` by `RTildePoly = RPoly - qBoundPoly * QPoly` preserves local intersection
multiplicity with `QPoly` at every real point. -/
theorem localMult_real_eq_of_sub_mul (θ : ChargeParams ℝ) (z₀ : ℝ × ℝ) :
    localMult (QPoly θ.toComplex) (RPoly θ.toComplex)
      (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) =
      localMult (QPoly θ.toComplex) (RTildePoly θ.toComplex)
        (fun i : Fin 2 ↦ ((![z₀.1, z₀.2] i : ℝ) : ℂ)) := by
  rw [RTildePoly_eq θ.toComplex]
  exact (localMult_eq_of_sub_mul (QPoly θ.toComplex) (RPoly θ.toComplex)
    (qBoundPoly θ.toComplex) _).symm

end Papers.arxiv_2607_28785

end

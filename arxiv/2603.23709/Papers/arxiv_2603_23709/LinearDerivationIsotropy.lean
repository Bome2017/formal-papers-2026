module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23709.Preliminaries

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import Mathlib.Tactic.Ring

/-!
# Isotropy Groups of Linear Locally Finite Derivations on $\mathbb{K}[X,Y]$

Section 3 (Remark 3.5 and Theorems 3.6–3.8) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- **Jordan conjugation (`Remark \ref{obslinear}`)**:
  - `linearDeriv_isotropySubgroup_conj`: every linear derivation reduces under linear conjugation
    to diagonal or upper-Jordan normal form with conjugated isotropy subgroup.
- **Normal Form 4a (`Theorem \ref{th3.6}`)**:
  - `mem_isotropySubgroup_scalarDeriv_iff`:
    for `D = a X_0 ∂_0 + a X_1 ∂_1` (`a ≠ 0`), `Aut(K[X_0, X_1])_D = GL_2(K)`.
- **Normal Form 4b (`Theorem \ref{th3.7}`, Errata #2)**:
  - `th37_counterexample` and `th37_literal_disproof` (over `ℂ`): at `a = 1, b = 2`,
    `(X_0, X_1 + X_0^2)` commutes with `X_0 ∂_0 + 2 X_1 ∂_1`, refuting the literal theorem
    statement without non-resonance.
  - `mem_isotropySubgroup_diagDeriv_nonresonant_iff`:
    sharp characterization under non-resonance `∀ m : ℕ, 2 ≤ m → b ≠ (m : K) * a ∧ a ≠ (m : K) * b`.
  - `mem_isotropySubgroup_diagDeriv_resonant_right_iff`,
    `mem_isotropySubgroup_diagDeriv_resonant_left_iff`:
    complete isotropy groups in the positive-integer resonant cases `b = m a` and `a = m b`.
- **Normal Form 4c (`Theorem \ref{th3.8}`)**:
  - `mem_isotropySubgroup_jordanDeriv_iff`:
    for `D = (a X_0 + X_1) ∂_0 + a X_1 ∂_1` (`a ≠ 0`),
    `Aut(K[X_0, X_1])_D = { (α X_0 + β X_1, α X_1) }`.

## Main declarations

- `Papers.arxiv_2603_23709.linearDeriv_isotropySubgroup_conj`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_scalarDeriv_iff`
- `Papers.arxiv_2603_23709.th37_counterexample`
- `Papers.arxiv_2603_23709.th37_literal_disproof`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_nonresonant_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_resonant_right_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagDeriv_resonant_left_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_jordanDeriv_iff`

## Formalization Notes

- **Errata #2 (`Theorem \ref{th3.7}`)**: missing positive-integer resonance exclusion `b = m a` /
  `a = m b` (`m ≥ 2`), disproved over `ℂ` and repaired across non-resonant and resonant regimes.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

variable {K : Type*} [Field K]

private lemma algEquiv_C_eq (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    ρ (C r) = C r := by
  rw [← algebraMap_eq, ρ.commutes, algebraMap_eq]

private lemma deriv_C_eq_zero
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (r : K) :
    D (C r) = 0 := by
  rw [← algebraMap_eq, D.map_algebraMap]

private lemma plane_poly_of_support_two (p : MvPolynomial (Fin 2) K)
    {d₁ d₂ : Fin 2 →₀ ℕ} (hne : d₁ ≠ d₂) (hp : ∀ d ∈ p.support, d = d₁ ∨ d = d₂) :
    p = C (p.coeff d₁) * monomial d₁ 1 + C (p.coeff d₂) * monomial d₂ 1 := by
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
    coeff_C_mul, coeff_monomial]
  by_cases h1 : d = d₁
  · subst h1; simp [hne.symm]
  · by_cases h2 : d = d₂
    · subst h2; simp [hne]
    · have hnot : d ∉ p.support := fun hm ↦ (hp d hm).elim h1 h2
      simp [notMem_support_iff.mp hnot, Ne.symm h1, Ne.symm h2]

private lemma eq_C_mul_X_of_support_eq (p : MvPolynomial (Fin 2) K) (j : Fin 2)
    (hp : ∀ d ∈ p.support, d = Finsupp.single j 1) :
    p = C (p.coeff (Finsupp.single j 1)) * X j := by
  ext d
  rw [coeff_C_mul, coeff_X]
  by_cases hd : d = Finsupp.single j 1
  · subst hd; simp
  · have hnot : d ∉ p.support := fun hm ↦ hd (hp d hm)
    simp [notMem_support_iff.mp hnot, Ne.symm hd]

private lemma aeval_monomial_u_injective {p q : ℕ} (hp : 1 ≤ p) :
    Function.Injective
      (Polynomial.aeval (R := K) ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ p * X 1 ^ q)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
    MvPolynomial.aeval ![Polynomial.X, (1 : K[X])]
  have hev : Polynomial.aeval (Polynomial.X ^ p : K[X]) P = 0 := by
    have h := congrArg ev hP
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
    simpa [ev] using h
  have hcomp : P.comp (Polynomial.X ^ p) = 0 := by
    rw [Polynomial.comp, Polynomial.eval₂_eq_eval_map]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hev
  have hdeg : (P.comp (Polynomial.X ^ p)).natDegree = P.natDegree * p := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  rw [hcomp, Polynomial.natDegree_zero] at hdeg
  have hPdeg0 : P.natDegree = 0 := (Nat.mul_eq_zero.mp hdeg.symm).resolve_right (by omega)
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hPdeg0
  rw [← hc, Polynomial.C_comp] at hcomp
  exact hP0 (by rw [← hc, hcomp])

end Helpers

/-! ### 0. Jordan normal form conjugation (`Remark \ref{obslinear}`) -/

section RemarkObsLinear

/-- **Remark**: every linear derivation conjugates to a diagonal or
upper-Jordan normal form with conjugated isotropy subgroup. -/
theorem linearDeriv_isotropySubgroup_conj {K : Type*} [Field K] [IsAlgClosed K] (a b c d : K) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      (∃ lam₁ lam₂ : K,
        (linearDeriv a b c d).conjAlgEquiv φ = linearDeriv lam₁ 0 0 lam₂ ∧
          ∀ ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
            φ * ψ * φ⁻¹ ∈ (linearDeriv lam₁ 0 0 lam₂).isotropySubgroup ↔
              ψ ∈ (linearDeriv a b c d).isotropySubgroup) ∨
      (∃ lam : K,
        (linearDeriv a b c d).conjAlgEquiv φ = linearDeriv lam 1 0 lam ∧
          ∀ ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
            φ * ψ * φ⁻¹ ∈ (linearDeriv lam 1 0 lam).isotropySubgroup ↔
              ψ ∈ (linearDeriv a b c d).isotropySubgroup) := by
  obtain ⟨φ, ⟨lam₁, lam₂, h⟩ | ⟨lam, h⟩⟩ := linearDeriv_exists_conj_jordan a b c d
  · refine ⟨φ, Or.inl ⟨lam₁, lam₂, h, fun ψ ↦ ?_⟩⟩
    rw [← h, Derivation.isotropySubgroup_conjAlgEquiv]
    change (linearDeriv a b c d).conjAlgEquiv (φ⁻¹ * (φ * ψ * φ⁻¹) * φ) =
        linearDeriv a b c d ↔ _
    rw [show φ⁻¹ * (φ * ψ * φ⁻¹) * φ = ψ by group]
    rfl
  · refine ⟨φ, Or.inr ⟨lam, h, fun ψ ↦ ?_⟩⟩
    rw [← h, Derivation.isotropySubgroup_conjAlgEquiv]
    change (linearDeriv a b c d).conjAlgEquiv (φ⁻¹ * (φ * ψ * φ⁻¹) * φ) =
        linearDeriv a b c d ↔ _
    rw [show φ⁻¹ * (φ * ψ * φ⁻¹) * φ = ψ by group]
    rfl

end RemarkObsLinear

/-! ### 1. Normal Form 4a: `a X_0 ∂_0 + a X_1 ∂_1` (`Theorem \ref{th3.6}`) -/

section Theorem36

/-- **Theorem 3.6**: for `D = a X_0 ∂_0 + a X_1 ∂_1` (`a ≠ 0`),
`Aut_K(K[X_0, X_1])_D = GL_2(K)`. -/
theorem mem_isotropySubgroup_scalarDeriv_iff {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      linearDeriv a 0 0 a
    ρ ∈ D.isotropySubgroup ↔
      ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
        ρ (X 0) = C α * X 0 + C β * X 1 ∧ ρ (X 1) = C γ * X 0 + C δ * X 1 := by
  intro D
  have hDX0 : D (X 0) = C a * X 0 := by simp [D]
  have hDX1 : D (X 1) = C a * X 1 := by simp [D]
  have hD_bivar : ∀ (p : MvPolynomial (Fin 2) K) (k : ℕ),
      (bivarEquiv K (D p)).coeff k =
        Polynomial.C a * Polynomial.X * ((bivarEquiv K p).coeff k).derivative +
          Polynomial.C (a * (k : K)) * (bivarEquiv K p).coeff k := fun p k ↦ by
    change (bivarEquiv K (linearDeriv a 0 0 a p)).coeff k = _
    rw [linearDeriv_apply]
    simp only [C_0, zero_mul, add_zero, zero_add]
    rw [← smul_eq_mul _ (MvPolynomial.pderiv (0 : Fin 2) p),
      ← smul_eq_mul _ (MvPolynomial.pderiv (1 : Fin 2) p),
      map_add, Polynomial.coeff_add, coeff_bivar_C_X_zero_pderiv_zero,
      coeff_bivar_C_X_one_pderiv_one, mul_comm (k : K) a]
  have hlin_of_eig : ∀ p : MvPolynomial (Fin 2) K, D p = C a * p →
      ∃ u v : K, p = C u * X 0 + C v * X 1 := by
    intro p hp
    let Q := bivarEquiv K p
    have hode : ∀ k : ℕ, Polynomial.C a * (Polynomial.X * (Q.coeff k).derivative +
        Polynomial.C ((k : K) - 1) * Q.coeff k) = 0 := fun k ↦ by
      have hc := congrArg (fun R : (K[X])[X] ↦ R.coeff k) (congrArg (bivarEquiv K) hp)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul] at hc
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, mul_sub, mul_one,
        Polynomial.C_sub, sub_mul]
      linear_combination hc
    have hinner : ∀ k : ℕ, Polynomial.X * (Q.coeff k).derivative =
        Polynomial.C (1 - (k : K)) * Q.coeff k := fun k ↦ by
      have h0 := (mul_eq_zero.mp (hode k)).resolve_left (Polynomial.C_ne_zero.mpr ha)
      rw [show (1 - (k : K)) = -((k : K) - 1) by ring, Polynomial.C_neg, neg_mul]
      exact eq_neg_of_add_eq_zero_left h0
    have hk0 : ∃ u : K, Q.coeff 0 = Polynomial.C u * Polynomial.X := by
      have h0 := hinner 0
      rw [Nat.cast_zero, sub_zero, Polynomial.C_1, one_mul] at h0
      exact eq_C_mul_X_of_X_mul_derivative_eq h0
    have hk1 : ∃ v : K, Q.coeff 1 = Polynomial.C v := by
      have h1 := hinner 1
      rw [Nat.cast_one, sub_self, Polynomial.C_0, zero_mul] at h1
      have hder := (mul_eq_zero.mp h1).resolve_left Polynomial.X_ne_zero
      obtain ⟨v, hv⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder)
      exact ⟨v, hv.symm⟩
    have hge2 : ∀ k : ℕ, 2 ≤ k → Q.coeff k = 0 := fun k hk ↦
      eq_zero_of_X_mul_derivative_eq_one_sub hk (hinner k)
    obtain ⟨u, hu⟩ := hk0
    obtain ⟨v, hv⟩ := hk1
    refine ⟨u, v, (bivarEquiv K).injective ?_⟩
    rw [map_add, bivarEquiv_C_mul, bivarEquiv_C_mul, bivarEquiv_X_zero, bivarEquiv_X_one]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rcases k with _ | _ | k
    · simp [Q, hu]
    · simp [Q, hv]
    · simp [Q, hge2 (k + 2) (by omega)]
  constructor
  · intro hρ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq] at hρ
    obtain ⟨α, β, h0⟩ := hlin_of_eig (ρ (X 0)) hρ.1.symm
    obtain ⟨γ, δ, h1⟩ := hlin_of_eig (ρ (X 1)) hρ.2.symm
    have hdet : α * δ - β * γ ≠ 0 := by
      intro hdet0
      have hzero : ρ (C δ * X 0 - C β * X 1) = 0 := by
        rw [map_sub, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq, h0, h1]
        have hlin : C δ * (C α * X 0 + C β * X 1) - C β * (C γ * X 0 + C δ * X 1) =
            C (α * δ - β * γ) * X (0 : Fin 2) := by
          simp only [map_sub C, C_mul]; ring
        rw [hlin, hdet0, C_0, zero_mul]
      have hinj := ρ.injective (hzero.trans (map_zero ρ).symm)
      have hδ0 : δ = 0 := by
        have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) hinj
        have hne : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := DFunLike.congr_fun h 1; simp at this
        simpa [coeff_C_mul, coeff_X, hne] using hc
      have hβ0 : β = 0 := by
        have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) hinj
        have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
          have := DFunLike.congr_fun h 0; simp at this
        simpa [coeff_C_mul, coeff_X, hne] using hc
      rw [hβ0, C_0, zero_mul, add_zero] at h0
      rw [hδ0, C_0, zero_mul, add_zero] at h1
      have hzero2 : ρ (C γ * X 0 - C α * X 1) = 0 := by
        rw [map_sub, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq, h0, h1]
        ring
      have hinj2 := ρ.injective (hzero2.trans (map_zero ρ).symm)
      have hα0 : α = 0 := by
        have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) hinj2
        have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
          have := DFunLike.congr_fun h 0; simp at this
        simpa [coeff_C_mul, coeff_X, hne] using hc
      rw [hα0, C_0, zero_mul] at h0
      exact X_ne_zero (0 : Fin 2) (ρ.injective (h0.trans (map_zero ρ).symm))
    exact ⟨α, β, γ, δ, hdet, h0, h1⟩
  · rintro ⟨α, β, γ, δ, _, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq, h0, h1]
    refine ⟨?_, ?_⟩
    · simp only [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_eq_mul, hDX0, hDX1]
      ring
    · simp only [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_eq_mul, hDX0, hDX1]
      ring

end Theorem36

/-! ### 2. Normal Form 4b: `a X_0 ∂_0 + b X_1 ∂_1` (`Theorem \ref{th3.7}`, Errata #2) -/

section Theorem37

/-- **Errata #2 counterexample (`Theorem \ref{th3.7}`)**: over `ℂ` (satisfying all standing
hypotheses), for `D = X_0 ∂_0 + 2 X_1 ∂_1` (`a = 1, b = 2`), the nonlinear shear
`ρ = (X_0, X_1 + X_0^2)` lies in `D.isotropySubgroup`, refuting the claim that
`Aut_ℂ(ℂ[X_0, X_1])_D = { (α X_0, β X_1) }` without non-resonance. -/
theorem th37_counterexample :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      linearDeriv (1 : ℂ) 0 0 2
    let ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) + X (0 : Fin 2) ^ 2])
        (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - X (0 : Fin 2) ^ 2])
        (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
        (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    ρ ∈ D.isotropySubgroup ∧
      ¬ ∃ α β : ℂˣ, ρ (X 0) = C (α : ℂ) * X 0 ∧ ρ (X 1) = C (β : ℂ) * X 1 := by
  intro D ρ
  constructor
  · rw [mem_isotropy_iff_generators]
    have hDX0 : D (X 0) = X 0 := by simp [D]
    have hDX1 : D (X 1) = C (2 : ℂ) * X 1 := by simp [D]
    have hρ0 : ρ (X 0) = X 0 := by simp [ρ]
    have hρ1 : ρ (X 1) = X 1 + X 0 ^ 2 := by simp [ρ]
    refine ⟨by rw [hDX0, hρ0, hDX0], ?_⟩
    rw [hDX1, map_mul, algEquiv_C_eq, hρ1, D.map_add, hDX1, Derivation.leibniz_pow, hDX0,
      nsmul_eq_mul, smul_eq_mul, pow_one,
      show (2 : ℕ) = (C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) from rfl]
    ring
  · rintro ⟨α, β, -, h1⟩
    have hρ1 : ρ (X 1) = X 1 + X 0 ^ 2 := by simp [ρ]
    rw [hρ1] at h1
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 2)) h1
    have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    have hx02 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 2) 1 := by
      rw [X_pow_eq_monomial]
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, hne01, hx02, coeff_monomial] at hc

/-- **Literal disproof of `Theorem \ref{th3.7}`**: over `ℂ` (satisfying `[Field ℂ]`,
`[IsAlgClosed ℂ]`, `[CharZero ℂ]`), the compiled statement claiming
`Aut_ℂ(ℂ[X_0, X_1])_D = { (α X_0, β X_1) }` for every `a ≠ b` in `ℂˣ` is false. -/
theorem th37_literal_disproof :
    ¬ (∀ (a b : ℂ), a ≠ 0 → b ≠ 0 → a ≠ b →
      ∀ (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
        ρ ∈ (linearDeriv a 0 0 b).isotropySubgroup ↔
          ∃ α β : ℂˣ, ρ (X 0) = C (α : ℂ) * X 0 ∧ ρ (X 1) = C (β : ℂ) * X 1) := by
  intro hclaim
  let ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) + X (0 : Fin 2) ^ 2])
      (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - X (0 : Fin 2) ^ 2])
      (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
      (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
  have h12 : (1 : ℂ) ≠ 2 := by norm_num
  have hiff := hclaim 1 2 one_ne_zero (by norm_num) h12 ρ
  exact th37_counterexample.2 (hiff.mp th37_counterexample.1)

private lemma support_mem_of_commute_diagDeriv {K : Type*} [Field K]
    {a b : K} (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D = linearDeriv a 0 0 b) {p : MvPolynomial (Fin 2) K} {lam : K}
    (hp : D p = C lam * p) {d : Fin 2 →₀ ℕ} (hd : d ∈ p.support) :
    (d 0 : K) * a + (d 1 : K) * b = lam := by
  classical
  have hc := congrArg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff d) hp
  have hDp_coeff : (D p).coeff d = ((d 0 : K) * a + (d 1 : K) * b) * p.coeff d := by
    rw [hD, linearDeriv_apply]
    simp only [C_0, zero_mul, add_zero, zero_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h0 : (C a * X (0 : Fin 2) * MvPolynomial.pderiv (0 : Fin 2) p).coeff d =
        (d 0 : K) * a * p.coeff d := by
      rw [mul_assoc, coeff_C_mul]
      by_cases hd0 : d 0 = 0
      · have hq0 : ∀ q : MvPolynomial (Fin 2) K, (X (0 : Fin 2) * q).coeff d = 0 := fun q ↦ by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hx
          have hne : Finsupp.single (0 : Fin 2) 1 ≠ x.1 := fun heq ↦ by
            have h0 := DFunLike.congr_fun hsum 0
            rw [← heq, Finsupp.add_apply, Finsupp.single_eq_same, hd0] at h0
            omega
          simp [coeff_X, hne]
        rw [hq0, mul_zero, hd0, Nat.cast_zero, zero_mul, zero_mul]
      · have hle : Finsupp.single (0 : Fin 2) 1 ≤ d := fun i ↦ by fin_cases i <;> simp; omega
        have hd_eq : Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single 0 1) = d :=
          add_tsub_cancel_of_le hle
        conv_lhs =>
          rw [← hd_eq, coeff_X_mul, coeff_pderiv, add_comm (d - Finsupp.single 0 1), hd_eq]
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
    have h1 : (C b * X (1 : Fin 2) * MvPolynomial.pderiv (1 : Fin 2) p).coeff d =
        (d 1 : K) * b * p.coeff d := by
      rw [mul_assoc, coeff_C_mul]
      by_cases hd1 : d 1 = 0
      · have hq0 : ∀ q : MvPolynomial (Fin 2) K, (X (1 : Fin 2) * q).coeff d = 0 := fun q ↦ by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hx
          have hne : Finsupp.single (1 : Fin 2) 1 ≠ x.1 := fun heq ↦ by
            have h1 := DFunLike.congr_fun hsum 1
            rw [← heq, Finsupp.add_apply, Finsupp.single_eq_same, hd1] at h1
            omega
          simp [coeff_X, hne]
        rw [hq0, mul_zero, hd1, Nat.cast_zero, zero_mul, zero_mul]
      · have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := fun i ↦ by fin_cases i <;> simp; omega
        have hd_eq : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d :=
          add_tsub_cancel_of_le hle
        conv_lhs =>
          rw [← hd_eq, coeff_X_mul, coeff_pderiv, add_comm (d - Finsupp.single 1 1), hd_eq]
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
    rw [h0, h1]
    ring
  rw [hDp_coeff, coeff_C_mul] at hc
  have hsub : ((d 0 : K) * a + (d 1 : K) * b - lam) * p.coeff d = 0 := by
    rw [sub_mul]; exact sub_eq_zero.mpr hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (mem_support_iff.mp hd))

private lemma diagDeriv_isotropy_neg_ratio_eq_diag {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (_hb : b ≠ 0)
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : p.Coprime q) (hrat : (p : K) * a + (q : K) * b = 0)
    (hρ : ρ ∈ (linearDeriv a 0 0 b).isotropySubgroup) :
    ∃ α β : Kˣ, ρ (X 0) = C (α : K) * X 0 ∧ ρ (X 1) = C (β : K) * X 1 := by
  classical
  let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) := linearDeriv a 0 0 b
  have hDX0 : D (X 0) = C a * X 0 := by simp [D]
  have hDX1 : D (X 1) = C b * X 1 := by simp [D]
  have hfactor : ∀ σ ∈ D.isotropySubgroup, ∃ (A B : K[X]),
      σ (X 0) = X 0 * Polynomial.aeval (R := K) (X (0 : Fin 2) ^ p * X 1 ^ q) A ∧
      σ (X 1) = X 1 * Polynomial.aeval (R := K) (X (0 : Fin 2) ^ p * X 1 ^ q) B := by
    intro σ hσ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq,
      algEquiv_C_eq] at hσ
    have h0_supp : ∀ d ∈ (σ (X 0)).support,
        1 ≤ d 0 ∧ p ∣ d 0 - 1 ∧ q ∣ d 1 ∧ (d 0 - 1) / p = d 1 / q := fun d hd ↦ by
      have hw := support_mem_of_commute_diagDeriv D rfl hσ.1.symm hd
      have hmul : ((((d 0 : ℤ) - 1) * (q : ℤ) - (d 1 : ℤ) * (p : ℤ) : ℤ) : K) * a = 0 := by
        have hqb : (q : K) * b = -((p : K) * a) := eq_neg_of_add_eq_zero_right hrat
        push_cast
        calc (((d 0 : K) - 1) * (q : K) - (d 1 : K) * (p : K)) * a =
              (q : K) * ((d 0 : K) * a - a) - (d 1 : K) * ((p : K) * a) := by ring
          _ = (q : K) * ((d 0 : K) * a + (d 1 : K) * b - a) := by
                rw [← neg_eq_iff_eq_neg.mpr hqb]; ring
          _ = 0 := by rw [hw, sub_self, mul_zero]
      have hint : ((d 0 : ℤ) - 1) * (q : ℤ) = (d 1 : ℤ) * (p : ℤ) := by
        have hz : ((((d 0 : ℤ) - 1) * (q : ℤ) - (d 1 : ℤ) * (p : ℤ) : ℤ) : K) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right ha
        exact sub_eq_zero.mp (by exact_mod_cast hz)
      have hd0 : 1 ≤ d 0 := by
        by_contra hlt
        have h0 : d 0 = 0 := by omega
        rw [h0] at hint
        have : (0 : ℤ) ≤ (d 1 : ℤ) * (p : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      have hnat : (d 0 - 1) * q = d 1 * p := by zify [hd0]; exact hint
      have hpd : p ∣ d 0 - 1 := hcop.dvd_of_dvd_mul_right ⟨d 1, hnat.trans (mul_comm _ _)⟩
      have hqd : q ∣ d 1 := hcop.symm.dvd_of_dvd_mul_right ⟨d 0 - 1, hnat.symm.trans (mul_comm _ _)⟩
      have hdiv : (d 0 - 1) / p = d 1 / q := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
        calc p * q * ((d 0 - 1) / p) = q * (p * ((d 0 - 1) / p)) := by ring
          _ = q * (d 0 - 1) := by rw [Nat.mul_div_cancel' hpd]
          _ = (d 0 - 1) * q := by ring
          _ = d 1 * p := hnat
          _ = p * (q * (d 1 / q)) := by rw [Nat.mul_div_cancel' hqd, mul_comm]
          _ = p * q * (d 1 / q) := by ring
      exact ⟨hd0, hpd, hqd, hdiv⟩
    have h1_supp : ∀ d ∈ (σ (X 1)).support,
        1 ≤ d 1 ∧ p ∣ d 0 ∧ q ∣ d 1 - 1 ∧ d 0 / p = (d 1 - 1) / q := fun d hd ↦ by
      have hw := support_mem_of_commute_diagDeriv D rfl hσ.2.symm hd
      have hmul : (((d 0 : ℤ) * (q : ℤ) - ((d 1 : ℤ) - 1) * (p : ℤ) : ℤ) : K) * a = 0 := by
        have hqb : (q : K) * b = -((p : K) * a) := eq_neg_of_add_eq_zero_right hrat
        push_cast
        calc ((d 0 : K) * (q : K) - ((d 1 : K) - 1) * (p : K)) * a =
              (q : K) * ((d 0 : K) * a) - ((d 1 : K) - 1) * ((p : K) * a) := by ring
          _ = (q : K) * ((d 0 : K) * a + (d 1 : K) * b - b) := by
                rw [← neg_eq_iff_eq_neg.mpr hqb]; ring
          _ = 0 := by rw [hw, sub_self, mul_zero]
      have hint : (d 0 : ℤ) * (q : ℤ) = ((d 1 : ℤ) - 1) * (p : ℤ) := by
        have hz : (((d 0 : ℤ) * (q : ℤ) - ((d 1 : ℤ) - 1) * (p : ℤ) : ℤ) : K) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right ha
        exact sub_eq_zero.mp (by exact_mod_cast hz)
      have hd1 : 1 ≤ d 1 := by
        by_contra hlt
        have h0 : d 1 = 0 := by omega
        rw [h0] at hint
        have : (0 : ℤ) ≤ (d 0 : ℤ) * (q : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      have hnat : d 0 * q = (d 1 - 1) * p := by zify [hd1]; exact hint
      have hpd : p ∣ d 0 := hcop.dvd_of_dvd_mul_right ⟨d 1 - 1, hnat.trans (mul_comm _ _)⟩
      have hqd : q ∣ d 1 - 1 := hcop.symm.dvd_of_dvd_mul_right ⟨d 0, hnat.symm.trans (mul_comm _ _)⟩
      have hdiv : d 0 / p = (d 1 - 1) / q := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
        calc p * q * (d 0 / p) = q * (p * (d 0 / p)) := by ring
          _ = q * d 0 := by rw [Nat.mul_div_cancel' hpd]
          _ = d 0 * q := by ring
          _ = (d 1 - 1) * p := hnat
          _ = p * (q * ((d 1 - 1) / q)) := by rw [Nat.mul_div_cancel' hqd, mul_comm]
          _ = p * q * ((d 1 - 1) / q) := by ring
      exact ⟨hd1, hpd, hqd, hdiv⟩
    let u : MvPolynomial (Fin 2) K := X (0 : Fin 2) ^ p * X 1 ^ q
    let A : K[X] :=
      ∑ d ∈ (σ (X 0)).support, Polynomial.C ((σ (X 0)).coeff d) * Polynomial.X ^ (d 1 / q)
    let B : K[X] :=
      ∑ d ∈ (σ (X 1)).support, Polynomial.C ((σ (X 1)).coeff d) * Polynomial.X ^ (d 0 / p)
    refine ⟨A, B, ?_, ?_⟩
    · conv_lhs => rw [(σ (X 0)).as_sum]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd0, hpd, hqd, hdiv⟩ := h0_supp d hd
      have hmon :
          monomial d ((σ (X 0)).coeff d) = C ((σ (X 0)).coeff d) * X 0 ^ d 0 * X 1 ^ d 1 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          mul_assoc]
      have hd0_eq : d 0 = 1 + p * (d 1 / q) := by rw [← hdiv, Nat.mul_div_cancel' hpd]; omega
      have hd1_eq : d 1 = q * (d 1 / q) := (Nat.mul_div_cancel' hqd).symm
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
      rw [hmon]
      conv_lhs => rw [hd0_eq, hd1_eq]
      rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_div_cancel_left _ hq]
      ring
    · conv_lhs => rw [(σ (X 1)).as_sum]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd1, hpd, hqd, hdiv⟩ := h1_supp d hd
      have hmon :
          monomial d ((σ (X 1)).coeff d) = C ((σ (X 1)).coeff d) * X 0 ^ d 0 * X 1 ^ d 1 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          mul_assoc]
      have hd0_eq : d 0 = p * (d 0 / p) := (Nat.mul_div_cancel' hpd).symm
      have hd1_eq : d 1 = 1 + q * (d 0 / p) := by rw [hdiv, Nat.mul_div_cancel' hqd]; omega
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
      rw [hmon]
      conv_lhs => rw [hd1_eq, hd0_eq]
      rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_div_cancel_left _ hp]
      ring
  obtain ⟨A, B, hρ0, hρ1⟩ := hfactor ρ hρ
  obtain ⟨A', B', hρ0', hρ1'⟩ := hfactor ρ⁻¹ (D.isotropySubgroup.inv_mem hρ)
  let u : MvPolynomial (Fin 2) K := X (0 : Fin 2) ^ p * X 1 ^ q
  let g : K[X] := Polynomial.X * A ^ p * B ^ q
  let g' : K[X] := Polynomial.X * A' ^ p * B' ^ q
  have hρu : ρ u = Polynomial.aeval u g := by
    simp only [u, g, map_mul, map_pow, hρ0, hρ1, Polynomial.aeval_X]
    ring
  have hρu' : ρ⁻¹ u = Polynomial.aeval u g' := by
    simp only [u, g', map_mul, map_pow, hρ0', hρ1', Polynomial.aeval_X]
    ring
  have hcomp : g'.comp g = Polynomial.X := by
    apply aeval_monomial_u_injective hp
    rw [Polynomial.aeval_comp, ← hρu, ← AlgEquiv.coe_toAlgHom ρ, Polynomial.aeval_algHom_apply,
      AlgEquiv.coe_toAlgHom, ← hρu', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
      Polynomial.aeval_X]
  have hg_deg : g.natDegree = 1 := by
    have hmul : g'.natDegree * g.natDegree = 1 := by
      rw [← Polynomial.natDegree_comp, hcomp, Polynomial.natDegree_X]
    exact Nat.eq_one_of_mul_eq_one_left hmul
  have hA0 : A ≠ 0 := fun hA ↦ by
    rw [hA, map_zero, mul_zero] at hρ0
    exact X_ne_zero (0 : Fin 2) (ρ.injective (hρ0.trans (map_zero ρ).symm))
  have hB0 : B ≠ 0 := fun hB ↦ by
    rw [hB, map_zero, mul_zero] at hρ1
    exact X_ne_zero (1 : Fin 2) (ρ.injective (hρ1.trans (map_zero ρ).symm))
  have hdeg_sum : 1 + p * A.natDegree + q * B.natDegree = 1 := by
    have hAp0 : A ^ p ≠ 0 := pow_ne_zero p hA0
    have hBq0 : B ^ q ≠ 0 := pow_ne_zero q hB0
    have hg_eq : g.natDegree = 1 + p * A.natDegree + q * B.natDegree := by
      simp only [g]
      rw [Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hAp0) hBq0,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hAp0,
        Polynomial.natDegree_X, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    omega
  have hA_deg : A.natDegree = 0 := by nlinarith
  have hB_deg : B.natDegree = 0 := by nlinarith
  obtain ⟨α_val, hα_eq⟩ := Polynomial.natDegree_eq_zero.mp hA_deg
  obtain ⟨β_val, hβ_eq⟩ := Polynomial.natDegree_eq_zero.mp hB_deg
  have hα0 : α_val ≠ 0 := fun h0 ↦ hA0 (by rw [← hα_eq, h0, Polynomial.C_0])
  have hβ0 : β_val ≠ 0 := fun h0 ↦ hB0 (by rw [← hβ_eq, h0, Polynomial.C_0])
  refine ⟨Units.mk0 α_val hα0, Units.mk0 β_val hβ0, ?_, ?_⟩
  · rw [hρ0, ← hα_eq, Polynomial.aeval_C, algebraMap_eq, Units.val_mk0, mul_comm]
  · rw [hρ1, ← hβ_eq, Polynomial.aeval_C, algebraMap_eq, Units.val_mk0, mul_comm]

/-- **Repaired Theorem 3.7 (`\label{th3.7}`, non-resonant case)**: for
`D = a X_0 ∂_0 + b X_1 ∂_1` with `a, b ≠ 0`, `a ≠ b`, and non-resonance
`∀ m : ℕ, 2 ≤ m → b ≠ (m : K) * a ∧ a ≠ (m : K) * b`,
`Aut_K(K[X_0, X_1])_D = { (α X_0, β X_1) | α, β ∈ Kˣ }`. -/
theorem mem_isotropySubgroup_diagDeriv_nonresonant_iff {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hres : ∀ m : ℕ, 2 ≤ m → b ≠ (m : K) * a ∧ a ≠ (m : K) * b)
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      linearDeriv a 0 0 b
    ρ ∈ D.isotropySubgroup ↔
      ∃ α β : Kˣ, ρ (X 0) = C (α : K) * X 0 ∧ ρ (X 1) = C (β : K) * X 1 := by
  intro D
  have hDX0 : D (X 0) = C a * X 0 := by simp [D]
  have hDX1 : D (X 1) = C b * X 1 := by simp [D]
  constructor
  · intro hρ
    by_cases hneg : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ (u : K) * a + (v : K) * b = 0
    · obtain ⟨u, v, hu, hv, hrat⟩ := hneg
      let g := Nat.gcd u v
      have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
      let p := u / g
      let q := v / g
      have hp : 1 ≤ p := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
      have hq : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
      have hcop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
      have hmul : (g : K) * ((p : K) * a + (q : K) * b) = 0 := by
        have hpu : g * p = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
        have hqv : g * q = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
        calc (g : K) * ((p : K) * a + (q : K) * b) =
              ((g * p : ℕ) : K) * a + ((g * q : ℕ) : K) * b := by push_cast; ring
          _ = (u : K) * a + (v : K) * b := by rw [hpu, hqv]
          _ = 0 := hrat
      have hrat' : (p : K) * a + (q : K) * b = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      exact diagDeriv_isotropy_neg_ratio_eq_diag ha hb ρ hp hq hcop hrat' hρ
    · push Not at hneg
      have hρ_gen := (mem_isotropy_iff_generators D ρ).mp hρ
      rw [hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq] at hρ_gen
      have hs0 : ∀ d ∈ (ρ (X 0)).support, d = Finsupp.single 0 1 := fun d hd ↦ by
        have hw := support_mem_of_commute_diagDeriv D rfl hρ_gen.1.symm hd
        by_cases hd0 : d 0 = 0
        · rw [hd0, Nat.cast_zero, zero_mul, zero_add] at hw
          rcases lt_trichotomy (d 1) 1 with h0 | h1 | h2
          · have : d 1 = 0 := by omega
            rw [this, Nat.cast_zero, zero_mul] at hw
            exact absurd hw.symm ha
          · rw [h1, Nat.cast_one, one_mul] at hw
            exact absurd hw.symm hab
          · exact absurd hw.symm (hres (d 1) h2).2
        · by_cases hd0_1 : d 0 = 1
          · have hd1 : d 1 = 0 := by
              rw [hd0_1, Nat.cast_one, one_mul] at hw
              have h0 : (d 1 : K) * b = 0 := by linear_combination hw
              exact_mod_cast (mul_eq_zero.mp h0).resolve_right hb
            ext i; fin_cases i <;> simp [hd0_1, hd1]
          · by_cases hd1 : d 1 = 0
            · rw [hd1, Nat.cast_zero, zero_mul, add_zero] at hw
              have hmul : ((d 0 - 1 : ℕ) : K) * a = 0 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
              have hd0_1' : d 0 - 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hmul).resolve_right ha
              omega
            · refine absurd ?_ (hneg (d 0 - 1) (d 1) (by omega) (by omega))
              rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
      have hs1 : ∀ d ∈ (ρ (X 1)).support, d = Finsupp.single 1 1 := fun d hd ↦ by
        have hw := support_mem_of_commute_diagDeriv D rfl hρ_gen.2.symm hd
        by_cases hd1 : d 1 = 0
        · rw [hd1, Nat.cast_zero, zero_mul, add_zero] at hw
          rcases lt_trichotomy (d 0) 1 with h0 | h1 | h2
          · have : d 0 = 0 := by omega
            rw [this, Nat.cast_zero, zero_mul] at hw
            exact absurd hw.symm hb
          · rw [h1, Nat.cast_one, one_mul] at hw
            exact absurd hw hab
          · exact absurd hw.symm (hres (d 0) h2).1
        · by_cases hd1_1 : d 1 = 1
          · have hd0 : d 0 = 0 := by
              rw [hd1_1, Nat.cast_one, one_mul] at hw
              have h0 : (d 0 : K) * a = 0 := by linear_combination hw
              exact_mod_cast (mul_eq_zero.mp h0).resolve_right ha
            ext i; fin_cases i <;> simp [hd0, hd1_1]
          · by_cases hd0 : d 0 = 0
            · rw [hd0, Nat.cast_zero, zero_mul, zero_add] at hw
              have hmul : ((d 1 - 1 : ℕ) : K) * b = 0 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
              have hd1_1' : d 1 - 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hb
              omega
            · refine absurd ?_ (hneg (d 0) (d 1 - 1) (by omega) (by omega))
              rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
      have h0_eq := eq_C_mul_X_of_support_eq (ρ (X 0)) 0 hs0
      have h1_eq := eq_C_mul_X_of_support_eq (ρ (X 1)) 1 hs1
      have hα0 : (ρ (X 0)).coeff (Finsupp.single 0 1) ≠ 0 := fun h ↦ by
        rw [h, C_0, zero_mul] at h0_eq
        exact X_ne_zero (0 : Fin 2) (ρ.injective (h0_eq.trans (map_zero ρ).symm))
      have hβ0 : (ρ (X 1)).coeff (Finsupp.single 1 1) ≠ 0 := fun h ↦ by
        rw [h, C_0, zero_mul] at h1_eq
        exact X_ne_zero (1 : Fin 2) (ρ.injective (h1_eq.trans (map_zero ρ).symm))
      exact ⟨Units.mk0 _ hα0, Units.mk0 _ hβ0, h0_eq, h1_eq⟩
  · rintro ⟨α, β, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq,
      h0, h1]
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX0]
      ring
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX1]
      ring

/-- **Resonant Theorem 3.7 (right resonance `b = m a`, `m ≥ 2`)**: for
`D = a X_0 ∂_0 + (m a) X_1 ∂_1` with `a ≠ 0` and `m ≥ 2`,
`Aut_K(K[X_0, X_1])_D = { (α X_0, β X_1 + γ X_0^m) | α, β ∈ Kˣ, γ ∈ K }`. -/
theorem mem_isotropySubgroup_diagDeriv_resonant_right_iff {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      linearDeriv a 0 0 ((m : K) * a)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (α β : Kˣ) (γ : K),
        ρ (X 0) = C (α : K) * X 0 ∧ ρ (X 1) = C (β : K) * X 1 + C γ * X 0 ^ m := by
  intro D
  let b : K := (m : K) * a
  have hb : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha
  have hDX0 : D (X 0) = C a * X 0 := by simp [D]
  have hDX1 : D (X 1) = C b * X 1 := by simp [D, b]
  constructor
  · intro hρ
    have hρ_gen := (mem_isotropy_iff_generators D ρ).mp hρ
    rw [hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq] at hρ_gen
    have hno_neg : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (u : K) * a + (v : K) * b ≠ 0 :=
      fun u v hu hv h ↦ by
        have hpos : ((u + v * m : ℕ) : K) * a = 0 := by
          push_cast; simp only [b] at h; linear_combination h
        have hnat : ((u + v * m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
        exact ha ((mul_eq_zero.mp hpos).resolve_left hnat)
    have hs0 : ∀ d ∈ (ρ (X 0)).support, d = Finsupp.single 0 1 := fun d hd ↦ by
      have hw := support_mem_of_commute_diagDeriv D rfl hρ_gen.1.symm hd
      by_cases hd0 : d 0 = 0
      · rw [hd0, Nat.cast_zero, zero_mul, zero_add] at hw
        by_cases hd1 : d 1 = 0
        · rw [hd1, Nat.cast_zero, zero_mul] at hw; exact absurd hw.symm ha
        · have hd1_pos : 1 ≤ d 1 := Nat.pos_of_ne_zero hd1
          have h2 : 2 ≤ d 1 * m := by nlinarith
          have hpos : ((d 1 * m - 1 : ℕ) : K) * a = 0 := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
            linear_combination hw
          have hne : ((d 1 * m - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact absurd ((mul_eq_zero.mp hpos).resolve_left hne) ha
      · by_cases hd0_1 : d 0 = 1
        · have hd1 : d 1 = 0 := by
            rw [hd0_1, Nat.cast_one, one_mul] at hw
            have h0 : (d 1 : K) * b = 0 := by linear_combination hw
            exact_mod_cast (mul_eq_zero.mp h0).resolve_right hb
          ext i; fin_cases i <;> simp [hd0_1, hd1]
        · by_cases hd1 : d 1 = 0
          · rw [hd1, Nat.cast_zero, zero_mul, add_zero] at hw
            have hmul : ((d 0 - 1 : ℕ) : K) * a = 0 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
            have : d 0 - 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hmul).resolve_right ha
            omega
          · refine absurd ?_ (hno_neg (d 0 - 1) (d 1) (by omega) (by omega))
            rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
    have hs1 : ∀ d ∈ (ρ (X 1)).support, d = Finsupp.single 1 1 ∨ d = Finsupp.single 0 m :=
      fun d hd ↦ by
        have hw := support_mem_of_commute_diagDeriv D rfl hρ_gen.2.symm hd
        by_cases hd1 : d 1 = 0
        · right
          rw [hd1, Nat.cast_zero, zero_mul, add_zero] at hw
          have hmul : ((d 0 : K) - (m : K)) * a = 0 := by
            simp only [b] at hw; linear_combination hw
          have hd0 : d 0 = m :=
            Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha))
          ext i; fin_cases i <;> simp [hd0, hd1]
        · left
          by_cases hd1_1 : d 1 = 1
          · have hd0 : d 0 = 0 := by
              rw [hd1_1, Nat.cast_one, one_mul] at hw
              have h0 : (d 0 : K) * a = 0 := by linear_combination hw
              exact_mod_cast (mul_eq_zero.mp h0).resolve_right ha
            ext i; fin_cases i <;> simp [hd0, hd1_1]
          · by_cases hd0 : d 0 = 0
            · rw [hd0, Nat.cast_zero, zero_mul, zero_add] at hw
              have hmul : ((d 1 - 1 : ℕ) : K) * b = 0 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
              have : d 1 - 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hb
              omega
            · refine absurd ?_ (hno_neg (d 0) (d 1 - 1) (by omega) (by omega))
              rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination hw
    have h0_eq := eq_C_mul_X_of_support_eq (ρ (X 0)) 0 hs0
    have h1m0 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 m := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    have h1_eq := plane_poly_of_support_two (ρ (X 1)) h1m0 hs1
    rw [show monomial (Finsupp.single (1 : Fin 2) 1) (1 : K) = X 1 by
        rw [← pow_one (X (1 : Fin 2) : MvPolynomial (Fin 2) K), X_pow_eq_monomial],
      show monomial (Finsupp.single (0 : Fin 2) m) (1 : K) = X 0 ^ m by
        rw [X_pow_eq_monomial]] at h1_eq
    have hα0 : (ρ (X 0)).coeff (Finsupp.single 0 1) ≠ 0 := fun h ↦ by
      rw [h, C_0, zero_mul] at h0_eq
      exact X_ne_zero (0 : Fin 2) (ρ.injective (h0_eq.trans (map_zero ρ).symm))
    let α := Units.mk0 _ hα0
    have hβ0 : (ρ (X 1)).coeff (Finsupp.single 1 1) ≠ 0 := fun hc ↦ by
      rw [hc, C_0, zero_mul, zero_add] at h1_eq
      let γ := (ρ (X 1)).coeff (Finsupp.single 0 m)
      have hzero : ρ (X (1 : Fin 2) - C (γ * ((α : K)⁻¹ ^ m)) * X (0 : Fin 2) ^ m) = 0 := by
        rw [map_sub, map_mul, map_pow, algEquiv_C_eq, h0_eq, h1_eq, Units.val_mk0]
        have hinv : γ * (α : K)⁻¹ ^ m * ((ρ (X 0)).coeff (Finsupp.single 0 1)) ^ m = γ := by
          calc γ * (α : K)⁻¹ ^ m * ((ρ (X 0)).coeff (Finsupp.single 0 1)) ^ m =
                γ * ((α : K)⁻¹ * (α : K)) ^ m := by rw [mul_assoc, ← mul_pow]; rfl
            _ = γ := by rw [inv_mul_cancel₀ α.ne_zero, one_pow, mul_one]
        calc C γ * X (0 : Fin 2) ^ m - C (γ * (α : K)⁻¹ ^ m) *
              (C ((ρ (X 0)).coeff (Finsupp.single 0 1)) * X (0 : Fin 2)) ^ m =
            C (γ - γ * (α : K)⁻¹ ^ m * ((ρ (X 0)).coeff (Finsupp.single 0 1)) ^ m) *
              X (0 : Fin 2) ^ m := by
              rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← sub_mul, ← map_sub C]
          _ = 0 := by rw [hinv, sub_self, C_0, zero_mul]
      have hinj := ρ.injective (hzero.trans (map_zero ρ).symm)
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) hinj
      have hx0m : (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K) =
          monomial (Finsupp.single 0 m) 1 := by rw [X_pow_eq_monomial]
      have hne01 : Finsupp.single (0 : Fin 2) m ≠ Finsupp.single 1 1 := h1m0.symm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_X, coeff_C_mul, hx0m,
        coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
      simp only [↓reduceIte, hne01, mul_zero, sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    exact ⟨α, Units.mk0 _ hβ0, (ρ (X 1)).coeff (Finsupp.single 0 m), h0_eq, h1_eq⟩
  · rintro ⟨α, β, γ, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_mul, algEquiv_C_eq, algEquiv_C_eq,
      h0, h1]
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX0]
      ring
    · rw [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul,
        hDX1, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul,
        Derivation.leibniz_pow, hDX0, nsmul_eq_mul, smul_eq_mul]
      have hpow : X (0 : Fin 2) ^ (m - 1) * (C a * X (0 : Fin 2)) = C a * X (0 : Fin 2) ^ m := by
        calc X (0 : Fin 2) ^ (m - 1) * (C a * X (0 : Fin 2)) =
              C a * (X (0 : Fin 2) ^ (m - 1) * X (0 : Fin 2)) := by ring
          _ = C a * X (0 : Fin 2) ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow, ← map_natCast (C : K →+* MvPolynomial (Fin 2) K) m]
      simp only [b, C_mul]
      ring

/-- **Resonant Theorem 3.7 (left resonance `a = m b`, `m ≥ 2`)**: for
`D = (m b) X_0 ∂_0 + b X_1 ∂_1` with `b ≠ 0` and `m ≥ 2`,
`Aut_K(K[X_0, X_1])_D = { (α X_0 + γ X_1^m, β X_1) | α, β ∈ Kˣ, γ ∈ K }`. -/
theorem mem_isotropySubgroup_diagDeriv_resonant_left_iff {K : Type*} [Field K] [CharZero K]
    {b : K} (hb : b ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      linearDeriv ((m : K) * b) 0 0 b
    ρ ∈ D.isotropySubgroup ↔
      ∃ (α β : Kˣ) (γ : K),
        ρ (X 0) = C (α : K) * X 0 + C γ * X 1 ^ m ∧ ρ (X 1) = C (β : K) * X 1 := by
  intro D
  let sw := MvPolynomial.swapAut (R := K) (0 : Fin 2) 1
  have hconj : (linearDeriv b 0 0 ((m : K) * b)).conjAlgEquiv sw = D := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;>
      simp [D, sw, Derivation.conjAlgEquiv_apply, MvPolynomial.swapAut_symm]
  have hsw_mem : ρ ∈ D.isotropySubgroup ↔
      sw⁻¹ * ρ * sw ∈ (linearDeriv b 0 0 ((m : K) * b)).isotropySubgroup := by
    rw [← hconj, Derivation.isotropySubgroup_conjAlgEquiv]
  have hth := mem_isotropySubgroup_diagDeriv_resonant_right_iff hb hm (sw⁻¹ * ρ * sw)
  dsimp only at hth
  rw [hsw_mem, hth]
  have hsw_inv : ∀ x, sw (sw⁻¹ x) = x := fun x ↦ by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  constructor
  · rintro ⟨β, α, γ, h0, h1⟩
    refine ⟨α, β, γ, ?_, ?_⟩
    · have h1' := congrArg sw h1
      change sw (sw⁻¹ (ρ (sw (X 1)))) = _ at h1'
      rw [hsw_inv, MvPolynomial.swapAut_X_right, map_add, map_mul, map_mul, map_pow,
        algEquiv_C_eq, algEquiv_C_eq, MvPolynomial.swapAut_X_right,
        MvPolynomial.swapAut_X_left] at h1'
      exact h1'
    · have h0' := congrArg sw h0
      change sw (sw⁻¹ (ρ (sw (X 0)))) = _ at h0'
      rw [hsw_inv, MvPolynomial.swapAut_X_left, map_mul, algEquiv_C_eq,
        MvPolynomial.swapAut_X_left] at h0'
      exact h0'
  · rintro ⟨α, β, γ, h0, h1⟩
    refine ⟨β, α, γ, ?_, ?_⟩
    · change sw⁻¹ (ρ (sw (X 0))) = _
      rw [MvPolynomial.swapAut_X_left, h1, map_mul, algEquiv_C_eq,
        show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_right]
    · change sw⁻¹ (ρ (sw (X 1))) = _
      rw [MvPolynomial.swapAut_X_right, h0, map_add, map_mul, map_mul, map_pow, algEquiv_C_eq,
        algEquiv_C_eq, show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _,
        MvPolynomial.swapAut_X_left, MvPolynomial.swapAut_X_right]

end Theorem37

/-! ### 3. Normal Form 4c: `(a X_0 + X_1) ∂_0 + a X_1 ∂_1` (`Theorem \ref{th3.8}`) -/

section Theorem38

/-- **Theorem 3.8**: for `D = (a X_0 + X_1) ∂_0 + a X_1 ∂_1` with `a ≠ 0`,
`Aut_K(K[X_0, X_1])_D = { (α X_0 + β X_1, α X_1) | α ∈ Kˣ, β ∈ K }`. -/
theorem mem_isotropySubgroup_jordanDeriv_iff {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      linearDeriv a 1 0 a
    ρ ∈ D.isotropySubgroup ↔
      ∃ (α : Kˣ) (β : K), ρ (X 0) = C (α : K) * X 0 + C β * X 1 ∧ ρ (X 1) = C (α : K) * X 1 := by
  intro D
  have hDX0 : D (X 0) = C a * X 0 + X 1 := by simp [D]
  have hDX1 : D (X 1) = C a * X 1 := by simp [D]
  have hD_bivar : ∀ (p : MvPolynomial (Fin 2) K) (k : ℕ),
      (bivarEquiv K (D p)).coeff k =
        Polynomial.C a * Polynomial.X * ((bivarEquiv K p).coeff k).derivative +
          (match k with | 0 => 0 | k + 1 => ((bivarEquiv K p).coeff k).derivative) +
          Polynomial.C (a * (k : K)) * (bivarEquiv K p).coeff k := by
    intro p k
    change (bivarEquiv K (linearDeriv a 1 0 a p)).coeff k = _
    rw [linearDeriv_apply]
    simp only [C_1, one_mul, C_0, zero_mul, zero_add]
    rw [add_mul, ← smul_eq_mul _ (MvPolynomial.pderiv (0 : Fin 2) p),
      ← smul_eq_mul _ (MvPolynomial.pderiv (0 : Fin 2) p),
      ← smul_eq_mul _ (MvPolynomial.pderiv (1 : Fin 2) p),
      map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add,
      coeff_bivar_C_X_zero_pderiv_zero, coeff_bivar_C_X_one_pderiv_one, smul_eq_mul, map_mul,
      bivarEquiv_X_one, mul_comm (k : K) a]
    rcases k with _ | k
    · rw [Polynomial.coeff_X_mul_zero, add_zero]
    · rw [Polynomial.coeff_X_mul, coeff_bivarEquiv_pderiv_zero]
  constructor
  · intro hρ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_add, map_mul, map_mul, algEquiv_C_eq] at hρ
    rcases hρ with ⟨h0, h1⟩
    let Q1 := bivarEquiv K (ρ (X 1))
    have hb0_ex : ∃ c : K, Q1.coeff 0 = Polynomial.C c * Polynomial.X := by
      have hc := congrArg (fun R : (K[X])[X] ↦ R.coeff 0) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul, add_zero, Nat.cast_zero, mul_zero,
        Polynomial.C_0, zero_mul, add_zero] at hc
      have hdiff : Polynomial.C a * (Polynomial.X * (Q1.coeff 0).derivative - Q1.coeff 0) = 0 := by
        rw [mul_sub, ← mul_assoc]; exact sub_eq_zero.mpr hc
      exact eq_C_mul_X_of_X_mul_derivative_eq
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Polynomial.C_ne_zero.mpr ha)))
    obtain ⟨c, hc⟩ := hb0_ex
    have hb1_ode :
        Polynomial.C a * Polynomial.X * (Q1.coeff 1).derivative + Polynomial.C c = 0 := by
      have hc1 := congrArg (fun R : (K[X])[X] ↦ R.coeff 1) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul] at hc1
      change Polynomial.C a * Polynomial.X * (Q1.coeff 1).derivative + (Q1.coeff 0).derivative +
          Polynomial.C (a * ((1 : ℕ) : K)) * Q1.coeff 1 = Polynomial.C a * Q1.coeff 1 at hc1
      rw [hc, Polynomial.derivative_C_mul_X, Nat.cast_one, mul_one] at hc1
      linear_combination hc1
    have hc0 : c = 0 := by
      have hk0 := congrArg (fun r : K[X] ↦ r.coeff 0) hb1_ode
      simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_zero] at hk0
      exact hk0
    have hb0 : Q1.coeff 0 = 0 := by rw [hc, hc0, Polynomial.C_0, zero_mul]
    have hb1_ex : ∃ α_val : K, Q1.coeff 1 = Polynomial.C α_val := by
      rw [hc0, Polynomial.C_0, add_zero] at hb1_ode
      have hder := (mul_eq_zero.mp hb1_ode).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) Polynomial.X_ne_zero)
      obtain ⟨α_val, hα⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder)
      exact ⟨α_val, hα.symm⟩
    obtain ⟨α_val, hα_eq⟩ := hb1_ex
    have hbj : ∀ j : ℕ, 2 ≤ j → Q1.coeff j = 0 := fun j hj ↦ by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        subst hk
        have hprev_der : (Q1.coeff k).derivative = 0 := by
          rcases eq_or_ne k 1 with rfl | hk1
          · rw [hα_eq, Polynomial.derivative_C]
          · rw [ih k (Nat.lt_succ_self k) (by omega), Polynomial.derivative_zero]
        have hc_j := congrArg (fun R : (K[X])[X] ↦ R.coeff (k + 1))
          (congrArg (bivarEquiv K) h1.symm)
        rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul] at hc_j
        change Polynomial.C a * Polynomial.X * (Q1.coeff (k + 1)).derivative +
            (Q1.coeff k).derivative + Polynomial.C (a * ((k + 1 : ℕ) : K)) * Q1.coeff (k + 1) =
            Polynomial.C a * Q1.coeff (k + 1) at hc_j
        rw [hprev_der, add_zero] at hc_j
        have hXeq : Polynomial.X * (Q1.coeff (k + 1)).derivative =
            Polynomial.C (1 - ((k + 1 : ℕ) : K)) * Q1.coeff (k + 1) := by
          have hC_a : Polynomial.C a * (Polynomial.X * (Q1.coeff (k + 1)).derivative -
              Polynomial.C (1 - ((k + 1 : ℕ) : K)) * Q1.coeff (k + 1)) = 0 := by
            rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, mul_sub, mul_one,
              Polynomial.C_sub, sub_mul]
            linear_combination hc_j
          exact sub_eq_zero.mp ((mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha))
        exact eq_zero_of_X_mul_derivative_eq_one_sub hj hXeq
    have hρ1 : ρ (X 1) = C α_val * X 1 := by
      apply (bivarEquiv K).injective
      rw [bivarEquiv_C_mul, bivarEquiv_X_one]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rcases j with _ | _ | j
      · simpa [Q1] using hb0
      · simpa [Q1] using hα_eq
      · simpa [Q1] using hbj (j + 2) (by omega)
    let Q0 := bivarEquiv K (ρ (X 0))
    have ha0_ex : ∃ γ : K, Q0.coeff 0 = Polynomial.C γ * Polynomial.X := by
      have hc0' := congrArg (fun R : (K[X])[X] ↦ R.coeff 0) (congrArg (bivarEquiv K) h0.symm)
      rw [hD_bivar, map_add (bivarEquiv K), bivarEquiv_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hρ1, bivarEquiv_C_mul, bivarEquiv_X_one,
        Polynomial.coeff_C_mul_X] at hc0'
      simp only [zero_ne_one, ↓reduceIte, add_zero, Nat.cast_zero, mul_zero,
        Polynomial.C_0, zero_mul] at hc0'
      have hdiff : Polynomial.C a * (Polynomial.X * (Q0.coeff 0).derivative - Q0.coeff 0) = 0 := by
        rw [mul_sub, ← mul_assoc]; exact sub_eq_zero.mpr hc0'
      exact eq_C_mul_X_of_X_mul_derivative_eq
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Polynomial.C_ne_zero.mpr ha)))
    obtain ⟨γ, hγ⟩ := ha0_ex
    have ha1_ode : Polynomial.C a * Polynomial.X * (Q0.coeff 1).derivative + Polynomial.C γ =
        Polynomial.C α_val := by
      have hc1 := congrArg (fun R : (K[X])[X] ↦ R.coeff 1) (congrArg (bivarEquiv K) h0.symm)
      rw [hD_bivar, map_add (bivarEquiv K), bivarEquiv_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hρ1, bivarEquiv_C_mul, bivarEquiv_X_one,
        Polynomial.coeff_C_mul_X] at hc1
      simp only [↓reduceIte] at hc1
      change Polynomial.C a * Polynomial.X * (Q0.coeff 1).derivative + (Q0.coeff 0).derivative +
          Polynomial.C (a * ((1 : ℕ) : K)) * Q0.coeff 1 =
          Polynomial.C a * Q0.coeff 1 + Polynomial.C α_val at hc1
      rw [hγ, Polynomial.derivative_C_mul_X, Nat.cast_one, mul_one] at hc1
      linear_combination hc1
    have hγα : γ = α_val := by
      have hk0 := congrArg (fun r : K[X] ↦ r.coeff 0) ha1_ode
      simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_add, Polynomial.coeff_C_zero] at hk0
      exact hk0
    have ha1_ex : ∃ β : K, Q0.coeff 1 = Polynomial.C β := by
      rw [hγα] at ha1_ode
      have hCa : Polynomial.C a * Polynomial.X * (Q0.coeff 1).derivative = 0 := by
        linear_combination ha1_ode
      have hder := (mul_eq_zero.mp hCa).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) Polynomial.X_ne_zero)
      obtain ⟨β, hβ⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder)
      exact ⟨β, hβ.symm⟩
    obtain ⟨β, hβ⟩ := ha1_ex
    have hai : ∀ i : ℕ, 2 ≤ i → Q0.coeff i = 0 := fun i hi ↦ by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        subst hk
        have hprev_der : (Q0.coeff k).derivative = 0 := by
          rcases eq_or_ne k 1 with rfl | hk1
          · rw [hβ, Polynomial.derivative_C]
          · rw [ih k (Nat.lt_succ_self k) (by omega), Polynomial.derivative_zero]
        have hc_i := congrArg (fun R : (K[X])[X] ↦ R.coeff (k + 1))
          (congrArg (bivarEquiv K) h0.symm)
        rw [hD_bivar, map_add (bivarEquiv K), bivarEquiv_C_mul, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, hρ1, bivarEquiv_C_mul, bivarEquiv_X_one,
          Polynomial.coeff_C_mul_X] at hc_i
        simp only [show k + 1 ≠ 1 by omega, ↓reduceIte, add_zero] at hc_i
        change Polynomial.C a * Polynomial.X * (Q0.coeff (k + 1)).derivative +
            (Q0.coeff k).derivative + Polynomial.C (a * ((k + 1 : ℕ) : K)) * Q0.coeff (k + 1) =
            Polynomial.C a * Q0.coeff (k + 1) at hc_i
        rw [hprev_der, add_zero] at hc_i
        have hXeq : Polynomial.X * (Q0.coeff (k + 1)).derivative =
            Polynomial.C (1 - ((k + 1 : ℕ) : K)) * Q0.coeff (k + 1) := by
          have hC_a : Polynomial.C a * (Polynomial.X * (Q0.coeff (k + 1)).derivative -
              Polynomial.C (1 - ((k + 1 : ℕ) : K)) * Q0.coeff (k + 1)) = 0 := by
            rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, mul_sub, mul_one,
              Polynomial.C_sub, sub_mul]
            linear_combination hc_i
          exact sub_eq_zero.mp ((mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha))
        exact eq_zero_of_X_mul_derivative_eq_one_sub hi hXeq
    have hρ0 : ρ (X 0) = C α_val * X 0 + C β * X 1 := by
      apply (bivarEquiv K).injective
      rw [map_add, bivarEquiv_C_mul, bivarEquiv_C_mul, bivarEquiv_X_zero, bivarEquiv_X_one]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      rcases i with _ | _ | i
      · simp [Q0, hγ, hγα]
      · simp [Q0, hβ]
      · simp [Q0, hai (i + 2) (by omega)]
    have hα0 : α_val ≠ 0 := fun h ↦ by
      rw [h, C_0, zero_mul] at hρ1
      exact X_ne_zero (1 : Fin 2) (ρ.injective (hρ1.trans (map_zero ρ).symm))
    exact ⟨Units.mk0 α_val hα0, β, hρ0, hρ1⟩
  · rintro ⟨α, β, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_add, map_mul, map_mul, algEquiv_C_eq, h0, h1]
    refine ⟨?_, ?_⟩
    · simp only [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_eq_mul, hDX0, hDX1]
      ring
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX1]
      ring

end Theorem38

end Papers.arxiv_2603_23709

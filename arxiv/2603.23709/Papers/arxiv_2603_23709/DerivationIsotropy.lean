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

public import PaperLib.RingTheory.Derivation.Simple
public import Papers.arxiv_2603_23709.Preliminaries

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Isotropy Groups of Locally Finite Derivations on $\mathbb{K}[X,Y]$ (Nonlinear Normal Forms)

Section 3 (Proposition 3.1, the simple-derivation remark at `L247–249`, and Theorems 3.2–3.4)
of Luis Cid & Marcelo Veloso, *On isotropy group of locally finite derivations on
$\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`), inside `Papers.arxiv_2603_23709`:

- **Nontriviality (`Proposition \ref{cor:nontrivial}`) and Simple Derivations**:
  - `exists_ne_one_mem_isotropySubgroup_affine` (general affine `K`-algebras).
  - `exists_ne_one_mem_isotropySubgroup_plane` (bivariate polynomial specialization).
  - `not_isSimpleDifferentialRing_of_isLocallyFinite` (simple-derivation remark at
    `LFD-in-two-variables.tex:247–249`).
- **Normal Form 1 (`Theorem \ref{th3.2}`)**:
  - `mem_isotropySubgroup_shearDeriv_iff`:
    for `D = f(X_0) ∂_1` (`f ≠ 0`),
    `Aut(K[X_0, X_1])_D = { (α X_0 + β, γ X_1 + p(X_0)) | f(α X_0 + β) = γ f(X_0) }`.
- **Normal Form 2 (`Theorem \ref{th3.3}` and Remark `b = 0`)**:
  - `mem_isotropySubgroup_shiftScaleDeriv_iff`:
    for `D = ∂_0 + b X_1 ∂_1` (`b ≠ 0`), `Aut(K[X_0, X_1])_D = { (X_0 + β, γ X_1) }`.
  - `mem_isotropySubgroup_pderiv_zero_iff`:
    for `D = ∂_0` (`b = 0`), `Aut(K[X_0, X_1])_D = { (X_0 + r(X_1), α X_1 + β) }`.
- **Normal Form 3 (`Theorem \ref{th3.4}`, Errata #1)**:
  - `th34_counterexample` and `th34_literal_disproof` (over `ℂ`): at `a = 1, m = 2`,
    `(4 X_0, 2 X_1)` (`α = 2, β = 0` in the paper's parametrization) fails
    `D.conjAlgEquiv ρ = D`, refuting the literal theorem statement under all standing
    hypotheses.
  - `mem_isotropySubgroup_powerShearDeriv_iff`:
    sharp repaired isotropy group `{ (c X_0, c^m X_1 + β X_0^m) | c ∈ Kˣ, β ∈ K }`.

## Main declarations

- `Papers.arxiv_2603_23709.exists_ne_one_mem_isotropySubgroup_affine`
- `Papers.arxiv_2603_23709.exists_ne_one_mem_isotropySubgroup_plane`
- `Papers.arxiv_2603_23709.not_isSimpleDifferentialRing_of_isLocallyFinite`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shearDeriv_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shiftScaleDeriv_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_pderiv_zero_iff`
- `Papers.arxiv_2603_23709.th34_counterexample`
- `Papers.arxiv_2603_23709.th34_literal_disproof`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_powerShearDeriv_iff`

## Formalization Notes

- **Errata #1 (`Theorem \ref{th3.4}`)**: inverted exponent in `{(α^m X, α Y + β X^m)}` instead of
  `{(c X, c^m Y + β X^m)}`, disproved over `ℂ` and repaired cleanly.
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

private lemma eq_of_ode_add_c_mul_eq_zero [CharZero K] {b : K} (hb : b ≠ 0) (q : K[X])
    (hq : q.derivative + Polynomial.C b * q = 0) : q = 0 := by
  by_contra hq0
  have hlt : q.derivative.natDegree < (Polynomial.C b * q).natDegree := by
    rw [Polynomial.natDegree_C_mul hb]
    by_cases hdeg0 : q.natDegree = 0
    · exfalso
      rw [Polynomial.derivative_eq_zero.mpr hdeg0, zero_add] at hq
      exact hq0 ((mul_eq_zero.mp hq).resolve_left (Polynomial.C_ne_zero.mpr hb))
    · exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le q) (by omega)
  have hlead : q.derivative = -(Polynomial.C b * q) := eq_neg_of_add_eq_zero_left hq
  have hdeg := congrArg Polynomial.natDegree hlead
  rw [Polynomial.natDegree_neg] at hdeg
  omega

private lemma eq_zero_of_X_mul_derivative_eq_neg_mul [CharZero K] {m : ℕ} (hm : 1 ≤ m) {q : K[X]}
    (hq : Polynomial.X * q.derivative = -(Polynomial.C (m : K) * q)) : q = 0 := by
  ext k
  have hk := congrArg (fun r : K[X] ↦ r.coeff k) hq
  rw [Polynomial.coeff_zero]
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_neg, Polynomial.coeff_C_mul] at hk
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp (by linear_combination -hk.symm : (m : K) * q.coeff 0 = 0)).resolve_left
      hm0
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul] at hk
    have hsum : ((k + 1 + m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((k + 1 + m : ℕ) : K) * q.coeff (k + 1) = 0 := by
      push_cast at hk ⊢; linear_combination hk
    exact (mul_eq_zero.mp hmul).resolve_left hsum

private lemma eq_C_mul_X_pow_of_X_mul_derivative_eq_mul [CharZero K] (m : ℕ) {q : K[X]}
    (hq : Polynomial.X * q.derivative = Polynomial.C (m : K) * q) :
    ∃ c : K, q = Polynomial.C c * Polynomial.X ^ m := by
  refine ⟨q.coeff m, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · subst hk; rfl
  · have hkc := congrArg (fun r : K[X] ↦ r.coeff k) hq
    rw [Polynomial.coeff_C_mul] at hkc
    rcases k with _ | k
    · rw [Polynomial.coeff_X_mul_zero] at hkc
      have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Ne.symm hk)
      exact (mul_eq_zero.mp (by linear_combination -hkc : (m : K) * q.coeff 0 = 0)).resolve_left
        hm0
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hkc
      have hne : ((k + 1 : ℕ) : K) - (m : K) ≠ 0 := fun h ↦
        hk (Nat.cast_injective (sub_eq_zero.mp h))
      have hmul : (((k + 1 : ℕ) : K) - (m : K)) * q.coeff (k + 1) = 0 := by
        push_cast at hkc ⊢; linear_combination hkc
      exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma linear_inv_pair_of_comp_eq_X {q q' : K[X]}
    (hq : q'.comp q = Polynomial.X) :
    ∃ (α : Kˣ) (β : K), q = Polynomial.C (α : K) * Polynomial.X + Polynomial.C β := by
  have hdeg : q'.natDegree * q.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, hq, Polynomial.natDegree_X]
  have hq_deg : q.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hdeg
  have hq0 : q ≠ 0 := fun hz ↦ by simp [hz] at hq_deg
  refine ⟨Units.mk0 (q.coeff 1) (by
    intro h0
    have hne := Polynomial.leadingCoeff_ne_zero.mpr hq0
    rw [Polynomial.leadingCoeff, hq_deg] at hne
    exact hne h0), q.coeff 0, ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]

end Helpers

/-! ### 1. Nontriviality of the isotropy group (`Proposition \ref{cor:nontrivial}`) -/

section Nontriviality

/-- **Proposition 3.1**: every nonzero locally finite `K`-derivation
on an affine `K`-algebra `B` over an algebraically closed field of characteristic zero has a
nontrivial isotropy subgroup. -/
theorem exists_ne_one_mem_isotropySubgroup_affine {K B : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (D : Derivation K B B)
    (hD : D.IsLocallyFinite) (hD0 : D ≠ 0) :
    ∃ φ ∈ D.isotropySubgroup, φ ≠ 1 :=
  D.exists_ne_one_mem_isotropySubgroup_of_finiteType hD hD0

/-- Plane specialization of `Proposition \ref{cor:nontrivial}`: every nonzero locally finite
`K`-derivation on `K[X_0, X_1]` over an algebraically closed field of characteristic zero has a
nontrivial isotropy subgroup. -/
theorem exists_ne_one_mem_isotropySubgroup_plane {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D.IsLocallyFinite) (hD0 : D ≠ 0) :
    ∃ φ ∈ D.isotropySubgroup, φ ≠ 1 :=
  exists_ne_one_mem_isotropySubgroup_affine D hD hD0

/-- No simple differential derivation on `K[X_0, X_1]` over an algebraically closed field of
characteristic zero can be locally finite. -/
theorem not_isSimpleDifferentialRing_of_isLocallyFinite {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D.IsLocallyFinite) :
    ¬ D.IsSimpleDifferentialRing := by
  have hnot_unit : ∀ i : Fin 2, ¬ IsUnit (X i : MvPolynomial (Fin 2) K) := by
    intro i hunit
    rcases isUnit_iff_exists_inv.mp hunit with ⟨b, hb⟩
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → K)) hb
    simp only [map_mul, eval_X, Pi.zero_apply, zero_mul, map_one] at hev
    exact zero_ne_one hev
  have hspan_proper_not_simple :
      ∀ {E : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
        {s : Set (MvPolynomial (Fin 2) K)},
        (Ideal.span s).IsDifferential E →
        (∃ i : Fin 2, X i ∈ s) →
        (∀ x ∈ s, MvPolynomial.eval (0 : Fin 2 → K) x = 0) →
        ¬ E.IsSimpleDifferentialRing := by
    intro E s hdiff ⟨i, hi⟩ heval hsim
    rcases hsim.eq_bot_or_eq_top hdiff with hbot | htop
    · exact X_ne_zero i (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span hi))
    · have hle : Ideal.span s ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → K)) :=
        Ideal.span_le.mpr fun x hx ↦ heval x hx
      have h1 : (1 : MvPolynomial (Fin 2) K) ∈
          RingHom.ker (MvPolynomial.eval (0 : Fin 2 → K)) :=
        hle (htop ▸ Submodule.mem_top)
      simp only [RingHom.mem_ker, map_one, one_ne_zero] at h1
  by_cases hD0 : D = 0
  · intro hsim
    have hDX0 : D (X (0 : Fin 2)) = 0 := by simp [hD0]
    exact hnot_unit 0 (hsim.isUnit_of_apply_eq_zero hDX0 (X_ne_zero 0))
  · intro hsim
    obtain ⟨φ, hcase⟩ := isLocallyFinite_plane_classification_paper D hD hD0
    let D' := D.conjAlgEquiv φ
    have hsim' : D'.IsSimpleDifferentialRing :=
      (AlgEquiv.isSimpleDifferentialRing_iff φ
        (fun a ↦ by simp [D', Derivation.conjAlgEquiv_apply])).mp hsim
    rcases hcase with h1 | h2 | h3 | h4
    · rcases h1 with ⟨f, _, hD'⟩
      have hDX0 : D' (X (0 : Fin 2)) = 0 := by
        rw [show D' = _ from hD']
        simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact hnot_unit 0 (hsim'.isUnit_of_apply_eq_zero hDX0 (X_ne_zero 0))
    · rcases h2 with ⟨b, _, hD'⟩
      have hdiff :
          (Ideal.span {(X (1 : Fin 2) : MvPolynomial (Fin 2) K)}).IsDifferential D' := by
        refine Ideal.isDifferential_span_singleton_of_mem ?_
        have hDX1 : D' (X (1 : Fin 2)) = C b * X (1 : Fin 2) := by
          rw [show D' = _ from hD']
          simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
        rw [hDX1]
        exact Ideal.mul_mem_left _ (C b) (Ideal.subset_span (Set.mem_singleton _))
      exact hspan_proper_not_simple hdiff ⟨1, Set.mem_singleton _⟩ (by simp) hsim'
    · rcases h3 with ⟨a, m, _, _, hD'⟩
      have hdiff :
          (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K)}).IsDifferential D' := by
        refine Ideal.isDifferential_span_singleton_of_mem ?_
        have hDX0 : D' (X (0 : Fin 2)) = C a * X (0 : Fin 2) := by
          rw [show D' = _ from hD']
          simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
        rw [hDX0]
        exact Ideal.mul_mem_left _ (C a) (Ideal.subset_span (Set.mem_singleton _))
      exact hspan_proper_not_simple hdiff ⟨0, Set.mem_singleton _⟩ (by simp) hsim'
    · rcases h4 with ⟨a, b, c, d, hD'⟩
      let s : Set (MvPolynomial (Fin 2) K) := {X (0 : Fin 2), X (1 : Fin 2)}
      have hX0 : X (0 : Fin 2) ∈ Ideal.span s := Ideal.subset_span (by simp [s])
      have hX1 : X (1 : Fin 2) ∈ Ideal.span s := Ideal.subset_span (by simp [s])
      have hdiff : (Ideal.span s).IsDifferential D' := by
        rw [Ideal.isDifferential_span_iff]
        intro x hx
        rcases hx with rfl | rfl
        · have hDX0 : D' (X (0 : Fin 2)) = C a * X (0 : Fin 2) + C b * X (1 : Fin 2) := by
            rw [show D' = _ from hD']
            simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
          rw [hDX0]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ (C a) hX0)
            (Ideal.mul_mem_left _ (C b) hX1)
        · have hDX1 : D' (X (1 : Fin 2)) = C c * X (0 : Fin 2) + C d * X (1 : Fin 2) := by
            rw [show D' = _ from hD']
            simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
          rw [hDX1]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ (C c) hX0)
            (Ideal.mul_mem_left _ (C d) hX1)
      exact hspan_proper_not_simple hdiff ⟨0, by simp [s]⟩
        (by rintro x (rfl | rfl) <;> simp) hsim'

end Nontriviality

/-! ### 2. Normal Form 1: `f(X_0) ∂_1` (`Theorem \ref{th3.2}`) -/

section Theorem32

/-- **Theorem 3.2**: for `D = f(X_0) ∂_1` with nonzero `f : K[X]`, an
automorphism `ρ ∈ Aut_K(K[X_0, X_1])` lies in `D.isotropySubgroup` if and only if
`ρ(X_0) = α X_0 + β` and `ρ(X_1) = γ X_1 + p(X_0)` with `α, γ ∈ Kˣ`, `β ∈ K`, `p ∈ K[X]`, and
`f(α X_0 + β) = γ f(X_0)`. -/
theorem mem_isotropySubgroup_shearDeriv_iff {K : Type*} [Field K] [CharZero K]
    {f : K[X]} (hf : f ≠ 0) (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f •
        MvPolynomial.pderiv (1 : Fin 2)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (α γ : Kˣ) (β : K) (p : K[X]),
        ρ (X 0) = C (α : K) * X 0 + C β ∧
          ρ (X 1) = C (γ : K) * X 1 +
            Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) p ∧
          f.comp (Polynomial.C (α : K) * Polynomial.X + Polynomial.C β) =
            Polynomial.C (γ : K) * f := by
  intro D
  have hDX0 : D (X 0) = 0 := by
    rw [show D (X (0 : Fin 2)) =
      Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f *
        MvPolynomial.pderiv (1 : Fin 2) (X (0 : Fin 2)) from rfl,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  have hDX1 : D (X 1) =
      Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f := by
    rw [show D (X (1 : Fin 2)) =
      Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f *
        MvPolynomial.pderiv (1 : Fin 2) (X (1 : Fin 2)) from rfl,
      pderiv_X_self, mul_one]
  have hf_mv : Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f ≠ 0 := by
    intro h0
    have hev : bivarEquiv K (Polynomial.aeval (R := K) (X (0 : Fin 2)) f) = 0 := by
      rw [h0, map_zero]
    rw [bivarEquiv_aeval_X_zero, Polynomial.C_eq_zero] at hev
    exact hf hev
  have hform : ∀ σ ∈ D.isotropySubgroup, ∃ (q r p : K[X]),
      σ (X 0) = Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) q ∧
      σ (X 1) = Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) r * X 1 +
        Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) p ∧
      f.comp q = r * f := by
    intro σ hσ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_zero] at hσ
    rcases hσ with ⟨h0, h1⟩
    have hp0 : pderiv (1 : Fin 2) (σ (X 0)) = 0 := by
      change 0 = (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f) *
        pderiv (1 : Fin 2) (σ (X 0)) at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hf_mv
    obtain ⟨q, hq⟩ := (pderiv_one_eq_zero_iff (σ (X 0))).mp hp0
    have h1' : Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (f.comp q) =
        Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f *
          pderiv (1 : Fin 2) (σ (X 1)) := by
      rw [Polynomial.aeval_comp, ← hq, ← AlgEquiv.coe_toAlgHom σ, Polynomial.aeval_algHom_apply,
        AlgEquiv.coe_toAlgHom, h1]
      rfl
    have hp11 : pderiv (1 : Fin 2) (pderiv (1 : Fin 2) (σ (X 1))) = 0 := by
      have hp_deriv : pderiv (1 : Fin 2)
          (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f *
            pderiv (1 : Fin 2) (σ (X 1))) = 0 := by
        rw [← h1', Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero]
      rw [Derivation.leibniz, Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_zero, smul_zero, add_zero, smul_eq_mul] at hp_deriv
      exact (mul_eq_zero.mp hp_deriv).resolve_left hf_mv
    obtain ⟨p, r, hpr⟩ := (pderiv_one_pderiv_one_eq_zero_iff (σ (X 1))).mp hp11
    have hcomp : Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (f.comp q) =
        Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (r * f) := by
      rw [h1', hpr, map_add, Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_zero, zero_add, Derivation.leibniz, Derivation.map_aeval,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, pderiv_X_self, smul_eq_mul,
        smul_eq_mul, mul_one, mul_zero, add_zero, map_mul]
      ring
    have hfq : f.comp q = r * f := by
      have hbv := congrArg (bivarEquiv K) hcomp
      rw [bivarEquiv_aeval_X_zero, bivarEquiv_aeval_X_zero] at hbv
      exact Polynomial.C_injective hbv
    refine ⟨q, r, p, hq, ?_, hfq⟩
    rw [hpr, add_comm]
  constructor
  · intro hρ
    obtain ⟨q, r, p, hq, hrp, hfq⟩ := hform ρ hρ
    obtain ⟨q', r', p', hq', hrp', _⟩ := hform ρ⁻¹ ((D.isotropySubgroup).inv_mem hρ)
    have hcomp_q : Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (q'.comp q) =
        X 0 := by
      have h0 : ρ (ρ⁻¹ (X 0)) = X 0 := ρ.apply_symm_apply (X 0)
      change ρ (ρ⁻¹ (X 0)) = X 0 at h0
      rw [hq', ← AlgEquiv.coe_toAlgHom ρ, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        hq, ← Polynomial.aeval_comp] at h0
      exact h0
    have hqq' : q'.comp q = Polynomial.X := by
      have hbv := congrArg (bivarEquiv K) hcomp_q
      rw [bivarEquiv_aeval_X_zero, bivarEquiv_X_zero] at hbv
      exact Polynomial.C_injective hbv
    obtain ⟨α, β, hq_lin⟩ := linear_inv_pair_of_comp_eq_X hqq'
    have hcomp_r : r'.comp q * r = 1 := by
      have h1 : ρ (ρ⁻¹ (X 1)) = X 1 := ρ.apply_symm_apply (X 1)
      change ρ (ρ⁻¹ (X 1)) = X 1 at h1
      rw [hrp', map_add, map_mul, ← AlgEquiv.coe_toAlgHom ρ, ← Polynomial.aeval_algHom_apply,
        ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, hq, hrp, ← Polynomial.aeval_comp,
        ← Polynomial.aeval_comp] at h1
      have hbv := congrArg (bivarEquiv K) h1
      rw [map_add, map_mul, map_add, map_mul, bivarEquiv_aeval_X_zero, bivarEquiv_aeval_X_zero,
        bivarEquiv_aeval_X_zero, bivarEquiv_X_one] at hbv
      have hc1 := congrArg (fun Q : (K[X])[X] ↦ Q.coeff 1) hbv
      simp only [Polynomial.coeff_add, Polynomial.coeff_X, ↓reduceIte] at hc1
      simpa using hc1
    have hr_deg : r.natDegree = 0 := by
      have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hcomp_r
      have hr'0 : r'.comp q ≠ 0 := fun h0 ↦ by simp [h0] at hcomp_r
      have hsum : (r'.comp q).natDegree + r.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hr'0 hr0, hcomp_r, Polynomial.natDegree_one]
      omega
    obtain ⟨γ_val, hγ_eq⟩ := Polynomial.natDegree_eq_zero.mp hr_deg
    have hγ0 : γ_val ≠ 0 := fun h0 ↦ by
      rw [← hγ_eq, h0, Polynomial.C_0, mul_zero] at hcomp_r
      exact zero_ne_one hcomp_r
    let γ := Units.mk0 γ_val hγ0
    have hr_eq : r = Polynomial.C (γ : K) := hγ_eq.symm
    refine ⟨α, γ, β, p, ?_, ?_, ?_⟩
    · rw [hq, hq_lin]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    · rw [hrp, hr_eq, Polynomial.aeval_C, algebraMap_eq]
    · rw [hq_lin, hr_eq] at hfq
      exact hfq
  · rintro ⟨α, γ, β, p, hρ0, hρ1, hfq⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_zero, hρ0, hρ1]
    refine ⟨?_, ?_⟩
    · rw [D.map_add, Derivation.leibniz, deriv_C_eq_zero, deriv_C_eq_zero, hDX0]
      simp only [smul_zero, add_zero]
    · have h1 : D (C (γ : K) * X 1 + Polynomial.aeval (R := K) (X (0 : Fin 2)) p) =
          C (γ : K) * Polynomial.aeval (R := K) (X (0 : Fin 2)) f := by
        rw [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul,
          hDX1, Derivation.map_aeval, hDX0, smul_zero, add_zero]
      have h2 : ρ (Polynomial.aeval (R := K) (X (0 : Fin 2)) f) =
          Polynomial.aeval (R := K) (X (0 : Fin 2)) (f.comp (Polynomial.C (α : K) * Polynomial.X +
            Polynomial.C β)) := by
        rw [Polynomial.aeval_comp, ← AlgEquiv.coe_toAlgHom ρ, ← Polynomial.aeval_algHom_apply,
          AlgEquiv.coe_toAlgHom, hρ0]
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
      rw [h1, h2, hfq, map_mul, Polynomial.aeval_C, algebraMap_eq]

end Theorem32

/-! ### 3. Normal Form 2: `∂_0 + b X_1 ∂_1` and `∂_0` (`Theorem \ref{th3.3}`) -/

section Theorem33

/-- **Theorem 3.3**: for `D = ∂_0 + b X_1 ∂_1` with `b ≠ 0`,
`Aut_K(K[X_0, X_1])_D = { (X_0 + β, γ X_1) | β : K, γ : Kˣ }`. -/
theorem mem_isotropySubgroup_shiftScaleDeriv_iff {K : Type*} [Field K] [CharZero K]
    {b : K} (hb : b ≠ 0) (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      MvPolynomial.pderiv (0 : Fin 2) + (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (β : K) (γ : Kˣ), ρ (X 0) = X 0 + C β ∧ ρ (X 1) = C (γ : K) * X 1 := by
  intro D
  have hDX0 : D (X 0) = 1 := by
    simp [D, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hDX1 : D (X 1) = C b * X 1 := by
    simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  have hD_bivar : ∀ (p : MvPolynomial (Fin 2) K) (k : ℕ),
      (bivarEquiv K (D p)).coeff k =
        ((bivarEquiv K p).coeff k).derivative +
          Polynomial.C ((k : K) * b) * (bivarEquiv K p).coeff k := fun p k ↦ by
    rw [show D p = MvPolynomial.pderiv (0 : Fin 2) p +
      (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) p from rfl,
      map_add, Polynomial.coeff_add, coeff_bivarEquiv_pderiv_zero, coeff_bivar_C_X_one_pderiv_one]
  have hform : ∀ σ ∈ D.isotropySubgroup, ∃ (β : K) (c : K),
      σ (X 0) = X 0 + C β ∧ σ (X 1) = C c * X 1 := by
    intro σ hσ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_one, map_mul, algEquiv_C_eq] at hσ
    rcases hσ with ⟨h0, h1⟩
    have ha0 : ((bivarEquiv K (σ (X 0))).coeff 0).derivative = 1 := by
      have hc := congrArg (fun Q : (K[X])[X] ↦ Q.coeff 0) (congrArg (bivarEquiv K) h0.symm)
      rw [hD_bivar, Nat.cast_zero, zero_mul, Polynomial.C_0, zero_mul, add_zero,
        map_one, AddMonoidAlgebra.coeff_one_zero] at hc
      exact hc
    have hβ_ex : ∃ β : K, (bivarEquiv K (σ (X 0))).coeff 0 = Polynomial.X + Polynomial.C β := by
      have hd : ((bivarEquiv K (σ (X 0))).coeff 0 - Polynomial.X).derivative = 0 := by
        rw [Polynomial.derivative_sub, ha0, Polynomial.derivative_X, sub_self]
      obtain ⟨β, hβ⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hd)
      exact ⟨β, by linear_combination -hβ⟩
    obtain ⟨β, hβ⟩ := hβ_ex
    have hai : ∀ i : ℕ, 1 ≤ i → (bivarEquiv K (σ (X 0))).coeff i = 0 := fun i hi ↦ by
      have hc := congrArg (fun Q : (K[X])[X] ↦ Q.coeff i) (congrArg (bivarEquiv K) h0.symm)
      rw [hD_bivar, map_one, Polynomial.coeff_one] at hc
      simp only [show i ≠ 0 by omega, ↓reduceIte] at hc
      exact eq_of_ode_add_c_mul_eq_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb) _ hc
    have hb0 : (bivarEquiv K (σ (X 1))).coeff 0 = 0 := by
      have hc := congrArg (fun Q : (K[X])[X] ↦ Q.coeff 0) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul, Nat.cast_zero, zero_mul,
        Polynomial.C_0, zero_mul, add_zero] at hc
      exact eq_of_ode_add_c_mul_eq_zero (neg_ne_zero.mpr hb) _ (by
        rw [Polynomial.C_neg, neg_mul]; linear_combination hc)
    have hb1_ex : ∃ c : K, (bivarEquiv K (σ (X 1))).coeff 1 = Polynomial.C c := by
      have hc := congrArg (fun Q : (K[X])[X] ↦ Q.coeff 1) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul, Nat.cast_one, one_mul] at hc
      have hd : ((bivarEquiv K (σ (X 1))).coeff 1).derivative = 0 := by linear_combination hc
      obtain ⟨c, hc'⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hd)
      exact ⟨c, hc'.symm⟩
    obtain ⟨c, hc⟩ := hb1_ex
    have hbj : ∀ j : ℕ, 2 ≤ j → (bivarEquiv K (σ (X 1))).coeff j = 0 := fun j hj ↦ by
      have hc := congrArg (fun Q : (K[X])[X] ↦ Q.coeff j) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul] at hc
      have hne : ((j - 1 : ℕ) : K) * b ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb
      refine eq_of_ode_add_c_mul_eq_zero hne _ ?_
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, Polynomial.C_sub, sub_mul]
      linear_combination hc
    refine ⟨β, c, (bivarEquiv K).injective ?_, (bivarEquiv K).injective ?_⟩
    · rw [map_add, bivarEquiv_X_zero, bivarEquiv_C]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rcases n with _ | n
      · simpa using hβ
      · simpa using hai (n + 1) (by omega)
    · rw [map_mul, bivarEquiv_C, bivarEquiv_X_one]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rcases n with _ | _ | n
      · simpa using hb0
      · simpa using hc
      · simpa using hbj (n + 2) (by omega)
  constructor
  · intro hρ
    obtain ⟨β, c, h0, h1⟩ := hform ρ hρ
    have hc0 : c ≠ 0 := fun hc ↦ by
      rw [hc, C_0, zero_mul] at h1
      exact X_ne_zero (1 : Fin 2) (ρ.injective (h1.trans (map_zero ρ).symm))
    exact ⟨β, Units.mk0 c hc0, h0, h1⟩
  · rintro ⟨β, γ, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_one, map_mul, algEquiv_C_eq, h0, h1]
    refine ⟨?_, ?_⟩
    · rw [D.map_add, deriv_C_eq_zero, hDX0, add_zero]
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX1]
      ring

/-- **Remark following Theorem 3.3 (`b = 0`)**: for `D = ∂_0`,
`Aut_K(K[X_0, X_1])_D = { (X_0 + r(X_1), α X_1 + β) | α ∈ Kˣ, β ∈ K, r ∈ K[X] }`. -/
theorem mem_isotropySubgroup_pderiv_zero_iff {K : Type*} [Field K] [CharZero K]
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      MvPolynomial.pderiv (0 : Fin 2)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (α : Kˣ) (β : K) (r : K[X]),
        ρ (X 0) = X 0 +
          Polynomial.aeval (R := K) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) r ∧
          ρ (X 1) = C (α : K) * X 1 + C β := by
  intro D
  let sw := MvPolynomial.swapAut (R := K) (0 : Fin 2) 1
  have hconj : (MvPolynomial.pderiv (1 : Fin 2) :
      Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).conjAlgEquiv sw = D := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;>
      simp [D, sw, Derivation.conjAlgEquiv_apply, MvPolynomial.swapAut_symm,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hsw_mem : ρ ∈ D.isotropySubgroup ↔
      sw⁻¹ * ρ * sw ∈ (MvPolynomial.pderiv (1 : Fin 2) :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).isotropySubgroup := by
    rw [← hconj, Derivation.isotropySubgroup_conjAlgEquiv]
  have hth := mem_isotropySubgroup_shearDeriv_iff (f := (1 : K[X])) one_ne_zero (sw⁻¹ * ρ * sw)
  dsimp only at hth
  have hsimp : (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (1 : K[X])) •
      MvPolynomial.pderiv (1 : Fin 2) =
      (MvPolynomial.pderiv (1 : Fin 2) :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) := by
    rw [map_one, one_smul]
  rw [hsimp] at hth
  rw [hsw_mem, hth]
  have hsw_inv : ∀ x, sw (sw⁻¹ x) = x := fun x ↦ by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  constructor
  · rintro ⟨α, γ, β, p, h0, h1, hcomp⟩
    have hγ1 : (γ : K) = 1 := by
      have h := congrArg (fun q : K[X] ↦ q.coeff 0) hcomp
      simpa using h.symm
    refine ⟨α, β, p, ?_, ?_⟩
    · have h1' := congrArg sw h1
      change sw (sw⁻¹ (ρ (sw (X 1)))) = _ at h1'
      rw [hsw_inv, MvPolynomial.swapAut_X_right, map_add, map_mul, algEquiv_C_eq,
        MvPolynomial.swapAut_X_right, hγ1, C_1, one_mul, ← AlgEquiv.coe_toAlgHom sw,
        ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.swapAut_X_left] at h1'
      exact h1'
    · have h0' := congrArg sw h0
      change sw (sw⁻¹ (ρ (sw (X 0)))) = _ at h0'
      rw [hsw_inv, MvPolynomial.swapAut_X_left, map_add, map_mul, algEquiv_C_eq, algEquiv_C_eq,
        MvPolynomial.swapAut_X_left] at h0'
      exact h0'
  · rintro ⟨α, β, r, h0, h1⟩
    refine ⟨α, 1, β, r, ?_, ?_, by simp⟩
    · change sw⁻¹ (ρ (sw (X 0))) = _
      rw [MvPolynomial.swapAut_X_left, h1, map_add, map_mul, algEquiv_C_eq, algEquiv_C_eq,
        show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_right]
    · change sw⁻¹ (ρ (sw (X 1))) = _
      rw [MvPolynomial.swapAut_X_right, h0, map_add, Units.val_one, C_1, one_mul,
        ← AlgEquiv.coe_toAlgHom sw⁻¹, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_left,
        MvPolynomial.swapAut_X_right]

end Theorem33

/-! ### 4. Normal Form 3: `a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1` (`Theorem \ref{th3.4}`, Errata #1) -/

section Theorem34

/-- **Errata #1 counterexample (`Theorem \ref{th3.4}`)**: over `ℂ` (satisfying all standing
hypotheses), for `D = X_0 ∂_0 + (2 X_1 + X_0^2) ∂_1` (`a = 1, m = 2`), the paper's parametrization
`(α^m X_0, α X_1 + β X_0^m)` at `α = 2, β = 0` gives `ρ = (4 X_0, 2 X_1)`, which does not belong
to `D.isotropySubgroup` (`2 X_0^2 ≠ 16 X_0^2`). -/
theorem th34_counterexample :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      ((C (1 : ℂ) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)) +
        ((C (1 * (2 : ℕ) : ℂ) * X (1 : Fin 2) + X (0 : Fin 2) ^ 2) •
          MvPolynomial.pderiv (1 : Fin 2))
    let ρ := MvPolynomial.diagAut (Units.mk0 (2 ^ 2 : ℂ) (by norm_num))
      (Units.mk0 (2 : ℂ) (by norm_num))
    ρ ∉ D.isotropySubgroup := by
  intro D ρ hmem
  rw [Derivation.mem_isotropySubgroup_iff_commute] at hmem
  have h1 := hmem (X 1)
  have hDX1 : D (X 1) = C (2 : ℂ) * X 1 + X 0 ^ 2 := by
    simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  have hDρ1 : D (ρ (X 1)) = C (2 : ℂ) * (C (2 : ℂ) * X 1 + X 0 ^ 2) := by
    rw [diagAut_X_one, Units.val_mk0, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero,
      smul_eq_mul, hDX1]
  have hρD1 : ρ (D (X 1)) = C (2 : ℂ) * (C (2 : ℂ) * X 1) + (C (4 : ℂ) * X 0) ^ 2 := by
    rw [hDX1, map_add, map_mul, map_pow, algEquiv_C_eq, diagAut_X_zero, diagAut_X_one]
    simp only [Units.val_mk0]
    norm_num
  rw [hρD1, hDρ1] at h1
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 2)) h1
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have hx02 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  simp only [mul_add, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul, coeff_X, hne01, ↓reduceIte, hx02, coeff_monomial] at hc
  norm_num at hc

/-- **Literal disproof of `Theorem \ref{th3.4}`**: over `ℂ` (satisfying `[Field ℂ]`,
`[IsAlgClosed ℂ]`, `[CharZero ℂ]`), the compiled statement with `(α^m X_0, α X_1 + β X_0^m)` is
false. -/
theorem th34_literal_disproof :
    ¬ (∀ (a : ℂ), a ≠ 0 → ∀ (m : ℕ), 2 ≤ m →
      ∀ (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
        let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
          (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
            (C (a * (m : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
              MvPolynomial.pderiv (1 : Fin 2)
        ρ ∈ D.isotropySubgroup ↔
          ∃ (α : ℂˣ) (β : ℂ),
            ρ (X 0) = C ((α : ℂ) ^ m) * X 0 ∧
              ρ (X 1) = C (α : ℂ) * X 1 + C β * X 0 ^ m) := by
  intro hclaim
  let ρ := MvPolynomial.diagAut (Units.mk0 (2 ^ 2 : ℂ) (by norm_num))
    (Units.mk0 (2 : ℂ) (by norm_num))
  have hiff := hclaim 1 one_ne_zero 2 le_rfl ρ
  dsimp only at hiff
  let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    ((C (1 : ℂ) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)) +
      ((C (1 * (2 : ℕ) : ℂ) * X (1 : Fin 2) + X (0 : Fin 2) ^ 2) •
        MvPolynomial.pderiv (1 : Fin 2))
  have hD_eq : ((C (1 : ℂ) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
      (C ((1 : ℂ) * ((2 : ℕ) : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ 2) •
        MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)) = D := by
    simp only [D]
  rw [hD_eq] at hiff
  have hmem : ρ ∈ D.isotropySubgroup := hiff.mpr ⟨Units.mk0 2 (by norm_num), 0,
    by simp [ρ, diagAut_X_zero], by simp [ρ, diagAut_X_one]⟩
  exact th34_counterexample hmem

/-- **Sharp Repaired Theorem 3.4**: for `D = a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1`
with `a ≠ 0` and `m ≥ 1`,
`Aut_K(K[X_0, X_1])_D = { (c X_0, c^m X_1 + β X_0^m) | c ∈ Kˣ, β ∈ K }`. -/
theorem mem_isotropySubgroup_powerShearDeriv_iff {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
        (C (a * (m : K)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
          MvPolynomial.pderiv (1 : Fin 2)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (c : Kˣ) (β : K),
        ρ (X 0) = C (c : K) * X 0 ∧
          ρ (X 1) = C ((c : K) ^ m) * X 1 + C β * X 0 ^ m := by
  intro D
  have hDX0 : D (X 0) = C a * X 0 := by
    simp [D, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  have hDX1 : D (X 1) = C (a * (m : K)) * X 1 + X 0 ^ m := by
    simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  have hD_bivar : ∀ (p : MvPolynomial (Fin 2) K) (k : ℕ),
      (bivarEquiv K (D p)).coeff k =
        Polynomial.C a * Polynomial.X * ((bivarEquiv K p).coeff k).derivative +
          Polynomial.C (a * (m : K) * (k : K)) * (bivarEquiv K p).coeff k +
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * (bivarEquiv K p).coeff (k + 1) := by
    intro p k
    rw [show D p = (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) p +
      (C (a * (m : K)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
        MvPolynomial.pderiv (1 : Fin 2) p from rfl,
      add_smul, ← add_assoc, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add,
      coeff_bivar_C_X_zero_pderiv_zero, coeff_bivar_C_X_one_pderiv_one]
    have h2 : (bivarEquiv K ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ m •
        MvPolynomial.pderiv (1 : Fin 2) p)).coeff k =
        Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * (bivarEquiv K p).coeff (k + 1) := by
      rw [smul_eq_mul, map_mul, map_pow, bivarEquiv_X_zero, bivarEquiv_pderiv_one,
        ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, Nat.cast_add,
        Nat.cast_one, Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
      ring
    rw [h2, mul_comm (k : K) (a * (m : K)), mul_assoc a]
  have hform : ∀ σ ∈ D.isotropySubgroup, ∃ (c β : K),
      σ (X 0) = C c * X 0 ∧ σ (X 1) = C (c ^ m) * X 1 + C β * X 0 ^ m := by
    intro σ hσ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_add, map_mul, map_pow,
      algEquiv_C_eq, algEquiv_C_eq] at hσ
    rcases hσ with ⟨h0, h1⟩
    let Q0 := bivarEquiv K (σ (X 0))
    have hode0 : ∀ k : ℕ,
        Polynomial.C a * Polynomial.X * (Q0.coeff k).derivative +
          Polynomial.C (a * ((m : K) * (k : K) - 1)) * Q0.coeff k +
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * Q0.coeff (k + 1) = 0 := fun k ↦ by
      have hc := congrArg (fun R : (K[X])[X] ↦ R.coeff k) (congrArg (bivarEquiv K) h0.symm)
      rw [hD_bivar, bivarEquiv_C_mul, Polynomial.coeff_C_mul] at hc
      change Polynomial.C a * Polynomial.X * (Q0.coeff k).derivative +
          Polynomial.C (a * (m : K) * (k : K)) * Q0.coeff k +
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * Q0.coeff (k + 1) =
          Polynomial.C a * Q0.coeff k at hc
      simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1] at hc ⊢
      linear_combination hc
    have ha_top2 : ∀ n k : ℕ, 2 ≤ k → Q0.natDegree < n + k → Q0.coeff k = 0 := by
      intro n
      induction n with
      | zero =>
        intro k _ hlt
        rw [Nat.zero_add] at hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      | succ n ih =>
        intro k hk hlt
        have hQ1 : Q0.coeff (k + 1) = 0 := ih (k + 1) (by omega) (by omega)
        have hode_k := hode0 k
        rw [hQ1, mul_zero, add_zero] at hode_k
        have hmk_le : 1 ≤ m * k := by nlinarith
        have hC_a : Polynomial.C a * (Polynomial.X * (Q0.coeff k).derivative +
            Polynomial.C ((m * k - 1 : ℕ) : K) * Q0.coeff k) = 0 := by
          have hmk : ((m * k - 1 : ℕ) : K) = (m : K) * (k : K) - 1 := by
            rw [Nat.cast_sub hmk_le, Nat.cast_mul, Nat.cast_one]
          rw [hmk, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul]
          exact hode_k
        have hinner := (mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha)
        have hXeq : Polynomial.X * (Q0.coeff k).derivative =
            -(Polynomial.C ((m * k - 1 : ℕ) : K) * Q0.coeff k) :=
          eq_neg_of_add_eq_zero_left hinner
        have hpos : 2 ≤ m * k := by nlinarith
        exact eq_zero_of_X_mul_derivative_eq_neg_mul (by omega : 1 ≤ m * k - 1) hXeq
    have ha_ge2 : ∀ k : ℕ, 2 ≤ k → Q0.coeff k = 0 := fun k hk ↦
      ha_top2 (Q0.natDegree + 1) k hk (by omega)
    have ha1 : Q0.coeff 1 = 0 := by
      have hode1 := hode0 1
      rw [ha_ge2 2 (by omega), mul_zero, add_zero, Nat.cast_one, mul_one] at hode1
      by_cases hm1 : m = 1
      · subst hm1
        rw [Nat.cast_one, sub_self, mul_zero, Polynomial.C_0, zero_mul, add_zero] at hode1
        have hder1 : (Q0.coeff 1).derivative = 0 :=
          (mul_eq_zero.mp hode1).resolve_left
            (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) Polynomial.X_ne_zero)
        obtain ⟨u, hu⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder1)
        have hode_0 := hode0 0
        rw [Nat.cast_zero, mul_zero, zero_sub, mul_neg, mul_one, zero_add, Nat.cast_one,
          Polynomial.C_1, one_mul, pow_one, ← hu] at hode_0
        have hc1 := congrArg (fun r : K[X] ↦ r.coeff 1) hode_0
        rw [Polynomial.coeff_add, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
          mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hc1
        simp only [Nat.cast_zero, zero_add, mul_one, ↓reduceIte] at hc1
        have hu0 : u = 0 := by linear_combination hc1
        rw [← hu, hu0, Polynomial.C_0]
      · have hC_a : Polynomial.C a * (Polynomial.X * (Q0.coeff 1).derivative +
            Polynomial.C ((m - 1 : ℕ) : K) * Q0.coeff 1) = 0 := by
          rw [Nat.cast_sub hm, Nat.cast_one, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul]
          exact hode1
        have hinner := (mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha)
        have hXeq : Polynomial.X * (Q0.coeff 1).derivative =
            -(Polynomial.C ((m - 1 : ℕ) : K) * Q0.coeff 1) := eq_neg_of_add_eq_zero_left hinner
        exact eq_zero_of_X_mul_derivative_eq_neg_mul (by omega) hXeq
    have ha0_eq : ∃ c : K, Q0.coeff 0 = Polynomial.C c * Polynomial.X := by
      have hode_0 := hode0 0
      rw [ha1, mul_zero, add_zero, Nat.cast_zero, mul_zero, zero_sub, mul_neg, mul_one] at hode_0
      have hC_a : Polynomial.C a * (Polynomial.X * (Q0.coeff 0).derivative - Q0.coeff 0) = 0 := by
        rw [mul_sub, ← mul_assoc, Polynomial.C_neg, neg_mul] at *
        linear_combination hode_0
      have hinner := (mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha)
      exact eq_C_mul_X_of_X_mul_derivative_eq (sub_eq_zero.mp hinner)
    obtain ⟨c, hc⟩ := ha0_eq
    have hσ0 : σ (X 0) = C c * X 0 := by
      apply (bivarEquiv K).injective
      rw [bivarEquiv_C_mul, bivarEquiv_X_zero]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      rcases k with _ | k
      · simp [Q0, hc]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, ↓reduceIte,
          mul_zero]
        rcases k with _ | k
        · exact ha1
        · exact ha_ge2 (k + 2) (by omega)
    let Q1 := bivarEquiv K (σ (X 1))
    have hode1 : ∀ k : ℕ,
        Polynomial.C a * Polynomial.X * (Q1.coeff k).derivative +
          Polynomial.C (a * (m : K) * ((k : K) - 1)) * Q1.coeff k +
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * Q1.coeff (k + 1) =
          if k = 0 then Polynomial.C (c ^ m) * Polynomial.X ^ m else 0 := fun k ↦ by
      have hk := congrArg (fun R : (K[X])[X] ↦ R.coeff k) (congrArg (bivarEquiv K) h1.symm)
      rw [hD_bivar, map_add (bivarEquiv K), bivarEquiv_C_mul, hσ0, map_pow, bivarEquiv_C_mul,
        bivarEquiv_X_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hk
      have hcm : (Polynomial.C (Polynomial.C c) * Polynomial.C Polynomial.X) ^ m =
          Polynomial.C (Polynomial.C (c ^ m) * Polynomial.X ^ m) := by
        simp only [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_mul]
      change Polynomial.C a * Polynomial.X * (Q1.coeff k).derivative +
          Polynomial.C (a * (m : K) * (k : K)) * Q1.coeff k +
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ m * Q1.coeff (k + 1) =
          Polynomial.C (a * (m : K)) * Q1.coeff k +
            ((Polynomial.C (Polynomial.C c) * Polynomial.C Polynomial.X) ^ m).coeff k at hk
      rw [hcm, Polynomial.coeff_C] at hk
      simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1, sub_mul,
        mul_sub] at hk ⊢
      split_ifs at hk ⊢ <;> linear_combination hk
    have hb_top : ∀ n k : ℕ, 2 ≤ k → Q1.natDegree < n + k → Q1.coeff k = 0 := by
      intro n
      induction n with
      | zero =>
        intro k _ hlt
        rw [Nat.zero_add] at hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      | succ n ih =>
        intro k hk hlt
        have hQ1 : Q1.coeff (k + 1) = 0 := ih (k + 1) (by omega) (by omega)
        have hode_k := hode1 k
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hQ1, mul_zero, add_zero] at hode_k
        have hC_a : Polynomial.C a * (Polynomial.X * (Q1.coeff k).derivative +
            Polynomial.C ((m * (k - 1) : ℕ) : K) * Q1.coeff k) = 0 := by
          have hmkl : ((m * (k - 1) : ℕ) : K) = (m : K) * ((k : K) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hmkl, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc a]
          exact hode_k
        have hinner := (mul_eq_zero.mp hC_a).resolve_left (Polynomial.C_ne_zero.mpr ha)
        have hXeq : Polynomial.X * (Q1.coeff k).derivative =
            -(Polynomial.C ((m * (k - 1) : ℕ) : K) * Q1.coeff k) :=
          eq_neg_of_add_eq_zero_left hinner
        have hpos : 1 ≤ m * (k - 1) := Nat.mul_pos hm (by omega)
        exact eq_zero_of_X_mul_derivative_eq_neg_mul hpos hXeq
    have hb_ge2 : ∀ k : ℕ, 2 ≤ k → Q1.coeff k = 0 := fun k hk ↦
      hb_top (Q1.natDegree + 1) k hk (by omega)
    have hb1_ex : ∃ α : K, Q1.coeff 1 = Polynomial.C α := by
      have hode_1 := hode1 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), hb_ge2 2 (by omega), mul_zero,
        add_zero, Nat.cast_one, sub_self, mul_zero, Polynomial.C_0, zero_mul, add_zero] at hode_1
      have hder1 : (Q1.coeff 1).derivative = 0 :=
        (mul_eq_zero.mp hode_1).resolve_left
          (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) Polynomial.X_ne_zero)
      obtain ⟨α, hα⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder1)
      exact ⟨α, hα.symm⟩
    obtain ⟨α, hα⟩ := hb1_ex
    have hode_0 := hode1 0
    simp only [↓reduceIte] at hode_0
    rw [Nat.cast_zero, zero_sub, mul_neg, mul_one, zero_add,
      Nat.cast_one, Polynomial.C_1, one_mul, hα] at hode_0
    have hcoeff_m := congrArg (fun r : K[X] ↦ r.coeff m) hode_0
    have hm_sub : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul] at hcoeff_m
    conv_lhs at hcoeff_m =>
      arg 1; arg 1; arg 2; rw [hm_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    rw [← hm_sub, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ m), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one] at hcoeff_m
    have hα_cm : α = c ^ m := by
      have hm_cast : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
        rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      rw [hm_cast] at hcoeff_m
      linear_combination hcoeff_m
    have h0_eq : Polynomial.X * (Q1.coeff 0).derivative =
        Polynomial.C (m : K) * Q1.coeff 0 := by
      have hdiff : Polynomial.C a * (Polynomial.X * (Q1.coeff 0).derivative -
          Polynomial.C (m : K) * Q1.coeff 0) = 0 := by
        rw [Polynomial.C_neg, neg_mul] at hode_0
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul]
        have heq_cm : Polynomial.C α * Polynomial.X ^ m =
            Polynomial.C (c ^ m) * Polynomial.X ^ m := by rw [hα_cm]
        linear_combination hode_0 - heq_cm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Polynomial.C_ne_zero.mpr ha))
    obtain ⟨β, hβ⟩ := eq_C_mul_X_pow_of_X_mul_derivative_eq_mul m h0_eq
    refine ⟨c, β, hσ0, (bivarEquiv K).injective ?_⟩
    rw [map_add, bivarEquiv_C_mul, bivarEquiv_X_one, bivarEquiv_C_mul,
      map_pow (bivarEquiv K), bivarEquiv_X_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rcases k with _ | _ | k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, zero_ne_one, ↓reduceIte,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C, zero_add]
      exact hβ
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, ↓reduceIte, ← Polynomial.C_pow,
        ← Polynomial.C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, add_zero]
      rw [hα, hα_cm]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, ↓reduceIte, ← Polynomial.C_pow,
        ← Polynomial.C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, add_zero]
      exact hb_ge2 (k + 2) (by omega)
  constructor
  · intro hρ
    obtain ⟨c, β, h0, h1⟩ := hform ρ hρ
    have hc0 : c ≠ 0 := fun hc ↦ by
      rw [hc, C_0, zero_mul] at h0
      exact X_ne_zero (0 : Fin 2) (ρ.injective (h0.trans (map_zero ρ).symm))
    exact ⟨Units.mk0 c hc0, β, h0, h1⟩
  · rintro ⟨c, β, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, map_add, map_mul, map_pow,
      algEquiv_C_eq, algEquiv_C_eq, h0, h1]
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul, hDX0]
      ring
    · rw [D.map_add, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul,
        hDX1, Derivation.leibniz, deriv_C_eq_zero, smul_zero, add_zero, smul_eq_mul,
        Derivation.leibniz_pow, hDX0, nsmul_eq_mul, smul_eq_mul]
      have hpow : X (0 : Fin 2) ^ (m - 1) * (C a * X (0 : Fin 2)) = C a * X (0 : Fin 2) ^ m := by
        calc X (0 : Fin 2) ^ (m - 1) * (C a * X (0 : Fin 2)) =
              C a * (X (0 : Fin 2) ^ (m - 1) * X (0 : Fin 2)) := by ring
          _ = C a * X (0 : Fin 2) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hpow, mul_pow, ← C_pow, ← map_natCast (C : K →+* MvPolynomial (Fin 2) K) m]
      simp only [C_mul]
      ring

end Theorem34

end Papers.arxiv_2603_23709

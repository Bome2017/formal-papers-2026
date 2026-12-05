module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Wilson, "A face-isolation proof of
   the two-variable Gaussian Moments Conjecture", arXiv:2607.23887,
   https://arxiv.org/abs/2607.23887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Algebraic Specialization (`lem:spec`)

Formalization of Section 3 (`\label{sec:spec}`, equation `\eqref{eq:momentexp}`, Lemma
`\ref{lem:spec}`, and Remark `\ref{rem:supportonly}`) of Michael Wilson, *A face-isolation proof
of the two-variable Gaussian Moments Conjecture* (`arXiv:2607.23887`), proved under standard Lean
axioms.

We define the algebraic diagonal moment functional `zwDiagonalMomentFunctional` sending
`Z^a W^b` to `δ_{ab} a!` over any commutative ring `R`, derive the multinomial expansion
`\eqref{eq:momentexp}` as a polynomial `momentPoly S m : MvPolynomial S ℚ` in the coefficients,
and apply Hilbert's Nullstellensatz together with Rabinowitsch's trick to show that if a
polynomial supported on `S ⊂ ℕ × ℕ` has vanishing diagonal moments over `ℂ`, then there exists a
polynomial with the exact same support and coefficients in `AlgebraicClosure ℚ` whose diagonal
moments also all vanish.
-/

public section

namespace Papers.arxiv_2607_23887

/-! ### Exponent pairs for `ℂ[Z, W]` -/

/-- Exponent vector in `Fin 2 →₀ ℕ` corresponding to `(a, b) ∈ ℕ × ℕ`, representing `Z^a W^b`. -/
noncomputable def zwPair (α : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 α.1 + Finsupp.single 1 α.2

/-- Definitional equation for `zwPair`. -/
theorem zwPair_def (α : ℕ × ℕ) :
    zwPair α = Finsupp.single 0 α.1 + Finsupp.single 1 α.2 := by
  rfl

@[simp]
theorem zwPair_apply_zero (α : ℕ × ℕ) : zwPair α 0 = α.1 := by
  simp [zwPair_def]

@[simp]
theorem zwPair_apply_one (α : ℕ × ℕ) : zwPair α 1 = α.2 := by
  simp [zwPair_def]

@[simp]
theorem zwPair_zero : zwPair (0, 0) = 0 := by
  simp [zwPair_def]

@[simp]
theorem zwPair_inj {α β : ℕ × ℕ} : zwPair α = zwPair β ↔ α = β := by
  constructor
  · intro h
    ext
    · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  · rintro rfl
    rfl

theorem zwPair_injective : Function.Injective zwPair :=
  fun _ _ h ↦ zwPair_inj.mp h

/-- Recover the pair `(β 0, β 1) ∈ ℕ × ℕ` from an exponent vector `β : Fin 2 →₀ ℕ`. -/
def pairOfExp (β : Fin 2 →₀ ℕ) : ℕ × ℕ :=
  (β 0, β 1)

/-- Definitional equation for `pairOfExp`. -/
theorem pairOfExp_def (β : Fin 2 →₀ ℕ) : pairOfExp β = (β 0, β 1) := by
  rfl

@[simp]
theorem pairOfExp_apply (β : Fin 2 →₀ ℕ) : pairOfExp β = (β 0, β 1) := by
  rfl

theorem pairOfExp_zwPair (α : ℕ × ℕ) : pairOfExp (zwPair α) = α := by
  ext <;> simp

theorem zwPair_pairOfExp (β : Fin 2 →₀ ℕ) : zwPair (pairOfExp β) = β := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem zwPair_coords (β : Fin 2 →₀ ℕ) : zwPair (β 0, β 1) = β := by
  simpa using zwPair_pairOfExp β

/-- Monomial representation of `C c * X 0 ^ α.1 * X 1 ^ α.2`. -/
theorem monomial_zwPair_eq {R : Type*} [CommRing R] (c : R) (α : ℕ × ℕ) :
    MvPolynomial.monomial (zwPair α) c =
      MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ α.1 * MvPolynomial.X (1 : Fin 2) ^ α.2 := by
  rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, zwPair_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, mul_one]

/-- Every polynomial `P ∈ R[Z, W]` decomposes as a sum over `P.support.image pairOfExp`. -/
theorem eq_sum_support_pairOfExp {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    P = ∑ α ∈ P.support.image pairOfExp,
      MvPolynomial.C (P.coeff (zwPair α)) *
        MvPolynomial.X (0 : Fin 2) ^ α.1 * MvPolynomial.X (1 : Fin 2) ^ α.2 := by
  classical
  conv_lhs => rw [P.as_sum]
  symm
  rw [Finset.sum_image (fun β₁ _ β₂ _ h ↦ by
    have h' := congrArg zwPair h
    rwa [zwPair_pairOfExp, zwPair_pairOfExp] at h')]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [zwPair_pairOfExp, ← monomial_zwPair_eq, zwPair_pairOfExp]

/-- The support of a sum of distinct `(Z, W)`-monomials with nonzero coefficients. -/
theorem support_sum_zwPair {R : Type*} [CommRing R] (S : Finset (ℕ × ℕ))
    {c : (ℕ × ℕ) → R} (hc : ∀ α ∈ S, c α ≠ 0) :
    (∑ α ∈ S,
        MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
          MvPolynomial.X (1 : Fin 2) ^ α.2).support =
      S.image zwPair := by
  classical
  have hsum :
      (∑ α ∈ S, MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
          MvPolynomial.X (1 : Fin 2) ^ α.2) =
        ∑ α ∈ S, MvPolynomial.monomial (zwPair α) (c α) :=
    Finset.sum_congr rfl fun α _ ↦ (monomial_zwPair_eq (c α) α).symm
  rw [hsum]
  ext β
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.mem_image]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro hne
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hnot ⟨α, hα, heq⟩)
  · rintro ⟨α, hα, rfl⟩
    rw [Finset.sum_eq_single_of_mem α hα]
    · simp [hc α hα]
    · intro γ _ hγα
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hγα (zwPair_injective h))

/-! ### Algebraic diagonal moment functional `\eqref{eq:moments}` -/

/-- The algebraic Gaussian moment functional on `R[Z, W]`, sending `Z^a W^b` to `δ_{ab} a!`. -/
noncomputable def zwDiagonalMomentFunctional {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₗ[R] R where
  toFun P := ∑ β ∈ P.support, if β 0 = β 1 then P.coeff β * ((β 0).factorial : R) else 0
  map_add' P Q := by
    classical
    let T := P.support ∪ Q.support
    have hP :
        (∑ β ∈ P.support, if β 0 = β 1 then P.coeff β * ((β 0).factorial : R) else 0) =
          ∑ β ∈ T, if β 0 = β 1 then P.coeff β * ((β 0).factorial : R) else 0 := by
      refine Finset.sum_subset Finset.subset_union_left fun β _ hβ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hβ]
      simp
    have hQ :
        (∑ β ∈ Q.support, if β 0 = β 1 then Q.coeff β * ((β 0).factorial : R) else 0) =
          ∑ β ∈ T, if β 0 = β 1 then Q.coeff β * ((β 0).factorial : R) else 0 := by
      refine Finset.sum_subset Finset.subset_union_right fun β _ hβ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hβ]
      simp
    have hPQ :
        (∑ β ∈ (P + Q).support,
            if β 0 = β 1 then (P + Q).coeff β * ((β 0).factorial : R) else 0) =
          ∑ β ∈ T, if β 0 = β 1 then (P + Q).coeff β * ((β 0).factorial : R) else 0 := by
      refine Finset.sum_subset MvPolynomial.support_add fun β _ hβ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hβ]
      simp
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hcoeff : (P + Q).coeff β = P.coeff β + Q.coeff β := by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hcoeff]
    split_ifs <;> ring
  map_smul' c P := by
    classical
    simp only [RingHom.id_apply]
    have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
    have hcP :
        (∑ β ∈ (c • P).support,
            if β 0 = β 1 then (c • P).coeff β * ((β 0).factorial : R) else 0) =
          ∑ β ∈ P.support, if β 0 = β 1 then (c • P).coeff β * ((β 0).factorial : R) else 0 := by
      refine Finset.sum_subset hsub fun β _ hβ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hβ]
      simp
    rw [hcP, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs <;> ring

/-- Definitional formula for `zwDiagonalMomentFunctional`. -/
theorem zwDiagonalMomentFunctional_def {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) :
    zwDiagonalMomentFunctional P =
      ∑ β ∈ P.support, if β 0 = β 1 then P.coeff β * ((β 0).factorial : R) else 0 := by
  rfl

@[simp]
theorem zwDiagonalMomentFunctional_monomial {R : Type*} [CommRing R]
    (β : Fin 2 →₀ ℕ) (r : R) :
    zwDiagonalMomentFunctional (MvPolynomial.monomial β r) =
      if β 0 = β 1 then r * ((β 0).factorial : R) else 0 := by
  classical
  rw [zwDiagonalMomentFunctional_def]
  have hsub : (MvPolynomial.monomial β r).support ⊆ {β} := MvPolynomial.support_monomial_subset
  rw [Finset.sum_subset hsub]
  · simp
  · intro γ _ hγ
    rw [MvPolynomial.notMem_support_iff.mp hγ]
    simp

theorem zwDiagonalMomentFunctional_zwPair {R : Type*} [CommRing R]
    (a b : ℕ) (r : R) :
    zwDiagonalMomentFunctional (MvPolynomial.monomial (zwPair (a, b)) r) =
      if a = b then r * (a.factorial : R) else 0 := by
  simp

@[simp]
theorem zwDiagonalMomentFunctional_C_mul_X_pow {R : Type*} [CommRing R]
    (r : R) (a b : ℕ) :
    zwDiagonalMomentFunctional
        (MvPolynomial.C r * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b) =
      if a = b then r * (a.factorial : R) else 0 := by
  rw [← monomial_zwPair_eq r (a, b)]
  simp

@[simp]
theorem zwDiagonalMomentFunctional_X_pow {R : Type*} [CommRing R] (a b : ℕ) :
    zwDiagonalMomentFunctional
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ a *
          MvPolynomial.X (1 : Fin 2) ^ b) =
      if a = b then (a.factorial : R) else 0 := by
  simpa using zwDiagonalMomentFunctional_C_mul_X_pow (1 : R) a b

@[simp]
theorem zwDiagonalMomentFunctional_C {R : Type*} [CommRing R] (r : R) :
    zwDiagonalMomentFunctional (MvPolynomial.C r) = r := by
  simpa using zwDiagonalMomentFunctional_C_mul_X_pow r 0 0

/-- Base change commutes with `zwDiagonalMomentFunctional`. -/
theorem zwDiagonalMomentFunctional_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : MvPolynomial (Fin 2) R) :
    zwDiagonalMomentFunctional (MvPolynomial.map φ P) = φ (zwDiagonalMomentFunctional P) := by
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.map_monomial, zwDiagonalMomentFunctional_monomial,
    zwDiagonalMomentFunctional_monomial]
  split_ifs <;> simp

/-! ### Moment polynomial `\eqref{eq:momentexp}` -/

/-- The `m`-th moment polynomial `\varphi_m ∈ ℚ[c_α : α ∈ S]` from `\eqref{eq:momentexp}`. -/
noncomputable def momentPoly (S : Finset (ℕ × ℕ)) (m : ℕ) : MvPolynomial S ℚ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) m,
    if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
      MvPolynomial.C
          (((Nat.multinomial Finset.univ k * (∑ α : S, k α * α.1.1).factorial : ℕ) : ℚ)) *
        ∏ α : S, MvPolynomial.X α ^ k α
    else 0

/-- Definitional formula for `momentPoly`. -/
theorem momentPoly_def (S : Finset (ℕ × ℕ)) (m : ℕ) :
    momentPoly S m =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) m,
        if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
          MvPolynomial.C
              (((Nat.multinomial Finset.univ k *
                (∑ α : S, k α * α.1.1).factorial : ℕ) : ℚ)) *
            ∏ α : S, MvPolynomial.X α ^ k α
        else 0 := by
  rfl

/-- Evaluation of `momentPoly S m` in any `ℚ`-algebra `R`. -/
theorem aeval_momentPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Finset (ℕ × ℕ)) (m : ℕ) (c : S → R) :
    MvPolynomial.aeval c (momentPoly S m) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) m,
        if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
          ((Nat.multinomial Finset.univ k : R) * ∏ α : S, c α ^ k α) *
            ((∑ α : S, k α * α.1.1).factorial : R)
        else 0 := by
  rw [momentPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [map_mul, map_natCast, map_prod, map_pow, MvPolynomial.aeval_X, Nat.cast_mul]
    ring
  · simp

/-- Equation `\eqref{eq:momentexp}` over any commutative ring `R`. -/
theorem zwDiagonalMomentFunctional_pow_eq_sum {R : Type*} [CommRing R]
    (S : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → R) (m : ℕ) :
    zwDiagonalMomentFunctional
        ((∑ α ∈ S,
            MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
              MvPolynomial.X (1 : Fin 2) ^ α.2) ^ m) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) m,
        if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
          ((Nat.multinomial Finset.univ k : R) * ∏ α : S, c α.1 ^ k α) *
            ((∑ α : S, k α * α.1.1).factorial : R)
        else 0 := by
  rw [← Finset.sum_coe_sort S (fun α ↦
      MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.2)]
  rw [Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset S)
      (fun α : S ↦ MvPolynomial.C (c α.1) * MvPolynomial.X (0 : Fin 2) ^ α.1.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.1.2) m]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod :
      ∏ α : S,
          (MvPolynomial.C (c α.1) * MvPolynomial.X (0 : Fin 2) ^ α.1.1 *
            MvPolynomial.X (1 : Fin 2) ^ α.1.2) ^ k α =
        MvPolynomial.C (∏ α : S, c α.1 ^ k α) *
          MvPolynomial.X (0 : Fin 2) ^ (∑ α : S, k α * α.1.1) *
          MvPolynomial.X (1 : Fin 2) ^ (∑ α : S, k α * α.1.2) := by
    have hC :
        (∏ α : S, (MvPolynomial.C (σ := Fin 2) (c α.1)) ^ k α) =
          MvPolynomial.C (σ := Fin 2) (∏ α : S, c α.1 ^ k α) := by
      simp_rw [← map_pow]
      exact (map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) _ _).symm
    simp_rw [mul_pow, Finset.prod_mul_distrib, hC, ← pow_mul]
    have h0 :
        (∏ α : S, (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (α.1.1 * k α)) =
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (∑ α : S, k α * α.1.1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    have h1 :
        (∏ α : S, (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (α.1.2 * k α)) =
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (∑ α : S, k α * α.1.2) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    rw [h0, h1]
  have hterm :
      (Nat.multinomial Finset.univ k : MvPolynomial (Fin 2) R) *
          ∏ α : S,
            (MvPolynomial.C (c α.1) * MvPolynomial.X (0 : Fin 2) ^ α.1.1 *
              MvPolynomial.X (1 : Fin 2) ^ α.1.2) ^ k α =
        MvPolynomial.C ((Nat.multinomial Finset.univ k : R) * ∏ α : S, c α.1 ^ k α) *
          MvPolynomial.X (0 : Fin 2) ^ (∑ α : S, k α * α.1.1) *
          MvPolynomial.X (1 : Fin 2) ^ (∑ α : S, k α * α.1.2) := by
    rw [hprod, ← MvPolynomial.C_eq_natCast, map_mul]
    ring
  rw [hterm, zwDiagonalMomentFunctional_C_mul_X_pow]

/-- Equation `\eqref{eq:momentexp}` identifying `zwDiagonalMomentFunctional (P^m)` with the
evaluation of `momentPoly S m`. -/
theorem zwDiagonalMomentFunctional_pow_eq_aeval_momentPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → R) (m : ℕ) :
    zwDiagonalMomentFunctional
        ((∑ α ∈ S,
            MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
              MvPolynomial.X (1 : Fin 2) ^ α.2) ^ m) =
      MvPolynomial.aeval (fun α : S ↦ c α.1) (momentPoly S m) := by
  rw [zwDiagonalMomentFunctional_pow_eq_sum, aeval_momentPoly]

/-! ### Algebraic specialization via Rabinowitsch and the Nullstellensatz (`lem:spec`) -/

/-- An embedding `AlgebraicClosure ℚ →ₐ[ℚ] ℂ` (used to view `ℚbar` inside `ℂ`). -/
noncomputable def algebraicClosureEmbedComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- Definitional characterization of `algebraicClosureEmbedComplex`. -/
theorem algebraicClosureEmbedComplex_def :
    (algebraicClosureEmbedComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) = IsAlgClosed.lift := by
  rfl

/-- Rabinowitsch-Nullstellensatz specialization for the system `momentPoly S m = 0` (`m ≥ 1`) with
all coefficients nonzero. -/
theorem exists_algebraic_coeffs_of_momentPoly_zero (S : Finset (ℕ × ℕ)) {c : S → ℂ}
    (hc_ne : ∀ α : S, c α ≠ 0)
    (hc_zero : ∀ m : ℕ, 1 ≤ m → MvPolynomial.aeval c (momentPoly S m) = 0) :
    ∃ c' : S → AlgebraicClosure ℚ,
      (∀ α : S, c' α ≠ 0) ∧
      (∀ m : ℕ, 1 ≤ m → MvPolynomial.aeval c' (momentPoly S m) = 0) := by
  classical
  let I : Ideal (MvPolynomial S ℚ) :=
    Ideal.span {p : MvPolynomial S ℚ | ∃ m : ℕ, 1 ≤ m ∧ p = momentPoly S m}
  let f : MvPolynomial S ℚ := ∏ α : S, MvPolynomial.X α
  let rab : MvPolynomial (Option S) ℚ :=
    1 - MvPolynomial.X none * MvPolynomial.rename Option.some f
  let J : Ideal (MvPolynomial (Option S) ℚ) :=
    I.map (MvPolynomial.rename Option.some) ⊔ Ideal.span {rab}
  have hc_I : ∀ p ∈ I, MvPolynomial.aeval c p = 0 := by
    have hle : I ≤ RingHom.ker (MvPolynomial.aeval c).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨m, hm, rfl⟩
      exact hc_zero m hm
    intro p hp
    exact hle hp
  have hcf_ne : MvPolynomial.aeval c f ≠ 0 := by
    have hval : MvPolynomial.aeval c f = ∏ α : S, c α := by
      simp [f, map_prod]
    rw [hval]
    exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ hc_ne α
  let y : Option S → ℂ := fun o ↦ o.elim (MvPolynomial.aeval c f)⁻¹ c
  have hy_J : ∀ q ∈ J, MvPolynomial.aeval y q = 0 := by
    have hle : J ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro p hp
        change MvPolynomial.aeval y (MvPolynomial.rename Option.some p) = 0
        rw [MvPolynomial.aeval_rename]
        exact hc_I p hp
      · rw [Ideal.span_singleton_le_iff_mem]
        change MvPolynomial.aeval y rab = 0
        have hcomp : y ∘ Option.some = c := rfl
        simp only [rab, map_sub, map_one, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.aeval_rename, hcomp]
        have hy0 : y none = (MvPolynomial.aeval c f)⁻¹ := rfl
        rw [hy0, inv_mul_cancel₀ hcf_ne, sub_self]
    intro q hq
    exact hle hq
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Option S) ℚ) ∈ J := htop ▸ Submodule.mem_top
    have h0 := hy_J 1 h1
    rw [map_one] at h0
    exact one_ne_zero h0
  obtain ⟨M, hM_max, hJM⟩ := Ideal.exists_le_maximal J hJ_ne_top
  obtain ⟨y', hM_eq⟩ :=
    MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM_max
  have hy'_J : ∀ q ∈ J, MvPolynomial.aeval y' q = 0 := by
    intro q hq
    have hqM : q ∈ M := hJM hq
    rw [hM_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hqM
    exact hqM
  refine ⟨y' ∘ Option.some, ?_, ?_⟩
  · intro α
    have hrab : rab ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self rab)
    have h0 := hy'_J rab hrab
    have hcomp : MvPolynomial.aeval (y' ∘ Option.some) f = ∏ β : S, (y' ∘ Option.some) β := by
      simp [f, map_prod]
    simp only [rab, map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      hcomp] at h0
    have hmul : y' none * ∏ β : S, (y' ∘ Option.some) β = 1 := (sub_eq_zero.mp h0).symm
    have hprod_ne : (∏ β : S, (y' ∘ Option.some) β) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    exact Finset.prod_ne_zero_iff.mp hprod_ne α (Finset.mem_univ α)
  · intro m hm
    have hmI : momentPoly S m ∈ I := Ideal.subset_span ⟨m, hm, rfl⟩
    have hmJ : MvPolynomial.rename Option.some (momentPoly S m) ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hmI)
    have h0 := hy'_J _ hmJ
    rwa [MvPolynomial.aeval_rename] at h0

/-- Lemma `\ref{lem:spec}` (Algebraic specialization, coefficient form): if a polynomial supported
on `S ⊂ ℕ × ℕ` with nonzero coefficients in `ℂ` has all diagonal moments vanishing (`m ≥ 1`),
then there exists a polynomial with the same support `S` and nonzero coefficients in
`AlgebraicClosure ℚ` whose diagonal moments also all vanish. -/
theorem algebraic_specialization (S : Finset (ℕ × ℕ)) {c : (ℕ × ℕ) → ℂ}
    (hc_ne : ∀ α ∈ S, c α ≠ 0)
    (hP : ∀ m : ℕ, 1 ≤ m →
      zwDiagonalMomentFunctional
        ((∑ α ∈ S, MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
          MvPolynomial.X (1 : Fin 2) ^ α.2) ^ m) = 0) :
    ∃ c' : (ℕ × ℕ) → AlgebraicClosure ℚ,
      (∀ α ∈ S, c' α ≠ 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        zwDiagonalMomentFunctional
          ((∑ α ∈ S, MvPolynomial.C (c' α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
            MvPolynomial.X (1 : Fin 2) ^ α.2) ^ m) = 0) := by
  classical
  have hc_sub : ∀ α : S, c α.1 ≠ 0 := fun α ↦ hc_ne α.1 α.2
  have hc_zero :
      ∀ m : ℕ, 1 ≤ m → MvPolynomial.aeval (fun α : S ↦ c α.1) (momentPoly S m) = 0 := by
    intro m hm
    rw [← zwDiagonalMomentFunctional_pow_eq_aeval_momentPoly]
    exact hP m hm
  obtain ⟨c', hc'_ne, hc'_zero⟩ := exists_algebraic_coeffs_of_momentPoly_zero S hc_sub hc_zero
  refine ⟨fun α ↦ if hα : α ∈ S then c' ⟨α, hα⟩ else 0, ?_, ?_⟩
  · intro α hα
    simp [hα, hc'_ne ⟨α, hα⟩]
  · intro m hm
    rw [zwDiagonalMomentFunctional_pow_eq_aeval_momentPoly]
    have heq : (fun α : S ↦ if hα : α.1 ∈ S then c' ⟨α.1, hα⟩ else 0) = c' := by
      ext α
      simp [α.2]
    rw [heq]
    exact hc'_zero m hm

/-- Lemma `\ref{lem:spec}` (Algebraic specialization, polynomial form): given any `P ∈ ℂ[Z, W]`
whose diagonal moments `zwDiagonalMomentFunctional (P^m)` vanish for all `m ≥ 1`, there exists
`P' ∈ (AlgebraicClosure ℚ)[Z, W]` with the exact same support `P'.support = P.support` whose
diagonal moments also vanish for all `m ≥ 1`. -/
theorem algebraic_specialization_poly (P : MvPolynomial (Fin 2) ℂ)
    (hP : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (P ^ m) = 0) :
    ∃ P' : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
      P'.support = P.support ∧
      (∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (P' ^ m) = 0) := by
  classical
  let S : Finset (ℕ × ℕ) := P.support.image pairOfExp
  let c : (ℕ × ℕ) → ℂ := fun α ↦ P.coeff (zwPair α)
  have hc_ne : ∀ α ∈ S, c α ≠ 0 := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
    have hne : P.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    dsimp [c]
    rwa [zwPair_pairOfExp]
  have hP_eq : P =
      ∑ α ∈ S, MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.2 :=
    eq_sum_support_pairOfExp P
  have hP_sum : ∀ m : ℕ, 1 ≤ m →
      zwDiagonalMomentFunctional
        ((∑ α ∈ S, MvPolynomial.C (c α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
          MvPolynomial.X (1 : Fin 2) ^ α.2) ^ m) = 0 := by
    intro m hm
    rw [← hP_eq]
    exact hP m hm
  obtain ⟨c', hc'_ne, hc'_zero⟩ := algebraic_specialization S hc_ne hP_sum
  refine ⟨∑ α ∈ S, MvPolynomial.C (c' α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
      MvPolynomial.X (1 : Fin 2) ^ α.2,
    ?_, hc'_zero⟩
  rw [support_sum_zwPair S hc'_ne]
  ext β
  simp only [S, Finset.mem_image]
  constructor
  · rintro ⟨α, ⟨γ, hγ, rfl⟩, rfl⟩
    rw [zwPair_pairOfExp]
    exact hγ
  · intro hβ
    exact ⟨pairOfExp β, ⟨β, hβ, rfl⟩, zwPair_pairOfExp β⟩

/-- Remark `\ref{rem:supportonly}`: if no polynomial over `AlgebraicClosure ℚ` with support
`S.image zwPair` has all positive diagonal moments vanishing, then no polynomial over `ℂ` with
that support does either. -/
theorem no_complex_of_no_algebraic_support (S : Finset (ℕ × ℕ))
    (hno : ∀ P' : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
      P'.support = S.image zwPair →
      ∃ m : ℕ, 1 ≤ m ∧ zwDiagonalMomentFunctional (P' ^ m) ≠ 0)
    (P : MvPolynomial (Fin 2) ℂ) (hP : P.support = S.image zwPair) :
    ∃ m : ℕ, 1 ≤ m ∧ zwDiagonalMomentFunctional (P ^ m) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨P', hP'supp, hP'zero⟩ := algebraic_specialization_poly P hall
  obtain ⟨m, hm, hne⟩ := hno P' (hP'supp.trans hP)
  exact hne (hP'zero m hm)

end Papers.arxiv_2607_23887

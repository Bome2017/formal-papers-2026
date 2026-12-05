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

public import PaperLib.Probability.Distributions.FactorialMoment
public import Papers.arxiv_2607_23887.AlgebraicSpecialization
public import Papers.arxiv_2607_23887.CoordsAndMoments
public import Papers.arxiv_2607_23887.MixedEdge
public import Papers.arxiv_2607_23887.PrimeIsolation

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 6 & 7: Main Theorem (`GMC(2)`) and Corollaries

This module formalizes Section 6 (`\label{sec:proof}`, Theorem `\ref{thm:main}`) and Section 7
(`\label{sec:remarks}`, Remark `\ref{rem:scope}`, Corollary `\ref{cor:quadratic}`, and Corollary
`\ref{cor:contraction}`) of Michael Wilson, *A face-isolation proof of the two-variable Gaussian
Moments Conjecture* (`arXiv:2607.23887`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_23887.gmc_two_one_sided_weights`: first conclusion of
  Theorem `\ref{thm:main}` — if `P ∈ ℂ[X, Y]` satisfies `𝔼[P^m] = 0` for all `m ≥ 1`, then in
  `(Z, W)` coordinates every monomial of `P` has weight `≥ 1` or every monomial has weight `≤ -1`.
* `Papers.arxiv_2607_23887.gmc_two_main`: full Theorem `\ref{thm:main}` combining one-sided
  strict weights with the explicit threshold `𝔼[Q P^m] = 0` for all `m > deg Q` (`GMC(2)`).
* `Papers.arxiv_2607_23887.corollary_quadratic`: Corollary `\ref{cor:quadratic}` — any quadratic
  `P ∈ ℂ[X, Y]` with all positive moments vanishing has the form `a Z + c Z^2` or `b W + e W^2`.
* `Papers.arxiv_2607_23887.corollary_contraction`: Corollary `\ref{cor:contraction}` — for
  `H ∈ ℂ[Z]`, if `P = W H(Z)` has all positive moments vanishing, then `H` is constant or
  vanishes to order at least two at `0`.
* `Papers.arxiv_2607_23887.longFourVarWeights_remark`: Remark `\ref{rem:scope}` — the six
  monomial weights of Long's four-variable polynomial `P_4 = (1 + Z_2)(W_1(1 - Z_1) + W_2)`.
-/

public section

namespace Papers.arxiv_2607_23887

/-! ### Bridge between Gaussian expectation and algebraic diagonal moments -/

/-- For any polynomial `R ∈ ℂ[Z, W]`, the Gaussian expectation `𝔼[(zwToXYAlgEquiv R)(X, Y)]` equals
the algebraic diagonal moment functional `zwDiagonalMomentFunctional R`. -/
theorem polyExpectation_zwToXYAlgEquiv_eq_zwDiagonalMomentFunctional
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (R : MvPolynomial (Fin 2) ℂ) :
    polyExpectation μ X Y (zwToXYAlgEquiv R) = zwDiagonalMomentFunctional R := by
  classical
  conv_lhs => rw [R.as_sum, map_sum]
  rw [polyExpectation_sum hX hY hind, zwDiagonalMomentFunctional_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hmon : MvPolynomial.monomial β (R.coeff β) =
      R.coeff β • MvPolynomial.monomial (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) 1 := by
    rw [← zwPair_def (β 0, β 1), zwPair_coords, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, polyExpectation_smul hX hY hind, expectation_zwMonomial_pair hX hY hind]
  split_ifs <;> ring

/-- Passing from `P ∈ ℂ[X, Y]` with vanishing positive Gaussian moments `𝔼[P^m] = 0` (`m ≥ 1`) to
`R = xyToZWAlgEquiv P ∈ ℂ[Z, W]` yields `zwDiagonalMomentFunctional (R^m) = 0` for all `m ≥ 1`. -/
theorem zwDiagonalMomentFunctional_xyToZWAlgEquiv_pow_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : ∀ m : ℕ, 1 ≤ m → polyExpectation μ X Y (P ^ m) = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    zwDiagonalMomentFunctional ((xyToZWAlgEquiv P) ^ m) = 0 := by
  rw [← polyExpectation_zwToXYAlgEquiv_eq_zwDiagonalMomentFunctional hX hY hind,
    map_pow, xyToZWAlgEquiv_def, AlgEquiv.apply_symm_apply]
  exact hP m hm

/-! ### Private helpers for Step 2 (weight-zero extraction and `Z ↔ W` involution) -/

/-- Embedding `ℂ[U] →ₐ[ℂ] ℂ[Z, W]` sending `U` to `Z * W = X 0 * X 1`. -/
private noncomputable def diagPolyEmbed : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1)

private lemma diagPolyEmbed_monomial (a : ℕ) (c : ℂ) :
    diagPolyEmbed (Polynomial.monomial a c) = MvPolynomial.monomial (zwPair (a, a)) c := by
  unfold diagPolyEmbed
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X, mul_pow, monomial_zwPair_eq]
  ring

private lemma diagPolyEmbed_coeff_zwPair (C : Polynomial ℂ) (a b : ℕ) :
    (diagPolyEmbed C).coeff (zwPair (a, b)) = if a = b then C.coeff a else 0 := by
  classical
  conv_lhs => rw [C.as_sum_support, map_sum]
  rw [MvPolynomial.coeff_sum]
  simp only [diagPolyEmbed_monomial, MvPolynomial.coeff_monomial]
  by_cases hab : a = b
  · subst hab
    simp only [zwPair_inj, Prod.mk.injEq, and_self, ↓reduceIte]
    by_cases ha : a ∈ C.support
    · rw [Finset.sum_eq_single_of_mem a ha]
      · simp
      · intro j _ hja
        rw [ite_eq_right]
        intro h
        exact hja h
    · rw [Polynomial.notMem_support_iff.mp ha]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [ite_eq_right]
      intro h
      exact ha (h ▸ hj)
  · rw [ite_eq_right]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right]
      intro h
      have h' := Prod.mk.inj (zwPair_inj.mp h)
      exact hab (h'.1.symm.trans h'.2)
    · intro h
      exact hab h

private lemma diagPolyEmbed_support_weight_zero (C : Polynomial ℂ) :
    ∀ β ∈ (diagPolyEmbed C).support, monomialWeight β = 0 := by
  intro β hβ
  have hne : (diagPolyEmbed C).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  rw [← zwPair_coords β, diagPolyEmbed_coeff_zwPair] at hne
  split_ifs at hne with hab
  · rw [monomialWeight_apply, hab, sub_self]
  · exact absurd rfl hne

private lemma zwDiagonalMomentFunctional_diagPolyEmbed (C : Polynomial ℂ) :
    zwDiagonalMomentFunctional (diagPolyEmbed C) = C.factorialMomentFunctional := by
  classical
  conv_lhs => rw [C.as_sum_support, map_sum]
  rw [map_sum, Polynomial.factorialMomentFunctional_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diagPolyEmbed_monomial, zwDiagonalMomentFunctional_zwPair]
  simp

private lemma coeff_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (a : ℕ) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coeff_add, ih]

/-- Weight-zero slice polynomial `C(U) ∈ ℂ[U]` of `R ∈ ℂ[Z, W]`, extracting coefficients of
`Z^a W^a`. -/
private noncomputable def weightZeroPoly (R : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  ∑ a ∈ Finset.range (R.totalDegree + 1), Polynomial.monomial a (R.coeff (zwPair (a, a)))

private lemma weightZeroPoly_coeff (R : MvPolynomial (Fin 2) ℂ) (a : ℕ) :
    (weightZeroPoly R).coeff a = R.coeff (zwPair (a, a)) := by
  classical
  unfold weightZeroPoly
  rw [coeff_poly_sum]
  by_cases ha : a < R.totalDegree + 1
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha)]
    · simp
    · intro j _ hja
      simp [Polynomial.coeff_monomial, hja]
  · have hnot : zwPair (a, a) ∉ R.support := by
      intro hmem
      have hdeg := MvPolynomial.le_totalDegree hmem
      have hsum : (zwPair (a, a)).sum (fun _ e ↦ e) = a + a := by
        rw [zwPair_def, Finsupp.sum_add_index'] <;> simp
      omega
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    simp [Polynomial.coeff_monomial, show j ≠ a by omega]

private lemma sub_diagPolyEmbed_weightZeroPoly_pos
    {R : MvPolynomial (Fin 2) ℂ}
    (hnn : ∀ β ∈ R.support, 0 ≤ monomialWeight β) :
    ∀ β ∈ (R - diagPolyEmbed (weightZeroPoly R)).support, 1 ≤ monomialWeight β := by
  intro β hβ
  have hne : (R - diagPolyEmbed (weightZeroPoly R)).coeff β ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hβ
  rw [MvPolynomial.coeff_sub, ← zwPair_coords β, diagPolyEmbed_coeff_zwPair,
    weightZeroPoly_coeff] at hne
  by_cases hab : β 0 = β 1
  · simp [hab] at hne
  · simp only [hab, ↓reduceIte, sub_zero, zwPair_coords] at hne
    have hβR : β ∈ R.support := MvPolynomial.mem_support_iff.mpr hne
    have hge := hnn β hβR
    rw [monomialWeight_apply] at hge ⊢
    omega

private lemma zwDiagonalMomentFunctional_eq_zero_of_weight_ne_zero
    {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : ∀ β ∈ Q.support, monomialWeight β ≠ 0) :
    zwDiagonalMomentFunctional Q = 0 := by
  rw [zwDiagonalMomentFunctional_def]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hw := hQ β hβ
  rw [monomialWeight_apply] at hw
  have hne : β 0 ≠ β 1 := by omega
  simp [hne]

private lemma support_pow_zero_weight {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : ∀ β ∈ Q.support, monomialWeight β = 0) (k : ℕ) :
    ∀ β ∈ (Q ^ k).support, monomialWeight β = 0 := by
  classical
  induction k with
  | zero =>
    intro β hβ
    rw [pow_zero, MvPolynomial.support_one] at hβ
    simp [Finset.mem_singleton.mp hβ]
  | succ k ih =>
    intro β hβ
    rw [pow_succ] at hβ
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ) with ⟨β₁, hβ₁, α, hα, rfl⟩
    rw [monomialWeight_add, ih β₁ hβ₁, hQ α hα, add_zero]

private lemma support_pow_pos_weight {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : ∀ β ∈ Q.support, 1 ≤ monomialWeight β) (r : ℕ) :
    ∀ β ∈ (Q ^ r).support, (r : ℤ) ≤ monomialWeight β := by
  classical
  induction r with
  | zero =>
    intro β hβ
    rw [pow_zero, MvPolynomial.support_one] at hβ
    simp [Finset.mem_singleton.mp hβ]
  | succ r ih =>
    intro β hβ
    rw [pow_succ] at hβ
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ) with ⟨β₁, hβ₁, α, hα, rfl⟩
    rw [monomialWeight_add, Nat.cast_add, Nat.cast_one]
    linarith [ih β₁ hβ₁, hQ α hα]

private lemma zwDiagonalMomentFunctional_add_pow_of_zero_pos
    {C0 Rpos : MvPolynomial (Fin 2) ℂ}
    (hC0 : ∀ β ∈ C0.support, monomialWeight β = 0)
    (hRpos : ∀ β ∈ Rpos.support, 1 ≤ monomialWeight β) (m : ℕ) :
    zwDiagonalMomentFunctional ((C0 + Rpos) ^ m) = zwDiagonalMomentFunctional (C0 ^ m) := by
  classical
  rw [add_pow, map_sum, Finset.sum_range_succ]
  have hzero :
      (∑ k ∈ Finset.range m,
        zwDiagonalMomentFunctional
          (C0 ^ k * Rpos ^ (m - k) * (Nat.choose m k : MvPolynomial (Fin 2) ℂ))) =
      0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < m := Finset.mem_range.mp hk
    refine zwDiagonalMomentFunctional_eq_zero_of_weight_ne_zero fun β hβ ↦ ?_
    have hβ1 := MvPolynomial.support_mul _ _ hβ
    rcases Finset.mem_add.mp hβ1 with ⟨γ, hγ, δ, hδ, rfl⟩
    have hδ_supp : δ ∈ (1 : MvPolynomial (Fin 2) ℂ).support := by
      have hnat : (Nat.choose m k : MvPolynomial (Fin 2) ℂ) =
          (Nat.choose m k : ℂ) • (1 : MvPolynomial (Fin 2) ℂ) := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one, map_natCast]
      rw [hnat] at hδ
      exact MvPolynomial.support_smul hδ
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hδ_supp
    subst hδ_supp
    rw [add_zero]
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ) with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
    rw [monomialWeight_add, support_pow_zero_weight hC0 k α₁ hα₁, zero_add]
    have hge := support_pow_pos_weight hRpos (m - k) α₂ hα₂
    omega
  rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]

/-- Algebra equivalence swapping the two variables `Z ↔ W` in `ℂ[Z, W]`. -/
private noncomputable def swapZWEquiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)

private lemma swapZWEquiv_coeff (R : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    (swapZWEquiv R).coeff (zwPair (a, b)) = R.coeff (zwPair (b, a)) := by
  classical
  conv_lhs => rw [R.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ β : Fin 2 →₀ ℕ,
      (swapZWEquiv (MvPolynomial.monomial β (R.coeff β))).coeff (zwPair (a, b)) =
        if β = zwPair (b, a) then R.coeff β else 0 := by
    intro β
    have hmon :
        swapZWEquiv (MvPolynomial.monomial β (R.coeff β)) =
          MvPolynomial.monomial (zwPair (β 1, β 0)) (R.coeff β) := by
      have hβ' : MvPolynomial.monomial β (R.coeff β) =
          MvPolynomial.monomial (zwPair (β 0, β 1)) (R.coeff β) := by
        rw [zwPair_coords]
      rw [hβ', monomial_zwPair_eq, monomial_zwPair_eq]
      simp only [swapZWEquiv, MvPolynomial.renameEquiv_apply, map_mul, map_pow,
        MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    rw [hmon, MvPolynomial.coeff_monomial]
    simp only [zwPair_inj, Prod.mk.injEq]
    by_cases hβ : β = zwPair (b, a)
    · subst hβ; simp
    · by_cases h1 : β 1 = a ∧ β 0 = b
      · exfalso; apply hβ; ext i; fin_cases i <;> simp [h1.1, h1.2]
      · simp [hβ, h1]
  simp_rw [hterm]
  by_cases hba : zwPair (b, a) ∈ R.support
  · rw [Finset.sum_eq_single_of_mem _ hba]
    · simp
    · intro β _ hne
      rw [ite_eq_right]
      intro h
      exact hne h
  · rw [MvPolynomial.notMem_support_iff.mp hba]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [ite_eq_right]
    intro h
    exact hba (h ▸ hβ)

private lemma zwDiagonalMomentFunctional_swapZWEquiv (Q : MvPolynomial (Fin 2) ℂ) :
    zwDiagonalMomentFunctional (swapZWEquiv Q) = zwDiagonalMomentFunctional Q := by
  classical
  have hQ : Q = ∑ α ∈ Q.support.image pairOfExp,
      MvPolynomial.C (Q.coeff (zwPair α)) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.2 := eq_sum_support_pairOfExp Q
  conv_lhs => rw [hQ, map_sum, map_sum]
  conv_rhs => rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hswap_term :
      swapZWEquiv (MvPolynomial.C (Q.coeff (zwPair α)) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.2) =
      MvPolynomial.C (Q.coeff (zwPair α)) * MvPolynomial.X (0 : Fin 2) ^ α.2 *
        MvPolynomial.X (1 : Fin 2) ^ α.1 := by
    simp only [swapZWEquiv, MvPolynomial.renameEquiv_apply, map_mul, map_pow,
      MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [hswap_term, zwDiagonalMomentFunctional_C_mul_X_pow, zwDiagonalMomentFunctional_C_mul_X_pow]
  by_cases hab : α.2 = α.1
  · simp [hab]
  · simp [hab, Ne.symm hab]

private lemma gmc_two_one_sided_of_nonneg
    {R : MvPolynomial (Fin 2) ℂ}
    (hR : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (R ^ m) = 0)
    (hnn : ∀ β ∈ R.support, 0 ≤ monomialWeight β) :
    ∀ β ∈ R.support, 1 ≤ monomialWeight β := by
  let C := weightZeroPoly R
  let Rpos := R - diagPolyEmbed C
  have hdecomp : R = diagPolyEmbed C + Rpos := (add_sub_cancel _ _).symm
  have hC_pow : ∀ m : ℕ, 1 ≤ m → (C ^ m).factorialMomentFunctional = 0 := by
    intro m hm
    have hm0 := hR m hm
    rw [hdecomp, zwDiagonalMomentFunctional_add_pow_of_zero_pos
      (diagPolyEmbed_support_weight_zero C)
      (sub_diagPolyEmbed_weightZeroPoly_pos hnn) m,
      ← map_pow, zwDiagonalMomentFunctional_diagPolyEmbed] at hm0
    exact hm0
  have hC_zero : C = 0 :=
    Polynomial.eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero C hC_pow
  have hR_eq : R = Rpos := by
    rw [hdecomp, hC_zero, map_zero, zero_add]
  rw [hR_eq]
  exact sub_diagPolyEmbed_weightZeroPoly_pos hnn

/-! ### Theorem `\ref{thm:main}`: Two-variable Gaussian Moments Conjecture (`GMC(2)`) -/

/-- First part of Theorem `\ref{thm:main}`: if `X, Y` are independent standard real Gaussians and
`P ∈ ℂ[X, Y]` satisfies `𝔼[P^m] = 0` for every `m ≥ 1`, then in `(Z, W)` coordinates either
every monomial occurring in `P` has weight `≥ 1`, or every monomial has weight `≤ -1`. -/
theorem gmc_two_one_sided_weights
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : ∀ m : ℕ, 1 ≤ m → polyExpectation μ X Y (P ^ m) = 0) :
    (∀ β ∈ (xyToZWAlgEquiv P).support, 1 ≤ monomialWeight β) ∨
      (∀ β ∈ (xyToZWAlgEquiv P).support, monomialWeight β ≤ -1) := by
  classical
  let R : MvPolynomial (Fin 2) ℂ := xyToZWAlgEquiv P
  have hR_mom : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (R ^ m) = 0 :=
    zwDiagonalMomentFunctional_xyToZWAlgEquiv_pow_eq_zero hX hY hind hP
  by_cases hR0 : R = 0
  · left
    intro β hβ
    change β ∈ R.support at hβ
    rw [hR0, MvPolynomial.support_zero] at hβ
    exact absurd hβ (Finset.notMem_empty β)
  · obtain ⟨S, hS_def⟩ : ∃ S, S = R.support.image pairOfExp := ⟨_, rfl⟩
    have hnot_both : ¬ ((∃ α ∈ S, 0 < pairWeight α) ∧ (∃ α ∈ S, pairWeight α < 0)) := by
      rintro ⟨hpos, hneg⟩
      obtain ⟨c, d, hcd, _, hS', hedge⟩ := mixed_edge hpos hneg
      obtain ⟨R', hR'_supp, hR'_mom⟩ := algebraic_specialization_poly R hR_mom
      have hS'_eq : R'.support.image pairOfExp = S := by rw [hR'_supp, ← hS_def]
      subst hS'_eq
      have hisol := prime_isolation R' hR'_mom c d hcd hS' hedge.1
      exact hedge.2 hisol
    have hsemi : (∀ β ∈ R.support, 0 ≤ monomialWeight β) ∨
        (∀ β ∈ R.support, monomialWeight β ≤ 0) := by
      by_cases hex_neg : ∃ β ∈ R.support, monomialWeight β < 0
      · right
        intro β hβ
        by_contra hgt
        push Not at hgt
        apply hnot_both
        refine ⟨⟨pairOfExp β, hS_def ▸ Finset.mem_image.mpr ⟨β, hβ, rfl⟩, ?_⟩, ?_⟩
        · simpa [pairWeight_apply, monomialWeight_apply] using hgt
        · rcases hex_neg with ⟨β', hβ', hw'⟩
          refine ⟨pairOfExp β', hS_def ▸ Finset.mem_image.mpr ⟨β', hβ', rfl⟩, ?_⟩
          simpa [pairWeight_apply, monomialWeight_apply] using hw'
      · left
        push Not at hex_neg
        exact hex_neg
    rcases hsemi with hnn | hnp
    · left
      exact gmc_two_one_sided_of_nonneg hR_mom hnn
    · right
      let Rswap := swapZWEquiv R
      have hRswap_mom : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (Rswap ^ m) = 0 := by
        intro m hm
        dsimp [Rswap]
        rw [← map_pow, zwDiagonalMomentFunctional_swapZWEquiv]
        exact hR_mom m hm
      have hRswap_nn : ∀ β ∈ Rswap.support, 0 ≤ monomialWeight β := by
        intro β hβ
        have hne : Rswap.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
        rw [← zwPair_coords β] at hne
        dsimp [Rswap] at hne
        rw [swapZWEquiv_coeff] at hne
        have hmem : zwPair (β 1, β 0) ∈ R.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := hnp (zwPair (β 1, β 0)) hmem
        simp only [monomialWeight_apply, zwPair_apply_zero, zwPair_apply_one] at hle ⊢
        omega
      have hRswap_pos := gmc_two_one_sided_of_nonneg hRswap_mom hRswap_nn
      intro β hβ
      have hne : R.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      have hne' : Rswap.coeff (zwPair (β 1, β 0)) ≠ 0 := by
        dsimp [Rswap]
        rw [swapZWEquiv_coeff, zwPair_coords]
        exact hne
      have hgt := hRswap_pos (zwPair (β 1, β 0)) (MvPolynomial.mem_support_iff.mpr hne')
      simp only [monomialWeight_apply, zwPair_apply_zero, zwPair_apply_one] at hgt ⊢
      omega

/-- Theorem `\ref{thm:main}` (Two-variable Gaussian Moments Conjecture with explicit threshold):
let `X, Y` be independent standard real Gaussian random variables and let `P ∈ ℂ[X, Y]` satisfy
`𝔼[P^m] = 0` for every `m ≥ 1`. Then:
1. In the complex coordinates `Z = (X + iY)/√2` and `W = (X - iY)/√2`, either every monomial of `P`
   has weight `≥ 1`, or every monomial has weight `≤ -1`.
2. For every `Q ∈ ℂ[X, Y]`, `𝔼[Q P^m] = 0` whenever `m > deg Q`.
3. In particular, `GMC(2)` holds (`∃ M, ∀ m ≥ M, 𝔼[Q P^m] = 0`). -/
theorem gmc_two_main
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : ∀ m : ℕ, 1 ≤ m → polyExpectation μ X Y (P ^ m) = 0) :
    ((∀ β ∈ (xyToZWAlgEquiv P).support, 1 ≤ monomialWeight β) ∨
        (∀ β ∈ (xyToZWAlgEquiv P).support, monomialWeight β ≤ -1)) ∧
      (∀ Q : MvPolynomial (Fin 2) ℂ, ∀ m : ℕ, Q.totalDegree < m →
        polyExpectation μ X Y (Q * P ^ m) = 0) ∧
      (∀ Q : MvPolynomial (Fin 2) ℂ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        polyExpectation μ X Y (Q * P ^ m) = 0) := by
  have hweights := gmc_two_one_sided_weights hX hY hind hP
  have hthresh := (one_sided_weights hX hY hind hweights).2
  exact ⟨hweights, hthresh, fun Q ↦ ⟨Q.totalDegree + 1, fun m hm ↦ hthresh Q m (by omega)⟩⟩

/-! ### Section 7: Corollaries `\ref{cor:quadratic}`, `\ref{cor:contraction}`, `\ref{rem:scope}` -/

/-- Corollary `\ref{cor:quadratic}` (Quadratics): if `P ∈ ℂ[X, Y]` has total degree at most two and
satisfies `𝔼[P^m] = 0` for every `m ≥ 1`, then `P = a Z + c Z^2` or `P = b W + e W^2` for some
complex constants `a, c` or `b, e`. -/
theorem corollary_quadratic
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {P : MvPolynomial (Fin 2) ℂ}
    (hdeg : P.totalDegree ≤ 2)
    (hP : ∀ m : ℕ, 1 ≤ m → polyExpectation μ X Y (P ^ m) = 0) :
    (∃ a c : ℂ, P = MvPolynomial.C a * coordZ + MvPolynomial.C c * coordZ ^ 2) ∨
      (∃ b e : ℂ, P = MvPolynomial.C b * coordW + MvPolynomial.C e * coordW ^ 2) := by
  classical
  let R := xyToZWAlgEquiv P
  have hRdeg : R.totalDegree ≤ 2 := by
    rw [xyToZWAlgEquiv_totalDegree]; exact hdeg
  rcases gmc_two_one_sided_weights hX hY hind hP with hpos | hneg
  · left
    refine ⟨R.coeff (zwPair (1, 0)), R.coeff (zwPair (2, 0)), ?_⟩
    have hReq : R = MvPolynomial.C (R.coeff (zwPair (1, 0))) * MvPolynomial.X 0 +
        MvPolynomial.C (R.coeff (zwPair (2, 0))) * MvPolynomial.X 0 ^ 2 := by
      ext β
      have hcoeff_rhs :
          (MvPolynomial.C (R.coeff (zwPair (1, 0))) * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C (R.coeff (zwPair (2, 0))) * MvPolynomial.X (0 : Fin 2) ^ 2).coeff β =
          (if β = zwPair (1, 0) then R.coeff (zwPair (1, 0)) else 0) +
            (if β = zwPair (2, 0) then R.coeff (zwPair (2, 0)) else 0) := by
        have h1 : MvPolynomial.C (R.coeff (zwPair (1, 0))) * MvPolynomial.X (0 : Fin 2) =
            MvPolynomial.monomial (zwPair (1, 0)) (R.coeff (zwPair (1, 0))) := by
          simpa using (monomial_zwPair_eq (R.coeff (zwPair (1, 0))) (1, 0)).symm
        have h2 : MvPolynomial.C (R.coeff (zwPair (2, 0))) * MvPolynomial.X (0 : Fin 2) ^ 2 =
            MvPolynomial.monomial (zwPair (2, 0)) (R.coeff (zwPair (2, 0))) := by
          simpa using (monomial_zwPair_eq (R.coeff (zwPair (2, 0))) (2, 0)).symm
        rw [h1, h2, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp [eq_comm]
      rw [hcoeff_rhs]
      by_cases hβ : β ∈ R.support
      · have hw := hpos β hβ
        have hd := (MvPolynomial.le_totalDegree hβ).trans hRdeg
        have hsum : β.sum (fun _ e ↦ e) = β 0 + β 1 := by
          rw [← zwPair_coords β, zwPair_def, Finsupp.sum_add_index'] <;> simp
        rw [monomialWeight_apply] at hw
        have hcases : (β 0 = 1 ∧ β 1 = 0) ∨ (β 0 = 2 ∧ β 1 = 0) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hβeq : β = zwPair (1, 0) := by rw [← zwPair_coords β, h0, h1]
          subst hβeq
          simp
        · have hβeq : β = zwPair (2, 0) := by rw [← zwPair_coords β, h0, h1]
          subst hβeq
          simp [zwPair_inj]
      · have h0 : R.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
        have h1 : (if β = zwPair (1, 0) then R.coeff (zwPair (1, 0)) else 0) = 0 := by
          split_ifs with h
          · rw [← h, h0]
          · rfl
        have h2 : (if β = zwPair (2, 0) then R.coeff (zwPair (2, 0)) else 0) = 0 := by
          split_ifs with h
          · rw [← h, h0]
          · rfl
        rw [h0, h1, h2, add_zero]
    have hPeq := congrArg zwToXYAlgEquiv hReq
    dsimp [R] at hPeq ⊢
    rw [xyToZWAlgEquiv_def, AlgEquiv.apply_symm_apply, map_add, map_mul, map_mul, map_pow,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, zwToXYAlgEquiv_X_zero] at hPeq
    simpa only [xyToZWAlgEquiv_def] using hPeq
  · right
    refine ⟨R.coeff (zwPair (0, 1)), R.coeff (zwPair (0, 2)), ?_⟩
    have hReq : R = MvPolynomial.C (R.coeff (zwPair (0, 1))) * MvPolynomial.X 1 +
        MvPolynomial.C (R.coeff (zwPair (0, 2))) * MvPolynomial.X 1 ^ 2 := by
      ext β
      have hcoeff_rhs :
          (MvPolynomial.C (R.coeff (zwPair (0, 1))) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C (R.coeff (zwPair (0, 2))) * MvPolynomial.X (1 : Fin 2) ^ 2).coeff β =
          (if β = zwPair (0, 1) then R.coeff (zwPair (0, 1)) else 0) +
            (if β = zwPair (0, 2) then R.coeff (zwPair (0, 2)) else 0) := by
        have h1 : MvPolynomial.C (R.coeff (zwPair (0, 1))) * MvPolynomial.X (1 : Fin 2) =
            MvPolynomial.monomial (zwPair (0, 1)) (R.coeff (zwPair (0, 1))) := by
          simpa using (monomial_zwPair_eq (R.coeff (zwPair (0, 1))) (0, 1)).symm
        have h2 : MvPolynomial.C (R.coeff (zwPair (0, 2))) * MvPolynomial.X (1 : Fin 2) ^ 2 =
            MvPolynomial.monomial (zwPair (0, 2)) (R.coeff (zwPair (0, 2))) := by
          simpa using (monomial_zwPair_eq (R.coeff (zwPair (0, 2))) (0, 2)).symm
        rw [h1, h2, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp [eq_comm]
      rw [hcoeff_rhs]
      by_cases hβ : β ∈ R.support
      · have hw := hneg β hβ
        have hd := (MvPolynomial.le_totalDegree hβ).trans hRdeg
        have hsum : β.sum (fun _ e ↦ e) = β 0 + β 1 := by
          rw [← zwPair_coords β, zwPair_def, Finsupp.sum_add_index'] <;> simp
        rw [monomialWeight_apply] at hw
        have hcases : (β 0 = 0 ∧ β 1 = 1) ∨ (β 0 = 0 ∧ β 1 = 2) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hβeq : β = zwPair (0, 1) := by rw [← zwPair_coords β, h0, h1]
          subst hβeq
          simp
        · have hβeq : β = zwPair (0, 2) := by rw [← zwPair_coords β, h0, h1]
          subst hβeq
          simp [zwPair_inj]
      · have h0 : R.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
        have h1 : (if β = zwPair (0, 1) then R.coeff (zwPair (0, 1)) else 0) = 0 := by
          split_ifs with h
          · rw [← h, h0]
          · rfl
        have h2 : (if β = zwPair (0, 2) then R.coeff (zwPair (0, 2)) else 0) = 0 := by
          split_ifs with h
          · rw [← h, h0]
          · rfl
        rw [h0, h1, h2, add_zero]
    have hPeq := congrArg zwToXYAlgEquiv hReq
    dsimp [R] at hPeq ⊢
    rw [xyToZWAlgEquiv_def, AlgEquiv.apply_symm_apply, map_add, map_mul, map_mul, map_pow,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, zwToXYAlgEquiv_X_one] at hPeq
    simpa only [xyToZWAlgEquiv_def] using hPeq

/-- Corollary `\ref{cor:contraction}` (Contractions): let `H ∈ ℂ[Z]` and `P = W H(Z)` satisfy
`𝔼[P^m] = 0` for every `m ≥ 1`. Then `H` is constant or `H` vanishes to order at least two at the
origin (`H.coeff 0 = 0 ∧ H.coeff 1 = 0`). -/
theorem corollary_contraction
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (H : Polynomial ℂ)
    (hP : ∀ m : ℕ, 1 ≤ m →
      polyExpectation μ X Y ((coordW * Polynomial.aeval coordZ H) ^ m) = 0) :
    (∃ c : ℂ, H = Polynomial.C c) ∨ (H.coeff 0 = 0 ∧ H.coeff 1 = 0) := by
  classical
  let P := coordW * Polynomial.aeval coordZ H
  have hxy : xyToZWAlgEquiv P = MvPolynomial.X 1 * Polynomial.aeval (MvPolynomial.X 0) H := by
    have hH : Polynomial.aeval coordZ H =
        zwToXYAlgEquiv (Polynomial.aeval (MvPolynomial.X 0) H) := by
      conv_lhs => rw [H.as_sum_support, map_sum]
      conv_rhs => rw [H.as_sum_support, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X,
        map_mul, map_pow, AlgEquiv.commutes, zwToXYAlgEquiv_X_zero]
    dsimp [P]
    rw [hH, ← zwToXYAlgEquiv_X_one, ← map_mul, xyToZWAlgEquiv_def, AlgEquiv.symm_apply_apply]
  have hcoeff_xy : ∀ j : ℕ, (xyToZWAlgEquiv P).coeff (zwPair (j, 1)) = H.coeff j := by
    intro j
    conv_lhs => rw [hxy, H.as_sum_support, map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ i : ℕ,
        (MvPolynomial.X (1 : Fin 2) *
          Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (Polynomial.monomial i (H.coeff i))).coeff
            (zwPair (j, 1)) = if i = j then H.coeff i else 0 := by
      intro i
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
      have hmon :
          MvPolynomial.X (1 : Fin 2) *
              (MvPolynomial.C (H.coeff i) * MvPolynomial.X (0 : Fin 2) ^ i) =
            MvPolynomial.monomial (zwPair (i, 1)) (H.coeff i) := by
        rw [monomial_zwPair_eq, pow_one]
        ring
      rw [hmon, MvPolynomial.coeff_monomial]
      simp only [zwPair_inj, Prod.mk.injEq, and_true, eq_comm]
    simp_rw [hterm]
    by_cases hj : j ∈ H.support
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro i _ hij
        simp [hij]
    · rw [Polynomial.notMem_support_iff.mp hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show i ≠ j by rintro rfl; exact hj ‹i ∈ H.support›]
  rcases gmc_two_one_sided_weights hX hY hind hP with hpos | hneg
  · right
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hmem : zwPair (0, 1) ∈ (xyToZWAlgEquiv P).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_xy]
        exact h0
      have hw := hpos (zwPair (0, 1)) hmem
      simp [monomialWeight_apply] at hw
    · by_contra h1
      have hmem : zwPair (1, 1) ∈ (xyToZWAlgEquiv P).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_xy]
        exact h1
      have hw := hpos (zwPair (1, 1)) hmem
      simp [monomialWeight_apply] at hw
  · left
    refine ⟨H.coeff 0, ?_⟩
    ext j
    rw [Polynomial.coeff_C]
    split_ifs with hj
    · subst hj; rfl
    · by_contra hne
      have hmem : zwPair (j, 1) ∈ (xyToZWAlgEquiv P).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_xy]
        exact hne
      have hw := hneg (zwPair (j, 1)) hmem
      simp only [monomialWeight_apply, zwPair_apply_zero, zwPair_apply_one] at hw
      omega

/-- Remark `\ref{rem:scope}`: in four real variables (`r = 2` complex conjugate pairs
`(Z_1, W_1), (Z_2, W_2)`), Long's six-term cubic
`P_4 = (1 + Z_2)(W_1(1 - Z_1) + W_2) = W_1 + W_2 - Z_1 W_1 + Z_2 W_1 + Z_2 W_2 - Z_1 Z_2 W_1`
carries the six bidegree weights `(-1, 0)`, `(0, -1)`, `(0, 0)`, `(-1, 1)`, `(0, 0)`, and
`(0, 1)`, demonstrating both weight-zero occurrence and non-one-sidedness for `n ≥ 3`. -/
theorem longFourVarWeights_remark :
    let w : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ := fun p ↦
      ((p.1.1 : ℤ) - (p.1.2 : ℤ), (p.2.1 : ℤ) - (p.2.2 : ℤ))
    [w ((0, 1), (0, 0)), w ((0, 0), (0, 1)), w ((1, 1), (0, 0)),
     w ((0, 1), (1, 0)), w ((0, 0), (1, 1)), w ((1, 1), (1, 0))] =
      [(-1, 0), (0, -1), (0, 0), (-1, 1), (0, 0), (0, 1)] := by
  decide

end Papers.arxiv_2607_23887

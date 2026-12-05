module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Maehara, "On an exponent-preserving
   duality for Coxeter multiarrangements of type $B_2$", arXiv:2610.36547,
   https://arxiv.org/abs/2610.36547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36547.CoxeterB2Duality

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Applications, Examples, Classification Reduction, and Open Conjectures for `A(B₂)`

Formalizes the Section 1 and Section 4 applications, examples, classification reduction, and open
conjectures of `arXiv:2610.36547v1`:
- Sharpness of the characteristic bound `|m| ≤ 2p + 2` via `x¹ y³ (x - y)^p (x + y)^p` for
  `p = ringChar K ≥ 3`, proving `exp(A(B₂), m) = {p, p + 4}` and `exp(A(B₂), m^⊥) = {p + 1, p + 3}`
  (plus a concrete `ZMod 3` witness).
- Example (`example:132-66-37-33`): over any `CharZero` field `K`, the balanced multiarrangement
  `(132, 66, 37, 33)` and its dual `(2, 68, 97, 101)` both have exponents `{133, 135}`.
- Classification reduction (`corollary:MinPlusMaxIsUpToHalf`): explicit exponent determination
  for odd-size balanced multiplicities via Abe's bound
  (`multiExponents_coxeterB2_of_isBalanced_of_odd` and witness
  `exists_odd_balanced_coxeterB2_exponents`), even-balanced duality reduction
  (`exists_min_add_max_le_half_dual`), and complete `p = 0` classification trichotomy
  (`classification_reduction_coxeterB2`).
- Open arrangement conjectures and peak-point predicate: recalls of
  `HyperplaneArrangement.TeraoConjecture`, `HyperplaneArrangement.IsBalancedPeakPoint`,
  `HyperplaneArrangement.CoxeterB2NonPeakConjecture`, and the joint-hypothesis non-vacuity witness
  `HyperplaneArrangement.exists_coxeterB2NonPeakHypotheses` from
  `PaperLib.Geometry.HyperplaneArrangement.PeakPoint`.

## Main declarations

* `Papers.arxiv_2610_36547.sharpnessMulti`,
  `Papers.arxiv_2610_36547.sharpness_multiExponents`,
  `Papers.arxiv_2610_36547.exists_sharpness_zmod3`:
  sharpness example at `|m| = 2p + 4` for `p ≥ 3`.
* `Papers.arxiv_2610_36547.ex132Multi`,
  `Papers.arxiv_2610_36547.example_132_66_37_33`:
  exact exponents `{133, 135}` for `x^132 y^66 (x - y)^37 (x + y)^33` and its dual.
* `Papers.arxiv_2610_36547.multiExponents_coxeterB2_of_isBalanced_of_odd`,
  `Papers.arxiv_2610_36547.exists_odd_balanced_coxeterB2_exponents`,
  `Papers.arxiv_2610_36547.exists_min_add_max_le_half_dual`,
  `Papers.arxiv_2610_36547.classification_reduction_coxeterB2`:
  odd-balanced exponent formula and witness, even-balanced `min + max ≤ |m| / 2` reduction,
  and complete `p = 0` classification reduction.
* `Papers.arxiv_2610_36547.TeraoConjecture`,
  `Papers.arxiv_2610_36547.IsBalancedPeakPoint`,
  `Papers.arxiv_2610_36547.isBalancedPeakPoint_iff`,
  `Papers.arxiv_2610_36547.b2NonPeakConjecture`,
  `Papers.arxiv_2610_36547.b2NonPeakConjecture_iff`,
  `Papers.arxiv_2610_36547.exists_b2NonPeakHypotheses`:
  recalls of Terao's conjecture, Abe–Numata balanced peak points, the Section 4 non-peak-point
  conjecture, and its non-vacuity witness.

## Source correspondence

- `100_section1.tex`: Terao's conjecture (`TeraoConjecture`),
  Example `example:132-66-37-33`, Section 1 sharpness example (`|m| = 2p + 4`), Corollary
  `corollary:MinPlusMaxIsUpToHalf`.
- `400_section4.tex`: Conjecture (`b2NonPeakConjecture`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped LinearAlgebra.Projectivization Finset
open HyperplaneArrangement
open Module (Dual)
open MvPolynomial (C X homogeneousSubmodule)

/-! ### 1. Multiplicity constructor and Saito basis degree helper -/

section SharedHelpers

private noncomputable def b2Multi (K : Type*) [Field K] (a b c d : ℕ) :
    ℙ K (Dual K (Fin 2 → K)) → ℕ := by
  classical
  exact fun H ↦
    if H = coxeterB2LineX K then a
    else if H = coxeterB2LineY K then b
    else if H = coxeterB2LineXSubY K then c
    else if H = coxeterB2LineXAddY K then d
    else 0

private lemma b2Multi_apply (K : Type*) [Field K] (hp2 : ringChar K ≠ 2) (a b c d : ℕ) :
    b2Multi K a b c d (coxeterB2LineX K) = a ∧
    b2Multi K a b c d (coxeterB2LineY K) = b ∧
    b2Multi K a b c d (coxeterB2LineXSubY K) = c ∧
    b2Multi K a b c d (coxeterB2LineXAddY K) = d := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [b2Multi]
  · simp [b2Multi, (coxeterB2LineX_ne_Y K).symm]
  · simp [b2Multi, (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm]
  · simp [b2Multi, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
      (coxeterB2LineXSubY_ne_XAddY K hp2).symm]

private lemma exists_nonzero_homog_of_min_exponent {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 2 → K)))} {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {d₁ d₂ : ℕ} (hmult : multiExponents A m = {d₁, d₂}) :
    ∃ η : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
      η ∈ logDerMultiSubmodule A m ∧ IsHomogeneousDeriv η d₁ ∧ η ≠ 0 := by
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A m).mp (isFreeMultiCoord_fin_two A m)
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦
    multiDefiningPoly_ne_zero A m
      (by obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)
  have hθ_ne : ∀ j : Fin 2, θ j ≠ 0 := fun j hj ↦ by
    apply hdet_ne
    rw [← show ![θ 0, θ 1] = θ from funext fun k ↦ by fin_cases k <;> rfl,
      det_saitoMatrix_fin_two]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [hj]
  have hmult_d : Finset.univ.val.map d = {d₁, d₂} := by
    rw [← coordMultiExponents_eq_of_saito hθd hdet,
      ← show multiExponents A m = coordMultiExponents A m by
        simpa using multiExponents_eq_coordMultiExponents
          (LinearEquiv.refl K (Fin 2 → K)) A m,
      hmult]
  have hpair : ({d 0, d 1} : Multiset ℕ) = {d₁, d₂} := by
    rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide] at hmult_d
    simpa [Multiset.insert_eq_cons] using hmult_d
  have hd_mem : d₁ ∈ ({d 0, d 1} : Multiset ℕ) := by
    rw [hpair]
    simp
  rcases (by simpa using hd_mem : d₁ = d 0 ∨ d₁ = d 1) with h0 | h1
  · exact ⟨θ 0, (hθd 0).1, h0 ▸ (hθd 0).2, hθ_ne 0⟩
  · exact ⟨θ 1, (hθd 1).1, h1 ▸ (hθd 1).2, hθ_ne 1⟩

end SharedHelpers

/-! ### 2. Sharpness example for `p ≥ 3` (`|m| = 2p + 4`) -/

section SharpnessExample

/-- Multiplicity `x¹ y³ (x - y)^p (x + y)^p` demonstrating sharpness of `|m| ≤ 2p + 2` for
`p = ringChar K ≥ 3`. -/
noncomputable def sharpnessMulti (K : Type*) [Field K] :
    ℙ K (Dual K (Fin 2 → K)) → ℕ :=
  b2Multi K 1 3 (ringChar K) (ringChar K)

lemma sharpnessMulti_apply (K : Type*) [Field K] (hp2 : ringChar K ≠ 2) :
    sharpnessMulti K (coxeterB2LineX K) = 1 ∧
    sharpnessMulti K (coxeterB2LineY K) = 3 ∧
    sharpnessMulti K (coxeterB2LineXSubY K) = ringChar K ∧
    sharpnessMulti K (coxeterB2LineXAddY K) = ringChar K := by
  rw [sharpnessMulti]
  exact b2Multi_apply K hp2 1 3 (ringChar K) (ringChar K)

private lemma linearPoly_eq_X_sub_X_of_sharp {K : Type*} [Field K] :
    linearPoly ((LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) -
      LinearMap.proj (1 : Fin 2)) = (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

private lemma linearPoly_eq_X_add_X_of_sharp {K : Type*} [Field K] :
    linearPoly ((LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) +
      LinearMap.proj (1 : Fin 2)) = (X 0 + X 1 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp

private lemma isCoprime_X_add_C_and_sub {K : Type*} [Field K] (hp2 : (2 : K) ≠ 0) :
    IsCoprime (Polynomial.X : Polynomial K) (1 - Polynomial.X) ∧
    IsCoprime (Polynomial.X : Polynomial K) (1 + Polynomial.X) ∧
    IsCoprime (1 - Polynomial.X : Polynomial K) (1 + Polynomial.X) := by
  have hc01 : IsCoprime (Polynomial.X - Polynomial.C (0 : K))
      (Polynomial.X - Polynomial.C (1 : K)) :=
    isCoprime_X_sub_C_of_ne (zero_ne_one' K)
  have hc0m1 : IsCoprime (Polynomial.X - Polynomial.C (0 : K))
      (Polynomial.X - Polynomial.C (-1 : K)) :=
    isCoprime_X_sub_C_of_ne (by simp)
  have hc1m1 : IsCoprime (Polynomial.X - Polynomial.C (1 : K))
      (Polynomial.X - Polynomial.C (-1 : K)) :=
    isCoprime_X_sub_C_of_ne (fun h ↦ hp2 (by
      have h' : (1 : K) - (-1) = 0 := sub_eq_zero.mpr h
      simpa [sub_neg_eq_add, one_add_one_eq_two] using h'))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : Polynomial K) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) by
      rw [map_one]; ring]
    simpa only [map_zero, sub_zero] using hc01.neg_right
  · rw [show (1 : Polynomial K) + Polynomial.X = Polynomial.X - Polynomial.C (-1) by
      rw [map_neg, map_one]; ring]
    simpa only [map_zero, sub_zero] using hc0m1
  · rw [show (1 : Polynomial K) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) by
      rw [map_one]; ring,
      show (1 : Polynomial K) + Polynomial.X = Polynomial.X - Polynomial.C (-1) by
      rw [map_neg, map_one]; ring]
    exact hc1m1.neg_left

/-- Sharpness of `multiExponents_coxeterB2_dual`: for `p = ringChar K ≥ 3` and
`m = (1, 3, p, p)` (`|m| = 2p + 4`), `m` is balanced, `exp(A(B₂), m) = {p, p + 4}`, and
`exp(A(B₂), m^⊥) = {p + 1, p + 3}`. -/
theorem sharpness_multiExponents (K : Type*) [Field K] (hp3 : 3 ≤ ringChar K) :
    IsBalancedMulti (coxeterB2Arrangement K) (sharpnessMulti K) ∧
    ∑ H ∈ coxeterB2Arrangement K, sharpnessMulti K H = 2 * ringChar K + 4 ∧
    multiExponents (coxeterB2Arrangement K) (sharpnessMulti K) =
      {ringChar K, ringChar K + 4} ∧
    multiExponents (coxeterB2Arrangement K) (dualMultiplicity K (sharpnessMulti K)) =
      {ringChar K + 1, ringChar K + 3} := by
  set p := ringChar K
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : K) ≠ 0 := by
    have : CharP K p := ringChar.charP K
    rw [ne_eq, ← Nat.cast_two (R := K), CharP.cast_eq_zero_iff K p]
    intro hdvd
    have hp_prime := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp2 h2
  set A := coxeterB2Arrangement K
  set m := sharpnessMulti K
  have hm_vals : m (coxeterB2LineX K) = 1 ∧ m (coxeterB2LineY K) = 3 ∧
      m (coxeterB2LineXSubY K) = p ∧ m (coxeterB2LineXAddY K) = p :=
    sharpnessMulti_apply K hp2
  have hsum : ∑ H ∈ A, m H = 2 * p + 4 := by
    rw [sum_coxeterB2Arrangement K hp2, hm_vals.1, hm_vals.2.1, hm_vals.2.2.1, hm_vals.2.2.2]
    omega
  have hbal : IsBalancedMulti A m := by
    rw [isBalancedMulti_iff, hsum]
    intro H hH
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]; omega
    · rw [hm_vals.2.1]; omega
    · rw [hm_vals.2.2.1]; omega
    · rw [hm_vals.2.2.2]; omega
  have hmax : ∀ H ∈ A, m H ≤ p := fun H hH ↦ by
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]; omega
    · rw [hm_vals.2.1]; omega
    · rw [hm_vals.2.2.1]
    · rw [hm_vals.2.2.2]
  have hexp_m : multiExponents A m = {p, p + 4} := by
    have h := multiExponents_border
      (isDefinedOverPrimeField_coxeterB2Arrangement K (by omega)) hmax
      (by change 2 * p ≤ ∑ H ∈ A, m H; rw [hsum]; omega)
    rw [show ringChar K = p from rfl, hsum, show 2 * p + 4 - p = p + 4 by omega] at h
    exact h
  set m' := dualMultiplicity K m
  have hm'_vals : m' (coxeterB2LineX K) = p + 1 ∧ m' (coxeterB2LineY K) = p - 1 ∧
      m' (coxeterB2LineXSubY K) = 2 ∧ m' (coxeterB2LineXAddY K) = 2 := by
    have hsdiv : (∑ J ∈ A, m J) / 2 = p + 2 := by rw [hsum]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show m' (coxeterB2LineX K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineX K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.1]
      omega
    · rw [show m' (coxeterB2LineY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.1]
      omega
    · rw [show m' (coxeterB2LineXSubY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineXSubY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.2.1]
      omega
    · rw [show m' (coxeterB2LineXAddY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineXAddY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.2.2]
      omega
  have hsum' : ∑ H ∈ A, m' H = 2 * (p + 2) := by
    have hev : Even (∑ H ∈ coxeterB2Arrangement K, m H) :=
      ⟨p + 2, by change ∑ H ∈ A, m H = (p + 2) + (p + 2); rw [hsum]; omega⟩
    rw [show ∑ H ∈ A, m' H = ∑ H ∈ coxeterB2Arrangement K, dualMultiplicity K m H from rfl,
      sum_dualMultiplicity hp2 hbal hev, show ∑ H ∈ coxeterB2Arrangement K, m H = ∑ H ∈ A, m H from
        rfl, hsum]
    omega
  have hfree' := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m'
  obtain ⟨d₁, d₂, h12, hmult', hsum_d⟩ :=
    exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hfree'
  have hd₁_ub : d₁ ≤ p + 1 := by
    let θ := (X 0 : MvPolynomial (Fin 2) K) • frobeniusDeriv K (Fin 2) p
    have hθ_hom : IsHomogeneousDeriv θ (p + 1) := by
      simpa [add_comm] using isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0)
        (isHomogeneousDeriv_frobeniusDeriv K (Fin 2) p)
    have hfrob_sub : frobeniusDeriv K (Fin 2) p (X 0 - X 1 : MvPolynomial (Fin 2) K) =
        (X 0 - X 1 : MvPolynomial (Fin 2) K) ^ p := by
      rw [← linearPoly_eq_X_sub_X_of_sharp]
      refine frobeniusDeriv_linearPoly_eq_pow (by omega) fun i ↦ ?_
      fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    have hfrob_add : frobeniusDeriv K (Fin 2) p (X 0 + X 1 : MvPolynomial (Fin 2) K) =
        (X 0 + X 1 : MvPolynomial (Fin 2) K) ^ p := by
      rw [← linearPoly_eq_X_add_X_of_sharp]
      refine frobeniusDeriv_linearPoly_eq_pow (by omega) fun i ↦ ?_
      fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
    have hθ_mem : θ ∈ logDerMultiSubmodule A m' := by
      rw [mem_logDerMultiSubmodule_coxeterB2_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hm'_vals.1, smul_apply, frobeniusDeriv_X, smul_eq_mul, mul_comm, ← pow_succ]
      · rw [hm'_vals.2.1, smul_apply, frobeniusDeriv_X, smul_eq_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      · rw [hm'_vals.2.2.1, smul_apply, hfrob_sub, smul_eq_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      · rw [hm'_vals.2.2.2, smul_apply, hfrob_add, smul_eq_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have hθ_ne : (⟨⟨θ, (mem_homogDerivSubmodule_iff K (Fin 2)).mpr hθ_hom⟩,
        (mem_logDerHomogSubmodule_iff).mpr hθ_mem⟩ :
        logDerHomogSubmodule K (Fin 2) A m' (p + 1)) ≠ 0 := by
      intro h0
      have hx0 := congrArg (fun d : logDerHomogSubmodule K (Fin 2) A m' (p + 1) ↦ d.1.1 (X 0)) h0
      simp only [θ, ZeroMemClass.coe_zero, FunLike.coe_zero, Pi.zero_apply,
        smul_apply, frobeniusDeriv_X, smul_eq_mul] at hx0
      exact pow_ne_zero (p + 1) (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)) (by
        simpa [mul_comm, ← pow_succ] using hx0.symm)
    have hdim_pos : 0 < homogLogDerDim K (Fin 2) A m' (p + 1) := by
      rw [homogLogDerDim_def]
      exact Module.finrank_pos_iff.mpr ⟨⟨_, 0, hθ_ne⟩⟩
    have hdim_eq := homogLogDerDim_half_sub_one_eq hsum' (by omega) h12 hmult'
    rw [show p + 2 - 1 = p + 1 by omega] at hdim_eq
    omega
  have hd₁_lb : p + 1 ≤ d₁ := by
    by_contra hlt
    have hd₁_le : d₁ ≤ p := by omega
    obtain ⟨η, hη_mem, hη_hom, hη_ne⟩ := exists_nonzero_homog_of_min_exponent hmult'
    have hη_log := mem_logDerMultiSubmodule_coxeterB2_iff.mp hη_mem
    have hη0 : η (X 0) = 0 := by
      by_contra hx_ne
      obtain ⟨q, hq⟩ := hm'_vals.1 ▸ hη_log.1
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hx_ne)
      have hdeg1 : (η (X 0)).totalDegree = d₁ :=
        ((isHomogeneousDeriv_iff.mp hη_hom) 0).totalDegree hx_ne
      have hpow_ne : (X 0 : MvPolynomial (Fin 2) K) ^ (p + 1) ≠ 0 :=
        pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
      have hdeg_pow : ((X 0 : MvPolynomial (Fin 2) K) ^ (p + 1)).totalDegree = p + 1 := by
        simp [((MvPolynomial.isHomogeneous_X K 0).pow (p + 1)).totalDegree hpow_ne]
      have hdeg2 : (η (X 0)).totalDegree = (p + 1) + q.totalDegree := by
        rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hpow_ne hq_ne, hdeg_pow]
      omega
    have hη1_hom : (η (X 1)).IsHomogeneous d₁ := (isHomogeneousDeriv_iff.mp hη_hom) 1
    have hdvd1 : (X 1 : MvPolynomial (Fin 2) K) ^ (p - 1) ∣ η (X 1) := hm'_vals.2.1 ▸ hη_log.2.1
    have hdvd2 : (X 0 - X 1 : MvPolynomial (Fin 2) K) ^ 2 ∣ η (X 1) := by
      have h := hm'_vals.2.2.1 ▸ hη_log.2.2.1
      rw [map_sub, hη0, zero_sub] at h
      exact dvd_neg.mp h
    have hdvd3 : (X 0 + X 1 : MvPolynomial (Fin 2) K) ^ 2 ∣ η (X 1) := by
      have h := hm'_vals.2.2.2 ▸ hη_log.2.2.2
      rwa [map_add, hη0, zero_add] at h
    set g := dehomogY K (η (X 1))
    have hg1 : (Polynomial.X : Polynomial K) ^ (p - 1) ∣ g := by
      simpa [dehomogY_X_one] using map_dvd (dehomogY K) hdvd1
    have hg2 : ((1 - Polynomial.X : Polynomial K) ^ 2) ∣ g := by
      simpa [dehomogY_X_zero, dehomogY_X_one] using map_dvd (dehomogY K) hdvd2
    have hg3 : ((1 + Polynomial.X : Polynomial K) ^ 2) ∣ g := by
      simpa [dehomogY_X_zero, dehomogY_X_one] using map_dvd (dehomogY K) hdvd3
    have hcop := isCoprime_X_add_C_and_sub h2ne
    have hprod_dvd : (Polynomial.X : Polynomial K) ^ (p - 1) *
        (1 - Polynomial.X) ^ 2 * (1 + Polynomial.X) ^ 2 ∣ g := by
      have h12' : ((Polynomial.X : Polynomial K) ^ (p - 1)) * (1 - Polynomial.X) ^ 2 ∣ g :=
        ((hcop.1.pow_left).pow_right).mul_dvd hg1 hg2
      have h12_3 : IsCoprime ((Polynomial.X : Polynomial K) ^ (p - 1) * (1 - Polynomial.X) ^ 2)
          ((1 + Polynomial.X) ^ 2) :=
        ((hcop.2.1.pow_left).pow_right).mul_left ((hcop.2.2.pow_left).pow_right)
      exact h12_3.mul_dvd h12' hg3
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hne1 : (Polynomial.X : Polynomial K) ^ (p - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hne2 : (1 - Polynomial.X : Polynomial K) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have hc1 := congrArg (Polynomial.eval 0) h0
        simp at hc1
      have hne3 : (1 + Polynomial.X : Polynomial K) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have hc1 := congrArg (Polynomial.eval 0) h0
        simp at hc1
      have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hg_ne
      have hdeg12 : ((Polynomial.X : Polynomial K) ^ (p - 1) * (1 - Polynomial.X) ^ 2).natDegree =
          (p - 1) + 2 := by
        rw [Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_X_pow,
          show (1 - Polynomial.X : Polynomial K) = -(Polynomial.X - Polynomial.C 1) by
            rw [map_one]; ring,
          neg_pow, even_two.neg_one_pow, one_mul, Polynomial.natDegree_pow,
          Polynomial.natDegree_X_sub_C]
      have hdeg123 : ((Polynomial.X : Polynomial K) ^ (p - 1) * (1 - Polynomial.X) ^ 2 *
          (1 + Polynomial.X) ^ 2).natDegree = p + 3 := by
        rw [Polynomial.natDegree_mul (mul_ne_zero hne1 hne2) hne3, hdeg12,
          show (1 + Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C (-1) by
            rw [map_neg, map_one]; ring,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        omega
      rw [hdeg123] at hdeg_le
      have hdeg_g : g.natDegree ≤ d₁ := natDegree_dehomogY_le hη1_hom
      omega
    have hη1 : η (X 1) = 0 := by
      have hhom := homogOfPoly_dehomogY hη1_hom
      simpa [g, hg0, homogOfPoly_zero] using hhom.symm
    exact hη_ne (deriv_ext_X fun i ↦ by fin_cases i <;> assumption)
  have hd₁_eq : d₁ = p + 1 := by omega
  have hd₂_eq : d₂ = p + 3 := by omega
  rw [hmult', hd₁_eq, hd₂_eq]
  exact ⟨hbal, hsum, hexp_m, rfl⟩

/-- Concrete characteristic-`3` sharpness witness over `ZMod 3`. -/
theorem exists_sharpness_zmod3 :
    ∃ (K : Type) (_ : Field K) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      ringChar K = 3 ∧ IsBalancedMulti (coxeterB2Arrangement K) m ∧
        ∑ H ∈ coxeterB2Arrangement K, m H = 10 ∧
        multiExponents (coxeterB2Arrangement K) m = {3, 7} ∧
        multiExponents (coxeterB2Arrangement K) (dualMultiplicity K m) = {4, 6} := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have h := sharpness_multiExponents (ZMod 3) (by rw [hchar])
  rw [hchar] at h
  exact ⟨ZMod 3, inferInstance, sharpnessMulti (ZMod 3), hchar, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end SharpnessExample

/-! ### 3. Example `(132, 66, 37, 33)` (`example:132-66-37-33`) -/

section Example132

private def ex132UList : List ℤ := [
  4204636121, 435273972168, 22179769317090, 741297178953408, 18270215312130936,
  353948748773533760, 5610322186848887200, 74777358325199055680, 854795141808128528700,
  8505297415044205320160, 74506917265347442502088, 579769068918512099600064,
  4035787073721285365737800, 25272478100057226308383680, 142999542192493098523888960,
  733639605996495121945313600, 3421508267809378233515147350, 14532319435193928062547745200,
  56276263785812163354699997020, 198785845658636923810789976640, 640352823073124680343014361160,
  1879432229810199223028428870080, 5017414725340270269936897415200,
  12153082808275273862750388117440, 26615262855544069067918584971580,
  52455668125511518773917101467104, 92475389518865007323121916957032,
  144672886463690147005532244330560, 198778444924784047457987959936632,
  236591691855072426879019194375744, 239429047998742845101373242112000,
  200689296069590530758676614943680, 134031042631565464638013004265945,
  67020161158351013698205760463560, 22378768550696006738386342277010,
  3778535325425915440291079258112, 19679871486593309584849371136]

private def ex132VList : List ℤ := [
  4204636121, -397243979790, 18423209343910, -558801035430414, 12460184544453009,
  -217672891417265872, 3100274800590962274, -36989891856983778804, 376965528886164670725,
  -3329207556075276562050, 25762410630652522169070, -176169822956545634539050,
  1071609589640015423886525, -5827765815492250738274460, 28443530358093238386719210,
  -124930456170681440492433080, 494681004796104311777884635, -1767386471559121183986275410,
  5697472174029897581663415730, -16557000721173649924815987330, 43292919298684281472091668355,
  -101556806114239022441346066680, 212832245616882453523668633030,
  -396209400040981932400027653140, 650228517825220942860374641415,
  -931255264116852824272064597214, 1148279574748760340877427803450,
  -1196632812203202234930078954630, 1026721408405339956241195914351,
  -697660066156984237030617864156, 352640655818477203266731348078,
  -118079228919559857509096226816, 19679871486593309584849371136]

private noncomputable def listToPoly (K : Type*) [Ring K] (l : List ℤ) : Polynomial K :=
  l.foldr (fun (c : ℤ) (p : Polynomial K) ↦ Polynomial.C (c : K) + Polynomial.X * p) 0

private lemma listToPoly_nil (K : Type*) [Ring K] : listToPoly K [] = 0 := by
  rw [listToPoly]
  rfl

private lemma listToPoly_cons (K : Type*) [Ring K] (c : ℤ) (l : List ℤ) :
    listToPoly K (c :: l) = Polynomial.C (c : K) + Polynomial.X * listToPoly K l :=
  rfl

private lemma natDegree_listToPoly_le (K : Type*) [Ring K] (l : List ℤ) :
    (listToPoly K l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [listToPoly_nil]
  | cons c l ih =>
    cases l with
    | nil => simp [listToPoly_cons, listToPoly_nil]
    | cons d ds =>
      rw [listToPoly_cons]
      have h1 := Polynomial.natDegree_add_le (Polynomial.C (c : K))
        (Polynomial.X * listToPoly K (d :: ds))
      have h2 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial K))
        (q := listToPoly K (d :: ds))
      have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := Polynomial.natDegree_X_le
      simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right] at h1
      simp only [List.length_cons] at ih ⊢
      omega

private lemma coeff_zero_listToPoly_cons (K : Type*) [Ring K] (c : ℤ) (l : List ℤ) :
    (listToPoly K (c :: l)).coeff 0 = (c : K) := by
  simp [listToPoly_cons]

private def listAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

private def listSub : List ℤ → List ℤ → List ℤ
  | a, [] => a
  | [], y :: ys => (-y) :: listSub [] ys
  | x :: xs, y :: ys => (x - y) :: listSub xs ys

private def listScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: listScale c xs

private def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => listAdd (listScale a b) (0 :: listMul as b)

private def listMulFast : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, b => listMul a b
  | fuel + 1, a, b =>
    if a.length ≤ 1 then listMul a b
    else
      let k := a.length / 2
      listAdd (listMulFast fuel (a.take k) b)
        (List.replicate k 0 ++ listMulFast fuel (a.drop k) b)

private def listSqPow : ℕ → List ℤ → List ℤ
  | 0, b => b
  | k + 1, b => listSqPow k (listMul b b)

private def ex132Pow32SubList : List ℤ := [
  1, -32, 496, -4960, 35960, -201376, 906192, -3365856, 10518300, -28048800, 64512240,
  -129024480, 225792840, -347373600, 471435600, -565722720, 601080390, -565722720, 471435600,
  -347373600, 225792840, -129024480, 64512240, -28048800, 10518300, -3365856, 906192, -201376,
  35960, -4960, 496, -32, 1]

private def ex132Pow32AddList : List ℤ := [
  1, 32, 496, 4960, 35960, 201376, 906192, 3365856, 10518300, 28048800, 64512240, 129024480,
  225792840, 347373600, 471435600, 565722720, 601080390, 565722720, 471435600, 347373600,
  225792840, 129024480, 64512240, 28048800, 10518300, 3365856, 906192, 201376, 35960, 4960, 496,
  32, 1]

private def ex132Pow97List : List ℤ := [
  1, -97, 4656, -147440, 3464840, -64446024, 988172368, -12846240784, 144520208820,
  -1429144287220, 12576469727536, -99468442390512, 712857170465336, -4660989191504120,
  27965935149024720, -154744841157936784, 793067310934426018, -3778732481511088674,
  16794366584493727440, -69829208430263393040, 272333912878027232856, -998557680552766520472,
  3449562896455011616176, -11248574662353298748400, 34683105208922671140900,
  -101274667210054199731428, 280452924581688553102416, -737487320196292121121168,
  1843718300490730302802920, -4386778025305530720462120, 9943363524025869633047472,
  -21490495358378492432715504, 44324146676655640642475727, -87305137393412625507906735,
  164339082152306118603118560, -295810347874151013485613408, 509451154672148967669667536,
  -839905957702732081833776208, 1326167301635892760790172960, -2006253097346606997092825760,
  2909066991152580145784597352, -4044312646236513861212732904, 5392416861648685148283643872,
  -6897277381178550771060474720, 8464840422355494128119673520, -9969700941885359750896504368,
  11270096716913884935796048416, -12229253884310811313310605728, 12738806129490428451365214300,
  -12738806129490428451365214300, 12229253884310811313310605728, -11270096716913884935796048416,
  9969700941885359750896504368, -8464840422355494128119673520, 6897277381178550771060474720,
  -5392416861648685148283643872, 4044312646236513861212732904, -2909066991152580145784597352,
  2006253097346606997092825760, -1326167301635892760790172960, 839905957702732081833776208,
  -509451154672148967669667536, 295810347874151013485613408, -164339082152306118603118560,
  87305137393412625507906735, -44324146676655640642475727, 21490495358378492432715504,
  -9943363524025869633047472, 4386778025305530720462120, -1843718300490730302802920,
  737487320196292121121168, -280452924581688553102416, 101274667210054199731428,
  -34683105208922671140900, 11248574662353298748400, -3449562896455011616176,
  998557680552766520472, -272333912878027232856, 69829208430263393040, -16794366584493727440,
  3778732481511088674, -793067310934426018, 154744841157936784, -27965935149024720,
  4660989191504120, -712857170465336, 99468442390512, -12576469727536, 1429144287220,
  -144520208820, 12846240784, -988172368, 64446024, -3464840, 147440, -4656, 97, -1]

private def ex132Pow101List : List ℤ := [
  1, 101, 5050, 166650, 4082925, 79208745, 1267339920, 17199613200, 202095455100, 2088319702700,
  19212541264840, 158940114100040, 1192050855750300, 8160963550905900, 51297485177122800,
  297525414027312240, 1599199100396803290, 7995995501984016450, 37314645675925410100,
  163006083742200475700, 668324943343021950370, 2577824781465941808570, 9373908296239788394800,
  32197337191432316660400, 104641345872155029146300, 322295345286237489770604,
  942094086221309585483304, 2616928017281415515231400, 6916166902815169575968700,
  17409661513983013070541900, 41783187633559231369300560, 95696978128474368620010960,
  209337139656037681356273975, 437704928371715151926754675, 875409856743430303853509350,
  1675784582908852295948146470, 3072271735332895875904935195, 5397234129638871133346507775,
  9090078534128625066688855200, 14683973016669317415420458400, 22760158175837441993901710520,
  33862674359172779551902544920, 48375249084532542217003635600, 66375341767149302111702662800,
  87494768693060443692698964600, 110826707011209895344085355160, 134919469404951176940625649760,
  157884485473879036845412994400, 177620046158113916451089618700, 192119641762857909630770403900,
  199804427433372226016001220056, 199804427433372226016001220056, 192119641762857909630770403900,
  177620046158113916451089618700, 157884485473879036845412994400, 134919469404951176940625649760,
  110826707011209895344085355160, 87494768693060443692698964600, 66375341767149302111702662800,
  48375249084532542217003635600, 33862674359172779551902544920, 22760158175837441993901710520,
  14683973016669317415420458400, 9090078534128625066688855200, 5397234129638871133346507775,
  3072271735332895875904935195, 1675784582908852295948146470, 875409856743430303853509350,
  437704928371715151926754675, 209337139656037681356273975, 95696978128474368620010960,
  41783187633559231369300560, 17409661513983013070541900, 6916166902815169575968700,
  2616928017281415515231400, 942094086221309585483304, 322295345286237489770604,
  104641345872155029146300, 32197337191432316660400, 9373908296239788394800,
  2577824781465941808570, 668324943343021950370, 163006083742200475700, 37314645675925410100,
  7995995501984016450, 1599199100396803290, 297525414027312240, 51297485177122800,
  8160963550905900, 1192050855750300, 158940114100040, 19212541264840, 2088319702700,
  202095455100, 17199613200, 1267339920, 79208745, 4082925, 166650, 5050, 101, 1]

private lemma listToPoly_listAdd (K : Type*) [CommRing K] (a b : List ℤ) :
    listToPoly K (listAdd a b) = listToPoly K a + listToPoly K b := by
  induction a generalizing b with
  | nil => simp [listAdd, listToPoly_nil]
  | cons x xs ih =>
    cases b with
    | nil => simp [listAdd, listToPoly_nil]
    | cons y ys =>
      simp only [listAdd, listToPoly_cons, ih ys, Int.cast_add, map_add]
      ring

private lemma listToPoly_listSub (K : Type*) [CommRing K] (a b : List ℤ) :
    listToPoly K (listSub a b) = listToPoly K a - listToPoly K b := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simp [listSub, listToPoly_nil]
    | cons y ys ihy =>
      simp only [listSub, listToPoly_nil, listToPoly_cons, ihy, Int.cast_neg, map_neg]
      ring
  | cons x xs ih =>
    cases b with
    | nil => simp [listSub, listToPoly_nil]
    | cons y ys =>
      simp only [listSub, listToPoly_cons, ih ys, Int.cast_sub, map_sub]
      ring

private lemma listToPoly_listScale (K : Type*) [CommRing K] (c : ℤ) (a : List ℤ) :
    listToPoly K (listScale c a) = Polynomial.C (c : K) * listToPoly K a := by
  induction a with
  | nil => simp [listScale, listToPoly_nil]
  | cons x xs ih =>
    simp only [listScale, listToPoly_cons, ih, Int.cast_mul, map_mul]
    ring

private lemma listToPoly_listMul (K : Type*) [CommRing K] (a b : List ℤ) :
    listToPoly K (listMul a b) = listToPoly K a * listToPoly K b := by
  induction a with
  | nil => simp [listMul, listToPoly_nil]
  | cons x xs ih =>
    simp only [listMul, listToPoly_listAdd, listToPoly_listScale, listToPoly_cons,
      Int.cast_zero, map_zero, zero_add, ih]
    ring

private lemma listToPoly_append (K : Type*) [CommRing K] (x y : List ℤ) :
    listToPoly K (x ++ y) = listToPoly K x + Polynomial.X ^ x.length * listToPoly K y := by
  induction x with
  | nil => simp [listToPoly_nil]
  | cons c xs ih =>
    simp only [List.cons_append, listToPoly_cons, ih, List.length_cons, pow_succ']
    ring

private lemma listToPoly_replicate_zero_append (K : Type*) [CommRing K] (k : ℕ) (a : List ℤ) :
    listToPoly K (List.replicate k 0 ++ a) = Polynomial.X ^ k * listToPoly K a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, listToPoly_cons, ih, Int.cast_zero, map_zero,
      zero_add, pow_succ', mul_assoc]

private lemma listToPoly_listMulFast (K : Type*) [CommRing K] (fuel : ℕ) (a b : List ℤ) :
    listToPoly K (listMulFast fuel a b) = listToPoly K a * listToPoly K b := by
  induction fuel generalizing a b with
  | zero => exact listToPoly_listMul K a b
  | succ fuel ih =>
    rw [listMulFast]
    split_ifs with hlen
    · exact listToPoly_listMul K a b
    · have hk : a.length / 2 ≤ a.length := Nat.div_le_self _ _
      rw [listToPoly_listAdd, listToPoly_replicate_zero_append, ih, ih]
      conv_rhs => rw [← List.take_append_drop (a.length / 2) a, listToPoly_append]
      rw [List.length_take, Nat.min_eq_left hk]
      ring

private lemma listToPoly_listSqPow (K : Type*) [CommRing K] (k : ℕ) (b : List ℤ) :
    listToPoly K (listSqPow k b) = listToPoly K b ^ (2 ^ k) := by
  induction k generalizing b with
  | zero => simp [listSqPow]
  | succ k ih =>
    rw [listSqPow, ih, listToPoly_listMul, ← sq, ← pow_mul, pow_succ']

private lemma listToPoly_append_two_zeros (K : Type*) [CommRing K] (a : List ℤ) :
    listToPoly K (a ++ [0, 0]) = listToPoly K a := by
  induction a with
  | nil => simp [listToPoly_cons, listToPoly_nil]
  | cons x xs ih => simp [listToPoly_cons, ih]

private lemma list_eq_of_take_drop {α : Type*} (n : ℕ) (a b : List α)
    (h1 : a.take n = b.take n) (h2 : a.drop n = b.drop n) : a = b := by
  rw [← List.take_append_drop n a, ← List.take_append_drop n b, h1, h2]

private lemma listToPoly_ex132Pow97 (K : Type*) [CommRing K] :
    listToPoly K ex132Pow97List = (listToPoly K [1, -1]) ^ 97 := by
  have h32 : listSqPow 5 [1, -1] = ex132Pow32SubList := by decide
  have h97 : listMul [1, -1] (listMulFast 3 ex132Pow32SubList
      (listMulFast 3 ex132Pow32SubList ex132Pow32SubList)) = ex132Pow97List :=
    list_eq_of_take_drop 49 _ _ (by decide) (by decide)
  rw [← h97, listToPoly_listMul, listToPoly_listMulFast, listToPoly_listMulFast,
    ← h32, listToPoly_listSqPow]
  ring

private lemma listToPoly_ex132Pow101 (K : Type*) [CommRing K] :
    listToPoly K ex132Pow101List = (listToPoly K [1, 1]) ^ 101 := by
  have h5 : listMul [1, 1] (listSqPow 2 [1, 1]) = [1, 5, 10, 10, 5, 1] := by decide
  have h32 : listSqPow 5 [1, 1] = ex132Pow32AddList := by decide
  have h101 : listMulFast 2 [1, 5, 10, 10, 5, 1] (listMulFast 3 ex132Pow32AddList
      (listMulFast 3 ex132Pow32AddList ex132Pow32AddList)) = ex132Pow101List :=
    list_eq_of_take_drop 51 _ _ (by decide) (by decide)
  rw [← h101, listToPoly_listMulFast, ← h5, listToPoly_listMul, listToPoly_listSqPow,
    listToPoly_listMulFast, listToPoly_listMulFast, ← h32, listToPoly_listSqPow]
  ring

private def ex132P1List : List ℤ := listMulFast 3 ex132UList ex132Pow97List
private def ex132P2List : List ℤ := listMulFast 3 ex132VList ex132Pow101List
private def ex132SumList : List ℤ := listAdd ex132P1List ex132P2List
private def ex132DiffList : List ℤ := listSub ex132P2List ex132P1List
private def ex132FDoubleList : List ℤ := ex132SumList.take 132
private def ex132G1DoubleList : List ℤ := ex132DiffList.drop 68

private lemma ex132_list_identities :
    ex132FDoubleList ++ [0, 0] = ex132SumList ∧
    List.replicate 68 0 ++ ex132G1DoubleList = ex132DiffList ∧
    ex132FDoubleList.length = 132 ∧
    ex132G1DoubleList.length = 66 ∧
    ex132UList.length = 37 ∧
    ex132VList.length = 33 ∧
    ex132FDoubleList.head? = some 8409272242 := by
  have hsum_drop : ex132SumList.drop 132 = [0, 0] := by decide
  have hdiff_take : ex132DiffList.take 68 = List.replicate 68 0 := by decide
  have hg_len : ex132G1DoubleList.length = 66 := by decide
  have hu_len : ex132UList.length = 37 := by decide
  have hv_len : ex132VList.length = 33 := by decide
  have hsum_head : ex132SumList.head? = some 8409272242 := by decide
  have hF_eq : ex132FDoubleList ++ [0, 0] = ex132SumList := by
    rw [ex132FDoubleList, ← hsum_drop, List.take_append_drop]
  have hG_eq : List.replicate 68 0 ++ ex132G1DoubleList = ex132DiffList := by
    rw [ex132G1DoubleList, ← hdiff_take, List.take_append_drop]
  have hF_len : ex132FDoubleList.length = 132 := by
    have hle : 132 ≤ ex132SumList.length := by
      by_contra hlt
      have hnil : ex132SumList.drop 132 = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hsum_drop
      cases hsum_drop
    rw [ex132FDoubleList, List.length_take, Nat.min_eq_left hle]
  have hF_head : ex132FDoubleList.head? = some 8409272242 := by
    have hne : ex132FDoubleList ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hF_len
      cases hF_len
    rw [← List.head?_append_of_ne_nil _ hne, hF_eq, hsum_head]
  exact ⟨hF_eq, hG_eq, hF_len, hg_len, hu_len, hv_len, hF_head⟩

/-- Multiplicity `x^132 y^66 (x - y)^37 (x + y)^33` (`example:132-66-37-33`). -/
noncomputable def ex132Multi (K : Type*) [Field K] :
    ℙ K (Dual K (Fin 2 → K)) → ℕ :=
  b2Multi K 132 66 37 33

lemma ex132Multi_apply (K : Type*) [Field K] (hp2 : ringChar K ≠ 2) :
    ex132Multi K (coxeterB2LineX K) = 132 ∧
    ex132Multi K (coxeterB2LineY K) = 66 ∧
    ex132Multi K (coxeterB2LineXSubY K) = 37 ∧
    ex132Multi K (coxeterB2LineXAddY K) = 33 := by
  rw [ex132Multi]
  exact b2Multi_apply K hp2 132 66 37 33

/-- **Example (`example:132-66-37-33`)**: over any characteristic-zero field `K`,
`Q(A(B₂), m) = x^132 y^66 (x - y)^37 (x + y)^33` is balanced of size `268` with
`exp(A(B₂), m) = exp(A(B₂), m^⊥) = {133, 135}`. -/
theorem example_132_66_37_33 (K : Type*) [Field K] [CharZero K] :
    IsBalancedMulti (coxeterB2Arrangement K) (ex132Multi K) ∧
    ∑ H ∈ coxeterB2Arrangement K, ex132Multi K H = 268 ∧
    multiExponents (coxeterB2Arrangement K) (ex132Multi K) = {133, 135} ∧
    multiExponents (coxeterB2Arrangement K) (dualMultiplicity K (ex132Multi K)) = {133, 135} := by
  classical
  have hp0 : ringChar K = 0 := ringChar.eq_zero
  have hp2 : ringChar K ≠ 2 := by omega
  set A := coxeterB2Arrangement K
  set m := ex132Multi K
  have hm_vals : m (coxeterB2LineX K) = 132 ∧ m (coxeterB2LineY K) = 66 ∧
      m (coxeterB2LineXSubY K) = 37 ∧ m (coxeterB2LineXAddY K) = 33 :=
    ex132Multi_apply K hp2
  have hsum : ∑ H ∈ A, m H = 268 := by
    rw [sum_coxeterB2Arrangement K hp2, hm_vals.1, hm_vals.2.1, hm_vals.2.2.1, hm_vals.2.2.2]
  have hbal : IsBalancedMulti A m := by
    rw [isBalancedMulti_iff, hsum]
    intro H hH
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]; omega
    · rw [hm_vals.2.1]; omega
    · rw [hm_vals.2.2.1]; omega
    · rw [hm_vals.2.2.2]; omega
  have hm1 : ∀ H ∈ A, 1 ≤ m H := fun H hH ↦ by
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]; omega
    · rw [hm_vals.2.1]; omega
    · rw [hm_vals.2.2.1]; omega
    · rw [hm_vals.2.2.2]; omega
  set m' := dualMultiplicity K m
  have hm'_vals : m' (coxeterB2LineX K) = 2 ∧ m' (coxeterB2LineY K) = 68 ∧
      m' (coxeterB2LineXSubY K) = 97 ∧ m' (coxeterB2LineXAddY K) = 101 := by
    have hsdiv : (∑ J ∈ A, m J) / 2 = 134 := by rw [hsum]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show m' (coxeterB2LineX K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineX K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.1]
    · rw [show m' (coxeterB2LineY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.1]
    · rw [show m' (coxeterB2LineXSubY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineXSubY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.2.1]
    · rw [show m' (coxeterB2LineXAddY K) = (∑ J ∈ A, m J) / 2 - m (coxeterB2LineXAddY K) from
        dualMultiplicity_def K m _, hsdiv, hm_vals.2.2.2]
  have hsum' : ∑ H ∈ A, m' H = 2 * 134 := by
    have hev : Even (∑ H ∈ coxeterB2Arrangement K, m H) :=
      ⟨134, by change ∑ H ∈ A, m H = 134 + 134; rw [hsum]⟩
    rw [show ∑ H ∈ A, m' H = ∑ H ∈ coxeterB2Arrangement K, dualMultiplicity K m H from rfl,
      sum_dualMultiplicity hp2 hbal hev, show ∑ H ∈ coxeterB2Arrangement K, m H = ∑ H ∈ A, m H from
        rfl, hsum]
  have hfree' := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m'
  obtain ⟨d₁, d₂, h12, hmult', hsum_d⟩ :=
    exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hfree'
  have hd₁_ub : d₁ ≤ 133 := by
    have hids := ex132_list_identities
    let Fpoly : Polynomial K := Polynomial.C (2⁻¹ : K) * listToPoly K ex132FDoubleList
    let G1poly : Polynomial K := Polynomial.C (2⁻¹ : K) * listToPoly K ex132G1DoubleList
    let Upoly : Polynomial K := listToPoly K ex132UList
    let Vpoly : Polynomial K := listToPoly K ex132VList
    have hF_deg : Fpoly.natDegree ≤ 131 := by
      have h1 : Fpoly.natDegree ≤ (listToPoly K ex132FDoubleList).natDegree :=
        Polynomial.natDegree_C_mul_le (2⁻¹ : K) (listToPoly K ex132FDoubleList)
      have h2 := natDegree_listToPoly_le K ex132FDoubleList
      rw [hids.2.2.1] at h2
      omega
    have hG1_deg : G1poly.natDegree ≤ 65 := by
      have h1 : G1poly.natDegree ≤ (listToPoly K ex132G1DoubleList).natDegree :=
        Polynomial.natDegree_C_mul_le (2⁻¹ : K) (listToPoly K ex132G1DoubleList)
      have h2 := natDegree_listToPoly_le K ex132G1DoubleList
      rw [hids.2.2.2.1] at h2
      omega
    have hU_deg : Upoly.natDegree ≤ 36 := by
      have h2 := natDegree_listToPoly_le K ex132UList
      rw [hids.2.2.2.2.1] at h2
      omega
    have hV_deg : Vpoly.natDegree ≤ 32 := by
      have h2 := natDegree_listToPoly_le K ex132VList
      rw [hids.2.2.2.2.2.1] at h2
      omega
    have hsub_base : listToPoly K [1, -1] = 1 - Polynomial.X := by
      rw [listToPoly_cons, listToPoly_cons, listToPoly_nil]
      simp [sub_eq_add_neg]
    have hadd_base : listToPoly K [1, 1] = 1 + Polynomial.X := by
      rw [listToPoly_cons, listToPoly_cons, listToPoly_nil]
      simp
    have hP1_eq : listToPoly K ex132P1List = (1 - Polynomial.X) ^ 97 * Upoly := by
      rw [ex132P1List, listToPoly_listMulFast, listToPoly_ex132Pow97, hsub_base, mul_comm]
    have hP2_eq : listToPoly K ex132P2List = (1 + Polynomial.X) ^ 101 * Vpoly := by
      rw [ex132P2List, listToPoly_listMulFast, listToPoly_ex132Pow101, hadd_base, mul_comm]
    have hF_eq : listToPoly K ex132FDoubleList =
        (1 - Polynomial.X) ^ 97 * Upoly + (1 + Polynomial.X) ^ 101 * Vpoly := by
      rw [← listToPoly_append_two_zeros K ex132FDoubleList, hids.1, ex132SumList,
        listToPoly_listAdd, hP1_eq, hP2_eq]
    have hG1_eq : Polynomial.X ^ 68 * listToPoly K ex132G1DoubleList =
        (1 + Polynomial.X) ^ 101 * Vpoly - (1 - Polynomial.X) ^ 97 * Upoly := by
      rw [← listToPoly_replicate_zero_append K 68 ex132G1DoubleList, hids.2.1, ex132DiffList,
        listToPoly_listSub, hP2_eq, hP1_eq]
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have hsub_poly : Fpoly - Polynomial.X ^ 68 * G1poly = (1 - Polynomial.X) ^ 97 * Upoly := by
      have hmul : Fpoly - Polynomial.X ^ 68 * G1poly =
          Polynomial.C (2⁻¹ : K) * (listToPoly K ex132FDoubleList -
            Polynomial.X ^ 68 * listToPoly K ex132G1DoubleList) := by
        dsimp only [Fpoly, G1poly]
        ring
      rw [hmul, hF_eq, hG1_eq]
      have h2inv : Polynomial.C (2⁻¹ : K) * 2 = (1 : Polynomial K) := by
        rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ h2ne, map_one]
      calc
        Polynomial.C (2⁻¹ : K) *
            (((1 - Polynomial.X) ^ 97 * Upoly + (1 + Polynomial.X) ^ 101 * Vpoly) -
              ((1 + Polynomial.X) ^ 101 * Vpoly - (1 - Polynomial.X) ^ 97 * Upoly))
          = (Polynomial.C (2⁻¹ : K) * 2) * ((1 - Polynomial.X) ^ 97 * Upoly) := by ring
        _ = (1 - Polynomial.X) ^ 97 * Upoly := by rw [h2inv, one_mul]
    have hadd_poly : Fpoly + Polynomial.X ^ 68 * G1poly = (1 + Polynomial.X) ^ 101 * Vpoly := by
      have hmul : Fpoly + Polynomial.X ^ 68 * G1poly =
          Polynomial.C (2⁻¹ : K) * (listToPoly K ex132FDoubleList +
            Polynomial.X ^ 68 * listToPoly K ex132G1DoubleList) := by
        dsimp only [Fpoly, G1poly]
        ring
      rw [hmul, hF_eq, hG1_eq]
      have h2inv : Polynomial.C (2⁻¹ : K) * 2 = (1 : Polynomial K) := by
        rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ h2ne, map_one]
      calc
        Polynomial.C (2⁻¹ : K) *
            (((1 - Polynomial.X) ^ 97 * Upoly + (1 + Polynomial.X) ^ 101 * Vpoly) +
              ((1 + Polynomial.X) ^ 101 * Vpoly - (1 - Polynomial.X) ^ 97 * Upoly))
          = (Polynomial.C (2⁻¹ : K) * 2) * ((1 + Polynomial.X) ^ 101 * Vpoly) := by ring
        _ = (1 + Polynomial.X) ^ 101 * Vpoly := by rw [h2inv, one_mul]
    let fx : MvPolynomial (Fin 2) K := (X 0) ^ 2 * homogOfPoly 131 Fpoly
    let fy : MvPolynomial (Fin 2) K := (X 1) ^ 68 * homogOfPoly 65 G1poly
    have hfx_hom : fx.IsHomogeneous 133 := by
      simpa using ((MvPolynomial.isHomogeneous_X K 0).pow 2).mul
        (isHomogeneous_homogOfPoly 131 Fpoly)
    have hfy_hom : fy.IsHomogeneous 133 := by
      simpa using ((MvPolynomial.isHomogeneous_X K 1).pow 68).mul
        (isHomogeneous_homogOfPoly 65 G1poly)
    let θ := coordDeriv ![fx, fy]
    have hθ_hom : IsHomogeneousDeriv θ 133 := isHomogeneousDeriv_iff.mpr fun i ↦ by
      fin_cases i
      · simpa [θ, coordDeriv_X] using hfx_hom
      · simpa [θ, coordDeriv_X] using hfy_hom
    have hθ_sub : θ (X 0 - X 1) = (X 0 - X 1) ^ 97 * homogOfPoly 36 Upoly := by
      have hL : (θ (X 0 - X 1)).IsHomogeneous 133 := by
        rw [map_sub]
        simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact hfx_hom.sub hfy_hom
      have hR : ((X 0 - X 1 : MvPolynomial (Fin 2) K) ^ 97 * homogOfPoly 36 Upoly).IsHomogeneous
          133 := by
        have h1 : (X 0 - X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_X K 1)
        simpa using (h1.pow 97).mul (isHomogeneous_homogOfPoly 36 Upoly)
      rw [← homogOfPoly_dehomogY hL, ← homogOfPoly_dehomogY hR]
      congr 1
      rw [map_sub, map_sub (dehomogY K)]
      simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, fx, fy, map_mul, map_pow, dehomogY_X_zero, dehomogY_X_one,
        one_pow, one_mul, dehomogY_homogOfPoly hF_deg, dehomogY_homogOfPoly hG1_deg,
        dehomogY_homogOfPoly hU_deg, map_sub]
      exact hsub_poly
    have hθ_add : θ (X 0 + X 1) = (X 0 + X 1) ^ 101 * homogOfPoly 32 Vpoly := by
      have hL : (θ (X 0 + X 1)).IsHomogeneous 133 := by
        rw [map_add]
        simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact hfx_hom.add hfy_hom
      have hR : ((X 0 + X 1 : MvPolynomial (Fin 2) K) ^ 101 * homogOfPoly 32 Vpoly).IsHomogeneous
          133 := by
        have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)
        simpa using (h1.pow 101).mul (isHomogeneous_homogOfPoly 32 Vpoly)
      rw [← homogOfPoly_dehomogY hL, ← homogOfPoly_dehomogY hR]
      congr 1
      rw [map_add, map_add (dehomogY K)]
      simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, fx, fy, map_mul, map_pow, dehomogY_X_zero, dehomogY_X_one,
        one_pow, one_mul, dehomogY_homogOfPoly hF_deg, dehomogY_homogOfPoly hG1_deg,
        dehomogY_homogOfPoly hV_deg, map_add]
      exact hadd_poly
    have hθ_mem : θ ∈ logDerMultiSubmodule A m' := by
      rw [mem_logDerMultiSubmodule_coxeterB2_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hm'_vals.1]
        simp [θ, coordDeriv_X, fx]
      · rw [hm'_vals.2.1]
        simp [θ, coordDeriv_X, fy]
      · rw [hm'_vals.2.2.1, hθ_sub]
        exact dvd_mul_right _ _
      · rw [hm'_vals.2.2.2, hθ_add]
        exact dvd_mul_right _ _
    have hfx_ne : fx ≠ 0 := by
      intro h0
      have hdeh : dehomogY K fx = 0 := by rw [h0, map_zero]
      simp only [fx, map_mul, map_pow, dehomogY_X_zero, one_pow, one_mul,
        dehomogY_homogOfPoly hF_deg] at hdeh
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hids.2.2.2.2.2.2
      have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hdeh
      simp only [Fpoly, Polynomial.coeff_C_mul, htl, coeff_zero_listToPoly_cons,
        Polynomial.coeff_zero] at hc0
      have h8409 : ((8409272242 : ℤ) : K) ≠ 0 := by norm_num
      exact mul_ne_zero (inv_ne_zero h2ne) h8409 hc0
    have hθ_ne : (⟨⟨θ, (mem_homogDerivSubmodule_iff K (Fin 2)).mpr hθ_hom⟩,
        (mem_logDerHomogSubmodule_iff).mpr hθ_mem⟩ :
        logDerHomogSubmodule K (Fin 2) A m' 133) ≠ 0 := by
      intro h0
      have hx0 := congrArg (fun d : logDerHomogSubmodule K (Fin 2) A m' 133 ↦ d.1.1 (X 0)) h0
      simp only [θ, ZeroMemClass.coe_zero, FunLike.coe_zero, Pi.zero_apply, coordDeriv_X,
        Matrix.cons_val_zero] at hx0
      exact hfx_ne hx0
    have hdim_pos : 0 < homogLogDerDim K (Fin 2) A m' 133 := by
      rw [homogLogDerDim_def]
      exact Module.finrank_pos_iff.mpr ⟨⟨_, 0, hθ_ne⟩⟩
    have hdim_eq := homogLogDerDim_half_sub_one_eq hsum' (by omega) h12 hmult'
    change homogLogDerDim K (Fin 2) A m' 133 = 134 - d₁ at hdim_eq
    omega
  have hd₁_lb : 133 ≤ d₁ := by
    let B : Finset (ℙ K (Dual K (Fin 2 → K))) :=
      {coxeterB2LineY K, coxeterB2LineXSubY K, coxeterB2LineXAddY K}
    have hBA : B ⊆ A := by
      intro H hH
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl <;> simp [A]
    have hB_card : B.card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
        Finset.card_insert_of_notMem (by
        simp [coxeterB2LineXSubY_ne_XAddY K hp2]),
        Finset.card_singleton]
    have hB_sum : ∑ H ∈ B, m' H = 266 := by
      rw [Finset.sum_insert (by simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
        Finset.sum_insert (by simp [coxeterB2LineXSubY_ne_XAddY K hp2]),
        Finset.sum_singleton, hm'_vals.2.1, hm'_vals.2.2.1, hm'_vals.2.2.2]
      omega
    have hB_bal : IsBalancedMulti B m' := by
      rw [isBalancedMulti_iff, hB_sum]
      intro H hH
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl <;>
        simp [hm'_vals.2.1, hm'_vals.2.2.1, hm'_vals.2.2.2]
    have hB_free := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) B m'
    obtain ⟨e₁, e₂, he12, hmult_B, hsum_B⟩ :=
      exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hB_free
    have hdiff_B := abs_sub_le_card_sub_two_of_isBalancedMulti (Module.finrank_fin_fun K)
      ⟨coxeterB2LineY K, by simp [B]⟩ hB_bal hmult_B
    rw [hB_card] at hdiff_B
    norm_num at hdiff_B
    rw [abs_sub_le_iff] at hdiff_B
    rw [hB_sum] at hsum_B
    have he₁_eq : e₁ = 133 := by omega
    have he₂_eq : e₂ = 133 := by omega
    rw [he₁_eq, he₂_eq] at hmult_B
    by_contra hlt
    have hd₁_lt : d₁ < 133 := by omega
    obtain ⟨η, hη_mem, hη_hom, hη_ne⟩ := exists_nonzero_homog_of_min_exponent hmult'
    have hη_B : η ∈ logDerMultiSubmodule B m' :=
      logDerMultiSubmodule_antitone hBA le_rfl hη_mem
    obtain ⟨φ, df, hφd, hdet_B⟩ := (isFreeMultiCoord_def B m').mp (isFreeMultiCoord_fin_two B m')
    have hmult_df : Finset.univ.val.map df = ({133, 133} : Multiset ℕ) := by
      rw [← coordMultiExponents_eq_of_saito hφd hdet_B,
        ← show multiExponents B m' = coordMultiExponents B m' by
          simpa using multiExponents_eq_coordMultiExponents
            (LinearEquiv.refl K (Fin 2 → K)) B m',
        hmult_B]
    have hpair_df : ({df 0, df 1} : Multiset ℕ) = {133, 133} := by
      rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide] at hmult_df
      simpa [Multiset.insert_eq_cons] using hmult_df
    have hdf0 : df 0 = 133 := by
      have hm0 : df 0 ∈ ({133, 133} : Multiset ℕ) := hpair_df ▸ by simp
      simpa using hm0
    have hdf1 : df 1 = 133 := by
      have hm1' : df 1 ∈ ({133, 133} : Multiset ℕ) := hpair_df ▸ by simp
      simpa using hm1'
    have hspan_B := span_eq_logDerMultiSubmodule_of_associated_det (fun j ↦ (hφd j).1) hdet_B
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp
      (hspan_B.symm ▸ hη_B)
    have hη_eq : f 0 • φ 0 + f 1 • φ 1 = η := by simpa [Fin.sum_univ_two] using hf
    have hcomp := congrArg (homogComponentDeriv d₁) hη_eq
    have hadd_comp : homogComponentDeriv d₁ (f 0 • φ 0 + f 1 • φ 1) =
        homogComponentDeriv d₁ (f 0 • φ 0) + homogComponentDeriv d₁ (f 1 • φ 1) :=
      deriv_ext_X fun i ↦ by simp [homogComponentDeriv_X]
    rw [hadd_comp,
      homogComponentDeriv_smul_of_isHomogeneousDeriv d₁ (f 0) (hdf0 ▸ (hφd 0).2),
      homogComponentDeriv_smul_of_isHomogeneousDeriv d₁ (f 1) (hdf1 ▸ (hφd 1).2),
      homogComponentDeriv_of_isHomogeneousDeriv hη_hom] at hcomp
    have hnot : ¬ 133 ≤ d₁ := by omega
    simp only [hnot, ↓reduceIte, add_zero] at hcomp
    exact hη_ne hcomp.symm
  have hd₁_eq : d₁ = 133 := by omega
  have hd₂_eq : d₂ = 135 := by omega
  have hexp_dual : multiExponents A m' = {133, 135} := by
    rw [hmult', hd₁_eq, hd₂_eq]
  have hexp_orig : multiExponents A m = {133, 135} := by
    have hev : Even (∑ H ∈ coxeterB2Arrangement K, m H) :=
      ⟨134, by change ∑ H ∈ A, m H = 134 + 134; rw [hsum]⟩
    rw [← multiExponents_coxeterB2_dual K hp2 hm1 hbal hev (Or.inl hp0)]
    exact hexp_dual
  exact ⟨hbal, hsum, hexp_orig, hexp_dual⟩

end Example132

/-! ### 4. Classification reduction (`corollary:MinPlusMaxIsUpToHalf`) and Section 4 -/

section ClassificationReductionAndConjecture

/-- In characteristic zero, any balanced multiplicity `m` on `A(B₂)` of odd total size has
multi-exponents `{|m| / 2, |m| / 2 + 1}` by Abe's balanced exponent bound. -/
theorem multiExponents_coxeterB2_of_isBalanced_of_odd (K : Type*) [Field K] [CharZero K]
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (hodd : ¬ Even (∑ H ∈ coxeterB2Arrangement K, m H)) :
    multiExponents (coxeterB2Arrangement K) m =
      {(∑ H ∈ coxeterB2Arrangement K, m H) / 2,
       (∑ H ∈ coxeterB2Arrangement K, m H) / 2 + 1} := by
  have hp0 : ringChar K = 0 := ringChar.eq_zero
  have hp2 : ringChar K ≠ 2 := by omega
  set A := coxeterB2Arrangement K
  have hAne : A.Nonempty := ⟨coxeterB2LineX K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)⟩
  have hcard : A.card = 4 := card_coxeterB2Arrangement K hp2
  have hfree := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m
  obtain ⟨d₁, d₂, h12, hmult, hsum⟩ :=
    exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hfree
  have hdiff := abs_sub_le_card_sub_two_of_isBalancedMulti (Module.finrank_fin_fun K)
    hAne hbal hmult
  rw [hcard] at hdiff
  norm_num at hdiff
  rw [abs_sub_le_iff] at hdiff
  rw [← hsum] at hodd
  have hd_diff_ne0 : d₂ ≠ d₁ := fun heq ↦ hodd ⟨d₁, by omega⟩
  have hd_diff_ne2 : d₂ ≠ d₁ + 2 := fun heq ↦ hodd ⟨d₁ + 1, by omega⟩
  have hd₂_eq : d₂ = d₁ + 1 := by omega
  have hhalf : (∑ H ∈ A, m H) / 2 = d₁ := by omega
  rw [hmult, hhalf, hd₂_eq]

/-- Odd-size balanced witness on `A(B₂)`: over `ℚ`, the positive balanced multiplicity
`(1, 1, 2, 3)` has odd size `7`, satisfies `|m| / 2 < min m + max m`, and directly has
multi-exponents `{3, 4}` by Abe's bound. -/
theorem exists_odd_balanced_coxeterB2_exponents :
    ∃ (A : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) (m : ℙ ℚ (Dual ℚ (Fin 2 → ℚ)) → ℕ)
      (hAne : A.Nonempty),
      A = coxeterB2Arrangement ℚ ∧
      (∀ H ∈ A, 1 ≤ m H) ∧
      IsBalancedMulti A m ∧
      ¬ Even (∑ H ∈ A, m H) ∧
      (∑ H ∈ A, m H : ℚ) / 2 < (A.inf' hAne m + A.sup' hAne m : ℚ) ∧
      multiExponents A m = {3, 4} := by
  have hp2 : ringChar ℚ ≠ 2 := by simp
  set A := coxeterB2Arrangement ℚ
  set m := b2Multi ℚ 1 1 2 3
  have hm_vals : m (coxeterB2LineX ℚ) = 1 ∧ m (coxeterB2LineY ℚ) = 1 ∧
      m (coxeterB2LineXSubY ℚ) = 2 ∧ m (coxeterB2LineXAddY ℚ) = 3 :=
    b2Multi_apply ℚ hp2 1 1 2 3
  have hAne : A.Nonempty := ⟨coxeterB2LineX ℚ, (mem_coxeterB2Arrangement_iff ℚ).mpr (Or.inl rfl)⟩
  have hm1 : ∀ H ∈ A, 1 ≤ m H := fun H hH ↦ by
    rcases (mem_coxeterB2Arrangement_iff ℚ).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]
    · rw [hm_vals.2.1]
    · rw [hm_vals.2.2.1]; omega
    · rw [hm_vals.2.2.2]; omega
  have hsum : ∑ H ∈ A, m H = 7 := by
    rw [sum_coxeterB2Arrangement ℚ hp2, hm_vals.1, hm_vals.2.1, hm_vals.2.2.1, hm_vals.2.2.2]
  have hbal : IsBalancedMulti A m := by
    rw [isBalancedMulti_iff, hsum]
    intro H hH
    rcases (mem_coxeterB2Arrangement_iff ℚ).mp hH with rfl | rfl | rfl | rfl
    · rw [hm_vals.1]; omega
    · rw [hm_vals.2.1]; omega
    · rw [hm_vals.2.2.1]; omega
    · rw [hm_vals.2.2.2]; omega
  have hodd : ¬ Even (∑ H ∈ A, m H) := by
    rw [hsum]
    decide
  have hmin : A.inf' hAne m = 1 := by
    apply le_antisymm
    · exact Finset.inf'_le m ((mem_coxeterB2Arrangement_iff ℚ).mpr (Or.inl rfl)) |>.trans_eq
        hm_vals.1
    · exact Finset.le_inf' hAne m fun H hH ↦ hm1 H hH
  have hmax : A.sup' hAne m = 3 := by
    apply le_antisymm
    · refine Finset.sup'_le hAne m fun H hH ↦ ?_
      rcases (mem_coxeterB2Arrangement_iff ℚ).mp hH with rfl | rfl | rfl | rfl
      · rw [hm_vals.1]; omega
      · rw [hm_vals.2.1]; omega
      · rw [hm_vals.2.2.1]; omega
      · rw [hm_vals.2.2.2]
    · exact (Finset.le_sup' m ((mem_coxeterB2Arrangement_iff ℚ).mpr
        (Or.inr (Or.inr (Or.inr rfl))))).trans' (le_of_eq hm_vals.2.2.2.symm)
  have hgt : (∑ H ∈ A, m H : ℚ) / 2 < (A.inf' hAne m + A.sup' hAne m : ℚ) := by
    have hsum_q : (∑ H ∈ A, (m H : ℚ)) = 7 := by
      rw [← Nat.cast_sum, hsum]
      norm_num
    rw [hsum_q, hmin, hmax]
    norm_num
  have hexp : multiExponents A m = {3, 4} := by
    have h := multiExponents_coxeterB2_of_isBalanced_of_odd ℚ hbal hodd
    rw [show ∑ H ∈ coxeterB2Arrangement ℚ, m H = 7 from hsum] at h
    simpa [show (7 : ℕ) / 2 = 3 by decide] using h
  exact ⟨A, m, hAne, rfl, hm1, hbal, hodd, hgt, hexp⟩

/-- **Even-balanced duality reduction**: for any balanced even-size multiplicity
`m : A(B₂) → ℤ_{>0}` with `ringChar K = 0` or `3 ≤ ringChar K ∧ |m| ≤ 2 * ringChar K + 2`,
either `m` or `m^⊥` satisfies `min + max ≤ |m'| / 2`, while preserving positivity,
balancedness, size, and exponents. -/
theorem exists_min_add_max_le_half_dual (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp : ringChar K = 0 ∨
      (3 ≤ ringChar K ∧ ∑ H ∈ coxeterB2Arrangement K, m H ≤ 2 * ringChar K + 2)) :
    ∃ m' : ℙ K (Dual K (Fin 2 → K)) → ℕ,
      (∀ H ∈ coxeterB2Arrangement K, 1 ≤ m' H) ∧
      IsBalancedMulti (coxeterB2Arrangement K) m' ∧
      Even (∑ H ∈ coxeterB2Arrangement K, m' H) ∧
      ∑ H ∈ coxeterB2Arrangement K, m' H = ∑ H ∈ coxeterB2Arrangement K, m H ∧
      multiExponents (coxeterB2Arrangement K) m' =
        multiExponents (coxeterB2Arrangement K) m ∧
      ∀ hAne : (coxeterB2Arrangement K).Nonempty,
        (coxeterB2Arrangement K).inf' hAne m' + (coxeterB2Arrangement K).sup' hAne m' ≤
          (∑ H ∈ coxeterB2Arrangement K, m' H) / 2 := by
  set A := coxeterB2Arrangement K
  have hAne : A.Nonempty := ⟨coxeterB2LineX K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)⟩
  obtain ⟨s, hs⟩ := heven
  have hsum_eq : ∑ H ∈ A, m H = 2 * s := by omega
  have hdiv : 2 * s / 2 = s := by omega
  by_cases hle : A.inf' hAne m + A.sup' hAne m ≤ s
  · refine ⟨m, hm1, hbal, ⟨s, hs⟩, rfl, rfl, fun _ ↦ ?_⟩
    simpa [hsum_eq, hdiv] using hle
  · refine ⟨dualMultiplicity K m, fun H hH ↦ pos_dualMultiplicity hbal ⟨s, hs⟩ hH,
      isBalancedMulti_dualMultiplicity hp2 hm1 hbal ⟨s, hs⟩, ?_,
      sum_dualMultiplicity hp2 hbal ⟨s, hs⟩,
      multiExponents_coxeterB2_dual K hp2 hm1 hbal ⟨s, hs⟩ hp, fun _ ↦ ?_⟩
    · rw [sum_dualMultiplicity hp2 hbal ⟨s, hs⟩]
      exact ⟨s, hs⟩
    · rw [sum_dualMultiplicity hp2 hbal ⟨s, hs⟩, hsum_eq, hdiv]
      obtain ⟨Hmax, hHmax_mem, hHmax_eq⟩ := Finset.exists_mem_eq_sup' hAne m
      obtain ⟨Hsup, hHsup_mem, hHsup_eq⟩ := Finset.exists_mem_eq_sup' hAne (dualMultiplicity K m)
      have hinf_le : A.inf' hAne (dualMultiplicity K m) ≤ dualMultiplicity K m Hmax :=
        Finset.inf'_le (dualMultiplicity K m) hHmax_mem
      have hmin_le : A.inf' hAne m ≤ m Hsup := Finset.inf'_le m hHsup_mem
      have hm_lt1 : m Hmax < s := by
        have := (isBalancedMulti_iff.mp hbal) Hmax hHmax_mem
        omega
      have hm_lt2 : m Hsup < s := by
        have := (isBalancedMulti_iff.mp hbal) Hsup hHsup_mem
        omega
      have hd1 : dualMultiplicity K m Hmax = s - m Hmax := by
        rw [dualMultiplicity_def, hsum_eq, hdiv]
      have hd2 : dualMultiplicity K m Hsup = s - m Hsup := by
        rw [dualMultiplicity_def, hsum_eq, hdiv]
      omega

/-- **Corollary (`corollary:MinPlusMaxIsUpToHalf`)**: characteristic-`0` classification reduction
for Coxeter multiarrangements of type `B₂`: every positive multiplicity `m` either has exponents
explicitly determined—unbalanced via `multiExponents_of_half_le` or odd balanced via
`multiExponents_coxeterB2_of_isBalanced_of_odd`—or is even balanced and reduces via `m` or `m^⊥`
to a multiplicity satisfying `min + max ≤ |m'| / 2` with the same exponents. -/
theorem classification_reduction_coxeterB2 (K : Type*) [Field K] [CharZero K]
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H) :
    (∃ H₀ ∈ coxeterB2Arrangement K,
      ∑ H ∈ coxeterB2Arrangement K, m H ≤ 2 * m H₀ ∧
      multiExponents (coxeterB2Arrangement K) m =
        {m H₀, (∑ H ∈ coxeterB2Arrangement K, m H) - m H₀}) ∨
    (∃ m' : ℙ K (Dual K (Fin 2 → K)) → ℕ,
      (∀ H ∈ coxeterB2Arrangement K, 1 ≤ m' H) ∧
      IsBalancedMulti (coxeterB2Arrangement K) m' ∧
      Even (∑ H ∈ coxeterB2Arrangement K, m' H) ∧
      multiExponents (coxeterB2Arrangement K) m' =
        multiExponents (coxeterB2Arrangement K) m ∧
      ∀ hAne : (coxeterB2Arrangement K).Nonempty,
        (coxeterB2Arrangement K).inf' hAne m' + (coxeterB2Arrangement K).sup' hAne m' ≤
          (∑ H ∈ coxeterB2Arrangement K, m' H) / 2) ∨
    (IsBalancedMulti (coxeterB2Arrangement K) m ∧
      ¬ Even (∑ H ∈ coxeterB2Arrangement K, m H) ∧
      multiExponents (coxeterB2Arrangement K) m =
        {(∑ H ∈ coxeterB2Arrangement K, m H) / 2,
         (∑ H ∈ coxeterB2Arrangement K, m H) / 2 + 1}) := by
  have hp0 : ringChar K = 0 := ringChar.eq_zero
  have hp2 : ringChar K ≠ 2 := by omega
  by_cases hbal : IsBalancedMulti (coxeterB2Arrangement K) m
  · by_cases heven : Even (∑ H ∈ coxeterB2Arrangement K, m H)
    · obtain ⟨m', hm'1, hm'bal, hm'even, _, hm'exp, hm'red⟩ :=
        exists_min_add_max_le_half_dual K hp2 hm1 hbal heven (Or.inl hp0)
      exact Or.inr (Or.inl ⟨m', hm'1, hm'bal, hm'even, hm'exp, hm'red⟩)
    · exact Or.inr (Or.inr ⟨hbal, heven,
        multiExponents_coxeterB2_of_isBalanced_of_odd K hbal heven⟩)
  · rw [isBalancedMulti_iff, not_forall] at hbal
    obtain ⟨H₀, hH₀⟩ := hbal
    push Not at hH₀
    exact Or.inl ⟨H₀, hH₀.1, hH₀.2,
      multiExponents_of_half_le (Module.finrank_fin_fun K) m hH₀.1 hH₀.2⟩

/-- A balanced central `2`-multiarrangement `(A, m)` is a *peak point* (Abe–Numata) when its
multi-exponents `{d₁, d₂}` saturate Abe's balanced bound `|d₁ - d₂| + 2 = |A|`. -/
public abbrev IsBalancedPeakPoint := @HyperplaneArrangement.IsBalancedPeakPoint

/-- Characterization of `IsBalancedPeakPoint A m` (`arXiv:2610.36547v1`, Section 4). -/
theorem isBalancedPeakPoint_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ} :
    IsBalancedPeakPoint A m ↔
      IsBalancedMulti A m ∧
        ∃ d₁ d₂ : ℕ, multiExponents A m = {d₁, d₂} ∧
          Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) + 2 = A.card :=
  HyperplaneArrangement.isBalancedPeakPoint_iff

/-- **Section 4 Conjecture (`400_section4.tex`)**: in characteristic zero (`ringChar K = 0`), if
`m` on `A(B₂)` is balanced of even size, satisfies `3 ≤ m(H) ≤ |m| / 2 - 3` for all `H ∈ A(B₂)`,
and satisfies `min(|m(H_x) - m(H_y)|, |m(H_{x-y}) - m(H_{x+y})|) ≥ 4`, then `m` is not a peak
point. -/
public abbrev b2NonPeakConjecture (K : Type*) [Field K] : Prop :=
  HyperplaneArrangement.CoxeterB2NonPeakConjecture K

/-- Characterization of `b2NonPeakConjecture K` (`arXiv:2610.36547v1`, Section 4). -/
theorem b2NonPeakConjecture_iff (K : Type*) [Field K] :
    b2NonPeakConjecture K ↔
      ringChar K = 0 →
        ∀ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
          IsBalancedMulti (coxeterB2Arrangement K) m →
          Even (∑ H ∈ coxeterB2Arrangement K, m H) →
          (∀ H ∈ coxeterB2Arrangement K,
            3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) →
          4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
            (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) →
          ¬ IsBalancedPeakPoint (coxeterB2Arrangement K) m :=
  HyperplaneArrangement.coxeterB2NonPeakConjecture_iff K

/-- Non-vacuity witness for the Section 4 conjecture: over any `CharZero` field `K`, the
multiplicity `(3, 7, 4, 8)` of total size `22` on `A(B₂)` satisfies all hypotheses of
`b2NonPeakConjecture K`. -/
theorem exists_b2NonPeakHypotheses (K : Type*) [Field K] [CharZero K] :
    ringChar K = 0 ∧
      ∃ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
        IsBalancedMulti (coxeterB2Arrangement K) m ∧
        Even (∑ H ∈ coxeterB2Arrangement K, m H) ∧
        (∀ H ∈ coxeterB2Arrangement K,
          3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) ∧
        4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
          (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) :=
  HyperplaneArrangement.exists_coxeterB2NonPeakHypotheses K

/-- **Terao's Conjecture** (`100_section1.tex`): over a field `K`, freeness of a central simple
hyperplane arrangement is determined by the isomorphism class of its intersection lattice. -/
public abbrev TeraoConjecture (K : Type*) [Field K] : Prop :=
  HyperplaneArrangement.TeraoConjecture K

end ClassificationReductionAndConjecture

end Papers.arxiv_2610_36547

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound
public import Papers.arxiv_2608_00741.DensityMatrixExponentiation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-to-Query Lifting and Purified Uniformity `Ω(n^{1/4} / ε)` Lower Bound

This module establishes the sample-to-query lifting theorem via phase-randomized rank-1
Householder purified oracles and exact finite-Fourier dephasing, and applies it to prove the
`Ω(n^{1/4} / ε)` branch of **Lemma 4.3** (`chen2025listlemma`) of Gao–Xu–Zheng–Li,
*"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`):

1. **Householder purified oracles (`householderPurifiedOracle`)**: constructs a valid purified
   oracle for any `p : PMF Ω` with garbage embedding `embedG : Ω → G` and phase assignment
   `θ : Ω → Fin (K + 1)` as a rank-1 Householder reflection about `phaseOracleVec`.
2. **Sample-to-query lifting (`sample_to_query_lifting`)**: combining `exists_dme_circuit_sim`
   with exact finite-Fourier dephasing over `Fin (K + 1)` lifts any `T`-query (`1 ≤ T`) purified
   quantum distinguisher into a classical `K`-sample (`K ≤ 362 T²`) distinguisher on
   `shiftedDist ω₀ p`.
3. **Purified uniformity `Ω(n^{1/4} / ε)` lower bound (`uniformity_testing_quarter_lower_bound`)**:
   combining `sample_to_query_lifting` with `Cslib.DistributionTesting.dist_paninskiMixture_sq_le`
   yields `(1 / 85) * n^(1/4) / ε ≤ C.queries` for every `n ≥ 4`, `ε ∈ (0, 1/2]`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Matrix Cslib.Quantum Cslib.Probability.PMF Cslib.DistributionTesting

/-! ### Householder Purified Oracles, Finite-Fourier Dephasing, and Lifting Theorem -/

/-- Shifted distribution `q` associated to `p : PMF Ω` and distinguished point `ω₀ : Ω`:
`q ω₀ = (1 + √(p ω₀)) / 2` and `q ω = p ω / (2 (1 + √(p ω₀)))` for `ω ≠ ω₀`. -/
noncomputable def shiftedDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) (p : PMF Ω) :
    PMF Ω := by
  let a : ℝ := Real.sqrt (p ω₀).toReal
  let w : Ω → ℝ := fun ω ↦ if ω = ω₀ then (1 + a) / 2 else (p ω).toReal / (2 * (1 + a))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ by
    dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)]
    have h0 : w ω₀ = (1 + a) / 2 := by simp [w]
    have hrest : ∑ ω ∈ Finset.univ.erase ω₀, w ω = (1 - (p ω₀).toReal) / (2 * (1 + a)) := by
      have hterm : ∀ ω ∈ Finset.univ.erase ω₀, w ω = (p ω).toReal / (2 * (1 + a)) :=
        fun ω hω ↦ by simp [w, Finset.ne_of_mem_erase hω]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      have htot := Cslib.Probability.PMF.sum_toReal p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)] at htot
      linarith
    rw [h0, hrest]
    have ha2 : a ^ 2 = (p ω₀).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hden : 1 + a ≠ 0 := by linarith
    field_simp [hden]
    nlinarith
  exact PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw_nn ω), hw_sum, ENNReal.ofReal_one])

/-- Formula for `(shiftedDist ω₀ p ω).toReal`. -/
theorem shiftedDist_apply_toReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ω₀ : Ω) (p : PMF Ω) (ω : Ω) :
    (shiftedDist ω₀ p ω).toReal =
      if ω = ω₀ then (1 + Real.sqrt (p ω₀).toReal) / 2
      else (p ω).toReal / (2 * (1 + Real.sqrt (p ω₀).toReal)) := by
  dsimp [shiftedDist]
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> positivity

/-- Phase-randomized Householder vector `u_{p,θ}` supported on `{(ω, embedG ω) | ω : Ω}`. -/
noncomputable def phaseOracleVec {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) : EuclideanSpace ℂ (Ω × G) :=
  ∑ ω : Ω,
    ((if ω = ω₀ then (1 : ℂ)
      else -(Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.I))) *
      ((Real.sqrt (shiftedDist ω₀ p ω).toReal : ℝ) : ℂ)) • ket (ω, embedG ω)

private theorem phaseOracleVec_apply {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) (ω : Ω) (g : G) :
    (phaseOracleVec ω₀ embedG p K θ).ofLp (ω, g) =
      if g = embedG ω then
        (if ω = ω₀ then (1 : ℂ)
         else -(Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
           Complex.I))) *
        ((Real.sqrt (shiftedDist ω₀ p ω).toReal : ℝ) : ℂ)
      else 0 := by
  simp only [phaseOracleVec, ofLp_sum]
  rw [Finset.sum_eq_single ω]
  · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, true_and]
    by_cases hg : g = embedG ω <;> simp [hg]
  · intro ω' _ hne
    simp only [ofLp_smul, ket_apply, Prod.mk.injEq, hne.symm, false_and, ite_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `phaseOracleVec` is a unit vector. -/
theorem phaseOracleVec_norm {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) : ‖phaseOracleVec ω₀ embedG p K θ‖ = 1 := by
  have hsq : ‖phaseOracleVec ω₀ embedG p K θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    calc ∑ ω : Ω, ∑ g : G, ‖(phaseOracleVec ω₀ embedG p K θ).ofLp (ω, g)‖ ^ 2
        = ∑ ω : Ω, (shiftedDist ω₀ p ω).toReal := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.sum_eq_single (embedG ω)]
          · rw [phaseOracleVec_apply]
            simp only [ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt ENNReal.toReal_nonneg]
            have hph : ‖if ω = ω₀ then (1 : ℂ)
                else -(Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.I))‖ = 1 := by
              split_ifs
              · simp
              · rw [norm_neg]; exact Complex.norm_exp_ofReal_mul_I _
            rw [hph, one_pow, one_mul]
          · intro g _ hg; rw [phaseOracleVec_apply]; simp [hg]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := Cslib.Probability.PMF.sum_toReal (shiftedDist ω₀ p)
  nlinarith [norm_nonneg (phaseOracleVec ω₀ embedG p K θ)]

/-- Phase-randomized rank-1 Householder purified oracle for `p`. -/
noncomputable def householderPurifiedOracle {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) :
    EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G) :=
  householderRefl (phaseOracleVec ω₀ embedG p K θ) (phaseOracleVec_norm ω₀ embedG p K θ)

/-- Exact action of `householderPurifiedOracle` on `ket (ω₀, embedG ω₀)`: prepares the purified
distribution state of `p` with garbage vectors `phase(ω) • ket (embedG ω)`. -/
theorem householderPurifiedOracle_apply_init {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) :
    householderPurifiedOracle ω₀ embedG p K θ (ket (ω₀, embedG ω₀)) =
      ∑ ω : Ω, ((Real.sqrt (p ω).toReal : ℝ) : ℂ) •
        prodState (ket ω)
          ((if ω = ω₀ then (-1 : ℂ)
            else Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I)) • ket (embedG ω)) := by
  set u := phaseOracleVec ω₀ embedG p K θ
  have hinner : inner ℂ u (ket (ω₀, embedG ω₀)) =
      ((Real.sqrt (shiftedDist ω₀ p ω₀).toReal : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ x : Ω × G, (ket (ω₀, embedG ω₀)).ofLp x * star (u.ofLp x) = _
    rw [Finset.sum_eq_single (ω₀, embedG ω₀)]
    · simp only [u, phaseOracleVec_apply, ket_apply, ite_true, one_mul, Complex.star_def,
        Complex.conj_ofReal]
    · intro x _ hx; simp [ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨ω, g⟩
  rw [householderPurifiedOracle, householderRefl_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hinner, ofLp_sum, Finset.sum_eq_single ω]
  · simp only [ofLp_smul, prodState_apply, ket_apply, Prod.mk.injEq, phaseOracleVec_apply]
    by_cases hg : g = embedG ω
    · subst hg
      simp only [ite_true, mul_one]
      by_cases hω : ω = ω₀
      · subst hω
        simp only [ite_true, and_self, one_mul, mul_neg, mul_one]
        have hq0 : (shiftedDist ω p ω).toReal = (1 + Real.sqrt (p ω).toReal) / 2 := by
          simp [shiftedDist_apply_toReal]
        have hsq : ((Real.sqrt (shiftedDist ω p ω).toReal : ℝ) : ℂ) *
            ((Real.sqrt (shiftedDist ω p ω).toReal : ℝ) : ℂ) =
            (((1 + Real.sqrt (p ω).toReal) / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg, hq0]
        push_cast at hsq ⊢
        linear_combination -2 * hsq
      · simp only [hω, false_and, ite_false, zero_sub]
        have hq0 : (shiftedDist ω₀ p ω₀).toReal = (1 + Real.sqrt (p ω₀).toReal) / 2 := by
          simp [shiftedDist_apply_toReal]
        have hqω : (shiftedDist ω₀ p ω).toReal =
            (p ω).toReal / (2 * (1 + Real.sqrt (p ω₀).toReal)) := by
          simp [shiftedDist_apply_toReal, hω]
        have hden : 0 < 1 + Real.sqrt (p ω₀).toReal := by positivity
        have hprod : 2 * Real.sqrt (shiftedDist ω₀ p ω₀).toReal *
            Real.sqrt (shiftedDist ω₀ p ω).toReal = Real.sqrt (p ω).toReal := by
          rw [hq0, hqω, mul_assoc, ← Real.sqrt_mul (by positivity)]
          have hmul : (1 + Real.sqrt (p ω₀).toReal) / 2 *
              ((p ω).toReal / (2 * (1 + Real.sqrt (p ω₀).toReal))) =
              (p ω).toReal / 4 := by field_simp [hden.ne']; ring
          rw [hmul, Real.sqrt_div ENNReal.toReal_nonneg,
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
        have hprodC : (2 : ℂ) * ((Real.sqrt (shiftedDist ω₀ p ω₀).toReal : ℝ) : ℂ) *
            ((Real.sqrt (shiftedDist ω₀ p ω).toReal : ℝ) : ℂ) =
            ((Real.sqrt (p ω).toReal : ℝ) : ℂ) := by
          exact_mod_cast hprod
        linear_combination Complex.exp
          (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * hprodC
    · simp only [hg, ite_false, mul_zero, sub_zero]
      have hne : ¬ (ω = ω₀ ∧ g = embedG ω₀) := fun ⟨h1, h2⟩ ↦ hg (h1.symm ▸ h2)
      simp only [hne, ite_false]
  · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `householderPurifiedOracle` is always a valid `IsPurifiedOracle p (ω₀, embedG ω₀)`. -/
theorem isPurifiedOracle_householderPurifiedOracle {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ)
    (θ : Ω → Fin (K + 1)) :
    IsPurifiedOracle p (ω₀, embedG ω₀) (householderPurifiedOracle ω₀ embedG p K θ) := by
  refine isPurifiedOracle_iff.mpr ⟨fun ω ↦
      (if ω = ω₀ then (-1 : ℂ)
       else Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
         Complex.I)) • ket (embedG ω), fun ω ↦ ?_,
      householderPurifiedOracle_apply_init ω₀ embedG p K θ⟩
  rw [norm_smul, norm_ket, mul_one]
  split_ifs
  · simp
  · exact Complex.norm_exp_ofReal_mul_I _

/-- Finite-Fourier orthogonality over `Fin (K + 1)` for bounded integer frequencies `|d| ≤ K`. -/
private theorem sum_roots_of_unity_fin (K : ℕ) (d : ℤ) (hd : |d| ≤ (K : ℤ)) :
    ∑ r : Fin (K + 1),
      Complex.exp (((2 * Real.pi * (d : ℝ) * (r.1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.I) =
      if d = 0 then ((K + 1 : ℕ) : ℂ) else 0 := by
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ite_false]
    set M : ℕ := K + 1
    set ζ : ℂ := Complex.exp (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
    have hterm : ∀ r : Fin M,
        Complex.exp (((2 * Real.pi * (d : ℝ) * (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          ζ ^ r.1 := fun r ↦ by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hterm]
    have hζ_ne1 : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hreal : 2 * Real.pi * (d : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hn
        simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h1
        have hL : ((((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ))).re =
            2 * Real.pi * (d : ℝ) / (M : ℝ) := Complex.ofReal_re _
        have hR : (((n : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I).re =
            (n : ℝ) * (2 * Real.pi) := by
          have : (n : ℂ) * (2 * Real.pi * Complex.I) / Complex.I =
              (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast; field_simp [Complex.I_ne_zero]
          rw [this, Complex.ofReal_re]
        linarith
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hd_eq : (d : ℝ) = (n : ℝ) * (M : ℝ) := by
        have hpi := Real.pi_ne_zero
        field_simp [hMpos.ne', hpi] at hreal
        linarith
      have hd_int : d = n * (M : ℤ) := by exact_mod_cast hd_eq
      have hdiv_abs : (M : ℤ) ∣ |d| := ⟨|n|, by
        rw [hd_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M), mul_comm]⟩
      have hle : (M : ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.mpr h0) hdiv_abs
      have : (M : ℤ) = (K : ℤ) + 1 := by simp [M]
      omega
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he : (M : ℂ) * (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hMne]
      rw [he, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (ζ - 1) * ∑ r : Fin M, ζ ^ r.1 = ζ ^ M - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r) M]
      have h := geom_sum_mul ζ M
      linear_combination h
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

/-- Normalized uniform superposition over all `K`-tuples having the same histogram as `x`. -/
private noncomputable def symState {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq G] (embedG : Ω → G) {K : ℕ} (x : Fin K → Ω) :
    EuclideanSpace ℂ (Fin K → Ω × G) :=
  let cls : Finset (Fin K → Ω) :=
    Finset.univ.filter fun y ↦ ∀ ω : Ω,
      (Finset.univ.filter fun t : Fin K ↦ y t = ω).card =
        (Finset.univ.filter fun t : Fin K ↦ x t = ω).card
  ((1 / Real.sqrt (cls.card : ℝ) : ℝ) : ℂ) •
    ∑ y ∈ cls, ket (fun t : Fin K ↦ (y t, embedG (y t)))

private theorem symState_ofLp_apply {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq G] (embedG : Ω → G) {K : ℕ} (x : Fin K → Ω)
    (f : Fin K → Ω × G) :
    let cls : Finset (Fin K → Ω) :=
      Finset.univ.filter fun y ↦ ∀ ω : Ω,
        (Finset.univ.filter fun t : Fin K ↦ y t = ω).card =
          (Finset.univ.filter fun t : Fin K ↦ x t = ω).card
    (symState embedG x).ofLp f =
      if (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls then
        ((1 / Real.sqrt (cls.card : ℝ) : ℝ) : ℂ)
      else 0 := by
  intro cls
  simp only [symState, ofLp_smul, ofLp_sum]
  by_cases hf : (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls
  · rcases hf with ⟨hg, hmem⟩
    have hboth : (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls := ⟨hg, hmem⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hboth h)]
    rw [Finset.sum_eq_single (fun t ↦ (f t).1)]
    · have heq : f = fun t ↦ ((f t).1, embedG (f t).1) :=
        funext fun t ↦ Prod.ext rfl (hg t)
      have hket : (ket (fun t ↦ ((f t).1, embedG (f t).1))).ofLp f = 1 := by
        rw [ket_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      rw [hket, mul_one]
    · intro y _ hy
      have hne : f ≠ fun t ↦ (y t, embedG (y t)) := fun h ↦
        hy (funext fun t ↦ congrArg Prod.fst (congrFun h t).symm)
      simp [ket_apply, hne]
    · intro h; exact absurd hmem h
  · simp only [hf, ite_false]
    rw [Finset.sum_eq_zero, mul_zero]
    intro y hy
    have hne : f ≠ fun t ↦ (y t, embedG (y t)) := by
      intro h; apply hf
      refine ⟨fun t ↦ ?_, ?_⟩
      · have ht := congrFun h t; simp [ht]
      · have : (fun t ↦ (f t).1) = y := funext fun t ↦ by have ht := congrFun h t; simp [ht]
        rwa [this]
    simp [ket_apply, hne]

private theorem symState_norm {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (embedG : Ω → G) {K : ℕ} (x : Fin K → Ω) :
    ‖symState embedG x‖ = 1 := by
  let cls : Finset (Fin K → Ω) :=
    Finset.univ.filter fun y ↦ ∀ ω : Ω,
      (Finset.univ.filter fun t : Fin K ↦ y t = ω).card =
        (Finset.univ.filter fun t : Fin K ↦ x t = ω).card
  have hx_mem : x ∈ cls := Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ ↦ rfl⟩
  have hcard_pos : (0 : ℝ) < cls.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx_mem⟩)
  have hsq : ‖symState embedG x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ f : Fin K → Ω × G,
        (symState embedG x).ofLp f =
          if (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls then
            ((1 / Real.sqrt (cls.card : ℝ) : ℝ) : ℂ)
          else 0 := fun f ↦ symState_ofLp_apply embedG x f
    simp_rw [hcoord]
    let emb : (Fin K → Ω) → (Fin K → Ω × G) := fun y t ↦ (y t, embedG (y t))
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦
      funext fun t ↦ congrArg Prod.fst (congrFun h t)
    calc ∑ f : Fin K → Ω × G,
          ‖if (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls then
            ((1 / Real.sqrt (cls.card : ℝ) : ℝ) : ℂ) else 0‖ ^ 2
        = ∑ f ∈ cls.image emb, (1 / (cls.card : ℝ)) := by
          have hite : ∀ f : Fin K → Ω × G,
              ‖if (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls then
                ((1 / Real.sqrt (cls.card : ℝ) : ℝ) : ℂ) else 0‖ ^ 2 =
              if (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls then
                (1 / (cls.card : ℝ)) else 0 := fun f ↦ by
            split_ifs
            · simp [Real.sq_sqrt hcard_pos.le]
            · simp
          simp_rw [hite, ← Finset.sum_filter]
          have hflt : (Finset.univ.filter fun f : Fin K → Ω × G ↦
              (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ cls) = cls.image emb := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨hg, hmem⟩
              exact ⟨fun t ↦ (f t).1, hmem, funext fun t ↦ Prod.ext rfl (hg t).symm⟩
            · rintro ⟨y, hy, rfl⟩
              exact ⟨fun _ ↦ rfl, by simpa [emb] using hy⟩
          rw [hflt]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_image_of_injective _ hemb_inj, nsmul_eq_mul]
          field_simp [hcard_pos.ne']
  nlinarith [norm_nonneg (symState embedG x)]

/-- **Exact Finite-Fourier Dephasing Identity**: averaging the `K`-copy state
`pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K)` uniformly over all
`θ : Ω → Fin (K + 1)` equals the classical mixture
`𝔼_{x ~ iid (shiftedDist ω₀ p) K} [|Sym(x)⟩⟨Sym(x)|]`. -/
private theorem avg_phaseOracle_eq_symMixture {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq G] (ω₀ : Ω) (embedG : Ω → G) (p : PMF Ω) (K : ℕ) :
    ∑ θ : Ω → Fin (K + 1),
      (((((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ : ℝ) : ℂ) •
        pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K) =
    ∑ x : Fin K → Ω,
      ((iid (shiftedDist ω₀ p) K x).toReal : ℂ) • pureState (symState embedG x) := by
  let q := shiftedDist ω₀ p
  let M : ℕ := K + 1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let cnt (x : Fin K → Ω) (ω : Ω) : ℕ := (Finset.univ.filter fun t : Fin K ↦ x t = ω).card
  let sameHist (x y : Fin K → Ω) : Prop := ∀ ω : Ω, cnt x ω = cnt y ω
  have hprod_eq : ∀ {x y : Fin K → Ω}, sameHist x y →
      ∀ f : Ω → ℝ, ∏ t : Fin K, f (x t) = ∏ t : Fin K, f (y t) := by
    intro x y hxy f
    have hgroup : ∀ z : Fin K → Ω, ∏ t : Fin K, f (z t) = ∏ ω : Ω, (f ω) ^ cnt z ω := fun z ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun ω _ ↦ by
        rw [Finset.prod_congr rfl (fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]),
          Finset.prod_const]
    rw [hgroup x, hgroup y]
    exact Finset.prod_congr rfl fun ω _ ↦ by rw [hxy ω]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let xa : Fin K → Ω := fun t ↦ (a t).1
  let xb : Fin K → Ω := fun t ↦ (b t).1
  by_cases hg : (∀ t, (a t).2 = embedG (xa t)) ∧ (∀ t, (b t).2 = embedG (xb t))
  · rcases hg with ⟨hga, hgb⟩
    have hLHS : ∑ θ : Ω → Fin M, ((((M : ℝ) ^ Fintype.card Ω)⁻¹ : ℝ) : ℂ) *
          pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K) a b =
        if sameHist xa xb then ((iid q K xa).toReal : ℂ) else 0 := by
      have hterm : ∀ θ : Ω → Fin M,
          pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K) a b =
          ((∏ t : Fin K, Real.sqrt (q (xa t)).toReal * Real.sqrt (q (xb t)).toReal : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (∑ ω ∈ Finset.univ.erase ω₀, (cnt xa ω + cnt xb ω))) *
          ∏ ω : Ω, Complex.exp (((2 * Real.pi *
            ((if ω = ω₀ then (0 : ℤ) else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)) : ℝ) *
            ((θ ω).1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
        intro θ
        rw [pureState_apply, tensorPowVec_apply, tensorPowVec_apply, star_prod,
          ← Finset.prod_mul_distrib]
        have hfac : ∀ t : Fin K,
            (phaseOracleVec ω₀ embedG p K θ).ofLp (a t) *
              star ((phaseOracleVec ω₀ embedG p K θ).ofLp (b t)) =
            (((Real.sqrt (q (xa t)).toReal * Real.sqrt (q (xb t)).toReal : ℝ) : ℂ)) *
            ((if xa t = ω₀ then (1 : ℂ) else -1) * (if xb t = ω₀ then (1 : ℂ) else -1)) *
            ((if xa t = ω₀ then (1 : ℂ)
              else Complex.exp (((2 * Real.pi * ((θ (xa t)).1 : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                Complex.I)) *
             (if xb t = ω₀ then (1 : ℂ)
              else Complex.exp (-(((2 * Real.pi * ((θ (xb t)).1 : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                Complex.I)))) := fun t ↦ by
          rw [show a t = (xa t, (a t).2) from rfl, show b t = (xb t, (b t).2) from rfl,
            phaseOracleVec_apply, phaseOracleVec_apply]
          simp only [hga t, hgb t, ite_true, star_mul, Complex.star_def, Complex.conj_ofReal, q, M]
          have hconj_e : ∀ ω : Ω,
              (starRingEnd ℂ) (if ω = ω₀ then (1 : ℂ)
                else -Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.I)) =
              if ω = ω₀ then 1
              else -Complex.exp (-(((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                Complex.I)) := fun ω ↦ by
            split_ifs
            · simp
            · rw [map_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
                mul_neg]
          rw [hconj_e (xb t)]
          by_cases h1 : xa t = ω₀ <;> by_cases h2 : xb t = ω₀ <;>
            simp only [h1, h2, ite_true, ite_false, one_mul, mul_one, mul_neg, neg_mul, neg_neg,
              Complex.ofReal_mul] <;> ring
        rw [Finset.prod_congr rfl fun t _ ↦ hfac t, Finset.prod_mul_distrib,
          Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          ← Complex.ofReal_prod]
        congr 1
        · congr 1
          have hsign : ∀ z : Fin K → Ω,
              ∏ t : Fin K, (if z t = ω₀ then (1 : ℂ) else -1) =
                (-1 : ℂ) ^ (∑ ω ∈ Finset.univ.erase ω₀, cnt z ω) := fun z ↦ by
            rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₀)]
            have h0 : ∏ t ∈ Finset.univ.filter (fun t ↦ z t = ω₀),
                (if z t = ω₀ then (1 : ℂ) else -1) = 1 :=
              Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
            rw [h0, one_mul, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl fun ω hω ↦ ?_
            have hne := Finset.ne_of_mem_erase hω
            calc ∏ t ∈ Finset.univ.filter (fun t ↦ z t = ω), (if z t = ω₀ then (1 : ℂ) else -1)
                = ∏ _t ∈ Finset.univ.filter (fun t ↦ z t = ω), (-1 : ℂ) :=
                  Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2, hne]
              _ = (-1 : ℂ) ^ cnt z ω := Finset.prod_const _
          rw [hsign xa, hsign xb, ← pow_add, ← Finset.sum_add_distrib]
        · have hexp_grp : ∀ (z : Fin K → Ω) (sgn : ℝ),
              ∏ t : Fin K, (if z t = ω₀ then (1 : ℂ)
                else Complex.exp (((sgn * (2 * Real.pi * ((θ (z t)).1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
                  Complex.I)) =
              ∏ ω : Ω, Complex.exp (((if ω = ω₀ then (0 : ℝ)
                else sgn * (cnt z ω : ℝ) * (2 * Real.pi * ((θ ω).1 : ℝ) / (M : ℝ))) : ℂ) *
                Complex.I) := fun z sgn ↦ by
            rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun ω _ ↦ ?_
            by_cases hω : ω = ω₀
            · subst hω
              simp only [ite_true, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
              exact Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
            · simp only [hω, ite_false]
              calc ∏ t ∈ Finset.univ.filter (fun t ↦ z t = ω),
                    (if z t = ω₀ then (1 : ℂ)
                     else Complex.exp (((sgn * (2 * Real.pi * ((θ (z t)).1 : ℝ) / (M : ℝ)) : ℝ) :
                       ℂ) * Complex.I))
                  = ∏ _t ∈ Finset.univ.filter (fun t ↦ z t = ω),
                      Complex.exp (((sgn * (2 * Real.pi * ((θ ω).1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
                        Complex.I) :=
                    Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2, hω]
                _ = Complex.exp (((sgn * (2 * Real.pi * ((θ ω).1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
                      Complex.I) ^ cnt z ω := Finset.prod_const _
                _ = _ := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          have hpos := hexp_grp xa 1
          have hneg := hexp_grp xb (-1)
          simp only [one_mul, neg_mul, Complex.ofReal_neg] at hpos hneg
          rw [hpos, hneg, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ω _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          by_cases hω : ω = ω₀
          · simp [hω]
          · simp only [hω, ite_false]; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (ω : Ω) (r : Fin M) ↦
        Complex.exp (((2 * Real.pi *
          ((if ω = ω₀ then (0 : ℤ) else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)) : ℝ) *
          (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I))]
      have hprod_fourier : ∏ ω : Ω, ∑ r : Fin M,
            Complex.exp (((2 * Real.pi *
              ((if ω = ω₀ then (0 : ℤ) else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)) : ℝ) *
              (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          if sameHist xa xb then ((M : ℂ) ^ Fintype.card Ω) else 0 := by
        have hstep : ∀ ω : Ω,
            ∑ r : Fin M, Complex.exp (((2 * Real.pi *
              ((if ω = ω₀ then (0 : ℤ) else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)) : ℝ) *
              (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
            if ω = ω₀ ∨ cnt xa ω = cnt xb ω then (M : ℂ) else 0 := fun ω ↦ by
          set d : ℤ := if ω = ω₀ then 0 else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)
          have hd_le : |d| ≤ (K : ℤ) := by
            dsimp [d]
            split_ifs
            · simp
            · have haK : cnt xa ω ≤ K := by
                have := Finset.card_le_univ (Finset.univ.filter fun t : Fin K ↦ xa t = ω)
                simpa using this
              have hbK : cnt xb ω ≤ K := by
                have := Finset.card_le_univ (Finset.univ.filter fun t : Fin K ↦ xb t = ω)
                simpa using this
              rw [abs_le]; omega
          have hcast : ∀ r : Fin M,
              Complex.exp (((2 * Real.pi *
                ((if ω = ω₀ then (0 : ℤ) else (cnt xa ω : ℤ) - (cnt xb ω : ℤ)) : ℝ) *
                (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((2 * Real.pi * (d : ℝ) * (r.1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                Complex.I) := fun r ↦ by
            dsimp [d, M]; split_ifs
            · rfl
            · push_cast; rfl
          simp_rw [hcast]
          rw [sum_roots_of_unity_fin K d hd_le]
          by_cases hω : ω = ω₀
          · simp [d, hω, M]
          · simp only [d, hω, false_or, ite_false, sub_eq_zero, Int.ofNat_inj, M]
        simp_rw [hstep]
        by_cases hsh : sameHist xa xb
        · simp only [hsh, ite_true]
          calc ∏ ω : Ω, (if ω = ω₀ ∨ cnt xa ω = cnt xb ω then (M : ℂ) else 0)
              = ∏ _ω : Ω, (M : ℂ) := Finset.prod_congr rfl fun ω _ ↦ by simp [hsh ω]
            _ = (M : ℂ) ^ Fintype.card Ω := by simp
        · simp only [hsh, ite_false]
          have hex : ∃ ω : Ω, ω ≠ ω₀ ∧ cnt xa ω ≠ cnt xb ω := by
            by_contra hall; push Not at hall
            apply hsh; intro ω
            by_cases hω : ω = ω₀
            · subst hω
              have hsum_a : ∑ ω' : Ω, cnt xa ω' = K := by
                have := Finset.card_eq_sum_card_fiberwise (f := xa) (s := Finset.univ)
                  (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
                simpa [cnt] using this.symm
              have hsum_b : ∑ ω' : Ω, cnt xb ω' = K := by
                have := Finset.card_eq_sum_card_fiberwise (f := xb) (s := Finset.univ)
                  (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
                simpa [cnt] using this.symm
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)] at hsum_a hsum_b
              have heq_rest : ∑ ω' ∈ Finset.univ.erase ω, cnt xa ω' =
                  ∑ ω' ∈ Finset.univ.erase ω, cnt xb ω' :=
                Finset.sum_congr rfl fun ω' hω' ↦ hall ω' (Finset.ne_of_mem_erase hω')
              omega
            · exact hall ω hω
          rcases hex with ⟨ω₁, hne1, hne2⟩
          exact Finset.prod_eq_zero (Finset.mem_univ ω₁) (by simp [hne1, hne2])
      rw [hprod_fourier]
      by_cases hsh : sameHist xa xb
      · simp only [hsh, ite_true]
        have h2 : ∑ ω ∈ Finset.univ.erase ω₀, (cnt xa ω + cnt xb ω) =
            2 * ∑ ω ∈ Finset.univ.erase ω₀, cnt xa ω := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by rw [hsh ω]; ring
        have hsign1 : (-1 : ℂ) ^ (∑ ω ∈ Finset.univ.erase ω₀, (cnt xa ω + cnt xb ω)) = 1 := by
          rw [h2, pow_mul]; norm_num
        have hroot_eq : ∏ t : Fin K, Real.sqrt (q (xa t)).toReal * Real.sqrt (q (xb t)).toReal =
            (iid q K xa).toReal := by
          rw [Finset.prod_mul_distrib, ← hprod_eq hsh (fun ω ↦ Real.sqrt (q ω).toReal),
            ← Finset.prod_mul_distrib, iid_apply, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun t _ ↦ Real.mul_self_sqrt ENNReal.toReal_nonneg
        rw [hsign1, mul_one, hroot_eq]
        have hMpow : ((((M : ℝ) ^ Fintype.card Ω)⁻¹ : ℝ) : ℂ) * (M : ℂ) ^ Fintype.card Ω = 1 := by
          push_cast
          exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
        linear_combination ((iid q K xa).toReal : ℂ) * hMpow
      · simp [hsh]
    have hRHS : ∑ x : Fin K → Ω, ((iid q K x).toReal : ℂ) * pureState (symState embedG x) a b =
        if sameHist xa xb then ((iid q K xa).toReal : ℂ) else 0 := by
      let clsA : Finset (Fin K → Ω) := Finset.univ.filter fun y ↦ sameHist y xa
      have hterm : ∀ x : Fin K → Ω,
          pureState (symState embedG x) a b =
            if sameHist xa x ∧ sameHist xb x then (((clsA.card : ℝ)⁻¹ : ℝ) : ℂ) else 0 := fun x ↦ by
        rw [pureState_apply]
        let clsX : Finset (Fin K → Ω) := Finset.univ.filter fun y ↦ sameHist y x
        have heval : ∀ (f : Fin K → Ω × G), (∀ t, (f t).2 = embedG (f t).1) →
            (symState embedG x).ofLp f =
              if sameHist (fun t ↦ (f t).1) x then ((1 / Real.sqrt (clsX.card : ℝ) : ℝ) : ℂ)
              else 0 := fun f hgf ↦ by
          have h1 := symState_ofLp_apply embedG x f
          dsimp only at h1
          rw [h1]
          have hcls_eq : (Finset.univ.filter fun y ↦ ∀ ω : Ω,
              (Finset.univ.filter fun t : Fin K ↦ y t = ω).card =
                (Finset.univ.filter fun t : Fin K ↦ x t = ω).card) = clsX := rfl
          rw [hcls_eq]
          by_cases hmem : sameHist (fun t ↦ (f t).1) x
          · have hcond : (∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ clsX :=
              ⟨hgf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
              ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
          · have hcond : ¬((∀ t, (f t).2 = embedG (f t).1) ∧ (fun t ↦ (f t).1) ∈ clsX) :=
              fun ⟨_, hm⟩ ↦ hmem (Finset.mem_filter.mp hm).2
            simp only [hcond, hmem, ite_false]
        rw [heval a hga, heval b hgb, show (fun t ↦ (a t).1) = xa from rfl,
          show (fun t ↦ (b t).1) = xb from rfl]
        by_cases h1 : sameHist xa x ∧ sameHist xb x
        · rcases h1 with ⟨ha1, hb1⟩
          simp only [ha1, hb1, and_self, ite_true, Complex.star_def, Complex.conj_ofReal]
          have hcls_eq : clsX = clsA := by
            ext y; simp only [clsX, clsA, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> intro hy ω
            · exact (hy ω).trans (ha1 ω).symm
            · exact (hy ω).trans (ha1 ω)
          rw [hcls_eq, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
            Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]
        · simp only [h1, ite_false]
          by_cases ha1 : sameHist xa x
          · have hb1 : ¬ sameHist xb x := fun hb ↦ h1 ⟨ha1, hb⟩
            simp [ha1, hb1]
          · simp [ha1]
      simp_rw [hterm]
      by_cases hsh : sameHist xa xb
      · simp only [hsh, ite_true]
        have hcard_pos : (0 : ℝ) < clsA.card :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr
            ⟨xa, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩)
        calc ∑ x : Fin K → Ω, ((iid q K x).toReal : ℂ) *
              (if sameHist xa x ∧ sameHist xb x then (((clsA.card : ℝ)⁻¹ : ℝ) : ℂ) else 0)
            = ∑ x ∈ clsA, ((iid q K xa).toReal : ℂ) * (((clsA.card : ℝ)⁻¹ : ℝ) : ℂ) := by
              simp_rw [mul_ite, mul_zero]
              rw [← Finset.sum_filter]
              have hflt : (Finset.univ.filter fun x : Fin K → Ω ↦
                  sameHist xa x ∧ sameHist xb x) = clsA := by
                ext x; simp only [clsA, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro ⟨ha1, _⟩ ω; exact (ha1 ω).symm
                · intro hx; exact ⟨fun ω ↦ (hx ω).symm, fun ω ↦ (hsh ω).symm.trans (hx ω).symm⟩
              rw [hflt]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hxxa : sameHist x xa := (Finset.mem_filter.mp hx).2
              have hiid : (iid q K x).toReal = (iid q K xa).toReal := by
                rw [iid_apply, iid_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
                exact hprod_eq hxxa (fun ω ↦ (q ω).toReal)
              rw [hiid]
          _ = ((iid q K xa).toReal : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : (clsA.card : ℂ) * (((clsA.card : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
                have hne : (clsA.card : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
                push_cast; exact mul_inv_cancel₀ hne
              linear_combination ((iid q K xa).toReal : ℂ) * hc
      · simp only [hsh, ite_false]
        exact Finset.sum_eq_zero fun x _ ↦ by
          have hno : ¬ (sameHist xa x ∧ sameHist xb x) := fun ⟨ha1, hb1⟩ ↦
            hsh fun ω ↦ (ha1 ω).trans (hb1 ω).symm
          simp [hno]
    exact hLHS.trans hRHS.symm
  · have hL0 : ∀ θ : Ω → Fin M,
        pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K) a b = 0 := fun θ ↦ by
      rw [pureState_apply, tensorPowVec_apply, tensorPowVec_apply]
      by_cases h1 : ∀ t, (a t).2 = embedG (xa t)
      · have h2 : ∃ t, (b t).2 ≠ embedG (xb t) := by
          by_contra hall; push Not at hall; exact hg ⟨h1, hall⟩
        rcases h2 with ⟨t₀, ht₀⟩
        have hz : ∏ t : Fin K, (phaseOracleVec ω₀ embedG p K θ).ofLp (b t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t₀) (by
            rw [show b t₀ = (xb t₀, (b t₀).2) from rfl, phaseOracleVec_apply]; simp [ht₀])
        rw [hz, star_zero, mul_zero]
      · push Not at h1; rcases h1 with ⟨t₀, ht₀⟩
        have hz : ∏ t : Fin K, (phaseOracleVec ω₀ embedG p K θ).ofLp (a t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t₀) (by
            rw [show a t₀ = (xa t₀, (a t₀).2) from rfl, phaseOracleVec_apply]; simp [ht₀])
        rw [hz, zero_mul]
    have hR0 : ∀ x : Fin K → Ω, pureState (symState embedG x) a b = 0 := fun x ↦ by
      rw [pureState_apply]
      have hoff : ∀ f : Fin K → Ω × G, (∃ t, (f t).2 ≠ embedG (f t).1) →
          (symState embedG x).ofLp f = 0 := fun f ⟨t₀, ht₀⟩ ↦ by
        simp only [symState, ofLp_smul, ofLp_sum]
        rw [Finset.sum_eq_zero, mul_zero]
        intro y _
        have hne : f ≠ fun t ↦ (y t, embedG (y t)) := fun h ↦
          ht₀ (by have ht := congrFun h t₀; simp [ht])
        simp [ket_apply, hne]
      by_cases h1 : ∀ t, (a t).2 = embedG (xa t)
      · have h2 : ∃ t, (b t).2 ≠ embedG (xb t) := by
          by_contra hall; push Not at hall; exact hg ⟨h1, hall⟩
        rw [hoff b h2, star_zero, mul_zero]
      · push Not at h1; rw [hoff a h1, zero_mul]
    simp_rw [hL0, hR0, mul_zero, Finset.sum_const_zero]

/-- Helper: real-linear functional commutes with finite weighted sums. -/
private theorem linear_sum_smul {ι α : Type*} (F : Matrix ι ι ℂ → ℝ)
    (hadd : ∀ A B, F (A + B) = F A + F B) (hsmul : ∀ (c : ℝ) A, F ((c : ℂ) • A) = c * F A)
    (s : Finset α) (c : α → ℝ) (A : α → Matrix ι ι ℂ) :
    F (∑ a ∈ s, (c a : ℂ) • A a) = ∑ a ∈ s, c a * F (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : F 0 = 0 := by
      have := hsmul 0 0; simpa using this
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hadd, hsmul, ih, Finset.sum_insert ha]

/-- **Sample-to-Query Lifting Theorem**: any `T`-query (`1 ≤ T`) quantum oracle circuit `C` on
`Ω × G` with acceptance set `acc` induces a `K`-sample (`K ≤ 362 T²`) classical randomized
distinguisher `f : (Fin K → Ω) → [0, 1]` on the shifted distribution `shiftedDist ω₀ p`, losing
at most `1 / 12` in acceptance probability against the phase-randomized Householder oracles
`householderPurifiedOracle ω₀ embedG p K θ`. -/
theorem sample_to_query_lifting {Ω G W : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] [Fintype W]
    (ω₀ : Ω) (embedG : Ω → G) (C : QuantumOracleCircuit (Ω × G) W) (hT : 1 ≤ C.queries)
    (acc : Finset ((Ω × G) × OracleMode × W)) :
    ∃ (K : ℕ) (f : (Fin K → Ω) → ℝ),
      K ≤ 362 * C.queries ^ 2 ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ p : PMF Ω,
        (∀ θ : Ω → Fin (K + 1),
          (2 / 3 : ℝ) ≤ C.acceptProb acc (householderPurifiedOracle ω₀ embedG p K θ)) →
        (7 / 12 : ℝ) ≤ ∑ x : Fin K → Ω, (iid (shiftedDist ω₀ p) K x).toReal * f x) ∧
      (∀ p : PMF Ω,
        (∀ θ : Ω → Fin (K + 1),
          C.acceptProb acc (householderPurifiedOracle ω₀ embedG p K θ) ≤ (1 / 3 : ℝ)) →
        ∑ x : Fin K → Ω, (iid (shiftedDist ω₀ p) K x).toReal * f x ≤ (5 / 12 : ℝ)) := by
  let L : ℕ := Nat.ceil (36 * Real.pi ^ 2 * (C.queries : ℝ)) + 1
  let K : ℕ := C.queries * L
  have hsim := exists_dme_circuit_sim C hT acc
  dsimp only at hsim
  rcases hsim with ⟨simAcc, hK_le, hadd, hsmul, hbounds, happrox⟩
  let f : (Fin K → Ω) → ℝ := fun x ↦ simAcc (pureState (symState embedG x))
  have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦
    hbounds _ (isDensityMatrix_pureState (symState_norm embedG x))
  have havg_eq : ∀ p : PMF Ω,
      ∑ x : Fin K → Ω, (iid (shiftedDist ω₀ p) K x).toReal * f x =
      ∑ θ : Ω → Fin (K + 1), (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ *
        simAcc (pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K)) := fun p ↦ by
    have hmat := avg_phaseOracle_eq_symMixture ω₀ embedG p K
    have h1 := congrArg simAcc hmat
    rw [linear_sum_smul simAcc hadd hsmul Finset.univ
        (fun _ ↦ (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹),
      linear_sum_smul simAcc hadd hsmul Finset.univ
        (fun x ↦ (iid (shiftedDist ω₀ p) K x).toReal)] at h1
    exact h1.symm
  have hcard_sum : ∑ _θ : Ω → Fin (K + 1), (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  refine ⟨K, f, hK_le, hf_bounds, fun p hyes ↦ ?_, fun p hno ↦ ?_⟩
  · rw [havg_eq p]
    calc (7 / 12 : ℝ) = ∑ _θ : Ω → Fin (K + 1),
            (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ * (7 / 12 : ℝ) := by
          rw [← Finset.sum_mul, hcard_sum, one_mul]
      _ ≤ ∑ θ : Ω → Fin (K + 1), (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ *
            simAcc (pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K)) := by
          refine Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := hyes θ
          have h2 := (abs_le.mp (happrox (phaseOracleVec ω₀ embedG p K θ)
            (phaseOracleVec_norm ω₀ embedG p K θ))).1
          dsimp only [K, L, householderPurifiedOracle] at h1 h2 ⊢
          linarith
  · rw [havg_eq p]
    calc ∑ θ : Ω → Fin (K + 1), (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ *
            simAcc (pureState (tensorPowVec (phaseOracleVec ω₀ embedG p K θ) K))
        ≤ ∑ _θ : Ω → Fin (K + 1), (((K + 1 : ℕ) : ℝ) ^ Fintype.card Ω)⁻¹ * (5 / 12 : ℝ) := by
          refine Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := hno θ
          have h2 := (abs_le.mp (happrox (phaseOracleVec ω₀ embedG p K θ)
            (phaseOracleVec_norm ω₀ embedG p K θ))).2
          dsimp only [K, L, householderPurifiedOracle] at h1 h2 ⊢
          linarith
      _ = 5 / 12 := by rw [← Finset.sum_mul, hcard_sum, one_mul]

/-! ### Classical TV Data-Processing Helper & `Ω(n^{1/4} / ε)` Uniformity Lower Bound -/

/-- Bounded-test expectation difference is bounded by the total variation distance `dist p q`. -/
theorem abs_sum_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ x : α, (p x).toReal * f x) - ∑ x : α, (q x).toReal * f x| ≤ dist p q := by
  have hzero : ∑ x : α, ((p x).toReal - (q x).toReal) * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal p,
      Cslib.Probability.PMF.sum_toReal q, sub_self, zero_mul]
  have heq : (∑ x : α, (p x).toReal * f x) - ∑ x : α, (q x).toReal * f x =
      ∑ x : α, ((p x).toReal - (q x).toReal) * (f x - 1 / 2) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ x : α, ((p x).toReal * f x - (q x).toReal * f x)
        = (∑ x : α, ((p x).toReal - (q x).toReal) * (f x - 1 / 2)) +
            ∑ x : α, ((p x).toReal - (q x).toReal) * (1 / 2 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := by rw [hzero, add_zero]
  rw [heq]
  have hdist : dist p q = (1 / 2 : ℝ) * ∑ x : α, |(p x).toReal - (q x).toReal| := by
    rw [Cslib.Probability.PMF.dist_eq]; ring
  rw [hdist, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩)
    (abs_nonneg _)

/-- Coordinate-wise i.i.d. Markov kernel lifting: applying a kernel `K : α → PMF β` independently
to each of `k` coordinates turns `iid p k` into `iid (p.bind K) k`. -/
theorem iid_bind_eq {α β : Type*} [Finite α] [Finite β] (p : PMF α) (K : α → PMF β) (k : ℕ) :
    iid (p.bind K) k = (iid p k).bind (fun x ↦ Cslib.Probability.PMF.piFin fun t ↦ K (x t)) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  ext y
  rw [iid_apply, PMF.bind_apply, tsum_fintype]
  have h1 : ∀ t : Fin k, (p.bind K) (y t) = ∑ a : α, p a * K a (y t) := fun t ↦ by
    rw [PMF.bind_apply, tsum_fintype]
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [iid_apply, Cslib.Probability.PMF.piFin_apply, ← Finset.prod_mul_distrib]

/-- **Purified Quantum Uniformity Testing `Ω(n^{1/4} / ε)` Lower Bound**:
for any `n ≥ 4`, `ε ∈ (0, 1 / 2]`, arbitrary finite garbage register `G`, and any purified quantum
uniformity tester `(C, acc)` over `Fin n`, `C` makes at least `(1 / 85) * n^(1/4) / ε` queries. -/
theorem uniformity_testing_quarter_lower_bound {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (init : Fin n × G) (C : QuantumOracleCircuit (Fin n × G) W)
    (acc : Finset ((Fin n × G) × OracleMode × W))
    (htest : IsPurifiedUniformityTester ε init C acc) :
    (1 / 85 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / ε ≤ (C.queries : ℝ) := by
  classical
  have hT : 1 ≤ C.queries := by
    by_contra h0
    have hq0 : C.queries = 0 := by omega
    obtain ⟨U₁, hU₁⟩ := exists_purifiedOracle (uniformOfFintype (Fin n)) init
    let p₁ : PMF (Fin n) := PMF.pure init.1
    obtain ⟨U₂, hU₂⟩ := exists_purifiedOracle p₁ init
    have hfar : ∑ j : Fin n, |(p₁ j).toReal - (uniformOfFintype (Fin n) j).toReal| ≥ ε := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h0j : |(p₁ init.1).toReal - (uniformOfFintype (Fin n) init.1).toReal| =
          1 - 1 / (n : ℝ) := by
        simp only [p₁, PMF.pure_apply_self, ENNReal.toReal_one, uniformOfFintype_apply,
          Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        rw [abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀
          (by exact_mod_cast (by omega : 1 ≤ n))))]
      have hle : 1 - 1 / (n : ℝ) ≤
          ∑ j : Fin n, |(p₁ j).toReal - (uniformOfFintype (Fin n) j).toReal| := by
        rw [← h0j]
        exact Finset.single_le_sum (f := fun j : Fin n ↦
            |(p₁ j).toReal - (uniformOfFintype (Fin n) j).toReal|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ init.1)
      have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h14 : 1 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    have hyes := (isPurifiedUniformityTester_iff.mp htest).1 U₁ hU₁
    have hno := (isPurifiedUniformityTester_iff.mp htest).2 p₁ U₂ hU₂ hfar
    have hsame : C.acceptProb acc U₁ = C.acceptProb acc U₂ := by
      have hrun : C.run U₁ = C.run U₂ := by
        rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq,
          C.runPrefix_congr U₁ hq0 le_rfl (by omega),
          C.runPrefix_congr U₂ hq0 le_rfl (by omega),
          QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
      simp [QuantumOracleCircuit.acceptProb_eq_sum, hrun]
    linarith
  obtain ⟨K, f, hK_le, hf_bounds, hyes_f, hno_f⟩ :=
    sample_to_query_lifting init.1 (fun _ ↦ init.2) C hT acc
  let m' : ℕ := (n - 1) / 2
  have hm'_pos : 1 ≤ m' := by dsimp [m']; omega
  have : NeZero m' := ⟨by omega⟩
  have h2m'_le : 2 * m' ≤ n - 1 := by dsimp [m']; omega
  have h2m'_ge : n ≤ 4 * m' := by dsimp [m']; omega
  let rot (k : ℕ) (hk : k < n) : Fin n :=
    ⟨(init.1.1 + 1 + k) % n, Nat.mod_lt _ (by omega)⟩
  let emb : Fin m' × Bool → Fin n := fun ⟨r, b⟩ ↦
    rot (2 * r.1 + if b then 1 else 0) (by split_ifs <;> omega)
  have hemb_inj : Function.Injective emb := by
    intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    have hval := congrArg Fin.val h
    dsimp [emb, rot] at hval
    set k₁ := 2 * r₁.1 + if b₁ then 1 else 0
    set k₂ := 2 * r₂.1 + if b₂ then 1 else 0
    have hk1 : k₁ < n - 1 := by dsimp [k₁]; split_ifs <;> omega
    have hk2 : k₂ < n - 1 := by dsimp [k₂]; split_ifs <;> omega
    have hkeq : k₁ = k₂ := by
      have hmod := Nat.ModEq.add_left_cancel' (init.1.1 + 1) hval
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
    have hr : r₁ = r₂ := Fin.ext (by dsimp [k₁, k₂] at hkeq; split_ifs at hkeq <;> omega)
    have hb : b₁ = b₂ := by
      subst hr; dsimp [k₁, k₂] at hkeq; cases b₁ <;> cases b₂ <;> simp_all
    exact Prod.ext hr hb
  have hemb_ne : ∀ y : Fin m' × Bool, emb y ≠ init.1 := by
    intro ⟨r, b⟩ h
    have hval := congrArg Fin.val h
    dsimp [emb, rot] at hval
    set k := 2 * r.1 + if b then 1 else 0
    have hk : 1 + k < n := by dsimp [k]; split_ifs <;> omega
    have hmod : (init.1.1 + (1 + k)) % n = (init.1.1 + 0) % n := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt init.1.2, ← Nat.add_assoc]; exact hval
    have h0 := Nat.ModEq.add_left_cancel' init.1.1 hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.zero_mod] at h0
    omega
  let ε' : ℝ := 2 * ε
  have hε'_abs : |ε'| ≤ 1 := by
    dsimp [ε']; rw [abs_of_pos (by positivity)]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let pS : ℝ := (2 * m' : ℝ) / (n : ℝ)
  have hpS_nn : 0 ≤ pS := by dsimp [pS]; positivity
  have hpS_lt1 : pS < 1 := by
    dsimp [pS]; rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 2 * m' < n)
  let bgSet : Finset (Fin n) := Finset.univ \ (Finset.univ.image emb)
  have hbg_card : bgSet.card = n - 2 * m' := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  have hbg_ne : bgSet.Nonempty := by
    refine ⟨init.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h; rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact hemb_ne y hy
  let bgPMF : PMF (Fin n) :=
    PMF.ofFintype (fun j ↦ if j ∈ bgSet then ENNReal.ofReal (1 / (bgSet.card : ℝ)) else 0) (by
      rw [← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun j : Fin n ↦ j ∈ bgSet) = bgSet := by ext j; simp
      rw [hflt, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div_cancel
          (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hbg_ne).ne'), ENNReal.ofReal_one])
  let liftToFinN (y : Fin m' × Bool) : PMF (Fin n) :=
    PMF.ofFintype (fun j ↦ ENNReal.ofReal
      (pS * (if j = emb y then 1 else 0) + (1 - pS) * (bgPMF j).toReal)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
        have : 0 ≤ 1 - pS := by linarith
        split_ifs <;> positivity)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal bgPMF,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
      norm_num)
  have hlift_uniform : (uniformOfFintype (Fin m' × Bool)).bind liftToFinN =
      uniformOfFintype (Fin n) := by
    ext j
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have hL : ((uniformOfFintype (Fin m' × Bool)).bind liftToFinN j).toReal =
        ∑ y : Fin m' × Bool, (uniformOfFintype (Fin m' × Bool) y).toReal *
          (liftToFinN y j).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
    have hbg_j : (bgPMF j).toReal = if j ∈ bgSet then 1 / ((n - 2 * m' : ℕ) : ℝ) else 0 := by
      dsimp [bgPMF]; rw [hbg_card]
      split_ifs <;> simp
    have hR : (uniformOfFintype (Fin n) j).toReal = 1 / (n : ℝ) := by
      simp [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    rw [hL, hR]
    have hterm : ∀ y : Fin m' × Bool,
        (uniformOfFintype (Fin m' × Bool) y).toReal * (liftToFinN y j).toReal =
        (1 / (2 * (m' : ℝ))) * (pS * (if j = emb y then 1 else 0) + (1 - pS) * (bgPMF j).toReal) :=
      fun y ↦ by
        have h1 : (uniformOfFintype (Fin m' × Bool) y).toReal = 1 / (2 * (m' : ℝ)) := by
          simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
          push_cast; ring
        have h2 : (liftToFinN y j).toReal =
            pS * (if j = emb y then 1 else 0) + (1 - pS) * (bgPMF j).toReal := by
          dsimp [liftToFinN]; rw [ENNReal.toReal_ofReal]
          have h1p : 0 ≤ 1 - pS := by linarith
          exact add_nonneg (mul_nonneg hpS_nn (by split_ifs <;> norm_num))
            (mul_nonneg h1p ENNReal.toReal_nonneg)
        rw [h1, h2]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have h1pS : 1 - pS = ((n - 2 * m' : ℕ) : ℝ) / (n : ℝ) := by
      dsimp [pS]; rw [Nat.cast_sub (by omega : 2 * m' ≤ n), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
    have hden_bg : ((n - 2 * m' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2m_ne : (2 * (m' : ℝ)) ≠ 0 := by positivity
    by_cases hj : j ∈ Finset.univ.image emb
    · rcases Finset.mem_image.mp hj with ⟨y₀, _, rfl⟩
      have hnotbg : emb y₀ ∉ bgSet := by simp [bgSet, hj]
      rw [hbg_j]; simp only [hnotbg, ite_false, mul_zero, add_zero]
      have hsum1 : ∑ y : Fin m' × Bool, (if emb y₀ = emb y then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hy; simp [show emb y₀ ≠ emb y from fun h ↦ hy (hemb_inj h).symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1, mul_one]; dsimp [pS]; field_simp [h2m_ne, hn_pos.ne']
    · have hinbg : j ∈ bgSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      have hsum0 : ∑ y : Fin m' × Bool, (if j = emb y then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hne : j ≠ emb y := fun h ↦ hj (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, h.symm⟩)
          simp [hne]
      rw [hsum0, mul_zero, zero_add, hbg_j]; simp only [hinbg, ite_true]
      rw [h1pS]; push_cast; field_simp [h2m_ne, hn_pos.ne', hden_bg]
  let c_sh : ℝ := 1 / (2 * (1 + Real.sqrt (1 / (n : ℝ))))
  have hc_pos : 0 < c_sh := by dsimp [c_sh]; positivity
  have hc_le1 : c_sh ≤ 1 := by
    dsimp [c_sh]; rw [div_le_one (by positivity)]; linarith [Real.sqrt_nonneg (1 / (n : ℝ))]
  let shiftKernel (j : Fin n) : PMF (Fin n) :=
    PMF.ofFintype (fun ω ↦ ENNReal.ofReal
      (c_sh * (if ω = j then 1 else 0) + (1 - c_sh) * (if ω = init.1 then 1 else 0))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ by
        have h1c : 0 ≤ 1 - c_sh := by linarith
        exact add_nonneg (mul_nonneg hc_pos.le (by split_ifs <;> norm_num))
          (mul_nonneg h1c (by split_ifs <;> norm_num)))]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, mul_one]
      norm_num)
  have hshift_eq : ∀ p : PMF (Fin n), (p init.1).toReal = 1 / (n : ℝ) →
      p.bind shiftKernel = shiftedDist init.1 p := by
    intro p hp0
    ext ω
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have hL : (p.bind shiftKernel ω).toReal =
        ∑ j : Fin n, (p j).toReal * (shiftKernel j ω).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun j _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_mul
    have hkern : ∀ j : Fin n, (shiftKernel j ω).toReal =
        c_sh * (if ω = j then 1 else 0) + (1 - c_sh) * (if ω = init.1 then 1 else 0) := fun j ↦ by
      dsimp [shiftKernel]; rw [ENNReal.toReal_ofReal]
      have h1c : 0 ≤ 1 - c_sh := by linarith
      exact add_nonneg (mul_nonneg hc_pos.le (by split_ifs <;> norm_num))
        (mul_nonneg h1c (by split_ifs <;> norm_num))
    rw [hL, shiftedDist_apply_toReal, hp0]
    simp_rw [hkern, mul_add, Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin n, (p j).toReal * (c_sh * if ω = j then 1 else 0) =
        c_sh * (p ω).toReal := by
      rw [Finset.sum_eq_single ω]
      · simp [mul_comm]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ j : Fin n, (p j).toReal * ((1 - c_sh) * if ω = init.1 then 1 else 0) =
        (1 - c_sh) * if ω = init.1 then 1 else 0 := by
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal p, one_mul]
    rw [hsum1, hsum2]
    by_cases hω : ω = init.1
    · subst hω
      simp only [ite_true, mul_one, hp0]
      have hsq : Real.sqrt (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := Real.sq_sqrt (by positivity)
      have hnsq : (n : ℝ) * Real.sqrt (1 / (n : ℝ)) ^ 2 = 1 := by
        rw [hsq]; field_simp [hn_pos.ne']
      have hden : 1 + Real.sqrt (1 / (n : ℝ)) ≠ 0 := by positivity
      dsimp [c_sh]
      field_simp [hden, hn_pos.ne']
      linarith
    · simp only [hω, ite_false, mul_zero, add_zero]
      dsimp [c_sh]; ring
  let pPan (σ : Fin m' → Bool) : PMF (Fin n) := (paninski hε'_abs σ).bind liftToFinN
  have hpPan_apply : ∀ (σ : Fin m' → Bool) (j : Fin n),
      (pPan σ j).toReal =
        if h : ∃ y : Fin m' × Bool, emb y = j then
          pS * paninskiWeight ε' σ (Classical.choose h)
        else 1 / (n : ℝ) := by
    intro σ j
    have hL : (pPan σ j).toReal =
        ∑ y : Fin m' × Bool, (paninski hε'_abs σ y).toReal * (liftToFinN y j).toReal := by
      rw [show pPan σ j = ((paninski hε'_abs σ).bind liftToFinN) j from rfl,
        PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
    have hbg_j : (bgPMF j).toReal = if j ∈ bgSet then 1 / ((n - 2 * m' : ℕ) : ℝ) else 0 := by
      dsimp [bgPMF]; rw [hbg_card]
      split_ifs <;> simp
    have hlift_j : ∀ y : Fin m' × Bool, (liftToFinN y j).toReal =
        pS * (if j = emb y then 1 else 0) + (1 - pS) * (bgPMF j).toReal := fun y ↦ by
      dsimp [liftToFinN]; rw [ENNReal.toReal_ofReal]
      have h1p : 0 ≤ 1 - pS := by linarith
      exact add_nonneg (mul_nonneg hpS_nn (by split_ifs <;> norm_num))
        (mul_nonneg h1p ENNReal.toReal_nonneg)
    rw [hL]
    simp_rw [hlift_j, paninski_apply_toReal, mul_add, Finset.sum_add_distrib]
    have hbg_sum : ∑ y : Fin m' × Bool, paninskiWeight ε' σ y * ((1 - pS) * (bgPMF j).toReal) =
        (1 - pS) * (bgPMF j).toReal := by
      rw [← Finset.sum_mul, sum_paninskiWeight, one_mul]
    rw [hbg_sum]
    by_cases hex : ∃ y : Fin m' × Bool, emb y = j
    · simp only [hex, dite_true]
      set y₀ := Classical.choose hex
      have hy₀ : emb y₀ = j := Classical.choose_spec hex
      have hnotbg : j ∉ bgSet := by
        simp only [bgSet, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image]
        exact ⟨y₀, hy₀⟩
      rw [hbg_j]; simp only [hnotbg, ite_false, mul_zero, add_zero]
      rw [Finset.sum_eq_single y₀]
      · simp [hy₀, mul_comm]
      · intro y _ hy
        have hne : j ≠ emb y := fun h ↦ hy (hemb_inj (h.symm.trans hy₀.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hex, dite_false]
      have hsum0 : ∑ y : Fin m' × Bool,
          paninskiWeight ε' σ y * (pS * if j = emb y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hne : j ≠ emb y := fun h ↦ hex ⟨y, h.symm⟩
          simp [hne]
      have hinbg : j ∈ bgSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact hex ⟨y, hy⟩⟩
      rw [hsum0, zero_add, hbg_j]; simp only [hinbg, ite_true]
      have h1pS : 1 - pS = ((n - 2 * m' : ℕ) : ℝ) / (n : ℝ) := by
        dsimp [pS]; rw [Nat.cast_sub (by omega : 2 * m' ≤ n), Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hn_pos.ne']
      have hden_bg : ((n - 2 * m' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1pS]; field_simp [hn_pos.ne', hden_bg]
  have hpPan_init : ∀ σ : Fin m' → Bool, (pPan σ init.1).toReal = 1 / (n : ℝ) := fun σ ↦ by
    have hno : ¬ ∃ y : Fin m' × Bool, emb y = init.1 := fun ⟨y, hy⟩ ↦ hemb_ne y hy
    rw [hpPan_apply]; simp only [hno, dite_false]
  have hpPan_far : ∀ σ : Fin m' → Bool,
      ∑ j : Fin n, |(pPan σ j).toReal - (uniformOfFintype (Fin n) j).toReal| ≥ ε := fun σ ↦ by
    have hunif_j : ∀ j : Fin n, (uniformOfFintype (Fin n) j).toReal = 1 / (n : ℝ) := fun _ ↦ by
      simp [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    have hge : ∑ j ∈ Finset.univ.image emb,
          |(pPan σ j).toReal - (uniformOfFintype (Fin n) j).toReal| ≤
        ∑ j : Fin n, |(pPan σ j).toReal - (uniformOfFintype (Fin n) j).toReal| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hemb_inj h)] at hge
    have hval : ∑ y : Fin m' × Bool,
          |(pPan σ (emb y)).toReal - (uniformOfFintype (Fin n) (emb y)).toReal| = pS * ε' := by
      have hterm : ∀ y : Fin m' × Bool,
          |(pPan σ (emb y)).toReal - (uniformOfFintype (Fin n) (emb y)).toReal| =
          pS * |paninskiWeight ε' σ y - (uniformOfFintype (Fin m' × Bool) y).toReal| := fun y ↦ by
        have hex : ∃ y' : Fin m' × Bool, emb y' = emb y := ⟨y, rfl⟩
        rw [hpPan_apply, hunif_j]; simp only [hex, dite_true]
        have hch : Classical.choose hex = y := hemb_inj (Classical.choose_spec hex)
        rw [hch]
        have hu_y : pS * (uniformOfFintype (Fin m' × Bool) y).toReal = 1 / (n : ℝ) := by
          simp only [pS, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          have hm'_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hm'_ne, hn_pos.ne']
        rw [← hu_y, ← mul_sub, abs_mul, abs_of_nonneg hpS_nn]
      simp_rw [hterm, ← Finset.mul_sum]
      have hdist := dist_paninski_uniform hε'_abs σ
      rw [Cslib.Probability.PMF.dist_eq] at hdist
      simp_rw [paninski_apply_toReal] at hdist
      have hsum : ∑ y : Fin m' × Bool,
          |paninskiWeight ε' σ y - (uniformOfFintype (Fin m' × Bool) y).toReal| = |ε'| := by
        linarith
      rw [hsum, abs_of_pos (by dsimp [ε']; positivity)]
    have hpS_half : 1 / 2 ≤ pS := by
      dsimp [pS]; rw [div_le_div_iff₀ (by norm_num) hn_pos]
      have : (n : ℝ) ≤ 4 * (m' : ℝ) := by exact_mod_cast h2m'_ge
      linarith
    have hmul : ε ≤ pS * ε' := by dsimp [ε']; nlinarith
    linarith
  let K1 (y : Fin m' × Bool) : PMF (Fin n) := (liftToFinN y).bind shiftKernel
  let Kvec (x : Fin K → Fin m' × Bool) : PMF (Fin K → Fin n) :=
    Cslib.Probability.PMF.piFin fun t ↦ K1 (x t)
  have hK_unif : (iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec =
      iid (shiftedDist init.1 (uniformOfFintype (Fin n))) K := by
    rw [← iid_bind_eq]
    congr 1
    rw [← PMF.bind_bind, hlift_uniform, hshift_eq]
    simp [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
  have hK_pan : ∀ σ : Fin m' → Bool,
      (iid (paninski hε'_abs σ) K).bind Kvec = iid (shiftedDist init.1 (pPan σ)) K := fun σ ↦ by
    rw [← iid_bind_eq]
    congr 1
    rw [← PMF.bind_bind, hshift_eq (pPan σ) (hpPan_init σ)]
  have hyes_exp : (7 / 12 : ℝ) ≤
      ∑ x : Fin K → Fin n,
        (((iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec) x).toReal * f x := by
    rw [hK_unif]
    exact hyes_f (uniformOfFintype (Fin n)) fun θ ↦
      (isPurifiedUniformityTester_iff.mp htest).1 _
        (isPurifiedOracle_householderPurifiedOracle init.1 (fun _ ↦ init.2) _ K θ)
  have hno_exp :
      ∑ x : Fin K → Fin n, (((paninskiMixture m' hε'_abs K).bind Kvec) x).toReal * f x ≤
        (5 / 12 : ℝ) := by
    have hmix_bind : ∀ x : Fin K → Fin n,
        (((paninskiMixture m' hε'_abs K).bind Kvec) x).toReal =
        ∑ σ : Fin m' → Bool, ((2 : ℝ) ^ m')⁻¹ *
          (iid (shiftedDist init.1 (pPan σ)) K x).toReal := fun x ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul, paninskiMixture_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← hK_pan σ, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ENNReal.toReal_mul, iid_apply, ENNReal.toReal_prod]
      simp_rw [paninski_apply_toReal]
      ring
    simp_rw [hmix_bind, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ σ : Fin m' → Bool, ∑ x : Fin K → Fin n,
          ((2 : ℝ) ^ m')⁻¹ * (iid (shiftedDist init.1 (pPan σ)) K x).toReal * f x
        = ∑ σ : Fin m' → Bool, ((2 : ℝ) ^ m')⁻¹ *
            ∑ x : Fin K → Fin n, (iid (shiftedDist init.1 (pPan σ)) K x).toReal * f x := by
          refine Finset.sum_congr rfl fun σ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ _σ : Fin m' → Bool, ((2 : ℝ) ^ m')⁻¹ * (5 / 12 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hno_f (pPan σ) fun θ ↦
            (isPurifiedUniformityTester_iff.mp htest).2 (pPan σ) _
              (isPurifiedOracle_householderPurifiedOracle init.1 (fun _ ↦ init.2) _ K θ)
              (hpPan_far σ)
      _ = 5 / 12 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  have hdist_ge : (1 / 6 : ℝ) ≤ dist (iid (uniformOfFintype (Fin m' × Bool)) K)
      (paninskiMixture m' hε'_abs K) := by
    have h1 : (1 / 6 : ℝ) ≤
        |(∑ x, (((iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec) x).toReal * f x) -
          ∑ x, (((paninskiMixture m' hε'_abs K).bind Kvec) x).toReal * f x| :=
      le_trans (by linarith) (le_abs_self _)
    exact h1.trans ((abs_sum_sub_le_dist _ _ f hf_bounds).trans (dist_bind_le _ _ Kvec))
  have hpan := dist_paninskiMixture_sq_le (m := m') hε'_abs K
  have hsq_ge : 4 * (1 / 6 : ℝ) ^ 2 ≤
      4 * dist (iid (uniformOfFintype (Fin m' × Bool)) K) (paninskiMixture m' hε'_abs K) ^ 2 := by
    gcongr
  have hexp_ge : (10 / 9 : ℝ) ≤ Real.exp ((K : ℝ) ^ 2 * ε' ^ 4 / (2 * (m' : ℝ))) := by linarith
  have hlog_le : Real.log (10 / 9 : ℝ) ≤ (K : ℝ) ^ 2 * ε' ^ 4 / (2 * (m' : ℝ)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]; exact hexp_ge
  have hlog_ge : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    linarith
  have hm'_posR : (0 : ℝ) < m' := Nat.cast_pos.mpr (by omega)
  have hmul : (2 * (m' : ℝ)) / 10 ≤ (K : ℝ) ^ 2 * ε' ^ 4 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * (m' : ℝ) by positivity)).mp (hlog_ge.trans hlog_le)
    linarith
  have hn_le_4m : (n : ℝ) ≤ 4 * (m' : ℝ) := by exact_mod_cast h2m'_ge
  have hK_leR : (K : ℝ) ≤ 362 * (C.queries : ℝ) ^ 2 := by exact_mod_cast hK_le
  have hKsq : (K : ℝ) ^ 2 ≤ (362 * (C.queries : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hK_leR 2
  have hn_le_pow4 : (n : ℝ) ≤ (85 * (C.queries : ℝ) * ε) ^ 4 := by
    have hstep1 : (n : ℝ) / 20 ≤ (362 * (C.queries : ℝ) ^ 2) ^ 2 * (2 * ε) ^ 4 := by
      have h1 : (n : ℝ) / 20 ≤ (2 * (m' : ℝ)) / 10 := by linarith
      have h2 : (K : ℝ) ^ 2 * ε' ^ 4 ≤ (362 * (C.queries : ℝ) ^ 2) ^ 2 * (2 * ε) ^ 4 := by
        dsimp [ε']; gcongr
      linarith
    have hcoeff : 20 * ((362 * (C.queries : ℝ) ^ 2) ^ 2 * (2 * ε) ^ 4) ≤
        (85 * (C.queries : ℝ) * ε) ^ 4 := by
      have hnn : 0 ≤ (C.queries : ℝ) ^ 4 * ε ^ 4 := by positivity
      have heq1 : 20 * ((362 * (C.queries : ℝ) ^ 2) ^ 2 * (2 * ε) ^ 4) =
          41934080 * ((C.queries : ℝ) ^ 4 * ε ^ 4) := by ring
      have heq2 : (85 * (C.queries : ℝ) * ε) ^ 4 =
          52200625 * ((C.queries : ℝ) ^ 4 * ε ^ 4) := by ring
      rw [heq1, heq2]; linarith
    linarith
  have hrpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 85 * (C.queries : ℝ) * ε := by
    have h1 := Real.rpow_le_rpow hn_pos.le hn_le_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  rw [div_le_iff₀ hε0]
  linarith

end Papers.arxiv_2608_00741

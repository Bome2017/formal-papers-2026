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

public import Papers.arxiv_2608_00741.AmplitudeAmplification

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Quantum Fourier Transform, Dirichlet Kernel, and Median Boosting

This module provides the Fourier-analytic and statistical-boosting infrastructure shared by
Quantum Amplitude Estimation (`AmplitudeEstimation.lean`, Lemma 2.4) and Quantum Mean Estimation
(`MeanEstimation.lean`, Lemma 2.5) for Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar
Means"* (`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- Inverse Quantum Fourier Transform (`invQFT`) and exact Dirichlet-kernel phase-estimation bounds
  (`qpe_kernel_good_sum_ge_two_thirds`).
- General median-boosting combinator (`median_boost_circuit`) using
  `QuantumOracleCircuit.exists_replicate` and `Cslib.Probability.PMF.iid_card_ge_le`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Inverse Quantum Fourier Transform and Dirichlet Kernel Bounds -/

/-- Norm identity `‖exp (x * I) - 1‖ = 2 * |sin (x / 2)|`. -/
theorem norm_exp_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I - 1).re =
        Real.cos x - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have him : (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I - 1).im =
        Real.sin x := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
      have hx : x = 2 * (x / 2) := by ring
      conv_lhs => rw [hx, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsc := Real.sin_sq_add_cos_sq x
    rw [mul_pow, sq_abs]
    nlinarith [sq (Real.sin x), sq (Real.cos x), sq (Real.sin (x / 2))]
  nlinarith [norm_nonneg (Complex.exp ((x : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (x / 2))]

/-- Geometric exponential sum norm identity:
`|sin (α / 2)| * ‖∑ j : Fin M, exp (j * α * I)‖ = |sin (M * α / 2)|`. -/
theorem abs_sin_mul_norm_geom_exp (M : ℕ) (α : ℝ) :
    |Real.sin (α / 2)| * ‖∑ j : Fin M, Complex.exp (((j : ℕ) : ℂ) * (α : ℂ) * Complex.I)‖ =
      |Real.sin ((M : ℝ) * α / 2)| := by
  set z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ, Complex.exp ((j : ℂ) * (α : ℂ) * Complex.I) = z ^ j := fun j ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum : ∑ j : Fin M, Complex.exp (((j : ℕ) : ℂ) * (α : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range M, z ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Complex.exp ((j : ℂ) * (α : ℂ) * Complex.I)) M]
    exact Finset.sum_congr rfl fun j _ ↦ hpow j
  rw [hsum]
  have hmul := geom_sum_mul z M
  have hnorm : ‖∑ j ∈ Finset.range M, z ^ j‖ * ‖z - 1‖ = ‖z ^ M - 1‖ := by
    rw [← norm_mul, hmul]
  have hzM : z ^ M = Complex.exp ((((M : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
  rw [hzM, norm_exp_mul_I_sub_one, norm_exp_mul_I_sub_one] at hnorm
  linarith

/-- Discrete orthogonality of `M`-th roots of unity. -/
theorem sum_fourier_orth {M : ℕ} [NeZero M] (j k : Fin M) :
    ∑ y : Fin M,
      Complex.exp (((2 * Real.pi * ((j : ℝ) - k) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
      if j = k then (M : ℂ) else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ite_false]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    set α : ℝ := 2 * Real.pi * ((j : ℝ) - k) / (M : ℝ)
    have hrewrite : ∀ y : Fin M,
        Complex.exp (((2 * Real.pi * ((j : ℝ) - k) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((y : ℕ) : ℂ) * (α : ℂ) * Complex.I) := fun y ↦ by
      congr 1; simp only [α]; push_cast; ring
    simp_rw [hrewrite]
    have hgeom := abs_sin_mul_norm_geom_exp M α
    have hRHS : Real.sin ((M : ℝ) * α / 2) = 0 := by
      have harg : (M : ℝ) * α / 2 = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi := by
        simp only [α]; push_cast; field_simp
      rw [harg]; exact Real.sin_int_mul_pi _
    have hsin_ne : Real.sin (α / 2) ≠ 0 := by
      have harg : α / 2 = Real.pi * ((j : ℝ) - k) / (M : ℝ) := by simp only [α]; ring
      rw [harg]
      by_cases hlt : (k : ℕ) < j
      · have hpos : 0 < Real.pi * ((j : ℝ) - k) / (M : ℝ) := by
          have : (0 : ℝ) < (j : ℝ) - k := by
            have : (k : ℝ) < j := Nat.cast_lt.mpr hlt; linarith
          positivity
        have hltpi : Real.pi * ((j : ℝ) - k) / (M : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hMpos]
          have hjM : (j : ℝ) < M := Nat.cast_lt.mpr j.2
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hltpi).ne'
      · have hgt : (j : ℕ) < k := by
          have : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
          omega
        have hpos : 0 < Real.pi * ((k : ℝ) - j) / (M : ℝ) := by
          have : (0 : ℝ) < (k : ℝ) - j := by
            have : (j : ℝ) < k := Nat.cast_lt.mpr hgt; linarith
          positivity
        have hltpi : Real.pi * ((k : ℝ) - j) / (M : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hMpos]
          have hkM : (k : ℝ) < M := Nat.cast_lt.mpr k.2
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          nlinarith [Real.pi_pos]
        have hneg : Real.pi * ((j : ℝ) - k) / (M : ℝ) = -(Real.pi * ((k : ℝ) - j) / (M : ℝ)) := by
          ring
        rw [hneg, Real.sin_neg]
        exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos hltpi).ne'
    rw [hRHS, abs_zero] at hgeom
    have hnorm0 : ‖∑ y : Fin M, Complex.exp (((y : ℕ) : ℂ) * (α : ℂ) * Complex.I)‖ = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (abs_ne_zero.mpr hsin_ne)
    exact norm_eq_zero.mp hnorm0

/-- Inverse Quantum Fourier Transform unitary `F_M†` on `EuclideanSpace ℂ (Fin M)`. -/
noncomputable def invQFT (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let c : ℂ := ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)
  let ω (a b : Fin M) : ℂ :=
    Complex.exp (((2 * Real.pi * (a : ℝ) * (b : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
  let ω' (a b : Fin M) : ℂ :=
    Complex.exp (-(((2 * Real.pi * (a : ℝ) * (b : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I))
  let fwd (φ : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 fun y ↦ c * ∑ j : Fin M, ω' j y * φ.ofLp j
  let bwd (ψ : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 fun j ↦ c * ∑ y : Fin M, ω j y * ψ.ofLp y
  have hc2 : c * c = (1 / (M : ℂ)) := by
    simp only [c, ← Complex.ofReal_mul]
    have : (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) = 1 / (M : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
    rw [this]; push_cast; rfl
  have hω_mul : ∀ a b y : Fin M,
      ω a y * ω' b y =
        Complex.exp (((2 * Real.pi * ((a : ℝ) - b) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro a b y
    simp only [ω, ω', ← Complex.exp_add]
    congr 1; push_cast; ring
  have hω'_star : ∀ a y : Fin M, star (ω' a y) = ω a y := fun a y ↦ by
    change starRingEnd ℂ (Complex.exp _) = _
    rw [← Complex.exp_conj]
    simp [ω, Complex.conj_ofReal, map_ofNat]
  have hω_comm : ∀ a b : Fin M, ω a b = ω b a := fun a b ↦ by
    simp only [ω]; congr 2; push_cast; ring
  have hω'_comm : ∀ a b : Fin M, ω' a b = ω' b a := fun a b ↦ by
    simp only [ω']; congr 3; push_cast; ring
  exact
    { toFun := fwd
      map_add' := fun φ ψ ↦ by
        ext y
        simp only [fwd, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a φ ↦ by
        ext y
        simp only [fwd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      invFun := bwd
      left_inv := fun φ ↦ by
        ext j
        change c * ∑ y : Fin M, ω j y * (c * ∑ k : Fin M, ω' k y * φ.ofLp k) = φ.ofLp j
        have hrearr : c * ∑ y : Fin M, ω j y * (c * ∑ k : Fin M, ω' k y * φ.ofLp k) =
            (c * c) * ∑ k : Fin M, (∑ y : Fin M, ω j y * ω' k y) * φ.ofLp k := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hrearr, hc2]
        simp_rw [hω_mul, sum_fourier_orth j]
        rw [Finset.sum_eq_single j]
        · simp only [ite_true]; field_simp
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      right_inv := fun ψ ↦ by
        ext y
        change c * ∑ j : Fin M, ω' j y * (c * ∑ z : Fin M, ω j z * ψ.ofLp z) = ψ.ofLp y
        have hrearr : c * ∑ j : Fin M, ω' j y * (c * ∑ z : Fin M, ω j z * ψ.ofLp z) =
            (c * c) * ∑ z : Fin M, (∑ j : Fin M, ω z j * ω' y j) * ψ.ofLp z := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hω_comm z j, hω'_comm y j]; ring
        rw [hrearr, hc2]
        simp_rw [hω_mul, sum_fourier_orth]
        rw [Finset.sum_eq_single y]
        · simp only [ite_true]; field_simp
        · intro z _ hzy; simp [hzy]
        · intro h; exact absurd (Finset.mem_univ _) h
      norm_map' := fun φ ↦ by
        change ‖fwd φ‖ = ‖φ‖
        have hsq : ((‖fwd φ‖ ^ 2 : ℝ) : ℂ) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
          have hL : ((‖fwd φ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (fwd φ) (fwd φ) := by
            simp [inner_self_eq_norm_sq_to_K]
          have hR : ((‖φ‖ ^ 2 : ℝ) : ℂ) = inner ℂ φ φ := by
            simp [inner_self_eq_norm_sq_to_K]
          rw [hL, hR, EuclideanSpace.inner_eq_star_dotProduct,
            EuclideanSpace.inner_eq_star_dotProduct]
          change ∑ y : Fin M, (fwd φ).ofLp y * star ((fwd φ).ofLp y) =
            ∑ j : Fin M, φ.ofLp j * star (φ.ofLp j)
          have hstar_fwd : ∀ y : Fin M,
              star ((fwd φ).ofLp y) = c * ∑ k : Fin M, ω k y * star (φ.ofLp k) := fun y ↦ by
            change star (c * ∑ k : Fin M, ω' k y * φ.ofLp k) = _
            rw [star_mul, show star c = c by simp [c], mul_comm, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, hω'_star, mul_comm]
          have hexpand : ∑ y : Fin M, (fwd φ).ofLp y * star ((fwd φ).ofLp y) =
              (c * c) * ∑ k : Fin M, ∑ j : Fin M,
                (∑ y : Fin M, ω k y * ω' j y) * (φ.ofLp j * star (φ.ofLp k)) := by
            have h1 : ∀ y : Fin M,
                (fwd φ).ofLp y * star ((fwd φ).ofLp y) =
                  (c * c) * ∑ k : Fin M, ∑ j : Fin M,
                    (ω k y * ω' j y) * (φ.ofLp j * star (φ.ofLp k)) := fun y ↦ by
              rw [hstar_fwd y]
              change (c * ∑ j : Fin M, ω' j y * φ.ofLp j) *
                (c * ∑ k : Fin M, ω k y * star (φ.ofLp k)) = _
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            simp_rw [h1, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
          rw [hexpand, hc2]
          simp_rw [hω_mul, sum_fourier_orth]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp only [ite_true]; field_simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsqR : ‖fwd φ‖ ^ 2 = ‖φ‖ ^ 2 := Complex.ofReal_injective hsq
        nlinarith [norm_nonneg (fwd φ), norm_nonneg φ] }

/-- Action of `invQFT M` on a computational basis state `ket j`. -/
theorem invQFT_ket {M : ℕ} [NeZero M] (j y : Fin M) :
    (invQFT M (ket j)).ofLp y =
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  change ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
      ∑ k : Fin M,
        Complex.exp (-(((2 * Real.pi * (k : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) *
          (ket j).ofLp k = _
  rw [Finset.sum_eq_single j]
  · simp [ket_apply]
  · intro k _ hkj; simp [ket_apply, hkj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Periodicity of `|sin|` under integer multiples of `π`. -/
private theorem abs_sin_add_int_pi (x : ℝ) (m : ℤ) :
    |Real.sin (x + (m : ℝ) * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul, Real.cos_int_mul_pi,
    abs_zpow, abs_neg, abs_one, one_zpow, mul_one]

/-- Parity of `|sin|`: `|sin (|x|)| = |sin x|`. -/
private theorem abs_sin_abs_eq (x : ℝ) : |Real.sin (|x|)| = |Real.sin x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.sin_neg, abs_neg]

/-- Elementary Dirichlet kernel pair bound: for any `d ∈ (0, 1)`,
`(sin (π d) / (π d))² + (sin (π d) / (π (1 - d)))² ≥ 2 / 3`. -/
private theorem dirichlet_pair_ge_two_thirds {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (2 / 3 : ℝ) ≤ (Real.sin (Real.pi * d) / (Real.pi * d)) ^ 2 +
      (Real.sin (Real.pi * d) / (Real.pi * (1 - d))) ^ 2 := by
  suffices hhalf : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      (2 / 3 : ℝ) ≤ (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 +
        (Real.sin (Real.pi * x) / (Real.pi * (1 - x))) ^ 2 by
    by_cases h : d ≤ 1 / 2
    · exact hhalf d hd0 h
    · have hsym := hhalf (1 - d) (by linarith) (by linarith)
      have hsin : Real.sin (Real.pi * (1 - d)) = Real.sin (Real.pi * d) := by
        rw [show Real.pi * (1 - d) = Real.pi - Real.pi * d by ring, Real.sin_pi_sub]
      rw [hsin, show 1 - (1 - d) = d by ring] at hsym
      linarith
  intro x hx0 hx1
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpx_pos : 0 < Real.pi * x := by positivity
  have hp1x_pos : 0 < Real.pi * (1 - x) := by nlinarith
  have hv_nn : 0 ≤ Real.pi * (1 / 2 - x) := by nlinarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpx_pos.le (by nlinarith)
  by_cases h1 : x ≤ 0.33
  · have hu_hi : Real.pi * x ≤ 1.04 := by nlinarith
    have hsin_gt := Real.sin_gt_sub_cube hpx_pos
    have hquot : 0.819 ≤ Real.sin (Real.pi * x) / (Real.pi * x) := by
      rw [le_div_iff₀ hpx_pos]
      have hsq : (Real.pi * x) ^ 2 ≤ 1.04 ^ 2 := by nlinarith
      nlinarith
    have hsq1 : (2 / 3 : ℝ) ≤ (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.sin (Real.pi * x) / (Real.pi * (1 - x)))]
  · have hcos_lb : 1 - (Real.pi * (1 / 2 - x)) ^ 2 / 2 ≤ Real.sin (Real.pi * x) := by
      have hrew : Real.pi * x = Real.pi / 2 - Real.pi * (1 / 2 - x) := by ring
      rw [hrew, Real.sin_pi_div_two_sub]
      exact Real.one_sub_sq_div_two_le_cos
    by_cases h2 : x ≤ 0.38
    · have hv : Real.pi * (1 / 2 - x) ≤ 0.536 := by nlinarith
      have hvsq : (Real.pi * (1 / 2 - x)) ^ 2 ≤ 0.536 ^ 2 := by nlinarith
      have hs : 0.856 ≤ Real.sin (Real.pi * x) := by linarith
      have ha : 0.856 / (3.15 * 0.38) ≤ Real.sin (Real.pi * x) / (Real.pi * x) := by
        rw [div_le_div_iff₀ (by positivity) hpx_pos]; nlinarith
      have hb : 0.856 / (3.15 * 0.67) ≤ Real.sin (Real.pi * x) / (Real.pi * (1 - x)) := by
        rw [div_le_div_iff₀ (by positivity) hp1x_pos]; nlinarith
      nlinarith
    · by_cases h3 : x ≤ 0.44
      · have hv : Real.pi * (1 / 2 - x) ≤ 0.378 := by nlinarith
        have hvsq : (Real.pi * (1 / 2 - x)) ^ 2 ≤ 0.378 ^ 2 := by nlinarith
        have hs : 0.928 ≤ Real.sin (Real.pi * x) := by linarith
        have ha : 0.928 / (3.15 * 0.44) ≤ Real.sin (Real.pi * x) / (Real.pi * x) := by
          rw [div_le_div_iff₀ (by positivity) hpx_pos]; nlinarith
        have hb : 0.928 / (3.15 * 0.62) ≤ Real.sin (Real.pi * x) / (Real.pi * (1 - x)) := by
          rw [div_le_div_iff₀ (by positivity) hp1x_pos]; nlinarith
        nlinarith
      · have hv : Real.pi * (1 / 2 - x) ≤ 0.189 := by nlinarith
        have hvsq : (Real.pi * (1 / 2 - x)) ^ 2 ≤ 0.189 ^ 2 := by nlinarith
        have hs : 0.982 ≤ Real.sin (Real.pi * x) := by linarith
        have ha : 0.982 / (3.15 * 0.5) ≤ Real.sin (Real.pi * x) / (Real.pi * x) := by
          rw [div_le_div_iff₀ (by positivity) hpx_pos]; nlinarith
        have hb : 0.982 / (3.15 * 0.56) ≤ Real.sin (Real.pi * x) / (Real.pi * (1 - x)) := by
          rw [div_le_div_iff₀ (by positivity) hp1x_pos]; nlinarith
        nlinarith

/-- For any real frequency `ω ∈ [0, 1]` and `M ≥ 2`, the QPE probability weight
`‖(1/M) ∑_{j=0}^{M-1} exp(2π i j (ω - y/M))‖²` summed over all `y : Fin M` with circular distance
at most `1 / M` from `ω` is at least `2 / 3`. -/
theorem qpe_kernel_good_sum_ge_two_thirds {M : ℕ} (hM : 2 ≤ M) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) :
    let w (y : Fin M) : ℝ :=
      ‖((1 / (M : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin M, Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
          Complex.I)‖ ^ 2
    let good (y : Fin M) : Prop :=
      |(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ)
    (2 / 3 : ℝ) ≤ ∑ y : Fin M, if good y then w y else 0 := by
  classical
  have hNe : NeZero M := ⟨by omega⟩
  intro w good
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hw_nn : ∀ y : Fin M, 0 ≤ w y := fun _ ↦ sq_nonneg _
  have hw_ge_sinc : ∀ (y : Fin M) (δ : ℝ),
      (∃ m : ℤ, ω - (y : ℝ) / M = δ / M + m) →
      |δ| < 1 → δ ≠ 0 →
      (Real.sin (Real.pi * δ) / (Real.pi * δ)) ^ 2 ≤ w y := by
    intro y δ ⟨m, hm⟩ hδ1 hδ0
    set α : ℝ := 2 * Real.pi * (ω - (y : ℝ) / M)
    have hrew : ∀ j : Fin M,
        Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((j : ℕ) : ℂ) * (α : ℂ) * Complex.I) := fun j ↦ by
      congr 1; simp only [α]; push_cast; ring
    have hw_eq : w y = (1 / (M : ℝ)) ^ 2 *
        ‖∑ j : Fin M, Complex.exp (((j : ℕ) : ℂ) * (α : ℂ) * Complex.I)‖ ^ 2 := by
      simp only [w, hrew, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hw_eq]
    have hgeom := abs_sin_mul_norm_geom_exp M α
    have hα_half : α / 2 = Real.pi * δ / M + m * Real.pi := by
      simp only [α, hm]; ring
    have hsin_den : |Real.sin (α / 2)| = |Real.sin (Real.pi * δ / M)| := by
      rw [hα_half, abs_sin_add_int_pi]
    have hMα_half : (M : ℝ) * α / 2 = Real.pi * δ + ((M : ℤ) * m : ℤ) * Real.pi := by
      simp only [α, hm]; push_cast; field_simp
    have hsin_num : |Real.sin ((M : ℝ) * α / 2)| = |Real.sin (Real.pi * δ)| := by
      rw [hMα_half, abs_sin_add_int_pi]
    have hsin_pos : 0 < |Real.sin (Real.pi * δ / M)| := by
      have harg_pos : 0 < |Real.pi * δ / M| := by positivity
      have harg_lt : |Real.pi * δ / M| < Real.pi := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hMpos, div_lt_iff₀ hMpos]
        have hM2 : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
        nlinarith [Real.pi_pos]
      rw [← abs_sin_abs_eq]
      exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
    have hsin_le_arg : |Real.sin (Real.pi * δ / M)| ≤ |Real.pi * δ| / M := by
      have h1 := Real.abs_sin_le_abs (x := Real.pi * δ / M)
      rwa [abs_div, abs_of_pos hMpos] at h1
    have hnorm_eq : ‖∑ j : Fin M, Complex.exp (((j : ℕ) : ℂ) * (α : ℂ) * Complex.I)‖ =
        |Real.sin (Real.pi * δ)| / |Real.sin (Real.pi * δ / M)| := by
      rw [hsin_den, hsin_num] at hgeom
      rw [eq_div_iff hsin_pos.ne']; linarith
    rw [hnorm_eq]
    have hquot : |Real.sin (Real.pi * δ)| / |Real.pi * δ| ≤
        (1 / (M : ℝ)) * (|Real.sin (Real.pi * δ)| / |Real.sin (Real.pi * δ / M)|) := by
      rw [show (1 / (M : ℝ)) * (|Real.sin (Real.pi * δ)| / |Real.sin (Real.pi * δ / M)|) =
        |Real.sin (Real.pi * δ)| / (M * |Real.sin (Real.pi * δ / M)|) by ring]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsin_le_arg hMpos.le
      rwa [mul_div_cancel₀ _ hMne] at hmul
    have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (abs_nonneg _)) hquot 2
    simpa [div_pow, mul_pow, sq_abs] using hsq
  by_cases hω_top : ω = 1
  · have hgood0 : good (⟨0, by omega⟩ : Fin M) := by
      refine Or.inr (Or.inl ?_)
      simp only [hω_top, Nat.cast_zero, zero_div, zero_sub, neg_add_cancel, abs_zero]
      positivity
    have hw0 : w (⟨0, by omega⟩ : Fin M) = 1 := by
      simp only [w, Nat.cast_zero, zero_div, sub_zero, hω_top, mul_one]
      have h1 : ∀ j : Fin M, Complex.exp (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) = 1 :=
        fun j ↦ by
          have : (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) =
              (j : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      simp_rw [h1]
      simp
    calc (2 / 3 : ℝ) ≤ w (⟨0, by omega⟩ : Fin M) := by linarith
      _ = if good (⟨0, by omega⟩ : Fin M) then w (⟨0, by omega⟩ : Fin M) else 0 := by
          simp only [hgood0, ite_true]
      _ ≤ ∑ y : Fin M, if good y then w y else 0 :=
          Finset.single_le_sum (f := fun y : Fin M ↦ if good y then w y else 0)
            (fun y _ ↦ by split_ifs <;> [exact hw_nn y; exact le_rfl]) (Finset.mem_univ _)
  · have hω_lt : ω < 1 := lt_of_le_of_ne hω1 hω_top
    set k : ℕ := Nat.floor (M * ω)
    have hk_le : (k : ℝ) ≤ M * ω := Nat.floor_le (by positivity)
    have hk_lt_add : M * ω < (k : ℝ) + 1 := Nat.lt_floor_add_one (M * ω)
    have hk_lt_M : k < M := by
      have : (k : ℝ) < M := lt_of_le_of_lt hk_le (by nlinarith)
      exact Nat.cast_lt.mp this
    set d : ℝ := M * ω - k
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d < 1 := by linarith
    set y₀ : Fin M := ⟨k, hk_lt_M⟩
    by_cases hd_eq : d = 0
    · have hω_eq : ω = (k : ℝ) / M := by
        have : M * ω = k := by linarith
        field_simp; linarith
      have hgood0 : good y₀ := by
        refine Or.inl ?_
        simp only [y₀, hω_eq, sub_self, abs_zero]
        positivity
      have hw0 : w y₀ = 1 := by
        simp only [w, y₀, hω_eq, sub_self, mul_zero, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        simp
      calc (2 / 3 : ℝ) ≤ w y₀ := by linarith
        _ = if good y₀ then w y₀ else 0 := by simp only [hgood0, ite_true]
        _ ≤ ∑ y : Fin M, if good y then w y else 0 :=
            Finset.single_le_sum (f := fun y : Fin M ↦ if good y then w y else 0)
              (fun y _ ↦ by split_ifs <;> [exact hw_nn y; exact le_rfl]) (Finset.mem_univ _)
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_eq)
      set y₁ : Fin M := ⟨(k + 1) % M, Nat.mod_lt _ (by omega)⟩
      have hne : y₀ ≠ y₁ := by
        intro h
        have hv : k = (k + 1) % M := congrArg Fin.val h
        by_cases hkm : k + 1 < M
        · rw [Nat.mod_eq_of_lt hkm] at hv; omega
        · have : k + 1 = M := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hgood0 : good y₀ := Or.inl <| by
        have hdiff : (y₀ : ℝ) / M - ω = -d / M := by simp only [y₀, d]; field_simp; ring
        rw [hdiff, abs_div, abs_neg, abs_of_pos hd_pos, abs_of_pos hMpos]
        exact div_le_div_of_nonneg_right hd1.le hMpos.le
      have hgood1 : good y₁ := by
        by_cases hkm : k + 1 < M
        · left
          have hy1 : (y₁ : ℝ) = (k : ℝ) + 1 := by
            simp only [y₁, Nat.mod_eq_of_lt hkm]; push_cast; rfl
          have hdiff : (y₁ : ℝ) / M - ω = (1 - d) / M := by
            rw [hy1]; simp only [d]; field_simp; ring
          rw [hdiff, abs_div, abs_of_pos (by linarith), abs_of_pos hMpos]
          exact div_le_div_of_nonneg_right (by linarith) hMpos.le
        · right; left
          have hkM : k + 1 = M := by omega
          have hy1 : (y₁ : ℝ) = 0 := by simp [y₁, hkM]
          have hdiff : (y₁ : ℝ) / M - ω + 1 = (1 - d) / M := by
            rw [hy1]; simp only [d]
            have hkM' : (k : ℝ) + 1 = M := by exact_mod_cast hkM
            field_simp; linarith
          rw [hdiff, abs_div, abs_of_pos (by linarith), abs_of_pos hMpos]
          exact div_le_div_of_nonneg_right (by linarith) hMpos.le
      have hw0 : (Real.sin (Real.pi * d) / (Real.pi * d)) ^ 2 ≤ w y₀ :=
        hw_ge_sinc y₀ d ⟨0, by simp only [y₀, d, Int.cast_zero, add_zero]; field_simp⟩
          (by rw [abs_of_pos hd_pos]; exact hd1) hd_pos.ne'
      have hw1 : (Real.sin (Real.pi * d) / (Real.pi * (1 - d))) ^ 2 ≤ w y₁ := by
        have hsin_sym : Real.sin (Real.pi * (d - 1)) = -Real.sin (Real.pi * d) := by
          rw [show Real.pi * (d - 1) = -(Real.pi - Real.pi * d) by ring, Real.sin_neg,
            Real.sin_pi_sub]
        have hstep := hw_ge_sinc y₁ (d - 1) (by
          by_cases hkm : k + 1 < M
          · refine ⟨0, ?_⟩
            have hy1 : (y₁ : ℝ) = (k : ℝ) + 1 := by
              simp only [y₁, Nat.mod_eq_of_lt hkm]; push_cast; rfl
            rw [hy1]; simp only [d, Int.cast_zero, add_zero]; field_simp; ring
          · refine ⟨1, ?_⟩
            have hkM : k + 1 = M := by omega
            have hkM' : (k : ℝ) + 1 = M := by exact_mod_cast hkM
            have hy1 : (y₁ : ℝ) = 0 := by simp [y₁, hkM]
            rw [hy1]; simp only [d, Int.cast_one]; field_simp; linarith)
          (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)
        rw [hsin_sym, show Real.pi * (d - 1) = -(Real.pi * (1 - d)) by ring,
          neg_div_neg_eq] at hstep
        exact hstep
      have hpair := dirichlet_pair_ge_two_thirds hd_pos hd1
      have hsum_pair : w y₀ + w y₁ ≤ ∑ y : Fin M, if good y then w y else 0 := by
        have hsub : ({y₀, y₁} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
        calc w y₀ + w y₁
            = ∑ y ∈ ({y₀, y₁} : Finset (Fin M)), if good y then w y else 0 := by
              rw [Finset.sum_pair hne]; simp [hgood0, hgood1]
          _ ≤ ∑ y : Fin M, if good y then w y else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ by
                split_ifs <;> [exact hw_nn y; exact le_rfl]
      linarith

/-! ### Median Boosting Combinator -/

/-- Sorted median at index `r` of a `2 * r`-tuple of real numbers (`1 ≤ r`). -/
noncomputable def sortedMedian {r : ℕ} (hr : 1 ≤ r) (v : Fin (2 * r) → ℝ) : ℝ :=
  v (Tuple.sort v ⟨r, by omega⟩)

/-- If fewer than `r` entries of `v : Fin (2 * r) → ℝ` fall outside `[L, U]`, then
`sortedMedian hr v ∈ [L, U]`. -/
theorem mem_Icc_sortedMedian_of_card_lt {r : ℕ} (hr : 1 ≤ r) (v : Fin (2 * r) → ℝ)
    {L U : ℝ}
    (hcard : (Finset.univ.filter fun i : Fin (2 * r) ↦ ¬ (L ≤ v i ∧ v i ≤ U)).card < r) :
    L ≤ sortedMedian hr v ∧ sortedMedian hr v ≤ U := by
  classical
  let σ : Equiv.Perm (Fin (2 * r)) := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hcard_perm : (Finset.univ.filter fun j : Fin (2 * r) ↦
      ¬ (L ≤ v (σ j) ∧ v (σ j) ≤ U)).card < r := by
    have heq : (Finset.univ.filter fun j : Fin (2 * r) ↦
        ¬ (L ≤ v (σ j) ∧ v (σ j) ≤ U)).card =
        (Finset.univ.filter fun i : Fin (2 * r) ↦ ¬ (L ≤ v i ∧ v i ≤ U)).card := by
      refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro i hi
        refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [σ.apply_symm_apply]
    omega
  constructor
  · by_contra hlt
    push Not at hlt
    let S_lo : Finset (Fin (2 * r)) :=
      Finset.univ.image (fun j : Fin (r + 1) ↦ (⟨j.1, by omega⟩ : Fin (2 * r)))
    have hsub : S_lo ⊆ Finset.univ.filter fun j : Fin (2 * r) ↦
        ¬ (L ≤ v (σ j) ∧ v (σ j) ≤ U) := by
      intro j hj
      simp only [S_lo, Finset.mem_image, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨k, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : (⟨k.1, by omega⟩ : Fin (2 * r)) ≤ ⟨r, by omega⟩ := by
        change k.1 ≤ r; omega
      have hvk : v (σ ⟨k.1, by omega⟩) ≤ sortedMedian hr v := hmono hle
      intro hgood; linarith [hgood.1]
    have hcard_lo : S_lo.card = r + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hv : a.1 = b.1 := congrArg (Fin.val : Fin (2 * r) → ℕ) hab
        exact Fin.ext hv
    have := Finset.card_le_card hsub
    omega
  · by_contra hgt
    push Not at hgt
    let S_hi : Finset (Fin (2 * r)) :=
      Finset.univ.image (fun j : Fin r ↦ (⟨r + j.1, by omega⟩ : Fin (2 * r)))
    have hsub : S_hi ⊆ Finset.univ.filter fun j : Fin (2 * r) ↦
        ¬ (L ≤ v (σ j) ∧ v (σ j) ≤ U) := by
      intro j hj
      simp only [S_hi, Finset.mem_image, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨k, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : (⟨r, by omega⟩ : Fin (2 * r)) ≤ ⟨r + k.1, by omega⟩ := by
        change r ≤ r + k.1; omega
      have hvk : sortedMedian hr v ≤ v (σ ⟨r + k.1, by omega⟩) := hmono hle
      intro hgood; linarith [hgood.2]
    have hcard_hi : S_hi.card = r := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have : r + a.1 = r + b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
    have := Finset.card_le_card hsub
    omega

/-- General median-boosting combinator for `QuantumOracleCircuit`: running `C` independently `2 * r`
times (`r ≥ 1`) boosts any single-shot estimator with failure probability `≤ ε` (`ε ≤ 1/2`) to
failure probability `≤ (4 * ε * (1 - ε))^r` using `2 * r * C.queries` queries. -/
theorem median_boost_circuit {S W : Type} [Fintype S] [Fintype W] [Nonempty S]
    (C : QuantumOracleCircuit S W) (est : S × OracleMode × W → ℝ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W')
      (C' : QuantumOracleCircuit S W') (est' : S × OracleMode × W' → ℝ),
      C'.queries = 2 * r * C.queries ∧
      (∀ z, ∃ x, est' z = est x) ∧
      ∀ (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (L Uhi ε : ℝ),
        ε ≤ 1 / 2 →
        ((C.outputDist U).toOuterMeasure {x | ¬ (L ≤ est x ∧ est x ≤ Uhi)}).toReal ≤ ε →
        ((C'.outputDist U).toOuterMeasure {z | ¬ (L ≤ est' z ∧ est' z ≤ Uhi)}).toReal ≤
          (4 * ε * (1 - ε)) ^ r := by
  classical
  obtain ⟨W', hF', C', out, hq, hout⟩ := QuantumOracleCircuit.exists_replicate C (2 * r)
  let _ : Fintype W' := hF'
  let est' : S × OracleMode × W' → ℝ := fun z ↦ sortedMedian hr (fun i ↦ est (out z i))
  refine ⟨W', hF', Classical.decEq W', C', est', hq,
    fun z ↦ ⟨out z (Tuple.sort (fun i ↦ est (out z i)) ⟨r, by omega⟩), rfl⟩,
    fun U L Uhi ε hε hfail ↦ ?_⟩
  let bad : S × OracleMode × W → Bool := fun x ↦ decide (¬ (L ≤ est x ∧ est x ≤ Uhi))
  let q : PMF Bool := (C.outputDist U).map bad
  have hq_true : (q true).toReal ≤ ε := by
    have h1 : q true = (C.outputDist U).toOuterMeasure {x | ¬ (L ≤ est x ∧ est x ≤ Uhi)} := by
      simp only [q, PMF.map_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun x ↦ ?_
      by_cases h : ¬ (L ≤ est x ∧ est x ≤ Uhi)
      · have hbt : bad x = true := by dsimp only [bad]; exact decide_eq_true h
        have hmem : x ∈ {x | ¬ (L ≤ est x ∧ est x ≤ Uhi)} := h
        rw [hbt, Set.indicator_of_mem hmem]; simp
      · have hbf : bad x = false := by dsimp only [bad]; exact decide_eq_false h
        have hnmem : x ∉ {x | ¬ (L ≤ est x ∧ est x ≤ Uhi)} := h
        rw [hbf, Set.indicator_of_notMem hnmem]; simp
    rw [h1]; exact hfail
  have hchern := Cslib.Probability.PMF.iid_card_ge_le hq_true hε r
  have hmap_iid : ((C'.outputDist U).map (fun z i ↦ bad (out z i))) =
      Cslib.Probability.PMF.iid q (2 * r) := by
    rw [show (fun z i ↦ bad (out z i)) = (fun v i ↦ bad (v i)) ∘ out from rfl, ← PMF.map_comp,
      hout U, ← Cslib.Probability.PMF.iid_map]
  have hprob_le : ((C'.outputDist U).toOuterMeasure {z | ¬ (L ≤ est' z ∧ est' z ≤ Uhi)}).toReal ≤
      ((Cslib.Probability.PMF.iid q (2 * r)).toOuterMeasure
        {v | r ≤ (Finset.univ.filter fun i ↦ v i = true).card}).toReal := by
    rw [← hmap_iid, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hrhs : ∑ v : Fin (2 * r) → Bool,
        (if v ∈ {v | r ≤ (Finset.univ.filter fun i ↦ v i = true).card}
         then (((C'.outputDist U).map fun z i ↦ bad (out z i)) v).toReal else 0) =
        ∑ z : S × OracleMode × W',
          if r ≤ (Finset.univ.filter fun i ↦ bad (out z i) = true).card
          then (C'.outputDist U z).toReal else 0 := by
      have hterm : ∀ v : Fin (2 * r) → Bool,
          (((C'.outputDist U).map fun z i ↦ bad (out z i)) v).toReal =
            ∑ z : S × OracleMode × W',
              if v = (fun i ↦ bad (out z i)) then (C'.outputDist U z).toReal else 0 := fun v ↦ by
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
      simp_rw [hterm]
      calc ∑ v : Fin (2 * r) → Bool,
            (if v ∈ {v | r ≤ (Finset.univ.filter fun i ↦ v i = true).card}
             then ∑ z, if v = (fun i ↦ bad (out z i)) then (C'.outputDist U z).toReal else 0
             else 0)
          = ∑ v : Fin (2 * r) → Bool, ∑ z : S × OracleMode × W',
              if v = (fun i ↦ bad (out z i)) ∧
                  r ≤ (Finset.univ.filter fun i ↦ v i = true).card
              then (C'.outputDist U z).toReal else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : r ≤ (Finset.univ.filter fun i ↦ v i = true).card <;> simp [hv]
        _ = ∑ z : S × OracleMode × W', ∑ v : Fin (2 * r) → Bool,
              if v = (fun i ↦ bad (out z i)) ∧
                  r ≤ (Finset.univ.filter fun i ↦ v i = true).card
              then (C'.outputDist U z).toReal else 0 := Finset.sum_comm
        _ = ∑ z : S × OracleMode × W',
              if r ≤ (Finset.univ.filter fun i ↦ bad (out z i) = true).card
              then (C'.outputDist U z).toReal else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_eq_single (fun i ↦ bad (out z i))]
            · simp
            · intro v _ hv; simp [hv]
            · intro h; exact absurd (Finset.mem_univ _) h
    refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq
      (hrhs.symm.trans (Finset.sum_congr rfl fun v _ ↦ by
        by_cases hv : r ≤ (Finset.univ.filter fun i ↦ v i = true).card <;> simp [hv]))
    by_cases hz : z ∈ {z | ¬ (L ≤ est' z ∧ est' z ≤ Uhi)}
    · have hge : r ≤ (Finset.univ.filter fun i ↦ bad (out z i) = true).card := by
        by_contra hlt
        push Not at hlt
        have hlt' : (Finset.univ.filter fun i : Fin (2 * r) ↦
            ¬ (L ≤ est (out z i) ∧ est (out z i) ≤ Uhi)).card < r := by
          have heq : (Finset.univ.filter fun i : Fin (2 * r) ↦
              ¬ (L ≤ est (out z i) ∧ est (out z i) ≤ Uhi)) =
              (Finset.univ.filter fun i : Fin (2 * r) ↦ bad (out z i) = true) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad,
              decide_eq_true_eq]
          rwa [heq]
        exact hz (mem_Icc_sortedMedian_of_card_lt hr (fun i ↦ est (out z i)) hlt')
      simp only [hge, ite_true]
      split_ifs
      exact le_rfl
    · simp only [hz, ite_false]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  exact hprob_le.trans hchern

end Papers.arxiv_2608_00741

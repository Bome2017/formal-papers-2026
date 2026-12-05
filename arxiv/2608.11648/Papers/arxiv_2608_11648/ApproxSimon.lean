module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2608_11648.LinearSolveBool
public import Papers.arxiv_2608_11648.Preliminaries
public import Papers.arxiv_2608_11648.Pseudoperiod
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Promise Simon's Algorithm from `QSAMPLE` and Upper Bound of Theorem 4.2

This module formalizes the quantum upper bound in Section 4.2 of `arXiv:2608.11648`:

* **Single-copy Simon sampling from `QSAMPLE`** (`simonQSampleState`, `simonSampleDist`):
  applying `H^{\otimes n}` (`Cslib.Quantum.hadamardTransform`) to the first register of
  `qsampleState (inducedDist f)` and measuring yields a vector `z ∈ {0, 1}^n` such that:
  1. `simonSampleDist f z = 0` whenever `f` has period `a` and `z ⬝ᵥ a = true`;
  2. `Pr_{z}[z ⬝ᵥ t = false] = (1 + pseudoperiodProb f t) / 2` for every shift `t`
     (`simonSampleDist_ortho_prob_eq`).
* **Theorem 4.1** (`thm:approximate_promise_simons`, Kaplan et al. CRYPTO 2016 Theorem 1, proved
  unconditionally under standard Lean axioms): if `f` has period `a ≠ 0` and
  `ε(f, a) ≤ p₀`, then `c * n` independent `QSAMPLE` runs recover `a` via both
  `Cslib.Quantum.simonSolve` (`approximate_promise_simons`) and our certified polynomial-time
  binary Gaussian elimination `simonSolveBool` (`approximate_promise_simons_polyTime`) with
  probability at least `1 - (2 * ((1 + p₀) / 2) ^ c) ^ n`.
* **Upper bound of Theorem 4.2** (`pasConceptClass`, `pasGenerator`, `qsample_pac_gen_upper_bound`):
  for any good base function `g ∈ goodPASBase n` (`n ≥ 10`), `3 * (n + s)` `QSAMPLE` copies plus
  polynomial-time `simonSolveBool` and a `2`-query classical generator `pasGenerator g` exactly
  generate `D_{f_a}` (TV distance `0 ≤ ε`) with failure probability at most `2⁻ˢ`.
-/

public section

namespace Papers.arxiv_2608_11648

open Finset
open Cslib Cslib.BitString Cslib.Probability Cslib.Quantum
open scoped ENNReal

/-! ### Single-Copy `QSAMPLE` Hadamard Measurement and Fourier Identity -/

/-- Applying the `n`-qubit Hadamard transform `H^{\otimes n} ⊗ I` to the quantum example state
`QSAMPLE(D_f) = 2^{-n/2} ∑_x |x⟩|f(x)⟩`. -/
noncomputable def simonQSampleState {n : ℕ} (f : BitString n → BitString n) :
    EuclideanSpace ℂ (BitString n × BitString n) :=
  Cslib.Quantum.hadamardTransform (Equiv.refl (BitString n × BitString n))
    (qsampleState (inducedDist f))

/-- `simonQSampleState f` is a unit vector. -/
theorem norm_simonQSampleState {n : ℕ} (f : BitString n → BitString n) :
    ‖simonQSampleState f‖ = 1 := by
  unfold simonQSampleState
  rw [LinearIsometry.norm_map, norm_qsampleState]

/-- Exact real amplitude of `simonQSampleState f` at basis state `(z, y)`:
`2⁻ⁿ ∑_{x : f x = y} (-1)^{x · z}`. -/
theorem simonQSampleState_apply {n : ℕ} (f : BitString n → BitString n) (z y : BitString n) :
    (simonQSampleState f).ofLp (z, y) =
      ((((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0 : ℝ) : ℂ) := by
  unfold simonQSampleState
  rw [Cslib.Quantum.hadamardTransform_apply]
  simp only [Equiv.refl_apply, Equiv.refl_symm, Fintype.card_fin]
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hterm (x : BitString n) :
      ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) * (qsampleState (inducedDist f)).ofLp (x, y) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (if f x = y then signVal (x ⬝ᵥ z) else 0) : ℝ) : ℂ) := by
    rw [qsampleState_apply, inducedDist_apply_toReal]
    by_cases hxy : y = f x
    · rw [ite_eq_left hxy, ite_eq_left hxy.symm, Real.sqrt_inv]
      push_cast
      ring
    · have hne : f x ≠ y := fun h ↦ hxy h.symm
      rw [ite_eq_right hxy, ite_eq_right hne, Real.sqrt_zero]
      simp
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_mul]
  congr 1
  have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0)
      = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
          ∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0 := by ring
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0 := by
          rw [hsq]

/-- Distribution of the first register `z ∈ {0, 1}^n` obtained by measuring
`simonQSampleState f` in the computational basis. -/
noncomputable def simonSampleDist {n : ℕ} (f : BitString n → BitString n) : PMF (BitString n) :=
  (Cslib.Quantum.measure (simonQSampleState f) (norm_simonQSampleState f)).map Prod.fst

/-- Helper: `signVal (u ⬝ᵥ z) * signVal (v ⬝ᵥ z) = signVal ((u + v) ⬝ᵥ z)`. -/
private theorem signVal_dot_mul {n : ℕ} (u v z : BitString n) :
    signVal (u ⬝ᵥ z) * signVal (v ⬝ᵥ z) = signVal ((u + v) ⬝ᵥ z) := by
  rw [add_dotProduct, ← signVal_xor]
  rfl

/-- Exact Fourier-correlation formula for `(simonSampleDist f z).toReal`:
`4⁻ⁿ ∑_{x₁, x₂ : f x₁ = f x₂} (-1)^{(x₁ + x₂) · z}`. -/
theorem simonSampleDist_apply_toReal {n : ℕ} (f : BitString n → BitString n) (z : BitString n) :
    (simonSampleDist f z).toReal =
      ((4 : ℝ) ^ n)⁻¹ *
        ∑ x₁ : BitString n, ∑ x₂ : BitString n,
          if f x₁ = f x₂ then signVal ((x₁ + x₂) ⬝ᵥ z) else 0 := by
  unfold simonSampleDist
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by split_ifs <;> simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp only [ite_true]
    have hterm (y : BitString n) :
        ((Cslib.Quantum.measure (simonQSampleState f) (norm_simonQSampleState f)) (z, y)).toReal =
          ((4 : ℝ) ^ n)⁻¹ *
            (∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0) ^ 2 := by
      rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
        simonQSampleState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have h4 : (((2 : ℝ) ^ n)⁻¹) ^ 2 = ((4 : ℝ) ^ n)⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [h4]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    have hsq (y : BitString n) :
        (∑ x : BitString n, if f x = y then signVal (x ⬝ᵥ z) else 0) ^ 2 =
          ∑ x₁ : BitString n, ∑ x₂ : BitString n,
            (if f x₁ = y then signVal (x₁ ⬝ᵥ z) else 0) *
              (if f x₂ = y then signVal (x₂ ⬝ᵥ z) else 0) := by
      rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_eq_single (f x₁)]
    · simp only [ite_true]
      by_cases h12 : f x₁ = f x₂
      · rw [ite_eq_left h12, ite_eq_left h12.symm, signVal_dot_mul]
      · have h21 : f x₂ ≠ f x₁ := fun h ↦ h12 h.symm
        rw [ite_eq_right h12, ite_eq_right h21, mul_zero]
    · intro y _ hy
      have hne : f x₁ ≠ y := fun h ↦ hy h.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z' _ hz'
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : z ≠ z' := fun h ↦ hz' h.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Period orthogonality**: if `f` has period `a` (`∀ x, f (x + a) = f x`) and `z ⬝ᵥ a = true`,
then `simonSampleDist f z = 0`. -/
theorem simonSampleDist_eq_zero_of_dot_true {n : ℕ} {f : BitString n → BitString n}
    {a z : BitString n} (hper : ∀ x, f (x + a) = f x) (hza : z ⬝ᵥ a = true) :
    simonSampleDist f z = 0 := by
  have hreal : (simonSampleDist f z).toReal = 0 := by
    unfold simonSampleDist
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun p _ ↦ by split_ifs <;> simp)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · subst hp
      rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
        simonQSampleState_apply]
      have hsum_zero :
          (∑ x : BitString n, if f x = p.2 then signVal (x ⬝ᵥ p.1) else 0) = 0 := by
        set S := ∑ x : BitString n, if f x = p.2 then signVal (x ⬝ᵥ p.1) else 0
        have hneg : S = -S := by
          have hbij := Equiv.sum_comp (Equiv.addRight a)
            (fun x : BitString n ↦ if f x = p.2 then signVal (x ⬝ᵥ p.1) else 0)
          calc S = ∑ x : BitString n, if f (x + a) = p.2 then signVal ((x + a) ⬝ᵥ p.1) else 0 :=
                hbij.symm
            _ = ∑ x : BitString n, -(if f x = p.2 then signVal (x ⬝ᵥ p.1) else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [hper x, ← signVal_dot_mul, dotProduct_comm a p.1, hza, signVal_true]
                split_ifs <;> ring
            _ = -S := by rw [Finset.sum_neg_distrib]
        linarith
      rw [hsum_zero, mul_zero]
      simp
    · exact ENNReal.toReal_zero
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (PMF.apply_ne_top _ z)

/-- Character orthogonality on `BitString n`: `∑ z, (-1)^{u · z}` is `2^n` if `u = 0` and `0`
otherwise. -/
private theorem sum_signVal_dot {n : ℕ} (u : BitString n) :
    (∑ z : BitString n, signVal (u ⬝ᵥ z)) = if u = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [ite_true, zero_dotProduct, Bool.zero_eq_false, signVal_false,
      Finset.sum_const, Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hu]
    have hex : ∃ i : Fin n, u i = true := by
      by_contra h
      push Not at h
      apply hu
      funext i
      cases hval : u i with
      | false => rfl
      | true => exact absurd hval (h i)
    obtain ⟨i, hi⟩ := hex
    set e : BitString n := Pi.single i true
    have hue : u ⬝ᵥ e = true := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [e, Pi.single_eq_same, hi, Bool.mul_eq_and]
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji, Bool.mul_eq_and, Bool.zero_eq_false]
      · intro h; exact absurd (Finset.mem_univ i) h
    set S := ∑ z : BitString n, signVal (u ⬝ᵥ z)
    have hneg : S = -S := by
      have hbij := Equiv.sum_comp (Equiv.addRight e) (fun z : BitString n ↦ signVal (u ⬝ᵥ z))
      calc S = ∑ z : BitString n, signVal (u ⬝ᵥ (z + e)) := hbij.symm
        _ = ∑ z : BitString n, -(signVal (u ⬝ᵥ z)) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [dotProduct_comm u (z + e), ← signVal_dot_mul, dotProduct_comm z u,
              dotProduct_comm e u, hue, signVal_true]
            ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

private theorem toOuterMeasure_toReal_eq_sum_filter {α : Type*} [Fintype α]
    (μ : PMF α) (p : α → Prop) [DecidablePred p] :
    (μ.toOuterMeasure {a | p a}).toReal = ∑ a ∈ univ.filter p, (μ a).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a <;> simp [ha]

/-- **Exact orthogonality probability identity**: for any function `f : {0, 1}^n → {0, 1}^n` and
any shift `t ∈ {0, 1}^n`,
`Pr_{z ∼ simonSampleDist f}[z ⬝ᵥ t = false] = (1 + pseudoperiodProb f t) / 2`. -/
theorem simonSampleDist_ortho_prob_eq {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    ((simonSampleDist f).toOuterMeasure {z | z ⬝ᵥ t = false}).toReal =
      (1 + pseudoperiodProb f t) / 2 := by
  rw [toOuterMeasure_toReal_eq_sum_filter, Finset.sum_filter]
  have hind :
      (∑ z : BitString n,
        if z ⬝ᵥ t = false then (simonSampleDist f z).toReal else 0) =
      ∑ z : BitString n, (simonSampleDist f z).toReal * ((1 + signVal (z ⬝ᵥ t)) / 2) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzt : z ⬝ᵥ t = false
    · rw [ite_eq_left hzt, hzt, signVal_false]; ring
    · have hzt' : z ⬝ᵥ t = true := Bool.eq_true_of_not_eq_false hzt
      rw [ite_eq_right hzt, hzt', signVal_true]; ring
  rw [hind]
  have hsplit :
      (∑ z : BitString n, (simonSampleDist f z).toReal * ((1 + signVal (z ⬝ᵥ t)) / 2)) =
        (1 / 2) * (∑ z : BitString n, (simonSampleDist f z).toReal) +
          (1 / 2) * (∑ z : BitString n, (simonSampleDist f z).toReal * signVal (z ⬝ᵥ t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsplit, Cslib.Probability.PMF.sum_toReal]
  have hcorr :
      (∑ z : BitString n, (simonSampleDist f z).toReal * signVal (z ⬝ᵥ t)) =
        pseudoperiodProb f t := by
    simp_rw [simonSampleDist_apply_toReal]
    have hrw1 (z : BitString n) :
        (((4 : ℝ) ^ n)⁻¹ *
          ∑ x₁ : BitString n, ∑ x₂ : BitString n,
            if f x₁ = f x₂ then signVal ((x₁ + x₂) ⬝ᵥ z) else 0) * signVal (z ⬝ᵥ t) =
        ((4 : ℝ) ^ n)⁻¹ *
          ∑ x₁ : BitString n, ∑ x₂ : BitString n,
            (if f x₁ = f x₂ then (1 : ℝ) else 0) * signVal ((x₁ + x₂ + t) ⬝ᵥ z) := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      by_cases h12 : f x₁ = f x₂
      · simp only [ite_eq_left h12, one_mul, dotProduct_comm z t, signVal_dot_mul]
      · simp only [ite_eq_right h12, zero_mul]
    simp_rw [hrw1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner (x₁ : BitString n) :
        (∑ z : BitString n, ∑ x₂ : BitString n,
            (if f x₁ = f x₂ then (1 : ℝ) else 0) * signVal ((x₁ + x₂ + t) ⬝ᵥ z)) =
          if f x₁ = f (x₁ + t) then (2 : ℝ) ^ n else 0 := by
      rw [Finset.sum_comm]
      have hterm (x₂ : BitString n) :
          (∑ z : BitString n,
              (if f x₁ = f x₂ then (1 : ℝ) else 0) * signVal ((x₁ + x₂ + t) ⬝ᵥ z)) =
            (if f x₁ = f x₂ then (1 : ℝ) else 0) *
              (if x₁ + x₂ + t = 0 then (2 : ℝ) ^ n else 0) := by
        rw [← Finset.mul_sum, sum_signVal_dot]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (x₁ + t)]
      · have hzero : x₁ + (x₁ + t) + t = 0 := by
          rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_self]
        rw [ite_eq_left hzero]
        split_ifs <;> ring
      · intro x₂ _ hx₂
        have hne : x₁ + x₂ + t ≠ 0 := by
          intro h0
          apply hx₂
          have h1 := congrArg (x₁ + ·) h0
          rw [add_zero] at h1
          have h2 : x₁ + (x₁ + x₂ + t) = x₂ + t := by
            rw [add_assoc, Cslib.BitString.add_cancel_left]
          rw [h2] at h1
          have h3 := congrArg (· + t) h1
          rw [Cslib.BitString.add_cancel_right] at h3
          exact h3
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      pseudoperiodProb_eq_card_div]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [h4]
    field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
  rw [hcorr]
  ring

/-! ### Multi-Copy Approximate Promise Simon's Algorithm (Theorem 4.1) -/

/-- The distribution of `m` independent measurement outcomes `z₁, ..., z_m ∈ {0, 1}^n` obtained
from `m` independent copies of `QSAMPLE(D_f)`. -/
noncomputable def simonMultiSampleDist {n : ℕ} (f : BitString n → BitString n) (m : ℕ) :
    PMF (Fin m → BitString n) :=
  Cslib.Probability.PMF.pi fun _ : Fin m ↦ simonSampleDist f

/-- For a fixed shift `t`, the probability that all `m` independent Simon samples are orthogonal
to `t` equals `((1 + pseudoperiodProb f t) / 2) ^ m`. -/
private theorem simonMultiSampleDist_all_ortho_prob {n : ℕ} (f : BitString n → BitString n)
    (m : ℕ) (t : BitString n) :
    ((simonMultiSampleDist f m).toOuterMeasure {zs | ∀ i : Fin m, zs i ⬝ᵥ t = false}).toReal =
      ((1 + pseudoperiodProb f t) / 2) ^ m := by
  induction m with
  | zero =>
    rw [toOuterMeasure_toReal_eq_sum_filter, pow_zero]
    have hfilt : (univ.filter fun zs : Fin 0 → BitString n ↦
        ∀ i : Fin 0, zs i ⬝ᵥ t = false) = univ := by
      ext zs; simp
    rw [hfilt]
    exact Cslib.Probability.PMF.sum_toReal _
  | succ m ih =>
    have hsucc : simonMultiSampleDist f (m + 1) =
        (simonSampleDist f).bind fun first ↦
          (simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) first) :=
      Cslib.Probability.PMF.pi_fin_succ m (simonSampleDist f)
    rw [hsucc, toOuterMeasure_toReal_eq_sum_filter]
    let eCons : BitString n × (Fin m → BitString n) ≃ (Fin (m + 1) → BitString n) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ BitString n) p.1 p.2
        invFun := fun g ↦ (g 0, fun i ↦ g i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun g ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
    have hsum :
        (∑ zs ∈ univ.filter (fun zs : Fin (m + 1) → BitString n ↦
            ∀ i : Fin (m + 1), zs i ⬝ᵥ t = false),
          (((simonSampleDist f).bind fun first ↦
              (simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) first))
            zs).toReal) =
        ∑ first ∈ univ.filter (fun z : BitString n ↦ z ⬝ᵥ t = false),
          (simonSampleDist f first).toReal *
            ∑ rest ∈ univ.filter (fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t = false),
              (simonMultiSampleDist f m rest).toReal := by
      have hequiv :
          (∑ zs ∈ univ.filter (fun zs : Fin (m + 1) → BitString n ↦
              ∀ i : Fin (m + 1), zs i ⬝ᵥ t = false),
            (((simonSampleDist f).bind fun first ↦
                (simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) first))
              zs).toReal) =
          ∑ p : BitString n × (Fin m → BitString n),
            if p.1 ⬝ᵥ t = false ∧ ∀ i : Fin m, p.2 i ⬝ᵥ t = false then
              (((simonSampleDist f).bind fun first ↦
                  (simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) first))
                (Fin.cons (α := fun _ ↦ BitString n) p.1 p.2)).toReal
            else 0 := by
        rw [Finset.sum_filter]
        refine (Equiv.sum_comp eCons _).symm.trans ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change (if ∀ i : Fin (m + 1),
              Fin.cons (α := fun _ ↦ BitString n) p.1 p.2 i ⬝ᵥ t = false then _ else 0) = _
        have hiff : (∀ i : Fin (m + 1),
              Fin.cons (α := fun _ ↦ BitString n) p.1 p.2 i ⬝ᵥ t = false) ↔
            p.1 ⬝ᵥ t = false ∧ ∀ i : Fin m, p.2 i ⬝ᵥ t = false := by
          constructor
          · intro h; exact ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩
          · rintro ⟨h0, hs⟩ i; refine Fin.cases ?_ ?_ i <;> simp [h0, hs]
        by_cases hc : p.1 ⬝ᵥ t = false ∧ ∀ i : Fin m, p.2 i ⬝ᵥ t = false
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
        · rw [ite_eq_right (fun h ↦ hc (hiff.mp h)), ite_eq_right hc]
      have hpmf (first : BitString n) (rest : Fin m → BitString n) :
          (((simonSampleDist f).bind fun x ↦
              (simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) x))
            (Fin.cons (α := fun _ ↦ BitString n) first rest)).toReal =
            (simonSampleDist f first).toReal * (simonMultiSampleDist f m rest).toReal := by
        rw [PMF.bind_apply, tsum_eq_single first]
        · rw [PMF.map_apply, tsum_eq_single rest]
          · simp [ENNReal.toReal_mul]
          · intro rest' hne
            have hcons_ne : Fin.cons (α := fun _ ↦ BitString n) first rest ≠
                Fin.cons (α := fun _ ↦ BitString n) first rest' := fun h ↦
              hne (funext fun i ↦ by simpa using (congrFun h i.succ).symm)
            simp [hcons_ne]
        · intro x hx
          have h0 : ((simonMultiSampleDist f m).map (Fin.cons (α := fun _ ↦ BitString n) x))
              (Fin.cons (α := fun _ ↦ BitString n) first rest) = 0 := by
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
            intro rest' _
            have hcons_ne : Fin.cons (α := fun _ ↦ BitString n) first rest ≠
                Fin.cons (α := fun _ ↦ BitString n) x rest' := fun h ↦
              hx (by simpa using (congrFun h 0).symm)
            simp [hcons_ne]
          simp [h0]
      rw [hequiv, Fintype.sum_prod_type]
      simp_rw [hpmf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun first _ ↦ ?_
      by_cases h1 : first ⬝ᵥ t = false
      · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        by_cases h2 : ∀ i : Fin m, rest i ⬝ᵥ t = false
        · simp [h1, h2]
        · simp [h1, h2]
      · rw [ite_eq_right h1]
        refine Finset.sum_eq_zero fun rest _ ↦ ?_
        simp [h1]
    rw [hsum, ← Finset.sum_mul]
    have hone :
        (∑ z ∈ univ.filter (fun z : BitString n ↦ z ⬝ᵥ t = false),
          (simonSampleDist f z).toReal) = (1 + pseudoperiodProb f t) / 2 := by
      have h := simonSampleDist_ortho_prob_eq f t
      rw [toOuterMeasure_toReal_eq_sum_filter] at h
      exact h
    rw [toOuterMeasure_toReal_eq_sum_filter] at ih
    rw [hone, ih, pow_succ']

/-- **Theorem 4.1 (general `m` form, joint solver guarantee)**: if `f : {0, 1}^n → {0, 1}^n` has
period `a ≠ 0` and pseudoperiod factor `ε(f, a) ≤ p₀`, then `m` independent `QSAMPLE` copies
simultaneously recover `a` via `Cslib.Quantum.simonSolve` AND via our certified polynomial-time
solver `simonSolveBool` with probability at least `1 - 2^n * ((1 + p₀) / 2)^m`. -/
theorem approximate_promise_simons_general {n : ℕ} {f : BitString n → BitString n}
    {a : BitString n} (ha : a ≠ 0) (hper : ∀ x, f (x + a) = f x)
    {p₀ : ℝ} (hp₀ : pseudoperiodFactor f a ≤ p₀) (m : ℕ) :
    1 - (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ m ≤
      ((simonMultiSampleDist f m).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a ∧
          simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal := by
  set μ := simonMultiSampleDist f m
  let badT : Finset (BitString n) := univ.filter fun t ↦ t ≠ 0 ∧ t ≠ a
  let badSet : Finset (Fin m → BitString n) :=
    badT.biUnion fun t ↦ univ.filter fun zs ↦ ∀ i : Fin m, zs i ⬝ᵥ t = false
  let goodSet : Finset (Fin m → BitString n) :=
    univ.filter fun zs ↦
      Cslib.Quantum.simonSolve (Function.uncurry zs) = a ∧
        simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a
  -- Any `zs` in the support of `μ` that is not in `badSet` lies in `goodSet`.
  have hgood_of_support : ∀ zs : Fin m → BitString n,
      μ zs ≠ 0 → zs ∉ badSet → zs ∈ goodSet := by
    intro zs hμzs hnotbad
    have ha_ortho : ∀ i : Fin m, zs i ⬝ᵥ a = false := by
      intro i
      cases hval : zs i ⬝ᵥ a with
      | false => rfl
      | true =>
        exfalso
        apply hμzs
        simp only [μ, simonMultiSampleDist, Cslib.Probability.PMF.pi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (simonSampleDist_eq_zero_of_dot_true hper hval)
    have huniq : ∀ t : BitString n, (∀ i : Fin m, zs i ⬝ᵥ t = false) ↔ t = 0 ∨ t = a := by
      intro t
      constructor
      · intro ht
        by_contra hne
        push Not at hne
        exact hnotbad (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne.1, hne.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ zs, ht⟩⟩)
      · rintro (rfl | rfl)
        · intro i; simp [Bool.zero_eq_false]
        · exact ha_ortho
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ zs, ?_, ?_⟩
    · refine Cslib.Quantum.simonSolve_eq ?_
      intro w
      simpa [Function.curry_uncurry] using huniq w
    · refine simonSolveBool_eq ha _ ?_ ?_
      · intro z hz
        rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
        simp
      · intro w
        rw [← huniq w]
        constructor
        · intro hw i
          have hmem : List.ofFn (zs i) ∈ List.ofFn fun j : Fin m ↦ List.ofFn (zs j) :=
            List.mem_ofFn.mpr ⟨i, rfl⟩
          have hdot := hw _ hmem
          rwa [listDot_ofFn] at hdot
        · intro hw z hz
          rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
          rw [listDot_ofFn]
          exact hw i
  -- Bound the bad probability via union bound over `badT`.
  have hbad_le :
      (∑ zs ∈ badSet, (μ zs).toReal) ≤ (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ m := by
    have hbi :
        (∑ zs ∈ badSet, (μ zs).toReal) ≤
          ∑ t ∈ badT, ∑ zs ∈ univ.filter (fun zs : Fin m → BitString n ↦
              ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal := by
      have hbi_aux : ∀ S : Finset (BitString n),
          (∑ zs ∈ S.biUnion (fun t ↦ univ.filter fun zs : Fin m → BitString n ↦
              ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal) ≤
          ∑ t ∈ S, ∑ zs ∈ univ.filter (fun zs : Fin m → BitString n ↦
              ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | insert t₀ S' ht₀ ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ht₀]
          have hun : (∑ zs ∈ (univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t₀ = false) ∪
              S'.biUnion (fun t ↦ univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal) ≤
              (∑ zs ∈ univ.filter (fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t₀ = false), (μ zs).toReal) +
              (∑ zs ∈ S'.biUnion (fun t ↦ univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal) := by
            have h := Finset.sum_union_inter (s₁ := univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t₀ = false)
              (s₂ := S'.biUnion fun t ↦ univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t = false) (f := fun zs ↦ (μ zs).toReal)
            have hnn : 0 ≤ ∑ zs ∈ (univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t₀ = false) ∩
              S'.biUnion (fun t ↦ univ.filter fun zs : Fin m → BitString n ↦
                ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal :=
              Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
            linarith
          exact le_trans hun (add_le_add le_rfl ih)
      exact hbi_aux badT
    have hterm : ∀ t ∈ badT,
        (∑ zs ∈ univ.filter (fun zs : Fin m → BitString n ↦
            ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal) ≤
          ((1 + p₀) / 2) ^ m := by
      intro t ht
      simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have heq := simonMultiSampleDist_all_ortho_prob f m t
      rw [toOuterMeasure_toReal_eq_sum_filter] at heq
      rw [show (∑ zs ∈ univ.filter (fun zs : Fin m → BitString n ↦
              ∀ i : Fin m, zs i ⬝ᵥ t = false), (μ zs).toReal) =
            ((1 + pseudoperiodProb f t) / 2) ^ m from heq]
      have hpt : pseudoperiodProb f t ≤ p₀ :=
        le_trans (pseudoperiodProb_le_pseudoperiodFactor f ht.1 ht.2) hp₀
      have hnn : 0 ≤ (1 + pseudoperiodProb f t) / 2 := by
        have := pseudoperiodProb_nonneg f t
        linarith
      exact pow_le_pow_left₀ hnn (by linarith) m
    have hcardT : (badT.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : badT.card ≤ 2 ^ n := by
        calc badT.card ≤ Fintype.card (BitString n) := Finset.card_le_univ _
          _ = 2 ^ n := Cslib.BitString.card
      exact_mod_cast hnat
    have hp0_nn : 0 ≤ (1 + p₀) / 2 := by
      have := pseudoperiodFactor_nonneg f a
      linarith
    calc ∑ zs ∈ badSet, (μ zs).toReal
        ≤ ∑ t ∈ badT, ((1 + p₀) / 2) ^ m := le_trans hbi (Finset.sum_le_sum hterm)
      _ = (badT.card : ℝ) * ((1 + p₀) / 2) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ m :=
          mul_le_mul_of_nonneg_right hcardT (pow_nonneg hp0_nn m)
  -- Relate `goodSet` sum to `1 - badSet` sum.
  rw [toOuterMeasure_toReal_eq_sum_filter]
  have hsum_good :
      (∑ zs ∈ univ.filter (fun zs ↦ zs ∉ badSet), (μ zs).toReal) ≤
        ∑ zs ∈ goodSet, (μ zs).toReal := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun zs _ ↦ ?_
    by_cases hnb : zs ∉ badSet
    · rw [ite_eq_left hnb]
      by_cases hμ0 : μ zs = 0
      · rw [hμ0, ENNReal.toReal_zero]
        split_ifs <;> positivity
      · have hgm := (Finset.mem_filter.mp (hgood_of_support zs hμ0 hnb)).2
        rw [ite_eq_left hgm]
    · rw [ite_eq_right hnb]
      split_ifs <;> positivity
  have hcompl :
      (∑ zs ∈ univ.filter (fun zs ↦ zs ∉ badSet), (μ zs).toReal) +
        (∑ zs ∈ badSet, (μ zs).toReal) = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (univ : Finset (Fin m → BitString n))) (fun zs ↦ zs ∉ badSet) (fun zs ↦ (μ zs).toReal)
    have hnot : (univ.filter fun zs ↦ ¬zs ∉ badSet) = badSet := by ext zs; simp
    rw [hnot, Cslib.Probability.PMF.sum_toReal] at hsplit
    exact hsplit
  change 1 - (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ m ≤ ∑ zs ∈ goodSet, (μ zs).toReal
  linarith

/-- **Theorem 4.1** (`thm:approximate_promise_simons`, Kaplan et al. CRYPTO 2016 Theorem 1,
`main.tex:456-458`): if `f : {0, 1}^n → {0, 1}^n` has period `a ≠ 0` and pseudoperiod factor
`ε(f, a) ≤ p₀`, then Simon's algorithm with `c * n` `QSAMPLE` copies recovers `a` with
probability at least `1 - (2 * ((1 + p₀) / 2)^c)^n`. -/
theorem approximate_promise_simons {n : ℕ} {f : BitString n → BitString n}
    {a : BitString n} (ha : a ≠ 0) (hper : ∀ x, f (x + a) = f x)
    {p₀ : ℝ} (hp₀ : pseudoperiodFactor f a ≤ p₀) (c : ℕ) :
    1 - (2 * ((1 + p₀) / 2) ^ c) ^ n ≤
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a}).toReal := by
  have hgen := approximate_promise_simons_general ha hper hp₀ (c * n)
  have hpow : (2 * ((1 + p₀) / 2) ^ c) ^ n = (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ (c * n) := by
    rw [mul_pow, ← pow_mul]
  have hmono :
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a ∧
          simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal ≤
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun zs _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  linarith

/-- Certified polynomial-time post-processing version of **Theorem 4.1**: with `c * n` `QSAMPLE`
copies, `simonSolveBool` recovers `List.ofFn a` with probability at least
`1 - (2 * ((1 + p₀) / 2)^c)^n`. -/
theorem approximate_promise_simons_polyTime {n : ℕ} {f : BitString n → BitString n}
    {a : BitString n} (ha : a ≠ 0) (hper : ∀ x, f (x + a) = f x)
    {p₀ : ℝ} (hp₀ : pseudoperiodFactor f a ≤ p₀) (c : ℕ) :
    1 - (2 * ((1 + p₀) / 2) ^ c) ^ n ≤
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal := by
  have hgen := approximate_promise_simons_general ha hper hp₀ (c * n)
  have hpow : (2 * ((1 + p₀) / 2) ^ c) ^ n = (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ (c * n) := by
    rw [mul_pow, ← pow_mul]
  have hmono :
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a ∧
          simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal ≤
      ((simonMultiSampleDist f (c * n)).toOuterMeasure
        {zs | simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun zs _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.2 h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  linarith

/-! ### PAS Distribution Class and Exact 2-Query Generator (Theorem 4.2 Upper Bound) -/

/-- The distribution class `𝒞_g = {D_{f_a} | a ∈ {0, 1}^n \ {0}}` of Section 4.2
(`main.tex:459-464`), consisting of the `2^n - 1` distributions induced by the PAS functions
`f_a(x) = g(x) + g(x + a)`. -/
def pasConceptClass {n : ℕ} (g : BitString n → BitString n) :
    Set (PMF (BitString n × BitString n)) :=
  {D | ∃ a : BitString n, a ≠ 0 ∧ D = inducedDist (pasFun g a)}

/-- The exact 2-query classical generator `GEN(g, â)` (`main.tex:474`): sample `x ∼ U({0, 1}^n)`,
query `g` on `x` and `x + â`, and output `(x, g(x) + g(x + â))`. Crucially, it requires no
further access to the example oracle for `f`. -/
noncomputable def pasGenerator {n : ℕ} (g : BitString n → BitString n) (aHat : BitString n) :
    PMF (BitString n × BitString n) :=
  (PMF.uniformOfFintype (BitString n)).map fun x ↦ (x, pasFun g aHat x)

/-- Convert a raw bit list `List Bool` into an `n`-bit string (zero-padded). -/
private def wordToBitString (n : ℕ) (w : List Bool) : BitString n :=
  fun i ↦ w.getD i.1 false

private theorem wordToBitString_ofFn {n : ℕ} (a : BitString n) :
    wordToBitString n (List.ofFn a) = a := by
  funext i
  simp [wordToBitString, List.getD]

/-- Word-parameterized generator taking the raw `List Bool` output of `simonSolveBool`. -/
noncomputable def pasGeneratorWord {n : ℕ} (g : BitString n → BitString n) (aHat : List Bool) :
    PMF (BitString n × BitString n) :=
  pasGenerator g (wordToBitString n aHat)

/-- `pasGenerator g a` equals the exact target distribution `inducedDist (pasFun g a)`. -/
theorem pasGenerator_eq_inducedDist {n : ℕ} (g : BitString n → BitString n) (a : BitString n) :
    pasGenerator g a = inducedDist (pasFun g a) := by
  ext ⟨x, y⟩
  rw [inducedDist_apply]
  unfold pasGenerator
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
  · intro x' hx'
    simp [hx'.symm]

/-- When `â = a`, `pasGenerator g â` has zero total variation distance from `D_{f_a}`. -/
theorem tvDistPMF_pasGenerator_self {n : ℕ} (g : BitString n → BitString n) (a : BitString n) :
    tvDistPMF (inducedDist (pasFun g a)) (pasGenerator g a) = 0 := by
  rw [pasGenerator_eq_inducedDist, tvDistPMF_self]

/-- **Upper bound of Theorem 4.2 (`QSAMPLE` PAC-GEN learnability with arbitrary confidence `2⁻ˢ`)**:
for every `n ≥ 10`, every good base function `g ∈ goodPASBase n`, every confidence parameter `s`,
every `ε ≥ 0`, and every nonzero period `a ∈ {0, 1}^n \ {0}`, the quantum learner using
`3 * (n + s)` `QSAMPLE(D_{f_a})` copies followed by certified polynomial-time `simonSolveBool`
and the `2`-query classical generator `pasGeneratorWord g` achieves exact TV distance `0 ≤ ε`
with failure probability at most `2⁻ˢ`. -/
theorem qsample_pac_gen_upper_bound {n : ℕ} (hn : 10 ≤ n) {g : BitString n → BitString n}
    (hg : g ∈ goodPASBase n) (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {a : BitString n} (ha : a ≠ 0) :
    1 - (2⁻¹ : ℝ) ^ s ≤
      ((simonMultiSampleDist (pasFun g a) (3 * (n + s))).toOuterMeasure
        {zs | tvDistPMF (inducedDist (pasFun g a))
          (pasGeneratorWord g (simonSolveBool n
            (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε}).toReal := by
  have hp₀ : pseudoperiodFactor (pasFun g a) a ≤ 1 / 2 :=
    pseudoperiodFactor_le_half_of_goodPASBase hn hg ha
  have hgen := approximate_promise_simons_general ha (pasFun_periodic g a) hp₀ (3 * (n + s))
  have hbound : (2 : ℝ) ^ n * ((1 + (1 / 2 : ℝ)) / 2) ^ (3 * (n + s)) ≤ (2⁻¹ : ℝ) ^ s := by
    have h34 : ((1 + (1 / 2 : ℝ)) / 2) = (3 / 4 : ℝ) := by norm_num
    rw [h34, pow_mul]
    have hcube : (3 / 4 : ℝ) ^ 3 ≤ 2⁻¹ := by norm_num
    calc (2 : ℝ) ^ n * ((3 / 4 : ℝ) ^ 3) ^ (n + s)
        ≤ (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ (n + s) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcube (n + s)) (by positivity)
      _ = (2⁻¹ : ℝ) ^ s := by
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
            one_pow, one_mul]
  have hmono :
      ((simonMultiSampleDist (pasFun g a) (3 * (n + s))).toOuterMeasure
        {zs | Cslib.Quantum.simonSolve (Function.uncurry zs) = a ∧
          simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal ≤
      ((simonMultiSampleDist (pasFun g a) (3 * (n + s))).toOuterMeasure
        {zs | tvDistPMF (inducedDist (pasFun g a))
          (pasGeneratorWord g (simonSolveBool n
            (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun zs _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      rw [h1.2, pasGeneratorWord, wordToBitString_ofFn, tvDistPMF_pasGenerator_self]
      exact hε
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  linarith

/-- Linear-sample (`3 * n` `QSAMPLE` copies) form of the Theorem 4.2 upper bound
(`main.tex:474, 495`): for `n ≥ 10`, `g ∈ goodPASBase n`, `ε ≥ 0`, and `a ≠ 0`, `3 * n` quantum
examples suffice to generate `D_{f_a}` exactly with probability at least `1 - (27 / 32)^n`. -/
theorem qsample_pac_gen_linear_samples {n : ℕ} (hn : 10 ≤ n) {g : BitString n → BitString n}
    (hg : g ∈ goodPASBase n) {ε : ℝ} (hε : 0 ≤ ε) {a : BitString n} (ha : a ≠ 0) :
    1 - (27 / 32 : ℝ) ^ n ≤
      ((simonMultiSampleDist (pasFun g a) (3 * n)).toOuterMeasure
        {zs | tvDistPMF (inducedDist (pasFun g a))
          (pasGeneratorWord g (simonSolveBool n
            (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε}).toReal := by
  have hp₀ : pseudoperiodFactor (pasFun g a) a ≤ 1 / 2 :=
    pseudoperiodFactor_le_half_of_goodPASBase hn hg ha
  have hsim := approximate_promise_simons_polyTime ha (pasFun_periodic g a) hp₀ 3
  have hnum : (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 3) = (27 / 32 : ℝ) := by norm_num
  rw [hnum] at hsim
  have hmono :
      ((simonMultiSampleDist (pasFun g a) (3 * n)).toOuterMeasure
        {zs | simonSolveBool n (List.ofFn fun i ↦ List.ofFn (zs i)) = List.ofFn a}).toReal ≤
      ((simonMultiSampleDist (pasFun g a) (3 * n)).toOuterMeasure
        {zs | tvDistPMF (inducedDist (pasFun g a))
          (pasGeneratorWord g (simonSolveBool n
            (List.ofFn fun i ↦ List.ofFn (zs i)))) ≤ ε}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun zs _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      rw [h1, pasGeneratorWord, wordToBitString_ofFn, tvDistPMF_pasGenerator_self]
      exact hε
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  linarith

end Papers.arxiv_2608_11648

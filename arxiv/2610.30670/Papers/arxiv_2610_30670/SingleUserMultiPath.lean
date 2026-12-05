module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2610_30670.SingleUser

import PaperLib.Analysis.DirichletGroup.Polynomial
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Multi-Path Single-User Channel Gain Periodicity and Quantized Search Reduction

Formalizes the multi-path (`L_n > 2`) single-user PASS periodicity analysis, quantized virtual AoD
minimal period characterization, and reduced small-timescale search interval under standard Lean
axioms:

1. Squared-modulus centered multi-path gain `multiPathGain` (Eq. 29) and equivalence with
   `channelGain`.
2. Double-sum complex expansion, periodicity sufficiency, and Dirichlet-polynomial periodicity
   necessity (Eq. 30), using `DirichletPolynomial.linearIndependent_expChar` both for
   frequency-grouped sums and pairwise-distinct off-diagonal virtual AoD differences.
3. Quantized virtual AoDs `quantizedVirtAoD`, adjacent index differences, maximal common factor
   `μ_n`, and minimal period `quantizedPeriod` `τ_n = η_n^0 λ / (2 μ_n)` (Eq. 31).
4. Reduced periodic search interval `reducedSmallRegion` (Eq. 32), periodic value-preservation,
   and global maximizer attainment over `smallRegion`, together with a non-degenerate `L = 4`
   intended-domain witness.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section III-A-3 (`Multiple-Path Case`), Eqs. (29)--(32).

## Formalization notes

None. Note that Eq. (30) implicitly assumes nonzero path coefficients and non-colliding
off-diagonal virtual AoD differences (or non-canceling grouped frequency coefficients) for the
individual-frequency necessity implication; both the frequency-grouped and distinct-frequency
necessity theorems are proved explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex

/-! ### 1. Multi-Path Squared-Modulus Form (Eq. 29) and Double-Sum Expansion (Eq. 30) -/

/-- Centered multi-path channel gain `G_n(x̃_n) = ρ_n² |∑_l (b_n^l)^* exp(j 2π/λ ϑ_n^l x̃_n)|²`
in `x̃_n = x_n - x_n^∘` (Eq. 29). -/
def multiPathGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) : ℝ :=
  p.powerScale n ^ 2 *
    ‖∑ l : Fin (p.numPaths 0 n),
      star (r.pathResp 0 n l) *
        Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * virtAoD r n l * xtilde : ℝ) : ℂ))‖ ^ 2

theorem multiPathGain_def {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) :
    multiPathGain p r n xtilde =
      p.powerScale n ^ 2 *
        ‖∑ l : Fin (p.numPaths 0 n),
          star (r.pathResp 0 n l) *
            Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoD r n l * xtilde : ℝ) : ℂ))‖ ^ 2 := by
  rw [multiPathGain]

theorem multiPathGain_nonneg {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) :
    0 ≤ multiPathGain p r n xtilde := by
  rw [multiPathGain_def]; positivity

theorem continuous_multiPathGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) :
    Continuous (multiPathGain p r n) := by
  have hfn :
      multiPathGain p r n = fun xtilde : ℝ ↦
        p.powerScale n ^ 2 *
          ‖∑ l : Fin (p.numPaths 0 n),
            star (r.pathResp 0 n l) *
              Complex.exp (Complex.I *
                ((2 * Real.pi / p.wavelength * virtAoD r n l * xtilde : ℝ) : ℂ))‖ ^ 2 := by
    funext xtilde; exact multiPathGain_def p r n xtilde
  rw [hfn]; fun_prop

/-- Agreement of `multiPathGain` with `channelGain` under `x̃_n = x_n - x_n^∘` (Eq. 29). -/
theorem multiPathGain_eq_channelGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N) (xn : ℝ) :
    multiPathGain p r n (xn - x₀ n) = channelGain p r x₀ 0 n xn := by
  rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp, sq_abs,
    multiPathGain_def]
  congr 3
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [phaseVec_apply, virtAoD_def]
  congr 2; push_cast; ring

theorem channelGain_eq_multiPathGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N) (xtilde : ℝ) :
    channelGain p r x₀ 0 n (xtilde + x₀ n) = multiPathGain p r n xtilde := by
  simpa [add_sub_cancel_right] using (multiPathGain_eq_channelGain p r x₀ n (xtilde + x₀ n)).symm

/-- Cosine-sum representation of `multiPathGain` (Eq. 16 in centered coordinates). -/
theorem multiPathGain_eq_cos_sum {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) :
    multiPathGain p r n xtilde =
      gainConstA p r n +
        p.powerScale n ^ 2 *
          ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with i < j,
            2 * ‖pathCross r n i j‖ *
              Real.cos (2 * Real.pi / p.wavelength * xtilde * virtAoDDiff r n i j +
                Complex.arg (pathCross r n i j)) := by
  have h1 := multiPathGain_eq_channelGain p r (fun _ ↦ 0) n xtilde
  have h2 := channelGain_eq_cos_sum p r (fun _ ↦ 0) n xtilde
  simpa only [sub_zero] using h1.trans h2

/-- Complex-valued double-sum expansion of `multiPathGain` (Eq. 30, line 2). -/
theorem ofReal_multiPathGain_eq_double_sum {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) :
    (multiPathGain p r n xtilde : ℂ) =
      (p.powerScale n : ℂ) ^ 2 *
        ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
          pathCross r n i j *
            Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ)) := by
  rw [multiPathGain_def]
  set S : ℂ := ∑ l : Fin (p.numPaths 0 n), star (r.pathResp 0 n l) *
    Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * virtAoD r n l * xtilde : ℝ) : ℂ))
  have hS : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstar : star S = ∑ i : Fin (p.numPaths 0 n), r.pathResp 0 n i * Complex.exp (-Complex.I *
      ((2 * Real.pi / p.wavelength * virtAoD r n i * xtilde : ℝ) : ℂ)) := by
    simp only [S, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hS, hstar, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pathCross_def, virtAoDDiff_def]
  calc
    r.pathResp 0 n i *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / p.wavelength * virtAoD r n i * xtilde : ℝ) : ℂ)) *
        (star (r.pathResp 0 n j) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoD r n j * xtilde : ℝ) : ℂ)))
      = (r.pathResp 0 n i * star (r.pathResp 0 n j)) *
          (Complex.exp (-Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoD r n i * xtilde : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoD r n j * xtilde : ℝ) : ℂ))) := by ring
    _ = (r.pathResp 0 n i * star (r.pathResp 0 n j)) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * (virtAoD r n j - virtAoD r n i) * xtilde : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Real-part double-sum expansion of `multiPathGain` (Eq. 30, lines 1--2). -/
theorem multiPathGain_eq_re_double_sum {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde : ℝ) :
    multiPathGain p r n xtilde =
      ((p.powerScale n : ℂ) ^ 2 *
        ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
          pathCross r n i j *
            Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ))).re := by
  simpa only [Complex.ofReal_re] using
    congrArg Complex.re (ofReal_multiPathGain_eq_double_sum p r n xtilde)

/-! ### 2. Periodicity Characterization (Eq. 30) -/

private theorem double_sum_sub_shift {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde τ : ℝ) :
    (∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
        pathCross r n i j * Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ))) -
      (∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
        pathCross r n i j * Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * (xtilde + τ) : ℝ) : ℂ))) =
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
        pathCross r n i j *
          (1 - Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * (xtilde + τ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private theorem double_sum_diff_eq_offDiag {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (xtilde τ : ℝ) :
    (∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
        pathCross r n i j *
          (1 - Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ))) =
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with j ≠ i,
        pathCross r n i j *
          (1 - Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≠ i)]
  have hdiag :
      (∑ j : Fin (p.numPaths 0 n) with ¬j ≠ i,
          pathCross r n i j *
            (1 - Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ))) *
            Complex.exp (Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j = i := not_not.mp (Finset.mem_filter.mp hj).2
    subst hji; simp [virtAoDDiff_self]
  rw [hdiag, add_zero]

/-- Equivalence between shift invariance of `multiPathGain` and vanishing of the off-diagonal
exponential difference sum (Eq. 30, lines 1--3). -/
theorem multiPathGain_shift_eq_iff_offDiag_sum_eq_zero {N K : ℕ} [NeZero K]
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hρ : p.powerScale n ≠ 0) (xtilde τ : ℝ) :
    multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde ↔
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with j ≠ i,
        pathCross r n i j *
          (1 - Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * τ : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ)) = 0 := by
  have hρ2 : (p.powerScale n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hρ)
  rw [← Complex.ofReal_inj, eq_comm, ← sub_eq_zero,
    ofReal_multiPathGain_eq_double_sum p r n xtilde,
    ofReal_multiPathGain_eq_double_sum p r n (xtilde + τ), ← mul_sub, mul_eq_zero,
    or_iff_right hρ2, double_sum_sub_shift, double_sum_diff_eq_offDiag]

/-- Sufficiency of the integer phase-ratio condition `ϑ_n^{i,j} τ / λ ∈ ℤ` for periodicity of
`multiPathGain` (Eq. 30, line 4 → line 1). -/
theorem multiPathGain_periodic_of_int_ratio {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (τ : ℝ)
    (hint : ∀ i j : Fin (p.numPaths 0 n),
      ∃ z : ℤ, virtAoDDiff r n i j * τ / p.wavelength = (z : ℝ)) :
    ∀ xtilde : ℝ, multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde := by
  intro xtilde
  rw [← Complex.ofReal_inj, ofReal_multiPathGain_eq_double_sum,
    ofReal_multiPathGain_eq_double_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  by_cases hlam : p.wavelength = 0
  · simp [hlam]
  · rcases hint i j with ⟨z, hz⟩
    have hτ : virtAoDDiff r n i j * τ = (z : ℝ) * p.wavelength := (div_eq_iff hlam).mp hz
    have hreal :
        2 * Real.pi / p.wavelength * virtAoDDiff r n i j * (xtilde + τ) =
          2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde +
            (z : ℝ) * (2 * Real.pi) := by
      calc
        2 * Real.pi / p.wavelength * virtAoDDiff r n i j * (xtilde + τ)
          = 2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde +
              2 * Real.pi / p.wavelength * (virtAoDDiff r n i j * τ) := by ring
        _ = 2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde +
              (z : ℝ) * (2 * Real.pi) := by rw [hτ]; field_simp [hlam]
    have hexp_arg :
        Complex.I *
            ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * (xtilde + τ) : ℝ) : ℂ) =
          Complex.I *
              ((2 * Real.pi / p.wavelength * virtAoDDiff r n i j * xtilde : ℝ) : ℂ) +
            (z : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hreal]; push_cast; ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Sum of path cross-products `b_n^{i,j}` sharing a given virtual AoD difference `δ`. -/
def freqGroupedCross {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (δ : ℝ) : ℂ :=
  ∑ i : Fin (L 0 n), ∑ j : Fin (L 0 n) with virtAoDDiff r n i j = δ, pathCross r n i j

theorem freqGroupedCross_def {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (δ : ℝ) :
    freqGroupedCross r n δ =
      ∑ i : Fin (L 0 n), ∑ j : Fin (L 0 n) with virtAoDDiff r n i j = δ, pathCross r n i j := by
  rw [freqGroupedCross]

/-- Frequency-grouped necessity for Eq. (30): whenever `multiPathGain` is `τ`-periodic and
`0 < ρ_n`, `λ ≠ 0`, every frequency difference `δ` with nonzero grouped coefficient satisfies
`δ τ / λ ∈ ℤ` (proved via `DirichletPolynomial.linearIndependent_expChar`). -/
theorem int_ratio_of_multiPathGain_periodic_grouped {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (τ : ℝ)
    (hρ : 0 < p.powerScale n) (hlam : p.wavelength ≠ 0)
    (hper : ∀ xtilde : ℝ, multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde)
    {δ : ℝ} (hδ : freqGroupedCross r n δ ≠ 0) :
    ∃ z : ℤ, δ * τ / p.wavelength = (z : ℝ) := by
  let S : Finset ℝ :=
    Finset.univ.image fun q : Fin (p.numPaths 0 n) × Fin (p.numPaths 0 n) ↦
      virtAoDDiff r n q.1 q.2
  have hδ_mem : δ ∈ S := by
    by_contra hnot
    apply hδ
    rw [freqGroupedCross_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    exact absurd ((Finset.mem_filter.mp hj).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
      hnot
  let ω : ℝ → ℝ := fun u ↦ -(2 * Real.pi / p.wavelength * u)
  have hω_inj : Function.Injective ω := fun u₁ u₂ hu ↦ by
    have hc : 2 * Real.pi / p.wavelength ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam
    exact mul_left_cancel₀ hc (neg_inj.mp hu)
  let coeff : ℝ → ℂ := fun u ↦
    freqGroupedCross r n u *
      (1 - Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * u * τ : ℝ) : ℂ)))
  have hlin : (∑ u ∈ S, coeff u • DirichletPolynomial.expChar (ω u)) = 0 := by
    ext xtilde
    rw [FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum, Finset.sum_apply]
    let g : ℝ → ℂ := fun u ↦
      (1 - Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * u * τ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * u * xtilde : ℝ) : ℂ))
    have hpt :
        (∑ u ∈ S, (coeff u • DirichletPolynomial.expChar (ω u)) xtilde) =
          ∑ u ∈ S, freqGroupedCross r n u * g u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_apply, smul_eq_mul, DirichletPolynomial.expChar_apply]
      have hexp :
          Complex.exp (-(((ω u : ℝ) : ℂ) * (xtilde : ℂ) * Complex.I)) =
            Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * u * xtilde : ℝ) : ℂ)) := by
        dsimp only [ω]; congr 1; push_cast; ring
      dsimp only [coeff, g]; rw [hexp, mul_assoc]
    have hswap :
        (∑ u ∈ S, freqGroupedCross r n u * g u) =
          ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
            pathCross r n i j * g (virtAoDDiff r n i j) := by
      simp_rw [freqGroupedCross_def, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hite :
          (∑ u ∈ S, if virtAoDDiff r n i j = u then pathCross r n i j * g u else 0) =
            ∑ u ∈ S, if u = virtAoDDiff r n i j then pathCross r n i j * g u else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rfl
      rw [hite, Finset.sum_ite_eq' S (virtAoDDiff r n i j),
        ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))]
    have hsum :
        (∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
            pathCross r n i j * g (virtAoDDiff r n i j)) =
          ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with j ≠ i,
            pathCross r n i j * g (virtAoDDiff r n i j) := by
      simpa [g, mul_assoc] using double_sum_diff_eq_offDiag p r n xtilde τ
    rw [hpt, hswap, hsum]
    simpa [g, mul_assoc] using
      (multiPathGain_shift_eq_iff_offDiag_sum_eq_zero p r n (ne_of_gt hρ) xtilde τ).mp
        (hper xtilde)
  have hcoeff0 : coeff δ = 0 :=
    linearIndependent_iff'.mp (DirichletPolynomial.linearIndependent_expChar hω_inj) S coeff hlin
      δ hδ_mem
  have hexp1 :
      Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * δ * τ : ℝ) : ℂ)) = 1 := by
    dsimp only [coeff] at hcoeff0
    rcases mul_eq_zero.mp hcoeff0 with hbad | hsub
    · exact absurd hbad hδ
    · exact (sub_eq_zero.mp hsub).symm
  rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have him := congrArg Complex.im hz
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add] at him
  have him' : 2 * Real.pi * (δ * τ / p.wavelength) = 2 * Real.pi * (z : ℝ) := by
    linear_combination him
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) him'

/-- Distinct off-diagonal frequency necessity for Eq. (30) (line 1 → line 4): under `0 < ρ_n`,
`λ ≠ 0`, nonzero path coefficients `b_n^l ≠ 0`, and pairwise-distinct off-diagonal virtual AoD
differences `ϑ_n^{i,j}`, `τ`-periodicity of `multiPathGain` implies `ϑ_n^{i,j} τ / λ ∈ ℤ` for
all `i, j`. -/
theorem int_ratio_of_multiPathGain_periodic {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (τ : ℝ)
    (hρ : 0 < p.powerScale n) (hlam : p.wavelength ≠ 0)
    (hb : ∀ l : Fin (p.numPaths 0 n), r.pathResp 0 n l ≠ 0)
    (hdistinct : ∀ i₁ j₁ i₂ j₂ : Fin (p.numPaths 0 n),
      i₁ ≠ j₁ → i₂ ≠ j₂ → virtAoDDiff r n i₁ j₁ = virtAoDDiff r n i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂)
    (hper : ∀ xtilde : ℝ, multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde) :
    ∀ i j : Fin (p.numPaths 0 n), ∃ z : ℤ, virtAoDDiff r n i j * τ / p.wavelength = (z : ℝ) := by
  intro i j
  by_cases hij : i = j
  · subst hij; exact ⟨0, by simp [virtAoDDiff_self]⟩
  · have hdiff_ne : virtAoDDiff r n i j ≠ 0 := fun h0 ↦
      hij (hdistinct j i i j (Ne.symm hij) hij (by rw [virtAoDDiff_swap, h0, neg_zero])).1.symm
    have hgrp : freqGroupedCross r n (virtAoDDiff r n i j) = pathCross r n i j := by
      rw [freqGroupedCross_def, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · intro j' hj' hne
          have hjf := Finset.mem_filter.mp hj'
          have hij' : i ≠ j' := fun h ↦
            hdiff_ne (by subst h; simpa [virtAoDDiff_self] using hjf.2.symm)
          exact absurd (hdistinct i j' i j hij' hij hjf.2).2 hne
        · intro hnot; exact False.elim (hnot (by simp))
      · intro i' _ hne
        refine Finset.sum_eq_zero fun j' hj' ↦ ?_
        have hjf := Finset.mem_filter.mp hj'
        have hij' : i' ≠ j' := fun h ↦
          hdiff_ne (by subst h; simpa [virtAoDDiff_self] using hjf.2.symm)
        exact absurd (hdistinct i' j' i j hij' hij hjf.2).1 hne
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hcross_ne : pathCross r n i j ≠ 0 := by
      rw [pathCross_def]; exact mul_ne_zero (hb i) (star_ne_zero.mpr (hb j))
    exact int_ratio_of_multiPathGain_periodic_grouped p r n τ hρ hlam hper (by rwa [hgrp])

/-- Full iff periodicity characterization for Eq. (30) under nonzero path coefficients and
pairwise-distinct off-diagonal virtual AoD differences. -/
theorem multiPathGain_periodic_iff_int_ratio {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (τ : ℝ)
    (hρ : 0 < p.powerScale n) (hlam : p.wavelength ≠ 0)
    (hb : ∀ l : Fin (p.numPaths 0 n), r.pathResp 0 n l ≠ 0)
    (hdistinct : ∀ i₁ j₁ i₂ j₂ : Fin (p.numPaths 0 n),
      i₁ ≠ j₁ → i₂ ≠ j₂ → virtAoDDiff r n i₁ j₁ = virtAoDDiff r n i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂) :
    (∀ xtilde : ℝ, multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde) ↔
      ∀ i j : Fin (p.numPaths 0 n), ∃ z : ℤ, virtAoDDiff r n i j * τ / p.wavelength = (z : ℝ) :=
  ⟨int_ratio_of_multiPathGain_periodic p r n τ hρ hlam hb hdistinct,
    multiPathGain_periodic_of_int_ratio p r n τ⟩

/-! ### 3. Quantized Virtual AoDs and Minimal Period `τ_n` (Eq. 31) -/

/-- Quantized virtual AoD `-1 + (2 η - 1) / η₀` with resolution `η₀` for `1 ≤ η ≤ η₀` (Sec. III-A-3,
preceding Eq. 31). -/
def quantizedVirtAoD (η₀ η : ℕ) : ℝ :=
  -1 + (2 * (η : ℝ) - 1) / (η₀ : ℝ)

theorem quantizedVirtAoD_def (η₀ η : ℕ) :
    quantizedVirtAoD η₀ η = -1 + (2 * (η : ℝ) - 1) / (η₀ : ℝ) := by
  rw [quantizedVirtAoD]

theorem quantizedVirtAoD_mem_Icc {η₀ η : ℕ} (hη₀ : 0 < η₀) (h1 : 1 ≤ η) (h2 : η ≤ η₀) :
    quantizedVirtAoD η₀ η ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [quantizedVirtAoD_def, Set.mem_Icc]
  have hη₀_pos : (0 : ℝ) < (η₀ : ℝ) := by exact_mod_cast hη₀
  have hη1 : (1 : ℝ) ≤ (η : ℝ) := by exact_mod_cast h1
  have hη2 : (η : ℝ) ≤ (η₀ : ℝ) := by exact_mod_cast h2
  constructor
  · have : 0 ≤ (2 * (η : ℝ) - 1) / (η₀ : ℝ) := div_nonneg (by linarith) hη₀_pos.le
    linarith
  · have : (2 * (η : ℝ) - 1) / (η₀ : ℝ) ≤ 2 := (div_le_iff₀ hη₀_pos).mpr (by linarith)
    linarith

theorem quantizedVirtAoD_sub {η₀ : ℕ} (hη₀ : η₀ ≠ 0) (η₁ η₂ : ℕ) :
    quantizedVirtAoD η₀ η₂ - quantizedVirtAoD η₀ η₁ = 2 * ((η₂ : ℝ) - (η₁ : ℝ)) / (η₀ : ℝ) := by
  rw [quantizedVirtAoD_def, quantizedVirtAoD_def]
  have hη₀_ne : (η₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη₀
  field_simp [hη₀_ne]; ring

theorem quantizedVirtAoD_mono {η₀ : ℕ} (hη₀ : 0 < η₀) : Monotone (quantizedVirtAoD η₀) := by
  intro a b hab
  rw [quantizedVirtAoD_def, quantizedVirtAoD_def]
  have hη₀_pos : (0 : ℝ) < (η₀ : ℝ) := by exact_mod_cast hη₀
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith [div_le_div_of_nonneg_right (by linarith : 2 * (a : ℝ) - 1 ≤ 2 * (b : ℝ) - 1)
    hη₀_pos.le]

/-- Adjacent quantized index difference `Δ_n^l = η_n^{l+1} - η_n^l` for `l : Fin (L - 1)`. -/
def quantizedIndexDiff {L : ℕ} (η : Fin L → ℕ) (l : Fin (L - 1)) : ℕ :=
  η ⟨l.1 + 1, by omega⟩ - η ⟨l.1, by omega⟩

theorem quantizedIndexDiff_def {L : ℕ} (η : Fin L → ℕ) (l : Fin (L - 1)) :
    quantizedIndexDiff η l = η ⟨l.1 + 1, by omega⟩ - η ⟨l.1, by omega⟩ := by
  rw [quantizedIndexDiff]

/-- Adjacent quantized virtual AoD difference `ϑ_n^{l+1} - ϑ_n^l = 2 Δ_n^l / η_n^0`. -/
theorem quantizedVirtAoD_succ_sub {L : ℕ} {η₀ : ℕ} (hη₀ : η₀ ≠ 0) {η : Fin L → ℕ}
    (hη : Monotone η) (l : Fin (L - 1)) :
    quantizedVirtAoD η₀ (η ⟨l.1 + 1, by omega⟩) - quantizedVirtAoD η₀ (η ⟨l.1, by omega⟩) =
      2 * (quantizedIndexDiff η l : ℝ) / (η₀ : ℝ) := by
  rw [quantizedVirtAoD_sub hη₀, quantizedIndexDiff_def,
    Nat.cast_sub (hη (Fin.mk_le_mk.mpr (Nat.le_succ l.1)))]

/-- Maximal common factor `μ_n = gcd {Δ_n^l}_{l=1}^{L_n - 1}` (Eq. 31). -/
def quantizedMaxCommonFactor {L : ℕ} (η : Fin L → ℕ) : ℕ :=
  Finset.univ.gcd (quantizedIndexDiff η)

theorem quantizedMaxCommonFactor_def {L : ℕ} (η : Fin L → ℕ) :
    quantizedMaxCommonFactor η = Finset.univ.gcd (quantizedIndexDiff η) := by
  rw [quantizedMaxCommonFactor]

theorem quantizedMaxCommonFactor_dvd {L : ℕ} (η : Fin L → ℕ) (l : Fin (L - 1)) :
    quantizedMaxCommonFactor η ∣ quantizedIndexDiff η l := by
  rw [quantizedMaxCommonFactor_def]; exact Finset.gcd_dvd (Finset.mem_univ l)

theorem two_le_of_quantizedMaxCommonFactor_pos {L : ℕ} {η : Fin L → ℕ}
    (hμ : 0 < quantizedMaxCommonFactor η) : 2 ≤ L := by
  by_contra hlt
  have hempty : (Finset.univ : Finset (Fin (L - 1))) = ∅ := by
    ext l; exact absurd (by omega : l.1 < 0) (Nat.not_lt_zero _)
  rw [quantizedMaxCommonFactor_def, hempty, Finset.gcd_empty] at hμ
  exact lt_irrefl 0 hμ

/-- Under `Monotone η`, `0 < μ_n` holds if and only if not all quantized AoDs are equal. -/
theorem quantizedMaxCommonFactor_pos_iff {L : ℕ} {η : Fin L → ℕ} (hη : Monotone η) :
    0 < quantizedMaxCommonFactor η ↔ ∃ i j : Fin L, η i ≠ η j := by
  rw [Nat.pos_iff_ne_zero, quantizedMaxCommonFactor_def, ne_eq, Finset.gcd_eq_zero_iff]
  constructor
  · intro hnot; push Not at hnot; rcases hnot with ⟨l, _, hl⟩
    rw [quantizedIndexDiff_def] at hl
    exact ⟨⟨l.1 + 1, by omega⟩, ⟨l.1, by omega⟩, by omega⟩
  · rintro ⟨i, j, hij⟩ hall
    have hall0 : ∀ l : Fin (L - 1), η ⟨l.1 + 1, by omega⟩ = η ⟨l.1, by omega⟩ := fun l ↦ by
      have h0 := hall l (Finset.mem_univ l)
      rw [quantizedIndexDiff_def] at h0
      have hle : η ⟨l.1, by omega⟩ ≤ η ⟨l.1 + 1, by omega⟩ :=
        hη (Fin.mk_le_mk.mpr (Nat.le_succ l.1))
      omega
    have hconst : ∀ m : ℕ, (hm : m < L) → η ⟨m, hm⟩ = η ⟨0, by omega⟩ := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (hall0 ⟨m, by omega⟩).trans (ih (by omega))
    exact hij ((hconst i.1 i.2).trans (hconst j.1 j.2).symm)

/-- Candidate minimal period `τ_n = η_n^0 λ / (2 μ_n)` for quantized virtual AoDs (Eq. 31). -/
def quantizedPeriod (η₀ μ : ℕ) (lam : ℝ) : ℝ :=
  (η₀ : ℝ) * lam / (2 * (μ : ℝ))

theorem quantizedPeriod_def (η₀ μ : ℕ) (lam : ℝ) :
    quantizedPeriod η₀ μ lam = (η₀ : ℝ) * lam / (2 * (μ : ℝ)) := by
  rw [quantizedPeriod]

theorem quantizedPeriod_pos {η₀ μ : ℕ} (hη₀ : 0 < η₀) (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam) :
    0 < quantizedPeriod η₀ μ lam := by
  rw [quantizedPeriod_def]; positivity

private theorem quantizedMaxCommonFactor_dvd_sub {L : ℕ} {η : Fin L → ℕ} (hη : Monotone η)
    (i j : Fin L) : (quantizedMaxCommonFactor η : ℤ) ∣ (η j : ℤ) - (η i : ℤ) := by
  have hle_case : ∀ a b : Fin L, a ≤ b →
      (quantizedMaxCommonFactor η : ℤ) ∣ (η b : ℤ) - (η a : ℤ) := by
    intro a b hab
    have hrec : ∀ m : ℕ, a.1 ≤ m → ∀ hm : m < L,
        (quantizedMaxCommonFactor η : ℤ) ∣ (η ⟨m, hm⟩ : ℤ) - (η a : ℤ) := by
      intro m ham
      induction m, ham using Nat.le_induction with
      | base =>
        intro hm
        rw [show (⟨a.1, hm⟩ : Fin L) = a from Fin.ext rfl, sub_self]
        exact dvd_zero _
      | succ m _ ih =>
        intro hm1
        have hdvd := Int.natCast_dvd_natCast.mpr (quantizedMaxCommonFactor_dvd η ⟨m, by omega⟩)
        rw [quantizedIndexDiff_def, Int.ofNat_sub (hη (Fin.mk_le_mk.mpr (Nat.le_succ m)))] at hdvd
        simpa [sub_add_sub_cancel] using dvd_add hdvd (ih (by omega))
    exact hrec b.1 (Fin.mk_le_mk.mp hab) b.2
  rcases le_total i j with hij | hji
  · exact hle_case i j hij
  · simpa [neg_sub] using dvd_neg.mpr (hle_case j i hji)

/-- Sufficiency of `quantizedPeriod` (Eq. 31): every quantized virtual AoD difference satisfies
`(ϑ_n^j - ϑ_n^i) τ_n / λ ∈ ℤ`. -/
theorem quantizedVirtAoD_diff_mul_quantizedPeriod_div {L : ℕ} {η₀ : ℕ} (hη₀ : 0 < η₀)
    {η : Fin L → ℕ} (hη : Monotone η) (hμ : 0 < quantizedMaxCommonFactor η) {lam : ℝ}
    (hlam : lam ≠ 0) (i j : Fin L) :
    ∃ z : ℤ,
      (quantizedVirtAoD η₀ (η j) - quantizedVirtAoD η₀ (η i)) *
          quantizedPeriod η₀ (quantizedMaxCommonFactor η) lam / lam =
        (z : ℝ) := by
  rcases quantizedMaxCommonFactor_dvd_sub hη i j with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [quantizedVirtAoD_sub (Nat.pos_iff_ne_zero.mp hη₀), quantizedPeriod_def]
  have hη₀_ne : (η₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hη₀)
  have hμ_ne : (quantizedMaxCommonFactor η : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hμ)
  have hz_real : (η j : ℝ) - (η i : ℝ) = (quantizedMaxCommonFactor η : ℝ) * (z : ℝ) := by
    exact_mod_cast hz
  rw [hz_real]; field_simp [hη₀_ne, hμ_ne, hlam]

private theorem exists_int_linear_comb_finset_gcd {β : Type*}
    (s : Finset β) (f : β → ℕ) :
    ∃ c : β → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ b ∈ s, c b * (f b : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨c, hc⟩
    rw [Finset.gcd_insert]
    have hbez := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
    change ((GCDMonoid.gcd (f a) (s.gcd f) : ℕ) : ℤ) =
      (f a : ℤ) * Nat.gcdA (f a) (s.gcd f) +
        ((s.gcd f : ℕ) : ℤ) * Nat.gcdB (f a) (s.gcd f) at hbez
    refine ⟨fun b ↦ if b = a then Nat.gcdA (f a) (s.gcd f) else Nat.gcdB (f a) (s.gcd f) * c b,
      ?_⟩
    rw [Finset.sum_insert ha, hbez, hc, Finset.sum_mul]
    dsimp only
    split_ifs with h
    · congr 1
      · ring
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        split_ifs with hba
        · exact absurd (hba ▸ hb) ha
        · ring
    · exact absurd rfl h

/-- Minimality of `quantizedPeriod` (Eq. 31): any positive `t` making every quantized virtual AoD
difference satisfy `(ϑ_n^j - ϑ_n^i) t / λ ∈ ℤ` obeys `τ_n ≤ t`. -/
theorem quantizedPeriod_le_of_int_ratio {L : ℕ} {η₀ : ℕ} (hη₀ : 0 < η₀) {η : Fin L → ℕ}
    (hη : Monotone η) (hμ : 0 < quantizedMaxCommonFactor η) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t)
    (hint : ∀ i j : Fin L,
      ∃ z : ℤ, (quantizedVirtAoD η₀ (η j) - quantizedVirtAoD η₀ (η i)) * t / lam = (z : ℝ)) :
    quantizedPeriod η₀ (quantizedMaxCommonFactor η) lam ≤ t := by
  have hadj : ∀ l : Fin (L - 1),
      ∃ z : ℤ, (quantizedIndexDiff η l : ℝ) * (2 * t / ((η₀ : ℝ) * lam)) = (z : ℝ) := by
    intro l
    rcases hint ⟨l.1, by omega⟩ ⟨l.1 + 1, by omega⟩ with ⟨z, hz⟩
    rw [quantizedVirtAoD_succ_sub (Nat.pos_iff_ne_zero.mp hη₀) hη l] at hz
    have hη₀_ne : (η₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hη₀)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    exact ⟨z, by rw [← hz]; field_simp [hη₀_ne, hlam_ne]⟩
  choose z hz using hadj
  rcases exists_int_linear_comb_finset_gcd (Finset.univ : Finset (Fin (L - 1)))
      (quantizedIndexDiff η) with ⟨c, hc⟩
  rw [← quantizedMaxCommonFactor_def] at hc
  let M : ℤ := ∑ l : Fin (L - 1), c l * z l
  have hM_eq :
      (quantizedMaxCommonFactor η : ℝ) * (2 * t / ((η₀ : ℝ) * lam)) = (M : ℝ) := by
    have hc_real :
        (quantizedMaxCommonFactor η : ℝ) =
          ∑ l : Fin (L - 1), (c l : ℝ) * (quantizedIndexDiff η l : ℝ) := by exact_mod_cast hc
    calc
      (quantizedMaxCommonFactor η : ℝ) * (2 * t / ((η₀ : ℝ) * lam))
        = ∑ l : Fin (L - 1),
            (c l : ℝ) * ((quantizedIndexDiff η l : ℝ) * (2 * t / ((η₀ : ℝ) * lam))) := by
          rw [hc_real, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (M : ℝ) := by
          simp only [M, Int.cast_sum, Int.cast_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [hz l]
  have hM_pos : 0 < (M : ℝ) := by rw [← hM_eq]; positivity
  have hM_int : (0 : ℤ) < M := Int.cast_pos.mp hM_pos
  have h1_le : 1 ≤ (quantizedMaxCommonFactor η : ℝ) * (2 * t / ((η₀ : ℝ) * lam)) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ M)
    linarith
  rw [quantizedPeriod_def, div_le_iff₀ (by positivity)]
  have hη₀_pos : (0 : ℝ) < (η₀ : ℝ) := by exact_mod_cast hη₀
  have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ (η₀ : ℝ) * lam by positivity)
  have hcancel :
      (η₀ : ℝ) * lam * ((quantizedMaxCommonFactor η : ℝ) * (2 * t / ((η₀ : ℝ) * lam))) =
        t * (2 * (quantizedMaxCommonFactor η : ℝ)) := by
    field_simp [ne_of_gt hη₀_pos, ne_of_gt hlam]
  linarith

/-- Under quantized virtual AoDs with `0 < μ_n`, `multiPathGain` is `τ_n`-periodic (Eq. 31). -/
theorem multiPathGain_periodic_of_quantized {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) {η₀ : ℕ} (hη₀ : 0 < η₀)
    {η : Fin (p.numPaths 0 n) → ℕ} (hη : Monotone η) (hμ : 0 < quantizedMaxCommonFactor η)
    (hlam : 0 < p.wavelength)
    (hquant : ∀ l : Fin (p.numPaths 0 n), virtAoD r n l = quantizedVirtAoD η₀ (η l)) :
    ∀ xtilde : ℝ,
      multiPathGain p r n
          (xtilde + quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength) =
        multiPathGain p r n xtilde := by
  refine multiPathGain_periodic_of_int_ratio p r n
    (quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength) fun i j ↦ ?_
  rw [virtAoDDiff_def, hquant j, hquant i]
  exact quantizedVirtAoD_diff_mul_quantizedPeriod_div hη₀ hη hμ (ne_of_gt hlam) i j

/-- Under quantized virtual AoDs, nonzero path coefficients, and distinct off-diagonal virtual AoD
differences, `quantizedPeriod` is the minimum among all positive periods of `multiPathGain`. -/
theorem quantizedPeriod_le_of_multiPathGain_periodic {N K : ℕ} [NeZero K]
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    {η₀ : ℕ} (hη₀ : 0 < η₀) {η : Fin (p.numPaths 0 n) → ℕ} (hη : Monotone η)
    (hμ : 0 < quantizedMaxCommonFactor η) (hρ : 0 < p.powerScale n) (hlam : 0 < p.wavelength)
    (hb : ∀ l : Fin (p.numPaths 0 n), r.pathResp 0 n l ≠ 0)
    (hdistinct : ∀ i₁ j₁ i₂ j₂ : Fin (p.numPaths 0 n),
      i₁ ≠ j₁ → i₂ ≠ j₂ → virtAoDDiff r n i₁ j₁ = virtAoDDiff r n i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂)
    (hquant : ∀ l : Fin (p.numPaths 0 n), virtAoD r n l = quantizedVirtAoD η₀ (η l))
    {τ : ℝ} (hτ : 0 < τ)
    (hper : ∀ xtilde : ℝ, multiPathGain p r n (xtilde + τ) = multiPathGain p r n xtilde) :
    quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength ≤ τ := by
  refine quantizedPeriod_le_of_int_ratio hη₀ hη hμ hlam hτ fun i j ↦ ?_
  have hint := int_ratio_of_multiPathGain_periodic p r n τ hρ (ne_of_gt hlam) hb hdistinct hper i j
  rwa [virtAoDDiff_def, hquant j, hquant i] at hint

/-! ### 4. Reduced Search Interval (Eq. 32) -/

/-- Reduced small-timescale search interval
`[max(x_n^∘ - D_n/2, x_n^∘ - τ_n/2), min(x_n^∘ + D_n/2, x_n^∘ + τ_n/2)]` (Eq. 32). -/
def reducedSmallRegion (x₀_n D_n τ_n : ℝ) : Set ℝ :=
  Set.Icc (max (x₀_n - D_n / 2) (x₀_n - τ_n / 2)) (min (x₀_n + D_n / 2) (x₀_n + τ_n / 2))

theorem reducedSmallRegion_def (x₀_n D_n τ_n : ℝ) :
    reducedSmallRegion x₀_n D_n τ_n =
      Set.Icc (max (x₀_n - D_n / 2) (x₀_n - τ_n / 2)) (min (x₀_n + D_n / 2) (x₀_n + τ_n / 2)) := by
  rw [reducedSmallRegion]

@[simp]
theorem mem_reducedSmallRegion_iff (x₀_n D_n τ_n t : ℝ) :
    t ∈ reducedSmallRegion x₀_n D_n τ_n ↔
      max (x₀_n - D_n / 2) (x₀_n - τ_n / 2) ≤ t ∧
        t ≤ min (x₀_n + D_n / 2) (x₀_n + τ_n / 2) := by
  rw [reducedSmallRegion_def, Set.mem_Icc]

theorem reducedSmallRegion_eq_Icc_min (x₀_n D_n τ_n : ℝ) :
    reducedSmallRegion x₀_n D_n τ_n =
      Set.Icc (x₀_n - min D_n τ_n / 2) (x₀_n + min D_n τ_n / 2) := by
  ext t; rw [mem_reducedSmallRegion_iff, Set.mem_Icc]
  rcases le_total D_n τ_n with h | h
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left h]
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h]

theorem reducedSmallRegion_nonempty {x₀_n D_n τ_n : ℝ} (hD : 0 ≤ D_n) (hτ : 0 ≤ τ_n) :
    (reducedSmallRegion x₀_n D_n τ_n).Nonempty :=
  ⟨x₀_n, mem_reducedSmallRegion_iff _ _ _ _ |>.mpr
    ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩⟩

theorem reducedSmallRegion_subset (x₀_n D_n τ_n : ℝ) :
    reducedSmallRegion x₀_n D_n τ_n ⊆ Set.Icc (x₀_n - D_n / 2) (x₀_n + D_n / 2) := by
  intro t ht; rw [mem_reducedSmallRegion_iff] at ht
  exact ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩

theorem reducedSmallRegion_subset_smallRegion {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (n : Fin N) (τ_n : ℝ) :
    reducedSmallRegion (x₀ n) (g.smallLength n) τ_n ⊆ smallRegion g x₀ n := by
  intro t ht; rw [mem_smallRegion_iff]; exact reducedSmallRegion_subset _ _ _ ht

theorem reducedSmallRegion_subset_period (x₀_n D_n τ_n : ℝ) :
    reducedSmallRegion x₀_n D_n τ_n ⊆ Set.Icc (x₀_n - τ_n / 2) (x₀_n + τ_n / 2) := by
  intro t ht; rw [mem_reducedSmallRegion_iff] at ht
  exact ⟨le_trans (le_max_right _ _) ht.1, le_trans ht.2 (min_le_right _ _)⟩

/-- Every value of a `τ_n`-periodic function on `[x_n^∘ - D_n/2, x_n^∘ + D_n/2]` is already
attained inside `reducedSmallRegion` (Eq. 32). -/
theorem exists_mem_reducedSmallRegion_eq_of_periodic {f : ℝ → ℝ} {x₀_n D_n τ_n : ℝ}
    (hper : Function.Periodic f τ_n) (hτ : 0 < τ_n) (_hD : 0 ≤ D_n)
    {x : ℝ} (hx : x ∈ Set.Icc (x₀_n - D_n / 2) (x₀_n + D_n / 2)) :
    ∃ y ∈ reducedSmallRegion x₀_n D_n τ_n, f y = f x := by
  rcases le_or_gt D_n τ_n with hle | hlt
  · exact ⟨x, by rwa [reducedSmallRegion_eq_Icc_min, min_eq_left hle], rfl⟩
  · set k : ℤ := ⌊(x - (x₀_n - τ_n / 2)) / τ_n⌋
    let y : ℝ := x + ((-k : ℤ) : ℝ) * τ_n
    have hlo : (k : ℝ) * τ_n ≤ x - (x₀_n - τ_n / 2) := (le_div_iff₀ hτ).mp (Int.floor_le _)
    have hhi : x - (x₀_n - τ_n / 2) < ((k : ℝ) + 1) * τ_n :=
      (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    refine ⟨y, ?_, hper.int_mul (-k) x⟩
    rw [reducedSmallRegion_eq_Icc_min, min_eq_right (le_of_lt hlt)]
    dsimp only [y]; push_cast
    exact ⟨by linarith, by linarith⟩

/-- Every continuous `τ_n`-periodic function attains its maximum over
`[x_n^∘ - D_n/2, x_n^∘ + D_n/2]` at a point inside `reducedSmallRegion` (Eq. 32). -/
theorem exists_isMaxOn_reducedSmallRegion_of_periodic {f : ℝ → ℝ} {x₀_n D_n τ_n : ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f τ_n) (hτ : 0 < τ_n) (hD : 0 ≤ D_n) :
    ∃ xstar ∈ reducedSmallRegion x₀_n D_n τ_n,
      xstar ∈ Set.Icc (x₀_n - D_n / 2) (x₀_n + D_n / 2) ∧
        ∀ x ∈ Set.Icc (x₀_n - D_n / 2) (x₀_n + D_n / 2), f x ≤ f xstar := by
  have hne : (Set.Icc (x₀_n - D_n / 2) (x₀_n + D_n / 2)).Nonempty :=
    ⟨x₀_n, by constructor <;> linarith⟩
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨xstar, hxstar_red, hxstar_eq⟩ :=
    exists_mem_reducedSmallRegion_eq_of_periodic hper hτ hD hxm_mem
  refine ⟨xstar, hxstar_red, reducedSmallRegion_subset x₀_n D_n τ_n hxstar_red, fun x hx ↦ ?_⟩
  rw [hxstar_eq]; exact hxm_max hx

/-- Under quantized virtual AoDs with `0 < μ_n`, `channelGain` attains its global maximum over
`smallRegion g x₀ n` inside `reducedSmallRegion` (Eq. 32). -/
theorem exists_maximizer_in_reducedSmallRegion {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hD : 0 ≤ g.smallLength n) (hlam : 0 < p.wavelength) {η₀ : ℕ} (hη₀ : 0 < η₀)
    {η : Fin (p.numPaths 0 n) → ℕ} (hη : Monotone η) (hμ : 0 < quantizedMaxCommonFactor η)
    (hquant : ∀ l : Fin (p.numPaths 0 n), virtAoD r n l = quantizedVirtAoD η₀ (η l)) :
    let τ_n := quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength
    ∃ xstar ∈ reducedSmallRegion (x₀ n) (g.smallLength n) τ_n,
      xstar ∈ smallRegion g x₀ n ∧
        ∀ xn ∈ smallRegion g x₀ n,
          channelGain p r x₀ 0 n xn ≤ channelGain p r x₀ 0 n xstar := by
  intro τ_n
  have hτ : 0 < τ_n := quantizedPeriod_pos hη₀ hμ hlam
  have hfn :
      (fun xn : ℝ ↦ channelGain p r x₀ 0 n xn) =
        fun xn : ℝ ↦ multiPathGain p r n (xn - x₀ n) := by
    funext xn; exact (multiPathGain_eq_channelGain p r x₀ n xn).symm
  have hcont : Continuous (fun xn : ℝ ↦ channelGain p r x₀ 0 n xn) := by
    rw [hfn]; exact (continuous_multiPathGain p r n).comp (continuous_id.sub continuous_const)
  have hper : Function.Periodic (fun xn : ℝ ↦ channelGain p r x₀ 0 n xn) τ_n := fun xn ↦ by
    rw [hfn]; dsimp only; rw [show xn + τ_n - x₀ n = (xn - x₀ n) + τ_n by ring]
    exact multiPathGain_periodic_of_quantized p r n hη₀ hη hμ hlam hquant (xn - x₀ n)
  obtain ⟨xstar, hxstar_red, hxstar_icc, hxstar_max⟩ :=
    exists_isMaxOn_reducedSmallRegion_of_periodic hcont hper hτ hD
  refine ⟨xstar, hxstar_red, (mem_smallRegion_iff g x₀ n xstar).mpr hxstar_icc, fun xn hxn ↦ ?_⟩
  exact hxstar_max xn ((mem_smallRegion_iff g x₀ n xn).mp hxn)

/-! ### 5. Non-Degenerate Intended-Domain Witness (`L = 4`) -/

/-- Non-degenerate intended-domain witness (`N = 1`, `K = 1`, `L = 4`, `η₀ = 15`) jointly
satisfying geometry and channel validity, LoS path consistency, nonzero path responses, distinct
off-diagonal quantized virtual AoD differences, `0 < μ_n`, strict interval reduction `τ_n < D_n`,
and attainment of the global `channelGain` maximum inside `reducedSmallRegion`. -/
theorem exists_quantized_multiPath_witness :
    ∃ (g : PassGeometry 1 1) (p : ChannelParams 1 1) (r : PathRealization 1 1 p.numPaths)
      (x₀ : Fin 1 → ℝ) (η₀ : ℕ) (η : Fin (p.numPaths 0 0) → ℕ),
      g.IsValid ∧ p.IsValid ∧ 2 ≤ p.numPaths 0 0 ∧ 0 < η₀ ∧
      (∀ l, 1 ≤ η l ∧ η l ≤ η₀) ∧ Monotone η ∧ 0 < quantizedMaxCommonFactor η ∧
      ((∃ h0 : 0 < p.numPaths 0 0,
        r.aod 0 0 ⟨0, h0⟩ = losAoD g x₀ 0 0 ∧
        r.pathResp 0 0 ⟨0, h0⟩ = losPathResp g p x₀ 0 0) ∧
        ∀ l, r.aod 0 0 l ∈ Set.Icc 0 Real.pi) ∧
      x₀ 0 ∈ largeRegion g 0 ∧
      (∀ l, r.pathResp 0 0 l ≠ 0) ∧
      (∀ l, virtAoD r 0 l = quantizedVirtAoD η₀ (η l)) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (p.numPaths 0 0),
        i₁ ≠ j₁ → i₂ ≠ j₂ → virtAoDDiff r 0 i₁ j₁ = virtAoDDiff r 0 i₂ j₂ →
          i₁ = i₂ ∧ j₁ = j₂) ∧
      quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength < g.smallLength 0 ∧
      (∃ xstar ∈ reducedSmallRegion (x₀ 0) (g.smallLength 0)
          (quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength),
        xstar ∈ smallRegion g x₀ 0 ∧
          ∀ xn ∈ smallRegion g x₀ 0,
            channelGain p r x₀ 0 0 xn ≤ channelGain p r x₀ 0 0 xstar) := by
  let g : PassGeometry 1 1 :=
    { sx := 20, sy := 10, height := 3, yCoord := ![0], smallLength := ![1],
      userPos := ![WithLp.toLp 2 ![6, 0, 0]] }
  let p : ChannelParams 1 1 :=
    { wavelength := 1 / 100, waveIndex := 7 / 5, refGain := 1 / 10000, pathLossExp := 14 / 5,
      powerScale := ![1], ricianFactor := fun _ _ ↦ 10, numPaths := fun _ _ ↦ 4 }
  let x₀ : Fin 1 → ℝ := ![10]
  let η₀ : ℕ := 15
  let η : Fin (p.numPaths 0 0) → ℕ := ![2, 3, 5, 10]
  let r : PathRealization 1 1 p.numPaths :=
    { pathResp := fun _ _ l ↦ if l.1 = 0 then losPathResp g p x₀ 0 0 else 1
      aod := fun _ _ l ↦
        if l.1 = 0 then losAoD g x₀ 0 0 else Real.arccos (quantizedVirtAoD η₀ (η l)) }
  have hg : g.IsValid := by
    rw [PassGeometry.isValid_def]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro n; fin_cases n; dsimp [g]; norm_num
    · intro n; fin_cases n; dsimp [g]; norm_num
    · intro k; fin_cases k; simp [g]; norm_num
  have hp : p.IsValid := by
    rw [ChannelParams.isValid_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro n; fin_cases n; simp [p]
    · intro k n; dsimp [p]; norm_num
    · intro k n; dsimp [p]; norm_num
  have hη_bounds : ∀ l, 1 ≤ η l ∧ η l ≤ η₀ := fun l ↦ by fin_cases l <;> simp [η, η₀]
  have hη_mono : Monotone η := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | simp [η]
  have hμ_pos : 0 < quantizedMaxCommonFactor η :=
    (quantizedMaxCommonFactor_pos_iff hη_mono).mpr ⟨0, 1, by simp [η]⟩
  have hdist_sq : distToUser g x₀ 0 0 ^ 2 = 25 := by
    rw [distToUser_sq]; simp [g, x₀]; norm_num
  have hdist : distToUser g x₀ 0 0 = 5 := by
    have hnonneg := distToUser_nonneg g x₀ 0 0; nlinarith
  have haod0 : losAoD g x₀ 0 0 = Real.arccos (-4 / 5) := by
    rw [losAoD_def, hdist]; simp [g, x₀]; norm_num
  have hquant_mem : ∀ l, quantizedVirtAoD η₀ (η l) ∈ Set.Icc (-1 : ℝ) 1 := fun l ↦
    quantizedVirtAoD_mem_Icc (by norm_num) (hη_bounds l).1 (hη_bounds l).2
  have hLoS :
      (∃ h0 : 0 < p.numPaths 0 0,
        r.aod 0 0 ⟨0, h0⟩ = losAoD g x₀ 0 0 ∧
        r.pathResp 0 0 ⟨0, h0⟩ = losPathResp g p x₀ 0 0) ∧
        ∀ l, r.aod 0 0 l ∈ Set.Icc 0 Real.pi := by
    refine ⟨⟨by simp [p], by simp [r], by simp [r]⟩, fun l ↦ ?_⟩
    by_cases hl : l.1 = 0 <;> simp only [r, hl, ↓reduceIte, haod0, Set.mem_Icc] <;>
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hb0_ne : losPathResp g p x₀ 0 0 ≠ 0 := by
    rw [losPathResp_def]
    have hamp :
        0 < p.refGain * distToUser g x₀ 0 0 ^ (-p.pathLossExp) *
          p.ricianFactor 0 0 / (p.ricianFactor 0 0 + 1) := by
      have href : p.refGain = 1 / 10000 := rfl
      have hκ : p.ricianFactor 0 0 = 10 := rfl
      have hpow : 0 < distToUser g x₀ 0 0 ^ (-p.pathLossExp) :=
        Real.rpow_pos_of_pos (by linarith) _
      positivity
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hamp)))
      (Complex.exp_ne_zero _)
  have hresp_ne : ∀ l, r.pathResp 0 0 l ≠ 0 := fun l ↦ by
    by_cases hl : l.1 = 0 <;> simp [r, hl, hb0_ne]
  have hquant : ∀ l, virtAoD r 0 l = quantizedVirtAoD η₀ (η l) := fun l ↦ by
    rw [virtAoD_def]
    fin_cases l
    · simp only [r, ↓reduceIte, haod0]
      rw [Real.cos_arccos (by norm_num) (by norm_num)]
      norm_num [quantizedVirtAoD_def, η, η₀]
    · simp only [r, one_ne_zero, ↓reduceIte]
      exact Real.cos_arccos (hquant_mem 1).1 (hquant_mem 1).2
    · simp only [r, OfNat.ofNat_ne_zero, ↓reduceIte]
      exact Real.cos_arccos (hquant_mem 2).1 (hquant_mem 2).2
    · dsimp only [r]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by simp at h))]
      exact Real.cos_arccos (hquant_mem 3).1 (hquant_mem 3).2
  have hdistinct :
      ∀ i₁ j₁ i₂ j₂ : Fin (p.numPaths 0 0),
        i₁ ≠ j₁ → i₂ ≠ j₂ → virtAoDDiff r 0 i₁ j₁ = virtAoDDiff r 0 i₂ j₂ →
          i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h1 h2 heq
    rw [virtAoDDiff_def, virtAoDDiff_def, hquant j₁, hquant i₁, hquant j₂, hquant i₂,
      quantizedVirtAoD_sub (by norm_num), quantizedVirtAoD_sub (by norm_num)] at heq
    have hη_eq : (η j₁ : ℤ) - (η i₁ : ℤ) = (η j₂ : ℤ) - (η i₂ : ℤ) := by
      have hscale : (2 : ℝ) / (η₀ : ℝ) ≠ 0 := by norm_num [η₀]
      have hreal :
          (((η j₁ : ℤ) - (η i₁ : ℤ) : ℤ) : ℝ) = (((η j₂ : ℤ) - (η i₂ : ℤ) : ℤ) : ℝ) := by
        push_cast; exact mul_left_cancel₀ hscale (by linear_combination heq)
      exact Int.cast_injective hreal
    have hdec : ∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ ≠ b₁ → a₂ ≠ b₂ →
        ((![2, 3, 5, 10] : Fin 4 → ℕ) b₁ : ℤ) - ((![2, 3, 5, 10] : Fin 4 → ℕ) a₁ : ℤ) =
          ((![2, 3, 5, 10] : Fin 4 → ℕ) b₂ : ℤ) - ((![2, 3, 5, 10] : Fin 4 → ℕ) a₂ : ℤ) →
        a₁ = a₂ ∧ b₁ = b₂ := by decide
    exact hdec i₁ j₁ i₂ j₂ h1 h2 hη_eq
  have hμ_eq : quantizedMaxCommonFactor η = 1 := by
    have hdiff0 : quantizedIndexDiff η ⟨0, by simp [p]⟩ = 1 := by
      rw [quantizedIndexDiff_def]; simp [η]
    have hdvd := quantizedMaxCommonFactor_dvd η ⟨0, by simp [p]⟩
    rw [hdiff0] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hτ_lt :
      quantizedPeriod η₀ (quantizedMaxCommonFactor η) p.wavelength < g.smallLength 0 := by
    rw [quantizedPeriod_def, hμ_eq]; simp [η₀, p, g]; norm_num
  have hmax :=
    exists_maximizer_in_reducedSmallRegion g p r x₀ 0 (by simp [g])
      (by simp [p]) (by norm_num) hη_mono hμ_pos hquant
  refine ⟨g, p, r, x₀, η₀, η, hg, hp, by simp [p], by norm_num, hη_bounds, hη_mono, hμ_pos,
    hLoS, ?_, hresp_ne, hquant, hdistinct, hτ_lt, hmax⟩
  rw [mem_largeRegion_iff]; simp [g, x₀]; norm_num

end Papers.arxiv_2610_30670

end

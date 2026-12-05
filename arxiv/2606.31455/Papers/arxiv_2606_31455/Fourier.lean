module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2606_31455.Convolution

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Multidimensional Fourier Transforms and FFT Convolution (`arXiv:2606.31455`)

Formalizes the Fourier-transform convolution infrastructure of Section 2 (`\label{rem:fft-cost}`,
`\label{rem:newton-fft}`) and Appendix B (`\label{app:fft}`) of Leonidas Kordalis and Samis
Trevezas, *"Discrete time-multidimensional renewal theory and applications"* (`arXiv:2606.31455`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`.

- `dtft`, `dtft_periodic`, `zConv`, `dtft_zConv`, `dtft_inversion`,
  `dtft_inversion_of_finitelySupported`: discrete-time Fourier transform (DTFT) on
  $\mathbb{Z}^d$, $2\pi$-periodicity, its $\ell^1(\mathbb{Z}^d)$ convolution theorem
  $\widehat{a * b}(\omega) = \widehat{a}(\omega)\widehat{b}(\omega)$, and Fourier inversion on
  $[-\pi, \pi]^d$.
- `GridIndex`, `multiDFT`, `invMultiDFT`, `invMultiDFT_multiDFT`, `multiDFT_invMultiDFT`,
  `circConv`: $d$-dimensional finite DFT on $\prod_u \mathbb{Z}/N_u\mathbb{Z}$, exact Fourier
  inversion via `ZMod.stdAddChar`, and circular convolution (`\label{def:circ-conv}`).
- `multiDFT_circConv`: DFT convolution theorem
  $\widehat{a *_N b}(m) = \widehat{a}(m)\,\widehat{b}(m)$.
- `linearConv_eq_zero_of_not_le`, `zeroPad`, `linearConv_eq_zeroPad_circConv`: box-support
  closure and linear convolution on boxes $\{0,\dots,K_u\}$ and $\{0,\dots,M_u\}$ via
  restricted zero-padded circular convolution whenever $L_u \ge K_u + M_u + 1$
  (`\label{rem:fft-cost}`, Appendix `\label{app:fft}`).
- `directConvOpCount`, `separableFFTWork`, `newton_box_embed_trunc`: arithmetic complexity
  formulas and zero-padded box embedding for truncated Newton multiplication
  (`\label{rem:fft-cost}`, `\label{rem:newton-fft}`).
- `matrixMultiDFT`, `matrixCircConv`, `matrixMultiDFT_matrixCircConv`: entrywise matrix DFT and
  frequency-domain matrix multiplication for Markov-modulated kernels (Appendix B.5 Remark).

## Source correspondence

- `\label{rem:fft-cost}`, `\label{rem:newton-fft}`: `linearConv_eq_zero_of_not_le`,
  `linearConv_eq_zeroPad_circConv`, `directConvOpCount`, `separableFFTWork`,
  `newton_box_embed_trunc`.
- Appendix `\label{app:fft}` (`DTFT` and inversion/convolution): `dtft`, `dtft_periodic`,
  `zConv`, `dtft_zConv`, `dtft_inversion`, `dtft_inversion_of_finitelySupported`.
- Appendix `\label{app:fft}` (`\label{def:circ-conv}`, finite DFT and circular convolution):
  `multiDFT`, `invMultiDFT`, `invMultiDFT_multiDFT`, `multiDFT_invMultiDFT`, `circConv`,
  `multiDFT_circConv`.
- Appendix `\label{app:fft}` (zero-padding and complexity): `zeroPad`,
  `linearConv_eq_zeroPad_circConv`, `separableFFTWork`.
- Appendix `\label{app:fft}` (matrix-valued sequences): `matrixMultiDFT`, `matrixCircConv`,
  `matrixMultiDFT_matrixCircConv`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31455

open Finset MeasureTheory Complex
open scoped BigOperators Real

section DTFT

/-- Dot product $k \cdot \omega = \sum_{u=1}^d k_u \omega_u$ for
$k : \mathrm{Fin}\, d \to \mathbb{Z}$ and $\omega : \mathrm{Fin}\, d \to \mathbb{R}$. -/
def zDot {d : ℕ} (k : Fin d → ℤ) (ω : Fin d → ℝ) : ℝ :=
  ∑ u : Fin d, (k u : ℝ) * ω u

theorem zDot_def {d : ℕ} (k : Fin d → ℤ) (ω : Fin d → ℝ) :
    zDot k ω = ∑ u : Fin d, (k u : ℝ) * ω u := rfl

@[simp]
theorem zDot_add {d : ℕ} (k₁ k₂ : Fin d → ℤ) (ω : Fin d → ℝ) :
    zDot (k₁ + k₂) ω = zDot k₁ ω + zDot k₂ ω := by
  simp [zDot_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem zDot_sub {d : ℕ} (k₁ k₂ : Fin d → ℤ) (ω : Fin d → ℝ) :
    zDot (k₁ - k₂) ω = zDot k₁ ω - zDot k₂ ω := by
  simp [zDot_def, sub_mul, Finset.sum_sub_distrib]

@[fun_prop]
private lemma continuous_zDot {d : ℕ} (k : Fin d → ℤ) : Continuous (zDot k) := by
  unfold zDot
  fun_prop

/-- Discrete-time Fourier transform (DTFT) of a sequence
$a : (\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{C}$:
$\widehat{a}(\omega) = \sum_{k \in \mathbb{Z}^d} a(k) e^{-\mathrm{i}\, k \cdot \omega}$
(`\label{app:fft}`). -/
noncomputable def dtft {d : ℕ} (a : (Fin d → ℤ) → ℂ) (ω : Fin d → ℝ) : ℂ :=
  ∑' k : Fin d → ℤ, a k * Complex.exp (-Complex.I * (zDot k ω : ℂ))

theorem dtft_def {d : ℕ} (a : (Fin d → ℤ) → ℂ) (ω : Fin d → ℝ) :
    dtft a ω = ∑' k : Fin d → ℤ, a k * Complex.exp (-Complex.I * (zDot k ω : ℂ)) := rfl

/-- Linear convolution on $\mathbb{Z}^d$ for finitely supported or $\ell^1$ sequences
(`\label{app:fft}`). -/
noncomputable def zConv {d : ℕ} (a b : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∑' ℓ : Fin d → ℤ, a ℓ * b (k - ℓ)

theorem zConv_def {d : ℕ} (a b : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    zConv a b k = ∑' ℓ : Fin d → ℤ, a ℓ * b (k - ℓ) := rfl

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have harg : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma summable_exp_mul_of_summable {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (ω : Fin d → ℝ) :
    Summable fun k : Fin d → ℤ ↦ ‖a k * Complex.exp (-Complex.I * (zDot k ω : ℂ))‖ := by
  refine ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_exp_neg_I_mul_real, mul_one]

/-- DTFT on a finite support $S$ reduces to a finite sum. -/
theorem dtft_eq_sum_of_support_subset {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    {S : Finset (Fin d → ℤ)} (ha : ∀ k, k ∉ S → a k = 0) (ω : Fin d → ℝ) :
    dtft a ω = ∑ k ∈ S, a k * Complex.exp (-Complex.I * (zDot k ω : ℂ)) := by
  rw [dtft_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  simp [ha k hk]

/-- DTFT convolution theorem on $\ell^1(\mathbb{Z}^d)$ (`\label{app:fft}`):
for absolutely summable sequences $a, b : \mathbb{Z}^d \to \mathbb{C}$,
$\widehat{a * b}(\omega) = \widehat{a}(\omega)\,\widehat{b}(\omega)$. -/
theorem dtft_zConv {d : ℕ} {a b : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun m ↦ ‖b m‖) (ω : Fin d → ℝ) :
    dtft (zConv a b) ω = dtft a ω * dtft b ω := by
  let fa : (Fin d → ℤ) → ℂ := fun ℓ ↦ a ℓ * Complex.exp (-Complex.I * (zDot ℓ ω : ℂ))
  let fb : (Fin d → ℤ) → ℂ := fun m ↦ b m * Complex.exp (-Complex.I * (zDot m ω : ℂ))
  have hfa : Summable fun ℓ ↦ ‖fa ℓ‖ := summable_exp_mul_of_summable ha ω
  have hfb : Summable fun m ↦ ‖fb m‖ := summable_exp_mul_of_summable hb ω
  have hprod : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ fa p.1 * fb p.2) :=
    summable_mul_of_summable_norm hfa hfb
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    ⟨fun p ↦ (p.1 + p.2, p.1), fun q ↦ (q.2, q.1 - q.2),
      fun p ↦ by ext i <;> simp, fun q ↦ by ext i <;> simp⟩
  have hprod_re : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (a q.2 * b (q.1 - q.2)) * Complex.exp (-Complex.I * (zDot q.1 ω : ℂ))) := by
    have he := e.symm.summable_iff.mpr hprod
    refine he.congr fun q ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, fa, fb, zDot_sub]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    rw [← mul_add]
    congr 1
    push_cast
    ring
  rw [dtft_def, dtft_def, dtft_def]
  change (∑' k : Fin d → ℤ, zConv a b k * Complex.exp (-Complex.I * (zDot k ω : ℂ))) =
    (∑' ℓ : Fin d → ℤ, fa ℓ) * (∑' m : Fin d → ℤ, fb m)
  rw [tsum_mul_tsum_of_summable_norm hfa hfb, ← e.symm.tsum_eq]
  have hcongr : (∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      (fun p ↦ fa p.1 * fb p.2) (e.symm q)) =
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        (a q.2 * b (q.1 - q.2)) * Complex.exp (-Complex.I * (zDot q.1 ω : ℂ)) := by
    refine tsum_congr fun q ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk, fa, fb, zDot_sub]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    rw [← mul_add]
    congr 1
    push_cast
    ring
  rw [hcongr, hprod_re.tsum_prod]
  refine (tsum_congr fun k ↦ ?_).symm
  rw [zConv_def, ← tsum_mul_right]

private lemma intervalIntegral_exp_I_mul_int (m : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((m : ℂ) * (ω : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [two_mul]
  · rw [ite_eq_right hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hfun : (fun ω : ℝ ↦ Complex.exp (Complex.I * ((m : ℂ) * (ω : ℂ)))) =
        fun ω : ℝ ↦ Complex.exp ((Complex.I * (m : ℂ)) * (ω : ℂ)) := by
      ext ω; ring_nf
    rw [hfun, integral_exp_mul_complex hc]
    have heq : Complex.exp ((Complex.I * (m : ℂ)) * (Real.pi : ℂ)) =
        Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ)) := by
      calc Complex.exp ((Complex.I * (m : ℂ)) * (Real.pi : ℂ))
          = Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ) +
              (m : ℂ) * (2 * Real.pi * Complex.I)) := by
            congr 1; push_cast; ring
        _ = Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ)) *
              Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := Complex.exp_add _ _
        _ = Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ)) := by
            rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self, zero_div]

/-- Orthogonality of multidimensional Fourier exponentials on $[-\pi, \pi]^d$ with respect to the
product Lebesgue measure. -/
theorem integral_pi_cube_exp_I_mul_zDot {d : ℕ} (k : Fin d → ℤ) :
    ∫ ω : Fin d → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi),
        Complex.exp (Complex.I * (zDot k ω : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℂ) ^ d) else 0 := by
  have hpi_meas : Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = volume := rfl
  have hrestrict : (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))).restrict
      (Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi)) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [← Measure.restrict_pi_pi]
  rw [← hpi_meas, hrestrict]
  have hfun : (fun ω : Fin d → ℝ ↦ Complex.exp (Complex.I * (zDot k ω : ℂ))) =
      fun ω : Fin d → ℝ ↦ ∏ u : Fin d, Complex.exp (Complex.I * ((k u : ℂ) * (ω u : ℂ))) := by
    ext ω
    rw [← Complex.exp_sum, zDot_def]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod
    (fun u (x : ℝ) ↦ Complex.exp (Complex.I * ((k u : ℂ) * (x : ℂ))))]
  have h1d : ∀ u : Fin d,
      (∫ x : ℝ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((k u : ℂ) * (x : ℂ)))) =
      if k u = 0 then (2 * Real.pi : ℂ) else 0 := fun u ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact intervalIntegral_exp_I_mul_int (k u)
  simp_rw [h1d]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have hex : ∃ u : Fin d, k u ≠ 0 := by
      by_contra! h0
      exact hk (funext h0)
    obtain ⟨u, hu⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

/-- Periodicity of the DTFT (`\label{app:fft}`): shifting $\omega$ by $2\pi m$
($m \in \mathbb{Z}^d$) leaves $\widehat{a}(\omega)$ unchanged. -/
theorem dtft_periodic {d : ℕ} (a : (Fin d → ℤ) → ℂ) (ω : Fin d → ℝ) (m : Fin d → ℤ) :
    dtft a (fun u ↦ ω u + 2 * Real.pi * (m u : ℝ)) = dtft a ω := by
  rw [dtft_def, dtft_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hdot : zDot k (fun u ↦ ω u + 2 * Real.pi * (m u : ℝ)) =
      zDot k ω + 2 * Real.pi * ((∑ u : Fin d, k u * m u : ℤ) : ℝ) := by
    simp only [zDot_def, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hdot]
  have hexp : -Complex.I * ((zDot k ω + 2 * Real.pi * ((∑ u : Fin d, k u * m u : ℤ) : ℝ) : ℝ) :
      ℂ) = -Complex.I * (zDot k ω : ℂ) +
        ((-(∑ u : Fin d, k u * m u) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- DTFT Fourier inversion in $\ell^1(\mathbb{Z}^d)$ (`\label{app:fft}`):
$a(k) = \frac{1}{(2\pi)^d}
\int_{(-\pi,\pi]^d} \widehat{a}(\omega)\,e^{\mathrm{i}\,k\cdot\omega}\,d\omega$. -/
theorem dtft_inversion {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k : Fin d → ℤ ↦ ‖a k‖) (k : Fin d → ℤ) :
    ((2 * Real.pi : ℂ) ^ d)⁻¹ *
        ∫ ω : Fin d → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi),
          dtft a ω * Complex.exp (Complex.I * (zDot k ω : ℂ)) =
      a k := by
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi)
  have hQ_meas : volume Q < ⊤ := by
    have hvol : (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) Q =
        ∏ _u : Fin d, (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi) :=
      Measure.pi_pi _ _
    change (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) Q < ⊤
    rw [hvol]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
  let f : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m ω ↦
    a m * Complex.exp (Complex.I * (zDot (k - m) ω : ℂ))
  have hind : (fun ω : Fin d → ℝ ↦ dtft a ω * Complex.exp (Complex.I * (zDot k ω : ℂ))) =
      fun ω : Fin d → ℝ ↦ ∑' m : Fin d → ℤ, f m ω := by
    ext ω
    have hsum : Summable fun m : Fin d → ℤ ↦
        a m * Complex.exp (-Complex.I * (zDot m ω : ℂ)) :=
      (summable_exp_mul_of_summable ha ω).of_norm
    rw [dtft_def, ← hsum.tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [zDot_sub]
    push_cast
    ring
  have hf_meas : ∀ m : Fin d → ℤ, AEStronglyMeasurable (f m) (volume.restrict Q) := fun m ↦ by
    have hcont : Continuous (f m) := by dsimp only [f]; fun_prop
    exact hcont.aestronglyMeasurable
  have hf_enorm : ∀ m : Fin d → ℤ, ∀ ω : Fin d → ℝ, ‖f m ω‖ₑ = ‖a m‖ₑ := fun m ω ↦ by
    dsimp only [f]
    rw [eNorm_mul]
    have hexp : ‖Complex.exp (Complex.I * (zDot (k - m) ω : ℂ))‖ₑ = 1 := by
      have hnorm : ‖Complex.exp (Complex.I * (zDot (k - m) ω : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I (zDot (k - m) ω : ℂ), Complex.norm_exp_ofReal_mul_I]
      rw [← eNorm_norm, hnorm, eNorm_one]
    rw [hexp, mul_one]
  have hf_lintegral : (∑' m : Fin d → ℤ, ∫⁻ ω : Fin d → ℝ in Q, ‖f m ω‖ₑ) ≠ ⊤ := by
    have hconst : ∀ m : Fin d → ℤ,
        ∫⁻ ω : Fin d → ℝ in Q, ‖f m ω‖ₑ = ‖a m‖ₑ * volume Q := fun m ↦ by
      simp_rw [hf_enorm m]
      rw [setLIntegral_const]
    simp_rw [hconst, ENNReal.tsum_mul_right]
    have ha_ne : ∑' m : Fin d → ℤ, ‖a m‖ₑ ≠ ⊤ := by
      have hof : (∑' m : Fin d → ℤ, ‖a m‖ₑ) = ∑' m : Fin d → ℤ, ENNReal.ofReal ‖a m‖ := by
        refine tsum_congr fun m ↦ ?_
        rw [ofReal_norm]
      rw [hof]
      exact ha.tsum_ofReal_ne_top
    exact ENNReal.mul_ne_top ha_ne hQ_meas.ne
  rw [hind]
  change ((2 * Real.pi : ℂ) ^ d)⁻¹ *
      ∫ ω : Fin d → ℝ in Q, (∑' m : Fin d → ℤ, f m ω) = a k
  rw [MeasureTheory.integral_tsum hf_meas hf_lintegral]
  have hterm : (fun m : Fin d → ℤ ↦ ∫ ω : Fin d → ℝ in Q, f m ω) =
      fun m : Fin d → ℤ ↦ if m = k then a k * (2 * Real.pi : ℂ) ^ d else 0 := by
    ext m
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, integral_pi_cube_exp_I_mul_zDot (k - m)]
    have heq : k - m = 0 ↔ m = k := sub_eq_zero.trans eq_comm
    rw [if_congr heq rfl rfl]
    split_ifs with hmk
    · subst hmk; rfl
    · rw [mul_zero]
  rw [hterm, tsum_ite_eq]
  have hpi_ne : (2 * Real.pi : ℂ) ^ d ≠ 0 := by
    refine pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  field_simp [hpi_ne]

/-- DTFT Fourier inversion on the cube $[-\pi, \pi]^d$ (`\label{app:fft}`) for finitely supported
sequences:
$a(k) = \frac{1}{(2\pi)^d}
\int_{(-\pi,\pi]^d} \widehat{a}(\omega)\,e^{\mathrm{i}\,k\cdot\omega}\,d\omega$. -/
theorem dtft_inversion_of_finitelySupported {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    {S : Finset (Fin d → ℤ)} (ha : ∀ m, m ∉ S → a m = 0) (k : Fin d → ℤ) :
    ((2 * Real.pi : ℂ) ^ d)⁻¹ *
        ∫ ω : Fin d → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioc (-Real.pi) Real.pi),
          dtft a ω * Complex.exp (Complex.I * (zDot k ω : ℂ)) =
      a k :=
  dtft_inversion (summable_of_ne_finset_zero (s := S) fun m hm ↦ by simp [ha m hm]) k

end DTFT

section FiniteDFT

/-- Finite $d$-dimensional periodic index set $I_N = \prod_{u=1}^d \mathbb{Z}/N_u\mathbb{Z}$
(Appendix `\label{app:fft}`). -/
abbrev GridIndex {d : ℕ} (N : Fin d → ℕ) : Type :=
  ∀ u : Fin d, ZMod (N u)

/-- Multidimensional discrete Fourier transform (`\label{app:fft}`):
$\widehat{a}(m) = \sum_{k \in I_N} a(k) \prod_{u=1}^d e^{-2\pi \mathrm{i} k_u m_u / N_u}$. -/
noncomputable def multiDFT {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a : GridIndex N → ℂ) (m : GridIndex N) : ℂ :=
  ∑ k : GridIndex N, a k * ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))

theorem multiDFT_def {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a : GridIndex N → ℂ) (m : GridIndex N) :
    multiDFT N a m = ∑ k : GridIndex N, a k * ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u)) := rfl

/-- Multidimensional inverse discrete Fourier transform (`\label{app:fft}`):
$a(k) = \left(\prod_{u=1}^d N_u\right)^{-1}
  \sum_{m \in I_N} \widehat{a}(m) \prod_{u=1}^d e^{2\pi \mathrm{i} k_u m_u / N_u}$. -/
noncomputable def invMultiDFT {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (b : GridIndex N → ℂ) (k : GridIndex N) : ℂ :=
  ((∏ u : Fin d, (N u : ℂ))⁻¹) *
    ∑ m : GridIndex N, b m * ∏ u : Fin d, ZMod.stdAddChar (k u * m u)

theorem invMultiDFT_def {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (b : GridIndex N → ℂ) (k : GridIndex N) :
    invMultiDFT N b k = ((∏ u : Fin d, (N u : ℂ))⁻¹) *
      ∑ m : GridIndex N, b m * ∏ u : Fin d, ZMod.stdAddChar (k u * m u) := rfl

/-- Exact multidimensional DFT character formula matches `exp (-2π i ∑ k_u m_u / N_u)`. -/
theorem prod_stdAddChar_eq_exp {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (k m : GridIndex N) :
    (∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ u : Fin d, ((k u).val : ℂ) * ((m u).val : ℂ) / (N u : ℂ)) := by
  have h1d : ∀ u : Fin d,
      ZMod.stdAddChar (-(k u * m u)) =
        Complex.exp (-2 * Real.pi * Complex.I *
          (((k u).val : ℂ) * ((m u).val : ℂ) / (N u : ℂ))) := by
    intro u
    have hcoe : -(k u * m u) = ((-((k u).val * (m u).val : ℤ) : ℤ) : ZMod (N u)) := by
      push_cast
      simp
    rw [hcoe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [h1d, ← Complex.exp_sum, Finset.mul_sum]

private lemma sum_zmod_stdAddChar {M : ℕ} [NeZero M] (t : ZMod M) :
    ∑ m : ZMod M, ZMod.stdAddChar (t * m) = if t = 0 then (M : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [ite_eq_right ht]
    have hmul : ∀ m : ZMod M, ZMod.stdAddChar (t * m) = ZMod.stdAddChar.mulShift t m := fun m ↦ rfl
    simp_rw [hmul]
    exact AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar M) ht)

private lemma sum_gridIndex_prod_stdAddChar {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (r : GridIndex N) :
    ∑ m : GridIndex N, (∏ u : Fin d, ZMod.stdAddChar (r u * m u)) =
      if r = 0 then ∏ u : Fin d, (N u : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun u (x : ZMod (N u)) ↦ ZMod.stdAddChar (r u * x))]
  simp_rw [sum_zmod_stdAddChar]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ite_eq_right hr]
    have hex : ∃ u : Fin d, r u ≠ 0 := by
      by_contra! h0
      exact hr (funext h0)
    obtain ⟨u, hu⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

/-- Multidimensional inverse DFT recovers any sequence `a` (`\label{app:fft}`). -/
@[simp]
theorem invMultiDFT_multiDFT {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a : GridIndex N → ℂ) :
    invMultiDFT N (multiDFT N a) = a := by
  ext k
  rw [invMultiDFT_def]
  simp_rw [multiDFT_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ ℓ : GridIndex N,
      (∑ m : GridIndex N, a ℓ * (∏ u : Fin d, ZMod.stdAddChar (-(ℓ u * m u))) *
          ∏ u : Fin d, ZMod.stdAddChar (k u * m u)) =
        a ℓ * if k - ℓ = 0 then ∏ u : Fin d, (N u : ℂ) else 0 := by
    intro ℓ
    have hre : (∑ m : GridIndex N, a ℓ * (∏ u : Fin d, ZMod.stdAddChar (-(ℓ u * m u))) *
          ∏ u : Fin d, ZMod.stdAddChar (k u * m u)) =
        a ℓ * ∑ m : GridIndex N, ∏ u : Fin d, ZMod.stdAddChar ((k u - ℓ u) * m u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hre]
    have hsub : (fun m : GridIndex N ↦ ∏ u : Fin d, ZMod.stdAddChar ((k u - ℓ u) * m u)) =
        fun m : GridIndex N ↦ ∏ u : Fin d, ZMod.stdAddChar ((k - ℓ) u * m u) := rfl
    rw [hsub, sum_gridIndex_prod_stdAddChar N (k - ℓ)]
  simp_rw [hinner]
  have heq : ∀ ℓ : GridIndex N, k - ℓ = 0 ↔ ℓ = k := fun ℓ ↦ sub_eq_zero.trans eq_comm
  simp_rw [heq]
  rw [Finset.sum_eq_single k (fun ℓ _ hne ↦ by simp [hne]) (fun hnot ↦ absurd (mem_univ k) hnot)]
  simp only [ite_true]
  have hprod_ne : (∏ u : Fin d, (N u : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N u))
  field_simp [hprod_ne]

/-- Multidimensional forward DFT after inverse DFT recovers any frequency array `b`
(`\label{app:fft}`). -/
@[simp]
theorem multiDFT_invMultiDFT {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (b : GridIndex N → ℂ) :
    multiDFT N (invMultiDFT N b) = b := by
  ext m
  rw [multiDFT_def]
  simp_rw [invMultiDFT_def]
  have hpull : (∑ k : GridIndex N, (∏ u : Fin d, (N u : ℂ))⁻¹ *
        (∑ ℓ : GridIndex N, b ℓ * ∏ u : Fin d, ZMod.stdAddChar (k u * ℓ u)) *
          ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))) =
      (∏ u : Fin d, (N u : ℂ))⁻¹ *
        ∑ ℓ : GridIndex N, ∑ k : GridIndex N,
          b ℓ * (∏ u : Fin d, ZMod.stdAddChar (k u * ℓ u)) *
            ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u)) := by
    conv_lhs =>
      arg 2
      ext k
      rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have hinner : ∀ ℓ : GridIndex N,
      (∑ k : GridIndex N, b ℓ * (∏ u : Fin d, ZMod.stdAddChar (k u * ℓ u)) *
          ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))) =
        b ℓ * if ℓ - m = 0 then ∏ u : Fin d, (N u : ℂ) else 0 := by
    intro ℓ
    have hre : (∑ k : GridIndex N, b ℓ * (∏ u : Fin d, ZMod.stdAddChar (k u * ℓ u)) *
          ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))) =
        b ℓ * ∑ k : GridIndex N, ∏ u : Fin d, ZMod.stdAddChar ((ℓ u - m u) * k u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hre]
    have hsub : (fun k : GridIndex N ↦ ∏ u : Fin d, ZMod.stdAddChar ((ℓ u - m u) * k u)) =
        fun k : GridIndex N ↦ ∏ u : Fin d, ZMod.stdAddChar ((ℓ - m) u * k u) := rfl
    rw [hsub, sum_gridIndex_prod_stdAddChar N (ℓ - m)]
  simp_rw [hinner]
  have heq : ∀ ℓ : GridIndex N, ℓ - m = 0 ↔ ℓ = m := fun ℓ ↦ sub_eq_zero
  simp_rw [heq]
  rw [Finset.sum_eq_single m (fun ℓ _ hne ↦ by simp [hne]) (fun hnot ↦ absurd (mem_univ m) hnot)]
  simp only [ite_true]
  have hprod_ne : (∏ u : Fin d, (N u : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N u))
  field_simp [hprod_ne]

/-- Circular convolution $a *_N b$ on the periodic box $I_N = \prod_u \mathbb{Z}/N_u\mathbb{Z}$
(`Definition \ref{def:circ-conv}`). -/
def circConv {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a b : GridIndex N → ℂ) (k : GridIndex N) : ℂ :=
  ∑ ℓ : GridIndex N, a ℓ * b (k - ℓ)

theorem circConv_def {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a b : GridIndex N → ℂ) (k : GridIndex N) :
    circConv N a b k = ∑ ℓ : GridIndex N, a ℓ * b (k - ℓ) := rfl

/-- DFT circular convolution theorem (`\label{app:fft}`):
$\widehat{a *_N b}(m) = \widehat{a}(m)\,\widehat{b}(m)$ for every $m \in I_N$. -/
theorem multiDFT_circConv {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a b : GridIndex N → ℂ) (m : GridIndex N) :
    multiDFT N (circConv N a b) m = multiDFT N a m * multiDFT N b m := by
  rw [multiDFT_def, multiDFT_def, multiDFT_def, Finset.sum_mul]
  simp_rw [circConv_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hbij : ∑ k : GridIndex N, a ℓ * b (k - ℓ) * ∏ u : Fin d, ZMod.stdAddChar (-(k u * m u)) =
      ∑ r : GridIndex N,
        (a ℓ * ∏ u : Fin d, ZMod.stdAddChar (-(ℓ u * m u))) *
          (b r * ∏ u : Fin d, ZMod.stdAddChar (-(r u * m u))) := by
    refine Fintype.sum_equiv (Equiv.subRight ℓ) _ _ fun k ↦ ?_
    simp only [Equiv.subRight_apply]
    have hprod : (∏ u : Fin d, ZMod.stdAddChar (-(k u * m u))) =
        (∏ u : Fin d, ZMod.stdAddChar (-(ℓ u * m u))) *
          ∏ u : Fin d, ZMod.stdAddChar (-((k u - ℓ u) * m u)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hprod]
    have harg : (fun u : Fin d ↦ -((k u - ℓ u) * m u)) =
        fun u : Fin d ↦ -((k - ℓ) u * m u) := rfl
    simp only [Pi.sub_apply] at harg ⊢
    ring
  exact hbij

/-- Circular convolution recovered via two forward multidimensional DFTs, pointwise multiplication,
and one inverse multidimensional DFT (`\label{app:fft}`). -/
theorem circConv_eq_invMultiDFT_mul {d : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (a b : GridIndex N → ℂ) :
    circConv N a b = invMultiDFT N (fun m ↦ multiDFT N a m * multiDFT N b m) := by
  have h : (fun m ↦ multiDFT N a m * multiDFT N b m) = multiDFT N (circConv N a b) := by
    ext m
    exact (multiDFT_circConv N a b m).symm
  rw [h, invMultiDFT_multiDFT]

end FiniteDFT

section ZeroPaddingAndComplexity

/-- Zero-padding embedding of a multi-index sequence `a : MultiSeq d` restricted to box
$\prod_u \{0, \dots, K_u\}$ onto the periodic grid $\prod_u \mathbb{Z}/L_u\mathbb{Z}$
(Remark `\label{rem:fft-cost}`, Appendix `\label{app:fft}`). -/
def zeroPad {d : ℕ} (L K : Fin d → ℕ) (a : MultiSeq d) : GridIndex L → ℂ :=
  fun x ↦ if ∀ u : Fin d, (x u).val ≤ K u then (a (fun u ↦ (x u).val) : ℂ) else 0

theorem zeroPad_def {d : ℕ} (L K : Fin d → ℕ) (a : MultiSeq d) (x : GridIndex L) :
    zeroPad L K a x = if ∀ u : Fin d, (x u).val ≤ K u then (a (fun u ↦ (x u).val) : ℂ) else 0 :=
  rfl

/-- Support bound for linear convolution (`\label{rem:fft-cost}`, `main.tex:551`):
if `a` vanishes outside `boxIic K` and `b` vanishes outside `boxIic M`, then `(a * b) k = 0`
whenever `¬ k ≤ K + M`. -/
theorem linearConv_eq_zero_of_not_le {d : ℕ} (K M : Fin d → ℕ)
    {a b : MultiSeq d}
    (ha : ∀ ℓ : Fin d → ℕ, (¬ ℓ ≤ K) → a ℓ = 0)
    (hb : ∀ m : Fin d → ℕ, (¬ m ≤ M) → b m = 0)
    (k : Fin d → ℕ) (hk : ¬ k ≤ K + M) :
    (a * b) k = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [mem_boxIic] at hℓ
  by_cases hℓK : ℓ ≤ K
  · have hkM : ¬ k - ℓ ≤ M := by
      intro hle
      apply hk
      intro u
      change k u ≤ K u + M u
      calc k u = ℓ u + (k u - ℓ u) := (Nat.add_sub_of_le (hℓ u)).symm
        _ ≤ K u + M u := Nat.add_le_add (hℓK u) (hle u)
    rw [hb (k - ℓ) hkM, mul_zero]
  · rw [ha ℓ hℓK, zero_mul]

/-- Zero-padding anti-aliasing theorem (`\label{rem:fft-cost}`, Appendix `\label{app:fft}`):
if `L u ≥ K u + M u + 1` for all `u`, `a` vanishes outside `boxIic K`, and `b` vanishes outside
`boxIic M`, then for every `k ≤ K + M` the linear convolution `(a * b) k` coincides with the
circular convolution `circConv L (zeroPad L K a) (zeroPad L M b)` evaluated at `(k mod L)`. -/
theorem linearConv_eq_zeroPad_circConv {d : ℕ} (L K M : Fin d → ℕ) [∀ u, NeZero (L u)]
    (hL : ∀ u : Fin d, K u + M u + 1 ≤ L u)
    {a b : MultiSeq d}
    (ha : ∀ ℓ : Fin d → ℕ, (¬ ℓ ≤ K) → a ℓ = 0)
    (hb : ∀ m : Fin d → ℕ, (¬ m ≤ M) → b m = 0)
    (k : Fin d → ℕ) (hk : k ≤ K + M) :
    ((a * b) k : ℂ) =
      circConv L (zeroPad L K a) (zeroPad L M b) (fun u ↦ (k u : ZMod (L u))) := by
  have hk_lt : ∀ u : Fin d, k u < L u := fun u ↦ by
    have h1 := hk u
    dsimp only [Pi.add_apply] at h1
    have h2 := hL u
    omega
  rw [mul_apply, circConv_def]
  push_cast
  let j : (Fin d → ℕ) → GridIndex L := fun ℓ u ↦ (ℓ u : ZMod (L u))
  have hsum_zero : ∀ x ∈ (Finset.univ : Finset (GridIndex L)),
      x ∉ Finset.image j (boxIic k) →
        zeroPad L K a x * zeroPad L M b ((fun u ↦ (k u : ZMod (L u))) - x) = 0 := by
    intro x _ hxnot
    by_cases hxK : ∀ u : Fin d, (x u).val ≤ K u
    · have hxk : ¬ (∀ u : Fin d, (x u).val ≤ k u) := by
        intro hle
        apply hxnot
        rw [Finset.mem_image]
        refine ⟨fun u ↦ (x u).val, mem_boxIic.mpr hle, ?_⟩
        ext u
        simp [j]
      rw [not_forall] at hxk
      obtain ⟨u₀, hu₀⟩ := hxk
      have hgt : k u₀ < (x u₀).val := lt_of_not_ge hu₀
      have hval_diff : (((k u₀ : ZMod (L u₀)) - x u₀).val) = L u₀ + k u₀ - (x u₀).val := by
        have hlt_x : (x u₀).val < L u₀ := ZMod.val_lt (x u₀)
        have heq_sub : ((k u₀ : ZMod (L u₀)) - x u₀) =
            ((L u₀ + k u₀ - (x u₀).val : ℕ) : ZMod (L u₀)) := by
          have hx_cast : x u₀ = ((x u₀).val : ZMod (L u₀)) := (ZMod.natCast_zmod_val (x u₀)).symm
          conv_lhs => rw [hx_cast]
          rw [show (L u₀ + k u₀ - (x u₀).val : ℕ) = (k u₀ + (L u₀ - (x u₀).val)) by omega]
          rw [Nat.cast_add, Nat.cast_sub hlt_x.le, ZMod.natCast_self]
          ring
        rw [heq_sub, ZMod.val_natCast_of_lt (by omega)]
      have hnotM : ¬ (∀ u : Fin d, ((k u : ZMod (L u)) - x u).val ≤ M u) := by
        intro hle
        have hle0 := hle u₀
        rw [hval_diff] at hle0
        have := hL u₀
        have := hxK u₀
        omega
      simp [zeroPad_def, hnotM]
    · simp [zeroPad_def, hxK]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image j (boxIic k))) hsum_zero]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_boxIic] at hℓ
    have hℓ_lt : ∀ u : Fin d, ℓ u < L u := fun u ↦ lt_of_le_of_lt (hℓ u) (hk_lt u)
    have hdiff_lt : ∀ u : Fin d, k u - ℓ u < L u :=
      fun u ↦ lt_of_le_of_lt (Nat.sub_le _ _) (hk_lt u)
    have hval1 : ∀ u : Fin d, (j ℓ u).val = ℓ u := fun u ↦ ZMod.val_natCast_of_lt (hℓ_lt u)
    have hval2 : ∀ u : Fin d, ((k u : ZMod (L u)) - j ℓ u).val = k u - ℓ u := fun u ↦ by
      have hsub : (k u : ZMod (L u)) - j ℓ u = ((k u - ℓ u : ℕ) : ZMod (L u)) := by
        simp [j, Nat.cast_sub (hℓ u)]
      rw [hsub, ZMod.val_natCast_of_lt (hdiff_lt u)]
    rw [zeroPad_def, zeroPad_def]
    have ha_val : (if ∀ u : Fin d, (j ℓ u).val ≤ K u then
        (a (fun u ↦ (j ℓ u).val) : ℂ) else 0) = (a ℓ : ℂ) := by
      have hcond : (∀ u : Fin d, (j ℓ u).val ≤ K u) ↔ ℓ ≤ K := by
        simp_rw [hval1]; rfl
      have harg : (fun u : Fin d ↦ (j ℓ u).val) = ℓ := funext hval1
      rw [if_congr hcond (by rw [harg]) rfl]
      split_ifs with hle
      · rfl
      · exact congrArg (fun r : ℝ ↦ (r : ℂ)) (ha ℓ hle).symm
    have hb_val : (if ∀ u : Fin d, (((fun u ↦ (k u : ZMod (L u))) - j ℓ) u).val ≤ M u then
        (b (fun u ↦ (((fun u ↦ (k u : ZMod (L u))) - j ℓ) u).val) : ℂ) else 0) =
        (b (k - ℓ) : ℂ) := by
      have hcond : (∀ u : Fin d, (((fun u ↦ (k u : ZMod (L u))) - j ℓ) u).val ≤ M u) ↔
          k - ℓ ≤ M := by
        have hval2' : ∀ u : Fin d, (((fun u ↦ (k u : ZMod (L u))) - j ℓ) u).val = (k - ℓ) u :=
          fun u ↦ hval2 u
        simp_rw [hval2']; rfl
      have harg : (fun u ↦ (((fun u ↦ (k u : ZMod (L u))) - j ℓ) u).val) = k - ℓ := funext hval2
      rw [if_congr hcond (by rw [harg]) rfl]
      split_ifs with hle
      · rfl
      · exact congrArg (fun r : ℝ ↦ (r : ℂ)) (hb (k - ℓ) hle).symm
    rw [ha_val, hb_val]
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [Finset.mem_coe, mem_boxIic] at hℓ₁ hℓ₂
    ext u
    have hu := congrArg (fun g : GridIndex L ↦ (g u).val) heq
    simpa [j, ZMod.val_natCast_of_lt (lt_of_le_of_lt (hℓ₁ u) (hk_lt u)),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (hℓ₂ u) (hk_lt u))] using hu

/-- Direct multi-index convolution operation count $\prod_{u=1}^d (K_u + 1)(M_u + 1)$
(`\label{rem:fft-cost}`). -/
def directConvOpCount {d : ℕ} (K M : Fin d → ℕ) : ℕ :=
  ∏ u : Fin d, (K u + 1) * (M u + 1)

theorem directConvOpCount_symm {d : ℕ} (K : Fin d → ℕ) :
    directConvOpCount K K = ∏ u : Fin d, (K u + 1) ^ 2 := by
  simp [directConvOpCount, sq]

/-- Separable $d$-dimensional FFT operation count estimate $N_L \sum_{u=1}^d \log L_u$
where $N_L = \prod_{u=1}^d L_u$ (`\label{rem:fft-cost}`, Appendix `\label{app:fft}`). -/
noncomputable def separableFFTWork {d : ℕ} (L : Fin d → ℕ) : ℝ :=
  (∏ u : Fin d, (L u : ℝ)) * ∑ u : Fin d, Real.log (L u)

theorem separableFFTWork_nonneg {d : ℕ} {L : Fin d → ℕ} (hL : ∀ u, 1 ≤ L u) :
    0 ≤ separableFFTWork L := by
  unfold separableFFTWork
  refine mul_nonneg (Finset.prod_nonneg fun u _ ↦ Nat.cast_nonneg _) ?_
  refine Finset.sum_nonneg fun u _ ↦ Real.log_nonneg (by exact_mod_cast hL u)

/-- Remark `\label{rem:newton-fft}`: two polynomials supported in the box $\{0,\dots,2m-1\}^d$
have product supported in $\{0,\dots,4m-2\}^d$, so padding lengths $L_u \ge 4m - 1$ suffice to
compute the product via $d$-dimensional circular convolution before truncating to total
degree $< 2m$. -/
theorem newton_box_embed_trunc {d m : ℕ} (hm : 1 ≤ m) (L : Fin d → ℕ) [∀ u, NeZero (L u)]
    (hL : ∀ u : Fin d, 4 * m - 1 ≤ L u)
    {a b : MultiSeq d}
    (ha : ∀ ℓ : Fin d → ℕ, (¬ ℓ ≤ fun _ ↦ 2 * m - 1) → a ℓ = 0)
    (hb : ∀ m' : Fin d → ℕ, (¬ m' ≤ fun _ ↦ 2 * m - 1) → b m' = 0)
    (k : Fin d → ℕ) (hk : l1Norm k < 2 * m) :
    ((a * b) k : ℂ) =
      circConv L (zeroPad L (fun _ ↦ 2 * m - 1) a) (zeroPad L (fun _ ↦ 2 * m - 1) b)
        (fun u ↦ (k u : ZMod (L u))) := by
  have hbox : k ≤ (fun _ ↦ 2 * m - 1) + (fun _ ↦ 2 * m - 1) := by
    intro u
    have hku : k u ≤ l1Norm k :=
      Finset.single_le_sum (fun v _ ↦ Nat.zero_le (k v)) (Finset.mem_univ u)
    dsimp only [Pi.add_apply]
    omega
  refine linearConv_eq_zeroPad_circConv L (fun _ ↦ 2 * m - 1) (fun _ ↦ 2 * m - 1) ?_ ha hb k hbox
  intro u
  have := hL u
  omega

end ZeroPaddingAndComplexity

section MatrixDFT

/-- Entrywise multidimensional DFT of matrix-valued finite-grid arrays (`\label{app:fft}`
final Remark). -/
noncomputable def matrixMultiDFT {d r : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (A : GridIndex N → Matrix (Fin r) (Fin r) ℂ) (m : GridIndex N) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ multiDFT N (fun k ↦ A k i j) m

/-- Matrix-valued circular convolution on $I_N$ (Appendix `\label{app:fft}`):
$(A *_N B)(k) = \sum_{\ell \in I_N} A(\ell)\, B(k - \ell)$ using matrix multiplication. -/
def matrixCircConv {d r : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (A B : GridIndex N → Matrix (Fin r) (Fin r) ℂ) (k : GridIndex N) :
    Matrix (Fin r) (Fin r) ℂ :=
  ∑ ℓ : GridIndex N, A ℓ * B (k - ℓ)

/-- Matrix DFT convolution theorem (Appendix `\label{app:fft}` final Remark):
entrywise DFT transforms matrix circular convolution into pointwise matrix multiplication
$\widehat{A *_N B}(m) = \widehat{A}(m)\,\widehat{B}(m)$. -/
theorem matrixMultiDFT_matrixCircConv {d r : ℕ} (N : Fin d → ℕ) [∀ u, NeZero (N u)]
    (A B : GridIndex N → Matrix (Fin r) (Fin r) ℂ) (m : GridIndex N) :
    matrixMultiDFT N (matrixCircConv N A B) m =
      matrixMultiDFT N A m * matrixMultiDFT N B m := by
  ext i j
  rw [matrixMultiDFT, Matrix.of_apply, Matrix.mul_apply]
  have hconv_entry : (fun k ↦ matrixCircConv N A B k i j) =
      fun k ↦ ∑ s : Fin r, circConv N (fun ℓ ↦ A ℓ i s) (fun ℓ' ↦ B ℓ' s j) k := by
    ext k
    simp only [matrixCircConv, Matrix.sum_apply, Matrix.mul_apply, circConv_def]
    exact Finset.sum_comm
  rw [hconv_entry, multiDFT_def]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs := multiDFT_circConv N (fun ℓ ↦ A ℓ i s) (fun ℓ' ↦ B ℓ' s j) m
  rw [multiDFT_def, multiDFT_def, multiDFT_def] at hs
  rw [hs, matrixMultiDFT, matrixMultiDFT, Matrix.of_apply, Matrix.of_apply,
    multiDFT_def, multiDFT_def]

end MatrixDFT

end Papers.arxiv_2606_31455

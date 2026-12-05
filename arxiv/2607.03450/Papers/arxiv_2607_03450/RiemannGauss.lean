module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03450.RiemannUpper
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Defs.Filter

/-!
# Quadratic Gauss Sums, Smooth Test Functions, and Poisson Summation for Riemann's Function

Develops the exponential-sum and Fourier-analytic ingredients for the lower variation bound of
`riemannFunc`: exact quadratic Gauss-sum modulus `Real.sqrt q`, compactly supported smooth test
functions `bumpPhi` and `testG`, scaled Schwartz-decay windows `testF`, Poisson summation
`tsum_gauss_poisson`, and the termwise integral identity `riemann_pair_bump_eq`.

## Main declarations

- `norm_gaussSum_eq_sqrt`: modulus of complete quadratic Gauss sums for odd `q` and coprime `m`.
- `bumpPhi`, `bumpPhi_contDiff`, `bumpPhi_iteratedDeriv_eq_zero_of_notMem`: smooth compactly
  supported test kernel on `[-1, 1]` with nonnegative Fourier transform.
- `testG`, `testG_fourier_decay`, `fourier_testG_zero_pos`, `testF`, `fourier_testF_eq`:
  frequency-localized test kernels and quadratic Fourier decay bounds.
- `tsum_gauss_poisson`, `riemann_pair_bump_eq`: Poisson summation tail estimate and Riemann-series
  pairing identity against derivatives of `bumpPhi`.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`, Section 4.1 (`\label{p-var-R}`,
lower-bound Fourier and Gauss-sum analysis).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform NNReal Real SchwartzMap
  Topology

namespace Papers.arxiv_2607_03450

/-! ### Lower bound: infinite `p`-variation on `[0, 2]` for `0 < p < 4 / 3` -/

/-- Modulus `√q` of a complete quadratic Gauss sum for odd `q` and `Nat.Coprime m q`. -/
lemma norm_gaussSum_eq_sqrt {q : ℕ} (hq : Odd q) (m : ℕ) (hm : Nat.Coprime m q) (l : ℤ) :
    ‖∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (a : ℝ) ^ 2 + (l : ℝ) * (a : ℝ)) / (q : ℝ)))‖ = Real.sqrt q := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  let S : ℂ := ∑ a : ZMod q,
    ZMod.stdAddChar ((m : ZMod q) * a ^ 2 + (l : ZMod q) * a)
  have hS_eq : ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (a : ℝ) ^ 2 + (l : ℝ) * (a : ℝ)) / (q : ℝ))) = S := by
    refine Finset.sum_bij (fun (a : ℕ) _ ↦ (a : ZMod q))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have h1 := congr_arg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at h1)
      (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
      fun a _ ↦ ?_
    have hcoe := ZMod.stdAddChar_coe (N := q) ((m : ℤ) * (a : ℤ) ^ 2 + l * (a : ℤ))
    rw [show (((m : ℤ) * (a : ℤ) ^ 2 + l * (a : ℤ) : ℤ) : ZMod q) =
        (m : ZMod q) * (a : ZMod q) ^ 2 + (l : ZMod q) * (a : ZMod q) by push_cast; ring] at hcoe
    rw [hcoe]; congr 1; push_cast; ring
  have hconj : ∀ x : ZMod q, star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := fun x ↦ by
    have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    have hmul : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hneg : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hne : ZMod.stdAddChar x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_left_cancel₀ hne (hmul.trans hneg.symm)
  have h2m : IsUnit (((2 * m : ℕ) : ZMod q)) :=
    (ZMod.isUnit_iff_coprime (2 * m) q).mpr (hq.coprime_two_left.mul_left hm)
  have hSS : S * star S = (q : ℂ) := by
    calc S * star S
        = ∑ a : ZMod q, ∑ b : ZMod q,
            ZMod.stdAddChar (((m : ZMod q) * a ^ 2 + (l : ZMod q) * a) -
              ((m : ZMod q) * b ^ 2 + (l : ZMod q) * b)) := by
          dsimp only [S]; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hconj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
      _ = ∑ b : ZMod q, ∑ d : ZMod q,
            ZMod.stdAddChar (b * ((2 * m : ZMod q) * d) +
              ((m : ZMod q) * d ^ 2 + (l : ZMod q) * d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          let eAdd : ZMod q ≃ ZMod q :=
            ⟨fun d ↦ b + d, fun d ↦ -b + d, fun d ↦ by ring, fun d ↦ by ring⟩
          refine (Fintype.sum_equiv eAdd _ _ fun d ↦ ?_).symm
          rw [show eAdd d = b + d from rfl]
          congr 1; ring
      _ = ∑ d : ZMod q, ZMod.stdAddChar ((m : ZMod q) * d ^ 2 + (l : ZMod q) * d) *
            ∑ b : ZMod q, ZMod.stdAddChar (b * ((2 * m : ZMod q) * d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← AddChar.map_add_eq_mul, add_comm]
      _ = ∑ d : ZMod q, ZMod.stdAddChar ((m : ZMod q) * d ^ 2 + (l : ZMod q) * d) *
            (if ((2 * m : ℕ) : ZMod q) * d = 0 then (q : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hsh := AddChar.sum_mulShift (((2 * m : ℕ) : ZMod q) * d)
            (ZMod.isPrimitive_stdAddChar q)
          push_cast at hsh ⊢
          rw [hsh, ZMod.card]
      _ = (q : ℂ) := by
          have heq : ∀ d : ZMod q, (((2 * m : ℕ) : ZMod q) * d = 0) ↔ d = 0 := fun d ↦
            h2m.mul_right_eq_zero
          simp_rw [heq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, AddChar.map_zero_eq_one, one_mul]
  have hsq : ‖S‖ ^ 2 = (q : ℝ) := by
    have hre := congr_arg Complex.re hSS
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, Complex.natCast_re] at hre
    exact hre
  rw [hS_eq, ← hsq, Real.sqrt_sq (norm_nonneg S)]

private noncomputable def bumpChi : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Even smooth compactly supported kernel on `[-1, 1]` obtained by self-convolution. -/
noncomputable def bumpPhi (x : ℝ) : ℝ :=
  (bumpChi ⋆[ContinuousLinearMap.mul ℝ ℝ] bumpChi) x

private lemma bumpPhi_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : bumpPhi x = 0 := by
  dsimp only [bumpPhi, MeasureTheory.convolution]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [ContinuousLinearMap.mul_apply']
  by_cases hy : (1 / 2 : ℝ) ≤ |y|
  · have hz : bumpChi y = 0 := bumpChi.zero_of_le_dist (by simpa [Real.dist_eq, bumpChi] using hy)
    simp [hz]
  · push Not at hy
    have hxy : (1 / 2 : ℝ) ≤ |x - y| := by
      have htri := abs_sub_abs_le_abs_sub x y
      linarith
    have hz : bumpChi (x - y) = 0 :=
      bumpChi.zero_of_le_dist (by simpa [Real.dist_eq, bumpChi] using hxy)
    simp [hz]

/-- Smoothness of `bumpPhi`. -/
lemma bumpPhi_contDiff : ContDiff ℝ ∞ bumpPhi :=
  bumpChi.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    bumpChi.continuous.locallyIntegrable bumpChi.contDiff

private lemma bumpPhi_hasCompactSupport : HasCompactSupport bumpPhi := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx ↦ ?_
  by_contra hnot
  have h1 : 1 ≤ |x| := by
    rcases not_and_or.mp hnot with h | h
    · linarith [neg_le_abs x]
    · linarith [le_abs_self x]
  exact hx (bumpPhi_eq_zero_of_one_le_abs h1)

/-- Vanishing of all iterated derivatives of `bumpPhi` outside `[-1, 1]`. -/
lemma bumpPhi_iteratedDeriv_eq_zero_of_notMem (j : ℕ) {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) :
    iteratedDeriv j bumpPhi t = 0 := by
  have hts : tsupport bumpPhi ⊆ Icc (-1 : ℝ) 1 :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (bumpPhi_eq_zero_of_one_le_abs (by
        rcases not_and_or.mp hnot with h | h
        · linarith [neg_le_abs x]
        · linarith [le_abs_self x]))) isClosed_Icc
  have hnot : t ∉ tsupport (iteratedFDeriv ℝ j bumpPhi) :=
    fun h ↦ ht (hts (tsupport_iteratedFDeriv_subset j h))
  have h0 : iteratedFDeriv ℝ j bumpPhi t = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hnorm : ‖iteratedDeriv j bumpPhi t‖ = 0 := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h0, norm_zero]
  exact norm_eq_zero.mp hnorm

private noncomputable def bumpPhiC (x : ℝ) : ℂ := (bumpPhi x : ℂ)

private noncomputable def bumpPhiS : 𝓢(ℝ, ℂ) :=
  (bumpPhi_hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpPhi_contDiff)

private noncomputable def Φ : 𝓢(ℝ, ℂ) := 𝓕 bumpPhiS

private noncomputable def bumpChiHat (ξ : ℝ) : ℝ :=
  ∫ t : ℝ, Real.cos (2 * Real.pi * t * ξ) * bumpChi t

private noncomputable def bumpPhiHat (ξ : ℝ) : ℝ := bumpChiHat ξ ^ 2

private lemma Φ_eq_bumpPhiHat (ξ : ℝ) : Φ ξ = (bumpPhiHat ξ : ℂ) := by
  let chiC : ℝ → ℂ := fun t ↦ (bumpChi t : ℂ)
  have hchi_int : Integrable chiC volume :=
    (Complex.ofRealCLM.continuous.comp bumpChi.continuous).integrable_of_hasCompactSupport
      (bumpChi.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hconv : bumpPhiC = chiC ⋆[ContinuousLinearMap.mul ℂ ℂ] chiC := by
    ext x
    dsimp only [bumpPhiC, bumpPhi, MeasureTheory.convolution, chiC]
    have hint : Integrable (fun y ↦ bumpChi y * bumpChi (x - y)) volume :=
      (bumpChi.continuous.mul (bumpChi.continuous.comp (continuous_const.sub continuous_id))
        |>.integrable_of_hasCompactSupport (bumpChi.hasCompactSupport.mul_right))
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint
    simpa [ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply] using hcomm.symm
  have hF_conv : Φ ξ = 𝓕 chiC ξ * 𝓕 chiC ξ := by
    have hcoe : (bumpPhiS : ℝ → ℂ) = bumpPhiC := rfl
    change 𝓕 (bumpPhiS : ℝ → ℂ) ξ = _
    rw [hcoe, hconv]
    exact Real.fourier_mul_convolution_eq hchi_int hchi_int ξ
  have hchi_hat : 𝓕 chiC ξ = (bumpChiHat ξ : ℂ) := by
    have hin : ∀ t : ℝ, inner ℝ t ξ = t * ξ := fun t ↦ mul_comm ξ t
    rw [Real.fourier_eq']; simp_rw [hin]
    have hre_int : Integrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t * ξ) * bumpChi t) volume :=
      ((Real.continuous_cos.comp (by fun_prop)).mul
        bumpChi.continuous).integrable_of_hasCompactSupport (bumpChi.hasCompactSupport.mul_left)
    have him_int : Integrable (fun t : ℝ ↦ -(Real.sin (2 * Real.pi * t * ξ) * bumpChi t)) volume :=
      ((((Real.continuous_sin.comp (by fun_prop)).mul
        bumpChi.continuous)).neg).integrable_of_hasCompactSupport
        ((bumpChi.hasCompactSupport.mul_left).neg)
    have him_zero : ∫ t : ℝ, -(Real.sin (2 * Real.pi * t * ξ) * bumpChi t) = 0 := by
      have hneg : ∫ t : ℝ, -(Real.sin (2 * Real.pi * (-t) * ξ) * bumpChi (-t)) =
          ∫ t : ℝ, -(Real.sin (2 * Real.pi * t * ξ) * bumpChi t) :=
        integral_neg_eq_self (fun t : ℝ ↦ -(Real.sin (2 * Real.pi * t * ξ) * bumpChi t)) volume
      have hodd : (fun t : ℝ ↦ -(Real.sin (2 * Real.pi * (-t) * ξ) * bumpChi (-t))) =
          fun t : ℝ ↦ -(-(Real.sin (2 * Real.pi * t * ξ) * bumpChi t)) := by
        ext t; rw [bumpChi.neg t, show 2 * Real.pi * (-t) * ξ = -(2 * Real.pi * t * ξ) by ring,
          Real.sin_neg]; ring
      rw [hodd, integral_neg] at hneg
      exact eq_zero_of_neg_eq hneg
    have hsplit : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (t * ξ)) * Complex.I) • chiC t) =
        fun t : ℝ ↦ Complex.ofRealCLM (Real.cos (2 * Real.pi * t * ξ) * bumpChi t) +
          Complex.I * Complex.ofRealCLM (-(Real.sin (2 * Real.pi * t * ξ) * bumpChi t)) := by
      ext t
      rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -2 * Real.pi * (t * ξ) = -(2 * Real.pi * t * ξ) by ring,
        Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofRealCLM_apply, chiC]; push_cast; ring
    rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
      integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
      Complex.ofRealCLM.integral_comp_comm him_int, him_zero, map_zero, mul_zero, add_zero]
    rfl
  rw [hF_conv, hchi_hat, bumpPhiHat, sq, Complex.ofReal_mul]

private lemma bumpPhiHat_nonneg (ξ : ℝ) : 0 ≤ bumpPhiHat ξ := sq_nonneg _

private lemma bumpPhiHat_neg (ξ : ℝ) : bumpPhiHat (-ξ) = bumpPhiHat ξ := by
  simp only [bumpPhiHat, bumpChiHat, mul_neg, Real.cos_neg]

private lemma bumpPhiHat_zero_ge : (1 / 4 : ℝ) ≤ bumpPhiHat 0 := by
  have hint : Integrable (fun t : ℝ ↦ bumpChi t) volume :=
    bumpChi.continuous.integrable_of_hasCompactSupport bumpChi.hasCompactSupport
  have h1 : (1 / 2 : ℝ) ≤ bumpChiHat 0 := by
    have hset : ∫ t in Icc (-1 / 4 : ℝ) (1 / 4), bumpChi t ≤ ∫ t : ℝ, bumpChi t :=
      setIntegral_le_integral hint (Eventually.of_forall fun t ↦ bumpChi.nonneg' t)
    have heq : ∫ t in Icc (-1 / 4 : ℝ) (1 / 4), bumpChi t = 1 / 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
      have hcongr : ∫ t in (-1 / 4 : ℝ)..(1 / 4), bumpChi t =
          ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)] at ht
          exact bumpChi.one_of_mem_closedBall (by
            rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
            dsimp [bumpChi]; constructor <;> linarith [ht.1, ht.2])
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
    simpa [bumpChiHat] using heq.symm.trans_le hset
  dsimp only [bumpPhiHat]; nlinarith

/-- Frequency-side Schwartz-class test kernel `v^(2j - 2) * Φ(-v^2 / 2)`. -/
noncomputable def testG (j : ℕ) (v : ℝ) : ℂ := ((v : ℂ) ^ (2 * j - 2)) * Φ (-v ^ 2 / 2)

private lemma norm_iteratedDeriv_Phi_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℝ) (d : ℕ), d ≤ 8 →
      |v| ^ d * ‖iteratedDeriv r (Φ : ℝ → ℂ) (-v ^ 2 / 2)‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Φ.decay' 0 r
  obtain ⟨C₄, hC₄⟩ := Φ.decay' 4 r
  refine ⟨max (max C₀ (16 * C₄)) 0, le_max_right _ _, fun v d hd ↦ ?_⟩
  let u : ℝ := -v ^ 2 / 2
  have hnorm : ‖iteratedDeriv r (Φ : ℝ → ℂ) u‖ = ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := (Φ : ℝ → ℂ))]
  rw [hnorm]
  by_cases hv : |v| ≤ 1
  · have hvd : |v| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
    have h0 : ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖ ≤ C₀ := by
      have h' := hC₀ u
      rw [pow_zero, one_mul] at h'
      exact h'
    calc |v| ^ d * ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖
        ≤ 1 * C₀ := mul_le_mul hvd h0 (norm_nonneg _) zero_le_one
      _ = C₀ := one_mul C₀
      _ ≤ max (max C₀ (16 * C₄)) 0 := (le_max_left _ _).trans (le_max_left _ _)
  · push Not at hv
    have hvd : |v| ^ d ≤ 16 * ‖u‖ ^ 4 := by
      have hu : ‖u‖ = v ^ 2 / 2 := by
        dsimp only [u]; rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg v),
          abs_of_pos (by norm_num)]
      rw [hu, show 16 * (v ^ 2 / 2) ^ 4 = |v| ^ 8 by rw [← sq_abs v]; ring]
      exact pow_le_pow_right₀ hv.le hd
    have h4 : ‖u‖ ^ 4 * ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖ ≤ C₄ := hC₄ u
    calc |v| ^ d * ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖
        ≤ (16 * ‖u‖ ^ 4) * ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖ :=
          mul_le_mul_of_nonneg_right hvd (norm_nonneg _)
      _ = 16 * (‖u‖ ^ 4 * ‖iteratedFDeriv ℝ r (Φ : ℝ → ℂ) u‖) := by ring
      _ ≤ 16 * C₄ := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ max (max C₀ (16 * C₄)) 0 := (le_max_right _ _).trans (le_max_left _ _)

private lemma testG_contDiff (j : ℕ) : ContDiff ℝ 2 (testG j) := by
  have hPhi : ContDiff ℝ 2 (Φ : ℝ → ℂ) := (Φ.smooth 2).of_le (by norm_num)
  have hu : ContDiff ℝ 2 (fun v : ℝ ↦ -v ^ 2 / 2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.pow (2 * j - 2)).mul (hPhi.comp hu)

private lemma integrable_of_one_add_sq_mul_le {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ v : ℝ, (1 + v ^ 2) * ‖g v‖ ≤ K) : Integrable g volume := by
  have hK0 : 0 ≤ K := (mul_nonneg (by positivity) (norm_nonneg (g 0))).trans (hK 0)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  exact ((le_div_iff₀' (by positivity : 0 < 1 + v ^ 2)).mpr (hK v)).trans_eq (div_eq_mul_inv _ _)

private lemma isBigO_rpow_neg_two_of_one_add_sq_mul_le {g : ℝ → ℂ} {K : ℝ}
    (hK : ∀ v : ℝ, (1 + v ^ 2) * ‖g v‖ ≤ K) :
    g =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hK0 : 0 ≤ K := (mul_nonneg (by positivity) (norm_nonneg (g 0))).trans (hK 0)
  refine Asymptotics.IsBigO.of_bound K (Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1,
    isCompact_closedBall 0 1, fun v hv ↦ ?_⟩)
  have hv1 : 1 < |v| := by simpa [Real.dist_eq] using hv
  have hv0 : 0 < v ^ 2 := sq_pos_of_ne_zero (fun h0 ↦ by simp [h0] at hv1; linarith)
  have hbd : ‖g v‖ ≤ K / (1 + v ^ 2) := (le_div_iff₀' (by positivity)).mpr (hK v)
  have hinv : K / (1 + v ^ 2) ≤ K * ‖|v| ^ (-2 : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _), Real.rpow_neg (abs_nonneg v),
      Real.rpow_two, sq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hv0 (by linarith)) hK0
  exact hbd.trans hinv

/-- Quadratic decay of `testG j` and its Fourier transform for `j = 2` or `j = 3`. -/
lemma testG_fourier_decay {j : ℕ} (hj : j = 2 ∨ j = 3) :
    ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧
      (∀ v : ℝ, (1 + v ^ 2) * ‖testG j v‖ ≤ K₀) ∧
      (∀ w : ℝ, (1 + w ^ 2) * ‖𝓕 (testG j) w‖ ≤ K₁) := by
  set m : ℕ := 2 * j - 2
  have hm2 : 2 ≤ m := by rcases hj with rfl | rfl <;> norm_num [m]
  have hm4 : m ≤ 4 := by rcases hj with rfl | rfl <;> norm_num [m]
  let Φ₀ : ℝ → ℂ := Φ
  let Φ₁ : ℝ → ℂ := deriv Φ₀
  let Φ₂ : ℝ → ℂ := deriv Φ₁
  have hPhi_cd : ContDiff ℝ ((2 : ℕ) + 1) Φ₀ := (Φ.smooth 3).of_le (by norm_num)
  have hPhi₁_cd : ContDiff ℝ 2 Φ₁ := (contDiff_succ_iff_deriv.mp hPhi_cd).2.2
  have hPhi₀_d : ∀ u : ℝ, HasDerivAt Φ₀ (Φ₁ u) u := fun u ↦
    ((hPhi_cd.differentiable (by norm_num)) u).hasDerivAt
  have hPhi₁_d : ∀ u : ℝ, HasDerivAt Φ₁ (Φ₂ u) u := fun u ↦
    ((hPhi₁_cd.differentiable (by norm_num)) u).hasDerivAt
  have hPhi_iter1 : Φ₁ = iteratedDeriv 1 Φ₀ := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have hPhi_iter2 : Φ₂ = iteratedDeriv 2 Φ₀ := by
    rw [iteratedDeriv_eq_iterate]; rfl
  let u : ℝ → ℝ := fun v ↦ -v ^ 2 / 2
  have hu_d : ∀ v : ℝ, HasDerivAt u (-v) v := fun v ↦ by
    have h := (hasDerivAt_pow 2 v).neg.div_const 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    rwa [show -(2 * v) / 2 = -v by ring] at h
  let d₁ : ℝ → ℂ := fun v ↦
    ((m : ℂ) * (v : ℂ) ^ (m - 1)) * Φ₀ (u v) - (v : ℂ) ^ (m + 1) * Φ₁ (u v)
  let d₂ : ℝ → ℂ := fun v ↦
    (((m * (m - 1) : ℕ) : ℂ) * (v : ℂ) ^ (m - 2)) * Φ₀ (u v) -
      (((2 * m + 1 : ℕ) : ℂ) * (v : ℂ) ^ m) * Φ₁ (u v) +
      (v : ℂ) ^ (m + 2) * Φ₂ (u v)
  have hd₁ : ∀ v : ℝ, HasDerivAt (testG j) (d₁ v) v := fun v ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ m) ((m : ℂ) * (v : ℂ) ^ (m - 1)) v := by
      simpa using (hasDerivAt_pow m (v : ℂ)).comp_ofReal
    have hcomp : HasDerivAt (fun x : ℝ ↦ Φ₀ (u x)) (Φ₁ (u v) * ((-v : ℝ) : ℂ)) v := by
      have h := (hPhi₀_d (u v)).scomp v (hu_d v)
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using h
    have hmul := hpow.mul hcomp
    have h_fun : (fun x : ℝ ↦ (x : ℂ) ^ m) * (fun x ↦ Φ₀ (u x)) = testG j := funext fun _ ↦ rfl
    rw [h_fun] at hmul
    refine hmul.congr_deriv ?_
    dsimp only [d₁, u]; rw [Complex.ofReal_neg]; ring
  have hderiv1 : deriv (testG j) = d₁ := funext fun v ↦ (hd₁ v).deriv
  have hd₂ : ∀ v : ℝ, HasDerivAt d₁ (d₂ v) v := fun v ↦ by
    have hp1 : HasDerivAt (fun x : ℝ ↦ ((m : ℂ) * (x : ℂ) ^ (m - 1)))
        (((m * (m - 1) : ℕ) : ℂ) * (v : ℂ) ^ (m - 2)) v := by
      have h := ((hasDerivAt_pow (m - 1) (v : ℂ)).comp_ofReal).const_mul (m : ℂ)
      convert h using 1; rw [Nat.cast_mul, show m - 1 - 1 = m - 2 by omega]; ring
    have hc0 : HasDerivAt (fun x : ℝ ↦ Φ₀ (u x)) (Φ₁ (u v) * ((-v : ℝ) : ℂ)) v := by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using (hPhi₀_d (u v)).scomp v (hu_d v)
    have hp2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (v : ℂ) ^ m) v := by
      simpa using (hasDerivAt_pow (m + 1) (v : ℂ)).comp_ofReal
    have hc1 : HasDerivAt (fun x : ℝ ↦ Φ₁ (u x)) (Φ₂ (u v) * ((-v : ℝ) : ℂ)) v := by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using (hPhi₁_d (u v)).scomp v (hu_d v)
    have h_raw := (hp1.mul hc0).sub (hp2.mul hc1)
    have h_fun : (fun x : ℝ ↦ ((m : ℂ) * (x : ℂ) ^ (m - 1))) * (fun x ↦ Φ₀ (u x)) -
        (fun x : ℝ ↦ (x : ℂ) ^ (m + 1)) * (fun x ↦ Φ₁ (u x)) = d₁ := funext fun _ ↦ rfl
    rw [h_fun] at h_raw
    refine h_raw.congr_deriv ?_
    dsimp only [d₂, u]
    have hm_sub : ((v : ℂ) ^ (m - 1) * (-v : ℂ)) = -(v : ℂ) ^ m := by
      rcases m with _ | k
      · omega
      · simp [pow_succ]
    have hm_sub' : (m : ℂ) * (v : ℂ) ^ (m - 1) * (Φ₁ (-v ^ 2 / 2) * -(v : ℂ)) =
        -((m : ℂ) * (v : ℂ) ^ m * Φ₁ (-v ^ 2 / 2)) := by
      rw [mul_comm (Φ₁ _), ← mul_assoc, mul_assoc (m : ℂ), hm_sub]; ring
    rw [Complex.ofReal_neg, hm_sub']; push_cast; ring
  have hderiv2 : iteratedDeriv 2 (testG j) = d₂ := by
    rw [iteratedDeriv_eq_iterate]; change deriv (deriv (testG j)) = d₂
    rw [hderiv1]; exact funext fun v ↦ (hd₂ v).deriv
  obtain ⟨C₀, hC₀, hB₀⟩ := norm_iteratedDeriv_Phi_bound 0
  obtain ⟨C₁, hC₁, hB₁⟩ := norm_iteratedDeriv_Phi_bound 1
  obtain ⟨C₂, hC₂, hB₂⟩ := norm_iteratedDeriv_Phi_bound 2
  have hbd_g : ∀ v : ℝ, (1 + v ^ 2) * ‖testG j v‖ ≤ 2 * C₀ + 1 := fun v ↦ by
    dsimp only [testG]
    rw [show 2 * j - 2 = m from rfl, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      add_mul, one_mul, ← iteratedDeriv_zero (f := (Φ : ℝ → ℂ)),
      show v ^ 2 * (|v| ^ m * ‖iteratedDeriv 0 (Φ : ℝ → ℂ) (u v)‖) =
        |v| ^ (m + 2) * ‖iteratedDeriv 0 (Φ : ℝ → ℂ) (u v)‖ by rw [pow_add, sq_abs]; ring]
    linarith [hB₀ v m (by omega), hB₀ v (m + 2) (by omega)]
  have hbd_d1 : ∀ v : ℝ, (1 + v ^ 2) * ‖deriv (testG j) v‖ ≤
      2 * (m * C₀ + C₁) + 1 := fun v ↦ by
    rw [hderiv1]; dsimp only [d₁]
    have hnorm : ‖((m : ℂ) * (v : ℂ) ^ (m - 1)) * Φ₀ (u v) - (v : ℂ) ^ (m + 1) * Φ₁ (u v)‖ ≤
        (m : ℝ) * (|v| ^ (m - 1) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
          |v| ^ (m + 1) * ‖iteratedDeriv 1 Φ₀ (u v)‖ := by
      refine (norm_sub_le _ _).trans ?_
      simp [norm_pow, hPhi_iter1, iteratedDeriv_zero, mul_assoc]
    have hnorm2 : v ^ 2 * ‖d₁ v‖ ≤
        (m : ℝ) * (|v| ^ (m + 1) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
          |v| ^ (m + 3) * ‖iteratedDeriv 1 Φ₀ (u v)‖ := by
      refine (mul_le_mul_of_nonneg_left hnorm (sq_nonneg v)).trans_eq ?_
      have hpow1 : v ^ 2 * |v| ^ (m - 1) = |v| ^ (m + 1) := by
        rw [← sq_abs v, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
      have hpow2 : v ^ 2 * |v| ^ (m + 1) = |v| ^ (m + 3) := by
        rw [← sq_abs v, ← pow_add, show 2 + (m + 1) = m + 3 by omega]
      have h_alg : v ^ 2 * ((m : ℝ) * (|v| ^ (m - 1) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
          |v| ^ (m + 1) * ‖iteratedDeriv 1 Φ₀ (u v)‖) =
          (m : ℝ) * ((v ^ 2 * |v| ^ (m - 1)) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
            (v ^ 2 * |v| ^ (m + 1)) * ‖iteratedDeriv 1 Φ₀ (u v)‖ := by ring
      rw [h_alg, hpow1, hpow2]
    rw [add_mul, one_mul]
    have h1 := hB₀ v (m - 1) (by omega)
    have h2 := hB₀ v (m + 1) (by omega)
    have h3 := hB₁ v (m + 1) (by omega)
    have h4 := hB₁ v (m + 3) (by omega)
    nlinarith
  have hbd_d2 : ∀ v : ℝ, (1 + v ^ 2) * ‖iteratedDeriv 2 (testG j) v‖ ≤
      2 * ((m * (m - 1) : ℕ) * C₀ + (2 * m + 1 : ℕ) * C₁ + C₂) + 1 := fun v ↦ by
    rw [hderiv2]; dsimp only [d₂]
    have hnorm : ‖d₂ v‖ ≤ ((m * (m - 1) : ℕ) : ℝ) * (|v| ^ (m - 2) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
        ((2 * m + 1 : ℕ) : ℝ) * (|v| ^ m * ‖iteratedDeriv 1 Φ₀ (u v)‖) +
        |v| ^ (m + 2) * ‖iteratedDeriv 2 Φ₀ (u v)‖ := by
      have ht1 : ‖(((m * (m - 1) : ℕ) : ℂ) * (v : ℂ) ^ (m - 2)) * Φ₀ (u v)‖ =
          ((m * (m - 1) : ℕ) : ℝ) * (|v| ^ (m - 2) * ‖iteratedDeriv 0 Φ₀ (u v)‖) := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, iteratedDeriv_zero, mul_assoc]
      have ht2 : ‖(((2 * m + 1 : ℕ) : ℂ) * (v : ℂ) ^ m) * Φ₁ (u v)‖ =
          ((2 * m + 1 : ℕ) : ℝ) * (|v| ^ m * ‖iteratedDeriv 1 Φ₀ (u v)‖) := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, hPhi_iter1, mul_assoc]
      have ht3 : ‖(v : ℂ) ^ (m + 2) * Φ₂ (u v)‖ =
          |v| ^ (m + 2) * ‖iteratedDeriv 2 Φ₀ (u v)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hPhi_iter2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
      · rw [ht1, ht2]
      · rw [ht3]
    have hnorm2 : v ^ 2 * ‖d₂ v‖ ≤
        ((m * (m - 1) : ℕ) : ℝ) * (|v| ^ m * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
        ((2 * m + 1 : ℕ) : ℝ) * (|v| ^ (m + 2) * ‖iteratedDeriv 1 Φ₀ (u v)‖) +
        |v| ^ (m + 4) * ‖iteratedDeriv 2 Φ₀ (u v)‖ := by
      refine (mul_le_mul_of_nonneg_left hnorm (sq_nonneg v)).trans_eq ?_
      have hpow0 : v ^ 2 * |v| ^ (m - 2) = |v| ^ m := by
        rw [← sq_abs v, ← pow_add, show 2 + (m - 2) = m by omega]
      have hpow1 : v ^ 2 * |v| ^ m = |v| ^ (m + 2) := by
        rw [← sq_abs v, ← pow_add, show 2 + m = m + 2 by omega]
      have hpow2 : v ^ 2 * |v| ^ (m + 2) = |v| ^ (m + 4) := by
        rw [← sq_abs v, ← pow_add, show 2 + (m + 2) = m + 4 by omega]
      have h_alg : v ^ 2 * (((m * (m - 1) : ℕ) : ℝ) * (|v| ^ (m - 2) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
          ((2 * m + 1 : ℕ) : ℝ) * (|v| ^ m * ‖iteratedDeriv 1 Φ₀ (u v)‖) +
          |v| ^ (m + 2) * ‖iteratedDeriv 2 Φ₀ (u v)‖) =
          ((m * (m - 1) : ℕ) : ℝ) * ((v ^ 2 * |v| ^ (m - 2)) * ‖iteratedDeriv 0 Φ₀ (u v)‖) +
            ((2 * m + 1 : ℕ) : ℝ) * ((v ^ 2 * |v| ^ m) * ‖iteratedDeriv 1 Φ₀ (u v)‖) +
            (v ^ 2 * |v| ^ (m + 2)) * ‖iteratedDeriv 2 Φ₀ (u v)‖ := by ring
      rw [h_alg, hpow0, hpow1, hpow2]
    rw [add_mul, one_mul]
    have h0a := hB₀ v (m - 2) (by omega); have h0b := hB₀ v m (by omega)
    have h1a := hB₁ v m (by omega); have h1b := hB₁ v (m + 2) (by omega)
    have h2a := hB₂ v (m + 2) (by omega); have h2b := hB₂ v (m + 4) (by omega)
    nlinarith
  have hi0 : Integrable (iteratedDeriv 0 (testG j)) volume := by
    rw [iteratedDeriv_zero]
    exact integrable_of_one_add_sq_mul_le (testG_contDiff j).continuous hbd_g
  have hi1 : Integrable (iteratedDeriv 1 (testG j)) volume := by
    rw [iteratedDeriv_one]
    exact integrable_of_one_add_sq_mul_le ((testG_contDiff j).continuous_deriv (by simp)) hbd_d1
  have hi2 : Integrable (iteratedDeriv 2 (testG j)) volume :=
    integrable_of_one_add_sq_mul_le
      ((testG_contDiff j).continuous_iteratedDeriv 2 (by simp)) hbd_d2
  have hints : ∀ k ≤ 2, Integrable (iteratedDeriv k (testG j)) volume := fun k hk ↦ by
    interval_cases k
    · exact hi0
    · exact hi1
    · exact hi2
  let K₀ := 2 * C₀ + 1
  let K₁ := (∫ v, ‖testG j v‖) + ((2 * Real.pi) ^ 2)⁻¹ * (∫ v, ‖iteratedDeriv 2 (testG j) v‖) + 1
  refine ⟨K₀, K₁, by positivity, by positivity, hbd_g, fun w ↦ ?_⟩
  have h1p := Real.one_add_pow_mul_norm_fourier_le (testG_contDiff j) hints w
  rw [sq_abs] at h1p
  linarith [h1p]

/-- Real positivity of `𝓕 (testG j) 0` for `j = 2` or `j = 3`. -/
lemma fourier_testG_zero_pos {j : ℕ} (hj : j = 2 ∨ j = 3) :
    (𝓕 (testG j) 0).im = 0 ∧ 0 < (𝓕 (testG j) 0).re := by
  have heq : ∀ v : ℝ, testG j v = ((v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) : ℝ) : ℂ) :=
    fun v ↦ by dsimp only [testG]; rw [Φ_eq_bumpPhiHat]; push_cast; ring
  have hF0 : 𝓕 (testG j) 0 =
      ((∫ v : ℝ, v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, smul_eq_mul, one_mul]
    simp_rw [heq]
    have hint_c : Integrable (fun v : ℝ ↦ ((v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) : ℝ) : ℂ))
        volume := by
      obtain ⟨K₀, _, _, _, hbd, _⟩ := testG_fourier_decay hj
      simpa only [← heq] using integrable_of_one_add_sq_mul_le (testG_contDiff j).continuous hbd
    have hint_r : Integrable (fun v : ℝ ↦ v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2)) volume :=
      (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall fun v ↦ rfl)
    exact Complex.ofRealCLM.integral_comp_comm hint_r
  rw [hF0, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hcont_hat : Continuous bumpPhiHat := by
    have heq2 : bumpPhiHat = fun ξ ↦ (Φ ξ).re := by
      ext ξ; rw [Φ_eq_bumpPhiHat, Complex.ofReal_re]
    rw [heq2]; exact Complex.continuous_re.comp Φ.continuous
  have hca := hcont_hat.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨η, hη0, hη⟩ := hca (1 / 8) (by norm_num)
  let ε : ℝ := min 1 (Real.sqrt η)
  have hε0 : 0 < ε := lt_min zero_lt_one (Real.sqrt_pos.mpr hη0)
  have heven : ∃ k : ℕ, 2 * j - 2 = 2 * k := by
    rcases hj with rfl | rfl <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  obtain ⟨k, hk⟩ := heven
  have hnn : ∀ v : ℝ, 0 ≤ v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) := fun v ↦ by
    rw [hk, pow_mul']; exact mul_nonneg (sq_nonneg _) (bumpPhiHat_nonneg _)
  have hge_on : ∀ v ∈ Icc (ε / 2) ε,
      (ε / 2) ^ (2 * j - 2) * (1 / 8 : ℝ) ≤ v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) :=
    fun v hv ↦ by
      have hle_η : dist (-v ^ 2 / 2) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_nonneg (sq_nonneg v),
          abs_of_pos (by norm_num)]
        have hv_le : v ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by linarith [hv.1]) hv.2 2
        have hε_le : ε ^ 2 ≤ η :=
          (pow_le_pow_left₀ hε0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hη0.le)
        linarith
      have hhat : (1 / 8 : ℝ) ≤ bumpPhiHat (-v ^ 2 / 2) := by
        have hdist := hη hle_η
        rw [Real.dist_eq] at hdist
        linarith [abs_lt.mp hdist, bumpPhiHat_zero_ge]
      have hv0 : 0 ≤ v := by linarith [hv.1, hε0]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ ε / 2) hv.1 _) hhat
        (by norm_num) (pow_nonneg hv0 _)
  have hint_r : Integrable (fun v : ℝ ↦ v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2)) volume := by
    have h0 := (testG_contDiff j).continuous
    obtain ⟨K₀, _, _, _, hbd, _⟩ := testG_fourier_decay hj
    have hint_c := integrable_of_one_add_sq_mul_le h0 hbd
    exact (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall fun v ↦ by
      dsimp only; rw [Complex.reCLM_apply, heq, Complex.ofReal_re])
  have hset := setIntegral_le_integral (s := Icc (ε / 2) ε) hint_r (Eventually.of_forall hnn)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : ε / 2 ≤ ε)] at hset
  have hcont_int : Continuous fun v : ℝ ↦ v ^ (2 * j - 2) * bumpPhiHat (-v ^ 2 / 2) :=
    (continuous_pow _).mul (hcont_hat.comp (by fun_prop))
  have hmono := intervalIntegral.integral_mono_on (by linarith : ε / 2 ≤ ε)
    (intervalIntegrable_const (μ := volume)) (hcont_int.intervalIntegrable (ε / 2) ε) hge_on
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hpos_lb : 0 < (ε - ε / 2) * ((ε / 2) ^ (2 * j - 2) * (1 / 8)) :=
    mul_pos (by linarith) (by positivity)
  exact hpos_lb.trans_le (hmono.trans hset)

/-- Scaled test kernel `u^(2j - 2) * Φ(-(δ / 2) * u^2)`. -/
noncomputable def testF (j : ℕ) (δ u : ℝ) : ℂ :=
  ((u : ℂ) ^ (2 * j - 2)) * Φ (-(δ / 2) * u ^ 2)

private lemma testF_eq_scaled {j : ℕ} (hj1 : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    testF j δ u = (((Real.sqrt δ) ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * testG j (Real.sqrt δ * u) := by
  let s : ℝ := Real.sqrt δ
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  have hs2 : s ^ 2 = δ := Real.sq_sqrt hδ.le
  dsimp only [testF, testG]
  rw [show -(s * u) ^ 2 / 2 = -(δ / 2) * u ^ 2 by rw [mul_pow, hs2]; ring]
  have hrpow : (s ^ (-(2 * j - 2 : ℝ))) * s ^ (2 * j - 2) = 1 := by
    rw [← Real.rpow_natCast s (2 * j - 2), ← Real.rpow_add hs, Nat.cast_sub (by omega)]
    push_cast; rw [show -(2 * (j : ℝ) - 2) + (2 * (j : ℝ) - 2) = 0 by ring, Real.rpow_zero]
  have hpow : ((u : ℂ) ^ (2 * j - 2)) =
      ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * ((s * u : ℝ) : ℂ) ^ (2 * j - 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_pow, ← Complex.ofReal_mul,
      ← mul_assoc, hrpow, one_mul]
  rw [hpow, mul_assoc]

/-- Scaling relation for the Fourier transform of `testF j δ`. -/
lemma fourier_testF_eq {j : ℕ} (hj1 : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (testF j δ) ξ = ((δ ^ (-(2 * j - 1 : ℝ) / 2) : ℝ) : ℂ) *
      𝓕 (testG j) (ξ / Real.sqrt δ) := by
  let s : ℝ := Real.sqrt δ
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  have hsc : (s ^ (-(2 * j - 2 : ℝ)) : ℝ) * s⁻¹ = δ ^ (-(2 * j - 1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
    congr 1; ring
  have hfun : testF j δ = fun u : ℝ ↦
      ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * testG j (s * u) :=
    funext fun u ↦ testF_eq_scaled hj1 hδ u
  have hin : ∀ v w : ℝ, inner ℝ v w = v * w := fun v w ↦ mul_comm w v
  rw [hfun, Real.fourier_eq', Real.fourier_eq']
  simp_rw [hin]
  have hcomp := Measure.integral_comp_mul_left (fun v : ℝ ↦
    Complex.exp (↑(-2 * Real.pi * (v * (ξ / s))) * Complex.I) • testG j v) s
  rw [show |s⁻¹| = s⁻¹ from abs_of_pos (inv_pos.mpr hs), Complex.real_smul] at hcomp
  have harg : ∀ u : ℝ, (s * u) * (ξ / s) = u * ξ := fun u ↦ by field_simp [hs.ne']
  have heq_int : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I) •
      (((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * testG j (s * u))) =
      fun u : ℝ ↦ ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * ((s * u) * (ξ / s))) * Complex.I) • testG j (s * u)) := by
    ext u; simp_rw [smul_eq_mul, harg]; ring
  rw [heq_int, integral_const_mul, hcomp, ← mul_assoc]
  rw [show ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * (s⁻¹ : ℝ) =
      ((δ ^ (-(2 * j - 1 : ℝ) / 2) : ℝ) : ℂ) by exact_mod_cast hsc]

private lemma tsum_int_split_mod {q : ℕ} (hq : 0 < q) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k = ∑ a ∈ Finset.range q, ∑' r : ℤ, f (r * q + a) := by
  let e : (ℤ × Fin q) ≃ ℤ :=
    { toFun := fun ⟨r, a⟩ ↦ r * q + a
      invFun := fun k ↦ (k / q, ⟨(k % q).toNat, by
        have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
        have hlt := Int.emod_lt_of_pos k hq0
        have hnn := Int.emod_nonneg k hq0.ne'
        omega⟩)
      left_inv := fun ⟨r, a⟩ ↦ by
        have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
        have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg _
        have ha_lt : (a : ℤ) < q := Int.ofNat_lt.mpr a.2
        ext
        · simp [Int.mul_add_ediv_right _ _ hq0.ne', Int.ediv_eq_zero_of_lt ha ha_lt]
        · simp [Int.mul_add_emod_self_right, Int.emod_eq_of_lt ha ha_lt]
      right_inv := fun k ↦ by
        have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
        have hnn := Int.emod_nonneg k hq0.ne'
        dsimp only
        rw [Int.toNat_of_nonneg hnn]
        linarith [Int.emod_add_mul_ediv k q] }
  rw [← e.tsum_eq]
  have hsum : Summable fun p : ℤ × Fin q ↦ f (e p) := (e.summable_iff).mpr hf
  have hsum'' : Summable (Function.uncurry fun r : ℤ ↦ fun a : Fin q ↦ f (e (r, a))) := hsum
  rw [hsum.tsum_prod, ← Summable.tsum_comm hsum'', tsum_fintype]
  change ∑ a : Fin q, ∑' r : ℤ, f (r * q + a) = _
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ ∑' r : ℤ, f (r * q + a))]

/-- Poisson summation approximation for quadratic exponential sums against `testF j δ`. -/
lemma tsum_gauss_poisson {j : ℕ} (hj : j = 2 ∨ j = 3) {q : ℕ} (hq : Odd q)
    (m : ℕ) (hm : Nat.Coprime m q) {δ K₀ K₁ : ℝ} (hδ0 : 0 < δ) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hbd0 : ∀ v : ℝ, (1 + v ^ 2) * ‖testG j v‖ ≤ K₀)
    (hbd1 : ∀ w : ℝ, (1 + w ^ 2) * ‖𝓕 (testG j) w‖ ≤ K₁) :
    ‖(∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF j δ ((k : ℝ) / q)) -
      𝓕 (testF j δ) 0 * (∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))))‖ ≤
      Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (4 * K₁ * δ) := by
  let s : ℝ := Real.sqrt δ
  have hs : 0 < s := Real.sqrt_pos.mpr hδ0
  have hcont : Continuous (testF j δ) := by
    have hPhi : Continuous (Φ : ℝ → ℂ) := Φ.continuous
    unfold testF; fun_prop
  have hF_bd : ∀ u : ℝ, (1 + u ^ 2) * ‖testF j δ u‖ ≤
      s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ * K₀ := fun u ↦ by
    have h1 : 1 + u ^ 2 ≤ max 1 δ⁻¹ * (1 + (s * u) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hδ0.le]
      rcases le_or_gt 1 δ with h1 | h1
      · have hmax : max 1 δ⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ h1)
        rw [hmax, one_mul]; nlinarith [sq_nonneg u]
      · have hmax : max 1 δ⁻¹ = δ⁻¹ := max_eq_right (one_le_inv₀ hδ0 |>.mpr h1.le)
        rw [hmax, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul]
        linarith [one_le_inv₀ hδ0 |>.mpr h1.le]
    have htf : ‖testF j δ u‖ = s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * u)‖ := by
      have hsc : testF j δ u = ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * testG j (s * u) :=
        testF_eq_scaled (by rcases hj with rfl | rfl <;> norm_num) hδ0 u
      rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
    have h_prod : (1 + u ^ 2) * ‖testF j δ u‖ ≤
        (max 1 δ⁻¹ * (1 + (s * u) ^ 2)) * (s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * u)‖) := by
      rw [htf]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (1 + u ^ 2) * ‖testF j δ u‖
        ≤ (max 1 δ⁻¹ * (1 + (s * u) ^ 2)) * (s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * u)‖) :=
          h_prod
      _ = s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ * ((1 + (s * u) ^ 2) * ‖testG j (s * u)‖) := by ring
      _ ≤ s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ * K₀ := by gcongr; exact hbd0 (s * u)
  have hFf_bd : ∀ ξ : ℝ, (1 + ξ ^ 2) * ‖𝓕 (testF j δ) ξ‖ ≤
      δ ^ (-(2 * j - 1 : ℝ) / 2) * max 1 δ * K₁ := fun ξ ↦ by
    have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num
    rw [fourier_testF_eq hj1 hδ0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
    have h1 : 1 + ξ ^ 2 ≤ max 1 δ * (1 + (ξ / s) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hδ0.le]
      rcases le_or_gt 1 δ with h1 | h1
      · have hmax : max 1 δ = δ := max_eq_right h1
        rw [hmax, mul_add, mul_one, mul_div_cancel₀ _ hδ0.ne']; linarith
      · have hmax : max 1 δ = 1 := max_eq_left h1.le
        rw [hmax, one_mul]; gcongr
        exact (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (sq_nonneg ξ) h1.le)
    calc (1 + ξ ^ 2) * (δ ^ (-(2 * j - 1 : ℝ) / 2) * ‖𝓕 (testG j) (ξ / s)‖)
        ≤ (max 1 δ * (1 + (ξ / s) ^ 2)) *
            (δ ^ (-(2 * j - 1 : ℝ) / 2) * ‖𝓕 (testG j) (ξ / s)‖) := by gcongr
      _ = δ ^ (-(2 * j - 1 : ℝ) / 2) * max 1 δ * ((1 + (ξ / s) ^ 2) * ‖𝓕 (testG j) (ξ / s)‖) := by
          ring
      _ ≤ δ ^ (-(2 * j - 1 : ℝ) / 2) * max 1 δ * K₁ := by gcongr; exact hbd1 (ξ / s)
  have hO1 := isBigO_rpow_neg_two_of_one_add_sq_mul_le hF_bd
  have hO2 := isBigO_rpow_neg_two_of_one_add_sq_mul_le hFf_bd
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  let A : ℝ := s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ * K₀
  have hA0 : 0 ≤ A := by positivity
  have hsum_int_sq : Summable fun l : ℤ ↦ |(l : ℝ)| ^ (-2 : ℝ) :=
    Real.summable_abs_int_rpow one_lt_two
  have hsum_k : Summable fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF j δ ((k : ℝ) / q) := by
    refine (hsum_int_sq.mul_left (A * q ^ 2)).of_norm_bounded_eventually ?_
    have hfin : {k : ℤ | ¬ k ≠ 0}.Finite := (Set.finite_singleton 0).subset fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_not] at hx; exact hx
    filter_upwards [Filter.eventually_cofinite.mpr hfin] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hnorm_e : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)) =
          ((2 * Real.pi * (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hnorm_e, one_mul]
    have hbd := hF_bd ((k : ℝ) / q)
    have hden : (k : ℝ) ^ 2 / q ^ 2 ≤ 1 + ((k : ℝ) / q) ^ 2 := by
      rw [div_pow]; linarith
    have hk2 : 0 < (k : ℝ) ^ 2 / q ^ 2 := by positivity
    calc ‖testF j δ ((k : ℝ) / q)‖
        ≤ A / (1 + ((k : ℝ) / q) ^ 2) := (le_div_iff₀' (by positivity)).mpr hbd
      _ ≤ A / ((k : ℝ) ^ 2 / q ^ 2) := div_le_div_of_nonneg_left hA0 hk2 hden
      _ = (A * q ^ 2) * |(k : ℝ)| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]; field_simp [hk_ne, hq0.ne']
  have hsplit := tsum_int_split_mod hq.pos hsum_k
  have hterm_eq : ∀ a ∈ Finset.range q, ∀ r : ℤ,
      Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * ((r * q + a : ℤ) : ℝ) ^ 2) / (q : ℝ))) * testF j δ (((r * q + a : ℤ) : ℝ) / q) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) *
        testF j δ ((a : ℝ) / q + r) := fun a _ r ↦ by
    have harg1 : (2 * Real.pi * Complex.I * (((m : ℝ) * ((r * q + a : ℤ) : ℝ) ^ 2) / (q : ℝ))) =
        ((m * r ^ 2 * q + 2 * m * r * a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ)) := by
      push_cast; field_simp [hq0.ne', (Nat.cast_ne_zero.mpr hq.pos.ne' : (q : ℂ) ≠ 0)]; ring
    rw [harg1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    congr 2; push_cast; field_simp [hq0.ne']; ring
  have hpois : ∀ a ∈ Finset.range q,
      ∑' r : ℤ, testF j δ ((a : ℝ) / q + r) =
        ∑' l : ℤ, 𝓕 (testF j δ) l *
          Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) * (a : ℝ)) / (q : ℝ))) := fun a _ ↦ by
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hO1 hO2 ((a : ℝ) / q)
    refine hp.trans (tsum_congr fun l ↦ ?_)
    rw [fourier_coe_apply]; congr 2; push_cast; ring
  have hsum_F : Summable fun l : ℤ ↦ 𝓕 (testF j δ) l :=
    summable_of_isBigO hsum_int_sq (hO2.comp_tendsto Int.tendsto_coe_cofinite)
  have hsum_l : ∀ a ∈ Finset.range q,
      Summable fun l : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) * (𝓕 (testF j δ) l *
        Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) * (a : ℝ)) / (q : ℝ)))) := fun a _ ↦ by
    refine hsum_F.norm.of_norm_bounded ?_
    intro l
    have he1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ)) =
          ((2 * Real.pi * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have he2 : ‖Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) * (a : ℝ)) / (q : ℝ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (((l : ℝ) * (a : ℝ)) / (q : ℝ)) =
          ((2 * Real.pi * (((l : ℝ) * (a : ℝ)) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, he1, he2, one_mul, mul_one]
  let G : ℤ → ℂ := fun l ↦ ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
    (((m : ℝ) * (a : ℝ) ^ 2 + (l : ℝ) * (a : ℝ)) / (q : ℝ)))
  have hG_norm : ∀ l : ℤ, ‖G l‖ = Real.sqrt q := fun l ↦ norm_gaussSum_eq_sqrt hq m hm l
  have hZ_eq : (∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF j δ ((k : ℝ) / q)) =
      ∑' l : ℤ, 𝓕 (testF j δ) l * G l := by
    rw [hsplit]
    calc ∑ a ∈ Finset.range q, ∑' r : ℤ,
          Complex.exp (2 * Real.pi * Complex.I *
            (((m : ℝ) * ((r * q + a : ℤ) : ℝ) ^ 2) / (q : ℝ))) *
            testF j δ (((r * q + a : ℤ) : ℝ) / q)
        = ∑ a ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) *
              ∑' r : ℤ, testF j δ ((a : ℝ) / q + r) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [← tsum_mul_left]
          exact tsum_congr fun r ↦ hterm_eq a ha r
      _ = ∑ a ∈ Finset.range q, ∑' l : ℤ,
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) *
              (𝓕 (testF j δ) l * Complex.exp (2 * Real.pi * Complex.I *
                (((l : ℝ) * (a : ℝ)) / (q : ℝ)))) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [hpois a ha, tsum_mul_left]
      _ = ∑' l : ℤ, ∑ a ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) *
              (𝓕 (testF j δ) l * Complex.exp (2 * Real.pi * Complex.I *
                (((l : ℝ) * (a : ℝ)) / (q : ℝ)))) :=
          (Summable.tsum_finsetSum hsum_l).symm
      _ = ∑' l : ℤ, 𝓕 (testF j δ) l * G l := by
          refine tsum_congr fun l ↦ ?_
          dsimp only [G]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_left_comm, ← Complex.exp_add]
          congr 1; ring_nf
  have hsum_FG : Summable fun l : ℤ ↦ 𝓕 (testF j δ) l * G l := by
    refine (hsum_F.norm.mul_right (Real.sqrt q)).of_norm_bounded ?_
    intro l; rw [norm_mul, hG_norm l]
  have hdiff_eq : (∑' l : ℤ, 𝓕 (testF j δ) l * G l) - 𝓕 (testF j δ) 0 * G 0 =
      ∑' l : ℤ, (if l = 0 then 0 else 𝓕 (testF j δ) l * G l) := by
    let s₀ : ℤ → ℂ := fun l ↦ if l = 0 then 𝓕 (testF j δ) 0 * G 0 else 0
    have hsub : Summable s₀ :=
      summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun l hl ↦ by
        simp [s₀, Finset.mem_singleton.not.mp hl]
    have h0_eq : ∑' l : ℤ, s₀ l = 𝓕 (testF j δ) 0 * G 0 :=
      (tsum_eq_single (0 : ℤ) fun l hl ↦ by simp [s₀, hl]).trans (by simp [s₀])
    rw [← h0_eq, ← hsum_FG.tsum_sub hsub]
    exact tsum_congr fun l ↦ by dsimp only [s₀]; split_ifs with hl <;> simp [hl]
  have hinv_sq_sum : ∑' l : ℤ, (if l = 0 then (0 : ℝ) else 1 / (l : ℝ) ^ 2) ≤ 4 := by
    let g : ℤ → ℝ := fun l ↦ if l = 0 then 0 else 1 / (l : ℝ) ^ 2
    have hg_even : g.Even := fun l ↦ by
      dsimp only [g]; by_cases hl : l = 0 <;> simp [hl, sq]
    have hg_sum : Summable g := by
      refine hsum_int_sq.of_nonneg_of_le (fun l ↦ by dsimp [g]; split_ifs <;> positivity) fun l ↦ ?_
      dsimp only [g]; split_ifs with hl
      · positivity
      · rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
    have hsplit_g := tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_sum
    have hpnat : ∑' n : ℕ+, g n = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ g (n : ℤ))]
      exact tsum_congr fun n ↦ by
        have hn_val : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℤ) = ((n + 1 : ℕ) : ℤ) := rfl
        dsimp only [g]
        rw [hn_val, ite_eq_right_iff.mpr fun h ↦ absurd h (Int.natCast_ne_zero.mpr
          (Nat.succ_ne_zero n))]
        push_cast; simp
    change ∑' l : ℤ, g l ≤ 4
    have hg0 : g 0 = 0 := by simp [g]
    rw [hsplit_g, hpnat, nsmul_eq_mul, Nat.cast_ofNat, hg0, zero_add]
    linarith [tsum_one_div_sq_le_two]
  have hsum_tail_bd : ∑' l : ℤ, ‖if l = 0 then (0 : ℂ) else 𝓕 (testF j δ) l * G l‖ ≤
      Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (4 * K₁ * δ) := by
    have hterm_le : ∀ l : ℤ, ‖if l = 0 then (0 : ℂ) else 𝓕 (testF j δ) l * G l‖ ≤
        Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (K₁ * δ) *
          (if l = 0 then (0 : ℝ) else 1 / (l : ℝ) ^ 2) := fun l ↦ by
      split_ifs with hl
      · simp
      · have hl_ne : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
        have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num
        rw [norm_mul, hG_norm l, fourier_testF_eq hj1 hδ0, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
        have hbd := hbd1 ((l : ℝ) / s)
        have hden : (l : ℝ) ^ 2 / δ ≤ 1 + ((l : ℝ) / s) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hδ0.le]; linarith
        have hF_le : ‖𝓕 (testG j) ((l : ℝ) / s)‖ ≤ K₁ * δ / (l : ℝ) ^ 2 := by
          calc ‖𝓕 (testG j) ((l : ℝ) / s)‖
              ≤ K₁ / (1 + ((l : ℝ) / s) ^ 2) := (le_div_iff₀' (by positivity)).mpr hbd
            _ ≤ K₁ / ((l : ℝ) ^ 2 / δ) := div_le_div_of_nonneg_left hK₁.le (by positivity) hden
            _ = K₁ * δ / (l : ℝ) ^ 2 := by field_simp [hl_ne, hδ0.ne']
        calc δ ^ (-(2 * j - 1 : ℝ) / 2) * ‖𝓕 (testG j) ((l : ℝ) / s)‖ * Real.sqrt q
            ≤ δ ^ (-(2 * j - 1 : ℝ) / 2) * (K₁ * δ / (l : ℝ) ^ 2) * Real.sqrt q := by gcongr
          _ = Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (K₁ * δ) * (1 / (l : ℝ) ^ 2) := by ring
    have hsum_ite_sq : Summable fun l : ℤ ↦ if l = 0 then (0 : ℝ) else 1 / (l : ℝ) ^ 2 := by
      refine hsum_int_sq.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity) fun l ↦ ?_
      split_ifs with hl
      · positivity
      · rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
    have hsum_norm :
        Summable fun l : ℤ ↦ ‖if l = 0 then (0 : ℂ) else 𝓕 (testF j δ) l * G l‖ := by
      refine (hsum_F.norm.mul_right (Real.sqrt q)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun l ↦ ?_
      split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_mul, hG_norm l]
    refine (hsum_norm.tsum_le_tsum hterm_le (hsum_ite_sq.mul_left _)).trans ?_
    rw [tsum_mul_left]
    calc Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (K₁ * δ) *
          ∑' l : ℤ, (if l = 0 then (0 : ℝ) else 1 / (l : ℝ) ^ 2)
        ≤ Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (K₁ * δ) * 4 := by gcongr
      _ = Real.sqrt q * δ ^ (-(2 * j - 1 : ℝ) / 2) * (4 * K₁ * δ) := by ring
  rw [hZ_eq]
  have hG0 : G 0 = ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ))) := by
    dsimp only [G]; simp
  rw [← hG0, hdiff_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans hsum_tail_bd
  refine (hsum_F.norm.mul_right (Real.sqrt q)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  split_ifs
  · rw [norm_zero]; positivity
  · rw [norm_mul, hG_norm l]

/-- Exact identity pairing `riemannFunc` near `2m/q` with `iteratedDeriv j bumpPhi`. -/
lemma riemann_pair_bump_eq {j : ℕ} (hj : j = 2 ∨ j = 3) {q : ℕ} (hq : 0 < q) (m : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let x₀ : ℝ := 2 * (m : ℝ) / q
    let h : ℝ := δ / (q : ℝ) ^ 2
    let Z : ℂ := ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF j δ ((k : ℝ) / q)
    ∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv j bumpPhi t =
      if j = 2 then -(Real.pi ^ 2 * δ ^ 2 / (2 * (q : ℝ) ^ 2)) * Z.im
      else (Real.pi ^ 3 * δ ^ 3 / (2 * (q : ℝ) ^ 2)) * Z.re := by
  intro x₀ h Z
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let φj : ℝ → ℝ := iteratedDeriv j bumpPhi
  have hφj_cont : Continuous φj := bumpPhi_contDiff.continuous_iteratedDeriv j (by simp)
  have hφj_out : ∀ t ∉ Icc (-1 : ℝ) 1, φj t = 0 := fun t ht ↦
    bumpPhi_iteratedDeriv_eq_zero_of_notMem j ht
  obtain ⟨t₀, _, ht₀_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hφj_cont.abs.continuousOn
  let M : ℝ := |φj t₀|
  have hM_bd : ∀ t : ℝ, |φj t| ≤ M := fun t ↦ by
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · exact ht₀_max ht
    · rw [hφj_out t ht, abs_zero]; exact abs_nonneg _
  let term : ℕ → ℝ → ℝ := fun n t ↦
    (Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * (x₀ + h * t)) / ((n + 1 : ℝ) ^ 2)) * φj t
  have hsum_pt : ∀ t : ℝ, riemannFunc (x₀ + h * t) * φj t = ∑' n : ℕ, term n t := fun t ↦ by
    rw [riemannFunc_def, ← (summable_riemannTerm (x₀ + h * t)).tsum_mul_right]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change ∫ t in Ioc (-1 : ℝ) 1, riemannFunc (x₀ + h * t) * φj t = _
  simp_rw [hsum_pt]
  have hint_n : ∀ n : ℕ, Integrable (term n) (volume.restrict (Ioc (-1 : ℝ) 1)) := fun n ↦
    (((Real.continuous_sin.comp (by fun_prop)).div_const _).mul
      hφj_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_norm : Summable fun n : ℕ ↦
      ∫ t in Ioc (-1 : ℝ) 1, ‖term n t‖ := by
    have hle : ∀ n : ℕ, ∫ t in Ioc (-1 : ℝ) 1, ‖term n t‖ ≤ (2 * M) * (1 / ((n + 1 : ℝ) ^ 2)) :=
      fun n ↦ by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hconst : (2 * M) * (1 / ((n + 1 : ℝ) ^ 2)) =
            ∫ _ in (-1 : ℝ)..1, M * (1 / ((n + 1 : ℝ) ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        have hterm_cont : Continuous fun t : ℝ ↦ ‖term n t‖ :=
          (((Real.continuous_sin.comp (by fun_prop)).div_const _).mul hφj_cont).norm
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hterm_cont.intervalIntegrable (-1) 1) intervalIntegrable_const fun t _ ↦ ?_
        have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        dsimp only [term]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn, mul_comm]
        exact mul_le_mul (hM_bd t) (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hn.le)
          (by positivity) (abs_nonneg _)
    exact (summable_one_div_sq.mul_left (2 * M)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hsum_norm]
  have hterm_val : ∀ n : ℕ, ∫ t in Ioc (-1 : ℝ) 1, term n t =
      if j = 2 then
        -(Real.pi ^ 2 * δ ^ 2 / (q : ℝ) ^ 2) *
          (Real.sin (2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ))) *
            (testF 2 δ ((n + 1 : ℝ) / q)).re)
      else
        (Real.pi ^ 3 * δ ^ 3 / (q : ℝ) ^ 2) *
          (Real.cos (2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ))) *
            (testF 3 δ ((n + 1 : ℝ) / q)).re) := fun n ↦ by
    have hfull : ∫ t in Ioc (-1 : ℝ) 1, term n t = ∫ t : ℝ, term n t := by
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [term, hφj_out t ht]
    rw [hfull]
    have hofReal : ∀ k : ℕ, ∀ t : ℝ,
        iteratedDeriv k bumpPhiC t = ((iteratedDeriv k bumpPhi t : ℝ) : ℂ) := by
      intro k; induction k with
      | zero => intro t; rfl
      | succ k ih =>
        intro t; rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hcd_succ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) bumpPhi := bumpPhi_contDiff.of_le (by simp)
        have hcd : DifferentiableAt ℝ (iteratedDeriv k bumpPhi) t :=
          (hcd_succ.of_le (by simp only [Nat.cast_add, Nat.cast_one,
            le_refl])).differentiable_iteratedDeriv' k t
        have hd := hcd.hasDerivAt.ofReal_comp
        simpa only [funext ih] using hd.deriv
    let β : ℝ := 2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ))
    let α : ℝ := Real.pi * ((n + 1 : ℝ) ^ 2) * h
    let ξ : ℝ := α / (2 * Real.pi)
    have hξ_pos : 0 < ξ := by dsimp [ξ, α, h]; positivity
    have hbump_int : ∀ k ≤ j, Integrable (iteratedDeriv k bumpPhiC) volume := fun k hk ↦ by
      have hcd : Continuous (iteratedDeriv k bumpPhi) :=
        bumpPhi_contDiff.continuous_iteratedDeriv k (by simp)
      have hcs : HasCompactSupport (iteratedDeriv k bumpPhi) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_
        by_contra hnot; exact ht (bumpPhi_iteratedDeriv_eq_zero_of_notMem k hnot)
      have heq : iteratedDeriv k bumpPhiC = fun t ↦ ((iteratedDeriv k bumpPhi t : ℝ) : ℂ) :=
        funext (hofReal k)
      rw [heq]
      exact (Complex.ofRealCLM.continuous.comp hcd).integrable_of_hasCompactSupport
        (hcs.comp_left Complex.ofReal_zero)
    have hF_deriv : 𝓕 (iteratedDeriv j bumpPhiC) ξ =
        (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ j * Φ ξ := by
      have hcd : ContDiff ℝ j bumpPhiC :=
        (Complex.ofRealCLM.contDiff.comp bumpPhi_contDiff).of_le (by simp)
      have hfd := congr_fun (Real.fourier_iteratedDeriv hcd
        (fun k hk ↦ hbump_int k (by exact_mod_cast hk)) le_rfl) ξ
      have hcoe : 𝓕 bumpPhiC ξ = Φ ξ := rfl
      simpa [hcoe, smul_eq_mul] using hfd
    have hF_eq : 𝓕 (iteratedDeriv j bumpPhiC) ξ =
        ((∫ t : ℝ, Real.cos (α * t) * φj t : ℝ) : ℂ) -
          Complex.I * ((∫ t : ℝ, Real.sin (α * t) * φj t : ℝ) : ℂ) := by
      have hin : ∀ t : ℝ, inner ℝ t ξ = t * ξ := fun t ↦ mul_comm ξ t
      rw [Real.fourier_eq']; simp_rw [hin]
      have hcos_int : Integrable (fun t : ℝ ↦ Real.cos (α * t) * φj t) volume := by
        refine ((Real.continuous_cos.comp (by fun_prop)).mul
          hφj_cont).integrable_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
            fun t ht ↦ by by_contra hnot; exact ht (hφj_out t hnot)).mul_left)
      have hsin_int : Integrable (fun t : ℝ ↦ -Real.sin (α * t) * φj t) volume := by
        refine (((Real.continuous_sin.comp (by fun_prop)).neg).mul
          hφj_cont).integrable_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
            fun t ht ↦ by by_contra hnot; exact ht (hφj_out t hnot)).mul_left)
      have hsp : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (t * ξ)) * Complex.I) •
          iteratedDeriv j bumpPhiC t) = fun t : ℝ ↦
          Complex.ofRealCLM (Real.cos (α * t) * φj t) +
            Complex.I * Complex.ofRealCLM (-Real.sin (α * t) * φj t) := by
        ext t
        rw [smul_eq_mul, hofReal j t, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, show -2 * Real.pi * (t * ξ) = -(α * t) by
            dsimp [ξ]; field_simp [Real.pi_ne_zero],
          Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofRealCLM_apply, φj]; push_cast; ring
      rw [hsp, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hcos_int,
        Complex.ofRealCLM.integral_comp_comm hsin_int]
      simp_rw [neg_mul, integral_neg]
      simp [Complex.ofRealCLM_apply]; ring
    have h2piξ : 2 * Real.pi * Complex.I * (ξ : ℂ) = Complex.I * (α : ℂ) := by
      dsimp [ξ]; push_cast; field_simp [Real.pi_ne_zero]
    rw [h2piξ, Φ_eq_bumpPhiHat] at hF_deriv
    have hF_all := hF_eq.symm.trans hF_deriv
    have hre_all := congr_arg Complex.re hF_all
    have him_all := congr_arg Complex.im hF_all
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
      one_mul, zero_sub] at hre_all him_all
    have hcos_int : Integrable (fun t : ℝ ↦ Real.cos (α * t) * φj t) volume := by
      refine ((Real.continuous_cos.comp (by fun_prop)).mul
        hφj_cont).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          fun t ht ↦ by by_contra hnot; exact ht (hφj_out t hnot)).mul_left)
    have hsin_int : Integrable (fun t : ℝ ↦ Real.sin (α * t) * φj t) volume := by
      refine ((Real.continuous_sin.comp (by fun_prop)).mul
        hφj_cont).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          fun t ht ↦ by by_contra hnot; exact ht (hφj_out t hnot)).mul_left)
    have hterm_sin : (fun t : ℝ ↦ term n t) = fun t : ℝ ↦
        (Real.sin β / ((n + 1 : ℝ) ^ 2)) * (Real.cos (α * t) * φj t) +
          (Real.cos β / ((n + 1 : ℝ) ^ 2)) * (Real.sin (α * t) * φj t) := by
      ext t; dsimp only [term]
      rw [show Real.pi * ((n + 1 : ℝ) ^ 2) * (x₀ + h * t) = β + α * t by
        dsimp [β, α, x₀]; ring, Real.sin_add]
      ring
    rw [hterm_sin, integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hξ_val : ξ = (δ / 2) * ((n + 1 : ℝ) / q) ^ 2 := by
      dsimp [ξ, α, h]; field_simp [Real.pi_ne_zero]
    rcases hj with rfl | rfl
    · simp only [↓reduceIte]
      have hre2 : ∫ t : ℝ, Real.cos (α * t) * φj t = -α ^ 2 * bumpPhiHat ξ := by
        simpa [pow_two, Complex.I_sq] using hre_all
      have him2 : ∫ t : ℝ, Real.sin (α * t) * φj t = 0 := by
        have : -∫ t : ℝ, Real.sin (α * t) * φj t = 0 := by
          simpa [pow_two, Complex.I_sq] using him_all
        linarith
      rw [hre2, him2, mul_zero, add_zero]
      have htf : (testF 2 δ ((n + 1 : ℝ) / q)).re =
          ((n + 1 : ℝ) / q) ^ 2 * bumpPhiHat ξ := by
        dsimp only [testF]
        rw [Φ_eq_bumpPhiHat, show -(δ / 2) * ((n + 1 : ℝ) / q) ^ 2 = -ξ by rw [hξ_val]; ring,
          bumpPhiHat_neg, show 2 * 2 - 2 = 2 by norm_num, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [htf]; dsimp only [α, h, β]; field_simp [hq0.ne']
    · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hre3 : ∫ t : ℝ, Real.cos (α * t) * φj t = 0 := by
        simpa [pow_succ, Complex.I_sq] using hre_all
      have him3 : ∫ t : ℝ, Real.sin (α * t) * φj t = α ^ 3 * bumpPhiHat ξ := by
        have : -∫ t : ℝ, Real.sin (α * t) * φj t = -(α ^ 3 * bumpPhiHat ξ) := by
          simpa [pow_succ, Complex.I_sq] using him_all
        linarith
      rw [hre3, him3, mul_zero, zero_add]
      have htf : (testF 3 δ ((n + 1 : ℝ) / q)).re =
          ((n + 1 : ℝ) / q) ^ 4 * bumpPhiHat ξ := by
        dsimp only [testF]
        rw [Φ_eq_bumpPhiHat, show -(δ / 2) * ((n + 1 : ℝ) / q) ^ 2 = -ξ by rw [hξ_val]; ring,
          bumpPhiHat_neg, show 2 * 3 - 2 = 4 by norm_num, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [htf]; dsimp only [α, h, β]; field_simp [hq0.ne']
  simp_rw [hterm_val]
  let f : ℤ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I *
    (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF j δ ((k : ℝ) / q)
  have hf_even : f.Even := fun k ↦ by
    dsimp only [f]
    have hsq1 : ((((-k : ℤ) : ℝ) : ℂ) ^ 2) = (((k : ℝ) : ℂ) ^ 2) := by push_cast; ring
    have hsq2 : (((-k : ℤ) : ℝ) / q) ^ 2 = ((k : ℝ) / q) ^ 2 := by push_cast; ring
    dsimp only [testF]
    rw [hsq1, hsq2]
    rcases hj with rfl | rfl <;> push_cast <;> ring
  have hf_zero : f 0 = 0 := by
    dsimp only [f, testF]
    have hm_pos : 0 < 2 * j - 2 := by rcases hj with rfl | rfl <;> norm_num
    simp [zero_pow hm_pos.ne']
  have hsum_f : Summable f := by
    obtain ⟨K₀, _, _, _, hbd0, _⟩ := testG_fourier_decay hj
    let s := Real.sqrt δ
    have hs : 0 < s := Real.sqrt_pos.mpr hδ0
    let A := s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ * K₀
    refine ((Real.summable_abs_int_rpow one_lt_two).mul_left (A * q ^ 2)).of_norm_bounded_eventually
      ?_
    have hfin_k : {k : ℤ | ¬ k ≠ 0}.Finite := (Set.finite_singleton 0).subset fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_not] at hx; exact hx
    filter_upwards [Filter.eventually_cofinite.mpr hfin_k] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    dsimp only [f]
    have hnorm_e : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)) =
          ((2 * Real.pi * (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hnorm_e, one_mul]
    have htf : ‖testF j δ ((k : ℝ) / q)‖ =
        s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * ((k : ℝ) / q))‖ := by
      have hsc : testF j δ ((k : ℝ) / q) =
          ((s ^ (-(2 * j - 2 : ℝ)) : ℝ) : ℂ) * testG j (s * ((k : ℝ) / q)) :=
        testF_eq_scaled (by rcases hj with rfl | rfl <;> norm_num) hδ0 _
      rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
    have h1 : 1 + ((k : ℝ) / q) ^ 2 ≤ max 1 δ⁻¹ * (1 + (s * ((k : ℝ) / q)) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hδ0.le]
      rcases le_or_gt 1 δ with h1 | h1
      · rw [max_eq_left (inv_le_one_of_one_le₀ h1), one_mul]; nlinarith [sq_nonneg ((k : ℝ) / q)]
      · rw [max_eq_right (one_le_inv₀ hδ0 |>.mpr h1.le), mul_add, mul_one, ← mul_assoc,
          inv_mul_cancel₀ hδ0.ne', one_mul]; linarith [one_le_inv₀ hδ0 |>.mpr h1.le]
    have hden : (k : ℝ) ^ 2 / q ^ 2 ≤ 1 + ((k : ℝ) / q) ^ 2 := by rw [div_pow]; linarith
    have h_prod : (1 + ((k : ℝ) / q) ^ 2) *
        (s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * ((k : ℝ) / q))‖) ≤ A := by
      have h_le1 := mul_le_mul_of_nonneg_right h1 (by positivity :
        0 ≤ s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * ((k : ℝ) / q))‖)
      have h_eq1 : (max 1 δ⁻¹ * (1 + (s * ((k : ℝ) / q)) ^ 2)) *
          (s ^ (-(2 * j - 2 : ℝ)) * ‖testG j (s * ((k : ℝ) / q))‖) =
          s ^ (-(2 * j - 2 : ℝ)) * max 1 δ⁻¹ *
            ((1 + (s * ((k : ℝ) / q)) ^ 2) * ‖testG j (s * ((k : ℝ) / q))‖) := by ring
      exact h_le1.trans (h_eq1.trans_le (mul_le_mul_of_nonneg_left (hbd0 _) (by positivity)))
    calc ‖testF j δ ((k : ℝ) / q)‖
        ≤ A / (1 + ((k : ℝ) / q) ^ 2) := by rw [le_div_iff₀' (by positivity), htf]; exact h_prod
      _ ≤ A / ((k : ℝ) ^ 2 / q ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (A * q ^ 2) * |(k : ℝ)| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]; field_simp [hk_ne, hq0.ne']
  have hZ_nat : Z = 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
    have hs := tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hsum_f
    rw [hf_zero, zero_add, nsmul_eq_mul, Nat.cast_ofNat] at hs
    have hpnat : ∑' n : ℕ+, f n = ∑' n : ℕ, f (n + 1 : ℕ) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ f (n : ℤ))]
      exact tsum_congr fun n ↦ by
        have hn_val : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℤ) = ((n + 1 : ℕ) : ℤ) := rfl
        rw [hn_val]
    exact hs.trans (by rw [hpnat])
  have hsum_nat : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    hsum_f.comp_injective fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by omega
  rcases hj with rfl | rfl
  · simp only [↓reduceIte]
    have him_eq : Z.im = 2 * ∑' n : ℕ,
        Real.sin (2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ))) *
          (testF 2 δ ((n + 1 : ℝ) / q)).re := by
      rw [hZ_nat, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      change 2 * Complex.imCLM (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) = _
      rw [Complex.imCLM.map_tsum hsum_nat]
      congr 1; refine tsum_congr fun n ↦ ?_
      dsimp only [f]
      simp_rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      let r : ℝ := ((n + 1 : ℝ) / q) ^ 2 * bumpPhiHat (-(δ / 2) * ((n + 1 : ℝ) / q) ^ 2)
      have htf_c : testF 2 δ (((n : ℝ) + 1) / q) = (r : ℂ) := by
        dsimp only [testF, r]
        rw [Φ_eq_bumpPhiHat, show 2 * 2 - 2 = 2 by norm_num]; push_cast; ring
      have harg : 2 * Real.pi * Complex.I *
          (((m : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ 2 / ((q : ℝ) : ℂ)) =
          ((2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [htf_c, Complex.ofReal_re, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_im, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him_eq, tsum_mul_left]; ring
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hre_eq : Z.re = 2 * ∑' n : ℕ,
        Real.cos (2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ))) *
          (testF 3 δ ((n + 1 : ℝ) / q)).re := by
      rw [hZ_nat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      change 2 * Complex.reCLM (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) = _
      rw [Complex.reCLM.map_tsum hsum_nat]
      congr 1; refine tsum_congr fun n ↦ ?_
      dsimp only [f]
      simp_rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      let r : ℝ := ((n + 1 : ℝ) / q) ^ 4 * bumpPhiHat (-(δ / 2) * ((n + 1 : ℝ) / q) ^ 2)
      have htf_c : testF 3 δ (((n : ℝ) + 1) / q) = (r : ℂ) := by
        dsimp only [testF, r]
        rw [Φ_eq_bumpPhiHat, show 2 * 3 - 2 = 4 by norm_num]; push_cast; ring
      have harg : 2 * Real.pi * Complex.I *
          (((m : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ 2 / ((q : ℝ) : ℂ)) =
          ((2 * Real.pi * (((m : ℝ) * ((n + 1 : ℝ) ^ 2)) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [htf_c, Complex.ofReal_re, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_eq, tsum_mul_left]; ring


end Papers.arxiv_2607_03450

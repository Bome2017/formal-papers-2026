module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2609_16426.Defs

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Young

/-!
# Canonical $\ell^p(\mathbb{Z})$ Operator and Ionescu--Wainger Convolution Kernel

This module lifts the discrete Ionescu--Wainger multiplier operator `ionescuWaingerOp` on
$\ell^1(\mathbb{Z}) \cap \ell^p(\mathbb{Z})$ to a bounded linear operator `ionescuWaingerCLM`
on Mathlib's `lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)`. We prove that the convolution kernel
$K(n) = \mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[m])(n)$ lies
in $\ell^1(\mathbb{Z})$ for $m \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $\varepsilon > 0$,
and conclude boundedness on $\ell^p(\mathbb{Z})$ via Young's convolution inequality
(`MeasureTheory.eLpNorm_convolution_le`).

## Main declarations

- `Papers.arxiv_2609_16426.norm_lp_eq_seqLpNorm`, `Papers.arxiv_2609_16426.seqToLp`:
  Isometric identification of `seqLpNorm` with Mathlib's `lp`.
- `Papers.arxiv_2609_16426.ionescuWaingerKernel`,
  `Papers.arxiv_2609_16426.summable_norm_ionescuWaingerKernel`:
  Kernel decomposition and $\ell^1(\mathbb{Z})$ summability.
- `Papers.arxiv_2609_16426.ionescuWaingerCLM`,
  `Papers.arxiv_2609_16426.ionescuWaingerCLM_apply_of_summable`,
  `Papers.arxiv_2609_16426.ionescuWaingerOpNorm`,
  `Papers.arxiv_2609_16426.le_ionescuWaingerOpNorm_of_witness`:
  Operator norm on `lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)` and witness lower bound.

## Source correspondence

- `main.tex` (Section 2.3, Section 3).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators Convolution ENNReal FourierTransform SchwartzMap
open AddCircle MeasureTheory

public section

/-- For `1 ≤ p` and `f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)`, the Mathlib `lp` norm coincides
with `seqLpNorm p f`. -/
lemma norm_lp_eq_seqLpNorm {p : ℝ} (hp : 1 ≤ p)
    (f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖f‖ = seqLpNorm p f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_real : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hp0
  rw [lp.norm_eq_tsum_rpow hp_real, seqLpNorm_def, ENNReal.toReal_ofReal hp0.le]

/-- Embeds a `p`-summable sequence `f : ℤ → ℂ` (`1 ≤ p`) into Mathlib's
`lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)`. -/
noncomputable def seqToLp (p : ℝ) (hp : 1 ≤ p) (f : ℤ → ℂ)
    (hf : Summable fun x : ℤ ↦ ‖f x‖ ^ p) :
    lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p) :=
  ⟨f, by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    change Memℓp f (ENNReal.ofReal p)
    rw [memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0),
      ENNReal.toReal_ofReal hp0.le]
    exact hf⟩

@[simp]
lemma seqToLp_apply (p : ℝ) (hp : 1 ≤ p) (f : ℤ → ℂ)
    (hf : Summable fun x : ℤ ↦ ‖f x‖ ^ p) (x : ℤ) :
    seqToLp p hp f hf x = f x := by
  rfl

lemma norm_seqToLp (p : ℝ) (hp : 1 ≤ p) (f : ℤ → ℂ)
    (hf : Summable fun x : ℤ ↦ ‖f x‖ ^ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖seqToLp p hp f hf‖ = seqLpNorm p f :=
  norm_lp_eq_seqLpNorm hp (seqToLp p hp f hf)

/-- Every $\ell^1(\mathbb{Z})$ sequence belongs to $\ell^p(\mathbb{Z})$ for $1 \leq p$. -/
lemma summable_rpow_of_summable_norm {p : ℝ} (hp : 1 ≤ p) {f : ℤ → ℂ}
    (hf : Summable fun x : ℤ ↦ ‖f x‖) :
    Summable fun x : ℤ ↦ ‖f x‖ ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmem : Memℓp f 1 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hf
  have hmemp : Memℓp f (ENNReal.ofReal p) :=
    hmem.of_exponent_ge (ENNReal.one_le_ofReal.mpr hp)
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0]
    exact lt_of_lt_of_le zero_lt_one hp
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal hp0] at hmemp
  exact hmemp

/-- The convolution kernel $K(n) = \mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon,
\mathcal{R}_{\leq N}}[m])(n)$ on $\mathbb{Z}$. -/
noncomputable def ionescuWaingerKernel (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) (n : ℤ) : ℂ :=
  discreteFourierInv (majorArcMultiplier ε N m) n

lemma ionescuWaingerKernel_def (ε : ℝ) (N : ℕ) (m : ℝ → ℂ) (n : ℤ) :
    ionescuWaingerKernel ε N m n = discreteFourierInv (majorArcMultiplier ε N m) n := by
  rfl

private noncomputable def scaledShiftedSchwartz (ε c : ℝ) (hε : 0 < ε) (m : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ ↦ ε⁻¹ * (x - c))
    ((Function.HasTemperateGrowth.const ε⁻¹).mul
      (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const c)))
    ⟨1, (1 + |c|) * max 1 ε, fun x ↦ by
      have hx : |x| ≤ |x - c| + |c| := by
        simpa [sub_add_cancel] using abs_add_le (x - c) c
      have h1 : |x - c| = ε * |ε⁻¹ * (x - c)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
        field_simp [hε.ne']
      have hmax : (1 : ℝ) ≤ max 1 ε := le_max_left 1 ε
      have hε_le : ε ≤ (1 + |c|) * max 1 ε := by
        calc ε ≤ max 1 ε := le_max_right 1 ε
          _ = 1 * max 1 ε := (one_mul _).symm
          _ ≤ (1 + |c|) * max 1 ε := by gcongr; linarith [abs_nonneg c]
      have hc_le : |c| ≤ (1 + |c|) * max 1 ε := by
        calc |c| = |c| * 1 := (mul_one _).symm
          _ ≤ (1 + |c|) * max 1 ε :=
              mul_le_mul (by linarith [abs_nonneg c]) hmax zero_le_one (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one]
      nlinarith [abs_nonneg (ε⁻¹ * (x - c))]⟩
    m

private lemma scaledShiftedSchwartz_apply (ε c : ℝ) (hε : 0 < ε) (m : 𝓢(ℝ, ℂ)) (y : ℝ) :
    scaledShiftedSchwartz ε c hε m y = m (ε⁻¹ * (y - c)) :=
  congrFun (SchwartzMap.compCLM_apply ℂ _ _ m) y

private lemma localNorm_summable_scaledShifted (ε c : ℝ) (hε : 0 < ε) (m : 𝓢(ℝ, ℂ)) :
    ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun k : ℤ ↦
        ‖((scaledShiftedSchwartz ε c hε m).toContinuousMap.comp
          (ContinuousMap.addRight k)).restrict K‖ := by
  intro K
  have hdec := (scaledShiftedSchwartz ε c hε m).isBigO_cocompact_rpow (-2)
  have hb := isBigO_norm_restrict_cocompact
    (scaledShiftedSchwartz ε c hε m).toContinuousMap (by norm_num : (0 : ℝ) < 2) hdec
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((hb K).comp_tendsto Int.tendsto_coe_cofinite)

private lemma singleArcKernel_eq_periodic_tsum (ε c : ℝ) (hε : 0 < ε) (m : 𝓢(ℝ, ℂ)) :
    (singleArcKernel_periodic ε c m).lift =
      Function.Periodic.lift
        ((scaledShiftedSchwartz ε c hε m).toContinuousMap.periodic_tsum_comp_add_zsmul 1) := by
  let h := scaledShiftedSchwartz ε c hε m
  have hsum : Summable fun n : ℤ ↦
      h.toContinuousMap.comp (ContinuousMap.addRight (n • (1 : ℝ))) :=
    ContinuousMap.summable_of_locally_summable_norm fun K ↦ by
      simpa only [zsmul_one] using localNorm_summable_scaledShifted ε c hε m K
  refine funext fun ξ ↦ QuotientAddGroup.induction_on ξ fun x ↦ ?_
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, singleArcKernel_def]
  change _ = (∑' n : ℤ, h.toContinuousMap.comp (ContinuousMap.addRight (n • (1 : ℝ)))) x
  rw [← ContinuousMap.tsum_apply hsum x]
  refine ((Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ m (ε⁻¹ * (x - c - (k : ℝ)))).symm.trans ?_
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight, zsmul_one,
    Int.cast_neg, sub_neg_eq_add]
  change m (ε⁻¹ * (x - c + (k : ℝ))) = scaledShiftedSchwartz ε c hε m (x + (k : ℝ))
  rw [scaledShiftedSchwartz_apply]
  congr 2
  ring

private lemma continuous_singleArcKernel (ε c : ℝ) (hε : 0 < ε) (m : 𝓢(ℝ, ℂ)) :
    Continuous (singleArcKernel_periodic ε c m).lift := by
  rw [singleArcKernel_eq_periodic_tsum ε c hε m]
  exact continuous_coinduced_dom.mpr (map_continuous _)

private lemma continuous_majorArcMultiplier {ε : ℝ} (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ)) :
    Continuous (majorArcMultiplier ε N m) := by
  have heq : majorArcMultiplier ε N m =
      fun ξ : UnitAddCircle ↦
        ∑ p ∈ canonicalFractions N,
          (singleArcKernel_periodic ε (canonicalFractionVal p) m).lift ξ := by
    refine funext fun ξ ↦ QuotientAddGroup.induction_on ξ fun x ↦ ?_
    rw [majorArcMultiplier_coe]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (Function.Periodic.lift_coe _ x).symm
  rw [heq]
  exact continuous_finsetSum _ fun p _ ↦
    continuous_singleArcKernel ε (canonicalFractionVal p) hε m

private lemma discreteFourierInv_singleArcKernel {ε c : ℝ} (hε : 0 < ε) (m : 𝓢(ℝ, ℂ))
    (n : ℤ) :
    discreteFourierInv (singleArcKernel_periodic ε c m).lift n =
      (ε : ℂ) * eChar ((n : ℂ) * c) * 𝓕⁻ (m : ℝ → ℂ) (ε * n) := by
  let h := scaledShiftedSchwartz ε c hε m
  have hnorm := localNorm_summable_scaledShifted ε c hε m
  have hfc := Real.fourierCoeff_tsum_comp_add hnorm (-n)
  have hdiv : discreteFourierInv (singleArcKernel_periodic ε c m).lift n =
      fourierCoeff (singleArcKernel_periodic ε c m).lift (-n) := by
    rw [discreteFourierInv_def]
    simp only [fourierCoeff, neg_neg, smul_eq_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
  have hcoe_fn : ((scaledShiftedSchwartz ε c hε m).toContinuousMap : ℝ → ℂ) = (h : ℝ → ℂ) := rfl
  rw [hdiv, singleArcKernel_eq_periodic_tsum ε c hε m, hfc, hcoe_fn, Int.cast_neg,
    ← Real.fourierInv_eq_fourier_neg (h : ℝ → ℂ) n]
  rw [Real.fourierInv_eq' (h : ℝ → ℂ) n, Real.fourierInv_eq' (m : ℝ → ℂ) (ε * n)]
  have hinner : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v ↦ by simp [mul_comm]
  simp only [hinner]
  have hshift :
      (∫ v : ℝ, Complex.exp ((↑(2 * Real.pi * (v * n)) : ℂ) * Complex.I) • h v) =
        ∫ u : ℝ,
          Complex.exp ((↑(2 * Real.pi * ((u + c) * n)) : ℂ) * Complex.I) * m (ε⁻¹ * u) := by
    have heq : (fun v : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (v * n)) : ℂ) * Complex.I) • h v) =
        fun v : ℝ ↦
          Complex.exp ((↑(2 * Real.pi * (v * n)) : ℂ) * Complex.I) * m (ε⁻¹ * (v - c)) := by
      ext v
      rw [smul_eq_mul, scaledShiftedSchwartz_apply]
    rw [heq]
    simpa [add_sub_cancel_right] using (integral_add_right_eq_self
      (fun v : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (v * n)) : ℂ) * Complex.I) *
          m (ε⁻¹ * (v - c))) c).symm
  rw [hshift]
  have hfac :
      (∫ u : ℝ,
          Complex.exp ((↑(2 * Real.pi * ((u + c) * n)) : ℂ) * Complex.I) * m (ε⁻¹ * u)) =
        eChar ((n : ℂ) * c) *
          ∫ u : ℝ, Complex.exp ((↑(2 * Real.pi * (u * n)) : ℂ) * Complex.I) * m (ε⁻¹ * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← mul_assoc (eChar _), eChar_def, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac]
  have hscale :
      (∫ u : ℝ, Complex.exp ((↑(2 * Real.pi * (u * n)) : ℂ) * Complex.I) * m (ε⁻¹ * u)) =
        ε • ∫ v : ℝ,
          Complex.exp ((↑(2 * Real.pi * (v * (ε * n))) : ℂ) * Complex.I) • m v := by
    have hcomp := Measure.integral_comp_mul_left
      (fun v : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (v * (ε * n))) : ℂ) * Complex.I) * m v) ε⁻¹
    have hmatch : (fun u : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (u * n)) : ℂ) * Complex.I) * m (ε⁻¹ * u)) =
        fun u : ℝ ↦
          Complex.exp ((↑(2 * Real.pi * ((ε⁻¹ * u) * (ε * n))) : ℂ) * Complex.I) *
            m (ε⁻¹ * u) := by
      ext u
      have hmul : (ε⁻¹ * u) * (ε * n) = u * n := by field_simp [hε.ne']
      rw [hmul]
    rw [hmatch, hcomp, inv_inv, abs_of_pos hε]
    simp only [smul_eq_mul]
  rw [hscale, Complex.real_smul]
  ring

/-- Explicit decomposition of `ionescuWaingerKernel` as a finite sum over $\mathcal{R}_{\leq N}$
of modulated dilations of $\mathcal{F}_{\mathbb{R}}^{-1} m$. -/
lemma ionescuWaingerKernel_eq_sum {ε : ℝ} (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ)) (n : ℤ) :
    ionescuWaingerKernel ε N m n =
      ∑ p ∈ canonicalFractions N,
        (ε : ℂ) * eChar ((n : ℂ) * canonicalFractionVal p) * 𝓕⁻ (m : ℝ → ℂ) (ε * n) := by
  rw [ionescuWaingerKernel_def, discreteFourierInv_def]
  have hfn :
      (fun ξ : UnitAddCircle ↦ majorArcMultiplier ε N m ξ * fourier n ξ) =
        fun ξ : UnitAddCircle ↦
          ∑ p ∈ canonicalFractions N,
            (singleArcKernel_periodic ε (canonicalFractionVal p) m).lift ξ * fourier n ξ := by
    refine funext fun ξ ↦ QuotientAddGroup.induction_on ξ fun x ↦ ?_
    rw [majorArcMultiplier_coe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Function.Periodic.lift_coe]
  rw [hfn, integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← discreteFourierInv_def]
    exact discreteFourierInv_singleArcKernel hε m n
  · intro p _
    exact ((continuous_singleArcKernel ε (canonicalFractionVal p) hε m).mul
      (fourier n).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Ionescu--Wainger convolution kernel belongs to $\ell^1(\mathbb{Z})$ whenever $m \in
\mathcal{S}(\mathbb{R}, \mathbb{C})$ and $\varepsilon > 0$. -/
lemma summable_norm_ionescuWaingerKernel {ε : ℝ} (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℤ ↦ ‖ionescuWaingerKernel ε N m n‖ := by
  rcases (𝓕⁻ m).decay 2 0 with ⟨C, _, hC⟩
  rcases (𝓕⁻ m).decay 0 0 with ⟨C₀, _, hC₀⟩
  have hinv_sum : Summable fun n : ℤ ↦ |(n : ℝ)| ^ (-2 : ℝ) :=
    Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
  let M : ℝ := max (ε * C₀) (C / ε)
  have hbase : Summable fun n : ℤ ↦
      M * (if n = 0 then (1 : ℝ) else |(n : ℝ)| ^ (-2 : ℝ)) := by
    refine Summable.mul_left M ?_
    have heq : (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else |(n : ℝ)| ^ (-2 : ℝ)) =
        fun n : ℤ ↦ |(n : ℝ)| ^ (-2 : ℝ) + (if n = 0 then (1 : ℝ) else 0) := by
      ext n
      split_ifs with hn <;> simp [hn]
    rw [heq]
    exact hinv_sum.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have hterm : Summable fun n : ℤ ↦ ‖(ε : ℂ) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hcoe : 𝓕⁻ (m : ℝ → ℂ) (ε * n) = (𝓕⁻ m) (ε * n) := by
      simpa using congrFun (SchwartzMap.fourierInv_coe m).symm (ε * n)
    rw [hcoe]
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, mul_zero, ↓reduceIte, mul_one]
      have h0 := hC₀ 0
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact (mul_le_mul_of_nonneg_left h0 hε.le).trans (le_max_left _ _)
    · simp only [hn, ↓reduceIte]
      have h2 := hC (ε * n)
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h2
      have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      have hle1 : ‖(𝓕⁻ m) (ε * n)‖ ≤ C / (ε ^ 2 * |(n : ℝ)| ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : |ε * (n : ℝ)| ^ 2 = ε ^ 2 * |(n : ℝ)| ^ 2 := by
          rw [abs_mul, abs_of_pos hε, mul_pow]
        rw [hsq, mul_comm] at h2
        exact h2
      have hle2 : ε * ‖(𝓕⁻ m) (ε * n)‖ ≤ (C / ε) * |(n : ℝ)| ^ (-2 : ℝ) := by
        have hrpow : |(n : ℝ)| ^ (-2 : ℝ) = (|(n : ℝ)| ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
            Real.rpow_natCast]
        rw [hrpow]
        calc ε * ‖(𝓕⁻ m) (ε * n)‖
            ≤ ε * (C / (ε ^ 2 * |(n : ℝ)| ^ 2)) := mul_le_mul_of_nonneg_left hle1 hε.le
          _ = (C / ε) * (|(n : ℝ)| ^ 2)⁻¹ := by field_simp [hε.ne', hpos.ne']
      exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hK : Summable fun n : ℤ ↦
      (canonicalFractions N).card • ‖(ε : ℂ) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖ :=
    hterm.const_smul _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hK
  rw [ionescuWaingerKernel_eq_sum hε N m n]
  calc ‖∑ p ∈ canonicalFractions N,
        (ε : ℂ) * eChar ((n : ℂ) * canonicalFractionVal p) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖
      ≤ ∑ p ∈ canonicalFractions N,
          ‖(ε : ℂ) * eChar ((n : ℂ) * canonicalFractionVal p) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖ :=
        norm_sum_le _ _
    _ = ∑ _p ∈ canonicalFractions N, ‖(ε : ℂ) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcoe : ((n : ℂ) * canonicalFractionVal p) =
            (((n : ℝ) * canonicalFractionVal p : ℝ) : ℂ) := by
          push_cast; rfl
        simp only [norm_mul, hcoe, norm_eChar_real, mul_one]
    _ = (canonicalFractions N).card • ‖(ε : ℂ) * 𝓕⁻ (m : ℝ → ℂ) (ε * n)‖ :=
        Finset.sum_const _

private lemma eLpNorm_count_eq_seqLpNorm {p : ℝ} (hp : 1 ≤ p) {f : ℤ → ℂ}
    (hf : Summable fun x : ℤ ↦ ‖f x‖ ^ p) :
    eLpNorm f (ENNReal.ofReal p) Measure.count = ENNReal.ofReal (seqLpNorm p f) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable f Measure.count :=
    (measurable_of_countable f).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hmeas,
    ENNReal.toReal_ofReal hp0.le, lintegral_count]
  have htsum : (∑' x : ℤ, ‖f x‖ₑ ^ p) = ENNReal.ofReal (∑' x : ℤ, ‖f x‖ ^ p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) hf]
    refine tsum_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [htsum, ENNReal.ofReal_rpow_of_nonneg
    (tsum_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) (by positivity),
    ← seqLpNorm_def]

private lemma eLpNorm_count_one_eq {K : ℤ → ℂ} (hK : Summable fun n : ℤ ↦ ‖K n‖) :
    eLpNorm K 1 Measure.count = ENNReal.ofReal (∑' n : ℤ, ‖K n‖) := by
  have hmeas : AEStronglyMeasurable K Measure.count :=
    (measurable_of_countable K).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas, lintegral_count,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hK]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_norm]

private lemma summable_and_seqLpNorm_le_of_eLpNorm_count_le {p : ℝ} (hp : 1 ≤ p)
    {g : ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hle : eLpNorm g (ENNReal.ofReal p) Measure.count ≤ ENNReal.ofReal M) :
    Summable (fun x : ℤ ↦ ‖g x‖ ^ p) ∧ seqLpNorm p g ≤ M := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable g Measure.count :=
    (measurable_of_countable g).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hmeas,
    ENNReal.toReal_ofReal hp0.le, lintegral_count] at hle
  have hpow : (∑' x : ℤ, ‖g x‖ₑ ^ p) ≤ ENNReal.ofReal (M ^ p) := by
    have hpow' : ((∑' x : ℤ, ‖g x‖ₑ ^ p) ^ (1 / p)) ^ p ≤ (ENNReal.ofReal M) ^ p :=
      ENNReal.rpow_le_rpow hle hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hM hp0.le] at hpow'
    exact hpow'
  have hfin : ∀ s : Finset ℤ, ∑ x ∈ s, ‖g x‖ ^ p ≤ M ^ p := by
    intro s
    have hsum_le : ∑ x ∈ s, ENNReal.ofReal (‖g x‖ ^ p) ≤ ENNReal.ofReal (M ^ p) := by
      calc ∑ x ∈ s, ENNReal.ofReal (‖g x‖ ^ p)
          = ∑ x ∈ s, ‖g x‖ₑ ^ p := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        _ ≤ ∑' x : ℤ, ‖g x‖ₑ ^ p := sum_le_tsum s
        _ ≤ ENNReal.ofReal (M ^ p) := hpow
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)] at hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM p)).mp hsum_le
  have hsum : Summable fun x : ℤ ↦ ‖g x‖ ^ p :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hfin
  refine ⟨hsum, ?_⟩
  rw [seqLpNorm_def]
  calc (∑' x : ℤ, ‖g x‖ ^ p) ^ (1 / p)
      ≤ (M ^ p) ^ (1 / p) := Real.rpow_le_rpow
          (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (hsum.tsum_le_of_sum_le hfin) (by positivity)
    _ = M := by rw [one_div]; exact Real.rpow_rpow_inv hM hp0.ne'

private lemma integrable_count_iff_summable_norm {g : ℤ → ℂ} :
    Integrable g Measure.count ↔ Summable fun x : ℤ ↦ ‖g x‖ := by
  have hmeas : AEStronglyMeasurable g Measure.count :=
    (measurable_of_countable g).aestronglyMeasurable
  constructor
  · intro hg
    have hfin : (∑' x : ℤ, (‖g x‖₊ : ℝ≥0∞)) < ⊤ := by
      have h2 := hg.2
      rw [hasFiniteIntegral_def, lintegral_count] at h2
      simpa only [eNorm_eq_nnNorm] using h2
    have hnn : Summable fun x : ℤ ↦ ‖g x‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne
    simpa [coe_nnNorm] using NNReal.summable_coe.mpr hnn
  · intro hg
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_count]
    calc ∑' x : ℤ, ‖g x‖ₑ
        = ∑' x : ℤ, ENNReal.ofReal ‖g x‖ := tsum_congr fun x ↦ (ofReal_norm (g x)).symm
      _ = ENNReal.ofReal (∑' x : ℤ, ‖g x‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hg).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

private lemma norm_entry_le_lp {p : ℝ} (hp : 1 ≤ p)
    (f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)) (y : ℤ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖f y‖ ≤ ‖f‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmem : Summable fun x : ℤ ↦ ‖f x‖ ^ p := by
    have hf := lp.memℓp f
    rw [memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0),
      ENNReal.toReal_ofReal hp0.le] at hf
    exact hf
  have h1 : ‖f y‖ ^ p ≤ ∑' x : ℤ, ‖f x‖ ^ p :=
    hmem.le_tsum y fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h2 : (‖f y‖ ^ p) ^ (1 / p) ≤ (∑' x : ℤ, ‖f x‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1 (by positivity)
  rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', ← one_div, ← seqLpNorm_def,
    ← norm_lp_eq_seqLpNorm hp f] at h2
  exact h2

private lemma convolution_exists_kernel {p : ℝ} (hp : 1 ≤ p) {K : ℤ → ℂ}
    (hK : Summable fun n : ℤ ↦ ‖K n‖) (f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)) :
    ConvolutionExists K (f : ℤ → ℂ) (ContinuousLinearMap.lsmul ℂ ℂ) Measure.count := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro x
  rw [ConvolutionExistsAt, integrable_count_iff_summable_norm]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (hK.mul_right ‖f‖)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_entry_le_lp hp f (x - t)) (norm_nonneg _)

/-- The Ionescu--Wainger major-arc multiplier operator lifted to a bounded linear operator on
Mathlib's `lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)` via $\ell^1(\mathbb{Z}) \star \ell^p(\mathbb{Z})
\to \ell^p(\mathbb{Z})$ Young's inequality. -/
noncomputable def ionescuWaingerCLM (ε : ℝ) (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ))
    (p : ℝ) [hp : Fact (1 ≤ ENNReal.ofReal p)] :
    lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p) →L[ℂ] lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p) :=
  let hp_real : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  let K : ℤ → ℂ := ionescuWaingerKernel ε N m
  have hK : Summable fun n : ℤ ↦ ‖K n‖ := summable_norm_ionescuWaingerKernel hε N m
  have hbound : ∀ f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p),
      Summable (fun x : ℤ ↦ ‖(K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f) x‖ ^ p) ∧
        seqLpNorm p (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f) ≤
          (∑' n : ℤ, ‖K n‖) * ‖f‖ := by
    intro f
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp_real
    have hf_sum : Summable fun x : ℤ ↦ ‖f x‖ ^ p := by
      have hm := lp.memℓp f
      rw [memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0),
        ENNReal.toReal_ofReal hp0.le] at hm
      exact hm
    have hy := MeasureTheory.eLpNorm_convolution_le
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
      (f := K) (g := (f : ℤ → ℂ)) (μ := Measure.count)
      (measurable_of_countable K).aestronglyMeasurable
      (measurable_of_countable (f : ℤ → ℂ)).aestronglyMeasurable
      hp.out
    have hK1 : eLpNorm K 1 Measure.count = ENNReal.ofReal (∑' n : ℤ, ‖K n‖) :=
      eLpNorm_count_one_eq hK
    have hf_elp : eLpNorm (f : ℤ → ℂ) (ENNReal.ofReal p) Measure.count = ENNReal.ofReal ‖f‖ := by
      rw [eLpNorm_count_eq_seqLpNorm hp_real hf_sum, norm_lp_eq_seqLpNorm hp_real f]
    have hL : ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      simp
    have hle : eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f)
        (ENNReal.ofReal p) Measure.count ≤ ENNReal.ofReal ((∑' n : ℤ, ‖K n‖) * ‖f‖) := by
      calc eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f)
            (ENNReal.ofReal p) Measure.count
          ≤ ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
              eLpNorm K 1 Measure.count *
              eLpNorm (f : ℤ → ℂ) (ENNReal.ofReal p) Measure.count := hy
        _ ≤ 1 * ENNReal.ofReal (∑' n : ℤ, ‖K n‖) * ENNReal.ofReal ‖f‖ := by
              rw [hK1, hf_elp]
              gcongr
        _ = ENNReal.ofReal ((∑' n : ℤ, ‖K n‖) * ‖f‖) := by
              rw [one_mul, ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact summable_and_seqLpNorm_le_of_eLpNorm_count_le hp_real
      (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg f)) hle
  LinearMap.mkContinuous
    { toFun := fun f ↦ seqToLp p hp_real
        (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f) (hbound f).1
      map_add' := fun f g ↦ by
        ext x
        have heq := (convolution_exists_kernel hp_real hK f).distrib_add
          (convolution_exists_kernel hp_real hK g)
        simpa only [lp.coeFn_add, Pi.add_apply, seqToLp_apply] using congrFun heq x
      map_smul' := fun c f ↦ by
        ext x
        have heq := convolution_smul (L := ContinuousLinearMap.lsmul ℂ ℂ)
          (μ := Measure.count) (f := K) (g := (f : ℤ → ℂ)) (y := c)
        simpa only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, seqToLp_apply] using
          congrFun heq x }
    (∑' n : ℤ, ‖K n‖)
    fun f ↦ by
      change ‖seqToLp p hp_real _ (hbound f).1‖ ≤ (∑' n : ℤ, ‖K n‖) * ‖f‖
      rw [norm_seqToLp p hp_real]
      exact (hbound f).2

lemma ionescuWaingerCLM_apply (ε : ℝ) (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ))
    (p : ℝ) [hp : Fact (1 ≤ ENNReal.ofReal p)]
    (f : lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)) (x : ℤ) :
    (ionescuWaingerCLM ε hε N m p f) x =
      ∑' t : ℤ, ionescuWaingerKernel ε N m t * f (x - t) := by
  have hp_real : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  have hK := summable_norm_ionescuWaingerKernel hε N m
  have hint : Integrable (fun t : ℤ ↦ ionescuWaingerKernel ε N m t * f (x - t)) Measure.count := by
    rw [integrable_count_iff_summable_norm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (hK.mul_right ‖f‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_entry_le_lp hp_real f (x - t)) (norm_nonneg _)
  change (ionescuWaingerKernel ε N m ⋆[ContinuousLinearMap.lsmul ℂ ℂ, Measure.count] f) x = _
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using
    integral_countable hint

/-- On $\ell^1(\mathbb{Z}) \cap \ell^p(\mathbb{Z})$, `ionescuWaingerCLM` agrees pointwise with
`ionescuWaingerOp`. -/
lemma ionescuWaingerCLM_apply_of_summable {ε : ℝ} (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ))
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {f : ℤ → ℂ}
    (hf1 : Summable fun x : ℤ ↦ ‖f x‖) (hfp : Summable fun x : ℤ ↦ ‖f x‖ ^ p) (x : ℤ) :
    (ionescuWaingerCLM ε hε N m p (seqToLp p hp f hfp)) x = ionescuWaingerOp ε N m f x := by
  rw [ionescuWaingerCLM_apply, ionescuWaingerOp_def, discreteFourierInv_def]
  simp only [seqToLp_apply]
  have hreindex : (∑' t : ℤ, ionescuWaingerKernel ε N m t * f (x - t)) =
      ∑' y : ℤ, f y * ionescuWaingerKernel ε N m (x - y) := by
    refine ((Equiv.subLeft x).tsum_eq
      (fun t : ℤ ↦ ionescuWaingerKernel ε N m t * f (x - t))).symm.trans ?_
    refine tsum_congr fun y ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  rw [hreindex]
  have hcont : Continuous (majorArcMultiplier ε N m) := continuous_majorArcMultiplier hε N m
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hcont.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.mem_univ _))
  have hsumm_term : (fun y : ℤ ↦
      ∫ ξ : UnitAddCircle,
        (majorArcMultiplier ε N m ξ * (f y * fourier (-y) ξ)) * fourier x ξ ∂haarAddCircle) =
      fun y : ℤ ↦ f y * ionescuWaingerKernel ε N m (x - y) := by
    ext y
    rw [ionescuWaingerKernel_def, discreteFourierInv_def, ← integral_const_mul (f y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hfour : fourier (x - y) ξ = fourier (-y) ξ * fourier x ξ := by
      rw [sub_eq_neg_add, fourier_add]
    rw [hfour]
    ring
  rw [← hsumm_term]
  symm
  have heq_integrand :
      (fun ξ : UnitAddCircle ↦
        majorArcMultiplier ε N m ξ * discreteFourier f ξ * fourier x ξ) =
        fun ξ : UnitAddCircle ↦
          ∑' y : ℤ, majorArcMultiplier ε N m ξ * (f y * fourier (-y) ξ) * fourier x ξ := by
    ext ξ
    rw [discreteFourier_def, ← tsum_mul_left, ← tsum_mul_right]
  rw [heq_integrand]
  refine integral_tsum ?_ ?_
  · intro y
    exact ((hcont.mul (continuous_const.mul (fourier (-y)).continuous)).mul
      (fourier x).continuous).aestronglyMeasurable
  · have hbound_lint : ∀ y : ℤ,
        ∫⁻ ξ : UnitAddCircle,
          ‖majorArcMultiplier ε N m ξ * (f y * fourier (-y) ξ) * fourier x ξ‖ₑ ∂haarAddCircle ≤
          ENNReal.ofReal M * ENNReal.ofReal ‖f y‖ := by
      intro y
      calc ∫⁻ ξ : UnitAddCircle,
            ‖majorArcMultiplier ε N m ξ * (f y * fourier (-y) ξ) * fourier x ξ‖ₑ ∂haarAddCircle
          ≤ ∫⁻ _ξ : UnitAddCircle, ENNReal.ofReal M * ENNReal.ofReal ‖f y‖ ∂haarAddCircle := by
              refine lintegral_mono fun ξ ↦ ?_
              rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
              exact mul_le_mul_of_nonneg_right (hM ξ (Set.mem_univ _)) (norm_nonneg _)
        _ = ENNReal.ofReal M * ENNReal.ofReal ‖f y‖ := by
              rw [lintegral_const, measure_univ, mul_one]
    have htsum_ne :
        (∑' y : ℤ, ENNReal.ofReal M * ENNReal.ofReal ‖f y‖) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hf1,
        ← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hbound_lint)

/-- Operator norm of the Ionescu--Wainger multiplier operator on Mathlib's
`lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p)`. -/
noncomputable def ionescuWaingerOpNorm (ε : ℝ) (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ))
    (p : ℝ) (hp : 1 ≤ p) : ℝ :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  ‖ionescuWaingerCLM ε hε N m p‖

lemma ionescuWaingerOpNorm_nonneg (ε : ℝ) (hε : 0 < ε) (N : ℕ) (m : 𝓢(ℝ, ℂ))
    (p : ℝ) (hp : 1 ≤ p) :
    0 ≤ ionescuWaingerOpNorm ε hε N m p hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_nonneg (ionescuWaingerCLM ε hε N m p)

/-- Lower bound for `ionescuWaingerOpNorm` via any nonzero $\ell^1(\mathbb{Z})$ witness. -/
lemma le_ionescuWaingerOpNorm_of_witness {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} {m : 𝓢(ℝ, ℂ)} {f : ℤ → ℂ} (hf0 : f ≠ 0)
    (hf1 : Summable fun x : ℤ ↦ ‖f x‖) :
    Summable (fun x : ℤ ↦ ‖ionescuWaingerOp ε N m f x‖ ^ p) ∧
      seqLpNorm p (ionescuWaingerOp ε N m f) / seqLpNorm p f ≤
        ionescuWaingerOpNorm ε hε N m p hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hfp : Summable fun x : ℤ ↦ ‖f x‖ ^ p := summable_rpow_of_summable_norm hp hf1
  let fLp := seqToLp p hp f hfp
  let outLp := ionescuWaingerCLM ε hε N m p fLp
  have hout_eq : ∀ x : ℤ, outLp x = ionescuWaingerOp ε N m f x := fun x ↦
    ionescuWaingerCLM_apply_of_summable hε N m hp hf1 hfp x
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hout_sum : Summable fun x : ℤ ↦ ‖ionescuWaingerOp ε N m f x‖ ^ p := by
    have hm := lp.memℓp outLp
    rw [memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0),
      ENNReal.toReal_ofReal hp0.le] at hm
    simpa only [hout_eq] using hm
  refine ⟨hout_sum, ?_⟩
  have hf_pos : 0 < ‖fLp‖ := by
    rw [norm_seqToLp]
    exact seqLpNorm_pos hfp hf0
  have hout_norm : ‖outLp‖ = seqLpNorm p (ionescuWaingerOp ε N m f) := by
    rw [norm_lp_eq_seqLpNorm hp outLp]
    simp only [seqLpNorm_def, hout_eq]
  rw [← hout_norm, ← norm_seqToLp p hp f hfp]
  exact div_le_of_le_mul₀ hf_pos.le (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm (ionescuWaingerCLM ε hε N m p) fLp)

end

end Papers.arxiv_2609_16426

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Cieszyński, "Nonexistence of universal Fourier summation formulas for the degree below the
Hölder threshold α=1/3", arXiv:2607.23598 (arXiv:2607.23598v1), https://arxiv.org/abs/2607.23598.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2607.23598/README.md. -/

public import Papers.arxiv_2607_23598.Defs
public import TauCeti.Analysis.Fourier.Uniqueness

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Quadratic Fourier Forms, Brezis Summation Processes, and Map-Dependent Recovery

Formalizes the quadratic Fourier functionals `T_b(f) = ∑' n : ℤ, b n * |f̂(n)|^2`, their `L²` and
`C^{0,α}` continuity estimates (`\eqref{eq:T-continuity}`), Brezis summation processes
(`\eqref{eq:summation-1}`, `\eqref{eq:summation-2}`), and Proposition 4.1
(`\label{prop:map-dependent}`) resolving Brezis's Open Problems 5.7 and 5.8 for map-dependent
summation processes.

## Main declarations

* `Papers.«arxiv-2607.23598».quadSum`,
  `Papers.«arxiv-2607.23598».fourierCoeff_fourier_mul`,
  `Papers.«arxiv-2607.23598».summable_quadSum`,
  `Papers.«arxiv-2607.23598».norm_quadSum_le`,
  `Papers.«arxiv-2607.23598».norm_quadSum_sub_le`,
  `Papers.«arxiv-2607.23598».continuous_quadSum_circleHolder`: quadratic Fourier forms
  `T_b(f) = ∑' n, b n * |f̂(n)|^2` and continuity on `L²` and `CircleHolder α`.
* `Papers.«arxiv-2607.23598».IsSummationProcess`,
  `Papers.«arxiv-2607.23598».summationQuadSum`,
  `Papers.«arxiv-2607.23598».fourierDegreeSum`,
  `Papers.«arxiv-2607.23598».truncationSummationProcess`,
  `Papers.«arxiv-2607.23598».exists_isSummationProcess_summationQuadSum_eq`,
  `Papers.«arxiv-2607.23598».ae_eq_const_mul_fourier_of_finite_fourierSupport`,
  `Papers.«arxiv-2607.23598».exists_isSummationProcess_tendsto_vmoDegree`,
  `Papers.«arxiv-2607.23598».exists_isSummationProcess_tendsto_circleMapDegree`,
  `Papers.«arxiv-2607.23598».not_exists_forall_isSummationProcess_not_tendsto_vmoDegree`,
  `Papers.«arxiv-2607.23598».not_exists_forall_isSummationProcess_not_tendsto_circleMapDegree`:
  Brezis summation processes, map-dependent summation construction, and resolution of Open
  Problems 5.7 and 5.8.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.23598v1`):
* Section 1 (`eq:degree-formula`, `eq:summation-1`, `eq:summation-2`, `T_b(f)`,
  `Q_\varepsilon^\sigma(f)`):
  `fourierDegreeSum`, `IsSummationProcess`, `quadSum`, `summationQuadSum`.
* Section 2 (`eq:T-continuity`):
  `norm_quadSum_sub_le_L2`, `norm_quadSum_sub_le`, `continuous_quadSum_circleHolder`.
* Section 4 (`prop:map-dependent` and Open Problems 5.7--5.8):
  `exists_isSummationProcess_summationQuadSum_eq`,
  `ae_eq_const_mul_fourier_of_finite_fourierSupport`,
  `exists_isSummationProcess_tendsto_vmoDegree`,
  `exists_isSummationProcess_tendsto_circleMapDegree`,
  `not_exists_forall_isSummationProcess_not_tendsto_vmoDegree`,
  `not_exists_forall_isSummationProcess_not_tendsto_circleMapDegree`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23598

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal

/-! ### 1. Quadratic Fourier Sums and Continuity (`T_b(f)`) -/

section QuadSum

/-- Quadratic Fourier functional `T_b(f) = ∑' n : ℤ, b n * |f̂(n)|^2`. -/
def quadSum (b : ℤ → ℂ) (f : AddCircle (2 * Real.pi) → ℂ) : ℂ :=
  ∑' n : ℤ, b n * (‖fourierCoeff f n‖ ^ 2 : ℂ)

/-- Definitional unfolding of `quadSum`. -/
theorem quadSum_def (b : ℤ → ℂ) (f : AddCircle (2 * Real.pi) → ℂ) :
    quadSum b f = ∑' n : ℤ, b n * (‖fourierCoeff f n‖ ^ 2 : ℂ) := by rfl

/-- Multiplying by `fourier n` shifts the Fourier coefficients of any circle map by `n`. -/
theorem fourierCoeff_fourier_mul (n : ℤ) (f : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * f x) k =
      fourierCoeff f (k - n) := by
  rw [fourierCoeff, fourierCoeff]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add]
  congr 3
  ring

private theorem norm_toLp_sq_eq_integral {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    ‖hf.toLp f‖ ^ 2 = ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle := by
  have hre := congrArg (RCLike.re (K := ℂ))
    (MeasureTheory.L2.inner_def (hf.toLp f) (hf.toLp f))
  rw [← integral_re (MeasureTheory.L2.integrable_inner (hf.toLp f) (hf.toLp f))] at hre
  have hlhs : (RCLike.re (K := ℂ)) (inner ℂ (hf.toLp f) (hf.toLp f)) = ‖hf.toLp f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hrhs (x : AddCircle (2 * Real.pi)) :
      (RCLike.re (K := ℂ)) (inner ℂ (hf.toLp f x) (hf.toLp f x)) = ‖hf.toLp f x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [hlhs, hrhs] at hre
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

private theorem summable_sq_fourierCoeff {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ 2) := by
  have h := (hasSum_sq_fourierCoeff (hf.toLp f)).summable
  refine h.congr fun n ↦ ?_
  rw [fourierCoeff_congr_ae hf.coeFn_toLp]

private theorem tsum_sq_fourierCoeff_eq_norm_sq {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  have h1 := tsum_sq_fourierCoeff (hf.toLp f)
  have h2 := norm_toLp_sq_eq_integral hf
  have h3 : (fun n : ℤ ↦ ‖fourierCoeff (hf.toLp f) n‖ ^ 2) = fun n ↦ ‖fourierCoeff f n‖ ^ 2 := by
    ext n; rw [fourierCoeff_congr_ae hf.coeFn_toLp]
  rw [h3] at h1
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- For bounded `b` and `f ∈ L²`, the series defining `quadSum b f` is summable. -/
theorem summable_quadSum {b : ℤ → ℂ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    Summable (fun n : ℤ ↦ b n * (‖fourierCoeff f n‖ ^ 2 : ℂ)) := by
  refine Summable.of_norm_bounded ((summable_sq_fourierCoeff hf).mul_left M) fun n ↦ ?_
  rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _)

/-- `L²` bound on `quadSum b f`: `‖quadSum b f‖ ≤ M * ∫ t, ‖f t‖ ^ 2 ∂haarAddCircle`. -/
theorem norm_quadSum_le {b : ℤ → ℂ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    ‖quadSum b f‖ ≤ M * ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle := by
  have hs := summable_quadSum hb hf
  rw [quadSum_def]
  calc
    ‖∑' n : ℤ, b n * (‖fourierCoeff f n‖ ^ 2 : ℂ)‖
        ≤ ∑' n : ℤ, ‖b n * (‖fourierCoeff f n‖ ^ 2 : ℂ)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℤ, M * ‖fourierCoeff f n‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hs.norm ((summable_sq_fourierCoeff hf).mul_left M)
        rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _)
    _ = M * ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := tsum_mul_left
    _ = M * ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle := by
        rw [tsum_sq_fourierCoeff_eq_norm_sq hf, norm_toLp_sq_eq_integral hf]

private theorem integral_norm_sq_eq_one_of_isCircleValuedAE {f : AddCircle (2 * Real.pi) → ℂ}
    (hcirc : IsCircleValuedAE (2 * Real.pi) f) :
    ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle = 1 := by
  have hae : (fun t : AddCircle (2 * Real.pi) ↦ ‖f t‖ ^ 2) =ᵐ[haarAddCircle] fun _ ↦ 1 :=
    (isCircleValuedAE_iff.mp hcirc).mono fun t ht ↦ by simp [ht]
  rw [integral_congr_ae hae]
  simp

/-- For an a.e. circle-valued `L²` function `f`, `‖quadSum b f‖ ≤ M`. -/
theorem norm_quadSum_le_of_isCircleValuedAE {b : ℤ → ℂ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle)
    (hcirc : IsCircleValuedAE (2 * Real.pi) f) :
    ‖quadSum b f‖ ≤ M := by
  simpa [integral_norm_sq_eq_one_of_isCircleValuedAE hcirc] using norm_quadSum_le hb hf

private theorem tsum_mul_le_mul_of_sq_summable {a c : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hc : ∀ n, 0 ≤ c n) (hsa : Summable (fun n ↦ a n ^ 2)) (hsc : Summable (fun n ↦ c n ^ 2)) :
    Summable (fun n ↦ a n * c n) ∧
      ∑' n : ℤ, a n * c n ≤ Real.sqrt (∑' n : ℤ, a n ^ 2) * Real.sqrt (∑' n : ℤ, c n ^ 2) := by
  have hs : Summable (fun n ↦ a n * c n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (hc n))
      (fun n ↦ by nlinarith [sq_nonneg (a n - c n)]) ((hsa.add hsc).mul_left (1 / 2))
  refine ⟨hs, hs.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hsq : (∑ n ∈ s, a n * c n) ^ 2 ≤ (∑' n : ℤ, a n ^ 2) * (∑' n : ℤ, c n ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq s a c).trans
      (mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hsc.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
  calc
    ∑ n ∈ s, a n * c n ≤ Real.sqrt ((∑' n : ℤ, a n ^ 2) * (∑' n : ℤ, c n ^ 2)) :=
      Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt (∑' n : ℤ, a n ^ 2) * Real.sqrt (∑' n : ℤ, c n ^ 2) :=
      Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _

/-- **`L²` continuity estimate for `quadSum` (`\eqref{eq:T-continuity}`):**
`‖quadSum b f - quadSum b g‖ ≤ M * (‖f‖₂ + ‖g‖₂) * ‖f - g‖₂`. -/
theorem norm_quadSum_sub_le_L2 {b : ℤ → ℂ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    {f g : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle)
    (hg : MeasureTheory.MemLp g 2 haarAddCircle) :
    ‖quadSum b f - quadSum b g‖ ≤ M * (‖hf.toLp f‖ + ‖hg.toLp g‖) * ‖hf.toLp f - hg.toLp g‖ := by
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  set u := hf.toLp f
  set v := hg.toLp g
  have hfg : MeasureTheory.MemLp (f - g) 2 haarAddCircle := hf.sub hg
  have huv_eq : u - v = hfg.toLp (f - g) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub u v, hf.coeFn_toLp, hg.coeFn_toLp, hfg.coeFn_toLp] with
      x hx hfx hgx hfgx
    rw [hx, Pi.sub_apply, hfx, hgx, hfgx, Pi.sub_apply]
  have hdiff_coeff (n : ℤ) : fourierCoeff f n - fourierCoeff g n = fourierCoeff (u - v) n := by
    rw [← fourierCoeff_congr_ae hf.coeFn_toLp, ← fourierCoeff_congr_ae hg.coeFn_toLp,
      ← fourierBasis_repr, ← fourierBasis_repr, ← fourierBasis_repr, map_sub]; rfl
  have hsq_uv : Summable (fun n : ℤ ↦ ‖fourierCoeff (u - v) n‖ ^ 2) := by
    rw [show (fun n ↦ ‖fourierCoeff (u - v) n‖ ^ 2) = fun n ↦ ‖fourierCoeff (f - g) n‖ ^ 2 by
      ext n; rw [huv_eq, fourierCoeff_congr_ae hfg.coeFn_toLp]]
    exact summable_sq_fourierCoeff hfg
  have hcs_u := tsum_mul_le_mul_of_sq_summable (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hsq_uv (summable_sq_fourierCoeff hf)
  have hcs_v := tsum_mul_le_mul_of_sq_summable (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hsq_uv (summable_sq_fourierCoeff hg)
  have hsum_term : Summable (fun n : ℤ ↦
      M * (‖fourierCoeff (u - v) n‖ * ‖fourierCoeff f n‖ +
        ‖fourierCoeff (u - v) n‖ * ‖fourierCoeff g n‖)) :=
    (hcs_u.1.add hcs_v.1).mul_left M
  have hdiff_sum : quadSum b f - quadSum b g =
      ∑' n : ℤ, b n * ((‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff g n‖ ^ 2 : ℂ)) := by
    rw [quadSum_def, quadSum_def, ← (summable_quadSum hb hf).tsum_sub (summable_quadSum hb hg)]
    exact tsum_congr fun n ↦ by ring
  have hterm_le (n : ℤ) :
      ‖b n * ((‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff g n‖ ^ 2 : ℂ))‖ ≤
        M * (‖fourierCoeff (u - v) n‖ * ‖fourierCoeff f n‖ +
          ‖fourierCoeff (u - v) n‖ * ‖fourierCoeff g n‖) := by
    rw [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hsq : |‖fourierCoeff f n‖ ^ 2 - ‖fourierCoeff g n‖ ^ 2| ≤
        ‖fourierCoeff (u - v) n‖ * (‖fourierCoeff f n‖ + ‖fourierCoeff g n‖) := by
      rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      exact (abs_norm_sub_norm_le (fourierCoeff f n) (fourierCoeff g n)).trans_eq
        (congrArg norm (hdiff_coeff n))
    calc
      ‖b n‖ * |‖fourierCoeff f n‖ ^ 2 - ‖fourierCoeff g n‖ ^ 2|
          ≤ M * (‖fourierCoeff (u - v) n‖ * (‖fourierCoeff f n‖ + ‖fourierCoeff g n‖)) :=
        mul_le_mul (hb n) hsq (abs_nonneg _) hM
      _ = _ := by ring
  have hdiff_summable : Summable (fun n : ℤ ↦
      b n * ((‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff g n‖ ^ 2 : ℂ))) :=
    Summable.of_norm_bounded hsum_term hterm_le
  have hsqrt_uv : Real.sqrt (∑' n : ℤ, ‖fourierCoeff (u - v) n‖ ^ 2) = ‖u - v‖ := by
    have hsum_uv : ∑' n : ℤ, ‖fourierCoeff (u - v) n‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [huv_eq]
      simpa only [fourierCoeff_congr_ae hfg.coeFn_toLp] using tsum_sq_fourierCoeff_eq_norm_sq hfg
    rw [hsum_uv, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_f : Real.sqrt (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) = ‖u‖ := by
    rw [tsum_sq_fourierCoeff_eq_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_g : Real.sqrt (∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2) = ‖v‖ := by
    rw [tsum_sq_fourierCoeff_eq_norm_sq hg, Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖quadSum b f - quadSum b g‖
        ≤ ∑' n : ℤ, ‖b n * ((‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff g n‖ ^ 2 : ℂ))‖ := by
          rw [hdiff_sum]; exact norm_tsum_le_tsum_norm hdiff_summable.norm
    _ ≤ ∑' n : ℤ, M * (‖fourierCoeff (u - v) n‖ * ‖fourierCoeff f n‖ +
          ‖fourierCoeff (u - v) n‖ * ‖fourierCoeff g n‖) :=
        Summable.tsum_le_tsum hterm_le hdiff_summable.norm hsum_term
    _ = M * ((∑' n : ℤ, ‖fourierCoeff (u - v) n‖ * ‖fourierCoeff f n‖) +
          ∑' n : ℤ, ‖fourierCoeff (u - v) n‖ * ‖fourierCoeff g n‖) := by
        rw [tsum_mul_left, hcs_u.1.tsum_add hcs_v.1]
    _ ≤ M * (‖u - v‖ * ‖u‖ + ‖u - v‖ * ‖v‖) := by
        gcongr
        · exact hcs_u.2.trans_eq (by rw [hsqrt_uv, hsqrt_f])
        · exact hcs_v.2.trans_eq (by rw [hsqrt_uv, hsqrt_g])
    _ = M * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- **Uniform continuity estimate (`\eqref{eq:T-continuity}`):** if `∀ x, ‖f x - g x‖ ≤ D`, then
`‖quadSum b f - quadSum b g‖ ≤ M * (‖f‖₂ + ‖g‖₂) * D`. -/
theorem norm_quadSum_sub_le {b : ℤ → ℂ} {M D : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    {f g : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle)
    (hg : MeasureTheory.MemLp g 2 haarAddCircle) (hD : ∀ x, ‖f x - g x‖ ≤ D) :
    ‖quadSum b f - quadSum b g‖ ≤ M * (‖hf.toLp f‖ + ‖hg.toLp g‖) * D := by
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  have hD0 : 0 ≤ D := (norm_nonneg (f 0 - g 0)).trans (hD 0)
  have hL2 : ‖hf.toLp f - hg.toLp g‖ ≤ D := by
    have hfg : MeasureTheory.MemLp (f - g) 2 haarAddCircle := hf.sub hg
    have huv_eq : hf.toLp f - hg.toLp g = hfg.toLp (f - g) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
        hfg.coeFn_toLp] with x hx hfx hgx hfgx
      rw [hx, Pi.sub_apply, hfx, hgx, hfgx, Pi.sub_apply]
    have hsq : ‖hf.toLp f - hg.toLp g‖ ^ 2 ≤ D ^ 2 := by
      rw [huv_eq, norm_toLp_sq_eq_integral hfg]
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hD x) 2)).trans_eq (by simp)
    exact le_of_sq_le_sq hsq hD0
  exact (norm_quadSum_sub_le_L2 hb hf hg).trans (by gcongr)

/-- **Lipschitz continuity of `quadSum b` on `CircleHolder α`:**
`‖quadSum b f - quadSum b g‖ ≤ 2 * M * dist f g`. -/
theorem norm_quadSum_sub_le_circleHolder {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    (f g : CircleHolder α) :
    ‖quadSum b f - quadSum b g‖ ≤ 2 * M * dist f g := by
  have hnorm_one (h : CircleHolder α) : ‖h.memLp_two.toLp h‖ = 1 := by
    have hsq : ‖h.memLp_two.toLp h‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_integral h.memLp_two,
        integral_norm_sq_eq_one_of_isCircleValuedAE h.isCircleValuedAE]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · linarith [norm_nonneg (h.memLp_two.toLp h)]
  calc
    ‖quadSum b f - quadSum b g‖
        ≤ M * (‖f.memLp_two.toLp f‖ + ‖g.memLp_two.toLp g‖) * dist f g :=
      norm_quadSum_sub_le hb f.memLp_two g.memLp_two fun x ↦ f.norm_sub_le_dist g x
    _ = 2 * M * dist f g := by rw [hnorm_one f, hnorm_one g]; ring

/-- Every bounded sequence `b` defines a continuous functional `CircleHolder α → ℂ`. -/
theorem continuous_quadSum_circleHolder {α : ℝ≥0} {b : ℤ → ℂ} (hb : ∃ M : ℝ, ∀ n, ‖b n‖ ≤ M) :
    Continuous (fun f : CircleHolder α ↦ quadSum b f) := by
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hM 0)
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε / (2 * M + 1), div_pos hε (by positivity), fun g hg ↦ ?_⟩
  calc
    dist (quadSum b g) (quadSum b f)
        = ‖quadSum b g - quadSum b f‖ := dist_eq_norm _ _
    _ ≤ 2 * M * dist g f := norm_quadSum_sub_le_circleHolder hM g f
    _ < (2 * M + 1) * (ε / (2 * M + 1)) := by
        rcases eq_or_lt_of_le hM0 with rfl | hMpos
        · simp only [mul_zero, zero_mul, zero_add, one_mul]
          exact lt_of_le_of_lt le_rfl (by linarith)
        · calc
            2 * M * dist g f ≤ (2 * M + 1) * dist g f := by
              gcongr; linarith
            _ < (2 * M + 1) * (ε / (2 * M + 1)) :=
              mul_lt_mul_of_pos_left hg (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end QuadSum

/-! ### 2. Brezis Summation Processes and Map-Dependent Recovery (Section 4) -/

section SummationProcesses

/-- A **summation process** in the sense of Brezis (`\eqref{eq:summation-1}`,
`\eqref{eq:summation-2}`): for each `ε ∈ (0, 1)`, `n ↦ n * σ n ε` is bounded on `ℤ`, and for each
fixed `n : ℤ`, `σ n ε → 1` as `ε → 0⁺`. -/
def IsSummationProcess (σ : ℤ → ℝ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℤ, ‖(n : ℂ) * σ n ε‖ ≤ C) ∧
    ∀ n : ℤ, Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1)

/-- Definitional unfolding of `IsSummationProcess`. -/
theorem isSummationProcess_def (σ : ℤ → ℝ → ℂ) :
    IsSummationProcess σ =
      ((∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℤ, ‖(n : ℂ) * σ n ε‖ ≤ C) ∧
        ∀ n : ℤ, Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1)) := by rfl

@[simp, grind =]
theorem isSummationProcess_iff (σ : ℤ → ℝ → ℂ) :
    IsSummationProcess σ ↔
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℤ, ‖(n : ℂ) * σ n ε‖ ≤ C) ∧
        ∀ n : ℤ, Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- Uniform bound on `n * σ n ε` for a fixed `ε ∈ (0, 1)`. -/
theorem IsSummationProcess.bdd {σ : ℤ → ℝ → ℂ} (hσ : IsSummationProcess σ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ n : ℤ, ‖(n : ℂ) * σ n ε‖ ≤ C :=
  hσ.1 ε hε0 hε1

/-- Pointwise convergence `σ n ε → 1` as `ε → 0⁺`. -/
theorem IsSummationProcess.tendsto {σ : ℤ → ℝ → ℂ} (hσ : IsSummationProcess σ) (n : ℤ) :
    Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1) :=
  hσ.2 n

/-- Quadratic summation operator `Q_ε^σ(f) = ∑' n : ℤ, n * σ n ε * |f̂(n)|^2`. -/
def summationQuadSum (σ : ℤ → ℝ → ℂ) (ε : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : ℂ :=
  quadSum (fun n ↦ (n : ℂ) * σ n ε) f

/-- Definitional unfolding of `summationQuadSum`. -/
theorem summationQuadSum_def (σ : ℤ → ℝ → ℂ) (ε : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    summationQuadSum σ ε f = quadSum (fun n ↦ (n : ℂ) * σ n ε) f := by rfl

/-- Explicit `tsum` formula for `summationQuadSum`. -/
theorem summationQuadSum_eq_tsum (σ : ℤ → ℝ → ℂ) (ε : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    summationQuadSum σ ε f =
      ∑' n : ℤ, (n : ℂ) * σ n ε * (‖fourierCoeff f n‖ ^ 2 : ℂ) := by rfl

/-- For any summation process `σ`, `0 < ε < 1`, and `f ∈ L²`, the series defining
`summationQuadSum σ ε f` is summable. -/
theorem summable_summationQuadSum {σ : ℤ → ℝ → ℂ} (hσ : IsSummationProcess σ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.MemLp f 2 haarAddCircle) :
    Summable (fun n : ℤ ↦ (n : ℂ) * σ n ε * (‖fourierCoeff f n‖ ^ 2 : ℂ)) := by
  obtain ⟨C, hC⟩ := hσ.bdd hε0 hε1
  exact summable_quadSum hC hf

/-- Formal Fourier degree sum `∑' n : ℤ, n * |f̂(n)|^2` (`\eqref{eq:degree-formula}`). -/
def fourierDegreeSum (f : AddCircle (2 * Real.pi) → ℂ) : ℂ :=
  quadSum (fun n ↦ (n : ℂ)) f

/-- Definitional unfolding of `fourierDegreeSum`. -/
theorem fourierDegreeSum_def (f : AddCircle (2 * Real.pi) → ℂ) :
    fourierDegreeSum f = quadSum (fun n ↦ (n : ℂ)) f := by rfl

private theorem fourierCoeff_const_mul_fourier (c : ℂ) (m k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) k =
      if k = m then c else 0 := by
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

private theorem vmoDegree_const_mul_fourier {c : ℂ} (hc : ‖c‖ = 1) (m : ℤ) :
    vmoDegree (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) = m := by
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  let g : C(AddCircle (2 * Real.pi), Circle) :=
    ContinuousMap.const (AddCircle (2 * Real.pi)) u * fourierCircle m
  have heq : (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) =
      fun x ↦ (g x : ℂ) := by
    ext x
    simp [g, u]
    rfl
  rw [heq, vmoDegree_eq_circleMapDegree_of_continuous, circleMapDegree_mul,
    circleMapDegree_const, circleMapDegree_fourierCircle, zero_add]

/-- On unimodular monomials `c * fourier m` (`‖c‖ = 1`), the formal Fourier degree formula
`\eqref{eq:degree-formula}` holds unconditionally and equals `vmoDegree`. -/
theorem fourierDegreeSum_const_mul_fourier {c : ℂ} (hc : ‖c‖ = 1) (m : ℤ) :
    fourierDegreeSum (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) =
      (vmoDegree (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) : ℂ) := by
  rw [fourierDegreeSum_def, quadSum_def, vmoDegree_const_mul_fourier hc m]
  have hsingle : (fun n : ℤ ↦ (n : ℂ) *
      (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ c * _root_.fourier m x) n‖ ^ 2 : ℂ)) =
      Pi.single m (m : ℂ) := by
    ext n
    rw [fourierCoeff_const_mul_fourier]
    split_ifs with h
    · subst h
      simp [hc]
    · simp [h]
  rw [hsingle, tsum_pi_single]

/-- **Proposition 4.1 (`\label{prop:map-dependent}`):** for every map `f : AddCircle (2 * π) → ℂ`
with infinite Fourier support (in particular every `f ∈ L²` with infinite Fourier support) and
every `L : ℝ`, there exists a summation process `σ` (depending on `f` and `L`) such that
`Q_ε^σ(f) = L` for all `0 < ε < 1`. -/
theorem exists_isSummationProcess_summationQuadSum_eq {f : AddCircle (2 * Real.pi) → ℂ}
    (hinf : {n : ℤ | fourierCoeff f n ≠ 0}.Infinite) (L : ℝ) :
    ∃ σ : ℤ → ℝ → ℂ, IsSummationProcess σ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → summationQuadSum σ ε f = (L : ℂ) := by
  have hk_ex : ∀ N : ℕ, ∃ k : ℤ, (N : ℤ) < |k| ∧ fourierCoeff f k ≠ 0 := by
    intro N
    obtain ⟨k, hk_supp, hk_not⟩ := hinf.exists_notMem_finset (Finset.Icc (-(N : ℤ)) N)
    refine ⟨k, ?_, hk_supp⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
    rcases hk_not with hlt | hgt
    · exact (by linarith : (N : ℤ) < -k).trans_le (neg_le_abs k)
    · exact hgt.trans_le (le_abs_self k)
  choose k hk_abs hk_ne using hk_ex
  let A : ℕ → ℂ := fun N ↦
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (n : ℂ) * (‖fourierCoeff f n‖ ^ 2 : ℂ)
  let σ : ℤ → ℝ → ℂ := fun n ε ↦
    let N : ℕ := Nat.floor ε⁻¹
    if |n| ≤ (N : ℤ) then 1
    else if n = k N then ((L : ℂ) - A N) / ((k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ))
    else 0
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro ε _ _
    let N : ℕ := Nat.floor ε⁻¹
    let S : Finset ℤ := insert (k N) (Finset.Icc (-(N : ℤ)) N)
    refine ⟨∑ m ∈ S, ‖(m : ℂ) * σ m ε‖, fun n ↦ ?_⟩
    by_cases hnS : n ∈ S
    · exact Finset.single_le_sum (fun (m : ℤ) _ ↦ norm_nonneg ((m : ℂ) * σ m ε)) hnS
    · have hnot_le : ¬ (|n| ≤ (N : ℤ)) := by
        intro hle
        apply hnS
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr (abs_le.mp hle))
      have hne_k : n ≠ k N := fun h ↦ hnS (h ▸ Finset.mem_insert_self _ _)
      have hzero : σ n ε = 0 := by
        dsimp only [σ]
        split_ifs with h1
        · exact (hnot_le h1).elim
        · rfl
      rw [hzero, mul_zero, norm_zero]
      exact Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  · intro n
    refine tendsto_const_nhds.congr' ?_
    have hpos : (0 : ℝ) < (n.natAbs : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hpos)] with ε hε
    have hle : (n.natAbs : ℝ) ≤ ε⁻¹ := by
      have hlt : (n.natAbs : ℝ) + 1 < ε⁻¹ := (lt_inv_comm₀ hε.1 hpos).mp hε.2
      linarith
    have hfloor : |n| ≤ (Nat.floor ε⁻¹ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_floor hle
    dsimp only [σ]
    split_ifs
    rfl
  · intro ε _ _
    let N : ℕ := Nat.floor ε⁻¹
    let S : Finset ℤ := insert (k N) (Finset.Icc (-(N : ℤ)) N)
    have hk_not_mem : k N ∉ Finset.Icc (-(N : ℤ)) N := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le]
      rcases lt_trichotomy (k N) 0 with hneg | hzero | hpos
      · left
        have hlt := hk_abs N
        rw [abs_of_neg hneg] at hlt
        linarith
      · exfalso
        have hlt := hk_abs N
        rw [hzero, abs_zero] at hlt
        linarith [Nat.cast_nonneg (α := ℤ) N]
      · right
        have hlt := hk_abs N
        rw [abs_of_pos hpos] at hlt
        exact hlt
    have hk_ne_zero : (k N : ℂ) ≠ 0 := by
      have hk_int : k N ≠ 0 := by
        intro h0
        have hlt := hk_abs N
        rw [h0, abs_zero] at hlt
        linarith [Nat.cast_nonneg (α := ℤ) N]
      exact Int.cast_ne_zero.mpr hk_int
    have hcoeff_ne_zero : (‖fourierCoeff f (k N)‖ ^ 2 : ℂ) ≠ 0 := by
      have hnorm : ‖fourierCoeff f (k N)‖ ≠ 0 := norm_ne_zero_iff.mpr (hk_ne N)
      exact_mod_cast pow_ne_zero 2 hnorm
    have hsupport : ∀ n : ℤ, n ∉ S →
        (n : ℂ) * σ n ε * (‖fourierCoeff f n‖ ^ 2 : ℂ) = 0 := by
      intro n hnS
      have hnot_le : ¬ (|n| ≤ (N : ℤ)) := fun hle ↦
        hnS (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr (abs_le.mp hle)))
      have hne_k : n ≠ k N := fun h ↦ hnS (h ▸ Finset.mem_insert_self _ _)
      have hzero : σ n ε = 0 := by
        dsimp only [σ]
        split_ifs with h1
        · exact (hnot_le h1).elim
        · rfl
      rw [hzero, mul_zero, zero_mul]
    rw [summationQuadSum_eq_tsum, tsum_eq_sum hsupport, Finset.sum_insert hk_not_mem]
    have hk_term : (k N : ℂ) * σ (k N) ε * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ) = (L : ℂ) - A N := by
      have hnot_le : ¬ (|k N| ≤ (N : ℤ)) := not_le.mpr (hk_abs N)
      have hσk : σ (k N) ε = ((L : ℂ) - A N) / ((k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ)) := by
        dsimp only [σ]
        split_ifs <;> first | rfl | exact (hnot_le ‹_›).elim | contradiction
      rw [hσk]
      have hdenom : (k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ) ≠ 0 :=
        mul_ne_zero hk_ne_zero hcoeff_ne_zero
      calc
        (k N : ℂ) * (((L : ℂ) - A N) / ((k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ))) *
            (‖fourierCoeff f (k N)‖ ^ 2 : ℂ)
            = (((L : ℂ) - A N) * ((k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ))) /
                ((k N : ℂ) * (‖fourierCoeff f (k N)‖ ^ 2 : ℂ)) := by ring
        _ = (L : ℂ) - A N := mul_div_cancel_right₀ _ hdenom
    have hrest : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (n : ℂ) * σ n ε * (‖fourierCoeff f n‖ ^ 2 : ℂ) = A N := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : |n| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
      have hσn : σ n ε = 1 := by
        dsimp only [σ]
        split_ifs with h
        · rfl
        · exact (h hle).elim
      rw [hσn, mul_one]
    rw [hk_term, hrest, sub_add_cancel]

private theorem fourierCoeff_star_addCircle {f : AddCircle (2 * Real.pi) → ℂ} (k : ℤ) :
    fourierCoeff (star f) k = conj (fourierCoeff f (-k)) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Pi.star_apply, RCLike.star_def, smul_eq_mul, map_mul, neg_neg, fourier_neg]

/-- **Classification of circle-valued `L²` maps with finite Fourier support:** any a.e.
circle-valued `f ∈ L²` with finite Fourier support agrees `haarAddCircle`-almost everywhere with a
unimodular monomial `c * fourier m` (`‖c‖ = 1`). -/
theorem ae_eq_const_mul_fourier_of_finite_fourierSupport
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.MemLp f 2 haarAddCircle)
    (hcirc : IsCircleValuedAE (2 * Real.pi) f)
    (hfin : {n : ℤ | fourierCoeff f n ≠ 0}.Finite) :
    ∃ (c : ℂ) (m : ℤ), ‖c‖ = 1 ∧ f =ᵐ[haarAddCircle] fun x ↦ c * _root_.fourier m x := by
  have hcirc_ae : ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1 := isCircleValuedAE_iff.mp hcirc
  have hS_ne : {n : ℤ | fourierCoeff f n ≠ 0}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ n : ℤ, fourierCoeff f n = 0 := fun n ↦ by
      by_contra hne
      have hmem : n ∈ ({k : ℤ | fourierCoeff f k ≠ 0} : Set ℤ) := hne
      rw [hempty] at hmem
      exact hmem
    have htsum : ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = 0 := by
      simp [hzero]
    have hint := integral_norm_sq_eq_one_of_isCircleValuedAE hcirc
    have hpar : ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 =
        ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle := by
      rw [tsum_sq_fourierCoeff_eq_norm_sq hf, norm_toLp_sq_eq_integral hf]
    linarith
  let S : Finset ℤ := hfin.toFinset
  have hS_fin_ne : S.Nonempty := hfin.toFinset_nonempty.mpr hS_ne
  let m : ℤ := S.min' hS_fin_ne
  let M : ℤ := S.max' hS_fin_ne
  have hm_mem : fourierCoeff f m ≠ 0 := hfin.mem_toFinset.mp (S.min'_mem hS_fin_ne)
  have hM_mem : fourierCoeff f M ≠ 0 := hfin.mem_toFinset.mp (S.max'_mem hS_fin_ne)
  have hprod_ae : f * star f =ᵐ[haarAddCircle] (1 : AddCircle (2 * Real.pi) → ℂ) := by
    filter_upwards [hcirc_ae] with t ht
    rw [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ht]
    simp
  have hprod_coeff (k : ℤ) :
      fourierCoeff (f * star f) k = if k = 0 then 1 else 0 := by
    rw [fourierCoeff_congr_ae hprod_ae, show (1 : AddCircle (2 * Real.pi) → ℂ) = _root_.fourier 0 by
      ext x; simp, fourierCoeff_fourier, Pi.single_apply]
  have hconv := hf.hasSum_fourierCoeff_mul hf.star (M - m)
  have hsingle : ∀ k : ℤ, k ≠ M →
      fourierCoeff f k * fourierCoeff (star f) (M - m - k) = 0 := by
    intro k hkM
    by_cases hfk : fourierCoeff f k = 0
    · rw [hfk, zero_mul]
    · have hkS : k ∈ S := hfin.mem_toFinset.mpr hfk
      have hk_le_M : k ≤ M := S.le_max' k hkS
      have hk_lt_M : k < M := lt_of_le_of_ne hk_le_M hkM
      have hnot_mem : -(M - m - k) ∉ S := by
        intro hmem
        have hle : m ≤ -(M - m - k) := S.min'_le _ hmem
        omega
      have hzero_star : fourierCoeff f (-(M - m - k)) = 0 := by
        by_contra hne
        exact hnot_mem (hfin.mem_toFinset.mpr hne)
      rw [fourierCoeff_star_addCircle, hzero_star, map_zero, mul_zero]
  have hval : fourierCoeff (f * star f) (M - m) =
      fourierCoeff f M * conj (fourierCoeff f m) := by
    have hsum_single : HasSum
        (fun k ↦ fourierCoeff f k * fourierCoeff (star f) (M - m - k))
        (fourierCoeff f M * fourierCoeff (star f) (M - m - M)) :=
      hasSum_single M fun k hk ↦ hsingle k hk
    have hsum_eq := hconv.unique hsum_single
    rw [fourierCoeff_star_addCircle] at hsum_eq
    simpa [sub_sub_cancel_left] using hsum_eq
  have hM_sub_m_ne : fourierCoeff (f * star f) (M - m) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero hM_mem ((map_ne_zero (starRingEnd ℂ)).mpr hm_mem)
  have hMm : M = m := by
    by_contra hne
    have h0 : fourierCoeff (f * star f) (M - m) = 0 := by
      rw [hprod_coeff]
      split_ifs with h
      · exact (sub_ne_zero.mpr hne h).elim
      · rfl
    exact hM_sub_m_ne h0
  have hcoeff_zero_of_ne : ∀ k : ℤ, k ≠ m → fourierCoeff f k = 0 := by
    intro k hkm
    by_contra hne
    have hkS : k ∈ S := hfin.mem_toFinset.mpr hne
    have h1 : m ≤ k := S.min'_le k hkS
    have h2 : k ≤ M := S.le_max' k hkS
    omega
  have hnorm_c : ‖fourierCoeff f m‖ = 1 := by
    have htsum : ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 = ‖fourierCoeff f m‖ ^ 2 := by
      rw [tsum_eq_single m fun k hk ↦ by rw [hcoeff_zero_of_ne k hk, norm_zero, sq, mul_zero]]
    have hint := integral_norm_sq_eq_one_of_isCircleValuedAE hcirc
    have hpar : ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 =
        ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂haarAddCircle := by
      rw [tsum_sq_fourierCoeff_eq_norm_sq hf, norm_toLp_sq_eq_integral hf]
    have hsq : ‖fourierCoeff f m‖ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · linarith [norm_nonneg (fourierCoeff f m)]
  refine ⟨fourierCoeff f m, m, hnorm_c, ?_⟩
  have hg_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ fourierCoeff f m * _root_.fourier m x)
      haarAddCircle :=
    (Continuous.mul continuous_const (_root_.fourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (hf.integrable one_le_two).ae_eq_of_forall_fourierCoeff_eq hg_int fun k ↦ ?_
  rw [fourierCoeff_const_mul_fourier]
  split_ifs with hkm
  · rw [hkm]
  · exact hcoeff_zero_of_ne k hkm

/-- Every summation process recovers the VMO degree of a circle-valued `VMO` map with finite Fourier
support. -/
theorem summationQuadSum_tendsto_of_finite_fourierSupport
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : TauCeti.MemVMO f haarAddCircle)
    (hcirc : IsCircleValuedAE (2 * Real.pi) f)
    (hfin : {n : ℤ | fourierCoeff f n ≠ 0}.Finite)
    {σ : ℤ → ℝ → ℂ} (hσ : IsSummationProcess σ) :
    Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε f) (𝓝[>] 0) (𝓝 (vmoDegree f : ℂ)) := by
  have hf_L2 : MeasureTheory.MemLp f 2 haarAddCircle :=
    (hcirc.memLp_top (integrable_of_memBMO hf.memBMO).aestronglyMeasurable).mono_exponent le_top
  obtain ⟨c, m, hc, hae⟩ := ae_eq_const_mul_fourier_of_finite_fourierSupport hf_L2 hcirc hfin
  have hdeg : vmoDegree f = m := by
    rw [vmoDegree_congr_ae hae, vmoDegree_const_mul_fourier hc m]
  have hquad (ε : ℝ) : summationQuadSum σ ε f = (m : ℂ) * σ m ε := by
    rw [summationQuadSum_eq_tsum]
    have hcoeff (k : ℤ) : fourierCoeff f k = if k = m then c else 0 := by
      rw [fourierCoeff_congr_ae hae, fourierCoeff_const_mul_fourier]
    have hsingle : (fun k : ℤ ↦ (k : ℂ) * σ k ε * (‖fourierCoeff f k‖ ^ 2 : ℂ)) =
        Pi.single m ((m : ℂ) * σ m ε) := by
      ext k
      rw [hcoeff]
      split_ifs with h
      · subst h; simp [hc]
      · simp [h]
    rw [hsingle, tsum_pi_single]
  simp_rw [hquad, hdeg]
  simpa using tendsto_const_nhds.mul (hσ.tendsto m)

/-- The symmetric-truncation summation process `σ_{n,ε} = 1` for `|n| ≤ ⌊ε⁻¹⌋` and `0`
otherwise. -/
def truncationSummationProcess (n : ℤ) (ε : ℝ) : ℂ :=
  if |n| ≤ (Nat.floor ε⁻¹ : ℤ) then 1 else 0

/-- Definitional unfolding of `truncationSummationProcess`. -/
theorem truncationSummationProcess_def (n : ℤ) (ε : ℝ) :
    truncationSummationProcess n ε = if |n| ≤ (Nat.floor ε⁻¹ : ℤ) then 1 else 0 := by rfl

/-- The symmetric-truncation process satisfies Brezis's axioms (`\eqref{eq:summation-1}`--
`\eqref{eq:summation-2}`). -/
theorem isSummationProcess_truncationSummationProcess :
    IsSummationProcess truncationSummationProcess := by
  refine ⟨fun ε _ _ ↦ ?_, fun n ↦ ?_⟩
  · refine ⟨(Nat.floor ε⁻¹ : ℝ), fun n ↦ ?_⟩
    rw [truncationSummationProcess_def]
    split_ifs with h
    · rw [mul_one, Complex.norm_intCast]
      exact_mod_cast h
    · rw [mul_zero, norm_zero]
      exact Nat.cast_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    have hpos : (0 : ℝ) < (n.natAbs : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hpos)] with ε hε
    have hle : (n.natAbs : ℝ) ≤ ε⁻¹ := by
      have hlt : (n.natAbs : ℝ) + 1 < ε⁻¹ := (lt_inv_comm₀ hε.1 hpos).mp hε.2
      linarith
    have hfloor : |n| ≤ (Nat.floor ε⁻¹ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_floor hle
    rw [truncationSummationProcess_def]
    split_ifs
    rfl

/-- **Open Problem 5.7 (positive answer for `VMO` circle maps):** for every `f ∈ VMO(S¹; S¹)`,
there exists a summation process `σ` (depending on `f`) such that `Q_ε^σ(f) → deg f` as
`ε → 0⁺`. -/
theorem exists_isSummationProcess_tendsto_vmoDegree
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : TauCeti.MemVMO f haarAddCircle)
    (hcirc : IsCircleValuedAE (2 * Real.pi) f) :
    ∃ σ : ℤ → ℝ → ℂ, IsSummationProcess σ ∧
      Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε f) (𝓝[>] 0) (𝓝 (vmoDegree f : ℂ)) := by
  by_cases hfin : {n : ℤ | fourierCoeff f n ≠ 0}.Finite
  · exact ⟨truncationSummationProcess, isSummationProcess_truncationSummationProcess,
      summationQuadSum_tendsto_of_finite_fourierSupport hf hcirc hfin
        isSummationProcess_truncationSummationProcess⟩
  · obtain ⟨σ, hσ, hval⟩ :=
      exists_isSummationProcess_summationQuadSum_eq hfin (vmoDegree f : ℝ)
    refine ⟨σ, hσ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    simpa [Complex.ofReal_intCast] using (hval ε hε.1 hε.2).symm

/-- **Open Problem 5.7 (positive answer for continuous circle maps):** for every
`f : C(AddCircle (2 * π), Circle)`, there exists a summation process `σ` (depending on `f`) such
that `Q_ε^σ(f) → circleMapDegree f` as `ε → 0⁺`. -/
theorem exists_isSummationProcess_tendsto_circleMapDegree
    (f : C(AddCircle (2 * Real.pi), Circle)) :
    ∃ σ : ℤ → ℝ → ℂ, IsSummationProcess σ ∧
      Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε (fun x ↦ (f x : ℂ)))
        (𝓝[>] 0) (𝓝 (circleMapDegree f : ℂ)) := by
  have hvmo : TauCeti.MemVMO (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) haarAddCircle :=
    memVMO_of_continuous (continuous_subtype_val.comp f.continuous)
  have hcirc : IsCircleValuedAE (2 * Real.pi) (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) :=
    isCircleValuedAE_continuousMap f
  simpa only [vmoDegree_eq_circleMapDegree_of_continuous f] using
    exists_isSummationProcess_tendsto_vmoDegree hvmo hcirc

/-- **Open Problem 5.8 (negative answer for `VMO` circle maps):** there is no `f ∈ VMO(S¹; S¹)`
for which every summation process fails to converge to `deg f`. -/
theorem not_exists_forall_isSummationProcess_not_tendsto_vmoDegree :
    ¬ ∃ f : AddCircle (2 * Real.pi) → ℂ,
      TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE (2 * Real.pi) f ∧
      ∀ σ : ℤ → ℝ → ℂ, IsSummationProcess σ →
        ¬ Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε f) (𝓝[>] 0) (𝓝 (vmoDegree f : ℂ)) := by
  rintro ⟨f, hf, hcirc, hfail⟩
  obtain ⟨σ, hσ, hlim⟩ := exists_isSummationProcess_tendsto_vmoDegree hf hcirc
  exact hfail σ hσ hlim

/-- **Open Problem 5.8 (negative answer for continuous circle maps):** there is no
`f : C(AddCircle (2 * π), Circle)` for which every summation process fails to converge to
`circleMapDegree f`. -/
theorem not_exists_forall_isSummationProcess_not_tendsto_circleMapDegree :
    ¬ ∃ f : C(AddCircle (2 * Real.pi), Circle),
      ∀ σ : ℤ → ℝ → ℂ, IsSummationProcess σ →
        ¬ Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε (fun x ↦ (f x : ℂ)))
          (𝓝[>] 0) (𝓝 (circleMapDegree f : ℂ)) := by
  rintro ⟨f, hfail⟩
  obtain ⟨σ, hσ, hlim⟩ := exists_isSummationProcess_tendsto_circleMapDegree f
  exact hfail σ hσ hlim

end SummationProcesses

end Papers.arxiv_2607_23598

end

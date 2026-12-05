module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.RadialModeMoments

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Berezin Kernel Moments, Small-`z` Limit, and Identity `\eqref{kfin}`

This module formalizes the Berezin kernel moments $V_{\alpha,\beta}(k)$, Gamma-function binomial
ratios $P_{m,k,N}$, weighted moments $U_{\alpha,\beta}(k)$, continuous radial-mode decomposition
of the iterated commutator on $F_{N,\delta}$, the small-`z` limit formula, and the necessary
moment identities `\eqref{kfin}` and `\eqref{eq2}` from Section 6 (lines 1066–1124) of Alexander
Borichev, Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators*
(`arXiv:2610.33937`).

## Main declarations

- `Papers.«arxiv-2610.33937».berezinKernelMoment` ($V_{\alpha,\beta}(k)$)
- `Papers.«arxiv-2610.33937».gammaRatioBinom` ($P_{m,k,N}$)
- `Papers.«arxiv-2610.33937».weightedBerezinKernelMoment` ($U_{\alpha,\beta}(k)$)
- `Papers.«arxiv-2610.33937».exists_continuous_radial_berezinIteratedDiff`
- `Papers.«arxiv-2610.33937».tendsto_berezinTransform_comp_radialPowerTestFun_div`
- `Papers.«arxiv-2610.33937».berezinIteratedDiff_radialPowerTestFun_eq_zero_imp`
- `Papers.«arxiv-2610.33937».berezinIteratedDiff_radialPowerTestFun_zero_zero_imp`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 6 (lines 1066–1124): `berezinKernelMoment`, `gammaRatioBinom`,
  `weightedBerezinKernelMoment`, `tendsto_berezinTransform_comp_radialPowerTestFun_div`,
  `berezinIteratedDiff_radialPowerTestFun_eq_zero_imp` (`\eqref{kfin}`), and
  `berezinIteratedDiff_radialPowerTestFun_zero_zero_imp` (`\eqref{eq2}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal Real ComplexConjugate
open Filter Function MeasureTheory Set

/-! ### 1. Kernel Moments and Binomial Gamma Ratios -/

private lemma gamma_le_one_add_gamma {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ 1 + Real.Gamma y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  rw [Real.Gamma_eq_integral hx_pos, Real.Gamma_eq_integral hy_pos]
  have hint_x := Real.GammaIntegral_convergent hx_pos
  have hint_y := Real.GammaIntegral_convergent hy_pos
  have hsplit_x : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) +
        ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_x.mono_set Ioc_subset_Ioi_self) (hint_x.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have h1 : (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) ≤ 1 := by
    have hconst : (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
      simp [Real.volume_real_Ioc_of_le zero_le_one]
    calc (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1))
        ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_x.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := by simp)) measurableSet_Ioc fun t ht ↦ ?_
          have ht1 : t ^ (x - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
          have ht2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          nlinarith [Real.rpow_nonneg ht.1.le (x - 1), Real.exp_pos (-t)]
      _ = 1 := hconst
  have h2 : (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) := by
    refine (setIntegral_mono_on (hint_x.mono_set (Ioi_subset_Ioi zero_le_one))
      (hint_y.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun t ht ↦ ?_).trans
      (setIntegral_mono_set hint_y
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_pos (-t)).le (Real.rpow_nonneg ht.le _))
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one)))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.out.le (by linarith)) (Real.exp_pos (-t)).le
  linarith

private lemma gamma_add_nat_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    Real.Gamma (x + n) ≤ (x + n) ^ n * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx1 : x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 := by push_cast; ring
    rw [hx1, Real.Gamma_add_one (by positivity)]
    have hG_x : 0 ≤ Real.Gamma x := (Real.Gamma_pos_of_pos (by positivity)).le
    have hpow : (x + n) ^ n ≤ (x + n + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    calc (x + n) * Real.Gamma (x + n)
        ≤ (x + n + 1) * ((x + n) ^ n * Real.Gamma x) :=
          mul_le_mul (by linarith) ih (by positivity) (by positivity)
      _ ≤ (x + n + 1) * ((x + n + 1) ^ n * Real.Gamma x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hG_x) (by positivity)
      _ = (x + n + 1) ^ (n + 1) * Real.Gamma x := by ring

private lemma integrable_berezinKernelMoment_integrand {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (k : ℕ) :
    Integrable (fun z : ℂ ↦
      ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) / (fockEntireSeries m α (‖z‖ ^ 2)).re) volume := by
  have hcont : Continuous (fun z : ℂ ↦
      ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) / (fockEntireSeries m α (‖z‖ ^ 2)).re) := by
    have hH : Continuous (fun z : ℂ ↦ (fockEntireSeries m α (‖z‖ ^ 2)).re) := by
      have heq : (fun z : ℂ ↦ fockEntireSeries m α (‖z‖ ^ 2)) =
          fun z : ℂ ↦ fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ) := by ext z; push_cast; rfl
      have hc := (differentiable_fockEntireSeries hm hα).continuous.comp
        (Complex.continuous_ofReal.comp ((continuous_norm : Continuous fun z : ℂ ↦ ‖z‖).pow 2))
      exact Complex.continuous_re.comp (heq ▸ hc)
    have hrpow : Continuous (fun z : ℂ ↦ ‖z‖ ^ m) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
    refine ((continuous_norm.pow (2 * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul hrpow))).div hH fun z ↦ ?_
    have hpos := fockEntireSeries_re_pos_of_nonneg hm hα (sq_nonneg ‖z‖)
    rw [← Complex.ofReal_pow]; exact hpos.ne'
  refine ((integrable_norm_pow_mul_exp_neg_rpow hm hβ (2 * k)).const_mul
    (Real.Gamma (2 / m))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 < (fockEntireSeries m α (‖z‖ ^ 2)).re := by
    rw [← Complex.ofReal_pow]; exact fockEntireSeries_re_pos_of_nonneg hm hα (sq_nonneg ‖z‖)
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hpos.le)]
  exact div_fockEntireSeries_re_le hm hα z (by positivity)

public section

/-- Berezin kernel moment
$V_{\alpha,\beta}(k) = \frac{1}{\Gamma((2k+2)/m)}
\int_{\mathbb{C}}\frac{|z|^{2k}\mathrm{e}^{-\beta|z|^m}}{H_\alpha(|z|^2)}\,dA(z)$. -/
def berezinKernelMoment (m α β : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma ((2 * (k : ℝ) + 2) / m))⁻¹ *
    ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) / (fockEntireSeries m α (‖z‖ ^ 2)).re

/-- Definitional unfolding of `berezinKernelMoment`. -/
theorem berezinKernelMoment_def (m α β : ℝ) (k : ℕ) :
    berezinKernelMoment m α β k =
      (Real.Gamma ((2 * (k : ℝ) + 2) / m))⁻¹ *
        ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) /
          (fockEntireSeries m α (‖z‖ ^ 2)).re := by
  rw [berezinKernelMoment]

/-- Strict positivity of `berezinKernelMoment m α β k` for `m > 0`, `α > 0`, and `β > 0`. -/
theorem berezinKernelMoment_pos {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    0 < berezinKernelMoment m α β k := by
  rw [berezinKernelMoment_def]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))) ?_
  have hH_pos : ∀ z : ℂ, 0 < (fockEntireSeries m α (‖z‖ ^ 2)).re := fun z ↦ by
    rw [← Complex.ofReal_pow]; exact fockEntireSeries_re_pos_of_nonneg hm hα (sq_nonneg ‖z‖)
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z ↦ div_nonneg (by positivity) (hH_pos z).le)
    (integrable_berezinKernelMoment_integrand hm hα hβ k)).mpr ?_
  have hsub : ({(0 : ℂ)} : Set ℂ)ᶜ ⊆ Function.support
      (fun z : ℂ ↦ ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) /
        (fockEntireSeries m α (‖z‖ ^ 2)).re) := fun z hz ↦ by
    rw [mem_compl_iff, mem_singleton_iff] at hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact Function.mem_support.mpr (div_pos (by positivity) (hH_pos z)).ne'
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have huniv : volume (univ : Set ℂ) = 0 := by
    rw [← union_compl_self ({(0 : ℂ)} : Set ℂ)]
    exact measure_union_null (by simp) (measure_mono_null hsub h0)
  exact absurd huniv (by simp)

/-- Geometric upper bound on `berezinKernelMoment m α β k`. -/
theorem berezinKernelMoment_le_geom {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (k : ℕ) :
    berezinKernelMoment m α β k ≤
      (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) * (β ^ (-(2 / m))) ^ k := by
  rw [berezinKernelMoment_def]
  have hGk_pos : 0 < Real.Gamma ((2 * (k : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have hint_le : (∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) /
        (fockEntireSeries m α (‖z‖ ^ 2)).re) ≤
      ∫ z : ℂ, Real.Gamma (2 / m) * (‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m)) :=
    integral_mono (integrable_berezinKernelMoment_integrand hm hα hβ k)
      ((integrable_norm_pow_mul_exp_neg_rpow hm hβ (2 * k)).const_mul _) fun z ↦
      div_fockEntireSeries_re_le hm hα z (by positivity)
  have heq : (fun z : ℂ ↦ ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m)) =
      fun z : ℂ ↦ ‖z‖ ^ (2 * (k : ℝ)) * Real.exp (-β * ‖z‖ ^ m) := by
    ext z; rw [← Real.rpow_natCast ‖z‖ (2 * k), Nat.cast_mul, Nat.cast_ofNat]
  rw [integral_const_mul, heq,
    integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (k : ℝ)) hβ] at hint_le
  have hβ_split : β ^ (-(2 * (k : ℝ) + 2) / m) = β ^ (-2 / m) * (β ^ (-(2 / m))) ^ k := by
    rw [← Real.rpow_natCast (β ^ (-(2 / m))) k, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]
    congr 1; ring
  calc (Real.Gamma ((2 * (k : ℝ) + 2) / m))⁻¹ *
          ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-β * ‖z‖ ^ m) /
            (fockEntireSeries m α (‖z‖ ^ 2)).re
      ≤ (Real.Gamma ((2 * (k : ℝ) + 2) / m))⁻¹ *
          (Real.Gamma (2 / m) *
            (2 * Real.pi / m * β ^ (-(2 * (k : ℝ) + 2) / m) *
              Real.Gamma ((2 * (k : ℝ) + 2) / m))) := by gcongr
    _ = (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) * (β ^ (-(2 / m))) ^ k := by
        rw [hβ_split]; field_simp [hGk_pos.ne']

/-- Gamma-function binomial ratio
$P_{m,k,N} = \frac{\Gamma((2k+2N+2)/m)}{\Gamma((2N+2)/m)\Gamma((2k+2)/m)}$. -/
def gammaRatioBinom (m : ℝ) (k N : ℕ) : ℝ :=
  Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
    (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma ((2 * (k : ℝ) + 2) / m))

/-- Definitional unfolding of `gammaRatioBinom`. -/
theorem gammaRatioBinom_def (m : ℝ) (k N : ℕ) :
    gammaRatioBinom m k N =
      Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
        (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma ((2 * (k : ℝ) + 2) / m)) := by
  rw [gammaRatioBinom]

/-- Strict positivity of `gammaRatioBinom m k N` for `m > 0`. -/
theorem gammaRatioBinom_pos {m : ℝ} (hm : 0 < m) (k N : ℕ) : 0 < gammaRatioBinom m k N := by
  rw [gammaRatioBinom_def]
  have h1 : 0 < Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((2 * (N : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma ((2 * (k : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Identity $P_{m,0,N} = \Gamma(2/m)^{-1}$ for `m > 0`. -/
@[simp] theorem gammaRatioBinom_zero_left {m : ℝ} (hm : 0 < m) (N : ℕ) :
    gammaRatioBinom m 0 N = (Real.Gamma (2 / m))⁻¹ := by
  rw [gammaRatioBinom_def]; norm_num
  have h1 : 0 < Real.Gamma ((2 * (N : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  field_simp [h1.ne', h2.ne']

/-- Identity $P_{m,k,0} = \Gamma(2/m)^{-1}$ for `m > 0`. -/
@[simp] theorem gammaRatioBinom_zero_right {m : ℝ} (hm : 0 < m) (k : ℕ) :
    gammaRatioBinom m k 0 = (Real.Gamma (2 / m))⁻¹ := by
  rw [gammaRatioBinom_def]; norm_num
  have h1 : 0 < Real.Gamma ((2 * (k : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  field_simp [h1.ne', h2.ne']

/-- Polynomial growth bound on `gammaRatioBinom m k N` as a function of `k`. -/
theorem gammaRatioBinom_le_pow {m : ℝ} (hm : 0 < m) (N : ℕ) :
    ∃ C > 0, ∀ k : ℕ,
      gammaRatioBinom m k N ≤ C * ((k : ℝ) + 1) ^ (Nat.ceil (2 * (N : ℝ) / m) + 2) := by
  let M : ℕ := Nat.ceil (2 * (N : ℝ) / m) + 2
  let K₀ : ℕ := Nat.ceil m
  have hGN : 0 < Real.Gamma ((2 * (N : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  let C₁ : ℝ := 2 * (2 / m + 2 + (M : ℝ)) ^ M / Real.Gamma ((2 * (N : ℝ) + 2) / m)
  let C : ℝ := C₁ + ∑ j ∈ Finset.range K₀, gammaRatioBinom m j N
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, gammaRatioBinom m j N :=
    Finset.sum_nonneg fun j _ ↦ (gammaRatioBinom_pos hm j N).le
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  by_cases hk : k < K₀
  · have hmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk
    have hle1 : gammaRatioBinom m k N ≤ C :=
      (Finset.single_le_sum (fun j _ ↦ (gammaRatioBinom_pos hm j N).le) hmem).trans
        (le_add_of_nonneg_left (by positivity))
    have hpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ M :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc gammaRatioBinom m k N ≤ C := hle1
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * ((k : ℝ) + 1) ^ M := by gcongr
  · push Not at hk
    have hk_m : m ≤ (k : ℝ) := (Nat.le_ceil m).trans (by exact_mod_cast hk)
    set x : ℝ := (2 * (k : ℝ) + 2) / m
    have hx2 : 2 ≤ x := by dsimp only [x]; rw [le_div_iff₀ hm]; linarith
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by positivity)
    have h3 : Real.Gamma 3 ≤ 1 + Real.Gamma (x + 1) :=
      gamma_le_one_add_gamma (by norm_num) (by linarith)
    have hG3 : Real.Gamma 3 = 2 := by
      have : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial]; norm_num
    rw [Real.Gamma_add_one (by positivity), hG3] at h3
    have h1_le_xM : 1 ≤ (x + M) ^ M * Real.Gamma x := by
      have hx_le : x ≤ (x + M) ^ M :=
        (le_add_of_nonneg_right (Nat.cast_nonneg M)).trans (le_self_pow₀ (by linarith) (by omega))
      nlinarith
    have harg_le : (2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m ≤ x + M := by
      have hN_le : 2 * (N : ℝ) / m ≤ (M : ℝ) := by
        dsimp only [M]; push_cast
        linarith [Nat.le_ceil (2 * (N : ℝ) / m)]
      calc (2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m
          = x + 2 * (N : ℝ) / m := by dsimp only [x]; ring
        _ ≤ x + M := by linarith
    have hG_top : Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) ≤
        2 * (x + M) ^ M * Real.Gamma x := by
      have h1 := gamma_le_one_add_gamma (by rw [le_div_iff₀ hm]; linarith) harg_le
      have h2 := gamma_add_nat_le (by linarith : 1 ≤ x) M
      linarith
    have hxM_le : x + M ≤ (2 / m + 2 + (M : ℝ)) * ((k : ℝ) + 1) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm_inv : 2 / m * ((k : ℝ) + 1) = x := by dsimp only [x]; ring
      nlinarith [div_pos two_pos hm]
    rw [gammaRatioBinom_def]
    calc Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
            (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma x)
        ≤ (2 * (x + M) ^ M * Real.Gamma x) /
            (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma x) := by gcongr
      _ = 2 * (x + M) ^ M / Real.Gamma ((2 * (N : ℝ) + 2) / m) := by field_simp [hGN.ne', hGx.ne']
      _ ≤ 2 * ((2 / m + 2 + (M : ℝ)) * ((k : ℝ) + 1)) ^ M /
            Real.Gamma ((2 * (N : ℝ) + 2) / m) := by gcongr
      _ = C₁ * ((k : ℝ) + 1) ^ M := by dsimp only [C₁]; rw [mul_pow]; ring
      _ ≤ C * ((k : ℝ) + 1) ^ M := by gcongr; exact le_add_of_nonneg_right hsum_nn

/-- Summability of `gammaRatioBinom m k N * q ^ k` for `0 ≤ q < 1`. -/
theorem summable_gammaRatioBinom_mul_geom {m q : ℝ} (hm : 0 < m) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    Summable fun k : ℕ ↦ gammaRatioBinom m k N * q ^ k := by
  obtain ⟨C, _, hC⟩ := gammaRatioBinom_le_pow hm N
  let M : ℕ := Nat.ceil (2 * (N : ℝ) / m) + 2
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (gammaRatioBinom_pos hm k N).le (pow_nonneg hq0 k))
    (fun k ↦ mul_le_mul_of_nonneg_right (hC k) (pow_nonneg hq0 k)) ?_
  by_cases hq_zero : q = 0
  · subst hq_zero
    refine (summable_nat_add_iff 1).mp ?_
    simp [summable_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have hs := summable_pow_mul_geometric_of_norm_lt_one M
      (by rw [Real.norm_of_nonneg hq0]; exact hq1)
    rw [← summable_nat_add_iff 1] at hs
    refine (hs.mul_left (C / q)).congr fun k ↦ ?_
    dsimp only [M]; push_cast; rw [pow_succ q k]; field_simp [hq_pos.ne']

/-- Weighted Berezin kernel moment $U_{\alpha,\beta}(k) = \alpha^{4k/m} V_{\alpha,\beta}(k)$. -/
def weightedBerezinKernelMoment (m α β : ℝ) (k : ℕ) : ℝ :=
  α ^ (4 * (k : ℝ) / m) * berezinKernelMoment m α β k

/-- Definitional unfolding of `weightedBerezinKernelMoment`. -/
theorem weightedBerezinKernelMoment_def (m α β : ℝ) (k : ℕ) :
    weightedBerezinKernelMoment m α β k =
      α ^ (4 * (k : ℝ) / m) * berezinKernelMoment m α β k := by
  rw [weightedBerezinKernelMoment]

/-- Strict positivity of `weightedBerezinKernelMoment m α β k` for `m > 0`, `α > 0`, `β > 0`. -/
theorem weightedBerezinKernelMoment_pos {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (k : ℕ) : 0 < weightedBerezinKernelMoment m α β k := by
  rw [weightedBerezinKernelMoment_def]
  exact mul_pos (Real.rpow_pos_of_pos hα _) (berezinKernelMoment_pos hm hα hβ k)

/-- Geometric upper bound on `weightedBerezinKernelMoment m α β k`. -/
theorem weightedBerezinKernelMoment_le_geom {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (k : ℕ) :
    weightedBerezinKernelMoment m α β k ≤
      (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) * ((α ^ 2 / β) ^ (2 / m)) ^ k := by
  rw [weightedBerezinKernelMoment_def]
  have h1 := berezinKernelMoment_le_geom hm hα hβ k
  have hpow : α ^ (4 * (k : ℝ) / m) * (β ^ (-(2 / m))) ^ k = ((α ^ 2 / β) ^ (2 / m)) ^ k := by
    rw [← Real.rpow_natCast (β ^ (-(2 / m))) k, ← Real.rpow_mul hβ.le,
      ← Real.rpow_natCast ((α ^ 2 / β) ^ (2 / m)) k, ← Real.rpow_mul (by positivity),
      Real.div_rpow (sq_nonneg α) hβ.le, ← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le,
      div_eq_mul_inv, neg_mul, Real.rpow_neg hβ.le]
    congr 1; congr 1; ring
  calc α ^ (4 * (k : ℝ) / m) * berezinKernelMoment m α β k
      ≤ α ^ (4 * (k : ℝ) / m) *
          ((2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) * (β ^ (-(2 / m))) ^ k) := by
        gcongr
    _ = (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) *
          ((α ^ 2 / β) ^ (2 / m)) ^ k := by rw [← hpow]; ring

end

/-! ### 2. Radial-Mode Decomposition and Small-`z` Moment Series -/

private def radialTransformCoeff (m β δ : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  (fockEntireSeries m β ((r ^ 2 : ℝ) : ℂ))⁻¹ *
    ∑' k : ℕ,
      (((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
        (((r ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m β k : ℂ))

private lemma berezinTransform_radialPowerTestFun_eq_mul_coeff {m β δ : ℝ} (hm : 0 < m)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (N : ℕ) (w : ℂ) :
    berezinTransform m β (radialPowerTestFun m δ N) w =
      w ^ N * radialTransformCoeff m β δ N ‖w‖ := by
  simp only [berezinTransform_radialPowerTestFun hm hβ hδ N w, radialTransformCoeff,
    div_eq_mul_inv, mul_assoc, Complex.ofReal_pow]

private lemma norm_radialTransformCoeff_le_one {m β δ : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hδ : 0 ≤ δ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖radialTransformCoeff m β δ N r‖ ≤ 1 := by
  dsimp only [radialTransformCoeff]
  have hH_pos := fockEntireSeries_re_pos_of_nonneg hm hβ (sq_nonneg r)
  have hs_H := summable_rpow_div_stieltjesMoment hm hβ (sq_nonneg r)
  have hterm_le : ∀ k : ℕ,
      ‖(((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
        (((r ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m β k : ℂ))‖ ≤
      (r ^ 2) ^ k / stieltjesMoment m β k := fun k ↦ by
    have hpow_le : (β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (by rw [div_le_one (by positivity)]; linarith) (by positivity)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (pow_nonneg hr _),
      Real.norm_of_nonneg (stieltjesMoment_pos hm hβ k).le, pow_mul]
    have hsm_nn : 0 ≤ (r ^ 2) ^ k / stieltjesMoment m β k :=
      div_nonneg (pow_nonneg (sq_nonneg r) _) (stieltjesMoment_pos hm hβ k).le
    calc _ ≤ 1 * ((r ^ 2) ^ k / stieltjesMoment m β k) := by gcongr
      _ = _ := one_mul _
  have hs_num : Summable fun k : ℕ ↦
      ‖(((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
        (((r ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m β k : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hs_H
  rw [norm_mul, norm_inv, ← ofReal_fockEntireSeries_re m β (r ^ 2), Complex.norm_real,
    Real.norm_of_nonneg hH_pos.le]
  calc ((fockEntireSeries m β ((r ^ 2 : ℝ) : ℂ)).re)⁻¹ * ‖∑' k : ℕ, _‖
      ≤ ((fockEntireSeries m β ((r ^ 2 : ℝ) : ℂ)).re)⁻¹ *
          ∑' k : ℕ, (r ^ 2) ^ k / stieltjesMoment m β k := by
        gcongr; exact (norm_tsum_le_tsum_norm hs_num).trans (hs_num.tsum_le_tsum hterm_le hs_H)
    _ = 1 := by
        rw [← Complex.ofReal_re (∑' k : ℕ, (r ^ 2) ^ k / stieltjesMoment m β k),
          ← fockEntireSeries_ofReal_eq_tsum, inv_mul_cancel₀ hH_pos.ne']

private lemma continuous_tsum_rpow_div_stieltjesMoment {m α C : ℝ} (hm : 0 < m) (hα : 0 < α)
    {a : ℕ → ℂ} (ha : ∀ k : ℕ, ‖a k‖ ≤ C / stieltjesMoment m α k) :
    Continuous (fun r : ℝ ↦ ∑' k : ℕ, ((r ^ (2 * k) : ℝ) : ℂ) * a k) := by
  refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
  let R : ℝ := |r₀| + 1
  have hu : ∀ k : ℕ, ∀ r ∈ Metric.ball r₀ 1,
      ‖((r ^ (2 * k) : ℝ) : ℂ) * a k‖ ≤ C * ((R ^ 2) ^ k / stieltjesMoment m α k) := fun k r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_le : |r| ≤ R := by
      have : |r| ≤ |r - r₀| + |r₀| := by simpa using abs_add_le (r - r₀) r₀
      linarith
    have hsq : r ^ 2 ≤ R ^ 2 := by rw [← sq_abs r]; gcongr
    rw [norm_mul, Complex.norm_real, pow_mul, Real.norm_of_nonneg (pow_nonneg (sq_nonneg r) _)]
    calc (r ^ 2) ^ k * ‖a k‖ ≤ (R ^ 2) ^ k * (C / stieltjesMoment m α k) := by gcongr; exact ha k
      _ = C * ((R ^ 2) ^ k / stieltjesMoment m α k) := by ring
  exact (continuousOn_tsum (fun k ↦ by fun_prop)
    ((summable_rpow_div_stieltjesMoment hm hα (sq_nonneg R)).mul_left C) hu).continuousAt
    (Metric.ball_mem_nhds r₀ zero_lt_one)

private lemma continuous_inv_fockEntireSeries_sq {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    Continuous (fun r : ℝ ↦ (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ))⁻¹) := by
  have hH_cont : Continuous (fun r : ℝ ↦ fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)) :=
    (differentiable_fockEntireSeries hm hα).continuous.comp
      (Complex.continuous_ofReal.comp (continuous_pow 2))
  refine hH_cont.inv₀ fun r h0 ↦ ?_
  have hpos := fockEntireSeries_re_pos_of_nonneg hm hα (sq_nonneg r)
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma continuous_radialTransformCoeff {m β δ : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hδ : 0 ≤ δ) (N : ℕ) :
    Continuous (radialTransformCoeff m β δ N) := by
  have heq : radialTransformCoeff m β δ N = fun r : ℝ ↦
      (fockEntireSeries m β ((r ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑' k : ℕ, ((r ^ (2 * k) : ℝ) : ℂ) *
          ((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) /
            (stieltjesMoment m β k : ℂ)) := by
    ext r; dsimp only [radialTransformCoeff]; congr 1; exact tsum_congr fun k ↦ by ring
  rw [heq]
  refine (continuous_inv_fockEntireSeries_sq hm hβ).mul
    (continuous_tsum_rpow_div_stieltjesMoment (C := 1) hm hβ fun k ↦ ?_)
  have hpow_le : (β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) (by positivity)
  have hsm := stieltjesMoment_pos hm hβ k
  rw [norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg hsm.le]
  gcongr

private def iteratedRadialCoeff (m α β δ : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) / fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)) *
    ∑' k : ℕ,
      (((r ^ (2 * k) : ℝ) : ℂ) /
        ((stieltjesMoment m α k : ℂ) * (stieltjesMoment m α (k + N) : ℂ))) *
        ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
          radialTransformCoeff m β δ N ‖w‖ * Real.exp (-α * ‖w‖ ^ m)

private lemma berezinTransform_comp_radialPowerTestFun_eq_mul_coeff {m α β δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) (N : ℕ) (z : ℂ) :
    berezinTransform m α (berezinTransform m β (radialPowerTestFun m δ N)) z =
      z ^ N * iteratedRadialCoeff m α β δ N ‖z‖ := by
  have heq : berezinTransform m β (radialPowerTestFun m δ N) =
      fun w : ℂ ↦ w ^ N * radialTransformCoeff m β δ N ‖w‖ :=
    funext (berezinTransform_radialPowerTestFun_eq_mul_coeff hm hβ hδ N)
  rw [heq, berezinTransform_radialMode hm hα N
    ((continuous_radialTransformCoeff hm hβ hδ N).comp continuous_norm).aestronglyMeasurable
    ⟨1, 0, zero_le_one, hα, fun r hr ↦ by
      simpa using norm_radialTransformCoeff_le_one hm hβ hδ N hr⟩ z]
  simp only [iteratedRadialCoeff, Complex.ofReal_pow]; ring

private lemma norm_integral_radialTransformCoeff_le {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (k N : ℕ) :
    ‖∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
        radialTransformCoeff m β δ N ‖w‖ * Real.exp (-α * ‖w‖ ^ m)‖ ≤
      (2 * Real.pi / m * α ^ (-2 / m)) * stieltjesMoment m α (k + N) := by
  have hdom := integrable_norm_pow_mul_exp_neg_rpow hm hα (2 * k + 2 * N)
  refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := norm_radialTransformCoeff_le_one hm hβ hδ N (norm_nonneg w)
    have h2 : 0 ≤ ‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m) := by positivity
    calc _ ≤ ‖w‖ ^ (2 * k + 2 * N) * 1 * Real.exp (-α * ‖w‖ ^ m) := by gcongr
      _ = _ := by ring
  · have heq : (fun w : ℂ ↦ ‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m)) =
        fun w : ℂ ↦ ‖w‖ ^ (2 * ((k + N : ℕ) : ℝ)) * Real.exp (-α * ‖w‖ ^ m) := by
      ext w; rw [← Real.rpow_natCast ‖w‖ (2 * k + 2 * N)]; congr 2; push_cast; ring
    rw [heq, integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (k + N : ℕ)) hα,
      stieltjesMoment_def,
      show α ^ (-(2 * ((k + N : ℕ) : ℝ) + 2) / m) =
        α ^ (-2 / m) * α ^ (-(2 * ((k + N : ℕ) : ℝ) / m)) by
          rw [← Real.rpow_add hα]; congr 1; ring]
    ring

private lemma continuous_iteratedRadialCoeff {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (N : ℕ) :
    Continuous (iteratedRadialCoeff m α β δ N) := by
  let C₀ : ℝ := 2 * Real.pi / m * α ^ (-2 / m)
  have heq : iteratedRadialCoeff m α β δ N = fun r : ℝ ↦
      ((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) *
        (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑' k : ℕ, ((r ^ (2 * k) : ℝ) : ℂ) *
          (((∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
            radialTransformCoeff m β δ N ‖w‖ * Real.exp (-α * ‖w‖ ^ m))) /
            ((stieltjesMoment m α k : ℂ) * (stieltjesMoment m α (k + N) : ℂ))) := by
    ext r; dsimp only [iteratedRadialCoeff]; rw [div_eq_mul_inv (_ * _), mul_assoc]; congr 2
    ext k; ring
  rw [heq]
  refine (continuous_const.mul (continuous_inv_fockEntireSeries_sq hm hα)).mul
    (continuous_tsum_rpow_div_stieltjesMoment (C := C₀) hm hα fun k ↦ ?_)
  have hsm1 := stieltjesMoment_pos hm hα k
  have hsm2 := stieltjesMoment_pos hm hα (k + N)
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hsm1.le, Real.norm_of_nonneg hsm2.le]
  calc ‖∫ w : ℂ, _‖ / (stieltjesMoment m α k * stieltjesMoment m α (k + N))
      ≤ (C₀ * stieltjesMoment m α (k + N)) /
          (stieltjesMoment m α k * stieltjesMoment m α (k + N)) := by
        gcongr; exact norm_integral_radialTransformCoeff_le hm hα hβ hδ k N
    _ = C₀ / stieltjesMoment m α k := by field_simp [hsm1.ne', hsm2.ne']

private lemma iteratedRadialCoeff_zero {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hδ_gt : β ^ 2 < α * (β + δ)) (N : ℕ) :
    iteratedRadialCoeff m α β δ N 0 =
      ((m * (α / β) ^ ((2 * (N : ℝ) + 2) / m) /
          (2 * Real.pi * Real.Gamma ((2 * (N : ℝ) + 2) / m)) : ℝ) : ℂ) *
        ∑' k : ℕ,
          (((β ^ 2 / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
              Real.Gamma ((2 * (k : ℝ) + 2) / m) : ℝ) : ℂ) *
            ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
              (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m) := by
  dsimp only [iteratedRadialCoeff]
  rw [tsum_eq_single 0]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
      mul_zero, pow_zero, Complex.ofReal_one, zero_add]
    rw [fockEntireSeries_zero m α, stieltjesMoment_zero m α]
    let G : ℕ → ℂ → ℂ := fun k w ↦
      ((‖w‖ ^ (2 * N) : ℝ) : ℂ) * (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m) *
        ((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
          (((‖w‖ ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m β k : ℂ)))
    have hint_eq : (∫ w : ℂ, ((‖w‖ ^ (2 * N) : ℝ) : ℂ) *
          radialTransformCoeff m β δ N ‖w‖ * Real.exp (-α * ‖w‖ ^ m)) =
        ∫ w : ℂ, ∑' k : ℕ, G k w := by
      congr 1; ext w; dsimp only [radialTransformCoeff, G]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by simp only [Complex.ofReal_pow]; ring
    have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) volume := fun k ↦ by
      have hH_cont : Continuous (fun w : ℂ ↦ fockEntireSeries m β (‖w‖ ^ 2)) := by
        have heq : (fun w : ℂ ↦ fockEntireSeries m β (‖w‖ ^ 2)) =
            fun w : ℂ ↦ fockEntireSeries m β ((‖w‖ ^ 2 : ℝ) : ℂ) := by ext w; push_cast; rfl
        rw [heq]
        exact (differentiable_fockEntireSeries hm hβ).continuous.comp
          (Complex.continuous_ofReal.comp ((continuous_norm : Continuous fun w : ℂ ↦ ‖w‖).pow 2))
      have hH_ne : ∀ w : ℂ, fockEntireSeries m β (‖w‖ ^ 2) ≠ 0 := fun w h0 ↦ by
        have hpos := fockEntireSeries_re_pos_of_nonneg hm hβ (sq_nonneg ‖w‖)
        rw [Complex.ofReal_pow, h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
      have hexp : Continuous (fun w : ℂ ↦ (Real.exp (-α * ‖w‖ ^ m) : ℂ)) := by
        have hrpow : Continuous (fun w : ℂ ↦ ‖w‖ ^ m) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
        fun_prop
      have hinv := hH_cont.inv₀ hH_ne
      dsimp only [G]; fun_prop
    have hG_pt : ∀ (k : ℕ) (w : ℂ),
        ‖G k w‖ ≤ (Real.Gamma (2 / m) *
          (((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) / stieltjesMoment m β k)) *
          (‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m)) := fun k w ↦ by
      have hinv_le : ‖(fockEntireSeries m β (‖w‖ ^ 2))⁻¹‖ ≤ Real.Gamma (2 / m) := by
        have heq_w : fockEntireSeries m β (‖w‖ ^ 2) =
            fockEntireSeries m β ((‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [heq_w, norm_inv, ← ofReal_fockEntireSeries_re m β (‖w‖ ^ 2), Complex.norm_real,
          Real.norm_of_nonneg (fockEntireSeries_re_pos_of_nonneg hm hβ (sq_nonneg ‖w‖)).le]
        simpa [div_eq_mul_inv] using div_fockEntireSeries_re_le hm hβ w zero_le_one
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _), Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
        Real.norm_of_nonneg (stieltjesMoment_pos hm hβ k).le]
      have hsm_pos : 0 < stieltjesMoment m β k := stieltjesMoment_pos hm hβ k
      calc ‖w‖ ^ (2 * N) * ‖(fockEntireSeries m β (‖w‖ ^ 2))⁻¹‖ * Real.exp (-α * ‖w‖ ^ m) *
              ((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
                (‖w‖ ^ (2 * k) / stieltjesMoment m β k))
          ≤ ‖w‖ ^ (2 * N) * Real.Gamma (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
              ((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
                (‖w‖ ^ (2 * k) / stieltjesMoment m β k)) := by gcongr
        _ = (Real.Gamma (2 / m) *
              (((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) / stieltjesMoment m β k)) *
              (‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m)) := by
            rw [pow_add]; ring
    let q : ℝ := (β ^ 2 / (α * (β + δ))) ^ (2 / m)
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
    have hq1 : q < 1 := Real.rpow_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr hδ_gt) (by positivity)
    let C_g : ℝ := Real.Gamma (2 / m) * (2 * Real.pi / m) *
      Real.Gamma ((2 * (N : ℝ) + 2) / m) * (β / (α * (β + δ))) ^ ((2 * (N : ℝ) + 2) / m)
    let b_g : ℕ → ℝ := fun k ↦ C_g * (gammaRatioBinom m k N * q ^ k)
    have hb_g_sum : Summable b_g := (summable_gammaRatioBinom_mul_geom hm hq0 hq1 N).mul_left C_g
    have hG_int : ∀ k : ℕ, Integrable (G k) volume := fun k ↦
      ((integrable_norm_pow_mul_exp_neg_rpow hm hα (2 * k + 2 * N)).const_mul _).mono'
        (hG_meas k) (ae_of_all _ (hG_pt k))
    have hG_lint : ∀ k : ℕ, (∫⁻ w : ℂ, ‖G k w‖ₑ) ≤ ENNReal.ofReal (b_g k) := fun k ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hG_int k)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (∫ w : ℂ, ‖G k w‖) ≤
          ∫ w : ℂ, (Real.Gamma (2 / m) *
            (((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) / stieltjesMoment m β k)) *
            (‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m)) :=
        integral_mono (hG_int k).norm
          ((integrable_norm_pow_mul_exp_neg_rpow hm hα (2 * k + 2 * N)).const_mul _) (hG_pt k)
      have heq : (fun w : ℂ ↦ ‖w‖ ^ (2 * k + 2 * N) * Real.exp (-α * ‖w‖ ^ m)) =
          fun w : ℂ ↦ ‖w‖ ^ (2 * ((k + N : ℕ) : ℝ)) * Real.exp (-α * ‖w‖ ^ m) := by
        ext w; rw [← Real.rpow_natCast ‖w‖ (2 * k + 2 * N)]; congr 2; push_cast; ring
      rw [integral_const_mul, heq,
        integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (k + N : ℕ)) hα] at h1
      refine h1.trans_eq ?_
      dsimp only [b_g, C_g, q]
      have hGN : Real.Gamma ((2 * (N : ℝ) + 2) / m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGk : Real.Gamma ((2 * (k : ℝ) + 2) / m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hqpow :
          (β / (α * (β + δ))) ^ ((2 * (N : ℝ) + 2) / m) *
            ((β ^ 2 / (α * (β + δ))) ^ (2 / m)) ^ k =
          β ^ ((4 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
            (α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
              (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) := by
        rw [← Real.rpow_natCast ((β ^ 2 / (α * (β + δ))) ^ (2 / m)) k,
          ← Real.rpow_mul (by positivity),
          Real.div_rpow hβ.le (by positivity), Real.div_rpow (sq_nonneg β) (by positivity),
          Real.mul_rpow hα.le (by positivity), Real.mul_rpow hα.le (by positivity),
          ← Real.rpow_natCast β 2, ← Real.rpow_mul hβ.le]
        have hβ_num : β ^ ((2 * (N : ℝ) + 2) / m) * β ^ (2 * (2 / m * (k : ℝ))) =
            β ^ ((4 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
          rw [← Real.rpow_add hβ]; congr 1; ring
        have hα_den : α ^ ((2 * (N : ℝ) + 2) / m) * α ^ (2 / m * (k : ℝ)) =
            α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
          rw [← Real.rpow_add hα]; congr 1; ring
        have hbd_den : (β + δ) ^ ((2 * (N : ℝ) + 2) / m) * (β + δ) ^ (2 / m * (k : ℝ)) =
            (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        rw [← hβ_num, ← hα_den, ← hbd_den]; ring_nf
      have hβ_pow : (β ^ (-(2 * (k : ℝ) / m)))⁻¹ * β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) =
          β ^ ((4 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
        rw [Real.rpow_neg hβ.le, inv_inv, ← Real.rpow_add hβ]; congr 1; ring
      have hα_exp : α ^ (-(2 * ((k + N : ℕ) : ℝ) + 2) / m) =
          (α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹ := by
        rw [← Real.rpow_neg hα.le]; congr 1; push_cast; ring
      have hG_top_eq : Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m) =
          Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by congr 2; push_cast; ring
      rw [stieltjesMoment_def, gammaRatioBinom_def, hα_exp, hG_top_eq,
        Real.div_rpow hβ.le (by positivity)]
      calc Real.Gamma (2 / m) *
              (β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                (β ^ (-(2 * (k : ℝ) / m)) * Real.Gamma ((2 * (k : ℝ) + 2) / m))) *
              (2 * Real.pi / m * (α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹ *
                Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))
          = Real.Gamma (2 / m) * (2 * Real.pi / m) * Real.Gamma ((2 * (N : ℝ) + 2) / m) *
              (((β ^ (-(2 * (k : ℝ) / m)))⁻¹ * β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) /
                (α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
                  (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))) *
              (Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma ((2 * (k : ℝ) + 2) / m))) := by
            field_simp [hGN, hGk]
        _ = Real.Gamma (2 / m) * (2 * Real.pi / m) * Real.Gamma ((2 * (N : ℝ) + 2) / m) *
              ((β / (α * (β + δ))) ^ ((2 * (N : ℝ) + 2) / m) *
                ((β ^ 2 / (α * (β + δ))) ^ (2 / m)) ^ k) *
              (Real.Gamma ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                (Real.Gamma ((2 * (N : ℝ) + 2) / m) * Real.Gamma ((2 * (k : ℝ) + 2) / m))) := by
            rw [hβ_pow, hqpow]
        _ = _ := by ring
    have hsum_top : (∑' k : ℕ, ∫⁻ w : ℂ, ‖G k w‖ₑ) ≠ ⊤ := by
      have hle : (∑' k : ℕ, ∫⁻ w : ℂ, ‖G k w‖ₑ) ≤ ENNReal.ofReal (∑' k : ℕ, b_g k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
          dsimp only [b_g, C_g]
          have := gammaRatioBinom_pos hm k N
          have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 * (N : ℝ) + 2) / m)
          have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 / m)
          positivity) hb_g_sum]
        exact tsum_le_tsum hG_lint
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [hint_eq, integral_tsum hG_meas hsum_top, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hpull : (∫ w : ℂ, G k w) =
        ((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) /
          (stieltjesMoment m β k : ℂ)) *
        ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
          (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [G]; rw [pow_add]; push_cast; ring
    rw [hpull]
    have hpre_real :
        (m * α ^ (2 / m) / (2 * Real.pi)) / (Real.Gamma (2 / m))⁻¹ *
          (((Real.Gamma (2 / m) * stieltjesMoment m α N)⁻¹) *
            ((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) / stieltjesMoment m β k)) =
        (m * (α / β) ^ ((2 * (N : ℝ) + 2) / m) /
          (2 * Real.pi * Real.Gamma ((2 * (N : ℝ) + 2) / m))) *
          ((β ^ 2 / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
            Real.Gamma ((2 * (k : ℝ) + 2) / m)) := by
      rw [stieltjesMoment_def, stieltjesMoment_def, Real.div_rpow hα.le hβ.le,
        Real.div_rpow hβ.le (by positivity), Real.div_rpow (sq_nonneg β) (by positivity)]
      have hG0 : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGN : Real.Gamma ((2 * (N : ℝ) + 2) / m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGk : Real.Gamma ((2 * (k : ℝ) + 2) / m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hαN : (α ^ (-(2 * (N : ℝ) / m)))⁻¹ = α ^ (2 * (N : ℝ) / m) := by
        rw [Real.rpow_neg hα.le, inv_inv]
      have hα_comb : α ^ (2 / m) * α ^ (2 * (N : ℝ) / m) = α ^ ((2 * (N : ℝ) + 2) / m) := by
        rw [← Real.rpow_add hα]; congr 1; ring
      have hβ_comb : (β ^ (-(2 * (k : ℝ) / m)))⁻¹ * β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) =
          (β ^ ((2 * (N : ℝ) + 2) / m))⁻¹ * (β ^ 2) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
        rw [Real.rpow_neg hβ.le, inv_inv, ← Real.rpow_natCast β 2, ← Real.rpow_mul hβ.le,
          ← Real.rpow_add hβ, eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos hβ _).ne',
          ← Real.rpow_add hβ]
        congr 1; ring
      calc (m * α ^ (2 / m) / (2 * Real.pi)) / (Real.Gamma (2 / m))⁻¹ *
              ((Real.Gamma (2 / m) * (α ^ (-(2 * (N : ℝ) / m)) *
                Real.Gamma ((2 * (N : ℝ) + 2) / m)))⁻¹ *
                (β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                  (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                  (β ^ (-(2 * (k : ℝ) / m)) * Real.Gamma ((2 * (k : ℝ) + 2) / m))))
          = (m * (α ^ (2 / m) * α ^ (2 * (N : ℝ) / m)) /
              (2 * Real.pi * Real.Gamma ((2 * (N : ℝ) + 2) / m))) *
              (((β ^ (-(2 * (k : ℝ) / m)))⁻¹ * β ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m)) /
                (β + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
                Real.Gamma ((2 * (k : ℝ) + 2) / m)) := by
            rw [mul_inv, mul_inv, hαN]; field_simp [hG0, hGN, hGk]
        _ = _ := by rw [hα_comb, hβ_comb]; field_simp [hGN, hGk]
    have hpre_c :
        ((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) / ((Real.Gamma (2 / m) : ℂ)⁻¹) *
          ((((Real.Gamma (2 / m) : ℂ) * (stieltjesMoment m α N : ℂ))⁻¹) *
            ((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) /
              (stieltjesMoment m β k : ℂ))) =
        ((m * (α / β) ^ ((2 * (N : ℝ) + 2) / m) /
            (2 * Real.pi * Real.Gamma ((2 * (N : ℝ) + 2) / m)) : ℝ) : ℂ) *
          (((β ^ 2 / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) /
              Real.Gamma ((2 * (k : ℝ) + 2) / m) : ℝ) : ℂ) := by
      simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      exact congrArg ((↑) : ℝ → ℂ) hpre_real
    calc ((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) / (Real.Gamma (2 / m) : ℂ)⁻¹ *
          ((1 / ((Real.Gamma (2 / m) : ℂ) * (stieltjesMoment m α N : ℂ))) *
            (((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) /
                (stieltjesMoment m β k : ℂ)) *
              ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
                (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m)))
        = (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) / ((Real.Gamma (2 / m) : ℂ)⁻¹) *
            ((((Real.Gamma (2 / m) : ℂ) * (stieltjesMoment m α N : ℂ))⁻¹) *
              ((((β / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) /
                (stieltjesMoment m β k : ℂ)))) *
            ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
              (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m) := by
          rw [one_div]; ring
      _ = _ := by rw [hpre_c, mul_assoc]
  · intro k hk
    have : 2 * k ≠ 0 := by omega
    simp [this]

private lemma iteratedRadialCoeff_zero_eq_moment_tsum {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hδ_gt : β ^ 2 < α * (β + δ)) (N : ℕ) :
    iteratedRadialCoeff m α β δ N 0 =
      ((m * (α / β) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi) : ℝ) : ℂ) *
        ((∑' k : ℕ,
          (β ^ 2 / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
            gammaRatioBinom m k N * berezinKernelMoment m β α (k + N) : ℝ) : ℂ) := by
  rw [iteratedRadialCoeff_zero hm hα hβ hδ hδ_gt N, Complex.ofReal_tsum,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hint_eq : (∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
        (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m)) =
      ((Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m) *
        berezinKernelMoment m β α (k + N) : ℝ) : ℂ) := by
    rw [berezinKernelMoment_def,
      mul_inv_cancel_left₀ (Real.Gamma_pos_of_pos (by positivity)).ne']
    have hfn : (fun w : ℂ ↦ ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
          (fockEntireSeries m β (‖w‖ ^ 2))⁻¹ * Real.exp (-α * ‖w‖ ^ m)) =
        fun w : ℂ ↦ ((‖w‖ ^ (2 * (k + N)) * Real.exp (-α * ‖w‖ ^ m) /
          (fockEntireSeries m β (‖w‖ ^ 2)).re : ℝ) : ℂ) := by
      ext w
      have hH : fockEntireSeries m β (‖w‖ ^ 2) =
          ((fockEntireSeries m β (‖w‖ ^ 2)).re : ℂ) := by
        have h1 : fockEntireSeries m β (‖w‖ ^ 2) =
            fockEntireSeries m β ((‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ofReal_fockEntireSeries_re]
      conv_lhs => rw [hH]
      rw [show 2 * k + 2 * N = 2 * (k + N) by ring]
      push_cast; ring
    rw [hfn]; exact integral_ofReal
  rw [hint_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [gammaRatioBinom_def]
  have hGN : Real.Gamma ((2 * (N : ℝ) + 2) / m) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGk : Real.Gamma ((2 * (k : ℝ) + 2) / m) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast; field_simp [hGN, hGk]

public section

/-- Angular-mode decomposition of `berezinIteratedDiff` on `radialPowerTestFun`:
$(\mathcal B_{m,\alpha}\mathcal B_{m,\beta} - \mathcal B_{m,\beta}\mathcal B_{m,\alpha})
F_{N,\delta}(z) = z^N \psi(|z|)$ for a continuous radial function $\psi$. -/
theorem exists_continuous_radial_berezinIteratedDiff {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (N : ℕ) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      ∀ z : ℂ, berezinIteratedDiff m α β (radialPowerTestFun m δ N) z = z ^ N * ψ ‖z‖ := by
  refine ⟨fun r ↦ iteratedRadialCoeff m α β δ N r - iteratedRadialCoeff m β α δ N r,
    (continuous_iteratedRadialCoeff hm hα hβ hδ N).sub
      (continuous_iteratedRadialCoeff hm hβ hα hδ N), fun z ↦ ?_⟩
  rw [berezinIteratedDiff_def,
    berezinTransform_comp_radialPowerTestFun_eq_mul_coeff hm hα hβ hδ N z,
    berezinTransform_comp_radialPowerTestFun_eq_mul_coeff hm hβ hα hδ N z]
  dsimp only; ring

/-- Small-`z` limit of the iterated Berezin transform on $F_{N,\delta}$:
$\lim_{z \to 0} \frac{(\mathcal B_{m,\alpha}\mathcal B_{m,\beta} F_{N,\delta})(z)}{z^N}
= \frac{m(\alpha/\beta)^{(2N+2)/m}}{2\pi}\sum_{k \ge 0}
\left(\frac{\beta^2}{\beta+\delta}\right)^{(2k+2N+2)/m} P_{m,k,N} V_{\beta,\alpha}(k+N)$
for `m > 0`, `α > 0`, `β > 0`, `δ ≥ 0` with `β ^ 2 < α * (β + δ)`, and `N : ℕ`. -/
theorem tendsto_berezinTransform_comp_radialPowerTestFun_div {m α β δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) (hδ_gt : β ^ 2 < α * (β + δ)) (N : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        berezinTransform m α (berezinTransform m β (radialPowerTestFun m δ N)) z / z ^ N)
      (𝓝[≠] 0)
      (𝓝 (((m * (α / β) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi) : ℝ) : ℂ) *
        ((∑' k : ℕ,
          (β ^ 2 / (β + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
            gammaRatioBinom m k N * berezinKernelMoment m β α (k + N) : ℝ) : ℂ))) := by
  rw [← iteratedRadialCoeff_zero_eq_moment_tsum hm hα hβ hδ hδ_gt N]
  have hcont : Continuous (fun z : ℂ ↦ iteratedRadialCoeff m α β δ N ‖z‖) :=
    (continuous_iteratedRadialCoeff hm hα hβ hδ N).comp continuous_norm
  have hlim : Tendsto (fun z : ℂ ↦ iteratedRadialCoeff m α β δ N ‖z‖) (𝓝[≠] 0)
      (𝓝 (iteratedRadialCoeff m α β δ N 0)) := by
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [berezinTransform_comp_radialPowerTestFun_eq_mul_coeff hm hα hβ hδ N z,
    mul_div_cancel_left₀ _ (pow_ne_zero N hz)]

/-- Necessary moment identity `\eqref{kfin}` when
$\mathcal B_{m,\alpha}\mathcal B_{m,\beta} F_{N,\delta} =
\mathcal B_{m,\beta}\mathcal B_{m,\alpha} F_{N,\delta}$ for `δ > max (β ^ 2 / α) (α ^ 2 / β)`. -/
theorem berezinIteratedDiff_radialPowerTestFun_eq_zero_imp {m α β δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hδ1 : β ^ 2 < α * (β + δ)) (hδ2 : α ^ 2 < β * (α + δ)) (N : ℕ)
    (hzero : berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0) :
    ((1 / (1 + β / δ)) ^ ((2 * (N : ℝ) + 2) / m)) *
        ∑' k : ℕ, ((β ^ 2 / (β + δ)) ^ (2 * (k : ℝ) / m)) *
          gammaRatioBinom m k N * berezinKernelMoment m β α (k + N) =
      ((1 / (1 + α / δ)) ^ ((2 * (N : ℝ) + 2) / m)) *
        ∑' k : ℕ, ((α ^ 2 / (α + δ)) ^ (2 * (k : ℝ) / m)) *
          gammaRatioBinom m k N * berezinKernelMoment m α β (k + N) := by
  have hlim1 := tendsto_berezinTransform_comp_radialPowerTestFun_div hm hα hβ hδ.le hδ1 N
  have hlim2 := tendsto_berezinTransform_comp_radialPowerTestFun_div hm hβ hα hδ.le hδ2 N
  have heq_fn :
      (fun z : ℂ ↦
        berezinTransform m α (berezinTransform m β (radialPowerTestFun m δ N)) z / z ^ N) =
      fun z : ℂ ↦
        berezinTransform m β (berezinTransform m α (radialPowerTestFun m δ N)) z / z ^ N := by
    ext z
    have hz0 : berezinIteratedDiff m α β (radialPowerTestFun m δ N) z = 0 := congrFun hzero z
    rw [berezinIteratedDiff_def, sub_eq_zero] at hz0
    rw [hz0]
  rw [heq_fn] at hlim1
  have hlim_eq := tendsto_nhds_unique hlim1 hlim2
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at hlim_eq
  have hfactor : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      (m * (γ₁ / γ₂) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi)) *
        ∑' k : ℕ, (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
          gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N) =
      (m * (γ₁ * γ₂ / δ) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi)) *
        (((1 / (1 + γ₂ / δ)) ^ ((2 * (N : ℝ) + 2) / m)) *
          ∑' k : ℕ, (γ₂ ^ 2 / (γ₂ + δ)) ^ (2 * (k : ℝ) / m) *
            gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N)) := by
    intro γ₁ γ₂ hγ₁ hγ₂
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hsplit : (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) =
        (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (N : ℝ) + 2) / m) *
          (γ₂ ^ 2 / (γ₂ + δ)) ^ (2 * (k : ℝ) / m) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hbase : (γ₁ / γ₂) ^ ((2 * (N : ℝ) + 2) / m) *
          (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (N : ℝ) + 2) / m) =
        (γ₁ * γ₂ / δ) ^ ((2 * (N : ℝ) + 2) / m) *
          (1 / (1 + γ₂ / δ)) ^ ((2 * (N : ℝ) + 2) / m) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hγ₂.ne', hδ.ne']; ring
    rw [hsplit]
    calc (m * (γ₁ / γ₂) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi)) *
            ((γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (N : ℝ) + 2) / m) *
                (γ₂ ^ 2 / (γ₂ + δ)) ^ (2 * (k : ℝ) / m) *
              gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N))
        = (m * ((γ₁ / γ₂) ^ ((2 * (N : ℝ) + 2) / m) *
              (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (N : ℝ) + 2) / m)) / (2 * Real.pi)) *
            ((γ₂ ^ 2 / (γ₂ + δ)) ^ (2 * (k : ℝ) / m) *
              gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N)) := by ring
      _ = _ := by rw [hbase]; ring
  rw [hfactor α β hα hβ, hfactor β α hβ hα, mul_comm β α] at hlim_eq
  have hpre_ne : m * (α * β / δ) ^ ((2 * (N : ℝ) + 2) / m) / (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpre_ne hlim_eq

/-- Weighted-moment identity deduced from `\eqref{eq2}` at the origin:
$(\mathcal B_{m,\alpha}\mathcal B_{m,\beta} F_{0,\delta})(0) =
(\mathcal B_{m,\beta}\mathcal B_{m,\alpha} F_{0,\delta})(0)$ implies
$\sum_{k \ge 0} U_{\beta,\alpha}(k) \frac{x^{2k/m}}{(1+\beta x)^{2(k+1)/m}} =
\sum_{k \ge 0} U_{\alpha,\beta}(k) \frac{x^{2k/m}}{(1+\alpha x)^{2(k+1)/m}}$
for `x = δ⁻¹` whenever `β ^ 2 < α * (β + δ)` and `α ^ 2 < β * (α + δ)`. -/
theorem berezinIteratedDiff_radialPowerTestFun_zero_zero_imp {m α β δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hδ1 : β ^ 2 < α * (β + δ)) (hδ2 : α ^ 2 < β * (α + δ))
    (hzero : berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0) :
    ∑' k : ℕ, weightedBerezinKernelMoment m β α k *
        ((δ⁻¹) ^ (2 * (k : ℝ) / m) / (1 + β * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m)) =
      ∑' k : ℕ, weightedBerezinKernelMoment m α β k *
        ((δ⁻¹) ^ (2 * (k : ℝ) / m) / (1 + α * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m)) := by
  have heq0 : iteratedRadialCoeff m α β δ 0 0 = iteratedRadialCoeff m β α δ 0 0 := by
    have h1 := berezinTransform_comp_radialPowerTestFun_eq_mul_coeff hm hα hβ hδ.le 0 0
    have h2 := berezinTransform_comp_radialPowerTestFun_eq_mul_coeff hm hβ hα hδ.le 0 0
    simp only [pow_zero, norm_zero, one_mul] at h1 h2
    rw [← h1, ← h2]
    rwa [berezinIteratedDiff_def, sub_eq_zero] at hzero
  rw [iteratedRadialCoeff_zero_eq_moment_tsum hm hα hβ hδ.le hδ1 0,
    iteratedRadialCoeff_zero_eq_moment_tsum hm hβ hα hδ.le hδ2 0] at heq0
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at heq0
  have hsimp : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      (m * (γ₁ / γ₂) ^ ((2 * ((0 : ℕ) : ℝ) + 2) / m) / (2 * Real.pi)) *
        ∑' k : ℕ, (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (k : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) / m) *
          gammaRatioBinom m k 0 * berezinKernelMoment m γ₂ γ₁ (k + 0) =
      (m * (γ₁ * γ₂ * δ⁻¹) ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m))) *
        ∑' k : ℕ, weightedBerezinKernelMoment m γ₂ γ₁ k *
          ((δ⁻¹) ^ (2 * (k : ℝ) / m) / (1 + γ₂ * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m)) := by
    intro γ₁ γ₂ hγ₁ hγ₂
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, gammaRatioBinom_zero_right hm k,
      weightedBerezinKernelMoment_def]
    have h1bd : γ₂ + δ = δ * (1 + γ₂ * δ⁻¹) := by field_simp [hδ.ne']; ring
    have hterm_pow : (γ₂ ^ 2 / (γ₂ + δ)) ^ ((2 * (k : ℝ) + 2) / m) =
        γ₂ ^ (2 / m) * γ₂ ^ (2 / m) * γ₂ ^ (4 * (k : ℝ) / m) *
          ((δ⁻¹) ^ (2 / m) * (δ⁻¹) ^ (2 * (k : ℝ) / m) /
            (1 + γ₂ * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m)) := by
      have hdiv_eq : γ₂ ^ 2 / (γ₂ + δ) = (γ₂ ^ 2 * δ⁻¹) / (1 + γ₂ * δ⁻¹) := by
        rw [h1bd]; field_simp [hδ.ne']
      rw [hdiv_eq, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (sq_nonneg γ₂) (by positivity), ← Real.rpow_natCast γ₂ 2,
        ← Real.rpow_mul hγ₂.le, ← Real.rpow_add hγ₂, ← Real.rpow_add hγ₂,
        ← Real.rpow_add (inv_pos.mpr hδ), Nat.cast_ofNat]
      have h1 : γ₂ ^ (2 * ((2 * (k : ℝ) + 2) / m)) =
          γ₂ ^ (2 / m + 2 / m + 4 * (k : ℝ) / m) := by congr 1; ring
      have h2 : (δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m) =
          (δ⁻¹) ^ (2 / m + 2 * (k : ℝ) / m) := by congr 1; ring
      rw [h1, h2]; ring
    have hpre_pow : (γ₁ / γ₂) ^ (2 / m) * (γ₂ ^ (2 / m) * γ₂ ^ (2 / m)) =
        (γ₁ * γ₂) ^ (2 / m) := by
      rw [Real.div_rpow hγ₁.le hγ₂.le, Real.mul_rpow hγ₁.le hγ₂.le]
      have hγ₂_ne : γ₂ ^ (2 / m) ≠ 0 := (Real.rpow_pos_of_pos hγ₂ _).ne'
      field_simp [hγ₂_ne]
    rw [hterm_pow, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    calc (m * (γ₁ / γ₂) ^ (2 / m) / (2 * Real.pi)) *
            (γ₂ ^ (2 / m) * γ₂ ^ (2 / m) * γ₂ ^ (4 * (k : ℝ) / m) *
                ((δ⁻¹) ^ (2 / m) * (δ⁻¹) ^ (2 * (k : ℝ) / m) /
                  (1 + γ₂ * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m)) *
              (Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m γ₂ γ₁ k)
        = (m * ((γ₁ / γ₂) ^ (2 / m) * (γ₂ ^ (2 / m) * γ₂ ^ (2 / m))) * (δ⁻¹) ^ (2 / m) /
            (2 * Real.pi * Real.Gamma (2 / m))) *
            (γ₂ ^ (4 * (k : ℝ) / m) * berezinKernelMoment m γ₂ γ₁ k *
              ((δ⁻¹) ^ (2 * (k : ℝ) / m) / (1 + γ₂ * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m))) := by
          ring
      _ = (m * (γ₁ ^ (2 / m) * γ₂ ^ (2 / m) * (δ⁻¹) ^ (2 / m)) /
            (2 * Real.pi * Real.Gamma (2 / m))) *
            (γ₂ ^ (4 * (k : ℝ) / m) * berezinKernelMoment m γ₂ γ₁ k *
              ((δ⁻¹) ^ (2 * (k : ℝ) / m) / (1 + γ₂ * δ⁻¹) ^ ((2 * (k : ℝ) + 2) / m))) := by
          rw [hpre_pow, Real.mul_rpow hγ₁.le hγ₂.le]; ring
  rw [hsimp α β hα hβ, hsimp β α hβ hα, mul_comm β α] at heq0
  have hG0 : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpre_ne : m * (α * β * δ⁻¹) ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m)) ≠ 0 := by
    positivity
  exact mul_left_cancel₀ hpre_ne heq0

end

end

end Papers.arxiv_2610_33937

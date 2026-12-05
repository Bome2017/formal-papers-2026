module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.KacFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Entropy Flow Smoothness, Time Derivative of Entropy, and Invariance Properties

Develops parametric differentiation under Lebesgue integration on $[0, \infty)$, establishes
smoothness of $t \mapsto H(f(t))$ and $\frac{\mathrm{d}}{\mathrm{d}t} H(f(t)) = D(f(t)) \ge 0$
along the Kac flow $f(t)$ starting from $f_R$, and proves almost-everywhere invariance,
mild-solution uniqueness invariance, and dilation invariance of $\dot{D}$.

## Main declarations

- `shannonDiffEntropy_kacFlow_contDiffOn`, `shannonDiffEntropy_kacFlow_hasDerivWithinAt`,
  `kacEntropyProd_kacFlow_nonneg`: smoothness and time derivative of $H(f(t))$ (`lem:flow`,
  `eq:entropy`, L63).
- `integrable_kacFlow_mul_log`, `integrable_kacCollision_kacFlow`,
  `integral_kacCollision_kacFlow_eq_zero`, `integrable_kacCollision_kacFlow_mul_log`: integrability
  and zero-mass estimates along the Kac flow.
- `shannonDiffEntropy_congr_ae`, `kacCollision_ae_eq_of_ae_eq`, `kacEntropyProd_congr_ae`,
  `kacEntropyProd_eq_of_isKacMildSolution`, `shannonDiffEntropy_eq_of_isKacMildSolution`,
  `kacEntropyProdDeriv_eq_of_isKacMildSolution`, `kacEntropyProdDeriv_dilateDensity`,
  `kacEntropyProdDeriv_dilateDensity_kacFlow`: a.e., mild-solution, and dilation invariance
  (`L125-132`, `thm:main`, `cor:higher`).

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): lines 56–73, 125–133,
  187–283 (`eq:entropy`, `lem:flow`, `eq:weak`, `eq:h-theorem`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Parametric differentiation under the integral on `[0, ∞)` -/

/-- Dominated differentiation under the Lebesgue integral on `[0, ∞)`. -/
theorem hasDerivWithinAt_integral_of_dominated_on_Ici
    {G G' : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {T₀ t₀ : ℝ}
    (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T₀)
    (hG_meas : ∀ t ∈ Set.Icc 0 T₀, AEStronglyMeasurable (G t) volume)
    (hG₀_int : Integrable (G t₀) volume)
    (hB_int : Integrable B volume)
    (hbound : ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ, |G' t v| ≤ B v)
    (hderiv : ∀ v : ℝ, ∀ t ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun s ↦ G s v) (G' t v) (Set.Ici 0) t) :
    HasDerivWithinAt (fun t ↦ ∫ v : ℝ, G t v) (∫ v : ℝ, G' t₀ v) (Set.Ici 0) t₀ := by
  have hmvt : ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ, |G t v - G t₀ v| ≤ B v * |t - t₀| := by
    intro t ht v
    have h := (convex_Icc (0 : ℝ) T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ G s v) (f' := fun s ↦ G' s v)
      (fun s hs ↦ (hderiv v s hs).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hbound s hs v)
      ⟨ht₀0, ht₀T.le⟩ ht
    simpa only [Real.norm_eq_abs] using h
  have hG_int : ∀ t ∈ Set.Icc 0 T₀, Integrable (G t) volume := by
    intro t ht
    refine (hG₀_int.norm.add (hB_int.mul_const |t - t₀|)).mono' (hG_meas t ht)
      (ae_of_all _ fun v ↦ ?_)
    have h1 := hmvt t ht v
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (G t v) (G t₀ v)]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ t in 𝓝[Set.Ici 0 \ {t₀}] t₀, t ∈ Set.Icc 0 T₀ \ {t₀} := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀T)] with t ht1 ht2
    exact ⟨⟨ht1.1, ht2.le⟩, ht1.2⟩
  have hslope_eq : (fun t ↦ slope (fun s ↦ ∫ v : ℝ, G s v) t₀ t) =ᶠ[𝓝[Set.Ici 0 \ {t₀}] t₀]
      fun t ↦ ∫ v : ℝ, slope (fun s ↦ G s v) t₀ t := by
    filter_upwards [hmem] with t ht
    rw [slope_def_field, ← integral_sub (hG_int t ht.1) hG₀_int, div_eq_inv_mul,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp only; rw [slope_def_field, div_eq_inv_mul])
  refine Tendsto.congr' hslope_eq.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [hmem] with t ht
    exact (((hG_meas t ht.1).sub hG₀_int.aestronglyMeasurable).const_mul (t - t₀)⁻¹).congr
      (ae_of_all _ fun v ↦ by simp [slope_def_field, div_eq_inv_mul])
  · filter_upwards [hmem] with t ht
    refine ae_of_all _ fun v ↦ ?_
    rw [Real.norm_eq_abs, slope_def_field, abs_div,
      div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht.2))]
    exact hmvt t ht.1 v
  · exact ae_of_all _ fun v ↦
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv v t₀ ⟨ht₀0, ht₀T.le⟩)

private theorem hasDerivWithinAt_iteratedDerivWithin_integral_on_Ici
    {G : ℝ → ℝ → ℝ}
    (hG_smooth : ∀ v : ℝ, ContDiffOn ℝ ∞ (fun t ↦ G t v) (Set.Ici 0))
    (hG_int : ∀ (k : ℕ) (T₀ : ℝ), 0 < T₀ → ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ t ∈ Set.Icc 0 T₀,
        Integrable (fun v ↦ iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t) volume ∧
        ∀ v : ℝ, |iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t| ≤ B v)
    (k : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt
      (fun t ↦ ∫ v : ℝ, iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t)
      (∫ v : ℝ, iteratedDerivWithin (k + 1) (fun s ↦ G s v) (Set.Ici 0) t₀)
      (Set.Ici 0) t₀ := by
  set T₀ := t₀ + 1
  obtain ⟨B, hB_int, hB⟩ := hG_int (k + 1) T₀ (by linarith)
  obtain ⟨B₀, _, hB₀⟩ := hG_int k T₀ (by linarith)
  refine hasDerivWithinAt_integral_of_dominated_on_Ici ht₀ (lt_add_one t₀)
    (fun t ht ↦ (hB₀ t ht).1.aestronglyMeasurable)
    (hB₀ t₀ ⟨ht₀, by linarith⟩).1 hB_int
    (fun t ht v ↦ (hB t ht).2 v) fun v t ht ↦ ?_
  have hd : DifferentiableWithinAt ℝ
      (fun s ↦ iteratedDerivWithin k (fun r ↦ G r v) (Set.Ici 0) s) (Set.Ici 0) t :=
    (hG_smooth v).differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) (uniqueDiffOn_Ici 0) t ht.1
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt

private theorem contDiffOn_nat_iteratedDerivWithin_integral_on_Ici
    {G : ℝ → ℝ → ℝ}
    (hG_smooth : ∀ v : ℝ, ContDiffOn ℝ ∞ (fun t ↦ G t v) (Set.Ici 0))
    (hG_int : ∀ (k : ℕ) (T₀ : ℝ), 0 < T₀ → ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ t ∈ Set.Icc 0 T₀,
        Integrable (fun v ↦ iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t) volume ∧
        ∀ v : ℝ, |iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t| ≤ B v) :
    ∀ (n k : ℕ), ContDiffOn ℝ n
      (fun t ↦ ∫ v : ℝ, iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t) (Set.Ici 0)
  | 0, k => contDiffOn_zero.mpr fun t ht ↦
      (hasDerivWithinAt_iteratedDerivWithin_integral_on_Ici hG_smooth hG_int
        k ht).continuousWithinAt
  | n + 1, k => by
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hasDerivWithinAt_iteratedDerivWithin_integral_on_Ici
        hG_smooth hG_int k ht).differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    refine (contDiffOn_nat_iteratedDerivWithin_integral_on_Ici hG_smooth hG_int n
      (k + 1)).congr fun t ht ↦ ?_
    exact (hasDerivWithinAt_iteratedDerivWithin_integral_on_Ici hG_smooth hG_int k ht).derivWithin
      ((uniqueDiffOn_Ici 0) t ht)

private theorem contDiffOn_integral_of_dominated_on_Ici
    {G : ℝ → ℝ → ℝ}
    (hG_smooth : ∀ v : ℝ, ContDiffOn ℝ ∞ (fun t ↦ G t v) (Set.Ici 0))
    (hG_int : ∀ (k : ℕ) (T₀ : ℝ), 0 < T₀ → ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ t ∈ Set.Icc 0 T₀,
        Integrable (fun v ↦ iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t) volume ∧
        ∀ v : ℝ, |iteratedDerivWithin k (fun s ↦ G s v) (Set.Ici 0) t| ≤ B v) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ v : ℝ, G t v) (Set.Ici 0) := by
  rw [contDiffOn_infty]
  intro n
  simpa using contDiffOn_nat_iteratedDerivWithin_integral_on_Ici hG_smooth hG_int n 0

/-! ### 2. Smoothness and derivative of Shannon entropy along the Kac flow -/

/-- Continuity of the Gaussian temperature family $v \mapsto M_\bullet(v)$ in $C([1, R])$. -/
theorem continuous_gaussianTempMap (R : ℝ) : Continuous (gaussianTempMap R) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (gaussianTempMap R) ?_
  rw [show (Function.uncurry fun v (T : Set.Icc (1 : ℝ) R) ↦ gaussianTempMap R v T) =
      fun p : ℝ × Set.Icc (1 : ℝ) R ↦
        (Real.sqrt (2 * π * p.2.1))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * p.2.1)) from
    funext fun p ↦ by
      simp only [Function.uncurry, gaussianTempMap_apply]
      exact isotropicGaussianPDF_real_apply (lt_of_lt_of_le one_pos p.2.2.1) p.1]
  exact (Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))) fun p ↦ Real.sqrt_ne_zero'.mpr
    (mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le one_pos p.2.2.1))).mul
    (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)) fun p ↦
      (mul_pos two_pos (lt_of_lt_of_le one_pos p.2.2.1)).ne'))

private theorem continuous_iteratedDerivWithin_kacFlow (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun v ↦ iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t) := by
  have heq : (fun v ↦ iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t) =
      fun v ↦ (iteratedDerivWithin j (kacMeasureFlow p R hR) (Set.Ici 0) t).toContinuousMapDual
        (gaussianTempMap R v) := by
    ext v
    simp_rw [kacFlow_apply]
    exact evalTempCLM_iteratedDerivWithin (gaussianTempMap R v)
      (kacMeasureFlow_contDiffOn hR hp0 hp1) j ht
  rw [heq]
  exact (iteratedDerivWithin j (kacMeasureFlow p R hR) (Set.Ici 0) t
    ).toContinuousMapDual.continuous.comp (continuous_gaussianTempMap R)

private theorem kacFlow_log_iteratedDerivWithin_succ_rec {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    kacFlow p R hR t v *
        iteratedDerivWithin (n + 1) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t =
      iteratedDerivWithin (n + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t -
        ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
          iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
          iteratedDerivWithin (n - i) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t := by
  let f : ℝ → ℝ := fun s ↦ kacFlow p R hR s v
  let g : ℝ → ℝ := fun s ↦ Real.log (f s)
  have hf_smooth : ContDiffOn ℝ ∞ f (Set.Ici 0) := kacFlow_contDiffOn_time p R hR hp0.le hp1 v
  have hg_smooth : ContDiffOn ℝ ∞ g (Set.Ici 0) :=
    hf_smooth.log fun s hs ↦ (kacFlow_pos hR hp0 hp1 hs v).ne'
  have hg'_smooth : ContDiffOn ℝ ∞ (derivWithin g (Set.Ici 0)) (Set.Ici 0) :=
    hg_smooth.derivWithin (uniqueDiffOn_Ici 0) (by simp)
  have heq : Set.EqOn (fun s ↦ f s * derivWithin g (Set.Ici 0) s)
      (derivWithin f (Set.Ici 0)) (Set.Ici 0) := by
    intro s hs
    have hfd : DifferentiableWithinAt ℝ f (Set.Ici 0) s :=
      hf_smooth.differentiableOn (by simp) s hs
    have hgd := (hfd.hasDerivWithinAt.log (kacFlow_pos hR hp0 hp1 hs v).ne').derivWithin
      ((uniqueDiffOn_Ici 0) s hs)
    change f s * derivWithin (fun y ↦ Real.log (f y)) (Set.Ici 0) s = derivWithin f (Set.Ici 0) s
    rw [hgd, mul_div_cancel₀ _ (kacFlow_pos hR hp0 hp1 hs v).ne']
  have hmul : iteratedDerivWithin n (fun s ↦ f s * derivWithin g (Set.Ici 0) s) (Set.Ici 0) t =
      iteratedDerivWithin (n + 1) f (Set.Ici 0) t := by
    rw [iteratedDerivWithin_congr heq ht, ← iteratedDerivWithin_succ']
  rw [← Pi.mul_def, iteratedDerivWithin_mul ht (uniqueDiffOn_Ici 0)
      ((hf_smooth t ht).of_le (by simp)) ((hg'_smooth t ht).of_le (by simp)),
    Finset.sum_range_succ'] at hmul
  have htail : (n.choose 0 : ℝ) * iteratedDerivWithin 0 f (Set.Ici 0) t *
      iteratedDerivWithin (n - 0) (derivWithin g (Set.Ici 0)) (Set.Ici 0) t =
      f t * iteratedDerivWithin (n + 1) g (Set.Ici 0) t := by
    simp [← iteratedDerivWithin_succ']
  have hsum : (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
        iteratedDerivWithin (i + 1) f (Set.Ici 0) t *
        iteratedDerivWithin (n - (i + 1)) (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) =
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
        iteratedDerivWithin (i + 1) f (Set.Ici 0) t *
        iteratedDerivWithin (n - i) g (Set.Ici 0) t := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [← iteratedDerivWithin_succ', show n - (i + 1) + 1 = n - i by omega]
  rw [htail, hsum] at hmul
  linarith

private theorem continuous_iteratedDerivWithin_log_kacFlow {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : ∀ (j : ℕ) {t : ℝ}, 0 ≤ t →
      Continuous (fun v ↦ iteratedDerivWithin j (fun s ↦ Real.log (kacFlow p R hR s v))
        (Set.Ici 0) t)
  | 0, t, ht => by
    simpa only [iteratedDerivWithin_zero] using
      (kacFlow_continuous_space hR hp0.le hp1 ht).log fun v ↦ (kacFlow_pos hR hp0 hp1 ht v).ne'
  | n + 1, t, ht => by
    have heq : (fun v ↦ iteratedDerivWithin (n + 1) (fun s ↦ Real.log (kacFlow p R hR s v))
        (Set.Ici 0) t) =
        fun v ↦ (kacFlow p R hR t v)⁻¹ *
          (iteratedDerivWithin (n + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t -
            ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
              iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
              iteratedDerivWithin (n - i) (fun s ↦ Real.log (kacFlow p R hR s v))
                (Set.Ici 0) t) := by
      ext v
      rw [← kacFlow_log_iteratedDerivWithin_succ_rec hR hp0 hp1 n ht v,
        inv_mul_cancel_left₀ (kacFlow_pos hR hp0 hp1 ht v).ne']
    rw [heq]
    refine ((kacFlow_continuous_space hR hp0.le hp1 ht).inv₀ fun v ↦
      (kacFlow_pos hR hp0 hp1 ht v).ne').mul
      ((continuous_iteratedDerivWithin_kacFlow p R hR hp0.le hp1 (n + 1) ht).sub
        (continuous_finsetSum _ fun i _ ↦ ?_))
    exact ((continuous_const.mul
      (continuous_iteratedDerivWithin_kacFlow p R hR hp0.le hp1 (i + 1) ht)).mul
      (continuous_iteratedDerivWithin_log_kacFlow hR hp0 hp1 (n - i) ht))

private theorem kacFlow_log_iteratedDerivWithin_succ_bound {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (T₀ : ℝ) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ,
      |iteratedDerivWithin (n + 1) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t| ≤ C := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hc_pos : 0 < p * Real.exp (-T₀) := mul_pos hp0 (Real.exp_pos _)
  have h_inv_f {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (v : ℝ) :
      (kacFlow p R hR t v)⁻¹ ≤ (p * Real.exp (-T₀) * isotropicGaussianPDF R v)⁻¹ := by
    have hM := isotropicGaussianPDF_pos hRpos v
    exact inv_anti₀ (mul_pos hc_pos hM) (kacFlow_lower_bound_of_le hR hp0.le hp1 ht.1 ht.2 v)
  have h_div_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (v : ℝ) :
      |iteratedDerivWithin k (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t| / kacFlow p R hR t v ≤
        (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.sqrt R / (p * Real.exp (-T₀)) := by
    have hM := isotropicGaussianPDF_pos hRpos v
    have hnum : |iteratedDerivWithin k (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t| ≤
        (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.sqrt R * isotropicGaussianPDF R v := by
      simpa [Real.norm_eq_abs, mul_assoc] using
        kacFlow_norm_iteratedDerivWithin_time_le hR hp0.le hp1 k ht.1 v
    rw [div_eq_mul_inv]
    calc |iteratedDerivWithin k (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t| * (kacFlow p R hR t v)⁻¹
        ≤ ((k.factorial : ℝ) * (2 : ℝ) ^ k * Real.sqrt R * isotropicGaussianPDF R v) *
            (p * Real.exp (-T₀) * isotropicGaussianPDF R v)⁻¹ :=
          mul_le_mul hnum (h_inv_f ht v) (inv_nonneg.mpr (kacFlow_pos hR hp0 hp1 ht.1 v).le)
            ((abs_nonneg _).trans hnum)
      _ = _ := by field_simp [hM.ne', hc_pos.ne']
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    choose C hC0 hC using fun m (hm : m < n) ↦ ih m hm
    let S : ℝ := ((n + 1).factorial : ℝ) * (2 : ℝ) ^ (n + 1) * Real.sqrt R / (p * Real.exp (-T₀)) +
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
        (((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 1) * Real.sqrt R / (p * Real.exp (-T₀))) *
        if h : i < n then C (n - 1 - i) (by omega) else 0
    refine ⟨S, add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_), fun t ht v ↦ ?_⟩
    · split_ifs with h
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (hC0 (n - 1 - i) (by omega))
      · simp
    have hfpos := kacFlow_pos hR hp0 hp1 ht.1 v
    have hrec := kacFlow_log_iteratedDerivWithin_succ_rec hR hp0 hp1 n ht.1 v
    have hval : |iteratedDerivWithin (n + 1) (fun s ↦ Real.log (kacFlow p R hR s v))
        (Set.Ici 0) t| =
        |(iteratedDerivWithin (n + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t -
          ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
            iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
            iteratedDerivWithin (n - i) (fun s ↦ Real.log (kacFlow p R hR s v))
              (Set.Ici 0) t)| / kacFlow p R hR t v := by
      rw [← hrec, abs_mul, abs_of_pos hfpos, mul_div_cancel_left₀ _ hfpos.ne']
    rw [hval]
    refine ((div_le_div_of_nonneg_right (abs_sub _ _) hfpos.le).trans ?_)
    rw [add_div]
    refine add_le_add (h_div_le (n + 1) ht v) ?_
    refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hfpos.le).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    have hidx : n - i = (n - 1 - i) + 1 := by omega
    rw [mul_assoc, mul_div_assoc', mul_assoc, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    simp only [hlt, ↓reduceDIte]
    have h1 := h_div_le (i + 1) ht v
    have h2 : |iteratedDerivWithin (n - i) (fun s ↦ Real.log (kacFlow p R hR s v))
        (Set.Ici 0) t| ≤ C (n - 1 - i) (by omega) := by
      rw [hidx]; exact hC (n - 1 - i) (by omega) t ht v
    have hmul1 : |iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t| /
        kacFlow p R hR t v *
        |iteratedDerivWithin (n - i) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t| ≤
        (((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 1) * Real.sqrt R / (p * Real.exp (-T₀))) *
        C (n - 1 - i) (by omega) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    calc ↑(n.choose (i + 1)) * (|iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v)
            (Set.Ici 0) t| * |iteratedDerivWithin (n - i)
            (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t|) / kacFlow p R hR t v
        = ↑(n.choose (i + 1)) * (|iteratedDerivWithin (i + 1) (fun s ↦ kacFlow p R hR s v)
            (Set.Ici 0) t| / kacFlow p R hR t v * |iteratedDerivWithin (n - i)
            (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t|) := by ring
      _ ≤ ↑(n.choose (i + 1)) * ((((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 1) * Real.sqrt R /
            (p * Real.exp (-T₀))) * C (n - 1 - i) (by omega)) :=
          mul_le_mul_of_nonneg_left hmul1 (Nat.cast_nonneg _)
      _ = _ := by ring

private theorem kacFlow_log_iteratedDerivWithin_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (j : ℕ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ,
      |iteratedDerivWithin j (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t| ≤
        C * (1 + v ^ 2) := by
  rcases j with _ | n
  · obtain ⟨C, hC0, hC⟩ := kacFlow_log_abs_le hR hp0 hp1 hT₀
    exact ⟨C, hC0, fun t ht v ↦ by simpa only [iteratedDerivWithin_zero] using hC t ht v⟩
  · obtain ⟨C, hC0, hC⟩ := kacFlow_log_iteratedDerivWithin_succ_bound hR hp0 hp1 T₀ n
    exact ⟨C, hC0, fun t ht v ↦ (hC t ht v).trans
      (le_mul_of_one_le_right hC0 (by linarith [sq_nonneg v]))⟩

private theorem kacFlow_mul_log_iteratedDerivWithin_data {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (j : ℕ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    (∀ t ∈ Set.Icc 0 T₀, Continuous (fun v ↦
        iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v))
          (Set.Ici 0) t)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ,
        |iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v))
            (Set.Ici 0) t| ≤
          C * (1 + v ^ 2) * isotropicGaussianPDF R v := by
  have heq (t : ℝ) (ht : 0 ≤ t) (v : ℝ) :
      iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v))
          (Set.Ici 0) t =
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          iteratedDerivWithin i (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
          iteratedDerivWithin (j - i) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t := by
    have hf : ContDiffOn ℝ ∞ (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) :=
      kacFlow_contDiffOn_time p R hR hp0.le hp1 v
    have hg : ContDiffOn ℝ ∞ (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) :=
      hf.log fun s hs ↦ (kacFlow_pos hR hp0 hp1 hs v).ne'
    change iteratedDerivWithin j ((fun s ↦ kacFlow p R hR s v) *
        (fun s ↦ Real.log (kacFlow p R hR s v))) (Set.Ici 0) t = _
    rw [iteratedDerivWithin_mul ht (uniqueDiffOn_Ici 0)
      ((hf t ht).of_le (by simp)) ((hg t ht).of_le (by simp))]
  have hcont : ∀ t ∈ Set.Icc 0 T₀, Continuous (fun v ↦
      iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v))
        (Set.Ici 0) t) := by
    intro t ht
    rw [show (fun v ↦ iteratedDerivWithin j (fun s ↦
        kacFlow p R hR s v * Real.log (kacFlow p R hR s v)) (Set.Ici 0) t) =
        fun v ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          iteratedDerivWithin i (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
          iteratedDerivWithin (j - i) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t
      from funext (heq t ht.1)]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_const.mul
      (continuous_iteratedDerivWithin_kacFlow p R hR hp0.le hp1 i ht.1)).mul
      (continuous_iteratedDerivWithin_log_kacFlow hR hp0 hp1 (j - i) ht.1)
  refine ⟨hcont, ?_⟩
  choose Cg hCg0 hCg using fun i ↦ kacFlow_log_iteratedDerivWithin_le hR hp0 hp1 (j - i) hT₀
  let C : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * ((i.factorial : ℝ) * (2 : ℝ) ^ i * Real.sqrt R) * Cg i
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (by positivity)) (hCg0 i), fun t ht v ↦ ?_⟩
  rw [heq t ht.1 v]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) *
          iteratedDerivWithin i (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t *
          iteratedDerivWithin (j - i) (fun s ↦ Real.log (kacFlow p R hR s v)) (Set.Ici 0) t|
      ≤ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * ((i.factorial : ℝ) * (2 : ℝ) ^ i *
          Real.sqrt R) * Cg i) * (1 + v ^ 2) * isotropicGaussianPDF R v := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : |iteratedDerivWithin i (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t| ≤
            (i.factorial : ℝ) * (2 : ℝ) ^ i * Real.sqrt R * isotropicGaussianPDF R v := by
          simpa [Real.norm_eq_abs, mul_assoc] using
            kacFlow_norm_iteratedDerivWithin_time_le hR hp0.le hp1 i ht.1 v
        have h2 := hCg i t ht v
        have h3 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (j.choose i))
        rw [mul_assoc]
        refine h4.trans_eq ?_
        ring
    _ = C * (1 + v ^ 2) * isotropicGaussianPDF R v := by
        simp_rw [← Finset.sum_mul, C]

/-- Integrability of $C (1 + v^2) M_R(v)$ on $\mathbb{R}$. -/
theorem integrable_one_add_sq_mul_gaussian (C R : ℝ) :
    Integrable (fun v : ℝ ↦ C * (1 + v ^ 2) * isotropicGaussianPDF R v) volume := by
  have heq : (fun v : ℝ ↦ C * (1 + v ^ 2) * isotropicGaussianPDF R v) =
      fun v ↦ C * (isotropicGaussianPDF R v + ‖v‖ ^ 2 * isotropicGaussianPDF R v) := by
    ext v
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  exact ((integrable_isotropicGaussianPDF R).add
    (integrable_norm_sq_mul_isotropicGaussianPDF R)).const_mul C

/-- Smoothness of Shannon differential entropy $t \mapsto H(f(t))$ on $[0, \infty)$ along the Kac
flow starting from $f_R$ (`lem:flow`). -/
theorem shannonDiffEntropy_kacFlow_contDiffOn {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ContDiffOn ℝ ∞ (fun t ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR t))
      (Set.Ici 0) := by
  have hint : ∀ (k : ℕ) (T₀ : ℝ), 0 < T₀ → ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ t ∈ Set.Icc 0 T₀,
        Integrable (fun v ↦ iteratedDerivWithin k
          (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v)) (Set.Ici 0) t) volume ∧
        ∀ v : ℝ, |iteratedDerivWithin k
          (fun s ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v)) (Set.Ici 0) t| ≤ B v := by
    intro k T₀ hT₀
    obtain ⟨hcont, C, _, hbd⟩ := kacFlow_mul_log_iteratedDerivWithin_data hR hp0 hp1 k hT₀.le
    refine ⟨fun v ↦ C * (1 + v ^ 2) * isotropicGaussianPDF R v,
      integrable_one_add_sq_mul_gaussian C R, fun t ht ↦ ⟨?_, hbd t ht⟩⟩
    exact (integrable_one_add_sq_mul_gaussian C R).mono' (hcont t ht).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa only [Real.norm_eq_abs] using hbd t ht v)
  have hsmooth : ∀ v : ℝ,
      ContDiffOn ℝ ∞ (fun t ↦ kacFlow p R hR t v * Real.log (kacFlow p R hR t v)) (Set.Ici 0) :=
    fun v ↦ (kacFlow_contDiffOn_time p R hR hp0.le hp1 v).mul
      ((kacFlow_contDiffOn_time p R hR hp0.le hp1 v).log
        fun s hs ↦ (kacFlow_pos hR hp0 hp1 hs v).ne')
  have hneg := (contDiffOn_integral_of_dominated_on_Ici hsmooth hint).neg
  simpa only [InformationTheory.shannonDiffEntropy_def] using hneg

/-- Integrability of $f(t, v) \log f(t, v)$ on $\mathbb{R}$ for $0 < p \le 1$, $R \ge 1$,
$t \ge 0$. -/
theorem integrable_kacFlow_mul_log {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun v : ℝ ↦ kacFlow p R hR t v * Real.log (kacFlow p R hR t v)) volume := by
  obtain ⟨hcont, C, _, hbd⟩ := kacFlow_mul_log_iteratedDerivWithin_data hR hp0 hp1 0 ht
  refine (integrable_one_add_sq_mul_gaussian C R).mono'
    (hcont t ⟨ht, le_rfl⟩).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  simpa only [Real.norm_eq_abs, iteratedDerivWithin_zero] using hbd t ⟨ht, le_rfl⟩ v

/-- Integrability of the Kac collision operator $Q(f(t), f(t))$ on $\mathbb{R}$ for $0 \le p \le 1$,
$R \ge 1$, $t \ge 0$. -/
theorem integrable_kacCollision_kacFlow {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) volume := by
  have hprob := kacFlow_isProbabilityDensity hR hp0 hp1 ht
  exact ((integrable_kacGain hprob.integrable hprob.integrable).sub hprob.integrable).congr
    (ae_of_all _ fun v ↦ (kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v).symm)

private theorem integral_kacCollision_eq_zero_of_integrable {g h : ℝ → ℝ}
    (hgm : Measurable g) (hhm : Measurable h) (hg : Integrable g volume)
    (hh : Integrable h volume) :
    ∫ v : ℝ, kacCollision g h v = 0 := by
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μθ := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.1 * h p.2 * (1 : ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using hg.mul_prod hh
  have hint₁ : Integrable (fun z : ℝ × ℝ × ℝ ↦
      g z.2.1 * h z.2.2 * (1 : ℝ)) (μθ.prod volume) := hprod.comp_snd μθ
  have hw := integral_kacCollision_mul hgm hhm measurable_const hprod hint₁
  simpa only [mul_one, sub_self, mul_zero, integral_zero, angularAvg_zero] using hw

/-- Mass conservation along the collision term: $\int_{\mathbb{R}} Q(f(t), f(t))(v)\,dv = 0$. -/
theorem integral_kacCollision_kacFlow_eq_zero {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v = 0 :=
  have hprob := kacFlow_isProbabilityDensity hR hp0 hp1 ht
  have hcont := kacFlow_continuous_space hR hp0 hp1 ht
  integral_kacCollision_eq_zero_of_integrable hcont.measurable hcont.measurable
    hprob.integrable hprob.integrable

/-- Pointwise Gaussian upper bound on the Kac collision term along `kacFlow`. -/
theorem kacCollision_kacFlow_abs_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    |kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v| ≤
      2 * Real.sqrt R * isotropicGaussianPDF R v := by
  have hderiv := (kacFlow_hasDerivWithinAt hR hp0 hp1 ht v).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  rw [← iteratedDerivWithin_one] at hderiv
  rw [← hderiv]
  simpa only [Real.norm_eq_abs, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_assoc] using
    kacFlow_norm_iteratedDerivWithin_time_le hR hp0 hp1 1 ht v

/-- Spatial continuity of the Kac collision term along `kacFlow`. -/
theorem continuous_kacCollision_kacFlow {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) := by
  have heq : kacCollision (kacFlow p R hR t) (kacFlow p R hR t) =
      fun v ↦ (kacTempBilinear R (kacMeasureFlow p R hR t)
        (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t).toContinuousMapDual
        (gaussianTempMap R v) := by
    ext v
    rw [kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v,
      ← kacTempBilinear_kacMeasureFlow_gaussian hR hp0 hp1 ht v, kacFlow_apply,
      ← evalTempCLM_apply, ← evalTempCLM_apply, ← map_sub, evalTempCLM_apply]
  rw [heq]
  exact ((kacTempBilinear R (kacMeasureFlow p R hR t)
    (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t).toContinuousMapDual.continuous).comp
    (continuous_gaussianTempMap R)

/-- Integrability of $Q(f(t), f(t))(v) \log f(t, v)$ on $\mathbb{R}$ for $0 < p \le 1$,
$R \ge 1$, $t \ge 0$. -/
theorem integrable_kacCollision_kacFlow_mul_log {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v : ℝ ↦
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
        Real.log (kacFlow p R hR t v)) volume := by
  obtain ⟨C, hC0, hlog⟩ := kacFlow_log_abs_le hR hp0 hp1 ht
  have hcont : Continuous (fun v : ℝ ↦
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v * Real.log (kacFlow p R hR t v)) :=
    (continuous_kacCollision_kacFlow hR hp0.le hp1 ht).mul
      ((kacFlow_continuous_space hR hp0.le hp1 ht).log
        fun v ↦ (kacFlow_pos hR hp0 hp1 ht v).ne')
  refine (integrable_one_add_sq_mul_gaussian (2 * Real.sqrt R * C) R).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := kacCollision_kacFlow_abs_le hR hp0.le hp1 ht v
  have h2 := hlog t ⟨ht, le_rfl⟩ v
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by positivity)
    (isotropicGaussianPDF_nonneg _ _))
  exact h3.trans_eq (by ring)

/-- Entropy production identity along the Kac flow:
$\frac{\mathrm{d}}{\mathrm{d}t} H(f(t)) = D(f(t))$ (`eq:entropy`, L63). -/
theorem shannonDiffEntropy_kacFlow_hasDerivWithinAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s))
      (kacEntropyProd (kacFlow p R hR t)) (Set.Ici 0) t := by
  set T₀ := t + 1
  obtain ⟨_, C, _, hbd1⟩ :=
    kacFlow_mul_log_iteratedDerivWithin_data hR hp0 hp1 1 (T₀ := T₀) (by linarith)
  have hderiv_pt (v : ℝ) (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) :
      HasDerivWithinAt (fun r ↦ kacFlow p R hR r v * Real.log (kacFlow p R hR r v))
        (kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v * Real.log (kacFlow p R hR s v) +
          kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v)
        (Set.Ici 0) s := by
    have hf := kacFlow_hasDerivWithinAt hR hp0.le hp1 hs.1 v
    have hlog := hf.log (kacFlow_pos hR hp0 hp1 hs.1 v).ne'
    have hmul := hf.mul hlog
    rwa [mul_div_cancel₀ _ (kacFlow_pos hR hp0 hp1 hs.1 v).ne'] at hmul
  have hG'_eq (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) (v : ℝ) :
      iteratedDerivWithin 1 (fun r ↦ kacFlow p R hR r v * Real.log (kacFlow p R hR r v))
          (Set.Ici 0) s =
        kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v * Real.log (kacFlow p R hR s v) +
          kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v := by
    rw [iteratedDerivWithin_one]
    exact (hderiv_pt v s hs).derivWithin ((uniqueDiffOn_Ici 0) s hs.1)
  have hG_meas (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) :
      AEStronglyMeasurable (fun v ↦ kacFlow p R hR s v * Real.log (kacFlow p R hR s v)) volume :=
    (integrable_kacFlow_mul_log hR hp0 hp1 hs.1).aestronglyMeasurable
  have hB_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) (v : ℝ) :
      |kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v * Real.log (kacFlow p R hR s v) +
        kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v| ≤
      C * (1 + v ^ 2) * isotropicGaussianPDF R v := by
    rw [← hG'_eq s hs v]
    exact hbd1 s hs v
  have hint_deriv := hasDerivWithinAt_integral_of_dominated_on_Ici ht (lt_add_one t) hG_meas
    (integrable_kacFlow_mul_log hR hp0 hp1 ht)
    (integrable_one_add_sq_mul_gaussian C R) hB_bound hderiv_pt
  have hval : -(∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
        Real.log (kacFlow p R hR t v) +
        kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v) =
      kacEntropyProd (kacFlow p R hR t) := by
    rw [integral_add (integrable_kacCollision_kacFlow_mul_log hR hp0 hp1 ht)
      (integrable_kacCollision_kacFlow hR hp0.le hp1 ht),
      integral_kacCollision_kacFlow_eq_zero hR hp0.le hp1 ht, add_zero, kacEntropyProd_apply]
  have hfun_eq : (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s)) =
      fun s ↦ -∫ v : ℝ, kacFlow p R hR s v * Real.log (kacFlow p R hR s v) :=
    funext fun s ↦ InformationTheory.shannonDiffEntropy_def _
  rw [hfun_eq, ← hval]
  exact hint_deriv.neg

/-- Nonnegativity of entropy production along the Kac flow: $D(f(t)) \ge 0$ (`eq:h-theorem`). -/
theorem kacEntropyProd_kacFlow_nonneg {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kacEntropyProd (kacFlow p R hR t) := by
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μθ := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f := kacFlow p R hR t
  obtain ⟨C, hC0, hlog⟩ := kacFlow_log_abs_le hR hp0 hp1 ht
  have hf_int : Integrable (fun v ↦ (1 + v ^ 2) * isotropicGaussianPDF R v) volume := by
    simpa only [one_mul] using integrable_one_add_sq_mul_gaussian 1 R
  have hf_bound (v : ℝ) : |f v| ≤ Real.sqrt R * isotropicGaussianPDF R v := by
    rw [abs_of_nonneg (kacFlow_pos hR hp0 hp1 ht v).le]
    exact kacFlow_upper_bound hR hp0.le hp1 ht v
  have hint₀ : Integrable (fun q : ℝ × ℝ ↦ f q.1 * f q.2 * Real.log (f q.1)) volume := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ f q.1 * f q.2 * Real.log (f q.1)) :=
      (((kacFlow_continuous_space hR hp0.le hp1 ht).comp continuous_fst).mul
        ((kacFlow_continuous_space hR hp0.le hp1 ht).comp continuous_snd)).mul
        (((kacFlow_continuous_space hR hp0.le hp1 ht).comp continuous_fst).log
          fun q ↦ (kacFlow_pos hR hp0 hp1 ht q.1).ne')
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        (R * C) * ((1 + q.1 ^ 2) * isotropicGaussianPDF R q.1) *
          isotropicGaussianPDF R q.2) volume := by
      rw [Measure.volume_eq_prod]
      exact (hf_int.const_mul (R * C)).mul_prod (integrable_isotropicGaussianPDF R)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨v, vStar⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := mul_le_mul (hf_bound v) (hf_bound vStar) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))
    have h2 := mul_le_mul h1 (hlog t ⟨ht, le_rfl⟩ v) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))
        (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _)))
    refine h2.trans_eq ?_
    have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    calc Real.sqrt R * isotropicGaussianPDF R v * (Real.sqrt R * isotropicGaussianPDF R vStar) *
          (C * (1 + v ^ 2))
        = (Real.sqrt R * Real.sqrt R * C) * ((1 + v ^ 2) * isotropicGaussianPDF R v) *
            isotropicGaussianPDF R vStar := by ring
      _ = _ := by rw [hsq]
  have hint₁ : Integrable (fun z : ℝ × ℝ × ℝ ↦
      f z.2.1 * f z.2.2 * Real.log (f (kacVel' z.2.1 z.2.2 z.1))) (μθ.prod volume) := by
    have hcont : Continuous (fun z : ℝ × ℝ × ℝ ↦
        f z.2.1 * f z.2.2 * Real.log (f (kacVel' z.2.1 z.2.2 z.1))) := by
      have hk : Continuous (fun z : ℝ × ℝ × ℝ ↦ kacVel' z.2.1 z.2.2 z.1) := by
        simp_rw [kacVel'_def]; fun_prop
      exact (((kacFlow_continuous_space hR hp0.le hp1 ht).comp
          (continuous_fst.comp continuous_snd)).mul
        ((kacFlow_continuous_space hR hp0.le hp1 ht).comp
          (continuous_snd.comp continuous_snd))).mul
        (((kacFlow_continuous_space hR hp0.le hp1 ht).comp hk).log
          fun z ↦ (kacFlow_pos hR hp0 hp1 ht _).ne')
    have hdom_v : Integrable (fun q : ℝ × ℝ ↦
        (R * C) * (((1 + q.1 ^ 2) * isotropicGaussianPDF R q.1) * isotropicGaussianPDF R q.2 +
          isotropicGaussianPDF R q.1 * ((1 + q.2 ^ 2) * isotropicGaussianPDF R q.2))) volume := by
      rw [Measure.volume_eq_prod]
      exact ((hf_int.mul_prod (integrable_isotropicGaussianPDF R)).add
        ((integrable_isotropicGaussianPDF R).mul_prod hf_int)).const_mul (R * C)
    refine (hdom_v.comp_snd μθ).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun ⟨θ, v, vStar⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hvel : kacVel' v vStar θ ^ 2 ≤ v ^ 2 + vStar ^ 2 := by
      linarith [kacVel'_sq_add_kacVelStar'_sq v vStar θ, sq_nonneg (kacVelStar' v vStar θ)]
    have hlogv : |Real.log (f (kacVel' v vStar θ))| ≤ C * ((1 + v ^ 2) + (1 + vStar ^ 2)) :=
      (hlog t ⟨ht, le_rfl⟩ _).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    have h1 := mul_le_mul (hf_bound v) (hf_bound vStar) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))
    have h2 := mul_le_mul h1 hlogv (abs_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))
        (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _)))
    refine h2.trans_eq ?_
    have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    calc Real.sqrt R * isotropicGaussianPDF R v * (Real.sqrt R * isotropicGaussianPDF R vStar) *
          (C * (1 + v ^ 2 + (1 + vStar ^ 2)))
        = (Real.sqrt R * Real.sqrt R * C) *
            (((1 + v ^ 2) * isotropicGaussianPDF R v) * isotropicGaussianPDF R vStar +
              isotropicGaussianPDF R v * ((1 + vStar ^ 2) * isotropicGaussianPDF R vStar)) := by
          ring
      _ = _ := by rw [hsq]
  exact kacEntropyProd_nonneg (kacFlow_continuous_space hR hp0.le hp1 ht).measurable
    (kacFlow_pos hR hp0 hp1 ht) hint₀ hint₁



/-! ### 3. A.e. congruence, mild-solution invariance, and dilation invariance -/

/-- Almost-everywhere congruence of Shannon differential entropy on $\mathbb{R}$. -/
theorem shannonDiffEntropy_congr_ae {g f : ℝ → ℝ} (h : g =ᵐ[volume] f) :
    InformationTheory.shannonDiffEntropy g = InformationTheory.shannonDiffEntropy f := by
  rw [InformationTheory.shannonDiffEntropy_def, InformationTheory.shannonDiffEntropy_def]
  congr 1
  exact integral_congr_ae (h.mono fun _ hv ↦ by dsimp only; rw [hv])

/-- Almost-everywhere invariance of the Kac collision operator `kacCollision`. -/
theorem kacCollision_ae_eq_of_ae_eq {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume] g₂) (hh : h₁ =ᵐ[volume] h₂) :
    kacCollision g₁ h₁ =ᵐ[volume] kacCollision g₂ h₂ := by
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μθ := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨N₁, hN₁s, hN₁m, hN₁v⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  obtain ⟨N₂, hN₂s, hN₂m, hN₂v⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let N := N₁ ∪ N₂
  have hNm : MeasurableSet N := hN₁m.union hN₂m
  have hNv : volume N = 0 := measure_union_null hN₁v hN₂v
  have hk_vel1 : Measurable (fun z : ℝ × ℝ × ℝ ↦ kacVel' z.2.1 z.2.2 z.1) :=
    Continuous.measurable (by simp_rw [kacVel'_def]; fun_prop)
  have hk_vel2 : Measurable (fun z : ℝ × ℝ × ℝ ↦ kacVelStar' z.2.1 z.2.2 z.1) :=
    Continuous.measurable (by simp_rw [kacVelStar'_def]; fun_prop)
  let swapAssoc : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (.refl ℝ)).trans MeasurableEquiv.prodAssoc)
  have hmp_swap : MeasurePreserving swapAssoc
      (volume.prod (μθ.prod volume)) (μθ.prod (volume.prod volume)) :=
    (measurePreserving_prodAssoc μθ volume volume).comp
      ((Measure.measurePreserving_swap.prod (.id volume)).comp
        (measurePreserving_prodAssoc volume μθ volume).symm)
  let S := {z : ℝ × ℝ × ℝ | kacVel' z.2.1 z.2.2 z.1 ∈ N ∨ kacVelStar' z.2.1 z.2.2 z.1 ∈ N}
  have hS : MeasurableSet S := (hNm.preimage hk_vel1).union (hNm.preimage hk_vel2)
  have hae : ∀ᵐ x ∂(volume.prod (μθ.prod volume)), x ∉ swapAssoc ⁻¹' S := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq,
      hmp_swap.measure_preimage hS.nullMeasurableSet, ← Measure.volume_eq_prod,
      Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun θ ↦ ?_); dsimp only [Pi.zero_apply]
    rw [show Prod.mk θ ⁻¹' S = (kacRotEquiv θ) ⁻¹' (N ×ˢ univ ∪ univ ×ˢ N) by ext p; simp [S,
      kacRotEquiv_apply], (measurePreserving_kacRot θ).measure_preimage ((hNm.prod .univ).union
      (MeasurableSet.univ.prod hNm)).nullMeasurableSet]
    exact le_zero_iff.mp ((measure_union_le _ _).trans (by simp [Measure.volume_eq_prod, hNv]))
  have hrot_ae : ∀ᵐ v ∂volume, ∀ᵐ θ ∂μθ,
      ∀ᵐ vStar ∂volume, kacVel' v vStar θ ∉ N ∧ kacVelStar' v vStar θ ∉ N :=
    (Measure.ae_ae_of_ae_prod hae).mono fun _ hv ↦ (Measure.ae_ae_of_ae_prod hv).mono
      fun _ hθ ↦ hθ.mono fun _ hvs ↦ not_or.mp hvs
  filter_upwards [hg, hrot_ae] with v hv hgrot
  rw [kacCollision_apply, kacCollision_apply, angularAvg_apply, angularAvg_apply]; congr 1
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine integral_congr_ae (hgrot.mono fun θ hθ ↦ integral_congr_ae ?_)
  filter_upwards [hθ, hh] with vStar hvs hvStar
  rw [hv, hvStar, not_not.mp fun h ↦ hvs.1 (.inl (hN₁s h)),
    not_not.mp fun h ↦ hvs.2 (.inr (hN₂s h))]

/-- Almost-everywhere congruence of the Kac entropy production functional `kacEntropyProd`. -/
theorem kacEntropyProd_congr_ae {g f : ℝ → ℝ} (h : g =ᵐ[volume] f) :
    kacEntropyProd g = kacEntropyProd f := by
  rw [kacEntropyProd_apply, kacEntropyProd_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [kacCollision_ae_eq_of_ae_eq h h, h] with v hQ hv
  rw [hQ, hv]

/-- Equality of entropy production along any probability-density mild solution starting from
$f_R$ and along `kacFlow` (`lem:flow`). -/
theorem kacEntropyProd_eq_of_isKacMildSolution {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ → ℝ} (hg : IsKacMildSolution (twoTempMixture p R) g)
    (hprob : ∀ t ≥ 0, InformationTheory.IsProbabilityDensity (g t)) :
    ∀ t ≥ 0, kacEntropyProd (g t) = kacEntropyProd (kacFlow p R hR t) := fun t ht ↦
  kacEntropyProd_congr_ae (kacFlow_eq_ae_of_isKacMildSolution hR hp0 hp1 hg hprob t ht)

/-- Equality of Shannon differential entropy along any probability-density mild solution starting
from $f_R$ and along `kacFlow` (`lem:flow`). -/
theorem shannonDiffEntropy_eq_of_isKacMildSolution {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ → ℝ} (hg : IsKacMildSolution (twoTempMixture p R) g)
    (hprob : ∀ t ≥ 0, InformationTheory.IsProbabilityDensity (g t)) :
    ∀ t ≥ 0, InformationTheory.shannonDiffEntropy (g t) =
      InformationTheory.shannonDiffEntropy (kacFlow p R hR t) := fun t ht ↦
  shannonDiffEntropy_congr_ae (kacFlow_eq_ae_of_isKacMildSolution hR hp0 hp1 hg hprob t ht)

/-- Equality of the entropy-production derivative $\dot{D}$ along any probability-density mild
solution starting from $f_R$ and along `kacFlow` (`lem:flow`). -/
theorem kacEntropyProdDeriv_eq_of_isKacMildSolution {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ → ℝ} (hg : IsKacMildSolution (twoTempMixture p R) g)
    (hprob : ∀ t ≥ 0, InformationTheory.IsProbabilityDensity (g t)) :
    ∀ t ≥ 0, kacEntropyProdDeriv g t = kacEntropyProdDeriv (kacFlow p R hR) t := by
  intro t ht
  rw [kacEntropyProdDeriv_apply, kacEntropyProdDeriv_apply]
  have heq : Set.EqOn (fun s ↦ kacEntropyProd (g s)) (fun s ↦ kacEntropyProd (kacFlow p R hR s))
      (Set.Ici 0) :=
    kacEntropyProd_eq_of_isKacMildSolution hR hp0 hp1 hg hprob
  exact derivWithin_congr heq (heq ht)

/-- Scaling invariance of the entropy-production time derivative under mass-preserving spatial
dilation ($\lambda > 0$, lines 125–132). -/
theorem kacEntropyProdDeriv_dilateDensity {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ → ℝ}
    (hf_pos : ∀ s ≥ 0, ∀ v : ℝ, 0 < f s v)
    (hQ_int : ∀ s ≥ 0, Integrable (kacCollision (f s) (f s)) volume)
    (hQ_mass : ∀ s ≥ 0, ∫ v : ℝ, kacCollision (f s) (f s) v = 0)
    (hQlog_int : ∀ s ≥ 0,
      Integrable (fun v : ℝ ↦ kacCollision (f s) (f s) v * Real.log (f s v)) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    kacEntropyProdDeriv (fun s ↦ InformationTheory.dilateDensity lam (f s)) t =
      kacEntropyProdDeriv f t := by
  rw [kacEntropyProdDeriv_apply, kacEntropyProdDeriv_apply]
  have heq : Set.EqOn (fun s ↦ kacEntropyProd (InformationTheory.dilateDensity lam (f s)))
      (fun s ↦ kacEntropyProd (f s)) (Set.Ici 0) := fun s hs ↦
    kacEntropyProd_dilateDensity hlam (hf_pos s hs) (hQ_int s hs) (hQ_mass s hs) (hQlog_int s hs)
  exact derivWithin_congr heq (heq ht)

/-- Scaling invariance of the entropy-production time derivative along `kacFlow` under
mass-preserving spatial dilation ($\lambda > 0$, lines 125–132). -/
theorem kacEntropyProdDeriv_dilateDensity_kacFlow {p R lam : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    kacEntropyProdDeriv (fun s ↦ InformationTheory.dilateDensity lam (kacFlow p R hR s)) t =
      kacEntropyProdDeriv (kacFlow p R hR) t :=
  kacEntropyProdDeriv_dilateDensity hlam
    (fun _ hs ↦ kacFlow_pos hR hp0 hp1 hs)
    (fun _ hs ↦ integrable_kacCollision_kacFlow hR hp0.le hp1 hs)
    (fun _ hs ↦ integral_kacCollision_kacFlow_eq_zero hR hp0.le hp1 hs)
    (fun _ hs ↦ integrable_kacCollision_kacFlow_mul_log hR hp0 hp1 hs)
    ht

end Papers.arxiv_2609_06290

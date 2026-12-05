module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Papers.arxiv_2604_25668.HolderBounds
public import Papers.arxiv_2604_25668.Calibration
public import Papers.arxiv_2604_25668.UpperBoundError
public import Papers.arxiv_2604_25668.UpperBoundSignal

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Minimax Upper Bound and Sharp Adaptivity of the Multiscale Volatility Test

Establishes nonemptiness of smooth local alternatives via `ContDiffBump`, uniform rate-adaptivity
over compact parameter rectangles `(β, L) ∈ [β₁, β₂] × [L₁, L₂]`, sharp adaptivity over
`L ∈ [L₁, L₂]` for `0 < β ≤ 1` with `optKernel β` and optimal constant `optConst β L`, and the
minimax upper-bound theorems (Theorems 3.4 and 3.5).

## Main declarations

* `Papers.«arxiv-2604.25668».exists_upperBound_alternative_uniform`,
  `Papers.«arxiv-2604.25668».exists_upperBound_alternative`: smooth `ContDiffBump` witnesses.
* `Papers.«arxiv-2604.25668».thm_adaptivity_rate_forall`, `thm_adaptivity_rate`,
  `thm_adaptivity_rate_holderClass`: uniform rate-adaptivity over compact Hölder rectangles.
* `Papers.«arxiv-2604.25668».thm_adaptivity_sharp_forall`, `thm_adaptivity_sharp`,
  `thm_adaptivity_sharp_holderClass`: sharp adaptivity in `L ∈ Icc L₁ L₂` for `0 < β ≤ 1`.
* `Papers.«arxiv-2604.25668».thm_upper_bound_forall`, `thm_upper_bound`,
  `thm_upper_bound_holderClass`, `thm_upper_bound_sharp_forall`, `thm_upper_bound_sharp`,
  `thm_upper_bound_sharp_holderClass`: minimax upper-bound theorems (Theorem 3.4).

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Theorem 3.4 (`\label{thm:upper_bound}`, L404–408),
  Theorem 3.5 (`\label{thm:adaptivity}`, L414–419), and Section 4.3 (L826–997).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Nonemptiness of alternative sets via `ContDiffBump` -/

private lemma iteratedDeriv_eq_zero_of_eventually_zero {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, f y = 0) : iteratedDeriv m f x = 0 := by
  induction m generalizing x with
  | zero => simpa [iteratedDeriv_zero] using hf.self_of_nhds
  | succ m ih =>
    rw [iteratedDeriv_succ]; obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hf
    have hm : iteratedDeriv m f =ᶠ[𝓝 x] fun _ ↦ 0 :=
      eventually_nhds_iff.mpr ⟨U, fun y hy ↦
        ih (eventually_nhds_iff.mpr ⟨U, hU_sub, hU_open, hy⟩), hU_open, hxU⟩
    rw [hm.deriv_eq]; simp

/-- Explicit smooth `ContDiffBump` witness belonging simultaneously to `HolderClass β L` and
satisfying `(1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ` uniformly over
`(β, L) ∈ Icc β₁ β₂ ×ˢ Icc L₁ L₂` for all sufficiently large `n`. -/
theorem exists_upperBound_alternative_uniform {β₁ β₂ L₁ L₂ J₁ J₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (c : ℝ) {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
      (∀ β ∈ Icc β₁ β₂, ∀ L ∈ Icc L₁ L₂,
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L) ∧
      ∀ᶠ n : ℕ in atTop, ∀ β ∈ Icc β₁ β₂,
        (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ := by
  have hβ_le : β₁ ≤ β₂ := hβ₁₂; have hL_le : L₁ ≤ L₂ := hL₁₂
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let R₀ := min (J₁ / 2) ((1 - J₂) / 2)
  have hR₀_pos : 0 < R₀ := lt_min (by positivity) (by linarith)
  have hR₀_sub : Icc (J₁ - R₀) (J₁ + R₀) ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left (J₁ / 2) ((1 - J₂) / 2)],
     by linarith [hs.2, min_le_right (J₁ / 2) ((1 - J₂) / 2)]⟩
  have h2R₀_le : 2 * R₀ ≤ 1 / 2 := by
    linarith [min_le_left (J₁ / 2) ((1 - J₂) / 2), min_le_right (J₁ / 2) ((1 - J₂) / 2)]
  let φ : ℝ → ℝ := fun s ↦ b ((s - J₁) / R₀)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (b.contDiff.of_le (mod_cast le_top)).comp ((contDiff_id.sub contDiff_const).div_const R₀)
  have hφ_zero : ∀ x, x ∉ Ioo (J₁ - R₀) (J₁ + R₀) → φ x = 0 := fun x hx ↦
    b.zero_of_le_dist <| by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR₀_pos, le_div_iff₀ hR₀_pos, one_mul]
      by_contra hlt; push Not at hlt
      exact hx (abs_lt.mp hlt |> fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
  let K₀ := Nat.ceil β₂
  have hbd_each (m : ℕ) : ∃ B ≥ 0, ∀ x : ℝ, |iteratedDeriv m φ x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hφ_cd.continuous_iteratedDeriv m (mod_cast le_top)).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)
    · have hev : ∀ᶠ y in 𝓝 x, φ y = 0 := eventually_nhds_iff.mpr
        ⟨(Icc (J₁ - R₀) (J₁ + R₀))ᶜ, fun y hy ↦ hφ_zero y fun h ↦ hy (Ioo_subset_Icc_self h),
          isClosed_Icc.isOpen_compl, fun h ↦ hx (Ioo_subset_Icc_self (hR₀_sub h))⟩
      rw [iteratedDeriv_eq_zero_of_eventually_zero hev, abs_zero]; exact le_max_right _ _
  let B : ℕ → ℝ := fun m ↦ Classical.choose (hbd_each m)
  let M_φ := 1 + ∑ m ∈ Finset.range (K₀ + 1), B m
  have hMφ_ge1 : 1 ≤ M_φ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ (Classical.choose_spec (hbd_each m)).1)
  have hφ_deriv_bd : ∀ m ≤ K₀, ∀ x : ℝ, |iteratedDeriv m φ x| ≤ M_φ := fun m hm x ↦
    (Classical.choose_spec (hbd_each m)).2 x |>.trans <|
      (Finset.single_le_sum (s := Finset.range (K₀ + 1))
        (fun j _ ↦ (Classical.choose_spec (hbd_each j)).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (by dsimp [M_φ]; linarith)
  let η := min 1 (L₁ / (2 * M_φ))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity); have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_L₁ : η * (2 * M_φ) ≤ L₁ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  let σ : ℝ → ℝ := fun s ↦ √(1 + η * φ s)
  have hσ_sq (s : ℝ) : (σ s) ^ 2 = 1 + η * φ s :=
    Real.sq_sqrt (by linarith [mul_nonneg hη_pos.le (b.nonneg : 0 ≤ φ s)])
  have hσ_cont : Continuous σ := (continuous_const.add (continuous_const.mul hφ_cd.continuous)).sqrt
  have hσ_valid : IsValidVolatility σ := isValidVolatility_iff.mpr ⟨hσ_cont.measurable,
    fun s _ ↦ Real.sqrt_pos.mpr (by linarith [mul_nonneg hη_pos.le (b.nonneg : 0 ≤ φ s)]),
    (hσ_cont.pow 2).integrableOn_Ioc⟩
  have hS_eq : unitL2Sq σ = 1 + η * ∫ s in Ioc (0 : ℝ) 1, φ s := by
    rw [unitL2Sq_def]; simp_rw [hσ_sq]
    rw [integral_add (integrableOn_const (μ := volume) (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
      (hφ_cd.continuous.integrableOn_Ioc.const_mul η), integral_const_mul]
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  have hS_ge1 : 1 ≤ unitL2Sq σ := hS_eq ▸ le_add_of_nonneg_right (mul_nonneg hη_pos.le
    (setIntegral_nonneg (μ := volume) measurableSet_Ioc fun s _ ↦ b.nonneg))
  have hS_le : unitL2Sq σ ≤ 1 + η / 2 := by
    have hmono : ∫ s in Ioc (0 : ℝ) 1, φ s ≤
        ∫ s in Ioc (0 : ℝ) 1, (Ioc (J₁ - R₀) (J₁ + R₀)).indicator (fun _ ↦ (1 : ℝ)) s :=
      setIntegral_mono_on hφ_cd.continuous.integrableOn_Ioc
        ((integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := (1 : ℝ))
          measure_Ioc_lt_top.ne).indicator measurableSet_Ioc)
        measurableSet_Ioc fun s _ ↦ by
          rw [Set.indicator_apply]; split_ifs with hs
          · exact b.le_one
          · exact le_of_eq (hφ_zero s fun h ↦ hs (Ioo_subset_Ioc_self h))
    have hvol : ∫ s in Ioc (0 : ℝ) 1, (Ioc (J₁ - R₀) (J₁ + R₀)).indicator (fun _ ↦ (1 : ℝ)) s =
        2 * R₀ := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (fun s hs ↦ Ioo_subset_Ioc_self (hR₀_sub (Ioc_subset_Icc_self hs))),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [hS_eq]
    linarith [mul_le_mul_of_nonneg_left (by linarith : ∫ s in Ioc (0 : ℝ) 1, φ s ≤ 1 / 2)
      hη_pos.le]
  have hdev_ge : η / 3 ≤ devDist (Icc J₁ J₂) σ := by
    have hφJ₁ : φ J₁ = 1 := by
      dsimp [φ]; rw [sub_self, zero_div]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hpt_J₁ : η / 3 ≤ |(σ J₁) ^ 2 / unitL2Sq σ - 1| := by
      rw [hσ_sq, hφJ₁, mul_one]; refine le_trans ?_ (le_abs_self _)
      rw [le_sub_iff_add_le, le_div_iff₀ (by linarith : 0 < unitL2Sq σ)]
      have hη2 : η ^ 2 ≤ η := by simpa [sq] using mul_le_mul_of_nonneg_left hη_le1 hη_pos.le
      linarith [mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ 1 + η / 3)]
    have hbdd : BddAbove ((fun t ↦ |(σ t) ^ 2 / unitL2Sq σ - 1|) '' Icc J₁ J₂) :=
      ⟨2, by rintro _ ⟨t, _, rfl⟩; dsimp only; rw [hσ_sq]
             have hbd0 : 0 ≤ (1 + η * φ t) / unitL2Sq σ := by have : 0 ≤ φ t := b.nonneg; positivity
             have hbd2 : (1 + η * φ t) / unitL2Sq σ ≤ 2 :=
               (div_le_iff₀ (by linarith : 0 < unitL2Sq σ)).mpr
                 (by linarith [mul_le_mul hη_le1 (b.le_one : φ t ≤ 1) b.nonneg zero_le_one, hS_ge1])
             exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [devDist_def]; exact hpt_J₁.trans (le_csSup hbdd ⟨J₁, ⟨le_rfl, hJ₁₂⟩, rfl⟩)
  refine ⟨σ, hσ_valid, fun β hβ L hL ↦ ?_, ?_⟩
  · have hβ_pos : 0 < β := hβ₁.trans_le hβ.1; have hL_pos : 0 < L := hL₁.trans_le hL.1
    have hk_lt : strictFloor β + 1 ≤ K₀ := by
      have h1 : 1 ≤ Nat.ceil β := Nat.ceil_pos.mpr hβ_pos
      have h2 : Nat.ceil β ≤ K₀ := Nat.ceil_mono hβ.2
      rw [strictFloor_def]; omega
    let S := unitL2Sq σ
    rw [show (fun s ↦ (σ s) ^ 2 / S) = fun s ↦ 1 / S + (η / S) * φ s from
        funext fun s ↦ by rw [hσ_sq]; ring, mem_holderClass_iff]
    refine ⟨(contDiff_const.add (contDiff_const.mul hφ_cd)).of_le (mod_cast le_top), fun x y ↦ ?_⟩
    have hr_pos := sub_strictFloor_pos hβ_pos; have hr_le := sub_strictFloor_le_one hβ_pos
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hr_pos.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr_pos.le, ENNReal.coe_nnreal_eq,
      Real.coe_toNNReal _ hL_pos.le, ← ENNReal.ofReal_mul hL_pos.le]
    apply ENNReal.ofReal_le_ofReal; rw [Real.dist_eq, Real.dist_eq]
    have hdiff_eq : |iteratedDeriv (strictFloor β) (fun s ↦ 1 / S + (η / S) * φ s) x -
        iteratedDeriv (strictFloor β) (fun s ↦ 1 / S + (η / S) * φ s) y| =
        (η / S) * |iteratedDeriv (strictFloor β) φ x - iteratedDeriv (strictFloor β) φ y| := by
      rcases Nat.eq_zero_or_pos (strictFloor β) with hk0 | hk0
      · simp only [hk0, iteratedDeriv_zero]
        rw [show (1 / S + (η / S) * φ x) - (1 / S + (η / S) * φ y) = (η / S) * (φ x - φ y) by
          ring, abs_mul, abs_of_nonneg (by positivity)]
      · rw [iteratedDeriv_const_add hk0, iteratedDeriv_const_add hk0,
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity)]
    have hbd1 : |iteratedDeriv (strictFloor β) φ x - iteratedDeriv (strictFloor β) φ y| ≤ 2 * M_φ :=
      (abs_sub _ _).trans ((add_le_add (hφ_deriv_bd (strictFloor β) (by omega) x)
        (hφ_deriv_bd (strictFloor β) (by omega) y)).trans_eq (two_mul M_φ).symm)
    have hbd2 : |iteratedDeriv (strictFloor β) φ x - iteratedDeriv (strictFloor β) φ y| ≤
        M_φ * |x - y| := by
      simpa [Real.norm_eq_abs, abs_sub_comm] using convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hφ_cd.differentiable_iteratedDeriv _
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) z)
        (fun z _ ↦ by rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hφ_deriv_bd _ hk_lt z)
        (mem_univ y) (mem_univ x)
    have hbd_r : |iteratedDeriv (strictFloor β) φ x - iteratedDeriv (strictFloor β) φ y| ≤
        2 * M_φ * |x - y| ^ (β - (strictFloor β : ℝ)) := by
      rcases le_or_gt |x - y| 1 with hle1 | hgt1
      · have hrpow : |x - y| ≤ |x - y| ^ (β - (strictFloor β : ℝ)) := by
          rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
          · rw [← h0, Real.zero_rpow hr_pos.ne']
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hr_le
        exact hbd2.trans ((mul_le_mul_of_nonneg_left hrpow (by linarith [hMφ_ge1])).trans
          ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans_eq (by ring)))
      · exact hbd1.trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hgt1.le hr_pos.le))
    rw [hdiff_eq]
    exact (mul_le_mul (div_le_self hη_pos.le hS_ge1) hbd_r (abs_nonneg _) hη_pos.le).trans
      ((by ring : η * (2 * M_φ * |x - y| ^ (β - (strictFloor β : ℝ))) =
        (η * (2 * M_φ)) * |x - y| ^ (β - (strictFloor β : ℝ))).trans_le
          (mul_le_mul_of_nonneg_right (hη_L₁.trans hL.1) (Real.rpow_nonneg (abs_nonneg _) _)))
  · have hlim : Tendsto (fun n : ℕ ↦ 2 * max c 0 * rateSeq β₁ n) atTop (𝓝 0) := by
      simpa using (rateSeq_tendsto_zero hβ₁).const_mul (2 * max c 0)
    filter_upwards [eventually_ge_atTop 2, hε_lim.eventually_le_const zero_lt_one,
      (tendsto_order.1 hε_lim).1 (-1) (by norm_num),
      hlim.eventually_le_const (by positivity : 0 < η / 3)] with n hn2 hε1 hε_ge hsmall β hβ
    have h1 : (1 + ε n) * c ≤ 2 * max c 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left c 0) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (le_max_right c 0))
    exact ((mul_le_mul_of_nonneg_right h1 (rateSeq_pos hn2).le).trans
      (mul_le_mul_of_nonneg_left (rateSeq_mono_beta hβ₁ hβ.1 hn2) (by positivity))).trans
      (hsmall.trans hdev_ge)

/-- Single-parameter `(β, L)` smooth `ContDiffBump` witness in `HolderClass β L` satisfying
`(1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ` eventually. -/
theorem exists_upperBound_alternative {β L J₁ J₂ : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1)
    (c : ℝ) {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      ∀ᶠ n : ℕ in atTop, (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ :=
  let ⟨σ, hσ, hhold, hev⟩ :=
    exists_upperBound_alternative_uniform hβ le_rfl hL le_rfl hJ₁ hJ₁₂ hJ₂ c hε_lim
  ⟨σ, hσ, hhold β ⟨le_rfl, le_rfl⟩ L ⟨le_rfl, le_rfl⟩, hev.mono fun _ hn ↦ hn β ⟨le_rfl, le_rfl⟩⟩

/-! ### Minimax Upper Bound and Adaptivity Theorems -/

private lemma testPower_gt_of_signal_excess {ψ σ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (hσ : IsValidVolatility σ) {C_B M_κ K_bd α z₀ δ : ℝ}
    {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ indexSet n (kernelScaleConst ψ))
    (hκ : |critValue ψ (kernelScaleConst ψ) α n| ≤ M_κ)
    (herr : (obsMeasure 0 (fun _ ↦ 1) n).real {z | K_bd < |upperErrTerm ψ σ n p z|} ≤
      C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2))
    (htail : C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2) < 1 - δ)
    (hsig : M_κ + K_bd < |upperSignalTerm ψ σ n p| -
      corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2)) :
    δ < testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n) := by
  let P₁ := obsMeasure 0 (fun _ ↦ 1) n
  let A : Set (Fin (n + 1) → ℝ) := {z | K_bd < |upperErrTerm ψ σ n p z|}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_upperErrTerm ψ σ n p))
  have hκ_le := (le_abs_self _).trans hκ
  have hsub : Aᶜ ⊆ {z | critValue ψ (kernelScaleConst ψ) α n + |upperErrTerm ψ σ n p z| +
      corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2) <
      |upperSignalTerm ψ σ n p|} := fun z hz ↦ by
    have hz' := not_lt.mp (show ¬ K_bd < |upperErrTerm ψ σ n p z| from hz)
    simp only [mem_ofPred_eq]; linarith
  have hcompl : P₁.real Aᶜ = 1 - P₁.real A := by rw [measureReal_compl hA_meas, probReal_univ]
  exact (by linarith : δ < P₁.real Aᶜ).trans_le
    ((measureReal_mono hsub).trans (upper_change_of_measure hψ hσ hp α z₀))

private lemma tendsto_sInf_one_of_eventually {S : ℕ → Set ℝ}
    (hne : ∀ᶠ n in atTop, (S n).Nonempty) (hIcc : ∀ n, ∀ y ∈ S n, y ∈ Icc (0 : ℝ) 1)
    (hgt : ∀ δ < 1, ∀ᶠ n in atTop, ∀ y ∈ S n, δ < y) :
    Tendsto (fun n ↦ sInf (S n)) atTop (𝓝 1) :=
  tendsto_order.2
    ⟨fun a ha ↦ (hne.and (hgt ((a + 1) / 2) (by linarith))).mono fun _ ⟨hne_n, hgt_n⟩ ↦
        lt_of_lt_of_le (by linarith) (le_csInf hne_n fun y hy ↦ (hgt_n y hy).le),
     fun _ hb ↦ hne.mono fun n ⟨y, hy⟩ ↦
        (csInf_le ⟨0, fun x hx ↦ (hIcc n x hx).1⟩ hy).trans_lt ((hIcc n y hy).2.trans_lt hb)⟩

private lemma err_tail_params {C_B δ : ℝ} (hC_B : 0 < C_B) (hδ : δ < 1) :
    ∃ K_bd > 0, ∃ N_B : ℕ, ∀ n ≥ N_B, C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2) < 1 - δ := by
  let η := 1 - δ; let K_bd := √(4 * C_B / η) + 1
  have hK_bd2 : C_B / K_bd ^ 2 ≤ η / 4 := by
    have h1 := (Real.sq_sqrt (by positivity : 0 ≤ 4 * C_B / η)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_le_iff₀ (by positivity : 0 < η)).mp h1]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C_B / η)
  refine ⟨K_bd, by positivity, max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : C_B / (n : ℝ) ≤ η / 4 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    have hN_le : (N₀ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left N₀ 1) hn
    linarith [(div_lt_iff₀ (by positivity : 0 < η)).mp (lt_of_lt_of_le hN₀ hN_le)]
  linarith [show C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2) = C_B / (n : ℝ) + C_B / K_bd ^ 2 by ring]

/-- Uniform rate-adaptivity (`∀` power form): for any admissible kernel `ψ` and compact rectangle
`Icc β₁ β₂ ×ˢ Icc L₁ L₂ ⊂ (0, ∞)^2`, there exists `c > 0` such that `multiscaleTest` achieves
uniform asymptotic power `1` over `(β, L) ∈ Icc β₁ β₂ ×ˢ Icc L₁ L₂`. -/
theorem thm_adaptivity_rate_forall {β₁ β₂ L₁ L₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ (z₀ δ : ℝ), δ < 1 →
        ∀ᶠ n : ℕ in atTop, ∀ (β L : ℝ), β ∈ Icc β₁ β₂ → L ∈ Icc L₁ L₂ →
          ∀ σ : ℝ → ℝ, IsValidVolatility σ →
            (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
            (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
            δ < testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n) := by
  obtain ⟨c, hc_pos, hsig_gen⟩ :=
    upperSignalTerm_sub_corrTerm_tendsto_general hβ₁ hβ₁₂ hL₁ hL₁₂ hψ hε_pos hε_lim hε_log
  obtain ⟨C_B, hC_B, herr_unif⟩ := upperErrTerm_tail_uniform hβ₁ hβ₁₂ hL₁ hL₁₂
  refine ⟨c, hc_pos, fun {J₁ J₂ α} hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ δ hδ ↦ ?_⟩
  obtain ⟨M_κ, _, hκ⟩ := critValue_bdd hψ hα0 hα1
  obtain ⟨K_bd, hK_bd, N_B, htail⟩ := err_tail_params hC_B hδ
  filter_upwards [eventually_ge_atTop N_B, hsig_gen hJ₁ hJ₁₂ hJ₂ (M_κ + K_bd)] with
    n hnB hsig β L hβ hL σ hσ h_hold hdev
  obtain ⟨p, hp, hsig_p⟩ := hsig β L hβ hL σ hσ h_hold hdev
  exact testPower_gt_of_signal_excess hψ hσ hp (hκ n)
    (herr_unif β L hβ hL ψ hψ σ hσ h_hold n p hp K_bd hK_bd) (htail n hnB) hsig_p

private lemma adaptivity_rate_sInf_aux {β₁ β₂ L₁ L₂ J₁ J₂ α : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) {ψ : ℝ → ℝ}
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) {c z₀ : ℝ}
    (hforall : ∀ δ < 1, ∀ᶠ n : ℕ in atTop, ∀ (β L : ℝ), β ∈ Icc β₁ β₂ → L ∈ Icc L₁ L₂ →
      ∀ σ : ℝ → ℝ, IsValidVolatility σ →
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
        (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
        δ < testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n))
    (F : ℝ → ℝ → (ℝ → ℝ) → Prop)
    (hF_on : ∀ β L σ, F β L σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1))
    (hF_mem : ∀ β L σ, (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L → F β L σ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ β ∈ Icc β₁ β₂, ∃ L ∈ Icc L₁ L₂,
      ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧ F β L σ ∧
        (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
        p = testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n)})
      atTop (𝓝 1) := by
  obtain ⟨σ₀, hσ₀, hhold₀, hev₀⟩ :=
    exists_upperBound_alternative_uniform hβ₁ hβ₁₂ hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂ c hε_lim
  refine tendsto_sInf_one_of_eventually (hev₀.mono fun n hn ↦ ⟨_, β₁, ⟨le_rfl, hβ₁₂⟩, L₁,
    ⟨le_rfl, hL₁₂⟩, σ₀, hσ₀, hF_mem β₁ L₁ σ₀ (hhold₀ β₁ ⟨le_rfl, hβ₁₂⟩ L₁ ⟨le_rfl, hL₁₂⟩),
    hn β₁ ⟨le_rfl, hβ₁₂⟩, rfl⟩)
    (by rintro n _ ⟨_, _, _, _, _, _, _, _, rfl⟩
        exact (isRandomizedTest_multiscaleTest ψ (kernelScaleConst ψ) α n).testPower_mem_Icc _)
    fun δ hδ ↦ (hforall δ hδ).mono fun n hn y ⟨β, hβ, L, hL, σ, hσ, hF, hdev, heq⟩ ↦
      heq ▸ hn β L hβ hL σ hσ (hF_on β L σ hF) hdev

/-- Uniform rate-adaptivity over compact Hölder rectangles (`HolderClassOn` infimum form). -/
theorem thm_adaptivity_rate {β₁ β₂ L₁ L₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ z₀ : ℝ, Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ β ∈ Icc β₁ β₂, ∃ L ∈ Icc L₁ L₂,
        ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) ∧
          (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
          p = testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n)})
        atTop (𝓝 1) :=
  let ⟨c, hc, hf⟩ := thm_adaptivity_rate_forall hβ₁ hβ₁₂ hL₁ hL₁₂ hψ hε_pos hε_lim hε_log
  ⟨c, hc, fun hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ ↦ adaptivity_rate_sInf_aux hβ₁ hβ₁₂ hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂
    hε_lim (hf hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀) _ (fun _ _ _ h ↦ h)
    (fun _ _ _ h ↦ holderClass_subset_holderClassOn_Icc zero_lt_one h)⟩

/-- Uniform rate-adaptivity over compact Hölder rectangles (`HolderClass` infimum form). -/
theorem thm_adaptivity_rate_holderClass {β₁ β₂ L₁ L₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ z₀ : ℝ, Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ β ∈ Icc β₁ β₂, ∃ L ∈ Icc L₁ L₂,
        ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
          (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
          p = testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n)})
        atTop (𝓝 1) :=
  let ⟨c, hc, hf⟩ := thm_adaptivity_rate_forall hβ₁ hβ₁₂ hL₁ hL₁₂ hψ hε_pos hε_lim hε_log
  ⟨c, hc, fun hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ ↦ adaptivity_rate_sInf_aux hβ₁ hβ₁₂ hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂
    hε_lim (hf hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀) _
    (fun _ _ _ h ↦ holderClass_subset_holderClassOn_Icc zero_lt_one h) (fun _ _ _ h ↦ h)⟩

/-- Sharp adaptivity in `L ∈ Icc L₁ L₂` (`∀` power form) for `0 < β ≤ 1` with `ψ = optKernel β`
and sharp constant `optConst β L`. -/
theorem thm_adaptivity_sharp_forall {β L₁ L₂ J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ δ : ℝ) (hδ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ L ∈ Icc L₁ L₂, ∀ σ : ℝ → ℝ,
      IsValidVolatility σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
      δ < testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n) := by
  have hψ := isAdmissibleKernel_optKernel hβ0 hβ1
  obtain ⟨C_B, hC_B, herr_unif⟩ := upperErrTerm_tail_uniform hβ0 le_rfl hL₁ hL₁₂
  obtain ⟨M_κ, _, hκ⟩ := critValue_bdd hψ hα0 hα1
  obtain ⟨K_bd, hK_bd, N_B, htail⟩ := err_tail_params hC_B hδ
  have hsig_sharp := upperSignalTerm_sub_corrTerm_tendsto_sharp hβ0 hβ1 hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂
    hε_pos hε_lim hε_log (M_κ + K_bd)
  filter_upwards [eventually_ge_atTop N_B, hsig_sharp] with n hnB hsig L hL σ hσ h_hold hdev
  obtain ⟨p, hp, hsig_p⟩ := hsig L hL σ hσ h_hold hdev
  exact testPower_gt_of_signal_excess hψ hσ hp (hκ n)
    (herr_unif β L ⟨le_rfl, le_rfl⟩ hL _ hψ σ hσ h_hold n p hp K_bd hK_bd) (htail n hnB) hsig_p

private lemma adaptivity_sharp_sInf_aux {β L₁ L₂ J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ : ℝ)
    (F : ℝ → (ℝ → ℝ) → Prop)
    (hF_on : ∀ L σ, F L σ → (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1))
    (hF_mem : ∀ L σ, (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L → F L σ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ L ∈ Icc L₁ L₂, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧ F L σ ∧
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      p = testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n)})
      atTop (𝓝 1) := by
  have hcont_c : ContinuousOn (fun L : ℝ ↦ optConst β L) (Icc L₁ L₂) :=
    continuousOn_optConst.comp (continuousOn_const.prodMk continuousOn_id)
      fun L hL ↦ ⟨⟨hβ0, hβ1⟩, hL₁.trans_le hL.1⟩
  obtain ⟨L_max, _, hL_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL₁₂) hcont_c
  obtain ⟨σ₀, hσ₀, hhold₀, hev₀⟩ := exists_upperBound_alternative_uniform hβ0 le_rfl hL₁ hL₁₂
    hJ₁ hJ₁₂ hJ₂ (optConst β L_max) hε_lim
  refine tendsto_sInf_one_of_eventually
    ((eventually_ge_atTop 2).and hev₀ |>.mono fun n ⟨hn2, hn⟩ ↦
      ⟨_, L₁, ⟨le_rfl, hL₁₂⟩, σ₀, hσ₀,
        hF_mem L₁ σ₀ (hhold₀ β ⟨le_rfl, le_rfl⟩ L₁ ⟨le_rfl, hL₁₂⟩),
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL_max ⟨le_rfl, hL₁₂⟩)
          (by linarith [hε_pos n])) (rateSeq_pos hn2).le).trans (hn β ⟨le_rfl, le_rfl⟩), rfl⟩)
    (by rintro n _ ⟨_, _, _, _, _, _, rfl⟩
        exact (isRandomizedTest_multiscaleTest _ _ α n).testPower_mem_Icc _)
    fun δ hδ ↦ (thm_adaptivity_sharp_forall hβ0 hβ1 hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂ hα0 hα1 hε_pos hε_lim
      hε_log z₀ δ hδ).mono fun n hn y ⟨L, hL, σ, hσ, hF, hdev, heq⟩ ↦
        heq ▸ hn L hL σ hσ (hF_on L σ hF) hdev

/-- Sharp adaptivity in `L ∈ Icc L₁ L₂` (`HolderClassOn` infimum form) for `0 < β ≤ 1`. -/
theorem thm_adaptivity_sharp {β L₁ L₂ J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ L ∈ Icc L₁ L₂, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) ∧
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      p = testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n)})
      atTop (𝓝 1) :=
  adaptivity_sharp_sInf_aux hβ0 hβ1 hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂ hα0 hα1 hε_pos hε_lim hε_log z₀
    _ (fun _ _ h ↦ h) (fun _ _ h ↦ holderClass_subset_holderClassOn_Icc zero_lt_one h)

/-- Sharp adaptivity in `L ∈ Icc L₁ L₂` (`HolderClass` infimum form) for `0 < β ≤ 1`. -/
theorem thm_adaptivity_sharp_holderClass {β L₁ L₂ J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ L ∈ Icc L₁ L₂, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      p = testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n)})
      atTop (𝓝 1) :=
  adaptivity_sharp_sInf_aux hβ0 hβ1 hL₁ hL₁₂ hJ₁ hJ₁₂ hJ₂ hα0 hα1 hε_pos hε_lim hε_log z₀
    _ (fun _ _ h ↦ holderClass_subset_holderClassOn_Icc zero_lt_one h) (fun _ _ h ↦ h)

/-- Minimax upper bound (`∀` power form): for any `β, L > 0` and admissible kernel `ψ`, there
exists `c > 0` such that `multiscaleTest` has asymptotic power `1` uniformly over alternatives at
separation `(1 + ε n) * c * rateSeq β n`. -/
theorem thm_upper_bound_forall {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ (z₀ δ : ℝ), δ < 1 →
        ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ → ℝ, IsValidVolatility σ →
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
          (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
          δ < testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n) :=
  let ⟨c, hc, hf⟩ := thm_adaptivity_rate_forall hβ le_rfl hL le_rfl hψ hε_pos hε_lim hε_log
  ⟨c, hc, fun hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ δ hδ ↦ (hf hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ δ hδ).mono
    fun _ hn σ hσ hhold hdev ↦ hn β L ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ σ hσ hhold hdev⟩

/-- Minimax upper bound (`HolderClassOn` infimum form) for general `β > 0`. -/
theorem thm_upper_bound {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ z₀ : ℝ, Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) ∧
        (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
        p = testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n)})
        atTop (𝓝 1) := by
  obtain ⟨c, hc, hadapt⟩ := thm_adaptivity_rate hβ le_rfl hL le_rfl hψ hε_pos hε_lim hε_log
  exact ⟨c, hc, fun hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ ↦ by
    convert hadapt hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ using 2 with n; congr 1; ext p; simp⟩

/-- Minimax upper bound (`HolderClass` infimum form) for general `β > 0`. -/
theorem thm_upper_bound_holderClass {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ α : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 → 0 < α → α < 1 →
      ∀ z₀ : ℝ, Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
        (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
        p = testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n)})
        atTop (𝓝 1) := by
  obtain ⟨c, hc, hadapt⟩ :=
    thm_adaptivity_rate_holderClass hβ le_rfl hL le_rfl hψ hε_pos hε_lim hε_log
  exact ⟨c, hc, fun hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ ↦ by
    convert hadapt hJ₁ hJ₁₂ hJ₂ hα0 hα1 z₀ using 2 with n; congr 1; ext p; simp⟩

/-- Sharp minimax upper bound (`∀` power form) for `0 < β ≤ 1` with `ψ = optKernel β` and
optimal constant `optConst β L`. -/
theorem thm_upper_bound_sharp_forall {β L J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ δ : ℝ) (hδ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ → ℝ, IsValidVolatility σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
      δ < testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n) :=
  (thm_adaptivity_sharp_forall hβ0 hβ1 hL le_rfl hJ₁ hJ₁₂ hJ₂ hα0 hα1 hε_pos hε_lim hε_log
    z₀ δ hδ).mono fun _ hn σ hσ hhold hdev ↦ hn L ⟨le_rfl, le_rfl⟩ σ hσ hhold hdev

/-- Sharp minimax upper bound (`HolderClassOn` infimum form) for `0 < β ≤ 1`. -/
theorem thm_upper_bound_sharp {β L J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) ∧
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      p = testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n)})
      atTop (𝓝 1) := by
  have hadapt := thm_adaptivity_sharp hβ0 hβ1 hL le_rfl hJ₁ hJ₁₂ hJ₂ hα0 hα1 hε_pos hε_lim hε_log z₀
  convert hadapt using 2 with n; congr 1; ext p; simp

/-- Sharp minimax upper bound (`HolderClass` infimum form) for `0 < β ≤ 1`. -/
theorem thm_upper_bound_sharp_holderClass {β L J₁ J₂ α : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) (z₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sInf {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      p = testPower (multiscaleTest (optKernel β) (kernelScaleConst (optKernel β)) α n)
        (obsMeasure z₀ σ n)})
      atTop (𝓝 1) := by
  have hadapt := thm_adaptivity_sharp_holderClass hβ0 hβ1 hL le_rfl hJ₁ hJ₁₂ hJ₂ hα0 hα1
    hε_pos hε_lim hε_log z₀
  convert hadapt using 2 with n; congr 1; ext p; simp

end Papers.arxiv_2604_25668

end
end

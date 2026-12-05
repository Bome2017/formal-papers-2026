module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_21122.Contrast
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Median Absolute Deviation Noise Estimator for LABS Model Selection

Formalizes $\hat\sigma = \mathrm{MAD}(\Delta^2 X / \sqrt{6})$ from Section 5 and Supplement
Section S5 of Fryzlewicz (2026), including affine invariance, piecewise-linear contamination bounds,
and consistency in probability $\hat\sigma / \sigma \to 1$ under i.i.d. Gaussian errors.

## Main declarations

- `secondDiff`, `secondDiff_def`, `secondDiff_add`, `secondDiff_add_affine`, `secondDiff_smul`:
  normalized second differences $\Delta^2 X_t / \sqrt{6}$.
- `stdNormalQuantile_three_fourths_pos`: positivity $\Phi^{-1}(3/4) > 0$.
- `hatSigmaMAD`, `hatSigmaMAD_def`, `hatSigmaMAD_of_three_le`, `hatSigmaMAD_of_lt_three`,
  `hatSigmaMAD_nonneg`, `hatSigmaMAD_add_affine`, `hatSigmaMAD_smul_nonneg`: MAD estimator.
- `secondDiff_piecewiseLinear_eq_zero_of_notMem`, `abs_secondDiff_piecewiseLinear_le`,
  `card_contaminated_secondDiff_le`: piecewise-linear contamination bounds.
- `tendsto_centralSampleMedian_secondDiff_zero`, `tendsto_hatSigmaMAD_gaussian`: convergence in
  probability of median second difference to $0$ and $\hat\sigma / \sigma \to_p 1$.

## Source correspondence

Formalizes Section 5 (`\ref{sec:mms}`, lines 437--442) and Supplement Sections S5.1--S5.2
(`\ref{sup:ssicproc}`, `\ref{sup:ssiccond}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of
binary segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

section DefinitionsAndInvariance

/-- Normalized second difference $\Delta^2 X_{k+2} / \sqrt{6} =
(X_{k+3} - 2 X_{k+2} + X_{k+1}) / \sqrt{6}$ at offset $k \in \mathbb{N}$. -/
def secondDiff (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  (X (k + 3) - 2 * X (k + 2) + X (k + 1)) / Real.sqrt 6

/-- Definitional unfolding lemma for `secondDiff`. -/
theorem secondDiff_def (X : ℕ → ℝ) (k : ℕ) :
    secondDiff X k = (X (k + 3) - 2 * X (k + 2) + X (k + 1)) / Real.sqrt 6 := by rfl

/-- Additivity of `secondDiff` in the sequence `X`. -/
theorem secondDiff_add (X Y : ℕ → ℝ) (k : ℕ) :
    secondDiff (fun t ↦ X t + Y t) k = secondDiff X k + secondDiff Y k := by
  rw [secondDiff_def, secondDiff_def, secondDiff_def]; ring

/-- Invariance of `secondDiff` under adding any affine baseline $a + b t$. -/
theorem secondDiff_add_affine (a b : ℝ) (X : ℕ → ℝ) (k : ℕ) :
    secondDiff (fun t ↦ a + b * (t : ℝ) + X t) k = secondDiff X k := by
  rw [secondDiff_def, secondDiff_def]; push_cast; ring

/-- Homogeneity of `secondDiff` under scalar multiplication. -/
theorem secondDiff_smul (c : ℝ) (X : ℕ → ℝ) (k : ℕ) :
    secondDiff (fun t ↦ c * X t) k = c * secondDiff X k := by
  rw [secondDiff_def, secondDiff_def]; ring

/-- Strict positivity of the standard normal upper-quartile consistency factor
$\Phi^{-1}(3 / 4) > 0$. -/
theorem stdNormalQuantile_three_fourths_pos :
    0 < ProbabilityTheory.stdNormalQuantile (3 / 4) := by
  calc (0 : ℝ) = ProbabilityTheory.stdNormalQuantile (1 / 2) :=
        ProbabilityTheory.stdNormalQuantile_one_half.symm
    _ < ProbabilityTheory.stdNormalQuantile (3 / 4) :=
        ProbabilityTheory.strictMonoOn_stdNormalQuantile (by norm_num) (by norm_num) (by norm_num)

/-- Gaussian-consistent MAD scale estimator $\hat\sigma = \mathrm{MAD}(\Delta^2 X / \sqrt{6})$ over
$t \in \{2, \ldots, n - 1\}$ for $n \ge 3$, and $0$ when $n < 3$. -/
def hatSigmaMAD (n : ℕ) (X : ℕ → ℝ) : ℝ :=
  if h : 3 ≤ n then
    have : NeZero (n - 2) := ⟨by omega⟩
    let y : Fin (n - 2) → ℝ := fun k ↦ secondDiff X k.1
    let m : ℝ := ProbabilityTheory.centralSampleMedian y
    ProbabilityTheory.centralSampleMedian
      (fun k : Fin (n - 2) ↦ |y k - m| / ProbabilityTheory.stdNormalQuantile (3 / 4))
  else 0

/-- Definitional unfolding lemma for `hatSigmaMAD`. -/
theorem hatSigmaMAD_def (n : ℕ) (X : ℕ → ℝ) :
    hatSigmaMAD n X =
      if h : 3 ≤ n then
        have : NeZero (n - 2) := ⟨by omega⟩
        let y : Fin (n - 2) → ℝ := fun k ↦ secondDiff X k.1
        let m : ℝ := ProbabilityTheory.centralSampleMedian y
        ProbabilityTheory.centralSampleMedian
          (fun k : Fin (n - 2) ↦ |y k - m| / ProbabilityTheory.stdNormalQuantile (3 / 4))
      else 0 := by rfl

/-- Evaluation of `hatSigmaMAD n X` when `3 ≤ n`. -/
theorem hatSigmaMAD_of_three_le {n : ℕ} (hn : 3 ≤ n) (X : ℕ → ℝ) :
    let _ : NeZero (n - 2) := ⟨by omega⟩
    let y : Fin (n - 2) → ℝ := fun k ↦ secondDiff X k.1
    let m : ℝ := ProbabilityTheory.centralSampleMedian y
    hatSigmaMAD n X =
      ProbabilityTheory.centralSampleMedian
        (fun k : Fin (n - 2) ↦ |y k - m| / ProbabilityTheory.stdNormalQuantile (3 / 4)) := by
  rw [hatSigmaMAD_def, dite_eq_left hn]

/-- Evaluation of `hatSigmaMAD n X` when `n < 3`. -/
theorem hatSigmaMAD_of_lt_three {n : ℕ} (hn : n < 3) (X : ℕ → ℝ) : hatSigmaMAD n X = 0 := by
  rw [hatSigmaMAD_def, dite_eq_right (not_le_of_gt hn)]

/-- Non-negativity of `hatSigmaMAD n X`. -/
theorem hatSigmaMAD_nonneg (n : ℕ) (X : ℕ → ℝ) : 0 ≤ hatSigmaMAD n X := by
  by_cases hn : 3 ≤ n
  · have : NeZero (n - 2) := ⟨by omega⟩; rw [hatSigmaMAD_of_three_le hn]
    exact ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg fun _ ↦
      div_nonneg (abs_nonneg _) stdNormalQuantile_three_fourths_pos.le
  · rw [hatSigmaMAD_of_lt_three (not_le.mp hn)]

/-- Affine invariance of `hatSigmaMAD`: adding $a + b t$ to `X` leaves `hatSigmaMAD` unchanged. -/
theorem hatSigmaMAD_add_affine (n : ℕ) (a b : ℝ) (X : ℕ → ℝ) :
    hatSigmaMAD n (fun t ↦ a + b * (t : ℝ) + X t) = hatSigmaMAD n X := by
  by_cases hn : 3 ≤ n
  · have : NeZero (n - 2) := ⟨by omega⟩
    rw [hatSigmaMAD_of_three_le hn, hatSigmaMAD_of_three_le hn]
    dsimp only; simp only [secondDiff_add_affine]
  · rw [hatSigmaMAD_of_lt_three (not_le.mp hn), hatSigmaMAD_of_lt_three (not_le.mp hn)]

/-- Positive homogeneity of `hatSigmaMAD n X` under scaling by $c \ge 0$. -/
theorem hatSigmaMAD_smul_nonneg (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (X : ℕ → ℝ) :
    hatSigmaMAD n (fun t ↦ c * X t) = c * hatSigmaMAD n X := by
  by_cases hn : 3 ≤ n
  · have : NeZero (n - 2) := ⟨by omega⟩
    rw [hatSigmaMAD_of_three_le hn, hatSigmaMAD_of_three_le hn]
    dsimp only; simp only [secondDiff_smul, ProbabilityTheory.centralSampleMedian_smul hc]
    have hvec : (fun k : Fin (n - 2) ↦ |c * secondDiff X k.1 -
          c * ProbabilityTheory.centralSampleMedian (fun k : Fin (n - 2) ↦ secondDiff X k.1)| /
            ProbabilityTheory.stdNormalQuantile (3 / 4)) =
        fun k : Fin (n - 2) ↦ c * (|secondDiff X k.1 -
          ProbabilityTheory.centralSampleMedian (fun k : Fin (n - 2) ↦ secondDiff X k.1)| /
            ProbabilityTheory.stdNormalQuantile (3 / 4)) :=
      funext fun k ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_div_assoc]
    rw [hvec, ProbabilityTheory.centralSampleMedian_smul hc]
  · rw [hatSigmaMAD_of_lt_three (not_le.mp hn), hatSigmaMAD_of_lt_three (not_le.mp hn), mul_zero]

end DefinitionsAndInvariance

section PiecewiseLinearSecondDiff

private lemma second_diff_hinge_eq {b m : ℕ} (hm : 1 ≤ m) :
    hinge b (m + 1) - 2 * hinge b m + hinge b (m - 1) = if b = m then 1 else 0 := by
  by_cases hbm : b = m
  · subst hbm; rw [ite_eq_left rfl, hinge_of_lt (by omega : b < b + 1),
      hinge_eq_zero_of_le le_rfl, hinge_eq_zero_of_le (Nat.sub_le b 1)]; push_cast; ring
  · rw [ite_eq_right hbm]; rcases lt_or_gt_of_ne hbm with hlt | hgt
    · rw [hinge_of_le (by omega), hinge_of_le (by omega), hinge_of_le (by omega),
        show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simpa using Nat.cast_sub hm]; push_cast; ring
    · rw [hinge_eq_zero_of_le (by omega), hinge_eq_zero_of_le (by omega),
        hinge_eq_zero_of_le (by omega)]; ring

private lemma secondDiff_piecewiseLinear_sum {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {k : ℕ} (hk : k < n - 2) :
    secondDiff f k =
      (∑ j : Fin N, if τ j = k + 2 then θ₂ j.succ - θ₂ j.castSucc else 0) / Real.sqrt 6 := by
  rw [secondDiff_def, hf.eq_affine_add_hinges (by omega) (by omega),
    hf.eq_affine_add_hinges (by omega) (by omega), hf.eq_affine_add_hinges (by omega) (by omega)]
  have haff : (θ₁ 0 + θ₂ 0 * ((k + 3 : ℕ) : ℝ)) - 2 * (θ₁ 0 + θ₂ 0 * ((k + 2 : ℕ) : ℝ)) +
      (θ₁ 0 + θ₂ 0 * ((k + 1 : ℕ) : ℝ)) = 0 := by push_cast; ring
  have hsum :
      (∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) (k + 3)) -
        2 * (∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) (k + 2)) +
        (∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) (k + 1)) =
      ∑ j : Fin N, if τ j = k + 2 then θ₂ j.succ - θ₂ j.castSucc else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs := second_diff_hinge_eq (b := τ j) (m := k + 2) (by omega)
    rw [show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega] at hs
    calc _ = (θ₂ j.succ - θ₂ j.castSucc) *
            (hinge (τ j) (k + 3) - 2 * hinge (τ j) (k + 2) + hinge (τ j) (k + 1)) := by ring
      _ = _ := by rw [hs]; split_ifs <;> ring
  congr 1; linarith

/-- Vanishing of `secondDiff f k` whenever $k + 2$ is not one of the change-points $\tau_j$. -/
theorem secondDiff_piecewiseLinear_eq_zero_of_notMem {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {k : ℕ} (hk : k < n - 2) (hnot : ∀ j : Fin N, τ j ≠ k + 2) :
    secondDiff f k = 0 := by
  rw [secondDiff_piecewiseLinear_sum hf hk]; simp [hnot]

/-- At any index $k < n - 2$, $|\Delta^2 f_{k+2} / \sqrt{6}| \le \bar d / (\sqrt{6} \, n)$. -/
theorem abs_secondDiff_piecewiseLinear_le {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {dBar : ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j : Fin N, |θ₂ j.succ - θ₂ j.castSucc| ≤ dBar / (n : ℝ))
    (hdBar : 0 ≤ dBar) {k : ℕ} (hk : k < n - 2) :
    |secondDiff f k| ≤ dBar / (Real.sqrt 6 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hex : ∃ j : Fin N, τ j = k + 2
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsingle : (∑ j : Fin N, if τ j = k + 2 then θ₂ j.succ - θ₂ j.castSucc else 0) =
        θ₂ j₀.succ - θ₂ j₀.castSucc := by
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        simp [show τ j ≠ k + 2 from fun h ↦ hne (hf.1.injective (h.trans hj₀.symm))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp [hj₀]
    rw [secondDiff_piecewiseLinear_sum hf hk, hsingle, abs_div, abs_of_pos hrt6,
      div_le_div_iff₀ hrt6 (mul_pos hrt6 hn_pos)]
    exact (mul_le_mul_of_nonneg_right (hd j₀) (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  · push Not at hex; rw [secondDiff_piecewiseLinear_eq_zero_of_notMem hf hk hex, abs_zero]
    exact div_nonneg hdBar (mul_pos hrt6 hn_pos).le

/-- At most $N$ indices $k \in \{0, \ldots, n - 3\}$ lie at a change-point $\tau_j = k + 2$. -/
theorem card_contaminated_secondDiff_le {N n : ℕ} (τ : Fin N → ℕ) :
    (Finset.univ.filter fun k : Fin (n - 2) ↦ ∃ j : Fin N, τ j = k.1 + 2).card ≤ N := by
  classical
  let K : Finset (Fin (n - 2)) :=
    Finset.univ.filter fun k : Fin (n - 2) ↦ ∃ j : Fin N, τ j = k.1 + 2
  calc K.card = (K.image fun k : Fin (n - 2) ↦ k.1 + 2).card :=
        (Finset.card_image_of_injective K fun _ _ h ↦ Fin.ext (by omega)).symm
    _ ≤ ((Finset.univ : Finset (Fin N)).image τ).card := Finset.card_le_card fun t ht ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := Finset.card_fin N

end PiecewiseLinearSecondDiff

section GaussianConcentration

private lemma hasLaw_secondDiff_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℝ≥0} {ε : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ secondDiff (fun t ↦ ε t ω) k) (gaussianReal 0 (σ ^ 2)) μ := by
  have hmeas_ε : ∀ t : ℕ, AEMeasurable (ε t) μ := fun t ↦ (hlaw t).aemeasurable
  have h2 := gaussianReal_const_mul (hlaw (k + 2)) (-2)
  have hind12 : (ε (k + 3)) ⟂ᵢ[μ] (fun ω ↦ -2 * ε (k + 2) ω) :=
    (hindep.indepFun (by omega : k + 3 ≠ k + 2)).comp measurable_id
      (measurable_const.mul measurable_id)
  have h12 := ProbabilityTheory.HasLaw.mk
    ((hmeas_ε (k + 3)).add ((hmeas_ε (k + 2)).const_mul (-2)))
    (gaussianReal_add_gaussianReal_of_indepFun hind12 (hlaw (k + 3)) h2)
  have hind123 : (fun ω ↦ ε (k + 3) ω + (-2 * ε (k + 2) ω)) ⟂ᵢ[μ] (ε (k + 1)) :=
    (hindep.indepFun_prodMk₀ hmeas_ε (k + 3) (k + 2) (k + 1) (by omega) (by omega)).comp
      (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_id
  have h123 := ProbabilityTheory.HasLaw.mk
    (((hmeas_ε (k + 3)).add ((hmeas_ε (k + 2)).const_mul (-2))).add (hmeas_ε (k + 1)))
    (gaussianReal_add_gaussianReal_of_indepFun hind123 h12 (hlaw (k + 1)))
  convert gaussianReal_div_const h123 (Real.sqrt 6) using 1
  · ext ω; rw [secondDiff_def]; simp only [Pi.add_apply]; ring
  · congr 1
    · norm_num
    · apply NNReal.coe_inj.mp; push_cast; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma iIndepFun_secondDiff_residue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} (hmeas : ∀ t : ℕ, AEMeasurable (ε t) μ)
    (hindep : ProbabilityTheory.iIndepFun ε μ) (r : Fin 3) :
    ProbabilityTheory.iIndepFun (fun (j : ℕ) ω ↦ secondDiff (fun t ↦ ε t ω) (3 * j + r.1)) μ := by
  let S : ℕ → Finset ℕ := fun j ↦ {3 * j + r.1 + 1, 3 * j + r.1 + 2, 3 * j + r.1 + 3}
  have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hab ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro x ha hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb; omega
  let φ : (j : ℕ) → (S j → ℝ) → ℝ := fun j u ↦
    (u ⟨3 * j + r.1 + 3, by simp [S]⟩ - 2 * u ⟨3 * j + r.1 + 2, by simp [S]⟩ +
      u ⟨3 * j + r.1 + 1, by simp [S]⟩) / Real.sqrt 6
  have heq : (fun (j : ℕ) ω ↦ secondDiff (fun t ↦ ε t ω) (3 * j + r.1)) =
      fun j ↦ φ j ∘ fun ω (k : S j) ↦ ε k.1 ω := by funext j ω; simp [φ, secondDiff_def]
  rw [heq]
  exact (ProbabilityTheory.iIndepFun.finsets_comp hmeas hindep S hdisj).comp φ fun j ↦ by
    dsimp only [φ]; fun_prop

private lemma integral_indicator_eq_measureReal_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ≥0} {W : Ω → ℝ}
    (hW : ProbabilityTheory.HasLaw W (gaussianReal 0 (σ ^ 2)) μ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (W ω) ∂μ = (gaussianReal 0 (σ ^ 2)).real A := by
  rw [← integral_map hW.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,
    hW.map_eq, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma variance_and_integral_finset_sum_ind {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ j : ℕ, AEMeasurable (Y j) μ) (hbdd : ∀ j ω, Y j ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hmean : ∀ j : ℕ, ∫ ω, Y j ω ∂μ = p) (J : Finset ℕ) :
    MemLp (fun ω ↦ ∑ j ∈ J, Y j ω) 2 μ ∧
      Var[fun ω ↦ ∑ j ∈ J, Y j ω; μ] ≤ (J.card : ℝ) / 4 ∧
      ∫ ω, ∑ j ∈ J, Y j ω ∂μ = (J.card : ℝ) * p := by
  classical
  have hmemLp : ∀ j : ℕ, MemLp (Y j) 2 μ := fun j ↦
    MemLp.of_bound (hmeas j).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd j ω).1]; exact (hbdd j ω).2)
  induction J using Finset.induction_on with
  | empty =>
      rw [show (fun ω : Ω ↦ ∑ j ∈ (∅ : Finset ℕ), Y j ω) = 0 from rfl, variance_zero]
      exact ⟨MemLp.zero, by positivity, by simp⟩
  | @insert j₀ J hj₀ ih =>
      rcases ih with ⟨ih_lp, ih_var, ih_int⟩
      have hsum_fn : (fun ω ↦ ∑ j ∈ J, Y j ω) = ∑ j ∈ J, Y j := by ext ω; simp
      have hind_sum : (fun ω ↦ ∑ j ∈ J, Y j ω) ⟂ᵢ[μ] Y j₀ := by
        rw [hsum_fn]; exact hind.indepFun_finsetSum_of_notMem₀ hmeas hj₀
      have hvar_j0 := ProbabilityTheory.variance_le_sq_of_bounded (ae_of_all _ (hbdd j₀)) (hmeas j₀)
      have hadd : (fun ω ↦ ∑ j ∈ insert j₀ J, Y j ω) =
          fun ω ↦ (∑ j ∈ J, Y j ω) + Y j₀ ω := by ext ω; rw [Finset.sum_insert hj₀, add_comm]
      refine ⟨hadd ▸ ih_lp.add (hmemLp j₀), ?_, ?_⟩
      · rw [hadd, hind_sum.variance_fun_add ih_lp (hmemLp j₀), Finset.card_insert_of_notMem hj₀]
        push_cast; linarith
      · rw [hadd, integral_add (ih_lp.integrable one_le_two) ((hmemLp j₀).integrable one_le_two),
          ih_int, hmean j₀, Finset.card_insert_of_notMem hj₀]; push_cast; ring

private lemma tendsto_prob_filter_count_secondDiff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} {ε : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ)
    (A : Set ℝ) (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | η * ((n - 2 : ℕ) : ℝ) ≤
        |(∑ k : Fin (n - 2), A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
          (gaussianReal 0 (σ ^ 2)).real A * ((n - 2 : ℕ) : ℝ)|})
      Filter.atTop (nhds 0) := by
  classical
  have hmeas_ε : ∀ t : ℕ, AEMeasurable (ε t) μ := fun t ↦ (hlaw t).aemeasurable
  let p : ℝ := (gaussianReal 0 (σ ^ 2)).real A
  let Cr : ∀ (n : ℕ), Fin 3 → Finset (Fin (n - 2)) :=
    fun n r ↦ Finset.univ.filter fun k : Fin (n - 2) ↦ k.1 % 3 = r.1
  have hres : ∀ r : Fin 3, ∀ {n : ℕ}, 3 ≤ n →
      μ.real {ω | (η / 3) * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ k ∈ Cr n r, A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((Cr n r).card : ℝ)|} ≤
        (n : ℝ) / (4 * ((η / 3) * ((n - 2 : ℕ) : ℝ)) ^ 2) := by
    intro r n hn3; have hr3 : r.1 < 3 := r.2
    let Y : ℕ → Ω → ℝ := fun j ω ↦
      A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) (3 * j + r.1))
    have hind_Y : ProbabilityTheory.iIndepFun Y μ :=
      (iIndepFun_secondDiff_residue hmeas_ε hindep r).comp
        (fun _ ↦ A.indicator fun _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const.indicator hA)
    have hlaw_Z := fun j ↦ hasLaw_secondDiff_gaussian hindep hlaw (3 * j + r.1)
    have hmeas_Y : ∀ j : ℕ, AEMeasurable (Y j) μ := fun j ↦
      (measurable_const.indicator hA).aemeasurable.comp_aemeasurable (hlaw_Z j).aemeasurable
    let J : Finset ℕ := (Finset.range n).filter fun j ↦ 3 * j + r.1 < n - 2
    have hsum_eq : ∀ (g : ℕ → ℝ), (∑ j ∈ J, g (3 * j + r.1)) = ∑ k ∈ Cr n r, g k.1 := fun g ↦
      Finset.sum_bij (fun j hj ↦ ⟨3 * j + r.1, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; omega)
        (fun k hk ↦ ⟨k.1 / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by have := (Finset.mem_filter.mp hk).2; omega⟩,
          Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)
    have hJ_card : J.card = (Cr n r).card := by simpa using hsum_eq fun _ ↦ (1 : ℝ)
    obtain ⟨hmemLp_sum, hvar_sum_J, hint_sum⟩ := variance_and_integral_finset_sum_ind hind_Y hmeas_Y
      (fun j ω ↦ by dsimp [Y, Set.indicator]; split_ifs <;> norm_num)
      (fun j ↦ integral_indicator_eq_measureReal_gaussian (hlaw_Z j) hA) J
    have hJ_le : (J.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    have hvar_sum : Var[fun ω ↦ ∑ j ∈ J, Y j ω; μ] ≤ (n : ℝ) / 4 := by linarith
    have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmemLp_sum
      (by positivity : 0 < (η / 3) * ((n - 2 : ℕ) : ℝ))
    have hset : {ω | (η / 3) * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ k ∈ Cr n r, A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((Cr n r).card : ℝ)|} =
        {ω | (η / 3) * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ j ∈ J, Y j ω) - μ[fun ω' ↦ ∑ j ∈ J, Y j ω']|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [← hsum_eq fun k ↦ A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k),
        show μ[fun ω' ↦ ∑ j ∈ J, Y j ω'] = (J.card : ℝ) * p from hint_sum,
        hJ_card, mul_comm ((Cr n r).card : ℝ) p]
    rw [hset, measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) hcheb).trans ?_
    exact (div_le_div_of_nonneg_right hvar_sum (sq_nonneg _)).trans_eq (by ring)
  have hsub : ∀ n : ℕ,
      {ω | η * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ k : Fin (n - 2), A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((n - 2 : ℕ) : ℝ)|} ⊆
        ⋃ r : Fin 3, {ω | (η / 3) * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ k ∈ Cr n r, A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((Cr n r).card : ℝ)|} := by
    intro n ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hnone; push Not at hnone
    have hdisj : Pairwise fun r₁ r₂ : Fin 3 ↦ Disjoint (Cr n r₁) (Cr n r₂) := fun r₁ r₂ hne ↦ by
      dsimp only; rw [Finset.disjoint_left]; intro k hk₁ hk₂
      simp only [Cr, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact hne (Fin.ext (hk₁.symm.trans hk₂))
    have hpart : (Finset.univ : Finset (Fin (n - 2))) = Finset.univ.biUnion (Cr n) := by
      ext k; simp only [Cr, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
        true_iff]; exact ⟨⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩, rfl⟩
    have hsplit_tot : ((n - 2 : ℕ) : ℝ) = ∑ r : Fin 3, ((Cr n r).card : ℝ) := by
      exact_mod_cast (by calc n - 2 = (Finset.univ.biUnion (Cr n)).card := by rw [← hpart]; simp
        _ = ∑ r : Fin 3, (Cr n r).card := Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h)
    have hsplit_good :
        (∑ k : Fin (n - 2), A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) =
          ∑ r : Fin 3, ∑ k ∈ Cr n r,
            A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1) := by
      conv_lhs => rw [hpart, Finset.sum_biUnion fun _ _ _ _ h ↦ hdisj h]
    have htri :
        |(∑ k : Fin (n - 2), A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((n - 2 : ℕ) : ℝ)| ≤ ∑ r : Fin 3,
          |(∑ k ∈ Cr n r, A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((Cr n r).card : ℝ)| := by
      rw [hsplit_good, hsplit_tot, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_lt := Finset.sum_lt_sum (fun r _ ↦ (hnone r).le) ⟨0, Finset.mem_univ 0, hnone 0⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lt; linarith
  have hle_tot : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω | η * ((n - 2 : ℕ) : ℝ) ≤
          |(∑ k : Fin (n - 2), A.indicator (fun _ ↦ (1 : ℝ)) (secondDiff (fun t ↦ ε t ω) k.1)) -
            p * ((n - 2 : ℕ) : ℝ)|} ≤
        3 * ((n : ℝ) / (4 * ((η / 3) * ((n - 2 : ℕ) : ℝ)) ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    refine (measureReal_mono (hsub n) (measure_ne_top μ _)).trans
      ((measureReal_iUnion_fintype_le _).trans ?_)
    calc ∑ r : Fin 3, _ ≤ ∑ _r : Fin 3, (n : ℝ) / (4 * ((η / 3) * ((n - 2 : ℕ) : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hres r hn3
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (27 / η ^ 2) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (27 / η ^ 2)
    rwa [mul_zero] at h0
  have htend_rhs :
      Filter.Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) / (4 * ((η / 3) * ((n - 2 : ℕ) : ℝ)) ^ 2)))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    have hn_le_m : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hdiv_le : (n : ℝ) / ((n - 2 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ)⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
      calc (n : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * (2 * ((n - 2 : ℕ) : ℝ)) ^ 2 := by gcongr
        _ = 4 * (n : ℝ)⁻¹ * ((n - 2 : ℕ) : ℝ) ^ 2 := by ring
    rw [show 3 * ((n : ℝ) / (4 * ((η / 3) * ((n - 2 : ℕ) : ℝ)) ^ 2)) =
        (27 / (4 * η ^ 2)) * ((n : ℝ) / ((n - 2 : ℕ) : ℝ) ^ 2) by field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_tot

end GaussianConcentration

section MedianAndMADConsistency

private lemma sum_indicator_eq_card_filter {m : ℕ} (z : Fin m → ℝ) (A : Set ℝ)
    [DecidablePred fun k : Fin m ↦ z k ∈ A] :
    (∑ k : Fin m, A.indicator (fun _ ↦ (1 : ℝ)) (z k)) =
      ((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) := by
  simp [Set.indicator, Finset.sum_boole]

private lemma card_filter_mono_of_clean {m N : ℕ} {y z : Fin m → ℝ}
    (hclean : (Finset.univ.filter fun k : Fin m ↦ y k ≠ z k).card ≤ N)
    {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k : Fin m, y k = z k → P k → Q k) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card + N := by
  have hsub : Finset.univ.filter P ⊆
      Finset.univ.filter Q ∪ Finset.univ.filter fun k : Fin m ↦ y k ≠ z k := fun k hk ↦ by
    by_cases heq : y k = z k
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hPQ k heq (Finset.mem_filter.mp hk).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma clean_secondDiff_filter_le {n N : ℕ} {f : ℕ → ℝ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hfn : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (zseq : ℕ → ℝ) :
    (Finset.univ.filter fun k : Fin (n - 2) ↦
        secondDiff (fun t ↦ f t + zseq t) k.1 ≠ secondDiff zseq k.1).card ≤ N := by
  classical
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (card_contaminated_secondDiff_le τ)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
  by_contra hno; push Not at hno; apply (Finset.mem_filter.mp hk).2
  rw [secondDiff_add, secondDiff_piecewiseLinear_eq_zero_of_notMem hfn k.2 hno, zero_add]

private lemma centralSampleMedian_le_of_card_gt {m : ℕ} [NeZero m] (x : Fin m → ℝ) (t : ℝ)
    (hcard : m / 2 < (Finset.univ.filter fun k : Fin m ↦ x k ≤ t).card) :
    ProbabilityTheory.centralSampleMedian x ≤ t := by
  rw [ProbabilityTheory.centralSampleMedian_def]; have hm : 0 < m := NeZero.pos m
  have h1 := (TauCeti.orderStatistic_le_iff ⟨(m - 1) / 2, by omega⟩ x t).mpr (by dsimp; omega)
  have h2 := (TauCeti.orderStatistic_le_iff ⟨m / 2, by omega⟩ x t).mpr (by dsimp; omega)
  linarith

private lemma le_centralSampleMedian_of_card_lt {m : ℕ} [NeZero m] (x : Fin m → ℝ) (t : ℝ)
    (hcard : (Finset.univ.filter fun k : Fin m ↦ x k < t).card ≤ (m - 1) / 2) :
    t ≤ ProbabilityTheory.centralSampleMedian x := by
  rw [ProbabilityTheory.centralSampleMedian_def]; have hm : 0 < m := NeZero.pos m
  have h_le : ∀ i : Fin m, (m - 1) / 2 ≤ i.1 → t ≤ TauCeti.orderStatistic i x := fun i hi ↦ by
    by_contra hlt; push Not at hlt
    have hk := (TauCeti.orderStatistic_lt_iff i x t).mp hlt; omega
  linarith [h_le ⟨(m - 1) / 2, by omega⟩ le_rfl, h_le ⟨m / 2, by omega⟩ (by dsimp; omega)]

private lemma half_floor_bounds (m : ℕ) :
    (((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2) ∧ ((m : ℝ) / 2 - 1 ≤ (((m - 1) / 2 : ℕ) : ℝ)) := by
  have h1 : ((2 * (m / 2) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  have h2 : (m : ℝ) ≤ ((2 * ((m - 1) / 2) + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 2 * ((m - 1) / 2) + 2)
  push_cast at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma eventually_linear_sub_two_ge (c M : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ n ∧ M ≤ c * ((n - 2 : ℕ) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (M / c + 3)
  filter_upwards [Filter.eventually_ge_atTop (max 3 n₀)] with n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn_ge : M / c + 3 ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast (le_max_right 3 n₀).trans hn)
  exact ⟨hn3, ((div_le_iff₀' hc).mp (by linarith [hm_cast])).trans le_rfl⟩

private lemma gaussianReal_Iic_gt_half {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) < (gaussianReal 0 (σ ^ 2)).real (Set.Iic δ) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hσ.ne')
  have h01 := TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hσ2 δ
  rw [sub_zero, show ((σ ^ 2 : ℝ≥0) : ℝ) = (σ : ℝ) ^ 2 by push_cast; rfl,
    Real.sqrt_sq hσ.le, ProbabilityTheory.cdf_eq_real] at h01
  rw [h01, ← TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (div_pos hδ hσ)

private lemma gaussianReal_Ioi_neg_gt_half {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) < (gaussianReal 0 (σ ^ 2)).real (Set.Ioi (-δ)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hσ.ne')
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hσ2 (-δ), sub_neg_eq_add, zero_add,
    show ((σ ^ 2 : ℝ≥0) : ℝ) = (σ : ℝ) ^ 2 by push_cast; rfl, Real.sqrt_sq hσ.le,
    ← TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (div_pos hδ hσ)

private lemma gaussianReal_symm_interval_eq {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    {S : Set ℝ} (h1 : Set.Ioo (-r) r ⊆ S) (h2 : S ⊆ Set.Icc (-r) r) :
    (gaussianReal 0 (σ ^ 2)).real S = 2 * cdf (gaussianReal 0 1) (r / (σ : ℝ)) - 1 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hσ.ne')
  have hprob :=
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hσ2 (by linarith) h1 h2
  rw [hprob, sub_zero, sub_zero, show ((σ ^ 2 : ℝ≥0) : ℝ) = (σ : ℝ) ^ 2 by push_cast; rfl,
    Real.sqrt_sq hσ.le, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

private lemma card_gt_half_of_perturbed_count {m N : ℕ} {y z : Fin m → ℝ}
    (hclean : (Finset.univ.filter fun k : Fin m ↦ y k ≠ z k).card ≤ N)
    {A : Set ℝ} [DecidablePred fun k : Fin m ↦ z k ∈ A] {p η : ℝ} (hp : p - 2 * η = 1 / 2)
    (hm : (N : ℝ) + 1 ≤ η * (m : ℝ))
    (hcount : |((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) - p * (m : ℝ)| <
      η * (m : ℝ))
    {P : Fin m → Prop} [DecidablePred P] (hPQ : ∀ k : Fin m, y k = z k → z k ∈ A → P k) :
    m / 2 < (Finset.univ.filter P).card := by
  have h1 : (p - η) * (m : ℝ) < ((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) := by
    linarith [(abs_lt.mp hcount).1]
  have hpm : (p - η) * (m : ℝ) = (m : ℝ) / 2 + η * (m : ℝ) := by
    rw [show p - η = 1 / 2 + η by linarith]; ring
  have hpert : ((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) ≤
      ((Finset.univ.filter P).card : ℝ) + (N : ℝ) := by
    exact_mod_cast card_filter_mono_of_clean hclean hPQ
  exact_mod_cast (show ((m / 2 : ℕ) : ℝ) < ((Finset.univ.filter P).card : ℝ) by
    linarith [(half_floor_bounds m).1])

private lemma card_lt_half_of_perturbed_count {m N : ℕ} {y z : Fin m → ℝ}
    (hclean : (Finset.univ.filter fun k : Fin m ↦ y k ≠ z k).card ≤ N)
    {A : Set ℝ} [DecidablePred fun k : Fin m ↦ z k ∈ A] {p η : ℝ} (hp : p + 2 * η = 1 / 2)
    (hm : (N : ℝ) + 2 ≤ η * (m : ℝ))
    (hcount : |((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) - p * (m : ℝ)| <
      η * (m : ℝ))
    {P : Fin m → Prop} [DecidablePred P] (hPQ : ∀ k : Fin m, y k = z k → P k → z k ∈ A) :
    (Finset.univ.filter P).card ≤ (m - 1) / 2 := by
  have h1 : ((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) < (p + η) * (m : ℝ) := by
    linarith [(abs_lt.mp hcount).2]
  have hpm : (p + η) * (m : ℝ) = (m : ℝ) / 2 - η * (m : ℝ) := by
    rw [show p + η = 1 / 2 - η by linarith]; ring
  have hpert : ((Finset.univ.filter P).card : ℝ) ≤
      ((Finset.univ.filter fun k : Fin m ↦ z k ∈ A).card : ℝ) + (N : ℝ) := by
    exact_mod_cast card_filter_mono_of_clean hclean hPQ
  exact_mod_cast (show ((Finset.univ.filter P).card : ℝ) ≤ (((m - 1) / 2 : ℕ) : ℝ) by
    linarith [(half_floor_bounds m).2])

/-- Convergence in probability to $0$ of the central sample median of normalized second
differences under any continuous piecewise-linear signal and i.i.d. $\mathcal{N}(0, \sigma^2)$
noise. -/
theorem tendsto_centralSampleMedian_secondDiff_zero {N : ℕ} {f : ℕ → ℕ → ℝ}
    (τ : ℕ → Fin N → ℕ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n N (τ n) (θ₁ n) (θ₂ n))
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) :
    ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦ μ.real {ω |
      ∃ _ : 3 ≤ n, let _ : NeZero (n - 2) := ⟨by omega⟩
        δ < |ProbabilityTheory.centralSampleMedian
          (fun k : Fin (n - 2) ↦ secondDiff (fun t ↦ f n t + ε t ω) k.1)|})
      Filter.atTop (nhds 0) := by
  classical
  intro δ hδ
  let p₁ : ℝ := (gaussianReal 0 (σ ^ 2)).real (Set.Iic δ)
  let p₂ : ℝ := (gaussianReal 0 (σ ^ 2)).real (Set.Ioi (-δ))
  let η₁ : ℝ := (p₁ - 1 / 2) / 2; let η₂ : ℝ := (p₂ - 1 / 2) / 2
  have hη₁ : 0 < η₁ := by dsimp [η₁, p₁]; linarith [gaussianReal_Iic_gt_half hσ hδ]
  have hη₂ : 0 < η₂ := by dsimp [η₂, p₂]; linarith [gaussianReal_Ioi_neg_gt_half hσ hδ]
  let S₁ : ℕ → Set Ω := fun n ↦ {ω | η₁ * ((n - 2 : ℕ) : ℝ) ≤
    |(∑ k : Fin (n - 2), (Set.Iic δ).indicator (fun _ ↦ (1 : ℝ))
        (secondDiff (fun t ↦ ε t ω) k.1)) - p₁ * ((n - 2 : ℕ) : ℝ)|}
  let S₂ : ℕ → Set Ω := fun n ↦ {ω | η₂ * ((n - 2 : ℕ) : ℝ) ≤
    |(∑ k : Fin (n - 2), (Set.Ioi (-δ)).indicator (fun _ ↦ (1 : ℝ))
        (secondDiff (fun t ↦ ε t ω) k.1)) - p₂ * ((n - 2 : ℕ) : ℝ)|}
  have ht₁ := tendsto_prob_filter_count_secondDiff hindep hlaw (Set.Iic δ) measurableSet_Iic hη₁
  have ht₂ := tendsto_prob_filter_count_secondDiff hindep hlaw (Set.Ioi (-δ)) measurableSet_Ioi hη₂
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω | ∃ _ : 3 ≤ n, let _ : NeZero (n - 2) := ⟨by omega⟩
          δ < |ProbabilityTheory.centralSampleMedian
            (fun k : Fin (n - 2) ↦ secondDiff (fun t ↦ f n t + ε t ω) k.1)|} ≤
        μ.real (S₁ n) + μ.real (S₂ n) := by
    filter_upwards [hf, eventually_linear_sub_two_ge (min η₁ η₂) ((N : ℝ) + 1)
      (lt_min hη₁ hη₂)] with n hfn ⟨hn3, hm_ge⟩
    have hm_pos : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm_eta1 := hm_ge.trans (mul_le_mul_of_nonneg_right (min_le_left η₁ η₂) hm_pos)
    have hm_eta2 := hm_ge.trans (mul_le_mul_of_nonneg_right (min_le_right η₁ η₂) hm_pos)
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (measureReal_union_le (S₁ n) (S₂ n))
    intro ω ⟨_, hlt⟩; dsimp only at hlt
    by_contra hnot; rw [Set.mem_union, not_or] at hnot; rcases hnot with ⟨h1, h2⟩
    simp only [S₁, S₂, Set.mem_ofPred_eq, not_le, sum_indicator_eq_card_filter] at h1 h2
    have : NeZero (n - 2) := ⟨by omega⟩
    let y : Fin (n - 2) → ℝ := fun k ↦ secondDiff (fun t ↦ f n t + ε t ω) k.1
    let z : Fin (n - 2) → ℝ := fun k ↦ secondDiff (fun t ↦ ε t ω) k.1
    have hclean := clean_secondDiff_filter_le hfn (fun t ↦ ε t ω)
    have hc1 := card_gt_half_of_perturbed_count hclean (by dsimp [η₁]; ring) hm_eta1 h1
      (P := fun k ↦ y k ≤ δ) fun k heq hk ↦ by
        change secondDiff (fun t ↦ f n t + ε t ω) k.1 ≤ δ; rw [heq]; exact hk
    have hc2 := card_gt_half_of_perturbed_count hclean (by dsimp [η₂]; ring) hm_eta2 h2
      (P := fun k ↦ (-y) k ≤ δ) fun k heq (hk : -δ < z k) ↦ by
        change -secondDiff (fun t ↦ f n t + ε t ω) k.1 ≤ δ; rw [heq]; linarith
    have hm_hi := centralSampleMedian_le_of_card_gt y δ hc1
    have hm_lo := centralSampleMedian_le_of_card_gt (-y) δ hc2
    rw [ProbabilityTheory.centralSampleMedian_neg] at hm_lo
    exact absurd (abs_le.mpr ⟨by linarith, hm_hi⟩) (not_le_of_gt hlt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ht₁.add ht₂)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

/-- Consistency in probability $\hat\sigma / \sigma \to_p 1$ of `hatSigmaMAD` under any continuous
piecewise-linear signal with $N$ change-points and i.i.d. $\mathcal{N}(0, \sigma^2)$ noise. -/
theorem tendsto_hatSigmaMAD_gaussian {N : ℕ} {f : ℕ → ℕ → ℝ}
    (τ : ℕ → Fin N → ℕ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n N (τ n) (θ₁ n) (θ₂ n))
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) :
    ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦
      μ.real {ω | δ < |hatSigmaMAD n (fun t ↦ f n t + ε t ω) / (σ : ℝ) - 1|})
      Filter.atTop (nhds 0) := by
  classical
  intro δ hδ
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  let z34 : ℝ := ProbabilityTheory.stdNormalQuantile (3 / 4)
  have hz34 : 0 < z34 := stdNormalQuantile_three_fourths_pos
  let δ₁ : ℝ := (σ : ℝ) * (δ' / 4) * z34
  let r_hi : ℝ := (σ : ℝ) * (1 + δ' / 2) * z34
  let r_lo : ℝ := (σ : ℝ) * (1 - 3 * δ' / 4) * z34
  have hr_hi_gt : (σ : ℝ) * z34 < r_hi := by dsimp [r_hi]; nlinarith [mul_pos hσ hz34]
  have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; nlinarith [mul_pos hσ hz34]
  have hr_lo_lt : r_lo < (σ : ℝ) * z34 := by dsimp [r_lo]; nlinarith [mul_pos hσ hz34]
  let p_hi : ℝ := (gaussianReal 0 (σ ^ 2)).real (Set.Icc (-r_hi) r_hi)
  let p_lo : ℝ := (gaussianReal 0 (σ ^ 2)).real (Set.Ioo (-r_lo) r_lo)
  let η_hi : ℝ := (p_hi - 1 / 2) / 2; let η_lo : ℝ := (1 / 2 - p_lo) / 2
  have hz_cdf : cdf (gaussianReal 0 1) z34 = 3 / 4 :=
    ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile (by norm_num) (by norm_num)
  have hη_hi : 0 < η_hi := by
    have heq := gaussianReal_symm_interval_eq hσ (by nlinarith [mul_pos hσ hz34] : 0 ≤ r_hi)
      Set.Ioo_subset_Icc_self Set.Subset.rfl
    have hcdf := hz_cdf.symm.trans_lt (TauCeti.Probability.strictMono_cdf_gaussianReal 0
      one_ne_zero ((lt_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hr_hi_gt)))
    dsimp [η_hi, p_hi]; linarith
  have hη_lo : 0 < η_lo := by
    have heq := gaussianReal_symm_interval_eq hσ hr_lo_pos.le Set.Subset.rfl Set.Ioo_subset_Icc_self
    have hcdf := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      ((div_lt_iff₀ hσ).mpr (by rw [mul_comm]; exact hr_lo_lt))).trans_eq hz_cdf
    dsimp [η_lo, p_lo]; linarith
  let Smed : ℕ → Set Ω := fun n ↦ {ω | ∃ _ : 3 ≤ n, let _ : NeZero (n - 2) := ⟨by omega⟩
    δ₁ < |ProbabilityTheory.centralSampleMedian
      (fun k : Fin (n - 2) ↦ secondDiff (fun t ↦ f n t + ε t ω) k.1)|}
  let Shi : ℕ → Set Ω := fun n ↦ {ω | η_hi * ((n - 2 : ℕ) : ℝ) ≤
    |(∑ k : Fin (n - 2), (Set.Icc (-r_hi) r_hi).indicator (fun _ ↦ (1 : ℝ))
        (secondDiff (fun t ↦ ε t ω) k.1)) - p_hi * ((n - 2 : ℕ) : ℝ)|}
  let Slo : ℕ → Set Ω := fun n ↦ {ω | η_lo * ((n - 2 : ℕ) : ℝ) ≤
    |(∑ k : Fin (n - 2), (Set.Ioo (-r_lo) r_lo).indicator (fun _ ↦ (1 : ℝ))
        (secondDiff (fun t ↦ ε t ω) k.1)) - p_lo * ((n - 2 : ℕ) : ℝ)|}
  have ht_med :=
    tendsto_centralSampleMedian_secondDiff_zero τ θ₁ θ₂ hf hσ μ ε hindep hlaw δ₁ (by positivity)
  have ht_hi :=
    tendsto_prob_filter_count_secondDiff hindep hlaw (Set.Icc (-r_hi) r_hi) measurableSet_Icc hη_hi
  have ht_lo :=
    tendsto_prob_filter_count_secondDiff hindep hlaw (Set.Ioo (-r_lo) r_lo) measurableSet_Ioo hη_lo
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω | δ < |hatSigmaMAD n (fun t ↦ f n t + ε t ω) / (σ : ℝ) - 1|} ≤
        μ.real (Smed n) + (μ.real (Shi n) + μ.real (Slo n)) := by
    filter_upwards [hf, eventually_linear_sub_two_ge (min η_hi η_lo) ((N : ℝ) + 2)
      (lt_min hη_hi hη_lo)] with n hfn ⟨hn3, hm_ge⟩
    have hm_pos : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm_hi : (N : ℝ) + 1 ≤ η_hi * ((n - 2 : ℕ) : ℝ) := (by linarith : (N : ℝ) + 1 ≤
      (N : ℝ) + 2).trans (hm_ge.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos))
    have hm_lo := hm_ge.trans (mul_le_mul_of_nonneg_right (min_le_right η_hi η_lo) hm_pos)
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
      ((measureReal_union_le (Smed n) (Shi n ∪ Slo n)).trans
        (add_le_add le_rfl (measureReal_union_le (Shi n) (Slo n))))
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot; rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    rcases hnot with ⟨hmed, hhi, hlo⟩
    simp only [Smed, Shi, Slo, Set.mem_ofPred_eq, not_exists, not_lt,
      sum_indicator_eq_card_filter] at hmed hhi hlo
    have hmy_le := hmed hn3; have : NeZero (n - 2) := ⟨by omega⟩
    let y : Fin (n - 2) → ℝ := fun k ↦ secondDiff (fun t ↦ f n t + ε t ω) k.1
    let z : Fin (n - 2) → ℝ := fun k ↦ secondDiff (fun t ↦ ε t ω) k.1
    let my : ℝ := ProbabilityTheory.centralSampleMedian y
    let w : Fin (n - 2) → ℝ := fun k ↦ |y k - my| / z34
    have hclean := clean_secondDiff_filter_le hfn (fun t ↦ ε t ω)
    have hcard_hi_gt := card_gt_half_of_perturbed_count hclean (by dsimp [η_hi]; ring) hm_hi
      (lt_of_not_ge hhi) (A := Set.Icc (-r_hi) r_hi) (P := fun k ↦ w k ≤ (σ : ℝ) * (1 + δ'))
      fun k heq hk ↦ by
        have hsub : |y k - my| ≤ r_hi + δ₁ := by
          change |secondDiff (fun t ↦ f n t + ε t ω) k.1 - my| ≤ r_hi + δ₁
          rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_le.mpr hk) hmy_le)
        exact (div_le_iff₀ hz34).mpr (hsub.trans (by dsimp [r_hi, δ₁]; nlinarith [mul_pos hσ hz34]))
    have hcard_lo_le := card_lt_half_of_perturbed_count hclean (by dsimp [η_lo]; ring) hm_lo
      (lt_of_not_ge hlo) (A := Set.Ioo (-r_lo) r_lo) (P := fun k ↦ w k < (σ : ℝ) * (1 - δ'))
      fun k heq hk ↦ by
        have hwy := (div_lt_iff₀ hz34).mp hk
        have hzk : |z k| < r_lo := by
          rw [show z k = (y k - my) + my by dsimp only [y, z]; rw [← heq]; ring]
          have := (abs_add_le (y k - my) my).trans_lt (add_lt_add_of_lt_of_le hwy hmy_le)
          linarith [show (σ : ℝ) * (1 - δ') * z34 + δ₁ = r_lo by dsimp [r_lo, δ₁]; ring]
        exact abs_lt.mp hzk
    have hmad_hi := (hatSigmaMAD_of_three_le hn3 _).trans_le
      (centralSampleMedian_le_of_card_gt w _ hcard_hi_gt)
    have hmad_lo := (le_centralSampleMedian_of_card_lt w _ hcard_lo_le).trans_eq
      (hatSigmaMAD_of_three_le hn3 _).symm
    have hlo_div : 1 - δ' ≤ hatSigmaMAD n (fun t ↦ f n t + ε t ω) / (σ : ℝ) :=
      (le_div_iff₀ hσ).mpr (by linarith)
    have hhi_div : hatSigmaMAD n (fun t ↦ f n t + ε t ω) / (σ : ℝ) ≤ 1 + δ' :=
      (div_le_iff₀ hσ).mpr (by linarith)
    exact absurd ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (min_le_left δ (1 / 2)))
      (not_le_of_gt hω)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht_med.add (ht_hi.add ht_lo))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

end MedianAndMADConsistency

end Papers.arxiv_2608_21122

end

end

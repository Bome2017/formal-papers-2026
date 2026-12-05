module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.ProductCayleyWalk
public import Papers.arxiv_2611_23180.SharpnessExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Near-Logarithmically Sparse Sharpness Examples (Theorem 2)

Cartesian-product abelian Cayley graphs proving Theorem 2 (`\label{th:sharp}`): for any positive
sequence `(a n)` with `1 ≪ log (a n) ≪ log n`, there exists a sequence of symmetric abelian Cayley
graphs `Cay (G n, S n)` with `|S n| ~ a n * log |G n|` on which the simple random walk satisfies the
product condition `gap * t_mix → ∞`, fails to exhibit cutoff, and has both sides of the
mixing-window estimate (`th:wmix`) of the same order `Θ(log n * log (a n))` for sufficiently
small `ε > 0`.

## Main declarations

- `ProbabilityTheory.fastCayleySet`: logarithmically supercritical random symmetric Cayley graphs on
  `ZMod (n + 1)` with `|S₁ n| ~ a n * log (n + 1)`, `gap(Γ₁) ≥ 1 / 3`, and `t_mix(Γ₁) ≪ log n`.
- `ProbabilityTheory.sharpnessGroup`, `ProbabilityTheory.sharpnessSet`,
  `ProbabilityTheory.theorem_two_sharpness`: Theorem 2 (`\label{th:sharp}`).

## Source correspondence

`draft.tex` (`arXiv:2611.23180v1`, Sections 1 and 3.3):
- `\label{th:sharp}`: `ProbabilityTheory.theorem_two_sharpness`.
-/

public section

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

open Filter Topology

section FastCayleyGraph

private lemma tendsto_log_nat_add_one_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_add_one_atTop

private lemma tendsto_a_of_log_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log : Tendsto (fun n ↦ Real.log (a n)) atTop atTop) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop_atTop] at ha_log ⊢
  intro b
  obtain ⟨N, hN⟩ := ha_log (max b 0)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : max b 0 ≤ Real.log (a n) := hN n hn
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_log (ha_pos n)] at h2
  linarith [Real.add_one_le_exp (max b 0), le_max_left b 0]

private lemma tendsto_a_le_rpow {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, a n ≤ (n + 1 : ℝ) ^ δ := by
  filter_upwards [tendsto_log_nat_add_one_atTop.eventually_gt_atTop 0,
    ha_ll.eventually (Iio_mem_nhds hδ)] with n hln hlt
  have hle : Real.log (a n) ≤ Real.log (n + 1 : ℝ) * δ := by
    have h1 := (div_lt_iff₀ hln).mp hlt |>.le
    linarith
  have hexp := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log (ha_pos n), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n + 1)] at hexp

/-- Degree parameter `d₁(n) = ⌊a_n log(n + 1) / 2⌋` for the fast-mixing coordinate `Γ₁`. -/
noncomputable def fastCayleyD (a : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (a n * Real.log (n + 1 : ℝ) / 2)

private def FastGoodAt (a : ℕ → ℝ) (n : ℕ) : Prop :=
  3 ≤ n ∧
  1 ≤ fastCayleyD a n ∧
  2 ≤ a n ∧
  a n * Real.log (n + 1 : ℝ) / 4 ≤ (fastCayleyD a n : ℝ) ∧
  2 * Real.sqrt (Real.log (n + 1 : ℝ) / fastCayleyD a n) ≤ 2 / 3 ∧
  (2 * (fastCayleyD a n : ℝ)) ^ 2 * (2 / (n + 1 : ℝ)) + (n + 1 : ℝ)⁻¹ < 1

private lemma fastGoodAt_eventually {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    (ha_log_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, FastGoodAt a n := by
  have hlog := tendsto_log_nat_add_one_atTop
  have ha_atTop := tendsto_a_of_log_atTop ha_pos ha_log_atTop
  have ha_log_mul : Tendsto (fun n ↦ a n * Real.log (n + 1 : ℝ) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (ha_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (ha_pos n).le hn) (by norm_num)
  have hd_ratio := tendsto_natFloor_div_atTop ha_log_mul
  have ha_rpow := tendsto_a_le_rpow ha_pos ha_log_ll (by norm_num : (0 : ℝ) < 1 / 8)
  have hlim_sq : Tendsto (fun n : ℕ ↦
      8 * (Real.log (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ (-3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_log_mul_rpow_atTop 2 (by norm_num : (-3 / 4 : ℝ) < 0))
  have hinv_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_add_one_atTop).congr
      fun n ↦ one_div (n + 1 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop 3, hlog.eventually_gt_atTop 1,
    ha_atTop.eventually_ge_atTop 36, ha_log_mul.eventually_ge_atTop 2,
    hd_ratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    ha_rpow, hlim_sq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hinv_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn3 _hlog1 ha36 _h2 hdr harpow hsq hinv
  have hd_ge : a n * Real.log (n + 1 : ℝ) / 4 ≤ (fastCayleyD a n : ℝ) := by
    have h := (le_div_iff₀ (by positivity : 0 < a n * Real.log (n + 1 : ℝ) / 2)).mp hdr
    change _ ≤ (fastCayleyD a n : ℝ) at h
    linarith
  have hd_pos : 1 ≤ fastCayleyD a n := Nat.floor_pos.mpr (by linarith)
  have hsqrt : 2 * Real.sqrt (Real.log (n + 1 : ℝ) / fastCayleyD a n) ≤ 2 / 3 := by
    have h1 : Real.log (n + 1 : ℝ) / fastCayleyD a n ≤ 1 / 9 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      have h9 : 9 * Real.log (n + 1 : ℝ) ≤ a n * Real.log (n + 1 : ℝ) / 4 := by
        nlinarith [show 0 ≤ Real.log (n + 1 : ℝ) by linarith]
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    linarith
  have hprob : (2 * (fastCayleyD a n : ℝ)) ^ 2 * (2 / (n + 1 : ℝ)) + (n + 1 : ℝ)⁻¹ < 1 := by
    have hd_le : (fastCayleyD a n : ℝ) ≤ a n * Real.log (n + 1 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have h2d : 2 * (fastCayleyD a n : ℝ) ≤ (n + 1 : ℝ) ^ (1 / 8 : ℝ) * Real.log (n + 1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right harpow (by linarith : 0 ≤ Real.log (n + 1 : ℝ))
      linarith
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have h1 := pow_le_pow_left₀ (by positivity) h2d 2
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 / (n + 1 : ℝ))
    have hrew : ((n + 1 : ℝ) ^ (1 / 8 : ℝ) * Real.log (n + 1 : ℝ)) ^ 2 * (2 / (n + 1 : ℝ)) =
        2 * (Real.log (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ (-3 / 4 : ℝ)) := by
      have hrp : ((n + 1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (n + 1 : ℝ)⁻¹ = (n + 1 : ℝ) ^ (-3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc ((n + 1 : ℝ) ^ (1 / 8 : ℝ) * Real.log (n + 1 : ℝ)) ^ 2 * (2 / (n + 1 : ℝ))
          = 2 * (Real.log (n + 1 : ℝ) ^ 2 * (((n + 1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (n + 1 : ℝ)⁻¹)) := by
            ring
        _ = _ := by rw [hrp]
    linarith
  exact ⟨hn3, hd_pos, by linarith, hd_ge, hsqrt, hprob⟩

private lemma exists_fastCayleyWitness {a : ℕ → ℝ} {n : ℕ} (hg : FastGoodAt a n) :
    ∃ ω : Fin (fastCayleyD a n + 0) → ZMod (n + 1),
      Function.Injective (signedElem 0 ω) ∧
        spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd 0 i)) <
          2 * Real.sqrt (Real.log (n + 1 : ℝ) / fastCayleyD a n) := by
  have hprob : (2 * ((0 : ℕ) + (fastCayleyD a n : ℝ) * (2 * (0 : ℕ) + 1))) ^ 2 *
      (2 / ((n + 1 : ℕ) : ℝ)) +
      (if (0 : ℕ) < 0 then (2 : ℝ) else 1) * ((n + 1 : ℕ) : ℝ)⁻¹ < 1 := by
    push_cast; simpa using hg.2.2.2.2.2
  have h := exists_good_signedElem_tuple 0 hg.2.1 (by omega : 2 * 0 + 1 ≤ n + 1) hprob
  exact ⟨h.choose, h.choose_spec.1, by simpa using h.choose_spec.2.1⟩

private noncomputable def fastCayleyWitness (a : ℕ → ℝ) (n : ℕ) (hg : FastGoodAt a n) :
    Fin (fastCayleyD a n + 0) → ZMod (n + 1) :=
  Classical.choose (exists_fastCayleyWitness hg)

private lemma fastCayleyWitness_spec {a : ℕ → ℝ} {n : ℕ} (hg : FastGoodAt a n) :
    let ω := fastCayleyWitness a n hg
    Function.Injective (signedElem 0 ω) ∧
      spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd 0 i)) <
        2 * Real.sqrt (Real.log (n + 1 : ℝ) / fastCayleyD a n) :=
  Classical.choose_spec (exists_fastCayleyWitness hg)

/-- Symmetric generating set `S₁(n) ⊆ ZMod (n + 1)` with `|S₁(n)| ~ a n * log (n + 1)`. -/
noncomputable def fastCayleySet (a : ℕ → ℝ) (n : ℕ) : Finset (ZMod (n + 1)) := by
  classical
  exact if hg : FastGoodAt a n then
    Finset.univ.image (signedElem 0 (fastCayleyWitness a n hg))
  else if n = 0 then {0} else {1, -1}

lemma fastCayleySet_nonempty (a : ℕ → ℝ) (n : ℕ) : (fastCayleySet a n).Nonempty := by
  classical
  by_cases hg : FastGoodAt a n
  · simp only [fastCayleySet, hg, ↓reduceDIte]
    exact Finset.image_nonempty.mpr ⟨(false, Sum.inr (⟨0, hg.2.1⟩, ⟨0, by norm_num⟩)),
      Finset.mem_univ _⟩
  · simp only [fastCayleySet, hg, ↓reduceDIte]
    split_ifs <;> simp

lemma fastCayleySet_symm (a : ℕ → ℝ) (n : ℕ) :
    ∀ s ∈ fastCayleySet a n, -s ∈ fastCayleySet a n := by
  classical
  by_cases hg : FastGoodAt a n
  · simp only [fastCayleySet, hg, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    rintro s ⟨⟨b, idx⟩, rfl⟩
    exact ⟨(!b, idx), signedElem_not 0 (fastCayleyWitness a n hg) b idx⟩
  · simp only [fastCayleySet, hg, ↓reduceDIte]
    split_ifs <;> simp [or_comm]

lemma fastCayleySet_zero_notMem (a : ℕ → ℝ) {n : ℕ} (hn1 : 1 ≤ n) :
    (0 : ZMod (n + 1)) ∉ fastCayleySet a n := by
  classical
  by_cases hg : FastGoodAt a n
  · simp only [fastCayleySet, hg, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨⟨b, idx⟩, h0⟩
    have hsp := fastCayleyWitness_spec hg
    have hflip := signedElem_not 0 (fastCayleyWitness a n hg) b idx
    rw [h0, neg_zero] at hflip
    have heq := hsp.1 (hflip.trans h0.symm)
    cases b <;> simp at heq
  · simp only [fastCayleySet, hg, ↓reduceDIte, show n ≠ 0 by omega, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton]
    have _instNt : Nontrivial (ZMod (n + 1)) := ZMod.nontrivial_iff.mpr (by omega)
    have hne : (1 : ZMod (n + 1)) ≠ 0 := one_ne_zero
    exact fun h ↦ by rcases h with h | h <;> [exact hne h.symm; exact hne (neg_eq_zero.mp h.symm)]

private lemma cayleyWalkDist_fastCayleySet_eq {a : ℕ → ℝ} {n : ℕ} (hg : FastGoodAt a n) :
    cayleyWalkDist (fastCayleySet a n) =
      randomSymmMeasure fun i ↦ fastCayleyWitness a n hg (Fin.castAdd 0 i) := by
  classical
  have hsp := fastCayleyWitness_spec hg
  ext x
  simp only [fastCayleySet, hg, ↓reduceDIte]
  rw [cayleyWalkDist_signedElem_eq hg.2.1 hsp.1 x]
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, one_mul, zero_mul, add_zero]
  rw [abelianConv_apply]
  refine (Finset.sum_eq_single (0 : ZMod (n + 1)) ?_ (by simp)).trans ?_
  · intro y _ hy0
    rw [symmIntervalDist_apply]
    simp [hy0.symm]
  · rw [symmIntervalDist_apply]
    simp

lemma isIrreducibleAbelianWalk_fastCayleySet (a : ℕ → ℝ) (n : ℕ) :
    IsIrreducibleAbelianWalk (cayleyWalkDist (fastCayleySet a n)) := by
  classical
  by_cases hg : FastGoodAt a n
  · have hsp := fastCayleyWitness_spec hg
    have hρ : spectralRadiusZMod (cayleyWalkDist (fastCayleySet a n)) < 2 / 3 := by
      rw [cayleyWalkDist_fastCayleySet_eq hg]
      exact lt_of_lt_of_le hsp.2 hg.2.2.2.2.1
    have hgap : 1 / 3 ≤ abelianWalkSpectralGap (cayleyWalkDist (fastCayleySet a n)) := by
      linarith [one_sub_spectralRadiusZMod_le_abelianWalkSpectralGap
        (isProbDist_cayleyWalkDist (fastCayleySet_nonempty a n))]
    exact isIrreducibleAbelianWalk_of_spectralGap_pos
      (isProbDist_cayleyWalkDist (fastCayleySet_nonempty a n)) (by linarith)
  · rw [isIrreducibleAbelianWalk_cayleyWalkDist_iff]
    simp only [fastCayleySet, hg, ↓reduceDIte]
    split_ifs with h0
    · rw [eq_top_iff]; intro x _
      have hv : x.val = 0 := by have hx := x.val_lt; omega
      have hx0 : x = 0 := ZMod.val_injective (n + 1) (hv.trans ZMod.val_zero.symm)
      subst hx0; exact AddSubgroup.zero_mem _
    · rw [eq_top_iff]; intro x _
      have h1 : (1 : ZMod (n + 1)) ∈ AddSubgroup.closure ({1, -1} : Set (ZMod (n + 1))) :=
        AddSubgroup.subset_closure (by simp)
      have hx : x = x.val • (1 : ZMod (n + 1)) := by simp [nsmul_eq_mul]
      rw [hx]; simp only [Finset.coe_insert, Finset.coe_singleton]; exact nsmul_mem h1 x.val

lemma fastCayleySet_card_tendsto {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    (ha_log_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((fastCayleySet a n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)))
      atTop (𝓝 1) := by
  classical
  have hlog := tendsto_log_nat_add_one_atTop
  have ha_atTop := tendsto_a_of_log_atTop ha_pos ha_log_atTop
  have ha_log_mul : Tendsto (fun n ↦ a n * Real.log (n + 1 : ℝ) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (ha_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (ha_pos n).le hn) (by norm_num)
  have hd_ratio := tendsto_natFloor_div_atTop ha_log_mul
  refine hd_ratio.congr' ?_
  filter_upwards [fastGoodAt_eventually ha_pos ha_log_atTop ha_log_ll,
    hlog.eventually_gt_atTop 0] with n hg hln
  have hsp := fastCayleyWitness_spec hg
  have hcard : (fastCayleySet a n).card = 2 * fastCayleyD a n := by
    simp only [fastCayleySet, hg, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ hsp.1, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
    ring
  rw [hcard]
  dsimp only [fastCayleyD]
  have ha_ne : a n ≠ 0 := (ha_pos n).ne'
  push_cast; field_simp [ha_ne, hln.ne']

lemma fastCayleySet_spectralGap_lower {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    (ha_log_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1 / 3 ≤ abelianWalkSpectralGap (cayleyWalkDist (fastCayleySet a n)) := by
  filter_upwards [fastGoodAt_eventually ha_pos ha_log_atTop ha_log_ll] with n hg
  have hsp := fastCayleyWitness_spec hg
  have hρ : spectralRadiusZMod (cayleyWalkDist (fastCayleySet a n)) < 2 / 3 := by
    rw [cayleyWalkDist_fastCayleySet_eq hg]
    exact lt_of_lt_of_le hsp.2 hg.2.2.2.2.1
  linarith [one_sub_spectralRadiusZMod_le_abelianWalkSpectralGap
    (isProbDist_cayleyWalkDist (fastCayleySet_nonempty a n))]

lemma fastCayleySet_stdMixTime_o_log {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    (ha_log_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      abelianWalkStdMixTime (cayleyWalkDist (fastCayleySet a n)) / Real.log (n + 1 : ℝ))
      atTop (𝓝 0) := by
  have hlog := tendsto_log_nat_add_one_atTop
  have ha_atTop := tendsto_a_of_log_atTop ha_pos ha_log_atTop
  have h_inv_log_a : Tendsto (fun n : ℕ ↦ (Real.log (a n))⁻¹) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ha_log_atTop).congr
      fun n : ℕ ↦ one_div (Real.log (a n))
  have h_inv_log_n : Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog).congr
      fun n : ℕ ↦ one_div (Real.log (n + 1 : ℝ))
  have h_ub : Tendsto (fun n : ℕ ↦ 4 * (4 * (Real.log (a n))⁻¹ + (Real.log (n + 1 : ℝ))⁻¹))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (((tendsto_const_nhds (x := (4 : ℝ))).mul h_inv_log_a).add h_inv_log_n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub ?_ ?_
  · filter_upwards with n
    exact div_nonneg (abelianWalkMixTime_nonneg _ _)
      (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))
  · have hratio_top : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / Real.log (a n)) atTop atTop := by
      have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (a n) / Real.log (n + 1 : ℝ) := by
        filter_upwards [ha_log_atTop.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n h1 h2
        exact div_pos h1 h2
      exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha_log_ll, hpos⟩)).congr
        fun n : ℕ ↦ by dsimp; rw [inv_div]
    have hr_half : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) ^ Nat.ceil (4 * Real.log (n + 1 : ℝ) / Real.log (a n))) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) |>.comp ?_
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        hratio_top) (M : ℝ)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h4 : (M : ℝ) ≤ 4 * Real.log (n + 1 : ℝ) / Real.log (a n) := by
        simpa [mul_div_assoc] using hN n hn
      exact_mod_cast h4.trans (Nat.le_ceil _)
    have hnsqrt : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_add_one_atTop |>.congr fun n ↦ by dsimp; rw [neg_div]
    filter_upwards [fastGoodAt_eventually ha_pos ha_log_atTop ha_log_ll,
      hlog.eventually_gt_atTop 0, ha_atTop.eventually_gt_atTop 256,
      ha_log_atTop.eventually_gt_atTop 0,
      hr_half.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * Real.exp 1))),
      hnsqrt.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * Real.exp 1)))] with
      n hg hln ha256 hla hhalf hn_lim
    let r := Nat.ceil (4 * Real.log (n + 1 : ℝ) / Real.log (a n))
    let ρ := 2 * Real.sqrt (Real.log (n + 1 : ℝ) / fastCayleyD a n)
    have hsp := fastCayleyWitness_spec hg
    have hρ_lt : spectralRadiusZMod (cayleyWalkDist (fastCayleySet a n)) ≤ ρ := by
      rw [cayleyWalkDist_fastCayleySet_eq hg]; exact hsp.2.le
    have hρ_ub : ρ ≤ (a n) ^ (-1 / 4 : ℝ) := by
      have ha_pos' : 0 < a n := by linarith
      have hd_ge := hg.2.2.2.1
      have hdiv : Real.log (n + 1 : ℝ) / fastCayleyD a n ≤ 4 / a n := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hg.2.1) ha_pos']
        linarith
      have hsq := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
      have hrp : 4 / Real.sqrt (a n) ≤ (a n) ^ (-1 / 4 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
        have hsq4 : (Real.sqrt (a n)) ^ 4 = a n ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha_pos'.le]
        have hrp4 : ((a n) ^ (-1 / 4 : ℝ)) ^ 4 = (a n)⁻¹ := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul ha_pos'.le]
          norm_num; exact Real.rpow_neg_one (a n)
        rw [div_pow, hsq4, hrp4, div_le_iff₀ (by positivity)]
        calc (4 : ℝ) ^ 4 ≤ a n := by linarith
          _ = (a n)⁻¹ * a n ^ 2 := by field_simp [ha_pos'.ne']
      have hρ_eq : ρ = 2 * (Real.sqrt (Real.log (n + 1 : ℝ)) / Real.sqrt (fastCayleyD a n)) := by
        dsimp [ρ]; rw [Real.sqrt_div (by positivity)]
      have h24 : 2 * (2 / Real.sqrt (a n)) = 4 / Real.sqrt (a n) := by ring
      linarith
    have hbound : Real.sqrt (n + 1 : ℝ) * ρ ^ (r + 1) + (1 / 2 : ℝ) ^ r ≤ 1 / (2 * Real.exp 1) := by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have ha_pos' : 0 < a n := by linarith
      have hρ_nn : 0 ≤ ρ := by positivity
      have hpow : ρ ^ (r + 1) ≤ (a n) ^ (-((r + 1 : ℕ) : ℝ) / 4) := by
        refine (pow_le_pow_left₀ hρ_nn hρ_ub (r + 1)).trans_eq ?_
        rw [← Real.rpow_natCast _ (r + 1), ← Real.rpow_mul ha_pos'.le]
        congr 1; ring
      have hlog_ge : Real.log (n + 1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 4 * Real.log (a n) := by
        have h1 : 4 * Real.log (n + 1 : ℝ) / Real.log (a n) ≤ (r : ℝ) := Nat.le_ceil _
        have h2 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
        have h3 := (div_le_iff₀ hla).mp (h1.trans h2)
        linarith
      have hpow_le : (a n) ^ (-((r + 1 : ℕ) : ℝ) / 4) ≤ (n + 1 : ℝ)⁻¹ := by
        calc (a n) ^ (-((r + 1 : ℕ) : ℝ) / 4)
            = Real.exp (-(((r + 1 : ℕ) : ℝ) / 4 * Real.log (a n))) := by
              rw [Real.rpow_def_of_pos ha_pos']; congr 1; ring
          _ ≤ Real.exp (-Real.log (n + 1 : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hlog_ge)
          _ = (n + 1 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
      have hfirst : Real.sqrt (n + 1 : ℝ) * ρ ^ (r + 1) ≤ (n + 1 : ℝ) ^ (-1 / 2 : ℝ) := by
        calc Real.sqrt (n + 1 : ℝ) * ρ ^ (r + 1)
            ≤ Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (hpow.trans hpow_le) (Real.sqrt_nonneg _)
          _ = (n + 1 : ℝ) ^ (-1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
              congr 1; norm_num
      have hsum_exp : 1 / (4 * Real.exp 1) + 1 / (4 * Real.exp 1) = 1 / (2 * Real.exp 1) := by
        ring
      linarith
    have htmix := abelianWalkStdMixTime_le_of_spectralRadiusZMod_le
      (isProbDist_cayleyWalkDist (fastCayleySet_nonempty a n)) hρ_lt r (by push_cast; exact hbound)
    have hr_ub : (r : ℝ) ≤ 4 * Real.log (n + 1 : ℝ) / Real.log (a n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv_le : abelianWalkStdMixTime (cayleyWalkDist (fastCayleySet a n)) /
        Real.log (n + 1 : ℝ) ≤ 4 * (4 * (Real.log (a n))⁻¹ + (Real.log (n + 1 : ℝ))⁻¹) := by
      refine (div_le_div_of_nonneg_right htmix hln.le).trans ?_
      have h1 : 4 * (r : ℝ) / Real.log (n + 1 : ℝ) ≤
          4 * (4 * Real.log (n + 1 : ℝ) / Real.log (a n) + 1) / Real.log (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_ub (by norm_num)) hln.le
      refine h1.trans_eq ?_
      field_simp [hln.ne', hla.ne']
    exact hdiv_le

end FastCayleyGraph

section TheoremTwoSharpness

/-- Group `G_n = ZMod (n + 1) × ZMod (max 1 ⌊a_n^3⌋ + 1)` from Theorem 2 (`\label{th:sharp}`). -/
noncomputable abbrev sharpnessGroup (a : ℕ → ℝ) (n : ℕ) : Type :=
  ZMod (n + 1) × ZMod (max 1 (Nat.floor (a n ^ 3)) + 1)

/-- Symmetric generating set `S_n ⊆ sharpnessGroup a n` from Theorem 2 (`\label{th:sharp}`). -/
noncomputable def sharpnessSet (a : ℕ → ℝ) (n : ℕ) : Finset (sharpnessGroup a n) :=
  prodCayleySet (fastCayleySet a n)
    (polySharpnessSet (1 / 3) (by norm_num) (by norm_num) (max 1 (Nat.floor (a n ^ 3))))

private lemma tendsto_k2_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop) :
    Tendsto (fun n ↦ max 1 (Nat.floor (a n ^ 3))) atTop atTop := by
  have ha := tendsto_a_of_log_atTop ha_pos ha_log_atTop
  have ha3 : Tendsto (fun n ↦ a n ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp ha
  rw [tendsto_atTop_atTop] at ha3 ⊢
  intro M
  obtain ⟨N, hN⟩ := ha3 (M : ℝ)
  refine ⟨N, fun n hn ↦ ?_⟩
  exact le_max_of_le_right (Nat.le_floor (hN n hn))

private lemma sharpness_log_a_ratio {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    {c_mix2 C_mix : ℝ} (hc_mix2 : 0 < c_mix2) (hC_mix : 0 < C_mix)
    (hS_ne : ∀ n, (sharpnessSet a n).Nonempty)
    (hS_card_base : Tendsto (fun n : ℕ ↦
      ((sharpnessSet a n).card : ℝ) / (a n * Real.log (n + 1 : ℝ))) atTop (𝓝 1))
    (htmix_bounds : ∀ᶠ n : ℕ in atTop,
      c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) ≤
        abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) ∧
      abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) ≤
        C_mix * Real.log (n + 1 : ℝ) * Real.log (a n)) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) * Real.log (a n) ≤
        max 1 (Real.log (1 / (abelianWalkMinProb (cayleyWalkDist (sharpnessSet a n))
          (isProbDist_cayleyWalkDist (hS_ne n)) *
          abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n))))) ∧
      max 1 (Real.log (1 / (abelianWalkMinProb (cayleyWalkDist (sharpnessSet a n))
          (isProbDist_cayleyWalkDist (hS_ne n)) *
          abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n))))) ≤
        2 * Real.log (a n) := by
  have hlog := tendsto_log_nat_add_one_atTop
  let B : ℝ := max 4 (4 * (Real.log 4 + |Real.log (1 / (2 * C_mix))| + |Real.log (2 / c_mix2)| + 1))
  filter_upwards [hlog.eventually_gt_atTop 0, ha_log_atTop.eventually_ge_atTop B,
    hS_card_base (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    htmix_bounds] with n hln hlaB ⟨hS_lo, hS_hi⟩ ⟨htm_lo, htm_hi⟩
  have hla : 4 ≤ Real.log (a n) := (le_max_left _ _).trans hlaB
  have hB2 : 4 * (Real.log 4 + |Real.log (1 / (2 * C_mix))| + |Real.log (2 / c_mix2)| + 1) ≤
      Real.log (a n) := (le_max_right _ _).trans hlaB
  have hminp : abelianWalkMinProb (cayleyWalkDist (sharpnessSet a n))
      (isProbDist_cayleyWalkDist (hS_ne n)) = ((sharpnessSet a n).card : ℝ)⁻¹ :=
    abelianWalkMinProb_cayleyWalkDist (hS_ne n)
  have htm_pos : 0 < abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) := by
    have : 0 < c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) := by positivity
    linarith
  have ha_n : 0 < a n := ha_pos n
  have hS_lo' : (1 / 2 : ℝ) * (a n * Real.log (n + 1 : ℝ)) ≤ ((sharpnessSet a n).card : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hS_lo
  have hS_hi' : ((sharpnessSet a n).card : ℝ) ≤ 2 * (a n * Real.log (n + 1 : ℝ)) :=
    (div_le_iff₀ (by positivity)).mp hS_hi
  have harg_eq : 1 / (abelianWalkMinProb (cayleyWalkDist (sharpnessSet a n))
      (isProbDist_cayleyWalkDist (hS_ne n)) *
      abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n))) =
      ((sharpnessSet a n).card : ℝ) /
        abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) := by
    rw [hminp, one_div, mul_inv, inv_inv, div_eq_mul_inv]
  rw [harg_eq]
  have hratio_lo : (1 / (2 * C_mix)) * (a n / Real.log (a n)) ≤
      ((sharpnessSet a n).card : ℝ) /
        abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) := by
    have h1 : (1 / 2 : ℝ) * (a n * Real.log (n + 1 : ℝ)) /
        (C_mix * Real.log (n + 1 : ℝ) * Real.log (a n)) ≤
        ((sharpnessSet a n).card : ℝ) /
          abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) :=
      div_le_div₀ (by positivity) hS_lo' htm_pos htm_hi
    refine h1.trans_eq' ?_
    field_simp [hln.ne', (by linarith : Real.log (a n) ≠ 0), hC_mix.ne']
  have hratio_hi : ((sharpnessSet a n).card : ℝ) /
      abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) ≤
      (2 / c_mix2) * (a n / Real.log (a n)) := by
    have h1 : ((sharpnessSet a n).card : ℝ) /
        abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n)) ≤
        2 * (a n * Real.log (n + 1 : ℝ)) / (c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n)) :=
      div_le_div₀ (by positivity) hS_hi' (by positivity) htm_lo
    refine h1.trans_eq ?_
    field_simp [hln.ne', (by linarith : Real.log (a n) ≠ 0), hc_mix2.ne']
  have hlog_lla_nn : 0 ≤ Real.log (Real.log (a n)) := Real.log_nonneg (by linarith)
  have hlog_lla_ub : Real.log (Real.log (a n)) ≤ Real.log 4 + Real.log (a n) / 4 := by
    have hsub := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (a n) / 4)
    have hmul : Real.log (Real.log (a n)) = Real.log 4 + Real.log (Real.log (a n) / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      congr 1; ring
    linarith
  have hlog_lo : (1 / 4 : ℝ) * Real.log (a n) ≤
      Real.log (((sharpnessSet a n).card : ℝ) /
        abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n))) := by
    have h1 := Real.log_le_log (by positivity) hratio_lo
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div ha_n.ne' (by linarith)] at h1
    have h2 : -|Real.log (1 / (2 * C_mix))| ≤ Real.log (1 / (2 * C_mix)) := neg_abs_le _
    have h3 : 0 ≤ |Real.log (2 / c_mix2)| := abs_nonneg _
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hlog_hi : Real.log (((sharpnessSet a n).card : ℝ) /
      abelianWalkStdMixTime (cayleyWalkDist (sharpnessSet a n))) ≤ 2 * Real.log (a n) := by
    have h1 := Real.log_le_log
      (div_pos (Nat.cast_pos.mpr (hS_ne n).card_pos) htm_pos) hratio_hi
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div ha_n.ne' (by linarith)] at h1
    have h2 : Real.log (2 / c_mix2) ≤ |Real.log (2 / c_mix2)| := le_abs_self _
    have h3 : 0 ≤ |Real.log (1 / (2 * C_mix))| := abs_nonneg _
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  exact ⟨le_max_of_le_right hlog_lo, max_le (by linarith) hlog_hi⟩

/-- **Theorem 2 (`th:sharp`, near-logarithmic sharpness)**:
For any positive sequence `(a n)` with `1 ≪ log (a n) ≪ log n`, there exist finite abelian groups
`(G n)` and symmetric generating sets `S n ⊆ G n` such that:
1. `S n` is nonempty, symmetric, avoids `0` for `n ≥ 1`, and induces an irreducible walk;
2. `|S n| ~ a n * log |G n|`;
3. the product condition `gap(μ_n) * t_mix(μ_n) → ∞` holds;
4. the simple random walk on `Cay(G n, S n)` does not exhibit cutoff; and
5. for all sufficiently small `ε > 0`, both sides of the mixing-window bound (`th:wmix`) have
   the same order `Θ(log n * log (a n))`. -/
theorem theorem_two_sharpness (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_log_atTop : Tendsto (fun n ↦ Real.log (a n)) atTop atTop)
    (ha_log_ll : Tendsto (fun n ↦ Real.log (a n) / Real.log (n + 1 : ℝ)) atTop (𝓝 0)) :
    ∃ (G : ℕ → Type) (_ : ∀ n, AddCommGroup (G n)) (_ : ∀ n, Fintype (G n))
      (_ : ∀ n, DecidableEq (G n)) (S : ∀ n, Finset (G n)),
      (∀ n, (S n).Nonempty) ∧
      (∀ n, ∀ s ∈ S n, -s ∈ S n) ∧
      (∀ n, 1 ≤ n → (0 : G n) ∉ S n) ∧
      (∀ n, IsIrreducibleAbelianWalk (cayleyWalkDist (S n))) ∧
      Tendsto (fun n : ℕ ↦ ((S n).card : ℝ) / (a n * Real.log (Fintype.card (G n) : ℝ)))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        abelianWalkSpectralGap (cayleyWalkDist (S n)) *
          abelianWalkStdMixTime (cayleyWalkDist (S n))) atTop atTop ∧
      ¬ AbelianWalkHasCutoff G (fun n ↦ cayleyWalkDist (S n)) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
            ∀ᶠ n : ℕ in atTop,
              ∀ hμ : IsProbDist (cayleyWalkDist (S n)),
                c₁ * abelianWalkWmixBound (cayleyWalkDist (S n)) hμ
                  ((1 + Real.sqrt (550 * (Nat.ceil (Real.log (1 / ε)) : ℝ))) / ε ^ 3) ≤
                  abelianWalkMixWindow (cayleyWalkDist (S n)) ε ∧
                abelianWalkMixWindow (cayleyWalkDist (S n)) ε ≤
                  c₂ * abelianWalkWmixBound (cayleyWalkDist (S n)) hμ
                    ((1 + Real.sqrt (550 * (Nat.ceil (Real.log (1 / ε)) : ℝ))) / ε ^ 3) := by
  let k₂ : ℕ → ℕ := fun n ↦ max 1 (Nat.floor (a n ^ 3))
  let S₁ : ∀ n : ℕ, Finset (ZMod (n + 1)) := fun n ↦ fastCayleySet a n
  let S₂ : ∀ n : ℕ, Finset (ZMod (k₂ n + 1)) := fun n ↦
    polySharpnessSet (1 / 3) (by norm_num) (by norm_num) (k₂ n)
  let S : ∀ n : ℕ, Finset (sharpnessGroup a n) := fun n ↦ sharpnessSet a n
  have hS₁_ne : ∀ n, (S₁ n).Nonempty := fun n ↦ fastCayleySet_nonempty a n
  have hS₂_ne : ∀ n, (S₂ n).Nonempty := fun n ↦ polySharpnessSet_nonempty _ _ _ _
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ prodCayleySet_nonempty (hS₁_ne n)
  have hk₂_pos : ∀ n, 1 ≤ k₂ n := fun n ↦ le_max_left 1 _
  have hNt₂ : ∀ n, Nontrivial (ZMod (k₂ n + 1)) := fun n ↦
    ZMod.nontrivial_iff.mpr (by have := hk₂_pos n; omega)
  have hS₂_zero : ∀ n, (0 : ZMod (k₂ n + 1)) ∉ S₂ n := fun n ↦
    polySharpnessSet_zero_notMem _ _ _ (hk₂_pos n)
  have hirr₁ : ∀ n, IsIrreducibleAbelianWalk (cayleyWalkDist (S₁ n)) := fun n ↦
    isIrreducibleAbelianWalk_fastCayleySet a n
  have hirr₂ : ∀ n, IsIrreducibleAbelianWalk (cayleyWalkDist (S₂ n)) := fun n ↦
    isIrreducibleAbelianWalk_polySharpnessSet _ _ _ _
  have hprob₁ : ∀ n, IsProbDist (cayleyWalkDist (S₁ n)) := fun n ↦
    isProbDist_cayleyWalkDist (hS₁_ne n)
  have hprob₂ : ∀ n, IsProbDist (cayleyWalkDist (S₂ n)) := fun n ↦
    isProbDist_cayleyWalkDist (hS₂_ne n)
  have hμ_eq : ∀ n ≥ 1, cayleyWalkDist (S n) =
      prodWalkDist (((S₁ n).card : ℝ) / (S n).card) (((S₂ n).card : ℝ) / (S n).card)
        (cayleyWalkDist (S₁ n)) (cayleyWalkDist (S₂ n)) := fun n hn1 ↦
    cayleyWalkDist_prodCayleySet_eq (hS₁_ne n) (hS₂_ne n)
      (fastCayleySet_zero_notMem a hn1) (hS₂_zero n)
  have hθ_sum : ∀ n ≥ 1,
      ((S₁ n).card : ℝ) / (S n).card + ((S₂ n).card : ℝ) / (S n).card = 1 := by
    intro n hn1
    have hc : (S n).card = (S₁ n).card + (S₂ n).card :=
      prodCayleySet_card (fastCayleySet_zero_notMem a hn1) (hS₂_zero n)
    rw [← add_div, hc, Nat.cast_add]; exact div_self (by positivity)
  have ha_atTop := tendsto_a_of_log_atTop ha_pos ha_log_atTop
  have hlog := tendsto_log_nat_add_one_atTop
  have hk₂_top : Tendsto k₂ atTop atTop := tendsto_k2_atTop ha_pos ha_log_atTop
  have hk₂_cube : Tendsto (fun n : ℕ ↦ ((k₂ n + 1 : ℝ) / a n ^ 3)) atTop (𝓝 1) := by
    have hinv3 : Tendsto (fun n : ℕ ↦ (a n ^ 3)⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp ha_atTop)).congr fun n ↦ one_div (a n ^ 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv3) ?_ ?_
    · filter_upwards [ha_atTop.eventually_ge_atTop 1] with n ha1
      have ha3 : (1 : ℝ) ≤ a n ^ 3 := one_le_pow₀ ha1
      have hk_eq : k₂ n = Nat.floor (a n ^ 3) := max_eq_right (Nat.le_floor (by exact_mod_cast ha3))
      rw [le_div_iff₀ (by positivity), one_mul, hk_eq]
      exact (Nat.lt_floor_add_one (a n ^ 3)).le
    · filter_upwards [ha_atTop.eventually_ge_atTop 1] with n ha1
      have ha3 : (1 : ℝ) ≤ a n ^ 3 := one_le_pow₀ ha1
      have hk_eq : k₂ n = Nat.floor (a n ^ 3) := max_eq_right (Nat.le_floor (by exact_mod_cast ha3))
      have hfl : (Nat.floor (a n ^ 3) : ℝ) ≤ a n ^ 3 := Nat.floor_le (by positivity)
      rw [hk_eq, add_div, one_div]
      exact add_le_add ((div_le_one (by positivity)).mpr hfl) le_rfl
  have hk₂_rpow : Tendsto (fun n : ℕ ↦ (k₂ n + 1 : ℝ) ^ (1 / 3 : ℝ) / a n) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / 3) (Or.inl one_ne_zero)
    have hlim : Tendsto (fun n : ℕ ↦ ((k₂ n + 1 : ℝ) / a n ^ 3) ^ (1 / 3 : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.one_rpow] using (hcont.tendsto.comp hk₂_cube)
    refine hlim.congr fun n ↦ ?_
    have ha_n : 0 < a n := ha_pos n
    rw [Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (a n) 3, ← Real.rpow_mul ha_n.le]
    norm_num
  have hS₂_card : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / a n) atTop (𝓝 1) := by
    have hpoly : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / (k₂ n + 1 : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 1) :=
      (polySharpness_card_tendsto (1 / 3) (by norm_num) (by norm_num)).comp hk₂_top
    have h0 : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / (k₂ n + 1 : ℝ) ^ (1 / 3 : ℝ) *
        ((k₂ n + 1 : ℝ) ^ (1 / 3 : ℝ) / a n)) atTop (𝓝 1) := by
      simpa using hpoly.mul hk₂_rpow
    refine h0.congr' ?_
    filter_upwards with n
    have hpos : (k₂ n + 1 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hpos, (ha_pos n).ne']
  have hS₁_card := fastCayleySet_card_tendsto ha_pos ha_log_atTop ha_log_ll
  have hS₂_o_S₁ : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)))
      atTop (𝓝 0) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog).congr fun n : ℕ ↦ one_div _
    have h0 : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / a n * (Real.log (n + 1 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using hS₂_card.mul hinv_log
    refine h0.congr fun n ↦ ?_
    ring
  have hS_card_base : Tendsto (fun n : ℕ ↦ ((S n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦
        ((S₁ n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)) +
          ((S₂ n).card : ℝ) / (a n * Real.log (n + 1 : ℝ))) atTop (𝓝 1) := by
      simpa using hS₁_card.add hS₂_o_S₁
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hc : (S n).card = (S₁ n).card + (S₂ n).card :=
      prodCayleySet_card (fastCayleySet_zero_notMem a hn1) (hS₂_zero n)
    rw [hc]; push_cast; ring
  have hlog_k₂_div_a : Tendsto (fun n : ℕ ↦ Real.log (k₂ n + 1 : ℝ) / Real.log (a n))
      atTop (𝓝 3) := by
    have hlog_cube : Tendsto (fun n : ℕ ↦ Real.log ((k₂ n + 1 : ℝ) / a n ^ 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hk₂_cube
    have hinv_la : Tendsto (fun n : ℕ ↦ (Real.log (a n))⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ha_log_atTop).congr fun n : ℕ ↦ one_div _
    have h0 : Tendsto (fun n : ℕ ↦
        Real.log ((k₂ n + 1 : ℝ) / a n ^ 3) * (Real.log (a n))⁻¹ + 3) atTop (𝓝 3) := by
      simpa using (hlog_cube.mul hinv_la).add (tendsto_const_nhds (x := (3 : ℝ)))
    refine h0.congr' ?_
    filter_upwards [ha_log_atTop.eventually_gt_atTop 0] with n hla
    have ha_n : 0 < a n := ha_pos n
    have hdiv : Real.log ((k₂ n + 1 : ℝ) / a n ^ 3) =
        Real.log (k₂ n + 1 : ℝ) - 3 * Real.log (a n) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
    rw [hdiv]; field_simp [hla.ne']; ring
  have hlogG_ratio : Tendsto (fun n : ℕ ↦
      Real.log (Fintype.card (sharpnessGroup a n) : ℝ) / Real.log (n + 1 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (k₂ n + 1 : ℝ) / Real.log (n + 1 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (Real.log (k₂ n + 1 : ℝ) / Real.log (a n)) *
            (Real.log (a n) / Real.log (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using hlog_k₂_div_a.mul ha_log_ll
      refine h0.congr' ?_
      filter_upwards [ha_log_atTop.eventually_gt_atTop 0] with n hla
      field_simp [hla.ne']
    have h0 : Tendsto (fun n : ℕ ↦ 1 + Real.log (k₂ n + 1 : ℝ) / Real.log (n + 1 : ℝ))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    refine h0.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hln
    have hfc : (Fintype.card (sharpnessGroup a n) : ℝ) = (n + 1 : ℝ) * (k₂ n + 1 : ℝ) := by
      change (Fintype.card (ZMod (n + 1) × ZMod (k₂ n + 1)) : ℝ) = _
      rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; rfl
    rw [hfc, Real.log_mul (by positivity) (by positivity)]
    field_simp [hln.ne']
  have hS_card_G : Tendsto (fun n : ℕ ↦
      ((S n).card : ℝ) / (a n * Real.log (Fintype.card (sharpnessGroup a n) : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (((S n).card : ℝ) / (a n * Real.log (n + 1 : ℝ))) /
          (Real.log (Fintype.card (sharpnessGroup a n) : ℝ) / Real.log (n + 1 : ℝ)))
        atTop (𝓝 (1 / 1)) :=
      (hS_card_base.div hlogG_ratio one_ne_zero).congr fun _ ↦ rfl
    rw [div_one] at h0
    refine h0.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0, ha_log_atTop.eventually_gt_atTop 0] with n hln _hla
    have hpos_g : Real.log (Fintype.card (sharpnessGroup a n) : ℝ) ≠ 0 := by
      have hfc : (Fintype.card (sharpnessGroup a n) : ℝ) = (n + 1 : ℝ) * (k₂ n + 1 : ℝ) := by
        change (Fintype.card (ZMod (n + 1) × ZMod (k₂ n + 1)) : ℝ) = _
        rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; rfl
      rw [hfc, Real.log_mul (by positivity) (by positivity)]
      have hlk : 0 ≤ Real.log (k₂ n + 1 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (k₂ n))
      linarith
    field_simp [hln.ne', hpos_g, (ha_pos n).ne']
  have hθ₁_lim : Tendsto (fun n : ℕ ↦ ((S₁ n).card : ℝ) / (S n).card) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (((S₁ n).card : ℝ) / (a n * Real.log (n + 1 : ℝ))) /
          (((S n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)))) atTop (𝓝 (1 / 1)) :=
      (hS₁_card.div hS_card_base one_ne_zero).congr fun _ ↦ rfl
    rw [div_one] at h0
    refine h0.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hln
    field_simp [(ha_pos n).ne', hln.ne']
  have hθ₂_lim : Tendsto (fun n : ℕ ↦
      (((S₂ n).card : ℝ) / (S n).card) * Real.log (n + 1 : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (((S₂ n).card : ℝ) / a n) /
          (((S n).card : ℝ) / (a n * Real.log (n + 1 : ℝ)))) atTop (𝓝 (1 / 1)) :=
      (hS₂_card.div hS_card_base one_ne_zero).congr fun _ ↦ rfl
    rw [div_one] at h0
    refine h0.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hln
    field_simp [(ha_pos n).ne', hln.ne']
  obtain ⟨c_mix2, hc_mix2, N_lo2, hN_lo2⟩ :=
    polySharpness_stdMixTime_lower (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨C_mix2, hC_mix2, N_hi2, hN_hi2⟩ :=
    polySharpness_stdMixTime_upper (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨c_gap2, hc_gap2, hc_gap2_all⟩ :=
    polySharpness_spectralGap_lower (1 / 3) (by norm_num) (by norm_num)
  have htmix2_bounds : ∀ᶠ n : ℕ in atTop,
      (2 * c_mix2) * Real.log (a n) ≤ abelianWalkStdMixTime (cayleyWalkDist (S₂ n)) ∧
      abelianWalkStdMixTime (cayleyWalkDist (S₂ n)) ≤ (4 * C_mix2) * Real.log (a n) := by
    filter_upwards [hk₂_top.eventually_ge_atTop N_lo2, hk₂_top.eventually_ge_atTop N_hi2,
      ha_log_atTop.eventually_gt_atTop 0,
      hlog_k₂_div_a (Icc_mem_nhds (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4))] with
      n hk_lo hk_hi hla ⟨h2k, hk4⟩
    have hlo := hN_lo2 (k₂ n) hk_lo
    have hhi := hN_hi2 (k₂ n) hk_hi
    have h2l : 2 * Real.log (a n) ≤ Real.log (k₂ n + 1 : ℝ) := (le_div_iff₀ hla).mp h2k
    have hl4 : Real.log (k₂ n + 1 : ℝ) ≤ 4 * Real.log (a n) := (div_le_iff₀ hla).mp hk4
    exact ⟨by nlinarith, by nlinarith⟩
  have htmix1_o := fastCayleySet_stdMixTime_o_log ha_pos ha_log_atTop ha_log_ll
  have htmix_bounds : ∀ᶠ n : ℕ in atTop,
      c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) ≤
        abelianWalkStdMixTime (cayleyWalkDist (S n)) ∧
      abelianWalkStdMixTime (cayleyWalkDist (S n)) ≤
        3 * (1 + 8 * C_mix2) * Real.log (n + 1 : ℝ) * Real.log (a n) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hlog.eventually_gt_atTop 0,
      ha_log_atTop.eventually_ge_atTop 1,
      hθ₁_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hθ₂_lim (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      htmix1_o.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      htmix2_bounds] with n hn1 hln hla hθ1_ge ⟨hθ2_lo, hθ2_hi⟩ htm1 ⟨htm2_lo, htm2_hi⟩
    have hθ₁_pos : 0 < ((S₁ n).card : ℝ) / (S n).card := by positivity
    have hθ₂_pos : 0 < ((S₂ n).card : ℝ) / (S n).card := by positivity
    have hε_pos : 0 < (1 / (2 * Real.exp 1) : ℝ) := by positivity
    have hge := abelianWalkMixTime_prodWalkDist_ge_right hθ₁_pos hθ₂_pos (hθ_sum n hn1)
      (hprob₁ n) (hprob₂ n) (hirr₁ n) (hirr₂ n) hε_pos
    rw [← hμ_eq n hn1, ← abelianWalkStdMixTime_def, ← abelianWalkStdMixTime_def] at hge
    have hθ2_le : ((S₂ n).card : ℝ) / (S n).card ≤ 2 / Real.log (n + 1 : ℝ) :=
      (le_div_iff₀ hln).mpr hθ2_hi
    have hθ2_ge : 1 / (2 * Real.log (n + 1 : ℝ)) ≤ ((S₂ n).card : ℝ) / (S n).card := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlo : c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) ≤
        abelianWalkStdMixTime (cayleyWalkDist (S n)) := by
      refine hge.trans' ?_
      rw [le_div_iff₀ hθ₂_pos]
      calc c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) * (((S₂ n).card : ℝ) / (S n).card)
          ≤ c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) * (2 / Real.log (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hθ2_le (by positivity)
        _ = (2 * c_mix2) * Real.log (a n) := by field_simp [hln.ne']
        _ ≤ abelianWalkStdMixTime (cayleyWalkDist (S₂ n)) := htm2_lo
    have hle := abelianWalkStdMixTime_prodWalkDist_le hθ₁_pos hθ₂_pos (hθ_sum n hn1)
      (hprob₁ n) (hprob₂ n) (hirr₁ n) (hirr₂ n)
    rw [← hμ_eq n hn1] at hle
    have htm1_le : abelianWalkStdMixTime (cayleyWalkDist (S₁ n)) /
        (((S₁ n).card : ℝ) / (S n).card) ≤ Real.log (n + 1 : ℝ) * Real.log (a n) := by
      have h1 : abelianWalkStdMixTime (cayleyWalkDist (S₁ n)) ≤ (1 / 2) * Real.log (n + 1 : ℝ) :=
        (div_lt_iff₀ hln).mp htm1 |>.le
      rw [div_le_iff₀ hθ₁_pos]
      calc abelianWalkStdMixTime (cayleyWalkDist (S₁ n))
          ≤ (1 / 2) * Real.log (n + 1 : ℝ) := h1
        _ ≤ Real.log (n + 1 : ℝ) * Real.log (a n) * (1 / 2) := by
            nlinarith [show 1 ≤ Real.log (a n) from hla]
        _ ≤ Real.log (n + 1 : ℝ) * Real.log (a n) * (((S₁ n).card : ℝ) / (S n).card) :=
            mul_le_mul_of_nonneg_left hθ1_ge (by positivity)
    have htm2_le : abelianWalkStdMixTime (cayleyWalkDist (S₂ n)) /
        (((S₂ n).card : ℝ) / (S n).card) ≤ 8 * C_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) := by
      rw [div_le_iff₀ hθ₂_pos]
      calc abelianWalkStdMixTime (cayleyWalkDist (S₂ n))
          ≤ (4 * C_mix2) * Real.log (a n) := htm2_hi
        _ = (8 * C_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n)) *
              (1 / (2 * Real.log (n + 1 : ℝ))) := by field_simp [hln.ne']; ring
        _ ≤ (8 * C_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n)) *
              (((S₂ n).card : ℝ) / (S n).card) :=
            mul_le_mul_of_nonneg_left hθ2_ge (by positivity)
    exact ⟨hlo, hle.trans (by linarith)⟩
  have hgap_bounds : ∀ᶠ n : ℕ in atTop,
      (c_gap2 / 2) / Real.log (n + 1 : ℝ) ≤ abelianWalkSpectralGap (cayleyWalkDist (S n)) ∧
      abelianWalkSpectralGap (cayleyWalkDist (S n)) ≤ 4 / Real.log (n + 1 : ℝ) := by
    have hθ2_zero : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / (S n).card) atTop (𝓝 0) := by
      have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog).congr fun n : ℕ ↦ one_div _
      have h0 : Tendsto (fun n : ℕ ↦
          (((S₂ n).card : ℝ) / (S n).card * Real.log (n + 1 : ℝ)) * (Real.log (n + 1 : ℝ))⁻¹)
          atTop (𝓝 0) := by
        simpa using hθ₂_lim.mul hinv_log
      refine h0.congr' ?_
      filter_upwards [hlog.eventually_gt_atTop 0] with n hln
      field_simp [hln.ne']
    filter_upwards [Filter.eventually_ge_atTop 1, hlog.eventually_gt_atTop 0,
      fastCayleySet_spectralGap_lower ha_pos ha_log_atTop ha_log_ll,
      hθ₁_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hθ₂_lim (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hθ2_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with
      n hn1 hln hgap1 hθ1_ge ⟨hθ2_lo, hθ2_hi⟩ hθ2_small
    have _instNt₁ : Nontrivial (ZMod (n + 1)) := ZMod.nontrivial_iff.mpr (by omega)
    have _instNt₂ : Nontrivial (ZMod (k₂ n + 1)) := hNt₂ n
    have hsp := abelianWalkSpectralGap_prodWalkDist_eq (G₁ := ZMod (n + 1)) (G₂ := ZMod (k₂ n + 1))
      (by positivity) (by positivity) (hθ_sum n hn1) (hprob₁ n) (hprob₂ n)
    rw [← hμ_eq n hn1] at hsp
    have hgap2_le : abelianWalkSpectralGap (cayleyWalkDist (S₂ n)) ≤ 2 :=
      abelianWalkSpectralGap_le_two (hprob₂ n)
    have hmin_eq :
        min ((((S₁ n).card : ℝ) / (S n).card) * abelianWalkSpectralGap (cayleyWalkDist (S₁ n)))
          ((((S₂ n).card : ℝ) / (S n).card) * abelianWalkSpectralGap (cayleyWalkDist (S₂ n))) =
        (((S₂ n).card : ℝ) / (S n).card) * abelianWalkSpectralGap (cayleyWalkDist (S₂ n)) := by
      refine min_eq_right ?_
      have h1 : (1 / 6 : ℝ) ≤ (((S₁ n).card : ℝ) / (S n).card) *
          abelianWalkSpectralGap (cayleyWalkDist (S₁ n)) := by nlinarith
      have h2 : (((S₂ n).card : ℝ) / (S n).card) *
          abelianWalkSpectralGap (cayleyWalkDist (S₂ n)) ≤ 1 / 6 := by nlinarith
      linarith
    rw [hsp, hmin_eq]
    have hθ2_ge : 1 / (2 * Real.log (n + 1 : ℝ)) ≤ ((S₂ n).card : ℝ) / (S n).card := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hθ2_le : ((S₂ n).card : ℝ) / (S n).card ≤ 2 / Real.log (n + 1 : ℝ) :=
      (le_div_iff₀ hln).mpr hθ2_hi
    refine ⟨?_, ?_⟩
    · calc (c_gap2 / 2) / Real.log (n + 1 : ℝ)
          = (1 / (2 * Real.log (n + 1 : ℝ))) * c_gap2 := by ring
        _ ≤ (((S₂ n).card : ℝ) / (S n).card) * abelianWalkSpectralGap (cayleyWalkDist (S₂ n)) :=
            mul_le_mul hθ2_ge (hc_gap2_all (k₂ n)) hc_gap2.le (by positivity)
    · calc (((S₂ n).card : ℝ) / (S n).card) * abelianWalkSpectralGap (cayleyWalkDist (S₂ n))
          ≤ (2 / Real.log (n + 1 : ℝ)) * 2 :=
            mul_le_mul hθ2_le hgap2_le (abelianWalkSpectralGap_nonneg (hprob₂ n)) (by positivity)
        _ = 4 / Real.log (n + 1 : ℝ) := by ring
  have hprod_cond : Tendsto (fun n : ℕ ↦
      abelianWalkSpectralGap (cayleyWalkDist (S n)) *
        abelianWalkStdMixTime (cayleyWalkDist (S n))) atTop atTop := by
    have hc_pos : 0 < c_gap2 * c_mix2 / 2 := by positivity
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc_pos ha_log_atTop)
    filter_upwards [hlog.eventually_gt_atTop 0, ha_log_atTop.eventually_gt_atTop 0,
      hgap_bounds, htmix_bounds] with n hln _hla ⟨hg_lo, _⟩ ⟨hm_lo, _⟩
    have hmul := mul_le_mul hg_lo hm_lo (by positivity)
      (abelianWalkSpectralGap_nonneg (isProbDist_cayleyWalkDist (hS_ne n)))
    refine hmul.trans_eq' ?_
    field_simp [hln.ne']
  have hdist_limsup : ∀ u : ℝ, 0 < u → ∃ c : ℝ, c < 1 ∧
      ∀ᶠ n : ℕ in atTop,
        abelianWalkDist (cayleyWalkDist (S n))
          (u * abelianWalkStdMixTime (cayleyWalkDist (S n))) ≤ c := by
    intro u hu
    obtain ⟨c₂, hc₂_lt, N_d, hN_d⟩ :=
      polySharpness_dist_limsup_lt_one (1 / 3) (by norm_num) (by norm_num)
        (by positivity : 0 < u * c_mix2 / 8)
    let M : ℕ := Nat.ceil (Real.log (2 / (1 - c₂))) + 1
    have hM_pos : 1 ≤ M := by omega
    have hM_lt : (1 / 2 : ℝ) * (Real.exp (-1)) ^ M < (1 - c₂) / 2 := by
      have h1mc : 0 < 1 - c₂ := by linarith
      have hceil : Real.log (2 / (1 - c₂)) < (M : ℝ) := by
        have := Nat.le_ceil (Real.log (2 / (1 - c₂)))
        have : (Nat.ceil (Real.log (2 / (1 - c₂))) : ℝ) < (M : ℝ) := by
          exact_mod_cast Nat.lt_succ_self _
        linarith
      have hexp : Real.exp (-(M : ℝ)) < (1 - c₂) / 2 := by
        have h1 : Real.exp (-(M : ℝ)) < Real.exp (-Real.log (2 / (1 - c₂))) :=
          Real.exp_lt_exp.mpr (neg_lt_neg hceil)
        simp_rw [Real.exp_neg] at h1
        rw [Real.exp_log (by positivity), inv_div] at h1
        rwa [Real.exp_neg]
      rw [← Real.exp_nat_mul]
      calc (1 / 2 : ℝ) * Real.exp ((M : ℝ) * -1)
          = (1 / 2 : ℝ) * Real.exp (-(M : ℝ)) := by ring_nf
        _ < (1 / 2 : ℝ) * ((1 - c₂) / 2) := by linarith
        _ < (1 - c₂) / 2 := by linarith
    refine ⟨(1 + c₂) / 2, by linarith, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1, hlog.eventually_gt_atTop 0,
      ha_log_atTop.eventually_gt_atTop 0,
      hk₂_top.eventually_ge_atTop N_d,
      hθ₁_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hθ₂_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hlog_k₂_div_a.eventually (Iic_mem_nhds (by norm_num : (3 : ℝ) < 4)),
      htmix1_o.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ha_log_atTop.eventually_gt_atTop (4 * (M : ℝ) / (u * c_mix2)),
      htmix_bounds, htmix2_bounds] with
      n hn1 hln _hla hk_d hθ1_ge hθ2_ge hk4 htm1 hla_big ⟨htm_lo, _⟩ ⟨_htm2_lo, _⟩
    have htm_nn : 0 ≤ u * abelianWalkStdMixTime (cayleyWalkDist (S n)) :=
      mul_nonneg hu.le (abelianWalkMixTime_nonneg _ _)
    have hle_prod := abelianWalkDist_prodWalkDist_le (G₁ := ZMod (n + 1)) (G₂ := ZMod (k₂ n + 1))
      (μ₁ := cayleyWalkDist (S₁ n)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hθ_sum n hn1) (hprob₂ n) htm_nn
    rw [← hμ_eq n hn1] at hle_prod
    have h1_le : abelianWalkDist (cayleyWalkDist (S₁ n))
        ((((S₁ n).card : ℝ) / (S n).card) * (u * abelianWalkStdMixTime (cayleyWalkDist (S n)))) <
        (1 - c₂) / 2 := by
      have hM_time : (M : ℝ) * abelianWalkStdMixTime (cayleyWalkDist (S₁ n)) ≤
          (((S₁ n).card : ℝ) / (S n).card) *
            (u * abelianWalkStdMixTime (cayleyWalkDist (S n))) := by
        have htm1_le : abelianWalkStdMixTime (cayleyWalkDist (S₁ n)) ≤ Real.log (n + 1 : ℝ) :=
          ((div_lt_iff₀ hln).mp htm1).le.trans_eq (one_mul _)
        have hM_mul : (M : ℝ) * Real.log (n + 1 : ℝ) ≤
            (1 / 2) * u * c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) := by
          have h1 : (4 * (M : ℝ) / (u * c_mix2)) * (u * c_mix2 / 2) ≤
              Real.log (a n) * (u * c_mix2 / 2) :=
            mul_le_mul_of_nonneg_right hla_big.le (by positivity)
          have heq : (4 * (M : ℝ) / (u * c_mix2)) * (u * c_mix2 / 2) = 2 * (M : ℝ) := by
            field_simp [hu.ne', hc_mix2.ne']; ring
          rw [heq] at h1
          have hmul := mul_le_mul_of_nonneg_right h1 hln.le
          nlinarith
        calc (M : ℝ) * abelianWalkStdMixTime (cayleyWalkDist (S₁ n))
            ≤ (M : ℝ) * Real.log (n + 1 : ℝ) := mul_le_mul_of_nonneg_left htm1_le (by positivity)
          _ ≤ (1 / 2) * (u * (c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n))) := by linarith
          _ ≤ (((S₁ n).card : ℝ) / (S n).card) *
                (u * abelianWalkStdMixTime (cayleyWalkDist (S n))) :=
              mul_le_mul hθ1_ge (mul_le_mul_of_nonneg_left htm_lo hu.le)
                (by positivity) (by positivity)
      have hdist1_m := abelianWalkDist_antitone (hprob₁ n) hM_time
      have hpow := abelianWalkDist_nat_mul_le (hprob₁ n)
        (abelianWalkMixTime_nonneg (cayleyWalkDist (S₁ n)) (1 / (2 * Real.exp 1))) M hM_pos
      rw [← abelianWalkStdMixTime_def] at hpow
      have hd_mix : abelianWalkDist (cayleyWalkDist (S₁ n))
          (abelianWalkStdMixTime (cayleyWalkDist (S₁ n))) ≤ 1 / (2 * Real.exp 1) := by
        rw [abelianWalkStdMixTime_def]
        exact abelianWalkDist_abelianWalkMixTime_le (hprob₁ n) (hirr₁ n) (by positivity)
      have hexp_le : (1 / 2 : ℝ) * (2 * abelianWalkDist (cayleyWalkDist (S₁ n))
          (abelianWalkStdMixTime (cayleyWalkDist (S₁ n)))) ^ M ≤
          (1 / 2 : ℝ) * (Real.exp (-1)) ^ M := by
        gcongr
        · exact mul_nonneg zero_le_two (abelianWalkDist_nonneg _ _)
        · rw [Real.exp_neg, ← one_div]
          have h2e : 2 * (1 / (2 * Real.exp 1)) = 1 / Real.exp 1 := by ring
          linarith
      exact hdist1_m.trans_lt (hpow.trans_lt (hexp_le.trans_lt hM_lt))
    have h2_le : abelianWalkDist (cayleyWalkDist (S₂ n))
        ((((S₂ n).card : ℝ) / (S n).card) * (u * abelianWalkStdMixTime (cayleyWalkDist (S n)))) ≤
        c₂ := by
      have htime : (u * c_mix2 / 8) * Real.log (k₂ n + 1 : ℝ) ≤
          (((S₂ n).card : ℝ) / (S n).card) *
            (u * abelianWalkStdMixTime (cayleyWalkDist (S n))) := by
        have hk_le : Real.log (k₂ n + 1 : ℝ) ≤ 4 * Real.log (a n) :=
          (div_le_iff₀ _hla).mp hk4
        have hθ2_ge' : 1 / (2 * Real.log (n + 1 : ℝ)) ≤ ((S₂ n).card : ℝ) / (S n).card := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc (u * c_mix2 / 8) * Real.log (k₂ n + 1 : ℝ)
            ≤ (u * c_mix2 / 8) * (4 * Real.log (a n)) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = (1 / (2 * Real.log (n + 1 : ℝ))) *
                (u * (c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n))) := by
              field_simp [hln.ne']; ring
          _ ≤ (((S₂ n).card : ℝ) / (S n).card) *
                (u * abelianWalkStdMixTime (cayleyWalkDist (S n))) :=
              mul_le_mul hθ2_ge' (mul_le_mul_of_nonneg_left htm_lo hu.le)
                (by positivity) (by positivity)
      have hd2 := hN_d (k₂ n) hk_d
      exact (abelianWalkDist_antitone (hprob₂ n) htime).trans hd2
    linarith
  have hno_cut : ¬ AbelianWalkHasCutoff (sharpnessGroup a) (fun n ↦ cayleyWalkDist (S n)) := by
    intro hcut
    have htmix_top :
        Tendsto (fun n ↦ abelianWalkStdMixTime (cayleyWalkDist (S n))) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N₁, hN₁⟩ :=
        (ha_log_atTop.eventually_ge_atTop (max 1 (B / c_mix2))).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := (hlog.eventually_ge_atTop 1).exists_forall_of_atTop
      obtain ⟨N₃, hN₃⟩ := htmix_bounds.exists_forall_of_atTop
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
      have h2 := hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
      have h3 := (hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))).1
      have hbc : B ≤ c_mix2 * Real.log (a n) := by
        have := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) h1) hc_mix2.le
        rwa [mul_div_cancel₀ _ hc_mix2.ne'] at this
      have hnonneg : 0 ≤ c_mix2 * Real.log (a n) :=
        mul_nonneg hc_mix2.le (by linarith [le_max_left (1 : ℝ) (B / c_mix2)])
      nlinarith
    have hcont := hasContCutoff_of_abelianWalkHasCutoff (sharpnessGroup a)
      (fun n ↦ cayleyWalkDist (S n)) (fun n ↦ isProbDist_cayleyWalkDist (hS_ne n))
      (fun n ↦ isIrreducibleAbelianWalk_prodCayleySet (hS₁_ne n) (hS₂_ne n) (hirr₁ n) (hirr₂ n))
      hcut htmix_top
    obtain ⟨c, hc_lt, hc_ev⟩ := hdist_limsup (1 / 2) (by norm_num)
    have h0 := (hcont.2.2 (1 / 2) (by norm_num) (by norm_num)).eventually
      (Ioi_mem_nhds (by linarith : c < 1))
    obtain ⟨n, hn1, hn2⟩ := (hc_ev.and h0).exists
    norm_num at hn1 hn2
    linarith
  obtain ⟨c_half, hc_half_lt, hc_half_ev⟩ := hdist_limsup (1 / 2) (by norm_num)
  let ε₀ : ℝ := min (1 / (2 * Real.exp 1)) (1 - c_half)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by linarith)
  have hε₀_lt : ε₀ < 1 / 2 := by
    refine (min_le_left _ _).trans_lt ?_
    have hexp : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨sharpnessGroup a, inferInstance, inferInstance, inferInstance, S, hS_ne,
    fun n ↦ prodCayleySet_symm (fastCayleySet_symm a n) (polySharpnessSet_symm _ _ _ _),
    fun n hn1 ↦ prodCayleySet_zero_notMem (fastCayleySet_zero_notMem a hn1) (hS₂_zero n),
    fun n ↦ isIrreducibleAbelianWalk_prodCayleySet (hS₁_ne n) (hS₂_ne n) (hirr₁ n) (hirr₂ n),
    hS_card_G, hprod_cond, hno_cut, ε₀, hε₀_pos, hε₀_lt, ?_⟩
  intro ε hε0 hε_lt
  let Cε : ℝ := (1 + Real.sqrt (550 * (Nat.ceil (Real.log (1 / ε)) : ℝ))) / ε ^ 3
  have hCε_pos : 0 < Cε := by positivity
  have hε_lt_half : ε < 1 / 2 := hε_lt.trans hε₀_lt
  have hε_le_exp : ε ≤ 1 / (2 * Real.exp 1) := (hε_lt.trans_le (min_le_left _ _)).le
  have h1mε_gt : c_half < 1 - ε := by linarith [hε_lt.trans_le (min_le_right _ _)]
  let C_mix : ℝ := 3 * (1 + 8 * C_mix2)
  let c_lo_w : ℝ := (1 / 2) * c_mix2
  let c_hi_w : ℝ := (Nat.ceil (Real.log (1 / ε)) : ℝ) * C_mix
  let c_lo_r : ℝ := Cε * Real.sqrt ((c_mix2 / 4) * (1 / 4))
  let c_hi_r : ℝ := Cε * Real.sqrt ((C_mix / (c_gap2 / 2)) * 2)
  have hc_hi_w_pos : 0 < c_hi_w := by
    have hlog_eps : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hceil_pos : (0 : ℝ) < Nat.ceil (Real.log (1 / ε)) :=
      Nat.cast_pos.mpr (Nat.ceil_pos.mpr hlog_eps)
    positivity
  have h_log_a_ratio := sharpness_log_a_ratio ha_pos ha_log_atTop hc_mix2
    (by positivity) hS_ne hS_card_base htmix_bounds
  have hc_lo_r_pos : 0 < c_lo_r := by dsimp [c_lo_r]; positivity
  have hc_hi_r_pos : 0 < c_hi_r := by dsimp [c_hi_r]; positivity
  have hc_lo_w_pos : 0 < c_lo_w := by dsimp [c_lo_w]; positivity
  refine ⟨c_lo_w / c_hi_r, c_hi_w / c_lo_r, div_pos hc_lo_w_pos hc_hi_r_pos,
    div_pos hc_hi_w_pos hc_lo_r_pos, ?_⟩
  filter_upwards [hlog.eventually_gt_atTop 0, ha_log_atTop.eventually_gt_atTop 0,
    htmix_bounds, hgap_bounds, hc_half_ev, h_log_a_ratio] with
    n hln hla ⟨htm_lo, htm_hi⟩ ⟨hg_lo, hg_hi⟩ hdhalf ⟨hla_lo, hla_hi⟩
  intro hμ
  have hprob_n : hμ = isProbDist_cayleyWalkDist (hS_ne n) := Subsingleton.elim _ _
  subst hprob_n
  have hirr_n := isIrreducibleAbelianWalk_prodCayleySet (hS₁_ne n) (hS₂_ne n) (hirr₁ n) (hirr₂ n)
  have hw_lo : c_lo_w * Real.log (n + 1 : ℝ) * Real.log (a n) ≤
      abelianWalkMixWindow (cayleyWalkDist (S n)) ε := by
    have ht_eps : abelianWalkStdMixTime (cayleyWalkDist (S n)) ≤
        abelianWalkMixTime (cayleyWalkDist (S n)) ε := by
      rw [abelianWalkStdMixTime_def]
      exact abelianWalkMixTime_antitone_eps
        (isProbDist_cayleyWalkDist (hS_ne n)) hirr_n hε0 hε_le_exp
    have ht_1m : abelianWalkMixTime (cayleyWalkDist (S n)) (1 - ε) ≤
        (1 / 2) * abelianWalkStdMixTime (cayleyWalkDist (S n)) := by
      refine abelianWalkMixTime_le_of_le
        (mul_nonneg (by norm_num) (abelianWalkMixTime_nonneg _ _)) ?_
      exact hdhalf.trans h1mε_gt.le
    rw [abelianWalkMixWindow_def]
    dsimp [c_lo_w]; linarith
  have hw_hi : abelianWalkMixWindow (cayleyWalkDist (S n)) ε ≤
      c_hi_w * Real.log (n + 1 : ℝ) * Real.log (a n) := by
    have hceil := abelianWalkMixTime_le_ceil_log_mul_stdMixTime
      (isProbDist_cayleyWalkDist (hS_ne n)) hirr_n hε0 (hε_lt_half.trans (by norm_num))
    have hnn := abelianWalkMixTime_nonneg (cayleyWalkDist (S n)) (1 - ε)
    rw [abelianWalkMixWindow_def]
    have h1 : abelianWalkMixTime (cayleyWalkDist (S n)) ε -
        abelianWalkMixTime (cayleyWalkDist (S n)) (1 - ε) ≤
        (Nat.ceil (Real.log (1 / ε)) : ℝ) * abelianWalkStdMixTime (cayleyWalkDist (S n)) := by
      linarith
    calc abelianWalkMixTime (cayleyWalkDist (S n)) ε -
          abelianWalkMixTime (cayleyWalkDist (S n)) (1 - ε)
        ≤ (Nat.ceil (Real.log (1 / ε)) : ℝ) * abelianWalkStdMixTime (cayleyWalkDist (S n)) := h1
      _ ≤ (Nat.ceil (Real.log (1 / ε)) : ℝ) * (C_mix * Real.log (n + 1 : ℝ) * Real.log (a n)) :=
          mul_le_mul_of_nonneg_left htm_hi (Nat.cast_nonneg _)
      _ = c_hi_w * Real.log (n + 1 : ℝ) * Real.log (a n) := by dsimp [c_hi_w]; ring
  let W := abelianWalkWmixBound (cayleyWalkDist (S n)) (isProbDist_cayleyWalkDist (hS_ne n)) Cε
  have hW_lo : c_lo_r * (Real.log (n + 1 : ℝ) * Real.log (a n)) ≤ W := by
    dsimp [W, c_lo_r]; rw [abelianWalkWmixBound_def]
    have hdiv : (c_mix2 / 4) * (Real.log (n + 1 : ℝ) ^ 2 * Real.log (a n)) ≤
        abelianWalkStdMixTime (cayleyWalkDist (S n)) /
          abelianWalkSpectralGap (cayleyWalkDist (S n)) := by
      have h1 : c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) / (4 / Real.log (n + 1 : ℝ)) ≤
          abelianWalkStdMixTime (cayleyWalkDist (S n)) /
            abelianWalkSpectralGap (cayleyWalkDist (S n)) := by
        calc c_mix2 * Real.log (n + 1 : ℝ) * Real.log (a n) / (4 / Real.log (n + 1 : ℝ))
            ≤ abelianWalkStdMixTime (cayleyWalkDist (S n)) / (4 / Real.log (n + 1 : ℝ)) := by
              gcongr
          _ ≤ abelianWalkStdMixTime (cayleyWalkDist (S n)) /
                abelianWalkSpectralGap (cayleyWalkDist (S n)) := by
              gcongr
              · exact abelianWalkMixTime_nonneg _ _
              · exact lt_of_lt_of_le (div_pos (half_pos hc_gap2) hln) hg_lo
      refine h1.trans_eq' ?_
      field_simp [hln.ne']
    have hmul : ((c_mix2 / 4) * (1 / 4)) * (Real.log (n + 1 : ℝ) * Real.log (a n)) ^ 2 ≤
        (abelianWalkStdMixTime (cayleyWalkDist (S n)) /
          abelianWalkSpectralGap (cayleyWalkDist (S n))) *
          max 1 (Real.log (1 / (abelianWalkMinProb (cayleyWalkDist (S n))
            (isProbDist_cayleyWalkDist (hS_ne n)) *
            abelianWalkStdMixTime (cayleyWalkDist (S n))))) := by
      have h2 := mul_le_mul hdiv hla_lo (mul_nonneg (by norm_num) hla.le)
        (div_nonneg (abelianWalkMixTime_nonneg _ _)
          (abelianWalkSpectralGap_nonneg (isProbDist_cayleyWalkDist (hS_ne n))))
      refine h2.trans_eq' ?_; ring
    have hnonneg_lo : 0 ≤ (c_mix2 / 4) * (1 / 4 : ℝ) :=
      mul_nonneg (div_nonneg hc_mix2.le (by norm_num)) (by norm_num)
    have hsq_lhs :
        Real.sqrt (((c_mix2 / 4) * (1 / 4)) * (Real.log (n + 1 : ℝ) * Real.log (a n)) ^ 2) =
        Real.sqrt ((c_mix2 / 4) * (1 / 4)) * (Real.log (n + 1 : ℝ) * Real.log (a n)) := by
      rw [Real.sqrt_mul hnonneg_lo, Real.sqrt_sq (mul_nonneg hln.le hla.le)]
    have hsq := hsq_lhs.symm.trans_le (Real.sqrt_le_sqrt hmul)
    exact (mul_le_mul_of_nonneg_left hsq hCε_pos.le).trans_eq' (mul_assoc _ _ _).symm
  have hW_hi : W ≤ c_hi_r * (Real.log (n + 1 : ℝ) * Real.log (a n)) := by
    dsimp [W, c_hi_r]; rw [abelianWalkWmixBound_def]
    have hC_mix_pos : 0 < C_mix := by dsimp [C_mix]; positivity
    have hdiv : abelianWalkStdMixTime (cayleyWalkDist (S n)) /
          abelianWalkSpectralGap (cayleyWalkDist (S n)) ≤
        (C_mix / (c_gap2 / 2)) * (Real.log (n + 1 : ℝ) ^ 2 * Real.log (a n)) := by
      have h1 : abelianWalkStdMixTime (cayleyWalkDist (S n)) /
            abelianWalkSpectralGap (cayleyWalkDist (S n)) ≤
          C_mix * Real.log (n + 1 : ℝ) * Real.log (a n) /
            ((c_gap2 / 2) / Real.log (n + 1 : ℝ)) := by
        calc abelianWalkStdMixTime (cayleyWalkDist (S n)) /
                abelianWalkSpectralGap (cayleyWalkDist (S n))
            ≤ abelianWalkStdMixTime (cayleyWalkDist (S n)) /
                ((c_gap2 / 2) / Real.log (n + 1 : ℝ)) :=
              div_le_div_of_nonneg_left (abelianWalkMixTime_nonneg _ _)
                (div_pos (half_pos hc_gap2) hln) hg_lo
          _ ≤ C_mix * Real.log (n + 1 : ℝ) * Real.log (a n) /
                ((c_gap2 / 2) / Real.log (n + 1 : ℝ)) := by
              gcongr
      refine h1.trans_eq ?_
      field_simp [hln.ne', hc_gap2.ne']
    have hmul : (abelianWalkStdMixTime (cayleyWalkDist (S n)) /
          abelianWalkSpectralGap (cayleyWalkDist (S n))) *
          max 1 (Real.log (1 / (abelianWalkMinProb (cayleyWalkDist (S n))
            (isProbDist_cayleyWalkDist (hS_ne n)) *
            abelianWalkStdMixTime (cayleyWalkDist (S n))))) ≤
        ((C_mix / (c_gap2 / 2)) * 2) * (Real.log (n + 1 : ℝ) * Real.log (a n)) ^ 2 := by
      have h2 := mul_le_mul hdiv hla_hi
        (le_max_of_le_left zero_le_one)
        (mul_nonneg (div_nonneg hC_mix_pos.le (half_pos hc_gap2).le)
          (mul_nonneg (pow_nonneg hln.le 2) hla.le))
      refine h2.trans_eq ?_; ring
    have hnonneg_hi : 0 ≤ (C_mix / (c_gap2 / 2)) * 2 :=
      mul_nonneg (div_nonneg hC_mix_pos.le (half_pos hc_gap2).le) zero_le_two
    have hsq_rhs :
        Real.sqrt (((C_mix / (c_gap2 / 2)) * 2) * (Real.log (n + 1 : ℝ) * Real.log (a n)) ^ 2) =
        Real.sqrt ((C_mix / (c_gap2 / 2)) * 2) * (Real.log (n + 1 : ℝ) * Real.log (a n)) := by
      rw [Real.sqrt_mul hnonneg_hi, Real.sqrt_sq (mul_nonneg hln.le hla.le)]
    have hsq := (Real.sqrt_le_sqrt hmul).trans_eq hsq_rhs
    exact (mul_le_mul_of_nonneg_left hsq hCε_pos.le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨?_, ?_⟩
  · calc (c_lo_w / c_hi_r) * W
        ≤ (c_lo_w / c_hi_r) * (c_hi_r * (Real.log (n + 1 : ℝ) * Real.log (a n))) :=
          mul_le_mul_of_nonneg_left hW_hi (div_nonneg hc_lo_w_pos.le hc_hi_r_pos.le)
      _ = c_lo_w * Real.log (n + 1 : ℝ) * Real.log (a n) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc_hi_r_pos.ne']
          exact (mul_assoc _ _ _).symm
      _ ≤ abelianWalkMixWindow (cayleyWalkDist (S n)) ε := hw_lo
  · calc abelianWalkMixWindow (cayleyWalkDist (S n)) ε
        ≤ c_hi_w * Real.log (n + 1 : ℝ) * Real.log (a n) := hw_hi
      _ = (c_hi_w / c_lo_r) * (c_lo_r * (Real.log (n + 1 : ℝ) * Real.log (a n))) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc_lo_r_pos.ne']
          exact mul_assoc _ _ _
      _ ≤ (c_hi_w / c_lo_r) * W :=
          mul_le_mul_of_nonneg_left hW_lo (div_nonneg hc_hi_w_pos.le hc_lo_r_pos.le)

end TheoremTwoSharpness

end Papers.arxiv_2611_23180

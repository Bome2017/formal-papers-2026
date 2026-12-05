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

public import Papers.arxiv_2610_33937.FiniteRankMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Large-`δ` Asymptotics, Lemma 6.2, and Moment Extraction

This module proves the small-`x` (`x = δ⁻¹ → 0⁺`) asymptotic expansions for the Berezin moment
series `\eqref{kfin}` and `\eqref{eq2}` from Section 6 (lines 1101–1135) of Alexander Borichev,
Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`),
including a complete first-principles proof of Lemma 6.2 (`\label{lastlem}`) and the all-`m ≠ 2`
moment extraction theorem used to establish Theorem 6.1 and Theorem 1.2 unconditionally.

## Main declarations

- `Papers.arxiv_2610_33937.weightedBerezinKernelMoment_eq_of_lt_half_m` (Lemma 6.2(i))
- `Papers.arxiv_2610_33937.weightedBerezinKernelMoment_eq_of_tendsto_of_lt_half_m`
- `Papers.arxiv_2610_33937.not_frequently_berezinIteratedDiff_zero_zero` (Lemma 6.2(ii))
- `Papers.arxiv_2610_33937.not_eventually_berezinIteratedDiff_zero_zero`
- `Papers.arxiv_2610_33937.not_forall_tendsto_berezinIteratedDiff_zero_zero`
- `Papers.arxiv_2610_33937.berezinKernelMoment_eq_of_frequently_kfin`
- `Papers.arxiv_2610_33937.eq_of_frequently_kfin_two`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 6 (`\eqref{eq1}`, lines 1103–1107): `berezinKernelMoment_eq_of_frequently_kfin`.
- Lemma 6.2 (`\label{lastlem}`, lines 1117–1132):
  `weightedBerezinKernelMoment_eq_of_lt_half_m`,
  `weightedBerezinKernelMoment_eq_of_tendsto_of_lt_half_m`,
  `not_frequently_berezinIteratedDiff_zero_zero`,
  `not_eventually_berezinIteratedDiff_zero_zero`,
  `not_forall_tendsto_berezinIteratedDiff_zero_zero`.
- Section 6 (lines 1134–1137): `eq_of_frequently_kfin_two` (extracts `α = β` for all `m > 0`
  with `m ≠ 2` directly from `\eqref{kfin}` at modes `N` and `N + 1`).
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology Real
open Filter Set

/-! ### 1. Elementary Small-`x` Binomial Power Bounds and Filter Helpers -/

private lemma abs_one_add_rpow_neg_sub_le {γ p x : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (hx : 0 ≤ x) :
    |(1 + γ * x) ^ (-p) - 1| ≤ p * γ * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  let f : ℝ → ℝ := fun t ↦ (1 + γ * t) ^ (-p)
  let f' : ℝ → ℝ := fun t ↦ γ * (-p) * (1 + γ * t) ^ (-p - 1)
  have hbase_pos : ∀ t ∈ Icc (0 : ℝ) x, 0 < 1 + γ * t := fun t ht ↦ by nlinarith [ht.1]
  have hcont : ContinuousOn f (Icc 0 x) := by
    refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl (hbase_pos t ht).ne'
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hpos : 0 < 1 + γ * t := hbase_pos t ⟨ht.1.le, ht.2.le⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ t := by
      simpa using ((hasDerivAt_id t).const_mul γ).const_add 1
    exact hlin.rpow_const (Or.inl hpos.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx_pos hcont hderiv
  have hc_pos : 0 < 1 + γ * c := hbase_pos c ⟨hc.1.le, hc.2.le⟩
  have h1_le : 1 ≤ 1 + γ * c := by nlinarith [hc.1]
  have hpow_le : (1 + γ * c) ^ (-p - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1_le (by linarith)
  have hpow_nn : 0 ≤ (1 + γ * c) ^ (-p - 1) := Real.rpow_nonneg hc_pos.le _
  have hdiff : f x - 1 = f' c * x := by
    have hf0 : f 0 = 1 := by simp [f]
    rw [← hf0, hslope, sub_zero, div_mul_cancel₀ _ hx_pos.ne']
  rw [show (1 + γ * x) ^ (-p) - 1 = f x - 1 from rfl, hdiff, abs_mul, abs_of_pos hx_pos]
  have hf'_abs : |f' c| = p * γ * (1 + γ * c) ^ (-p - 1) := by
    dsimp only [f']
    rw [show γ * (-p) * (1 + γ * c) ^ (-p - 1) = -(p * γ * (1 + γ * c) ^ (-p - 1)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  rw [hf'_abs]
  have hle1 : p * γ * (1 + γ * c) ^ (-p - 1) ≤ p * γ * 1 :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  rw [mul_one] at hle1
  exact mul_le_mul_of_nonneg_right hle1 hx_pos.le

private lemma tendsto_one_add_mul_rpow_neg_one (γ p : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + γ * x) ^ (-p)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + γ * x) ^ (-p)) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (by norm_num))).congr (Eventually.of_forall fun _ ↦ rfl)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_add_mul_rpow_neg_sub_div (γ p : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 + γ * x) ^ (-p) - 1) / x) (𝓝[>] 0) (𝓝 (-p * γ)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + γ * t) ^ (-p)) (-p * γ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + γ * t) γ 0 := by
      simpa using ((hasDerivAt_id 0).const_mul γ).const_add 1
    convert hlin.rpow_const (Or.inl (by norm_num : (1 + γ * (0 : ℝ)) ≠ 0)) using 1
    simp; ring
  refine hderiv.tendsto_slope_zero_right.congr fun t ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_one_add_mul_rpow_neg_sub_rpow_div (α β p : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 + β * x) ^ (-p) - (1 + α * x) ^ (-p)) / x)
      (𝓝[>] 0) (𝓝 (-p * (β - α))) := by
  have hsub := (tendsto_one_add_mul_rpow_neg_sub_div β p).sub
    (tendsto_one_add_mul_rpow_neg_sub_div α p)
  have heq : (fun x : ℝ ↦ ((1 + β * x) ^ (-p) - 1) / x - ((1 + α * x) ^ (-p) - 1) / x) =
      fun x : ℝ ↦ ((1 + β * x) ^ (-p) - (1 + α * x) ^ (-p)) / x := by
    ext x; ring
  rw [heq, show -p * β - -p * α = -p * (β - α) by ring] at hsub
  exact hsub

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  simpa [Real.zero_rpow hp.ne'] using
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zero_of_abs_le_eventually {f g : ℝ → ℝ}
    (hle : ∀ᶠ x in 𝓝[>] 0, |f x| ≤ g x) (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero_norm' (hle.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx) hg

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {F : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, ← add_zero (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_tendsto_of_frequently_eq_zero {f : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hfreq : ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧ f x = 0) : L = 0 := by
  by_contra hL
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds L (half_pos (abs_pos.mpr hL)))))
  obtain ⟨x, hx0, hxη, hfx⟩ := hfreq η hη
  have hx_mem : x ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxη
  have h1 := hball hx_mem hx0
  rw [Metric.mem_ball, Real.dist_eq, hfx, zero_sub, abs_neg] at h1
  linarith [abs_pos.mpr hL]

private lemma frequently_inv_of_frequently_atTop {P Q : ℝ → Prop}
    (hP : ∃ᶠ δ in atTop, P δ) (M : ℝ)
    (hPQ : ∀ δ : ℝ, M ≤ δ → 0 < δ → P δ → Q δ⁻¹) :
    ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧ Q x := by
  intro η hη
  obtain ⟨δ, hPδ, hδ_ge⟩ := (hP.and_eventually (eventually_ge_atTop (max M (2 * η⁻¹)))).exists
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hδ_ge)
  refine ⟨δ⁻¹, inv_pos.mpr hδ_pos, ?_, hPQ δ ((le_max_left _ _).trans hδ_ge) hδ_pos hPδ⟩
  have h1 : 2 * η⁻¹ ≤ δ := (le_max_right _ _).trans hδ_ge
  rw [inv_eq_one_div, div_lt_iff₀ hδ_pos]
  nlinarith [inv_mul_cancel₀ hη.ne']

/-! ### 2. Tail Bounds for the Weighted Moment Series `\eqref{eq2}` -/

private def uTerm (m γ₁ γ₂ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  weightedBerezinKernelMoment m γ₂ γ₁ k *
    (x ^ (2 * (k : ℝ) / m) / (1 + γ₂ * x) ^ ((2 * (k : ℝ) + 2) / m))

private lemma uTerm_eq {m γ₁ γ₂ x : ℝ} (hγ₂ : 0 ≤ γ₂) (hx : 0 ≤ x) (k : ℕ) :
    uTerm m γ₁ γ₂ k x =
      weightedBerezinKernelMoment m γ₂ γ₁ k * x ^ (2 * (k : ℝ) / m) *
        (1 + γ₂ * x) ^ (-((2 * (k : ℝ) + 2) / m)) := by
  dsimp only [uTerm]; rw [div_eq_mul_inv, ← Real.rpow_neg (by nlinarith)]; ring

private lemma uTerm_nonneg {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ uTerm m γ₁ γ₂ k x := by
  dsimp only [uTerm]
  have hU := (weightedBerezinKernelMoment_pos hm hγ₂ hγ₁ k).le
  have h1 : 0 ≤ x ^ (2 * (k : ℝ) / m) := Real.rpow_nonneg hx _
  have h2 : 0 ≤ (1 + γ₂ * x) ^ ((2 * (k : ℝ) + 2) / m) := Real.rpow_nonneg (by nlinarith) _
  positivity

private lemma uTerm_le_geom {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (k : ℕ) :
    uTerm m γ₁ γ₂ k x ≤
      (2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)) *
        (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k := by
  dsimp only [uTerm]
  have hU := weightedBerezinKernelMoment_le_geom hm hγ₂ hγ₁ k
  have hden : 1 ≤ (1 + γ₂ * x) ^ ((2 * (k : ℝ) + 2) / m) :=
    Real.one_le_rpow (by nlinarith) (by positivity)
  have hpow_x : x ^ (2 * (k : ℝ) / m) = (x ^ (2 / m)) ^ k := by
    rw [← Real.rpow_natCast (x ^ (2 / m)) k, ← Real.rpow_mul hx]; congr 1; ring
  have hU_nn : 0 ≤ weightedBerezinKernelMoment m γ₂ γ₁ k :=
    (weightedBerezinKernelMoment_pos hm hγ₂ hγ₁ k).le
  have hdiv_le : x ^ (2 * (k : ℝ) / m) / (1 + γ₂ * x) ^ ((2 * (k : ℝ) + 2) / m) ≤
      (x ^ (2 / m)) ^ k := by
    rw [← hpow_x]; exact div_le_self (Real.rpow_nonneg hx _) hden
  calc weightedBerezinKernelMoment m γ₂ γ₁ k *
          (x ^ (2 * (k : ℝ) / m) / (1 + γ₂ * x) ^ ((2 * (k : ℝ) + 2) / m))
      ≤ weightedBerezinKernelMoment m γ₂ γ₁ k * (x ^ (2 / m)) ^ k := by gcongr
    _ ≤ ((2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)) *
            ((γ₂ ^ 2 / γ₁) ^ (2 / m)) ^ k) * (x ^ (2 / m)) ^ k := by gcongr
    _ = (2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)) *
          (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k := by rw [mul_pow]; ring

private lemma uTerm_cutoff {m γ₁ γ₂ : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ∃ x₀ > 0, (∀ x, 0 ≤ x → x ≤ x₀ → ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m) ≤ 1 / 2) := by
  let q := (γ₂ ^ 2 / γ₁) ^ (2 / m)
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(2 * q) ^ (-(m / 2)), Real.rpow_pos_of_pos (by positivity) _, fun x hx hxx₀ ↦ ?_⟩
  have hxp : x ^ (2 / m) ≤ ((2 * q) ^ (-(m / 2))) ^ (2 / m) :=
    Real.rpow_le_rpow hx hxx₀ (by positivity)
  have hxp_eq : ((2 * q) ^ (-(m / 2))) ^ (2 / m) = (2 * q)⁻¹ := by
    rw [← Real.rpow_mul (by positivity),
      show -(m / 2) * (2 / m) = -1 by field_simp [hm.ne'], Real.rpow_neg_one]
  rw [hxp_eq] at hxp
  calc q * x ^ (2 / m) ≤ q * (2 * q)⁻¹ := by gcongr
    _ = 1 / 2 := by field_simp [hq.ne']

private lemma summable_uTerm {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (hx_lt : ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m) ≤ 1 / 2) :
    Summable fun k : ℕ ↦ uTerm m γ₁ γ₂ k x := by
  let C : ℝ := 2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)
  have hC : 0 ≤ C := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 / m)
    have := Real.rpow_pos_of_pos hγ₁ (-2 / m)
    positivity
  let r : ℝ := ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)
  have hr0 : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx _)
  have hs : Summable fun k : ℕ ↦ C * r ^ k :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left C
  exact Summable.of_nonneg_of_le (uTerm_nonneg hm hγ₁ hγ₂ hx)
    (fun k ↦ uTerm_le_geom hm hγ₁ hγ₂ hx k) hs

private lemma uTerm_tail_le {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (hx_lt : ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m) ≤ 1 / 2) (K : ℕ) :
    (∑' j : ℕ, uTerm m γ₁ γ₂ (j + K) x) ≤
      (2 * (2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)) *
        ((γ₂ ^ 2 / γ₁) ^ (2 / m)) ^ K) * x ^ (2 * (K : ℝ) / m) := by
  let C : ℝ := 2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)
  have hC : 0 ≤ C := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 / m)
    have := Real.rpow_pos_of_pos hγ₁ (-2 / m)
    positivity
  let q := (γ₂ ^ 2 / γ₁) ^ (2 / m)
  let r := q * x ^ (2 / m)
  have hr0 : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx _)
  have hr1 : r ≤ 1 / 2 := hx_lt
  have hpow_K : (x ^ (2 / m)) ^ K = x ^ (2 * (K : ℝ) / m) := by
    rw [← Real.rpow_natCast (x ^ (2 / m)) K, ← Real.rpow_mul hx]; congr 1; ring
  have hs_shift : Summable fun j : ℕ ↦ uTerm m γ₁ γ₂ (j + K) x :=
    (summable_nat_add_iff K).mpr (summable_uTerm hm hγ₁ hγ₂ hx hx_lt)
  have hs_geom : Summable fun j : ℕ ↦ (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hpt : ∀ j : ℕ, uTerm m γ₁ γ₂ (j + K) x ≤
      (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    have h1 := uTerm_le_geom hm hγ₁ hγ₂ hx (j + K)
    have hpow : r ^ (j + K) = (q ^ K * x ^ (2 * (K : ℝ) / m)) * r ^ j := by
      rw [add_comm j K, pow_add]; dsimp only [r]; rw [mul_pow, hpow_K]
    have hrj : r ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hr0 hr1 j
    have hnn : 0 ≤ C * (q ^ K * x ^ (2 * (K : ℝ) / m)) :=
      mul_nonneg hC (mul_nonneg (pow_nonneg (Real.rpow_nonneg (by positivity) _) _)
        (Real.rpow_nonneg hx _))
    calc uTerm m γ₁ γ₂ (j + K) x ≤ C * r ^ (j + K) := h1
      _ = (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * r ^ j := by rw [hpow]; ring
      _ ≤ (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * (1 / 2 : ℝ) ^ j := by gcongr
  calc (∑' j : ℕ, uTerm m γ₁ γ₂ (j + K) x)
      ≤ ∑' j : ℕ, (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * (1 / 2 : ℝ) ^ j :=
        hs_shift.tsum_le_tsum hpt hs_geom
    _ = (C * (q ^ K * x ^ (2 * (K : ℝ) / m))) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = (2 * C * q ^ K) * x ^ (2 * (K : ℝ) / m) := by rw [tsum_geometric_two]; ring

/-! ### 3. Lemma 6.2 (`\label{lastlem}`) -/

private lemma uTerm_tsum_eq_of_iteratedDiff_zero {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 < δ) (hδ1 : β ^ 2 < α * (β + δ)) (hδ2 : α ^ 2 < β * (α + δ))
    (hzero : berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0) :
    (∑' k : ℕ, uTerm m α β k δ⁻¹) = ∑' k : ℕ, uTerm m β α k δ⁻¹ := by
  simpa only [uTerm] using
    berezinIteratedDiff_radialPowerTestFun_zero_zero_imp hm hα hβ hδ hδ1 hδ2 hzero

private lemma large_delta_quad {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hM : max (β ^ 2 / α + 1) (α ^ 2 / β + 1) ≤ δ) :
    β ^ 2 < α * (β + δ) ∧ α ^ 2 < β * (α + δ) := by
  have h1 : β ^ 2 / α + 1 ≤ δ := (le_max_left _ _).trans hM
  have h2 : α ^ 2 / β + 1 ≤ δ := (le_max_right _ _).trans hM
  have hb : β ^ 2 < α * δ := by
    have := (div_lt_iff₀ hα).mp (by linarith : β ^ 2 / α < δ)
    linarith
  have ha : α ^ 2 < β * δ := by
    have := (div_lt_iff₀ hβ).mp (by linarith : α ^ 2 / β < δ)
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma frequently_uTerm_eq {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hfreq : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0) :
    ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧
      (∑' k : ℕ, uTerm m α β k x) = ∑' k : ℕ, uTerm m β α k x :=
  frequently_inv_of_frequently_atTop hfreq (max (β ^ 2 / α + 1) (α ^ 2 / β + 1))
    fun _ hδM hδ_pos hzero ↦
      let ⟨hδ1, hδ2⟩ := large_delta_quad hα hβ hδM
      uTerm_tsum_eq_of_iteratedDiff_zero hm hα hβ hδ_pos hδ1 hδ2 hzero

public section

/-- **Lemma 6.2(i) (`\label{lastlem}`, lines 1117–1127)**: if `m, α, β > 0` and the origin
commutativity relation `(\mathcal B_\beta \mathcal B_\alpha F_{0,\delta})(0) =
(\mathcal B_\alpha \mathcal B_\beta F_{0,\delta})(0)` holds for arbitrarily large `δ`, then
$U_{\alpha,\beta}(n) = U_{\beta,\alpha}(n)$ for all $0 \le n < m/2$. -/
theorem weightedBerezinKernelMoment_eq_of_lt_half_m {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β)
    (hfreq : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0)
    {n : ℕ} (hn : (n : ℝ) < m / 2) :
    weightedBerezinKernelMoment m α β n = weightedBerezinKernelMoment m β α n := by
  obtain ⟨x₁, hx₁, hx₁_bd⟩ := uTerm_cutoff hm hα hβ
  obtain ⟨x₂, hx₂, hx₂_bd⟩ := uTerm_cutoff hm hβ hα
  let x₀ : ℝ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  have hfreq_x := frequently_uTerm_eq hm hα hβ hfreq
  suffices h : ∀ k : ℕ, (k : ℝ) < m / 2 →
      weightedBerezinKernelMoment m β α k = weightedBerezinKernelMoment m α β k from
    (h n hn).symm
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let g : ℝ → ℝ := fun x ↦
      ((∑' i : ℕ, uTerm m α β i x) - ∑' i : ℕ, uTerm m β α i x) / x ^ (2 * (k : ℝ) / m)
    have hL : Tendsto g (𝓝[>] 0)
        (𝓝 (weightedBerezinKernelMoment m β α k - weightedBerezinKernelMoment m α β k)) := by
      let C₁ : ℝ := 2 * (2 * Real.pi / m * α ^ (-2 / m) * Real.Gamma (2 / m)) *
        ((β ^ 2 / α) ^ (2 / m)) ^ (k + 1)
      let C₂ : ℝ := 2 * (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) *
        ((α ^ 2 / β) ^ (2 / m)) ^ (k + 1)
      let h_head : ℕ → ℝ → ℝ := fun j x ↦
        weightedBerezinKernelMoment m β α j *
          x ^ (1 + 2 * (j : ℝ) / m - 2 * (k : ℝ) / m) *
          (((1 + β * x) ^ (-((2 * (j : ℝ) + 2) / m)) -
            (1 + α * x) ^ (-((2 * (j : ℝ) + 2) / m))) / x)
      let h_mid : ℝ → ℝ := fun x ↦
        weightedBerezinKernelMoment m β α k * (1 + β * x) ^ (-((2 * (k : ℝ) + 2) / m)) -
          weightedBerezinKernelMoment m α β k * (1 + α * x) ^ (-((2 * (k : ℝ) + 2) / m))
      let h_tail : ℝ → ℝ := fun x ↦
        ((∑' j : ℕ, uTerm m α β (j + (k + 1)) x) - ∑' j : ℕ, uTerm m β α (j + (k + 1)) x) /
          x ^ (2 * (k : ℝ) / m)
      have h_head_tend : ∀ j ∈ Finset.range k, Tendsto (h_head j) (𝓝[>] 0) (𝓝 0) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp_pos : 0 < 1 + 2 * (j : ℝ) / m - 2 * (k : ℝ) / m := by
          have : 2 * (k : ℝ) / m < 1 := by rw [div_lt_one hm]; linarith
          have : 0 ≤ 2 * (j : ℝ) / m := by positivity
          linarith
        have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 + 2 * (j : ℝ) / m - 2 * (k : ℝ) / m))
            (𝓝[>] 0) (𝓝 0) := tendsto_rpow_nhdsGT_zero hexp_pos
        have h2 := tendsto_one_add_mul_rpow_neg_sub_rpow_div α β ((2 * (j : ℝ) + 2) / m)
        simpa [h_head] using ((h1.const_mul (weightedBerezinKernelMoment m β α j)).mul h2)
      have h_sum_tend : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.range k, h_head j x)
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_finset_sum_zero (Finset.range k) h_head_tend
      have h_mid_tend : Tendsto h_mid (𝓝[>] 0)
          (𝓝 (weightedBerezinKernelMoment m β α k - weightedBerezinKernelMoment m α β k)) := by
        have h1 := (tendsto_one_add_mul_rpow_neg_one β ((2 * (k : ℝ) + 2) / m)).const_mul
          (weightedBerezinKernelMoment m β α k)
        have h2 := (tendsto_one_add_mul_rpow_neg_one α ((2 * (k : ℝ) + 2) / m)).const_mul
          (weightedBerezinKernelMoment m α β k)
        simpa [h_mid] using h1.sub h2
      have h_tail_tend : Tendsto h_tail (𝓝[>] 0) (𝓝 0) := by
        have hle : ∀ᶠ x in 𝓝[>] 0, |h_tail x| ≤ (C₁ + C₂) * x ^ (2 / m) := by
          filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
          have hx_pos : 0 < x := hx.1
          have hx_le1 : x ≤ x₁ := le_trans hx.2.le (min_le_left _ _)
          have hx_le2 : x ≤ x₂ := le_trans hx.2.le (min_le_right _ _)
          have ht1 := uTerm_tail_le hm hα hβ hx_pos.le (hx₁_bd x hx_pos.le hx_le1) (k + 1)
          have ht2 := uTerm_tail_le hm hβ hα hx_pos.le (hx₂_bd x hx_pos.le hx_le2) (k + 1)
          have hs1_nn : 0 ≤ ∑' j : ℕ, uTerm m α β (j + (k + 1)) x :=
            tsum_nonneg fun _ ↦ uTerm_nonneg hm hα hβ hx_pos.le _
          have hs2_nn : 0 ≤ ∑' j : ℕ, uTerm m β α (j + (k + 1)) x :=
            tsum_nonneg fun _ ↦ uTerm_nonneg hm hβ hα hx_pos.le _
          have hxp_pos : 0 < x ^ (2 * (k : ℝ) / m) := Real.rpow_pos_of_pos hx_pos _
          have hpow_div : x ^ (2 * ((k + 1 : ℕ) : ℝ) / m) / x ^ (2 * (k : ℝ) / m) =
              x ^ (2 / m) := by
            rw [← Real.rpow_sub hx_pos]; congr 1; push_cast; ring
          dsimp only [h_tail]
          rw [abs_div, abs_of_pos hxp_pos]
          calc |∑' j : ℕ, uTerm m α β (j + (k + 1)) x -
                  ∑' j : ℕ, uTerm m β α (j + (k + 1)) x| / x ^ (2 * (k : ℝ) / m)
              ≤ (∑' j : ℕ, uTerm m α β (j + (k + 1)) x +
                  ∑' j : ℕ, uTerm m β α (j + (k + 1)) x) / x ^ (2 * (k : ℝ) / m) := by
                gcongr; exact (abs_sub _ _).trans (by
                  rw [abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn])
            _ ≤ (C₁ * x ^ (2 * ((k + 1 : ℕ) : ℝ) / m) +
                  C₂ * x ^ (2 * ((k + 1 : ℕ) : ℝ) / m)) / x ^ (2 * (k : ℝ) / m) := by
                gcongr
            _ = (C₁ + C₂) * x ^ (2 / m) := by rw [← add_mul, mul_div_assoc, hpow_div]
        exact tendsto_zero_of_abs_le_eventually hle
          (by simpa using (tendsto_rpow_nhdsGT_zero (div_pos two_pos hm)).const_mul (C₁ + C₂))
      have h_tot := ((h_sum_tend.add h_mid_tend).add h_tail_tend)
      rw [zero_add, add_zero] at h_tot
      refine h_tot.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      have hx_pos : 0 < x := hx.1
      have hs1 := summable_uTerm hm hα hβ hx_pos.le
        (hx₁_bd x hx_pos.le (hx.2.le.trans (min_le_left _ _)))
      have hs2 := summable_uTerm hm hβ hα hx_pos.le
        (hx₂_bd x hx_pos.le (hx.2.le.trans (min_le_right _ _)))
      have hdiff_range :
          (∑ j ∈ Finset.range k, uTerm m α β j x - ∑ j ∈ Finset.range k, uTerm m β α j x) /
            x ^ (2 * (k : ℝ) / m) =
          ∑ j ∈ Finset.range k, h_head j x := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hj_lt : (j : ℝ) < m / 2 := lt_of_lt_of_le (by exact_mod_cast hjk) hk.le
        have hU_eq := ih j hjk hj_lt
        rw [uTerm_eq hβ.le hx_pos.le, uTerm_eq hα.le hx_pos.le, ← hU_eq]
        have hxpow_eq : x ^ (2 * (j : ℝ) / m) / x ^ (2 * (k : ℝ) / m) =
            x ^ (1 + 2 * (j : ℝ) / m - 2 * (k : ℝ) / m) / x := by
          rw [← Real.rpow_sub hx_pos, show x ^ (1 + 2 * (j : ℝ) / m - 2 * (k : ℝ) / m) =
              x ^ (2 * (j : ℝ) / m - 2 * (k : ℝ) / m) * x ^ (1 : ℝ) by
            rw [← Real.rpow_add hx_pos]; congr 1; ring]
          rw [Real.rpow_one, mul_div_cancel_right₀ _ hx_pos.ne']
        dsimp only [h_head]
        calc (weightedBerezinKernelMoment m β α j * x ^ (2 * (j : ℝ) / m) *
                (1 + β * x) ^ (-((2 * (j : ℝ) + 2) / m)) -
              weightedBerezinKernelMoment m β α j * x ^ (2 * (j : ℝ) / m) *
                (1 + α * x) ^ (-((2 * (j : ℝ) + 2) / m))) / x ^ (2 * (k : ℝ) / m)
            = weightedBerezinKernelMoment m β α j *
                (x ^ (2 * (j : ℝ) / m) / x ^ (2 * (k : ℝ) / m)) *
                ((1 + β * x) ^ (-((2 * (j : ℝ) + 2) / m)) -
                  (1 + α * x) ^ (-((2 * (j : ℝ) + 2) / m))) := by ring
          _ = _ := by rw [hxpow_eq]; ring
      have hmid_eq : (uTerm m α β k x - uTerm m β α k x) / x ^ (2 * (k : ℝ) / m) = h_mid x := by
        rw [uTerm_eq hβ.le hx_pos.le, uTerm_eq hα.le hx_pos.le]
        have hne : x ^ (2 * (k : ℝ) / m) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        dsimp only [h_mid]
        field_simp [hne]
      dsimp only [g, h_tail]
      rw [← hs1.sum_add_tsum_nat_add (k + 1), ← hs2.sum_add_tsum_nat_add (k + 1),
        Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ j ∈ Finset.range k, h_head j x + h_mid x) +
              (∑' j : ℕ, uTerm m α β (j + (k + 1)) x -
                ∑' j : ℕ, uTerm m β α (j + (k + 1)) x) / x ^ (2 * (k : ℝ) / m)
          = ((∑ j ∈ Finset.range k, uTerm m α β j x - ∑ j ∈ Finset.range k, uTerm m β α j x) /
                x ^ (2 * (k : ℝ) / m) +
              (uTerm m α β k x - uTerm m β α k x) / x ^ (2 * (k : ℝ) / m)) +
              (∑' j : ℕ, uTerm m α β (j + (k + 1)) x -
                ∑' j : ℕ, uTerm m β α (j + (k + 1)) x) / x ^ (2 * (k : ℝ) / m) := by
            rw [hdiff_range, hmid_eq]
        _ = _ := by ring
    refine sub_eq_zero.mp (eq_zero_of_tendsto_of_frequently_eq_zero hL fun η hη ↦ ?_)
    obtain ⟨x, hx_pos, hx_lt, hsum_eq⟩ := hfreq_x η hη
    refine ⟨x, hx_pos, hx_lt, ?_⟩
    dsimp only [g]; rw [hsum_eq, sub_self, zero_div]

/-- Sequence version of **Lemma 6.2(i) (`\label{lastlem}`, lines 1117–1127)**: if
$(\mathcal B_\beta \mathcal B_\alpha F_{0,\delta_j})(0) =
(\mathcal B_\alpha \mathcal B_\beta F_{0,\delta_j})(0)$ along a sequence `δ j → ∞`, then
$U_{\alpha,\beta}(n) = U_{\beta,\alpha}(n)$ for all $0 \le n < m/2$. -/
theorem weightedBerezinKernelMoment_eq_of_tendsto_of_lt_half_m {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop atTop)
    (hzero : ∀ j : ℕ, berezinIteratedDiff m α β (radialPowerTestFun m (δ j) 0) 0 = 0)
    {n : ℕ} (hn : (n : ℝ) < m / 2) :
    weightedBerezinKernelMoment m α β n = weightedBerezinKernelMoment m β α n := by
  refine weightedBerezinKernelMoment_eq_of_lt_half_m hm hα hβ ?_ hn
  rw [frequently_atTop]
  intro M
  obtain ⟨j, hj⟩ := (hδ.eventually (eventually_ge_atTop M)).exists
  exact ⟨δ j, hj, hzero j⟩

/-- **Lemma 6.2(ii) (`\label{lastlem}`, lines 1128–1132)**: if `m > 0`, `m ∉ 2 ℤ₊`, and `α ≠ β`,
then the origin commutativity relation `(\mathcal B_\beta \mathcal B_\alpha F_{0,\delta})(0) =
(\mathcal B_\alpha \mathcal B_\beta F_{0,\delta})(0)` cannot hold for arbitrarily large `δ`. -/
theorem not_frequently_berezinIteratedDiff_zero_zero {m α β : ℝ} (hm : 0 < m)
    (hm_even : ∀ j : ℕ, 0 < j → m ≠ 2 * (j : ℝ)) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    ¬ ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0 := by
  intro hfreq
  let K : ℕ := Nat.floor (m / 2)
  have hK_lt : (K : ℝ) < m / 2 := by
    have hle : (K : ℝ) ≤ m / 2 := Nat.floor_le (by positivity)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hK_pos
    · rw [← hK0, Nat.cast_zero] at heq; linarith
    · exact hm_even K hK_pos (by linarith)
  have hm_lt_K1 : m / 2 < ((K + 1 : ℕ) : ℝ) := by
    simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (m / 2)
  have hU_eq : ∀ j ∈ Finset.range (K + 1),
      weightedBerezinKernelMoment m α β j = weightedBerezinKernelMoment m β α j := fun j hj ↦ by
    have hjk : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact weightedBerezinKernelMoment_eq_of_lt_half_m hm hα hβ hfreq
      (lt_of_le_of_lt (by exact_mod_cast hjk) hK_lt)
  obtain ⟨x₁, hx₁, hx₁_bd⟩ := uTerm_cutoff hm hα hβ
  obtain ⟨x₂, hx₂, hx₂_bd⟩ := uTerm_cutoff hm hβ hα
  let x₀ : ℝ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  have hfreq_x := frequently_uTerm_eq hm hα hβ hfreq
  let g : ℝ → ℝ := fun x ↦
    ((∑' i : ℕ, uTerm m α β i x) - ∑' i : ℕ, uTerm m β α i x) / x
  let C₁ : ℝ := 2 * (2 * Real.pi / m * α ^ (-2 / m) * Real.Gamma (2 / m)) *
    ((β ^ 2 / α) ^ (2 / m)) ^ (K + 1)
  let C₂ : ℝ := 2 * (2 * Real.pi / m * β ^ (-2 / m) * Real.Gamma (2 / m)) *
    ((α ^ 2 / β) ^ (2 / m)) ^ (K + 1)
  let h_term : ℕ → ℝ → ℝ := fun j x ↦
    weightedBerezinKernelMoment m α β j * x ^ (2 * (j : ℝ) / m) *
      (((1 + β * x) ^ (-((2 * (j : ℝ) + 2) / m)) -
        (1 + α * x) ^ (-((2 * (j : ℝ) + 2) / m))) / x)
  let h_tail : ℝ → ℝ := fun x ↦
    ((∑' j : ℕ, uTerm m α β (j + (K + 1)) x) - ∑' j : ℕ, uTerm m β α (j + (K + 1)) x) / x
  have hL : Tendsto g (𝓝[>] 0)
      (𝓝 (weightedBerezinKernelMoment m α β 0 * (-(2 / m) * (β - α)))) := by
    have h0_tend : Tendsto (h_term 0) (𝓝[>] 0)
        (𝓝 (weightedBerezinKernelMoment m α β 0 * (-(2 / m) * (β - α)))) := by
      have ht := (tendsto_one_add_mul_rpow_neg_sub_rpow_div α β (2 / m)).const_mul
        (weightedBerezinKernelMoment m α β 0)
      refine ht.congr fun x ↦ ?_
      simp [h_term]
    have h_higher : ∀ j ∈ Finset.Ico 1 (K + 1), Tendsto (h_term j) (𝓝[>] 0) (𝓝 0) := by
      intro j hj
      have hj1 : 0 < j := (Finset.mem_Ico.mp hj).1
      have hexp : 0 < 2 * (j : ℝ) / m := div_pos (mul_pos two_pos (by exact_mod_cast hj1)) hm
      have h1 := (tendsto_rpow_nhdsGT_zero hexp).const_mul (weightedBerezinKernelMoment m α β j)
      have h2 := tendsto_one_add_mul_rpow_neg_sub_rpow_div α β ((2 * (j : ℝ) + 2) / m)
      simpa [h_term] using h1.mul h2
    have h_sum_higher : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.Ico 1 (K + 1), h_term j x)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.Ico 1 (K + 1)) h_higher
    have h_tail_tend : Tendsto h_tail (𝓝[>] 0) (𝓝 0) := by
      have hexp : 0 < 2 * ((K + 1 : ℕ) : ℝ) / m - 1 := by
        rw [sub_pos, lt_div_iff₀ hm]; linarith
      have hle : ∀ᶠ x in 𝓝[>] 0,
          |h_tail x| ≤ (C₁ + C₂) * x ^ (2 * ((K + 1 : ℕ) : ℝ) / m - 1) := by
        filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
        have hx_pos : 0 < x := hx.1
        have hx_le1 : x ≤ x₁ := le_trans hx.2.le (min_le_left _ _)
        have hx_le2 : x ≤ x₂ := le_trans hx.2.le (min_le_right _ _)
        have ht1 := uTerm_tail_le hm hα hβ hx_pos.le (hx₁_bd x hx_pos.le hx_le1) (K + 1)
        have ht2 := uTerm_tail_le hm hβ hα hx_pos.le (hx₂_bd x hx_pos.le hx_le2) (K + 1)
        have hs1_nn : 0 ≤ ∑' j : ℕ, uTerm m α β (j + (K + 1)) x :=
          tsum_nonneg fun _ ↦ uTerm_nonneg hm hα hβ hx_pos.le _
        have hs2_nn : 0 ≤ ∑' j : ℕ, uTerm m β α (j + (K + 1)) x :=
          tsum_nonneg fun _ ↦ uTerm_nonneg hm hβ hα hx_pos.le _
        have hpow_div : x ^ (2 * ((K + 1 : ℕ) : ℝ) / m) / x =
            x ^ (2 * ((K + 1 : ℕ) : ℝ) / m - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one x]
          exact (Real.rpow_sub hx_pos _ 1).symm
        dsimp only [h_tail]
        rw [abs_div, abs_of_pos hx_pos]
        calc |∑' j : ℕ, uTerm m α β (j + (K + 1)) x -
                ∑' j : ℕ, uTerm m β α (j + (K + 1)) x| / x
            ≤ (∑' j : ℕ, uTerm m α β (j + (K + 1)) x +
                ∑' j : ℕ, uTerm m β α (j + (K + 1)) x) / x := by
              gcongr; exact (abs_sub _ _).trans (by
                rw [abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn])
          _ ≤ (C₁ * x ^ (2 * ((K + 1 : ℕ) : ℝ) / m) +
                C₂ * x ^ (2 * ((K + 1 : ℕ) : ℝ) / m)) / x := by
              gcongr
          _ = (C₁ + C₂) * x ^ (2 * ((K + 1 : ℕ) : ℝ) / m - 1) := by
              rw [← add_mul, mul_div_assoc, hpow_div]
      exact tendsto_zero_of_abs_le_eventually hle
        (by simpa using (tendsto_rpow_nhdsGT_zero hexp).const_mul (C₁ + C₂))
    have h_tot := (h0_tend.add h_sum_higher).add h_tail_tend
    rw [add_zero, add_zero] at h_tot
    refine h_tot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
    have hx_pos : 0 < x := hx.1
    have hs1 := summable_uTerm hm hα hβ hx_pos.le
      (hx₁_bd x hx_pos.le (hx.2.le.trans (min_le_left _ _)))
    have hs2 := summable_uTerm hm hβ hα hx_pos.le
      (hx₂_bd x hx_pos.le (hx.2.le.trans (min_le_right _ _)))
    have hsum_eq :
        (∑ j ∈ Finset.range (K + 1), uTerm m α β j x -
          ∑ j ∈ Finset.range (K + 1), uTerm m β α j x) / x =
        h_term 0 x + ∑ j ∈ Finset.Ico 1 (K + 1), h_term j x := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      have hterm_id : ∀ j ∈ Finset.range (K + 1),
          (uTerm m α β j x - uTerm m β α j x) / x = h_term j x := fun j hj ↦ by
        rw [uTerm_eq hβ.le hx_pos.le, uTerm_eq hα.le hx_pos.le, ← hU_eq j hj]
        dsimp only [h_term]; ring
      rw [Finset.sum_congr rfl hterm_id, Finset.sum_range_succ' (fun j ↦ h_term j x) K, add_comm]
      congr 1
      have heq_ico : Finset.Ico 1 (K + 1) =
          (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
        constructor
        · rintro ⟨ha1, haK⟩; exact ⟨a - 1, by omega, by omega⟩
        · rintro ⟨b, hbK, rfl⟩; omega
      rw [heq_ico, Finset.sum_map]; rfl
    dsimp only [g, h_tail]
    rw [← hs1.sum_add_tsum_nat_add (K + 1), ← hs2.sum_add_tsum_nat_add (K + 1), ← hsum_eq]
    ring
  have hL0 := eq_zero_of_tendsto_of_frequently_eq_zero hL fun η hη ↦ by
    obtain ⟨x, hx_pos, hx_lt, hsum_eq⟩ := hfreq_x η hη
    exact ⟨x, hx_pos, hx_lt, by dsimp only [g]; rw [hsum_eq, sub_self, zero_div]⟩
  have hU0_pos : 0 < weightedBerezinKernelMoment m α β 0 :=
    weightedBerezinKernelMoment_pos hm hα hβ 0
  rcases mul_eq_zero.mp hL0 with hU0 | hdiff
  · exact hU0_pos.ne' hU0
  · rcases mul_eq_zero.mp hdiff with hneg | hba
    · exact (div_pos two_pos hm).ne' (neg_eq_zero.mp hneg)
    · exact hαβ (sub_eq_zero.mp hba).symm

/-- `¬ Eventually` corollary of Lemma 6.2(ii) (`\label{lastlem}`). -/
theorem not_eventually_berezinIteratedDiff_zero_zero {m α β : ℝ} (hm : 0 < m)
    (hm_even : ∀ j : ℕ, 0 < j → m ≠ 2 * (j : ℝ)) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    ¬ ∀ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ 0) 0 = 0 :=
  fun hev ↦ not_frequently_berezinIteratedDiff_zero_zero hm hm_even hα hβ hαβ hev.frequently

/-- Literal sequence form of **Lemma 6.2(ii) (`\label{lastlem}`, lines 1128–1132)**: if `m > 0`,
`m ∉ 2 ℤ₊`, and `α ≠ β`, then `\eqref{eq2}` cannot hold for all terms of any sequence `δ j → ∞`.
-/
theorem not_forall_tendsto_berezinIteratedDiff_zero_zero {m α β : ℝ} (hm : 0 < m)
    (hm_even : ∀ j : ℕ, 0 < j → m ≠ 2 * (j : ℝ)) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop atTop) :
    ¬ ∀ j : ℕ, berezinIteratedDiff m α β (radialPowerTestFun m (δ j) 0) 0 = 0 := by
  intro hzero
  refine not_frequently_berezinIteratedDiff_zero_zero hm hm_even hα hβ hαβ ?_
  rw [frequently_atTop]
  intro M
  obtain ⟨j, hj⟩ := (hδ.eventually (eventually_ge_atTop M)).exists
  exact ⟨δ j, hj, hzero j⟩

end

/-! ### 4. Moment Extraction from `\eqref{kfin}` at `N` and `N + 1` (All `m ≠ 2`) -/

private def vTerm (m γ₁ γ₂ : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) *
    (((γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * (k : ℝ) / m)) *
      gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N))

private lemma vTerm_nonneg {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (N k : ℕ) :
    0 ≤ vTerm m γ₁ γ₂ N k x := by
  dsimp only [vTerm]
  have h1 : 0 ≤ (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) :=
    Real.rpow_nonneg (by nlinarith) _
  have h2 : 0 ≤ (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * (k : ℝ) / m) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by nlinarith)) _
  have h3 := (gammaRatioBinom_pos hm k N).le
  have h4 := (berezinKernelMoment_pos hm hγ₂ hγ₁ (k + N)).le
  positivity

private lemma vTerm_tsum_eq_of_kfin {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hδ : 0 < δ) (hδ1 : β ^ 2 < α * (β + δ)) (hδ2 : α ^ 2 < β * (α + δ)) (N : ℕ)
    (hzero : berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0) :
    (∑' k : ℕ, vTerm m α β N k δ⁻¹) = ∑' k : ℕ, vTerm m β α N k δ⁻¹ := by
  have hkfin := berezinIteratedDiff_radialPowerTestFun_eq_zero_imp hm hα hβ hδ hδ1 hδ2 N hzero
  have hrew : ∀ γ₁ γ₂ : ℝ, 0 < γ₂ →
      ((1 / (1 + γ₂ / δ)) ^ ((2 * (N : ℝ) + 2) / m)) *
        ∑' k : ℕ, ((γ₂ ^ 2 / (γ₂ + δ)) ^ (2 * (k : ℝ) / m)) *
          gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N) =
      ∑' k : ℕ, vTerm m γ₁ γ₂ N k δ⁻¹ := fun γ₁ γ₂ _ ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [vTerm]
    have hpre : (1 / (1 + γ₂ / δ)) ^ ((2 * (N : ℝ) + 2) / m) =
        (1 + γ₂ * δ⁻¹) ^ (-((2 * (N : ℝ) + 2) / m)) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        div_eq_mul_inv]
    have hbase : γ₂ ^ 2 / (γ₂ + δ) = γ₂ ^ 2 * δ⁻¹ / (1 + γ₂ * δ⁻¹) := by
      have h1bd : γ₂ + δ = δ * (1 + γ₂ * δ⁻¹) := by field_simp [hδ.ne']; ring
      rw [h1bd]; field_simp [hδ.ne']
    rw [hpre, hbase]
  rw [hrew α β hβ, hrew β α hα] at hkfin
  exact hkfin

private lemma vTerm_le_bound {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (N : ℕ) :
    ∃ C > 0, ∀ k : ℕ,
      vTerm m γ₁ γ₂ N k x ≤
        C * ((k : ℝ) + 1) ^ (Nat.ceil (2 * (N : ℝ) / m) + 2) *
          (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k := by
  obtain ⟨C_P, hC_P, hP⟩ := gammaRatioBinom_le_pow hm N
  let C_V : ℝ := 2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)
  have hC_V : 0 < C_V := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 / m)
    have := Real.rpow_pos_of_pos hγ₁ (-2 / m)
    positivity
  let C := C_P * C_V * (γ₁ ^ (-(2 / m))) ^ N
  have hC : 0 < C := mul_pos (mul_pos hC_P hC_V) (pow_pos (Real.rpow_pos_of_pos hγ₁ _) N)
  refine ⟨C, hC, fun k ↦ ?_⟩
  dsimp only [vTerm]
  have hpre_le : (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by rw [neg_nonpos]; positivity)
  have hbase_le : (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * (k : ℝ) / m) ≤
      (γ₂ ^ 2) ^ (2 * (k : ℝ) / m) * x ^ (2 * (k : ℝ) / m) := by
    have hdiv : γ₂ ^ 2 * x / (1 + γ₂ * x) ≤ γ₂ ^ 2 * x :=
      div_le_self (by positivity) (by nlinarith)
    calc (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * (k : ℝ) / m)
        ≤ (γ₂ ^ 2 * x) ^ (2 * (k : ℝ) / m) :=
          Real.rpow_le_rpow (div_nonneg (by positivity) (by nlinarith)) hdiv (by positivity)
      _ = (γ₂ ^ 2) ^ (2 * (k : ℝ) / m) * x ^ (2 * (k : ℝ) / m) :=
          Real.mul_rpow (sq_nonneg _) hx
  have hpow_g : (γ₂ ^ 2) ^ (2 * (k : ℝ) / m) = ((γ₂ ^ 2) ^ (2 / m)) ^ k := by
    rw [← Real.rpow_natCast ((γ₂ ^ 2) ^ (2 / m)) k, ← Real.rpow_mul (sq_nonneg _)]; congr 1; ring
  have hpow_x : x ^ (2 * (k : ℝ) / m) = (x ^ (2 / m)) ^ k := by
    rw [← Real.rpow_natCast (x ^ (2 / m)) k, ← Real.rpow_mul hx]; congr 1; ring
  have hpow_q : ((γ₂ ^ 2) ^ (2 / m)) ^ k * (γ₁ ^ (-(2 / m))) ^ k =
      ((γ₂ ^ 2 / γ₁) ^ (2 / m)) ^ k := by
    rw [← mul_pow]; congr 1
    rw [Real.div_rpow (sq_nonneg _) hγ₁.le, Real.rpow_neg hγ₁.le, ← div_eq_mul_inv]
  have hV := berezinKernelMoment_le_geom hm hγ₂ hγ₁ (k + N)
  rw [pow_add] at hV
  have hP_k := hP k
  have hP_nn : 0 ≤ gammaRatioBinom m k N := (gammaRatioBinom_pos hm k N).le
  have hV_nn : 0 ≤ berezinKernelMoment m γ₂ γ₁ (k + N) :=
    (berezinKernelMoment_pos hm hγ₂ hγ₁ (k + N)).le
  calc (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) *
          ((γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * (k : ℝ) / m) *
            gammaRatioBinom m k N * berezinKernelMoment m γ₂ γ₁ (k + N))
      ≤ 1 * (((γ₂ ^ 2) ^ (2 * (k : ℝ) / m) * x ^ (2 * (k : ℝ) / m)) *
          (C_P * ((k : ℝ) + 1) ^ (Nat.ceil (2 * (N : ℝ) / m) + 2)) *
          (C_V * ((γ₁ ^ (-(2 / m))) ^ k * (γ₁ ^ (-(2 / m))) ^ N))) := by
        gcongr
    _ = C * ((k : ℝ) + 1) ^ (Nat.ceil (2 * (N : ℝ) / m) + 2) *
          ((((γ₂ ^ 2) ^ (2 / m)) ^ k * (γ₁ ^ (-(2 / m))) ^ k) * (x ^ (2 / m)) ^ k) := by
        rw [hpow_g, hpow_x]; dsimp only [C]; ring
    _ = C * ((k : ℝ) + 1) ^ (Nat.ceil (2 * (N : ℝ) / m) + 2) *
          (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k := by
        rw [hpow_q, mul_pow]

private lemma summable_vTerm {m γ₁ γ₂ x : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hx : 0 ≤ x) (hx_lt : ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m) ≤ 1 / 2) (N : ℕ) :
    Summable fun k : ℕ ↦ vTerm m γ₁ γ₂ N k x := by
  obtain ⟨C, _, hC⟩ := vTerm_le_bound hm hγ₁ hγ₂ hx N
  let M : ℕ := Nat.ceil (2 * (N : ℝ) / m) + 2
  have hs := (summable_pow_mul_geometric_of_norm_lt_one M
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (2 * C)
  rw [← summable_nat_add_iff 1] at hs
  refine Summable.of_nonneg_of_le (vTerm_nonneg hm hγ₁ hγ₂ hx N) (fun k ↦ ?_) hs
  have hr_le : (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx _))
      hx_lt k
  have hpow1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ']
  calc vTerm m γ₁ γ₂ N k x
      ≤ C * ((k : ℝ) + 1) ^ M * (((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m)) ^ k := hC k
    _ ≤ C * ((k : ℝ) + 1) ^ M * (1 / 2 : ℝ) ^ k := by gcongr
    _ = 2 * C * (((k + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [hpow1]; push_cast; ring

private lemma vTerm_tail_le {m γ₁ γ₂ : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (N K : ℕ) :
    ∃ C > 0, ∀ x, 0 ≤ x → ((γ₂ ^ 2 / γ₁) ^ (2 / m)) * x ^ (2 / m) ≤ 1 / 2 →
      (∑' j : ℕ, vTerm m γ₁ γ₂ N (j + K) x) ≤ C * x ^ (2 * (K : ℝ) / m) := by
  obtain ⟨C_P, hC_P, hP⟩ := gammaRatioBinom_le_pow hm N
  let M : ℕ := Nat.ceil (2 * (N : ℝ) / m) + 2
  let C_V : ℝ := 2 * Real.pi / m * γ₁ ^ (-2 / m) * Real.Gamma (2 / m)
  have hC_V : 0 < C_V := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 / m)
    have := Real.rpow_pos_of_pos hγ₁ (-2 / m)
    positivity
  let C₀ : ℝ := C_P * C_V * (γ₁ ^ (-(2 / m))) ^ N
  have hC₀ : 0 < C₀ := mul_pos (mul_pos hC_P hC_V) (pow_pos (Real.rpow_pos_of_pos hγ₁ _) N)
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ j
  have hs_j : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ j := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one M
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 2
    rw [← summable_nat_add_iff 1] at hs
    exact hs.congr fun j ↦ by rw [pow_succ']; ring
  have hS_pos : 0 < S := by
    have h0_lt : 0 < ((0 + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ 0 := by norm_num
    exact h0_lt.trans_le (hs_j.le_tsum 0 fun j _ ↦ by positivity)
  let q := (γ₂ ^ 2 / γ₁) ^ (2 / m)
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  let C := C₀ * ((K : ℝ) + 1) ^ M * q ^ K * S
  refine ⟨C, by positivity, fun x hx hx_lt ↦ ?_⟩
  have hpow_K : (x ^ (2 / m)) ^ K = x ^ (2 * (K : ℝ) / m) := by
    rw [← Real.rpow_natCast (x ^ (2 / m)) K, ← Real.rpow_mul hx]; congr 1; ring
  have hs_shift : Summable fun j : ℕ ↦ vTerm m γ₁ γ₂ N (j + K) x :=
    (summable_nat_add_iff K).mpr (summable_vTerm hm hγ₁ hγ₂ hx hx_lt N)
  have hs_bound : Summable fun j : ℕ ↦
      (C₀ * ((K : ℝ) + 1) ^ M * q ^ K * x ^ (2 * (K : ℝ) / m)) *
        (((j + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ j) :=
    hs_j.mul_left _
  have hpt : ∀ j : ℕ, vTerm m γ₁ γ₂ N (j + K) x ≤
      (C₀ * ((K : ℝ) + 1) ^ M * q ^ K * x ^ (2 * (K : ℝ) / m)) *
        (((j + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ j) := fun j ↦ by
    have hpre_le : (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by rw [neg_nonpos]; positivity)
    have hbase_le : (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * ((j + K : ℕ) : ℝ) / m) ≤
        ((γ₂ ^ 2) ^ (2 / m) * x ^ (2 / m)) ^ (j + K) := by
      have hdiv : γ₂ ^ 2 * x / (1 + γ₂ * x) ≤ γ₂ ^ 2 * x :=
        div_le_self (by positivity) (by nlinarith)
      have h1 : (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * ((j + K : ℕ) : ℝ) / m) ≤
          (γ₂ ^ 2 * x) ^ (2 * ((j + K : ℕ) : ℝ) / m) :=
        Real.rpow_le_rpow (div_nonneg (by positivity) (by nlinarith)) hdiv (by positivity)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (sq_nonneg _) hx, mul_pow,
        ← Real.rpow_natCast ((γ₂ ^ 2) ^ (2 / m)) (j + K), ← Real.rpow_mul (sq_nonneg _),
        ← Real.rpow_natCast (x ^ (2 / m)) (j + K), ← Real.rpow_mul hx]
      congr 2 <;> ring
    have hV := berezinKernelMoment_le_geom hm hγ₂ hγ₁ (j + K + N)
    rw [pow_add (γ₁ ^ (-(2 / m))) (j + K) N] at hV
    have hP_jk := hP (j + K)
    have hP_nn : 0 ≤ gammaRatioBinom m (j + K) N := (gammaRatioBinom_pos hm (j + K) N).le
    have hV_nn : 0 ≤ berezinKernelMoment m γ₂ γ₁ (j + K + N) :=
      (berezinKernelMoment_pos hm hγ₂ hγ₁ (j + K + N)).le
    have hmul_poly : (((j + K : ℕ) : ℝ) + 1) ^ M ≤
        ((K : ℝ) + 1) ^ M * ((j + 1 : ℕ) : ℝ) ^ M := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ M
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) K]
    have hpow_q : (((γ₂ ^ 2) ^ (2 / m) * x ^ (2 / m)) ^ (j + K)) * (γ₁ ^ (-(2 / m))) ^ (j + K) =
        (q ^ K * x ^ (2 * (K : ℝ) / m)) * (q * x ^ (2 / m)) ^ j := by
      have hq_eq : (γ₂ ^ 2) ^ (2 / m) * (γ₁ ^ (-(2 / m))) = q := by
        dsimp only [q]
        rw [Real.div_rpow (sq_nonneg _) hγ₁.le, Real.rpow_neg hγ₁.le, ← div_eq_mul_inv]
      calc (((γ₂ ^ 2) ^ (2 / m) * x ^ (2 / m)) ^ (j + K)) * (γ₁ ^ (-(2 / m))) ^ (j + K)
          = ((γ₂ ^ 2) ^ (2 / m) * γ₁ ^ (-(2 / m)) * x ^ (2 / m)) ^ (j + K) := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ = (q * x ^ (2 / m)) ^ (j + K) := by rw [hq_eq]
        _ = (q ^ K * x ^ (2 * (K : ℝ) / m)) * (q * x ^ (2 / m)) ^ j := by
            rw [pow_add, mul_pow, mul_pow, hpow_K]; ring
    have hrj : (q * x ^ (2 / m)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (mul_nonneg hq.le (Real.rpow_nonneg hx _)) hx_lt j
    dsimp only [vTerm]
    calc (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) *
            ((γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 * ((j + K : ℕ) : ℝ) / m) *
              gammaRatioBinom m (j + K) N * berezinKernelMoment m γ₂ γ₁ (j + K + N))
        ≤ 1 * (((γ₂ ^ 2) ^ (2 / m) * x ^ (2 / m)) ^ (j + K) *
            (C_P * (((j + K : ℕ) : ℝ) + 1) ^ M) *
            (C_V * ((γ₁ ^ (-(2 / m))) ^ (j + K) * (γ₁ ^ (-(2 / m))) ^ N))) := by
          gcongr
      _ = C₀ * (((j + K : ℕ) : ℝ) + 1) ^ M *
            ((q ^ K * x ^ (2 * (K : ℝ) / m)) * (q * x ^ (2 / m)) ^ j) := by
          rw [← hpow_q]; dsimp only [C₀]; ring
      _ ≤ C₀ * (((K : ℝ) + 1) ^ M * ((j + 1 : ℕ) : ℝ) ^ M) *
            ((q ^ K * x ^ (2 * (K : ℝ) / m)) * (q * x ^ (2 / m)) ^ j) := by gcongr
      _ ≤ C₀ * (((K : ℝ) + 1) ^ M * ((j + 1 : ℕ) : ℝ) ^ M) *
            ((q ^ K * x ^ (2 * (K : ℝ) / m)) * (1 / 2 : ℝ) ^ j) := by gcongr
      _ = _ := by ring
  calc (∑' j : ℕ, vTerm m γ₁ γ₂ N (j + K) x)
      ≤ ∑' j : ℕ, (C₀ * ((K : ℝ) + 1) ^ M * q ^ K * x ^ (2 * (K : ℝ) / m)) *
          (((j + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ j) :=
        hs_shift.tsum_le_tsum hpt hs_bound
    _ = (C₀ * ((K : ℝ) + 1) ^ M * q ^ K * x ^ (2 * (K : ℝ) / m)) * S := tsum_mul_left
    _ = C * x ^ (2 * (K : ℝ) / m) := by dsimp only [C]; ring

private lemma tendsto_vTerm_zero {m γ₁ γ₂ : ℝ} (hm : 0 < m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (N : ℕ) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, vTerm m γ₁ γ₂ N k x) (𝓝[>] 0)
      (𝓝 ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m γ₂ γ₁ N)) := by
  obtain ⟨x₀, hx₀, hx₀_bd⟩ := uTerm_cutoff hm hγ₁ hγ₂
  obtain ⟨C_tail, hC_tail, htail_bd⟩ := vTerm_tail_le hm hγ₁ hγ₂ N 1
  have hv0 : Tendsto (fun x : ℝ ↦ vTerm m γ₁ γ₂ N 0 x) (𝓝[>] 0)
      (𝓝 ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m γ₂ γ₁ N)) := by
    have ht := (tendsto_one_add_mul_rpow_neg_one γ₂ ((2 * (N : ℝ) + 2) / m)).mul_const
      ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m γ₂ γ₁ N)
    rw [one_mul] at ht
    refine ht.congr fun x ↦ ?_
    simp [vTerm, gammaRatioBinom_zero_left hm N]
  have htail_tend : Tendsto (fun x : ℝ ↦ ∑' j : ℕ, vTerm m γ₁ γ₂ N (j + 1) x)
      (𝓝[>] 0) (𝓝 0) := by
    have hle : ∀ᶠ x in 𝓝[>] 0,
        |∑' j : ℕ, vTerm m γ₁ γ₂ N (j + 1) x| ≤ C_tail * x ^ (2 / m) := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      have hnn : 0 ≤ ∑' j : ℕ, vTerm m γ₁ γ₂ N (j + 1) x :=
        tsum_nonneg fun j ↦ vTerm_nonneg hm hγ₁ hγ₂ hx.1.le N _
      rw [abs_of_nonneg hnn]
      simpa using htail_bd x hx.1.le (hx₀_bd x hx.1.le hx.2.le)
    exact tendsto_zero_of_abs_le_eventually hle
      (by simpa using (tendsto_rpow_nhdsGT_zero (div_pos two_pos hm)).const_mul C_tail)
  have htot := hv0.add htail_tend
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
  have hs := summable_vTerm hm hγ₁ hγ₂ hx.1.le (hx₀_bd x hx.1.le hx.2.le) N
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]

private lemma frequently_vTerm_eq {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (N : ℕ) (hfreq : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0) :
    ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧
      (∑' k : ℕ, vTerm m α β N k x) = ∑' k : ℕ, vTerm m β α N k x :=
  frequently_inv_of_frequently_atTop hfreq (max (β ^ 2 / α + 1) (α ^ 2 / β + 1))
    fun _ hδM hδ_pos hzero ↦
      let ⟨hδ1, hδ2⟩ := large_delta_quad hα hβ hδM
      vTerm_tsum_eq_of_kfin hm hα hβ hδ_pos hδ1 hδ2 N hzero

public section

/-- Extraction of the moment symmetry `\eqref{eq1}` ($V_{\beta,\alpha}(N) = V_{\alpha,\beta}(N)$)
directly from `\eqref{kfin}` at angular mode `N` for arbitrarily large `δ`. -/
theorem berezinKernelMoment_eq_of_frequently_kfin {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (N : ℕ)
    (hfreq : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0) :
    berezinKernelMoment m β α N = berezinKernelMoment m α β N := by
  have hfreq_x := frequently_vTerm_eq hm hα hβ N hfreq
  have htend := (tendsto_vTerm_zero hm hα hβ N).sub (tendsto_vTerm_zero hm hβ hα N)
  have hdiff0 := eq_zero_of_tendsto_of_frequently_eq_zero htend fun η hη ↦ by
    obtain ⟨x, hx0, hxη, heq⟩ := hfreq_x η hη
    exact ⟨x, hx0, hxη, by simp only [heq, sub_self]⟩
  have hG : (Real.Gamma (2 / m))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [← mul_sub, mul_eq_zero] at hdiff0
  rcases hdiff0 with hG0 | hsub0
  · exact absurd hG0 hG
  · exact sub_eq_zero.mp hsub0

/-- Unconditional moment-difference contradiction for **all `m > 0` with `m ≠ 2`**: if
`\eqref{kfin}` holds for arbitrarily large `δ` at two consecutive modes `N` and `N + 1`,
then `α = β`. -/
theorem eq_of_frequently_kfin_two {m α β : ℝ} (hm : 0 < m) (hm2 : m ≠ 2)
    (hα : 0 < α) (hβ : 0 < β) (N : ℕ)
    (hfreq0 : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0)
    (hfreq1 : ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ (N + 1)) = 0) :
    α = β := by
  have hV_N : berezinKernelMoment m β α N = berezinKernelMoment m α β N :=
    berezinKernelMoment_eq_of_frequently_kfin hm hα hβ N hfreq0
  have hV_N1 : berezinKernelMoment m β α (N + 1) = berezinKernelMoment m α β (N + 1) :=
    berezinKernelMoment_eq_of_frequently_kfin hm hα hβ (N + 1) hfreq1
  obtain ⟨x₁, hx₁, hx₁_bd⟩ := uTerm_cutoff hm hα hβ
  obtain ⟨x₂, hx₂, hx₂_bd⟩ := uTerm_cutoff hm hβ hα
  let x₀ : ℝ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  have hfreq_x := frequently_vTerm_eq hm hα hβ N hfreq0
  rcases lt_or_gt_of_ne hm2 with hm_lt | hm_gt
  · have hexp_pos : 0 < 2 / m - 1 := by rw [sub_pos, lt_div_iff₀ hm]; linarith
    obtain ⟨C₁, hC₁, htail₁⟩ := vTerm_tail_le hm hα hβ N 1
    obtain ⟨C₂, hC₂, htail₂⟩ := vTerm_tail_le hm hβ hα N 1
    let p_N : ℝ := (2 * (N : ℝ) + 2) / m
    let g : ℝ → ℝ := fun x ↦
      ((∑' k : ℕ, vTerm m α β N k x) - ∑' k : ℕ, vTerm m β α N k x) / x
    have hv0_tend : Tendsto (fun x : ℝ ↦ (vTerm m α β N 0 x - vTerm m β α N 0 x) / x)
        (𝓝[>] 0) (𝓝 (((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N) *
          (-p_N * (β - α)))) := by
      have ht := (tendsto_one_add_mul_rpow_neg_sub_rpow_div α β p_N).const_mul
        ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N)
      refine ht.congr fun x ↦ ?_
      simp only [vTerm, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero,
        gammaRatioBinom_zero_left hm N, zero_add, hV_N]
      dsimp only [p_N]; ring
    have htail_tend : Tendsto (fun x : ℝ ↦
        ((∑' j : ℕ, vTerm m α β N (j + 1) x) -
          ∑' j : ℕ, vTerm m β α N (j + 1) x) / x) (𝓝[>] 0) (𝓝 0) := by
      have hle : ∀ᶠ x in 𝓝[>] 0,
          |((∑' j : ℕ, vTerm m α β N (j + 1) x) -
            ∑' j : ℕ, vTerm m β α N (j + 1) x) / x| ≤ (C₁ + C₂) * x ^ (2 / m - 1) := by
        filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
        have hx_pos : 0 < x := hx.1
        have h1 := htail₁ x hx_pos.le (hx₁_bd x hx_pos.le (hx.2.le.trans (min_le_left _ _)))
        have h2 := htail₂ x hx_pos.le (hx₂_bd x hx_pos.le (hx.2.le.trans (min_le_right _ _)))
        have hs1_nn : 0 ≤ ∑' j : ℕ, vTerm m α β N (j + 1) x :=
          tsum_nonneg fun _ ↦ vTerm_nonneg hm hα hβ hx_pos.le N _
        have hs2_nn : 0 ≤ ∑' j : ℕ, vTerm m β α N (j + 1) x :=
          tsum_nonneg fun _ ↦ vTerm_nonneg hm hβ hα hx_pos.le N _
        have hpow_div : x ^ (2 * ((1 : ℕ) : ℝ) / m) / x = x ^ (2 / m - 1) := by
          rw [Nat.cast_one, mul_one]
          conv_lhs => rhs; rw [← Real.rpow_one x]
          exact (Real.rpow_sub hx_pos _ 1).symm
        rw [abs_div, abs_of_pos hx_pos]
        calc |∑' j : ℕ, vTerm m α β N (j + 1) x -
                ∑' j : ℕ, vTerm m β α N (j + 1) x| / x
            ≤ (∑' j : ℕ, vTerm m α β N (j + 1) x +
                ∑' j : ℕ, vTerm m β α N (j + 1) x) / x := by
              gcongr; exact (abs_sub _ _).trans (by
                rw [abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn])
          _ ≤ (C₁ * x ^ (2 * ((1 : ℕ) : ℝ) / m) + C₂ * x ^ (2 * ((1 : ℕ) : ℝ) / m)) / x := by
              gcongr
          _ = (C₁ + C₂) * x ^ (2 / m - 1) := by rw [← add_mul, mul_div_assoc, hpow_div]
      exact tendsto_zero_of_abs_le_eventually hle
        (by simpa using (tendsto_rpow_nhdsGT_zero hexp_pos).const_mul (C₁ + C₂))
    have hL : Tendsto g (𝓝[>] 0) (𝓝 (((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N) *
        (-p_N * (β - α)))) := by
      have htot := hv0_tend.add htail_tend
      rw [add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      have hs1 := summable_vTerm hm hα hβ hx.1.le
        (hx₁_bd x hx.1.le (hx.2.le.trans (min_le_left _ _))) N
      have hs2 := summable_vTerm hm hβ hα hx.1.le
        (hx₂_bd x hx.1.le (hx.2.le.trans (min_le_right _ _))) N
      dsimp only [g]
      rw [← hs1.sum_add_tsum_nat_add 1, ← hs2.sum_add_tsum_nat_add 1,
        Finset.sum_range_one, Finset.sum_range_one]
      ring
    have hL0 := eq_zero_of_tendsto_of_frequently_eq_zero hL fun η hη ↦ by
      obtain ⟨x, hx0, hxη, heq⟩ := hfreq_x η hη
      exact ⟨x, hx0, hxη, by dsimp only [g]; rw [heq, sub_self, zero_div]⟩
    have hG_pos : 0 < (Real.Gamma (2 / m))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
    have hV_pos : 0 < berezinKernelMoment m α β N := berezinKernelMoment_pos hm hα hβ N
    have hp_pos : 0 < p_N := by positivity
    rcases mul_eq_zero.mp hL0 with hGV | hpb
    · exact absurd hGV (mul_pos hG_pos hV_pos).ne'
    · rcases mul_eq_zero.mp hpb with hp | hba
      · exact absurd hp (neg_ne_zero.mpr hp_pos.ne')
      · exact (sub_eq_zero.mp hba).symm
  · have hexp_k0 : 0 < 1 - 2 / m := by rw [sub_pos, div_lt_one hm]; exact hm_gt
    have hexp_tail : 0 < 2 / m := div_pos two_pos hm
    obtain ⟨C₁, hC₁, htail₁⟩ := vTerm_tail_le hm hα hβ N 2
    obtain ⟨C₂, hC₂, htail₂⟩ := vTerm_tail_le hm hβ hα N 2
    let p_N : ℝ := (2 * (N : ℝ) + 2) / m
    let g : ℝ → ℝ := fun x ↦
      ((∑' k : ℕ, vTerm m α β N k x) - ∑' k : ℕ, vTerm m β α N k x) / x ^ (2 / m)
    have hv0_tend : Tendsto (fun x : ℝ ↦ (vTerm m α β N 0 x - vTerm m β α N 0 x) / x ^ (2 / m))
        (𝓝[>] 0) (𝓝 0) := by
      have hle : ∀ᶠ x in 𝓝[>] 0,
          |(vTerm m α β N 0 x - vTerm m β α N 0 x) / x ^ (2 / m)| ≤
            ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N * (p_N * (β + α))) *
              x ^ (1 - 2 / m) := by
        filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
        have hx_pos : 0 < x := hx.1
        have hxp : 0 < x ^ (2 / m) := Real.rpow_pos_of_pos hx_pos _
        have hdiff_eq : vTerm m α β N 0 x - vTerm m β α N 0 x =
            ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N) *
              ((1 + β * x) ^ (-p_N) - (1 + α * x) ^ (-p_N)) := by
          simp only [vTerm, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero,
            gammaRatioBinom_zero_left hm N, zero_add, hV_N]
          dsimp only [p_N]; ring
        have hbd_sub : |(1 + β * x) ^ (-p_N) - (1 + α * x) ^ (-p_N)| ≤ p_N * (β + α) * x := by
          have h1 := abs_one_add_rpow_neg_sub_le hβ.le (by positivity : 0 ≤ p_N) hx_pos.le
          have h2 := abs_one_add_rpow_neg_sub_le hα.le (by positivity : 0 ≤ p_N) hx_pos.le
          calc |(1 + β * x) ^ (-p_N) - (1 + α * x) ^ (-p_N)|
              = |((1 + β * x) ^ (-p_N) - 1) - ((1 + α * x) ^ (-p_N) - 1)| := by ring_nf
            _ ≤ |(1 + β * x) ^ (-p_N) - 1| + |(1 + α * x) ^ (-p_N) - 1| := abs_sub _ _
            _ ≤ p_N * β * x + p_N * α * x := add_le_add h1 h2
            _ = p_N * (β + α) * x := by ring
        have hG_nn : 0 ≤ (Real.Gamma (2 / m))⁻¹ :=
          (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))).le
        have hV_nn : 0 ≤ berezinKernelMoment m α β N := (berezinKernelMoment_pos hm hα hβ N).le
        have hpow_div : x / x ^ (2 / m) = x ^ (1 - 2 / m) := by
          conv_lhs => lhs; rw [← Real.rpow_one x]
          exact (Real.rpow_sub hx_pos 1 (2 / m)).symm
        rw [abs_div, abs_of_pos hxp, hdiff_eq, abs_mul,
          abs_of_nonneg (mul_nonneg hG_nn hV_nn)]
        calc (Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N *
                |(1 + β * x) ^ (-p_N) - (1 + α * x) ^ (-p_N)| / x ^ (2 / m)
            ≤ (Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N *
                (p_N * (β + α) * x) / x ^ (2 / m) := by gcongr
          _ = ((Real.Gamma (2 / m))⁻¹ * berezinKernelMoment m α β N * (p_N * (β + α))) *
                (x / x ^ (2 / m)) := by ring
          _ = _ := by rw [hpow_div]
      exact tendsto_zero_of_abs_le_eventually hle
        (by simpa using (tendsto_rpow_nhdsGT_zero hexp_k0).const_mul _)
    have hv1_tend : Tendsto (fun x : ℝ ↦ (vTerm m α β N 1 x - vTerm m β α N 1 x) / x ^ (2 / m))
        (𝓝[>] 0) (𝓝 ((β ^ (4 / m) - α ^ (4 / m)) *
          (gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1)))) := by
      have hterm1 : ∀ γ₁ γ₂ : ℝ, 0 < γ₂ →
          Tendsto (fun x : ℝ ↦ vTerm m γ₁ γ₂ N 1 x / x ^ (2 / m)) (𝓝[>] 0)
            (𝓝 (γ₂ ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m γ₂ γ₁ (1 + N)))) := by
        intro γ₁ γ₂ hγ₂
        have ht := (tendsto_one_add_mul_rpow_neg_one γ₂ (p_N + 2 / m)).const_mul
          (γ₂ ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m γ₂ γ₁ (1 + N)))
        rw [mul_one] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx_pos : 0 < x := hx
        dsimp only [vTerm]
        simp only [Nat.cast_one, mul_one]
        have hsplit : (γ₂ ^ 2 * x / (1 + γ₂ * x)) ^ (2 / m) =
            (γ₂ ^ 2) ^ (2 / m) * x ^ (2 / m) * (1 + γ₂ * x) ^ (-(2 / m)) := by
          rw [Real.div_rpow (by positivity) (by nlinarith),
            Real.mul_rpow (sq_nonneg γ₂) hx_pos.le, div_eq_mul_inv,
            (Real.rpow_neg (by nlinarith) (2 / m)).symm]
        have hγpow : (γ₂ ^ 2) ^ (2 / m) = γ₂ ^ (4 / m) := by
          rw [← Real.rpow_natCast γ₂ 2, ← Real.rpow_mul hγ₂.le]; congr 1; ring
        have hadd : (1 + γ₂ * x) ^ (-p_N) * (1 + γ₂ * x) ^ (-(2 / m)) =
            (1 + γ₂ * x) ^ (-(p_N + 2 / m)) := by
          rw [← Real.rpow_add (by nlinarith)]; congr 1; ring
        have hxp_ne : x ^ (2 / m) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        rw [hsplit, hγpow]
        calc γ₂ ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m γ₂ γ₁ (1 + N)) *
                (1 + γ₂ * x) ^ (-(p_N + 2 / m))
            = γ₂ ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m γ₂ γ₁ (1 + N)) *
                ((1 + γ₂ * x) ^ (-p_N) * (1 + γ₂ * x) ^ (-(2 / m))) *
                (x ^ (2 / m) / x ^ (2 / m)) := by rw [hadd, div_self hxp_ne, mul_one]
          _ = (1 + γ₂ * x) ^ (-((2 * (N : ℝ) + 2) / m)) *
                ((γ₂ ^ (4 / m) * x ^ (2 / m) * (1 + γ₂ * x) ^ (-(2 / m))) *
                  gammaRatioBinom m 1 N * berezinKernelMoment m γ₂ γ₁ (1 + N)) / x ^ (2 / m) := by
                dsimp only [p_N]; ring
      have hsub := (hterm1 α β hβ).sub (hterm1 β α hα)
      rw [Nat.add_comm 1 N, hV_N1] at hsub
      refine (hsub.congr fun x ↦ by ring).trans (by
        have heq_lim : β ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1)) -
            α ^ (4 / m) * (gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1)) =
            (β ^ (4 / m) - α ^ (4 / m)) *
              (gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1)) := by ring
        rw [heq_lim])
    have htail_tend : Tendsto (fun x : ℝ ↦
        ((∑' j : ℕ, vTerm m α β N (j + 2) x) -
          ∑' j : ℕ, vTerm m β α N (j + 2) x) / x ^ (2 / m)) (𝓝[>] 0) (𝓝 0) := by
      have hle : ∀ᶠ x in 𝓝[>] 0,
          |((∑' j : ℕ, vTerm m α β N (j + 2) x) -
            ∑' j : ℕ, vTerm m β α N (j + 2) x) / x ^ (2 / m)| ≤ (C₁ + C₂) * x ^ (2 / m) := by
        filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
        have hx_pos : 0 < x := hx.1
        have hxp : 0 < x ^ (2 / m) := Real.rpow_pos_of_pos hx_pos _
        have h1 := htail₁ x hx_pos.le (hx₁_bd x hx_pos.le (hx.2.le.trans (min_le_left _ _)))
        have h2 := htail₂ x hx_pos.le (hx₂_bd x hx_pos.le (hx.2.le.trans (min_le_right _ _)))
        have hs1_nn : 0 ≤ ∑' j : ℕ, vTerm m α β N (j + 2) x :=
          tsum_nonneg fun _ ↦ vTerm_nonneg hm hα hβ hx_pos.le N _
        have hs2_nn : 0 ≤ ∑' j : ℕ, vTerm m β α N (j + 2) x :=
          tsum_nonneg fun _ ↦ vTerm_nonneg hm hβ hα hx_pos.le N _
        have hpow_div : x ^ (2 * ((2 : ℕ) : ℝ) / m) / x ^ (2 / m) = x ^ (2 / m) := by
          rw [← Real.rpow_sub hx_pos]; congr 1; norm_num; ring
        rw [abs_div, abs_of_pos hxp]
        calc |∑' j : ℕ, vTerm m α β N (j + 2) x -
                ∑' j : ℕ, vTerm m β α N (j + 2) x| / x ^ (2 / m)
            ≤ (∑' j : ℕ, vTerm m α β N (j + 2) x +
                ∑' j : ℕ, vTerm m β α N (j + 2) x) / x ^ (2 / m) := by
              gcongr; exact (abs_sub _ _).trans (by
                rw [abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn])
          _ ≤ (C₁ * x ^ (2 * ((2 : ℕ) : ℝ) / m) + C₂ * x ^ (2 * ((2 : ℕ) : ℝ) / m)) /
                x ^ (2 / m) := by gcongr
          _ = (C₁ + C₂) * x ^ (2 / m) := by rw [← add_mul, mul_div_assoc, hpow_div]
      exact tendsto_zero_of_abs_le_eventually hle
        (by simpa using (tendsto_rpow_nhdsGT_zero hexp_tail).const_mul (C₁ + C₂))
    have hL : Tendsto g (𝓝[>] 0) (𝓝 ((β ^ (4 / m) - α ^ (4 / m)) *
        (gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1)))) := by
      have htot := (hv0_tend.add hv1_tend).add htail_tend
      rw [zero_add, add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      have hs1 := summable_vTerm hm hα hβ hx.1.le
        (hx₁_bd x hx.1.le (hx.2.le.trans (min_le_left _ _))) N
      have hs2 := summable_vTerm hm hβ hα hx.1.le
        (hx₂_bd x hx.1.le (hx.2.le.trans (min_le_right _ _))) N
      dsimp only [g]
      rw [← hs1.sum_add_tsum_nat_add 2, ← hs2.sum_add_tsum_nat_add 2,
        Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    have hL0 := eq_zero_of_tendsto_of_frequently_eq_zero hL fun η hη ↦ by
      obtain ⟨x, hx0, hxη, heq⟩ := hfreq_x η hη
      exact ⟨x, hx0, hxη, by dsimp only [g]; rw [heq, sub_self, zero_div]⟩
    have hPV_pos : 0 < gammaRatioBinom m 1 N * berezinKernelMoment m α β (N + 1) :=
      mul_pos (gammaRatioBinom_pos hm 1 N) (berezinKernelMoment_pos hm hα hβ (N + 1))
    rcases mul_eq_zero.mp hL0 with hpow_diff | hPV0
    · have hinj := Real.rpow_left_inj hβ.le hα.le (by positivity : (4 / m : ℝ) ≠ 0)
      exact (hinj.mp (sub_eq_zero.mp hpow_diff)).symm
    · exact absurd hPV0 hPV_pos.ne'

end

end

end Papers.arxiv_2610_33937

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12954.BesovAverage

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Lebesgue Points of Besov and Fractional Sobolev Functions

This module formalizes the logarithmic Hausdorff negligibility and Hausdorff dimension bound for
the exceptional set of non-Lebesgue points of metric-valued Besov functions
$u \in B^r_{q,\infty}(X, \mu; Y)$ (with complete target $Y$) and fractional Sobolev functions
$u \in W^{r,q}(X, \mu; Y)$ from *Fine properties of Besov functions $B^r_{q,\infty}$ in metric
spaces* (`arXiv:2603.12954v1`), proved under standard Lean axioms.

## Main declarations

* `tendsto_comp_atTop_nhds_zero`, `tendsto_ennreal_comp_atTop_nhds_zero`: convergence to zero
  along non-monotone diverging index sequences.
* `limsup_log_rpow_div_pos_eq_seq`: equality between the continuous-scale and exponential-scale
  positive `limsup` loci for monotone closed-ball set functions.
* `weightedOscillationSet`, `weightedOscillationSet_eq_seq`,
  `logHausdorffMeasure_weightedOscillationSet_eq_zero`, `dimH_weightedOscillationSet_le`:
  logarithmic oscillation set $D_\alpha$, sequential characterization, $\Lambda^{s-rq,\beta}$
  negligibility ($\beta > 1 + \alpha$), and Hausdorff dimension bound $\dim_{\mathcal{H}} D_\alpha
  \le s - rq$.
* `cauchySeq_of_summable_dist`, `cauchySeq_of_tsum_edist_lt_top`: Cauchy criterion from summable
  consecutive step distances.
* `nonLebesgueSet`, `nonLebesgueSet_eq_compl_isLebesguePoint`,
  `nonLebesgueSet_subset_weightedOscillationSet`, `logHausdorffMeasure_nonLebesgueSet_eq_zero`,
  `dimH_nonLebesgueSet_le`, `exists_dimH_le_isLebesguePoint`: $\Lambda^{s-rq,\beta}$-negligibility
  ($\beta > q + 1$) and Hausdorff dimension upper bound $s - rq$ for non-Lebesgue points of
  $u \in B^r_{q,\infty}(X, \mu; Y)$ into a complete metric space $Y$.
* `besovEnergy_le_mul_sobolevEnergy`, `MemFractionalSobolev.memBesov`,
  `exists_dimH_le_isLebesguePoint_of_memFractionalSobolev`: continuous embedding
  $W^{r,q}(X, \mu; Y) \subset B^r_{q,\infty}(X, \mu; Y)$ on Ahlfors $s$-regular spaces and the
  resulting Lebesgue-point Hausdorff dimension bound.
* `memBV_indicator_Icc_zero_one`, `nonLebesgueSet_indicator_Icc_zero_one`,
  `dimH_nonLebesgueSet_indicator_Icc_zero_one`, `memFractionalSobolev_tentFun`,
  `memBesov_tentFun`: concrete `(ℝ, volume)` non-vacuity and sharpness witnesses.

## Source correspondence

* `lem:taking almost subsequence` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1401-1411`)
* `lem:D equals Dseq` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1415-1458`)
* `lem:varphi-Hasdorff measure of D`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1462-1561`)
* `lem:sum of metrics` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1565-1587`)
* `thm:varphi-Hasdorff measure of D`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1592-1741`)
* `cor:Hasdorff dimension of D is at most s-rq,intro`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:391-395`)
* `inclusion of Sobolev to Besov`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:396-398, 1742-1761`)

## Formalization notes

Note that on bounded Ahlfors $s$-regular spaces of positive finite diameter $D$, the embedding
$W^{r,q}(X, \mu; Y) \subset B^r_{q,\infty}(X, \mu; Y)$ uses $B_{D/2}(x) \subseteq B_t(x)$ for
radii $t \ge D$, yielding the uniform constant $2^{rq+s} / c$ across all scales $t > 0$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Almost-Subsequence Convergence and Continuous-to-Sequential `limsup` Reduction -/

section ContinuousSequentialLimsup

/-- Convergence to zero is preserved under precomposition with any diverging sequence of natural
numbers (not necessarily monotone). -/
theorem tendsto_comp_atTop_nhds_zero {A : ℕ → ℝ} {l : ℕ → ℕ}
    (hA : Tendsto A atTop (𝓝 0)) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ A (l n)) atTop (𝓝 0) :=
  hA.comp hl

/-- `ℝ≥0∞`-valued variant of convergence to zero along an arbitrary diverging index sequence. -/
theorem tendsto_ennreal_comp_atTop_nhds_zero {A : ℕ → ℝ≥0∞} {l : ℕ → ℕ}
    (hA : Tendsto A atTop (𝓝 0)) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ A (l n)) atTop (𝓝 0) :=
  hA.comp hl

private lemma tendsto_nhds_zero_of_limsup_eq_zero_filter {α : Type*} {l : Filter α}
    {f : α → ℝ≥0∞} (h : limsup f l = 0) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ absurd ha (not_lt_of_ge zero_le), fun b hb ↦ ?_⟩
  rw [← h] at hb
  exact Filter.eventually_lt_of_limsup_lt hb

private lemma tendsto_nhds_zero_iff_limsup_eq_zero {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → ℝ≥0∞} :
    Tendsto f l (𝓝 0) ↔ limsup f l = 0 :=
  ⟨fun h ↦ h.limsup_eq, tendsto_nhds_zero_of_limsup_eq_zero_filter⟩

private lemma limsup_pos_iff_of_eventually_mul_le {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞}
    {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ⊤) (hb_top : b ≠ ⊤)
    (hfg : ∀ᶠ i in l, a * g i ≤ f i ∧ f i ≤ b * g i) :
    0 < limsup f l ↔ 0 < limsup g l := by
  have h1 : a * limsup g l ≤ limsup f l := by
    rw [← ENNReal.limsup_const_mul_of_ne_top ha_top]
    exact limsup_le_limsup (hfg.mono fun _ h ↦ h.1)
  have h2 : limsup f l ≤ b * limsup g l := by
    rw [← ENNReal.limsup_const_mul_of_ne_top hb_top]
    exact limsup_le_limsup (hfg.mono fun _ h ↦ h.2)
  refine ⟨fun hf ↦ ?_, fun hg ↦ (ENNReal.mul_pos ha0 hg.ne').trans_le h1⟩
  by_contra hg
  have hg0 : limsup g l = 0 := le_antisymm (not_lt.mp hg) zero_le
  rw [hg0, mul_zero] at h2
  exact hf.not_ge h2

private lemma limsup_nat_add (f : ℕ → ℝ≥0∞) (N : ℕ) :
    limsup (fun n ↦ f (n + N)) atTop = limsup f atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext a
  simp only [mem_ofPred_eq, eventually_atTop]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M + N, fun k hk ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (Nat.le_of_add_left_le hk)] using
      hM (k - N) (Nat.le_sub_of_add_le hk)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun k hk ↦ hM (k + N) (hk.trans (Nat.le_add_right k N))⟩

/-- Continuous-to-sequential equivalence for the positive `limsup` locus of a closed-ball monotone
set function weighted by `|log σ|^α / σ^ξ` (`ξ > 0`, `α ≥ 0`). -/
theorem limsup_log_rpow_div_pos_eq_seq {X : Type*} [PseudoMetricSpace X]
    {F : Set X → ℝ≥0∞}
    (hF : ∀ (x : X) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → F (closedBall x r₁) ≤ F (closedBall x r₂))
    {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 ≤ α) :
    {x : X | 0 < limsup (fun σ : ℝ ↦
      ENNReal.ofReal (|Real.log σ| ^ α / σ ^ ξ) * F (closedBall x σ)) (𝓝[>] 0)} =
    {x : X | 0 < limsup (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ α / (Real.exp (-(n : ℝ))) ^ ξ) *
        F (closedBall x (Real.exp (-(n : ℝ))))) atTop} := by
  ext x; simp only [mem_ofPred_eq]
  let f_cont : ℝ → ℝ≥0∞ := fun σ ↦
    ENNReal.ofReal (|Real.log σ| ^ α / σ ^ ξ) * F (closedBall x σ)
  let f_seq : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((n : ℝ) ^ α / (Real.exp (-(n : ℝ))) ^ ξ) *
      F (closedBall x (Real.exp (-(n : ℝ))))
  have h_eq_seq : ∀ n : ℕ, f_cont (Real.exp (-(n : ℝ))) = f_seq n := fun n ↦ by
    simp only [f_cont, f_seq, Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · intro hx; by_contra hx_seq
    have htend_seq : Tendsto f_seq atTop (𝓝 0) :=
      tendsto_nhds_zero_of_limsup_eq_zero_filter (le_antisymm (not_lt.mp hx_seq) zero_le)
    let l : ℝ → ℕ := fun σ ↦ ⌊-Real.log σ⌋₊
    have hl_tend : Tendsto l (𝓝[>] 0) atTop :=
      tendsto_nat_floor_atTop.comp
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    let C₀ : ℝ := 2 ^ α * Real.exp ξ
    have hbound : ∀ᶠ σ : ℝ in 𝓝[>] 0, f_cont σ ≤ ENNReal.ofReal C₀ * f_seq (l σ) := by
      filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-1))] with σ ⟨hσ_pos, hσ_le⟩
      have hlog_le : Real.log σ ≤ -1 :=
        (Real.log_le_log hσ_pos hσ_le).trans_eq (Real.log_exp (-1))
      have hl_ge : (1 : ℝ) ≤ (l σ : ℝ) := by
        exact_mod_cast Nat.le_floor (by exact_mod_cast (by linarith : 1 ≤ -Real.log σ))
      have hl_le : (l σ : ℝ) ≤ -Real.log σ := Nat.floor_le (by linarith)
      have hl_lt : -Real.log σ < (l σ : ℝ) + 1 := Nat.lt_floor_add_one (-Real.log σ)
      have hF_le : F (closedBall x σ) ≤ F (closedBall x (Real.exp (-(l σ : ℝ)))) :=
        hF x hσ_pos ((Real.exp_log hσ_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith)))
      have hpow_log : |Real.log σ| ^ α ≤ 2 ^ α * (l σ : ℝ) ^ α :=
        (Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_of_neg (by linarith)]; linarith) hα).trans_eq
          (Real.mul_rpow zero_le_two (by linarith))
      have hexp_lt : Real.exp (-1) * Real.exp (-(l σ : ℝ)) < σ := by
        rw [← Real.exp_add, show -1 + -(l σ : ℝ) = -((l σ : ℝ) + 1) by ring]
        exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hσ_pos)
      have hden_ge : Real.exp (-ξ) * (Real.exp (-(l σ : ℝ))) ^ ξ ≤ σ ^ ξ := by
        rw [show Real.exp (-ξ) = (Real.exp (-1)) ^ ξ by rw [← Real.exp_mul, neg_one_mul],
          ← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le]
        exact Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le hexp_lt.le hξ.le
      have hcoef_le : |Real.log σ| ^ α / σ ^ ξ ≤
          C₀ * ((l σ : ℝ) ^ α / (Real.exp (-(l σ : ℝ))) ^ ξ) := by
        have h1 : 0 < (Real.exp (-(l σ : ℝ))) ^ ξ := Real.rpow_pos_of_pos (Real.exp_pos _) ξ
        refine (div_le_div₀ (by positivity) hpow_log (by positivity) hden_ge).trans_eq ?_
        dsimp only [C₀]; rw [Real.exp_neg]; field_simp [h1.ne', (Real.exp_pos ξ).ne']
      calc f_cont σ ≤ ENNReal.ofReal (C₀ * ((l σ : ℝ) ^ α / (Real.exp (-(l σ : ℝ))) ^ ξ)) *
              F (closedBall x (Real.exp (-(l σ : ℝ)))) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef_le) hF_le
        _ = ENNReal.ofReal C₀ * f_seq (l σ) := by
            rw [ENNReal.ofReal_mul (by dsimp [C₀]; positivity), mul_assoc]
    have htend_rhs : Tendsto (fun σ ↦ ENNReal.ofReal C₀ * f_seq (l σ)) (𝓝[>] 0) (𝓝 0) := by
      have hcomp : Tendsto (fun σ ↦ f_seq (l σ)) (𝓝[>] 0) (𝓝 0) := htend_seq.comp hl_tend
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hcomp (Or.inr ENNReal.ofReal_ne_top)
    exact hx.ne' (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ zero_le) hbound).limsup_eq
  · intro hx
    have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun n ↦ Real.exp_pos _⟩
    refine hx.trans_le ?_
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine le_sInf fun a ha ↦ sInf_le ?_
    filter_upwards [hexp_tend.eventually ha] with n hn
    exact (h_eq_seq n).symm.trans_le hn

end ContinuousSequentialLimsup

/-! ### 2. Logarithmic Oscillation Set $D_\alpha$ and Negligibility -/

section WeightedOscillation

/-- The logarithmic oscillation set `D_α` of points where `|log ε|^α` times the double `q`-average
of `u` on `closedBall x ε` has strictly positive upper limit as `ε → 0⁺`. -/
noncomputable def weightedOscillationSet {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q α : ℝ) (u : X → Y) : Set X :=
  {x : X | 0 < limsup (fun ε : ℝ ↦
    ENNReal.ofReal (|Real.log ε| ^ α) *
      ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ) (𝓝[>] 0)}

/-- Definitional unfolding of `weightedOscillationSet`. -/
theorem weightedOscillationSet_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q α : ℝ) (u : X → Y) :
    weightedOscillationSet μ q α u =
      {x : X | 0 < limsup (fun ε : ℝ ↦
        ENNReal.ofReal (|Real.log ε| ^ α) *
          ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ)
        (𝓝[>] 0)} := by
  rfl

/-- Membership characterization for `weightedOscillationSet`. -/
@[simp, grind =]
theorem mem_weightedOscillationSet_iff {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] {μ : Measure X} {q α : ℝ} {u : X → Y} {x : X} :
    x ∈ weightedOscillationSet μ q α u ↔
      0 < limsup (fun ε : ℝ ↦
        ENNReal.ofReal (|Real.log ε| ^ α) *
          ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ)
        (𝓝[>] 0) := by
  rfl

private lemma double_setLAverage_eq_inv_sq_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB0 : μ B ≠ 0) (f : X → X → ℝ≥0∞) :
    (⨍⁻ z in B, ⨍⁻ y in B, f z y ∂μ ∂μ) =
      ((μ B)⁻¹ * (μ B)⁻¹) * ∫⁻ z in B, ∫⁻ y in B, f z y ∂μ ∂μ := by
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hB0), mul_assoc]

private lemma ahlfors_inv_ball_bounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {s : ℝ} (hs : 0 < s) (μ : Measure X) [IsAhlforsRegular s μ]
    (hdiam : 0 < ediam (univ : Set X)) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧
      ∀ (x : X) {r : ℝ}, 0 < r → r < R₀ →
        ENNReal.ofReal (C⁻¹) * (ENNReal.ofReal r ^ s)⁻¹ ≤ (μ (closedBall x r))⁻¹ ∧
          (μ (closedBall x r))⁻¹ ≤ ENNReal.ofReal (c⁻¹) * (ENNReal.ofReal r ^ s)⁻¹ := by
  obtain ⟨_, c, C, R₀, hc, hC, hR₀, hreg⟩ :=
    isLocalAhlforsRegularOn_iff.mp (IsAhlforsRegular.isLocalAhlforsRegularOn hs μ hdiam univ)
  refine ⟨c, C, R₀, hc, hC, hR₀, fun x {r} hr hrR ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := hreg x (mem_univ x) hr hrR (subset_univ _)
  rw [ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_pos hr] at hlow
  rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_pos hr] at hupp
  constructor
  · calc ENNReal.ofReal C⁻¹ * (ENNReal.ofReal r ^ s)⁻¹
        = (ENNReal.ofReal C * ENNReal.ofReal r ^ s)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hC, ENNReal.mul_inv
            (Or.inl (ENNReal.ofReal_pos.mpr hC).ne') (Or.inl ENNReal.ofReal_ne_top)]
      _ ≤ (μ (closedBall x r))⁻¹ := ENNReal.inv_le_inv.mpr hupp
  · calc (μ (closedBall x r))⁻¹
        ≤ (ENNReal.ofReal c * ENNReal.ofReal r ^ s)⁻¹ := ENNReal.inv_le_inv.mpr hlow
      _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal r ^ s)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
            (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_inv_of_pos hc]

private lemma edist_rpow_eq_zero_of_ediam_zero {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] (hdiam : ediam (univ : Set X) = 0) {q : ℝ} (hq : 0 < q)
    (u : X → Y) (z y : X) : (edist (u z) (u y)) ^ q = 0 := by
  have hzy : z = y := edist_eq_zero.mp
    (le_antisymm ((edist_le_ediam_of_mem (mem_univ z) (mem_univ y)).trans_eq hdiam) zero_le)
  rw [hzy, edist_self, ENNReal.zero_rpow_of_pos hq]

/-- Sequential characterization of `weightedOscillationSet` on any Ahlfors `s`-regular metric
measure space (`s > 0`, `q > 0`, `α ≥ 0`). -/
theorem weightedOscillationSet_eq_seq {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] {s q α : ℝ} (hs : 0 < s) (hq : 0 < q) (hα : 0 ≤ α)
    (μ : Measure X) [IsAhlforsRegular s μ] (u : X → Y) :
    weightedOscillationSet μ q α u =
      {x : X | 0 < limsup (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ α) *
          ⨍⁻ z in closedBall x (Real.exp (-(n : ℝ))),
            ⨍⁻ y in closedBall x (Real.exp (-(n : ℝ))),
              (edist (u z) (u y)) ^ q ∂μ ∂μ) atTop} := by
  rcases eq_zero_or_pos (ediam (univ : Set X)) with hdiam0 | hdiam_pos
  · ext x; simp [weightedOscillationSet_def, edist_rpow_eq_zero_of_ediam_zero hdiam0 hq u]
  · obtain ⟨c, C, R₀, hc, hC, hR₀, hinv⟩ := ahlfors_inv_ball_bounds hs μ hdiam_pos
    have hpos_balls := IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam_pos
    let F : Set X → ℝ≥0∞ := fun B ↦ ∫⁻ z in B, ∫⁻ y in B, (edist (u z) (u y)) ^ q ∂μ ∂μ
    have hF_mono : ∀ (x : X) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
        F (closedBall x r₁) ≤ F (closedBall x r₂) := fun x {r₁ r₂} _ hle ↦
      (lintegral_mono fun _ ↦ lintegral_mono_set (closedBall_subset_closedBall hle)).trans
        (lintegral_mono_set (closedBall_subset_closedBall hle))
    have hseq_F := limsup_log_rpow_div_pos_eq_seq hF_mono (by positivity : 0 < 2 * s) hα
    let a : ℝ≥0∞ := ENNReal.ofReal (C⁻¹ * C⁻¹)
    let b : ℝ≥0∞ := ENNReal.ofReal (c⁻¹ * c⁻¹)
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hpt_cmp : ∀ (x : X) {r : ℝ} (w : ℝ), 0 < r → r < R₀ → 0 ≤ w →
        a * (ENNReal.ofReal (w / r ^ (2 * s)) * F (closedBall x r)) ≤
          ENNReal.ofReal w *
            (⨍⁻ z in closedBall x r, ⨍⁻ y in closedBall x r, (edist (u z) (u y)) ^ q ∂μ ∂μ) ∧
        ENNReal.ofReal w *
            (⨍⁻ z in closedBall x r, ⨍⁻ y in closedBall x r, (edist (u z) (u y)) ^ q ∂μ ∂μ) ≤
          b * (ENNReal.ofReal (w / r ^ (2 * s)) * F (closedBall x r)) := by
      intro x r w hr hrR hw
      obtain ⟨hlow, hupp⟩ := hinv x hr hrR
      rw [double_setLAverage_eq_inv_sq_mul μ (hpos_balls.measure_closedBall_ne_zero x hr),
        div_eq_mul_inv, ENNReal.ofReal_mul hw,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr (2 * s))]
      have hr2s : (ENNReal.ofReal r ^ s)⁻¹ * (ENNReal.ofReal r ^ s)⁻¹ =
          (ENNReal.ofReal (r ^ (2 * s)))⁻¹ := by
        rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos hr s)).ne') (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le s), ← Real.rpow_add hr, ← two_mul]
      have hfactor : ∀ d : ℝ, 0 < d →
          ENNReal.ofReal (d⁻¹ * d⁻¹) *
            (ENNReal.ofReal w * (ENNReal.ofReal (r ^ (2 * s)))⁻¹ * F (closedBall x r)) =
          ENNReal.ofReal w * ((ENNReal.ofReal d⁻¹ * (ENNReal.ofReal r ^ s)⁻¹) *
            (ENNReal.ofReal d⁻¹ * (ENNReal.ofReal r ^ s)⁻¹) * F (closedBall x r)) :=
        fun d hd ↦ by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ← hr2s]; ring
      exact ⟨(hfactor C hC).trans_le
          (mul_le_mul_right (mul_le_mul_left (mul_le_mul' hlow hlow) _) _),
        (mul_le_mul_right (mul_le_mul_left (mul_le_mul' hupp hupp) _) _).trans_eq
          (hfactor c hc).symm⟩
    ext x; simp only [mem_weightedOscillationSet_iff, mem_ofPred_eq]
    have hcont : (0 < limsup (fun ε : ℝ ↦ ENNReal.ofReal (|Real.log ε| ^ α) *
          ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ)
          (𝓝[>] 0)) ↔
        (0 < limsup (fun ε : ℝ ↦
          ENNReal.ofReal (|Real.log ε| ^ α / ε ^ (2 * s)) * F (closedBall x ε)) (𝓝[>] 0)) :=
      limsup_pos_iff_of_eventually_mul_le (b := b) ha0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        (by filter_upwards [Ioo_mem_nhdsGT hR₀] with ε hε
            exact hpt_cmp x (|Real.log ε| ^ α) hε.1 hε.2 (Real.rpow_nonneg (abs_nonneg _) α))
    have hseq : (0 < limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ α) *
          ⨍⁻ z in closedBall x (Real.exp (-(n : ℝ))),
            ⨍⁻ y in closedBall x (Real.exp (-(n : ℝ))), (edist (u z) (u y)) ^ q ∂μ ∂μ) atTop) ↔
        (0 < limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ α / (Real.exp (-(n : ℝ))) ^ (2 * s)) *
          F (closedBall x (Real.exp (-(n : ℝ))))) atTop) :=
      limsup_pos_iff_of_eventually_mul_le (b := b) ha0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        (by filter_upwards [(Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
              tendsto_natCast_atTop_atTop)).eventually (Iio_mem_nhds hR₀)] with n hn
            exact hpt_cmp x ((n : ℝ) ^ α) (Real.exp_pos _) hn
              (Real.rpow_nonneg (Nat.cast_nonneg n) α))
    exact hcont.trans ((show (0 < limsup (fun ε : ℝ ↦
          ENNReal.ofReal (|Real.log ε| ^ α / ε ^ (2 * s)) * F (closedBall x ε)) (𝓝[>] 0)) ↔
        (0 < limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ α / (Real.exp (-(n : ℝ))) ^ (2 * s)) *
          F (closedBall x (Real.exp (-(n : ℝ))))) atTop) from
        by simpa only [mem_ofPred_eq] using Set.ext_iff.mp hseq_F x).trans hseq.symm)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Logarithmic Hausdorff negligibility of `weightedOscillationSet μ q α u`: for any Ahlfors
`s`-regular measure `μ` (`s > 0`), `u ∈ B^r_{q,∞}(X, μ; Y)` with `r * q ≤ s`, `0 ≤ α`, and
`1 + α < β`, `logHausdorffMeasure (s - r * q) β (weightedOscillationSet μ q α u) = 0`. -/
theorem logHausdorffMeasure_weightedOscillationSet_eq_zero {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q α β : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (hα : 0 ≤ α) (hβ : 1 + α < β)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    logHausdorffMeasure (s - r * q) β (weightedOscillationSet μ q α u) = 0 := by
  obtain ⟨_, hq, _, _, _, _, hu_energy⟩ := memBesov_iff.mp hu
  have hd : 0 ≤ s - r * q := sub_nonneg.mpr hrq
  have hβ_pos : 0 < β := by linarith
  rcases eq_zero_or_pos (ediam (univ : Set X)) with hdiam0 | hdiam_pos
  · rw [show weightedOscillationSet μ q α u = ∅ from by
      ext x; simp [weightedOscillationSet_def, edist_rpow_eq_zero_of_ediam_zero hdiam0 hq u],
      measure_empty]
  · let ζ : Set X → ℝ≥0∞ := fun A ↦ logGauge (s - r * q) β (ediam A)
    obtain ⟨I, lam, hζ, hζ'⟩ :=
      isCenterShiftComparable_logGauge_of_isAhlforsRegular hs hd hβ_pos μ hdiam_pos
    have hμ_loc := IsAhlforsRegular.isLocalAhlforsRegularOn hs μ hdiam_pos univ
    let k : ℕ → ℕ := fun n ↦ n + 4
    let ε : ℕ → ℝ := fun n ↦ 2 * Real.exp (-((k n : ℕ) : ℝ))
    let η : ℕ → ℝ := fun n ↦ ((k n : ℕ) : ℝ) ^ α
    have hk_ge : ∀ n : ℕ, (4 : ℝ) ≤ (k n : ℝ) := fun n ↦ by
      dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ Real.rpow_pos_of_pos (by linarith [hk_ge n]) α
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ Real.exp (-((k n : ℕ) : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)))
      simpa [ε] using ht.const_mul 2
    let W : X × X → ℝ≥0∞ := fun p ↦ (edist (u p.1) (u p.2)) ^ q
    let C₁ : ℝ := 2 ^ (s - r * q + β)
    have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos zero_lt_two _
    have hterm_le : ∀ n : ℕ, ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s univ W (ε n) ≤
        (ENNReal.ofReal C₁ * besovEnergy μ r q u) *
          ENNReal.ofReal (1 / ((k n : ℝ) ^ (β - α))) := fun n ↦ by
      have hkn_pos : (0 : ℝ) < (k n : ℝ) := by linarith [hk_ge n]
      have h2ε_pos : 0 < 2 * ε n := mul_pos zero_lt_two (hε_pos n)
      have hlog_4 : Real.log 4 < 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
        linarith [log_two_lt_one]
      have hlog_2ε : Real.log (2 * ε n) = Real.log 4 - (k n : ℝ) := by
        rw [show 2 * ε n = 4 * Real.exp (-((k n : ℝ))) by dsimp [ε]; ring,
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
      have hlog_neg : Real.log (2 * ε n) < 0 := by linarith [hk_ge n, hlog_4]
      have h2ε_lt_one : 2 * ε n < 1 := (Real.exp_log h2ε_pos).symm.trans_lt
        ((Real.exp_lt_exp.mpr hlog_neg).trans_eq Real.exp_zero)
      have hgauge_le : ∀ x : X, ζ (closedBall x (ε n)) ≤
          ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) * (ENNReal.ofReal (ε n)) ^ (s - r * q) := fun x ↦ by
        have habs_ge : (k n : ℝ) / 2 ≤ |Real.log (2 * ε n)| := by
          rw [abs_of_neg hlog_neg, hlog_2ε]; linarith [hk_ge n, hlog_4]
        calc ζ (closedBall x (ε n))
            ≤ logGauge (s - r * q) β (ENNReal.ofReal (2 * ε n)) :=
              logGauge_mono hd hβ_pos (Metric.ediam_closedBall_le x (ε n))
                (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h2ε_lt_one.le)
          _ = ENNReal.ofReal ((2 * ε n) ^ (s - r * q) / |Real.log (2 * ε n)| ^ β) :=
              logGauge_ofReal (s - r * q) β h2ε_pos h2ε_lt_one.ne
          _ ≤ ENNReal.ofReal ((2 * ε n) ^ (s - r * q) / ((k n : ℝ) / 2) ^ β) :=
              ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg h2ε_pos.le _)
                (by positivity) (Real.rpow_le_rpow (by positivity) habs_ge hβ_pos.le))
          _ = ENNReal.ofReal ((C₁ / (k n : ℝ) ^ β) * (ε n) ^ (s - r * q)) := by
              congr 1; rw [Real.mul_rpow zero_le_two (hε_pos n).le,
                Real.div_rpow hkn_pos.le zero_le_two,
                show C₁ = 2 ^ (s - r * q) * 2 ^ β from Real.rpow_add zero_lt_two (s - r * q) β]
              field_simp [(Real.rpow_pos_of_pos zero_lt_two β).ne',
                (Real.rpow_pos_of_pos hkn_pos β).ne']
          _ = ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) * (ENNReal.ofReal (ε n)) ^ (s - r * q) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (hε_pos n)]
      let a : ℝ≥0∞ := ENNReal.ofReal (ε n)
      have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (hε_pos n)).ne'
      have has_split : a ^ s = a ^ (s - r * q) * a ^ (r * q) := by
        conv_lhs => rw [show s = (s - r * q) + r * q by ring]
        exact ENNReal.rpow_add (s - r * q) (r * q) ha0 ENNReal.ofReal_ne_top
      have had0 : a ^ (s - r * q) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hε_pos n)) ENNReal.ofReal_ne_top).ne'
      have had_top : a ^ (s - r * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top
      have harq0 : a ^ (r * q) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hε_pos n)) ENNReal.ofReal_ne_top).ne'
      have hcoef_prod : ENNReal.ofReal (η n) * ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) =
          ENNReal.ofReal C₁ * ENNReal.ofReal (1 / (k n : ℝ) ^ (β - α)) := by
        rw [← ENNReal.ofReal_mul (hη_pos n).le, ← ENNReal.ofReal_mul hC₁_pos.le]
        congr 1; dsimp [η]
        rw [show (k n : ℝ) ^ β = (k n : ℝ) ^ α * (k n : ℝ) ^ (β - α) by
          rw [← Real.rpow_add hkn_pos]; congr 1; ring]
        field_simp [(Real.rpow_pos_of_pos hkn_pos α).ne',
          (Real.rpow_pos_of_pos hkn_pos (β - α)).ne']
      rw [besovScaleIntegral_def, Measure.restrict_univ]
      calc ENNReal.ofReal (η n) * ∫⁻ x, (ζ (closedBall x (ε n)) / a ^ s) *
              (⨍⁻ z in closedBall x (ε n), (univ : Set X).indicator (fun z' ↦ W (z', x)) z ∂μ) ∂μ
          ≤ ENNReal.ofReal (η n) * ∫⁻ x, ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) *
                (⨍⁻ z in closedBall x (ε n), (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ) ∂μ := by
            refine mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
            have hdiv_le : ζ (closedBall x (ε n)) / a ^ s ≤
                ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) * (a ^ (r * q))⁻¹ := by
              refine (ENNReal.div_le_div_right (hgauge_le x) (a ^ s)).trans_eq ?_
              rw [has_split, ENNReal.div_eq_inv_mul,
                ENNReal.mul_inv (Or.inl had0) (Or.inl had_top)]
              calc ((a ^ (s - r * q))⁻¹ * (a ^ (r * q))⁻¹) *
                    (ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) * a ^ (s - r * q))
                  = ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) *
                      ((a ^ (s - r * q))⁻¹ * a ^ (s - r * q)) * (a ^ (r * q))⁻¹ := by ring
                _ = _ := by rw [ENNReal.inv_mul_cancel had0 had_top, mul_one]
            have havg_eq : (a ^ (r * q))⁻¹ * (⨍⁻ z in closedBall x (ε n),
                  (univ : Set X).indicator (fun z' ↦ W (z', x)) z ∂μ) =
                ⨍⁻ z in closedBall x (ε n), (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ := by
              simp only [indicator_univ, setLAverage_eq, ENNReal.div_eq_inv_mul, W]
              rw [mul_left_comm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr harq0)]
              congr 1; exact lintegral_congr fun z ↦ by rw [edist_comm (u z) (u x)]
            calc (ζ (closedBall x (ε n)) / a ^ s) * (⨍⁻ z in closedBall x (ε n),
                  (univ : Set X).indicator (fun z' ↦ W (z', x)) z ∂μ)
                ≤ (ENNReal.ofReal (C₁ / (k n : ℝ) ^ β) * (a ^ (r * q))⁻¹) *
                    (⨍⁻ z in closedBall x (ε n),
                      (univ : Set X).indicator (fun z' ↦ W (z', x)) z ∂μ) := by gcongr
              _ = _ := by rw [mul_assoc, havg_eq]
        _ = (ENNReal.ofReal (η n) * ENNReal.ofReal (C₁ / (k n : ℝ) ^ β)) *
              ∫⁻ x, (⨍⁻ z in closedBall x (ε n),
                (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ) ∂μ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
        _ ≤ (ENNReal.ofReal C₁ * ENNReal.ofReal (1 / (k n : ℝ) ^ (β - α))) *
              besovEnergy μ r q u := by
            rw [hcoef_prod]; gcongr; exact lintegral_laverage_besov_le μ (hε_pos n) u
        _ = (ENNReal.ofReal C₁ * besovEnergy μ r q u) *
              ENNReal.ofReal (1 / (k n : ℝ) ^ (β - α)) := by ring
    have hsum_real : Summable (fun n : ℕ ↦ 1 / ((k n : ℕ) : ℝ) ^ (β - α)) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).comp_injective (add_left_injective 4)
    have hsum_enn : (∑' n : ℕ, ENNReal.ofReal (1 / ((k n : ℕ) : ℝ) ^ (β - α))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    have hsum_lt : (∑' n : ℕ, ENNReal.ofReal (η n) *
        besovScaleIntegral μ ζ s univ W (ε n)) < ⊤ := by
      calc (∑' n : ℕ, ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s univ W (ε n))
          ≤ ∑' n : ℕ, (ENNReal.ofReal C₁ * besovEnergy μ r q u) *
              ENNReal.ofReal (1 / ((k n : ℕ) : ℝ) ^ (β - α)) := tsum_le_tsum hterm_le
        _ = (ENNReal.ofReal C₁ * besovEnergy μ r q u) *
              ∑' n : ℕ, ENNReal.ofReal (1 / ((k n : ℕ) : ℝ) ^ (β - α)) := ENNReal.tsum_mul_left
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_energy) hsum_enn
    have hpart3 :=
      (besov_double_laverage_part3 isOpen_univ hμ_loc hε_pos hη_pos hε_tend hζ hζ' hsum_lt).1
    have hset_eq : {x ∈ (univ : Set X) | 0 < limsup (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop} =
        weightedOscillationSet μ q α u := by
      rw [weightedOscillationSet_eq_seq hs hq hα μ u]
      ext x; simp only [mem_univ, true_and, mem_ofPred_eq]
      rw [show (fun n : ℕ ↦ ENNReal.ofReal (η n) * ⨍⁻ y in closedBall x (ε n / 2),
            ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) = fun n : ℕ ↦
          ENNReal.ofReal (((n + 4 : ℕ) : ℝ) ^ α) *
            ⨍⁻ z in closedBall x (Real.exp (-((n + 4 : ℕ) : ℝ))),
              ⨍⁻ y in closedBall x (Real.exp (-((n + 4 : ℕ) : ℝ))),
                (edist (u z) (u y)) ^ q ∂μ ∂μ from funext fun n ↦ by
          simp only [η, k, show ε n / 2 = Real.exp (-((n + 4 : ℕ) : ℝ)) by dsimp [ε, k]; ring, W]
          congr 1; simp_rw [edist_comm (u _) (u _)],
        limsup_nat_add (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ α) *
          ⨍⁻ z in closedBall x (Real.exp (-(n : ℝ))),
            ⨍⁻ y in closedBall x (Real.exp (-(n : ℝ))), (edist (u z) (u y)) ^ q ∂μ ∂μ) 4]
    rw [logHausdorffMeasure_def, ← hset_eq]; exact hpart3

/-- Hausdorff dimension upper bound for `weightedOscillationSet μ q α u`: for `u ∈ B^r_{q,∞}` with
`r * q ≤ s` and `α ≥ 0`, `dimH (weightedOscillationSet μ q α u) ≤ ENNReal.ofReal (s - r * q)`. -/
theorem dimH_weightedOscillationSet_le {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q α : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (hα : 0 ≤ α)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    dimH (weightedOscillationSet μ q α u) ≤ ENNReal.ofReal (s - r * q) :=
  dimH_le_of_logHausdorffMeasure_eq_zero (sub_nonneg.mpr hrq)
    (logHausdorffMeasure_weightedOscillationSet_eq_zero hs hrq hα (by linarith : 1 + α < α + 2)
      μ hu)

end WeightedOscillation

/-! ### 3. Summable Consecutive Steps Imply Cauchy -/

section CauchyStepCriterion

/-- Any sequence in a pseudometric space whose consecutive step distances are summable is a Cauchy
sequence. -/
theorem cauchySeq_of_summable_dist {Y : Type*} [PseudoMetricSpace Y] {v : ℕ → Y}
    (hv : Summable (fun n ↦ dist (v n) (v (n + 1)))) : CauchySeq v :=
  cauchySeq_of_dist_le_of_summable (fun n ↦ dist (v n) (v (n + 1))) (fun _ ↦ le_rfl) hv

/-- `ℝ≥0∞`-valued Cauchy criterion: if `∑' n, edist (v n) (v (n + 1)) < ⊤`, then `v` is Cauchy. -/
theorem cauchySeq_of_tsum_edist_lt_top {Y : Type*} [PseudoMetricSpace Y] {v : ℕ → Y}
    (hv : (∑' n : ℕ, edist (v n) (v (n + 1))) < ⊤) : CauchySeq v :=
  cauchySeq_of_summable_dist (by simpa only [dist_edist] using ENNReal.summable_toReal hv.ne)

end CauchyStepCriterion

/-! ### 4. Lebesgue Points of Besov Functions -/

section BesovLebesguePoints

/-- The exceptional set `𝒩` of non-Lebesgue points of `u : X → Y`, characterized by a strictly
positive upper limit of single ball `q`-averages against every candidate value `y : Y`. -/
noncomputable def nonLebesgueSet {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) : Set X :=
  {x : X | ∀ y : Y, 0 < limsup (fun ε : ℝ ↦
    ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0)}

/-- Definitional unfolding of `nonLebesgueSet`. -/
theorem nonLebesgueSet_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) :
    nonLebesgueSet μ q u =
      {x : X | ∀ y : Y, 0 < limsup (fun ε : ℝ ↦
        ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0)} := by
  rfl

/-- Membership characterization for `nonLebesgueSet`. -/
@[simp, grind =]
theorem mem_nonLebesgueSet_iff {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    x ∈ nonLebesgueSet μ q u ↔
      ∀ y : Y, 0 < limsup (fun ε : ℝ ↦
        ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0) := by
  rfl

/-- Exact identification of `nonLebesgueSet μ q u` with `{x : X | ¬ IsLebesguePoint μ q u x}`. -/
theorem nonLebesgueSet_eq_compl_isLebesguePoint {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [PseudoMetricSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) :
    nonLebesgueSet μ q u = {x : X | ¬ IsLebesguePoint μ q u x} := by
  ext x
  simp only [mem_nonLebesgueSet_iff, mem_ofPred_eq, isLebesguePoint_iff, isLebesguePointAt_iff,
    not_exists, tendsto_nhds_zero_iff_limsup_eq_zero, pos_iff_ne_zero]

private lemma add_three_rpow_le (a b c : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a + b + c) ^ p ≤ (3 : ℝ≥0∞) ^ p * (a ^ p + b ^ p + c ^ p) := by
  let m : ℝ≥0∞ := max a (max b c)
  have hm : a + b + c ≤ 3 * m :=
    (add_le_add (add_le_add (le_max_left _ _) ((le_max_left b c).trans (le_max_right a _)))
      ((le_max_right b c).trans (le_max_right a _))).trans_eq (by ring)
  calc (a + b + c) ^ p ≤ (3 * m) ^ p := ENNReal.rpow_le_rpow hm hp
    _ = (3 : ℝ≥0∞) ^ p * m ^ p := ENNReal.mul_rpow_of_nonneg 3 m hp
    _ ≤ (3 : ℝ≥0∞) ^ p * (a ^ p + b ^ p + c ^ p) := by
      gcongr; dsimp [m]
      rcases le_total a (max b c) with h1 | h1
      · rw [max_eq_right h1]; rcases le_total b c with h2 | h2
        · rw [max_eq_right h2]; exact le_add_left le_rfl
        · rw [max_eq_left h2]; exact (le_add_left le_rfl).trans le_self_add
      · rw [max_eq_left h1]; exact le_self_add.trans le_self_add

private lemma setLAverage_add_const_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    ⨍⁻ z in s, (f z + c) ∂μ ≤ (⨍⁻ z in s, f z ∂μ) + c := by
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hinv : (μ s)⁻¹ * μ s ≤ 1 := by
    by_cases h0 : μ s = 0
    · simp [h0]
    · by_cases htop : μ s = ⊤
      · simp [htop]
      · rw [ENNReal.inv_mul_cancel h0 htop]
  calc (μ s)⁻¹ * ((∫⁻ z in s, f z ∂μ) + c * μ s)
      = (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + ((μ s)⁻¹ * μ s) * c := by ring
    _ ≤ (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + 1 * c := by gcongr
    _ = (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + c := by rw [one_mul]

/-- Inclusion `nonLebesgueSet μ q u ⊆ weightedOscillationSet μ q α u` whenever `Y` is a complete
Borel metric space, `μ` is Ahlfors `s`-regular (`s > 0`), `u` is `μ`-measurable, and `0 < q < α`.
Every point outside `D_α` admits a `q`-Lebesgue value in `Y` obtained as the limit of a Cauchy
sequence of approximate `L^q` ball-center minimizers. -/
theorem nonLebesgueSet_subset_weightedOscillationSet {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s q α : ℝ} (hs : 0 < s) (hq : 0 < q) (hα : q < α)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : AEMeasurable u μ) :
    nonLebesgueSet μ q u ⊆ weightedOscillationSet μ q α u := by
  intro x hx_N
  by_contra hx_D
  rcases eq_zero_or_pos (ediam (univ : Set X)) with hdiam0 | hdiam_pos
  · have h0 := hx_N (u x); simp [edist_rpow_eq_zero_of_ediam_zero hdiam0 hq u] at h0
  · have hα_pos : 0 < α := hq.trans hα
    have hinv_q_pos : 0 < 1 / q := one_div_pos.mpr hq
    have hpos_balls := IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam_pos
    obtain ⟨_, c, C, R₀, hc, hC, hR₀, hreg⟩ := isLocalAhlforsRegularOn_iff.mp
      (IsAhlforsRegular.isLocalAhlforsRegularOn hs μ hdiam_pos univ)
    obtain ⟨c₁, C₁, R₁, hc₁, hC₁, hR₁, hinv₂⟩ := ahlfors_inv_ball_bounds hs μ hdiam_pos
    let ε : ℕ → ℝ := fun n ↦ Real.exp (-(n : ℝ))
    have hε_pos : ∀ n, 0 < ε n := fun _ ↦ Real.exp_pos _
    have hε_tend : Tendsto ε atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    let I_seq : ℕ → ℝ≥0∞ := fun n ↦
      ⨍⁻ z in closedBall x (ε n), ⨍⁻ w in closedBall x (ε n), (edist (u z) (u w)) ^ q ∂μ ∂μ
    have hI_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ α) * I_seq n) atTop (𝓝 0) := by
      rw [weightedOscillationSet_eq_seq hs hq hα_pos.le μ u, mem_ofPred_eq] at hx_D
      exact tendsto_nhds_zero_of_limsup_eq_zero_filter (le_antisymm (not_lt.mp hx_D) zero_le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
      ((hε_tend.eventually (Iio_mem_nhds (lt_min hR₀ hR₁))).and
        (hI_tend.eventually (Iio_mem_nhds zero_lt_one))))
    let B : ℕ → Set X := fun k ↦ closedBall x (ε (k + N))
    have hB_pos : ∀ k : ℕ, 0 < μ (B k) := fun k ↦ hpos_balls.measure_closedBall_pos x (hε_pos _)
    have hB_top : ∀ k : ℕ, μ (B k) < ⊤ := fun k ↦
      hpos_balls.measure_closedBall_lt_top x (hε_pos _)
    have hI_rpow_le : ∀ k : ℕ,
        (I_seq (k + N)) ^ (1 / q) ≤ ENNReal.ofReal (1 / ((k + N : ℕ) : ℝ) ^ (α / q)) := fun k ↦ by
      obtain ⟨hk1, _, hk_lt⟩ := hN (k + N) (Nat.le_add_left N k)
      have hk_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk1).bot_lt
      have hkα_pos : 0 < ((k + N : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hk_pos α
      have hcoef0 : ENNReal.ofReal (((k + N : ℕ) : ℝ) ^ α) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hkα_pos).ne'
      have hle_inv : I_seq (k + N) ≤ ENNReal.ofReal (1 / ((k + N : ℕ) : ℝ) ^ α) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hkα_pos,
          ← ENNReal.mul_le_mul_iff_right hcoef0 ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel hcoef0 ENNReal.ofReal_ne_top]
        exact hk_lt.le
      calc (I_seq (k + N)) ^ (1 / q)
          ≤ (ENNReal.ofReal (1 / ((k + N : ℕ) : ℝ) ^ α)) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hle_inv hinv_q_pos.le
        _ = ENNReal.ofReal ((1 / ((k + N : ℕ) : ℝ) ^ α) ^ (1 / q)) :=
            ENNReal.ofReal_rpow_of_pos (by positivity)
        _ = ENNReal.ofReal (1 / ((k + N : ℕ) : ℝ) ^ (α / q)) := by
            congr 1; rw [one_div, Real.inv_rpow hkα_pos.le, ← Real.rpow_mul hk_pos.le,
              ← div_eq_mul_one_div, ← one_div]
    have hsum_I : (∑' k : ℕ, (I_seq (k + N)) ^ (1 / q)) < ⊤ := by
      have hsum_real : Summable (fun k : ℕ ↦ 1 / ((k + N : ℕ) : ℝ) ^ (α / q)) :=
        (Real.summable_one_div_nat_rpow.mpr ((one_lt_div hq).mpr hα)).comp_injective
          (add_left_injective N)
      refine (tsum_le_tsum hI_rpow_le).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    let m : ℕ → ℝ≥0∞ := fun k ↦ ⨅ v : Y, ⨍⁻ z in B k, (edist (u z) v) ^ q ∂μ
    have hm_le_I : ∀ k : ℕ, m k ≤ I_seq (k + N) := fun k ↦ by
      rw [← show (⨍⁻ _ in B k, m k ∂μ) = m k from by
        rw [setLAverage_eq, setLIntegral_const,
          ENNReal.mul_div_cancel_right (hB_pos k).ne' (hB_top k).ne]]
      refine (setLAverage_mono_ae _ (.of_forall fun w ↦ iInf_le _ (u w))).trans_eq ?_
      dsimp only [B, I_seq]; simp_rw [edist_comm (u _) (u _)]
    have hex_v : ∀ k : ℕ, ∃ v : Y,
        (⨍⁻ z in B k, (edist (u z) v) ^ q ∂μ) ^ (1 / q) ≤ (m k) ^ (1 / q) + (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro k
      have hm_rpow_top : (m k) ^ (1 / q) < ⊤ :=
        (ENNReal.rpow_le_rpow (hm_le_I k) hinv_q_pos.le).trans_lt
          ((le_tsum (fun j : ℕ ↦ (I_seq (j + N)) ^ (1 / q)) k).trans_lt hsum_I)
      have hlt_q : m k < ((m k) ^ (1 / q) + (2 : ℝ≥0∞)⁻¹ ^ k) ^ q :=
        (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] :
          m k = ((m k) ^ (1 / q)) ^ q).trans_lt (ENNReal.rpow_lt_rpow
          (ENNReal.lt_add_right hm_rpow_top.ne
            (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) k).ne') hq)
      obtain ⟨v, hv⟩ := iInf_lt_iff.mp hlt_q
      exact ⟨v, (ENNReal.rpow_le_rpow hv.le hinv_q_pos.le).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one])⟩
    choose v hv using hex_v
    let J : ℕ → ℝ≥0∞ := fun k ↦ ⨍⁻ z in B k, (edist (u z) (v k)) ^ q ∂μ
    have hsum_J : (∑' k : ℕ, (J k) ^ (1 / q)) < ⊤ := by
      calc (∑' k : ℕ, (J k) ^ (1 / q))
          ≤ ∑' k : ℕ, ((I_seq (k + N)) ^ (1 / q) + (2 : ℝ≥0∞)⁻¹ ^ k) := tsum_le_tsum fun k ↦
              (hv k).trans (add_le_add (ENNReal.rpow_le_rpow (hm_le_I k) hinv_q_pos.le) le_rfl)
        _ = (∑' k : ℕ, (I_seq (k + N)) ^ (1 / q)) + ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := tsum_add
        _ < ⊤ := by
          rw [ENNReal.tsum_geometric_two]; exact ENNReal.add_lt_top.mpr ⟨hsum_I, by norm_num⟩
    let D_reg : ℝ≥0∞ := ENNReal.ofReal ((C / c) * Real.exp s)
    have hstep_q : ∀ k : ℕ, (edist (v k) (v (k + 1))) ^ q ≤
        (3 : ℝ≥0∞) ^ q * (J k + D_reg * I_seq (k + N) + J (k + 1)) := fun k ↦ by
      have hpt : ∀ z w : X, (edist (v k) (v (k + 1))) ^ q ≤ (3 : ℝ≥0∞) ^ q *
          ((edist (u z) (v k)) ^ q + (edist (u z) (u w)) ^ q +
            (edist (u w) (v (k + 1))) ^ q) := fun z w ↦
        (ENNReal.rpow_le_rpow ((by rw [edist_comm (u z) (v k)]; exact
          (edist_triangle _ (u w) _).trans (add_le_add (edist_triangle _ (u z) _) le_rfl)))
          hq.le).trans (add_three_rpow_le _ _ _ hq.le)
      have h3q_top : (3 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)
      have hmeas_zk : AEMeasurable (fun z ↦ (edist (u z) (v k)) ^ q) (μ.restrict (B k)) :=
        (((continuous_id.edist continuous_const).measurable.comp_aemeasurable hu).pow_const
          q).restrict
      have hmeas_wk : AEMeasurable (fun w ↦ (edist (u w) (v (k + 1))) ^ q)
          (μ.restrict (B (k + 1))) :=
        (((continuous_id.edist continuous_const).measurable.comp_aemeasurable hu).pow_const
          q).restrict
      have hinner : ∀ w : X, (edist (v k) (v (k + 1))) ^ q ≤ (3 : ℝ≥0∞) ^ q *
          (J k + (⨍⁻ z in B k, (edist (u z) (u w)) ^ q ∂μ) +
            (edist (u w) (v (k + 1))) ^ q) := fun w ↦ by
        rw [← show (⨍⁻ _ in B k, (edist (v k) (v (k + 1))) ^ q ∂μ) =
            (edist (v k) (v (k + 1))) ^ q from by
          rw [setLAverage_eq, setLIntegral_const,
            ENNReal.mul_div_cancel_right (hB_pos k).ne' (hB_top k).ne]]
        refine (setLAverage_mono_ae _ (.of_forall fun z ↦ hpt z w)).trans ?_
        simp only [setLAverage_eq, ENNReal.div_eq_inv_mul, J]
        rw [lintegral_const_mul' _ _ h3q_top, mul_left_comm]; gcongr
        rw [lintegral_add_right _ measurable_const, lintegral_add_left' hmeas_zk,
          setLIntegral_const, mul_add, mul_add, mul_comm _ (μ (B k)), ← mul_assoc,
          ENNReal.inv_mul_cancel (hB_pos k).ne' (hB_top k).ne, one_mul]
      have houter : (edist (v k) (v (k + 1))) ^ q ≤ (3 : ℝ≥0∞) ^ q *
          (J k + (⨍⁻ w in B (k + 1), ⨍⁻ z in B k, (edist (u z) (u w)) ^ q ∂μ ∂μ) +
            J (k + 1)) := by
        rw [← show (⨍⁻ _ in B (k + 1), (edist (v k) (v (k + 1))) ^ q ∂μ) =
            (edist (v k) (v (k + 1))) ^ q from by
          rw [setLAverage_eq, setLIntegral_const,
            ENNReal.mul_div_cancel_right (hB_pos (k + 1)).ne' (hB_top (k + 1)).ne]]
        refine (setLAverage_mono_ae _ (.of_forall hinner)).trans ?_
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul, lintegral_const_mul' _ _ h3q_top,
          mul_left_comm]
        gcongr
        rw [lintegral_add_right' _ hmeas_wk, lintegral_add_left measurable_const,
          setLIntegral_const, mul_add, mul_add, mul_comm _ (μ (B (k + 1))), ← mul_assoc,
          ENNReal.inv_mul_cancel (hB_pos (k + 1)).ne' (hB_top (k + 1)).ne, one_mul]
        simp only [setLAverage_eq, ENNReal.div_eq_inv_mul, J]; rfl
      refine houter.trans ?_; gcongr
      have hsub_B : B (k + 1) ⊆ B k :=
        closedBall_subset_closedBall (Real.exp_le_exp.mpr (by push_cast; linarith))
      have hμ_k := (hreg x (mem_univ x) (hε_pos _)
        (((hN (k + N) (Nat.le_add_left N k)).2.1).trans_le (min_le_left _ _)) (subset_univ _)).2
      have hμ_k1 := (hreg x (mem_univ x) (hε_pos _)
        (((hN (k + 1 + N) (Nat.le_add_left N (k + 1))).2.1).trans_le (min_le_left _ _))
        (subset_univ _)).1
      have hratio_B : (μ (B (k + 1)))⁻¹ ≤ D_reg * (μ (B k))⁻¹ := by
        rw [← ENNReal.mul_le_mul_iff_left (hB_pos (k + 1)).ne' (hB_top (k + 1)).ne,
          ENNReal.inv_mul_cancel (hB_pos (k + 1)).ne' (hB_top (k + 1)).ne,
          ← ENNReal.mul_le_mul_iff_left (hB_pos k).ne' (hB_top k).ne, one_mul]
        have heq_real :
            C * (ε (k + N)) ^ s = ((C / c) * Real.exp s) * (c * (ε (k + 1 + N)) ^ s) := by
          dsimp [ε]; rw [← Real.exp_mul, ← Real.exp_mul, ← show Real.exp s *
            Real.exp (-((k + 1 + N : ℕ) : ℝ) * s) = Real.exp (-((k + N : ℕ) : ℝ) * s) from by
              rw [← Real.exp_add]; congr 1; push_cast; ring]
          field_simp [hc.ne']
        calc μ (B k) ≤ ENNReal.ofReal (C * (ε (k + N)) ^ s) := hμ_k
          _ = D_reg * ENNReal.ofReal (c * (ε (k + 1 + N)) ^ s) := by
              rw [heq_real, ENNReal.ofReal_mul (by positivity)]
          _ ≤ D_reg * μ (B (k + 1)) := mul_le_mul_right hμ_k1 D_reg
          _ = (D_reg * μ (B (k + 1))) * ((μ (B k))⁻¹ * μ (B k)) := by
              rw [ENNReal.inv_mul_cancel (hB_pos k).ne' (hB_top k).ne, mul_one]
          _ = D_reg * (μ (B k))⁻¹ * μ (B (k + 1)) * μ (B k) := by ring
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
      calc (μ (B (k + 1)))⁻¹ * ∫⁻ w in B (k + 1), (⨍⁻ z in B k, (edist (u z) (u w)) ^ q ∂μ) ∂μ
          ≤ (D_reg * (μ (B k))⁻¹) *
              ∫⁻ w in B k, (⨍⁻ z in B k, (edist (u z) (u w)) ^ q ∂μ) ∂μ :=
            mul_le_mul' hratio_B (lintegral_mono_set hsub_B)
        _ = D_reg * I_seq (k + N) := by
            dsimp only [I_seq, B]; rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_assoc]
            simp_rw [edist_comm (u _) (u _)]
    let K₀ : ℝ≥0∞ := 3 * (3 : ℝ≥0∞) ^ (1 / q)
    have hK₀_top : K₀ ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hinv_q_pos.le (by norm_num))
    have hstep_le : ∀ k : ℕ, edist (v k) (v (k + 1)) ≤ K₀ * ((J k) ^ (1 / q) +
        D_reg ^ (1 / q) * (I_seq (k + N)) ^ (1 / q) + (J (k + 1)) ^ (1 / q)) := fun k ↦ by
      calc edist (v k) (v (k + 1)) = ((edist (v k) (v (k + 1))) ^ q) ^ (1 / q) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        _ ≤ ((3 : ℝ≥0∞) ^ q * (J k + D_reg * I_seq (k + N) + J (k + 1))) ^ (1 / q) :=
            ENNReal.rpow_le_rpow (hstep_q k) hinv_q_pos.le
        _ = 3 * (J k + D_reg * I_seq (k + N) + J (k + 1)) ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_q_pos.le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        _ ≤ 3 * ((3 : ℝ≥0∞) ^ (1 / q) * ((J k) ^ (1 / q) + (D_reg * I_seq (k + N)) ^ (1 / q) +
              (J (k + 1)) ^ (1 / q))) :=
            mul_le_mul_right (add_three_rpow_le _ _ _ hinv_q_pos.le) 3
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_q_pos.le, ← mul_assoc]
    have hJ_real_sum := ENNReal.summable_toReal hsum_J.ne
    have hsum_J1 : (∑' k : ℕ, (J (k + 1)) ^ (1 / q)) < ⊤ := by
      rw [show (fun k : ℕ ↦ (J (k + 1)) ^ (1 / q)) = fun k ↦
        ENNReal.ofReal (((J (k + 1)) ^ (1 / q)).toReal) from funext fun k ↦
        (ENNReal.ofReal_toReal
          (((le_tsum (fun j : ℕ ↦ (J j) ^ (1 / q)) (k + 1)).trans_lt hsum_J).ne)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
        (hJ_real_sum.comp_injective (add_left_injective 1))]
      exact ENNReal.ofReal_lt_top
    have hsum_v : (∑' k : ℕ, edist (v k) (v (k + 1))) < ⊤ := by
      have hD_top : D_reg ^ (1 / q) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg hinv_q_pos.le ENNReal.ofReal_ne_top
      calc (∑' k : ℕ, edist (v k) (v (k + 1)))
          ≤ ∑' k : ℕ, K₀ * ((J k) ^ (1 / q) + D_reg ^ (1 / q) * (I_seq (k + N)) ^ (1 / q) +
              (J (k + 1)) ^ (1 / q)) := tsum_le_tsum hstep_le
        _ = K₀ * ((∑' k : ℕ, (J k) ^ (1 / q)) + D_reg ^ (1 / q) *
              (∑' k : ℕ, (I_seq (k + N)) ^ (1 / q)) + (∑' k : ℕ, (J (k + 1)) ^ (1 / q))) := by
            rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left]
        _ < ⊤ := ENNReal.mul_lt_top hK₀_top.lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
            ⟨hsum_J, ENNReal.mul_lt_top hD_top hsum_I⟩, hsum_J1⟩)
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_tsum_edist_lt_top hsum_v)
    have htend_J : Tendsto J atTop (𝓝 0) := by
      have ht0 : Tendsto (fun k : ℕ ↦ (J k) ^ (1 / q)) atTop (𝓝 0) := by
        rw [show (fun k : ℕ ↦ (J k) ^ (1 / q)) = fun k ↦
          ENNReal.ofReal (((J k) ^ (1 / q)).toReal) from funext fun k ↦ (ENNReal.ofReal_toReal
            (((le_tsum (fun j : ℕ ↦ (J j) ^ (1 / q)) k).trans_lt hsum_J).ne)).symm,
          ← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal hJ_real_sum.tendsto_atTop_zero
      rw [show J = fun k : ℕ ↦ ((J k) ^ (1 / q)) ^ q from funext fun k ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one],
        ← ENNReal.zero_rpow_of_pos hq]
      exact (ENNReal.continuous_rpow_const.tendsto 0).comp ht0
    have htend_vy : Tendsto (fun k : ℕ ↦ (edist (v k) y₀) ^ q) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ (edist (v k) y₀) ^ q) = fun k ↦ ENNReal.ofReal ((dist (v k) y₀) ^ q)
        from funext fun k ↦ by rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le],
        ← ENNReal.ofReal_zero, ← Real.zero_rpow hq.ne']
      exact ENNReal.tendsto_ofReal ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp
        (tendsto_iff_dist_tendsto_zero.mp hy₀))
    have htend_y₀_shift : Tendsto (fun k : ℕ ↦
        ⨍⁻ z in closedBall x (ε (k + N)), (edist (u z) y₀) ^ q ∂μ) atTop (𝓝 0) := by
      have h2q_top : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)
      have hle : ∀ k : ℕ, (⨍⁻ z in B k, (edist (u z) y₀) ^ q ∂μ) ≤
          (2 : ℝ≥0∞) ^ q * (J k + (edist (v k) y₀) ^ q) := fun k ↦ by
        have hpt : ∀ z : X, (edist (u z) y₀) ^ q ≤
            (2 : ℝ≥0∞) ^ q * ((edist (u z) (v k)) ^ q + (edist (v k) y₀) ^ q) := fun z ↦ by
          calc (edist (u z) y₀) ^ q
              ≤ (2 * max (edist (u z) (v k)) (edist (v k) y₀)) ^ q := ENNReal.rpow_le_rpow
                ((edist_triangle _ (v k) _).trans ((add_le_add (le_max_left _ _)
                  (le_max_right _ _)).trans_eq (two_mul _).symm)) hq.le
            _ = (2 : ℝ≥0∞) ^ q * (max (edist (u z) (v k)) (edist (v k) y₀)) ^ q :=
                ENNReal.mul_rpow_of_nonneg _ _ hq.le
            _ ≤ (2 : ℝ≥0∞) ^ q * ((edist (u z) (v k)) ^ q + (edist (v k) y₀) ^ q) := by
                gcongr; rcases le_total (edist (u z) (v k)) (edist (v k) y₀) with hle' | hle'
                · rw [max_eq_right hle']; exact le_add_self
                · rw [max_eq_left hle']; exact le_self_add
        refine (setLAverage_mono_ae _ (.of_forall hpt)).trans ?_
        rw [show (⨍⁻ z in B k, (2 : ℝ≥0∞) ^ q * ((edist (u z) (v k)) ^ q +
              (edist (v k) y₀) ^ q) ∂μ) = (2 : ℝ≥0∞) ^ q *
            ⨍⁻ z in B k, ((edist (u z) (v k)) ^ q + (edist (v k) y₀) ^ q) ∂μ from by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul, lintegral_const_mul' _ _ h2q_top,
            mul_left_comm, setLAverage_eq, ENNReal.div_eq_inv_mul]]
        exact mul_le_mul_right (setLAverage_add_const_le μ (B k) _ _) _
      have hrhs : Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ q * (J k + (edist (v k) y₀) ^ q))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ENNReal.Tendsto.const_mul (htend_J.add htend_vy) (Or.inr h2q_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
    have hls_seq0 : limsup (fun n : ℕ ↦
        ⨍⁻ z in closedBall x (ε n), (edist (u z) y₀) ^ q ∂μ) atTop = 0 := by
      rw [← limsup_nat_add (fun n : ℕ ↦ ⨍⁻ z in closedBall x (ε n), (edist (u z) y₀) ^ q ∂μ) N]
      exact htend_y₀_shift.limsup_eq
    let H : Set X → ℝ≥0∞ := fun S ↦ ∫⁻ z in S, (edist (u z) y₀) ^ q ∂μ
    have hseq_H := Set.ext_iff.mp (limsup_log_rpow_div_pos_eq_seq
      (fun (p : X) {r₁ r₂ : ℝ} _ hle ↦ lintegral_mono_set (closedBall_subset_closedBall hle))
      hs le_rfl (F := H)) x
    let a₁ : ℝ≥0∞ := ENNReal.ofReal c₁⁻¹
    let a₀ : ℝ≥0∞ := ENNReal.ofReal C₁⁻¹
    have ha₀_ne0 : a₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hcmp_H : ∀ {r : ℝ}, 0 < r → r < R₁ →
        a₀ * (ENNReal.ofReal (1 / r ^ s) * H (closedBall x r)) ≤
          (⨍⁻ z in closedBall x r, (edist (u z) y₀) ^ q ∂μ) ∧
        (⨍⁻ z in closedBall x r, (edist (u z) y₀) ^ q ∂μ) ≤
          a₁ * (ENNReal.ofReal (1 / r ^ s) * H (closedBall x r)) := fun {r} hr hrR₁ ↦ by
      obtain ⟨hlow, hupp⟩ := hinv₂ x hr hrR₁
      have hrs_eq : ENNReal.ofReal (1 / r ^ s) = (ENNReal.ofReal r ^ s)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr s),
          ENNReal.ofReal_rpow_of_pos hr]
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul, H, hrs_eq]
      exact ⟨(mul_assoc _ _ _).symm.trans_le (mul_le_mul_left hlow _),
        (mul_le_mul_left hupp _).trans_eq (mul_assoc _ _ _)⟩
    have hcont_H : (0 < limsup (fun r : ℝ ↦
          ⨍⁻ z in closedBall x r, (edist (u z) y₀) ^ q ∂μ) (𝓝[>] 0)) ↔
        (0 < limsup (fun r : ℝ ↦
          ENNReal.ofReal (|Real.log r| ^ (0 : ℝ) / r ^ s) * H (closedBall x r)) (𝓝[>] 0)) :=
      limsup_pos_iff_of_eventually_mul_le (b := a₁) ha₀_ne0 ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top (by
          filter_upwards [Ioo_mem_nhdsGT hR₁] with r hr
          simpa only [Real.rpow_zero] using hcmp_H hr.1 hr.2)
    have hseq_H' : (0 < limsup (fun n : ℕ ↦
          ⨍⁻ z in closedBall x (ε n), (edist (u z) y₀) ^ q ∂μ) atTop) ↔
        (0 < limsup (fun n : ℕ ↦
          ENNReal.ofReal ((n : ℝ) ^ (0 : ℝ) / (ε n) ^ s) * H (closedBall x (ε n))) atTop) :=
      limsup_pos_iff_of_eventually_mul_le (b := a₁) ha₀_ne0 ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top (by
          filter_upwards [hε_tend.eventually (Iio_mem_nhds hR₁)] with n hn
          simpa only [Real.rpow_zero] using hcmp_H (hε_pos n) hn)
    exact (hseq_H'.mpr (mem_ofPred_eq.mp (hseq_H.mp (mem_ofPred_eq.mpr
      (hcont_H.mp (hx_N y₀)))))).ne' hls_seq0

/-- Logarithmic Hausdorff negligibility of `nonLebesgueSet μ q u`: for an Ahlfors `s`-regular
measure `μ` (`s > 0`), a complete Borel metric space `Y`, `u ∈ B^r_{q,∞}(X, μ; Y)` with
`r * q ≤ s`, and `q + 1 < β`, `logHausdorffMeasure (s - r * q) β (nonLebesgueSet μ q u) = 0`. -/
theorem logHausdorffMeasure_nonLebesgueSet_eq_zero {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {s r q β : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (hβ : q + 1 < β)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    logHausdorffMeasure (s - r * q) β (nonLebesgueSet μ q u) = 0 := by
  obtain ⟨_, hq, _, _, hu_meas, _, _⟩ := memBesov_iff.mp hu
  let α : ℝ := (q + (β - 1)) / 2
  have hqα : q < α := by dsimp [α]; linarith
  have hα0 : 0 ≤ α := (hq.trans hqα).le
  have h1αβ : 1 + α < β := by dsimp [α]; linarith
  exact measure_mono_null
    (nonLebesgueSet_subset_weightedOscillationSet hs hq hqα μ hu_meas)
    (logHausdorffMeasure_weightedOscillationSet_eq_zero hs hrq hα0 h1αβ μ hu)

/-- Almost every point with respect to `logHausdorffMeasure (s - r * q) β` (`q + 1 < β`) is a
`q`-Lebesgue point of `u ∈ B^r_{q,∞}(X, μ; Y)`. -/
theorem ae_logHausdorffMeasure_isLebesguePoint {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s r q β : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (hβ : q + 1 < β)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    ∀ᵐ x ∂(logHausdorffMeasure (s - r * q) β), IsLebesguePoint μ q u x := by
  rw [ae_iff, ← nonLebesgueSet_eq_compl_isLebesguePoint]
  exact logHausdorffMeasure_nonLebesgueSet_eq_zero hs hrq hβ μ hu

/-- Hausdorff dimension bound for the set of non-Lebesgue points of `u ∈ B^r_{q,∞}(X, μ; Y)`:
`dimH (nonLebesgueSet μ q u) ≤ ENNReal.ofReal (s - r * q)`. -/
theorem dimH_nonLebesgueSet_le {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hrq : r * q ≤ s)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    dimH (nonLebesgueSet μ q u) ≤ ENNReal.ofReal (s - r * q) :=
  dimH_le_of_logHausdorffMeasure_eq_zero (sub_nonneg.mpr hrq)
    (logHausdorffMeasure_nonLebesgueSet_eq_zero hs hrq (by linarith : q + 1 < q + 2) μ hu)

/-- Existence of a subset `Θ ⊆ X` of Hausdorff dimension at most `s - r * q` outside which every
point is a `q`-Lebesgue point of `u ∈ B^r_{q,∞}(X, μ; Y)`. -/
theorem exists_dimH_le_isLebesguePoint {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hrq : r * q ≤ s)
    (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBesov μ r q u) :
    ∃ Θ : Set X, dimH Θ ≤ ENNReal.ofReal (s - r * q) ∧
      ∀ x ∈ (univ : Set X) \ Θ, IsLebesguePoint μ q u x := by
  refine ⟨nonLebesgueSet μ q u, dimH_nonLebesgueSet_le hs hrq μ hu, fun x ⟨_, hx⟩ ↦ ?_⟩
  rwa [nonLebesgueSet_eq_compl_isLebesguePoint, mem_ofPred_eq, not_not] at hx

end BesovLebesguePoints

/-! ### 5. Embedding $W^{r,q}(X, \mu; Y) \subset B^r_{q,\infty}(X, \mu; Y)$ -/

section SobolevToBesov

/-- Quantitative energy bound `besovEnergy ≤ (2^(r*q + s) / c) * sobolevEnergy` on any Ahlfors
`s`-regular opens-measurable metric measure space of positive extended diameter (`s > 0`, `r ≥ 0`,
`q > 0`). -/
theorem besovEnergy_le_mul_sobolevEnergy {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace Y] {s r q : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hq : 0 < q) (μ : Measure X) [IsAhlforsRegular s μ] (hdiam : 0 < ediam (univ : Set X))
    {u : X → Y} (hFu : AEMeasurable (fun p : X × X ↦ edist (u p.1) (u p.2)) (μ.prod μ)) :
    besovEnergy μ r q u ≤
      ((2 : ℝ≥0∞) ^ (r * q + s) / (lowerAhlforsRegularConstant s μ : ℝ≥0∞)) *
        sobolevEnergy μ s r q u := by
  have : SigmaFinite μ := (IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam).sigmaFinite
  have : SecondCountableTopology X := IsAhlforsRegular.secondCountableTopology μ hs.le
  have hrq_nn : 0 ≤ r * q := mul_nonneg hr hq.le
  have hexp_pos : 0 < r * q + s := add_pos_of_nonneg_of_pos hrq_nn hs
  have hreg := isAhlforsRegularWith_constants s μ
  set c : ℝ≥0 := lowerAhlforsRegularConstant s μ
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hreg.left_pos.ne'
  let K : X × X → ℝ≥0∞ := fun p ↦ (edist (u p.1) (u p.2)) ^ q / (edist p.1 p.2) ^ (r * q + s)
  have hsob_eq : sobolevEnergy μ s r q u = ∫⁻ x, ∫⁻ z, K (x, z) ∂μ ∂μ := by
    rw [sobolevEnergy_eq_lintegral, lintegral_prod K
      ((hFu.pow_const q).div ((continuous_edist.measurable.pow_const (r * q + s)).aemeasurable))]
  have hconst_ne_top : (2 : ℝ≥0∞) ^ (r * q + s) / (c : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_pos.le (by norm_num)) hc0
  rw [besovEnergy_def, hsob_eq]
  refine iSup₂_le fun t ht ↦ ?_
  let t₀ : ℝ := if ENNReal.ofReal t < ediam (univ : Set X) then t
    else (ediam (univ : Set X)).toReal / 2
  have ht₀_props : 0 < t₀ ∧ t₀ ≤ t ∧ ENNReal.ofReal t₀ < ediam (univ : Set X) ∧
      ∀ (x : X), ∀ z ∈ closedBall x t, edist x z ≤ 2 * ENNReal.ofReal t₀ := by
    dsimp only [t₀]; split_ifs with hlt
    · refine ⟨ht, le_rfl, hlt, fun x z hz ↦ ?_⟩
      rw [mem_closedBall, dist_comm, dist_edist] at hz
      exact (ENNReal.ofReal_toReal (edist_ne_top x z) ▸ ENNReal.ofReal_le_ofReal hz).trans
        (by simp [two_mul])
    · push Not at hlt
      have htop : ediam (univ : Set X) ≠ ⊤ := (hlt.trans_lt ENNReal.ofReal_lt_top).ne
      have hD_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' htop
      have hDt : (ediam (univ : Set X)).toReal ≤ t := by
        simpa [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
      refine ⟨half_pos hD_pos, by linarith, ?_, fun x z _ ↦ ?_⟩
      · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (half_lt_self hD_pos)
      · refine (edist_le_ediam_of_mem (mem_univ x) (mem_univ z)).trans_eq ?_
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  obtain ⟨ht₀_pos, ht₀_le_t, ht₀_diam, hdist_le⟩ := ht₀_props
  let a₀ : ℝ≥0∞ := ENNReal.ofReal t₀
  have ha₀_ne0 : a₀ ≠ 0 := (ENNReal.ofReal_pos.mpr ht₀_pos).ne'
  refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_const_mul' _ _ hconst_ne_top)
  have hinv_μ : (μ (closedBall x t))⁻¹ ≤ (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
    exact ENNReal.inv_le_inv.mpr ((hreg.le_measure_closedBall x ht₀_pos ht₀_diam).trans
      (measure_mono (closedBall_subset_closedBall ht₀_le_t)))
  have hpt_z : ∀ z ∈ closedBall x t,
      (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ * ((edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q)) ≤
        ((2 : ℝ≥0∞) ^ (r * q + s) / (c : ℝ≥0∞)) * K (x, z) := fun z hz ↦ by
    have hz_pow : (edist x z) ^ (r * q + s) ≤ (2 : ℝ≥0∞) ^ (r * q + s) * a₀ ^ (r * q + s) :=
      (ENNReal.rpow_le_rpow (hdist_le x z hz) hexp_pos.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg 2 a₀ hexp_pos.le)
    have h20 : (2 : ℝ≥0∞) ^ (r * q + s) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have h2top : (2 : ℝ≥0∞) ^ (r * q + s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp_pos.le (by norm_num)
    have hinv_z : (a₀ ^ (r * q + s))⁻¹ ≤
        (2 : ℝ≥0∞) ^ (r * q + s) * ((edist x z) ^ (r * q + s))⁻¹ :=
      (by rw [ENNReal.mul_inv (Or.inl h20) (Or.inl h2top), ← mul_assoc,
        ENNReal.mul_inv_cancel h20 h2top, one_mul] : (a₀ ^ (r * q + s))⁻¹ =
        (2 : ℝ≥0∞) ^ (r * q + s) * ((2 : ℝ≥0∞) ^ (r * q + s) * a₀ ^ (r * q + s))⁻¹).trans_le
        (mul_le_mul_right (ENNReal.inv_le_inv.mpr hz_pow) _)
    have hsplit : (a₀ ^ s)⁻¹ * (a₀ ^ (r * q))⁻¹ = (a₀ ^ (r * q + s))⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht₀_pos)
          ENNReal.ofReal_ne_top).ne') (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs.le
          ENNReal.ofReal_ne_top)),
        ← ENNReal.rpow_add s (r * q) ha₀_ne0 ENNReal.ofReal_ne_top, add_comm]
    calc (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ * ((edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q))
        ≤ (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ * ((edist (u x) (u z)) ^ q / a₀ ^ (r * q)) :=
          mul_le_mul_right (ENNReal.div_le_div_left
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht₀_le_t) hrq_nn) _) _
      _ = (c : ℝ≥0∞)⁻¹ * (a₀ ^ (r * q + s))⁻¹ * (edist (u x) (u z)) ^ q := by
          simp only [ENNReal.div_eq_inv_mul]; rw [← hsplit]; ring
      _ ≤ (c : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (r * q + s) * ((edist x z) ^ (r * q + s))⁻¹) *
            (edist (u x) (u z)) ^ q := by gcongr
      _ = _ := by simp only [K, ENNReal.div_eq_inv_mul]; ring
  have h0 : (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) (ENNReal.inv_ne_top.mpr
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht₀_pos) ENNReal.ofReal_ne_top).ne')
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc (μ (closedBall x t))⁻¹ *
        ∫⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ
      ≤ ((c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹) *
          ∫⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ :=
        mul_le_mul_left hinv_μ _
    _ = ∫⁻ z in closedBall x t, (c : ℝ≥0∞)⁻¹ * (a₀ ^ s)⁻¹ *
          ((edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q)) ∂μ :=
        (lintegral_const_mul' _ _ h0).symm
    _ ≤ ∫⁻ z, ((2 : ℝ≥0∞) ^ (r * q + s) / (c : ℝ≥0∞)) * K (x, z) ∂μ :=
        (setLIntegral_mono' isClosed_closedBall.measurableSet hpt_z).trans
          (setLIntegral_le_lintegral _ _)
    _ = _ := lintegral_const_mul' _ _ hconst_ne_top

/-- Every fractional Sobolev map `u ∈ W^{r,q}(X, μ; Y)` on an opens-measurable metric space of
positive extended diameter belongs to the Besov space `B^r_{q,∞}(X, μ; Y)`. -/
theorem MemFractionalSobolev.memBesov {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {s r q : ℝ} {u : X → Y}
    (hdiam : 0 < ediam (univ : Set X)) (hu : MemFractionalSobolev μ s r q u) :
    MemBesov μ r q u := by
  obtain ⟨hs, hr0, hr1, hq, hreg, hu_meas, hu_loc, hu_sob⟩ := memFractionalSobolev_iff.mp hu
  have : IsAhlforsRegular s μ := hreg
  have hc0 : (lowerAhlforsRegularConstant s μ : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (isAhlforsRegularWith_constants s μ).left_pos.ne'
  have hconst_lt : (2 : ℝ≥0∞) ^ (r * q + s) / (lowerAhlforsRegularConstant s μ : ℝ≥0∞) < ⊤ :=
    (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) hc0).lt_top
  refine memBesov_iff.mpr ⟨IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam,
    hq, hr0.le, hr1.le, hu_meas, hu_loc, ?_⟩
  exact (besovEnergy_le_mul_sobolevEnergy hs hr0.le hq μ hdiam
    (memLocalLqProd_iff.mp hu_loc).1).trans_lt (ENNReal.mul_lt_top hconst_lt hu_sob)

/-- Fractional Sobolev Lebesgue-point theorem: for `u ∈ W^{r,q}(X, μ; Y)` into a complete Borel
metric space `Y` with `r * q ≤ s`, there exists `Θ ⊆ X` with `dimH Θ ≤ ENNReal.ofReal (s - r * q)`
such that every `x ∈ X \ Θ` is a `q`-Lebesgue point of `u`. -/
theorem exists_dimH_le_isLebesguePoint_of_memFractionalSobolev {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s r q : ℝ} (hrq : r * q ≤ s)
    {μ : Measure X} {u : X → Y} (hu : MemFractionalSobolev μ s r q u) :
    ∃ Θ : Set X, dimH Θ ≤ ENNReal.ofReal (s - r * q) ∧
      ∀ x ∈ (univ : Set X) \ Θ, IsLebesguePoint μ q u x := by
  obtain ⟨hs, _, _, hq, hreg, _, _, _⟩ := memFractionalSobolev_iff.mp hu
  have : IsAhlforsRegular s μ := hreg
  rcases eq_zero_or_pos (ediam (univ : Set X)) with hdiam0 | hdiam_pos
  · refine ⟨∅, by simp, fun x _ ↦ isLebesguePoint_iff.mpr ⟨u x, isLebesguePointAt_iff.mpr ?_⟩⟩
    simp [edist_rpow_eq_zero_of_ediam_zero hdiam0 hq u]
  · exact exists_dimH_le_isLebesguePoint hs hrq μ (hu.memBesov hdiam_pos)

end SobolevToBesov

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses on $(\mathbb{R}, \mathrm{volume})$ -/

section ConcreteWitnesses

private lemma laverage_edist_indicator_Icc_eq_zero {x ε : ℝ} (h0 : ε < |x|) (h1 : ε < |x - 1|) :
    ∫⁻ z in closedBall x ε, edist ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z)
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ∂volume = 0 := by
  refine (setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz ↦ ?_).trans
    lintegral_zero
  rw [Real.closedBall_eq_Icc] at hz
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [abs_of_neg hx0] at h0
    simp [show x ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.1],
      show z ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.1, hz.2]]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hxp : 0 < x := hx0.lt_of_ne' (fun h ↦ by subst h; simp at h0; linarith [hz.1, hz.2])
      have hxm : x < 1 := hx1.lt_of_ne (fun h ↦ by subst h; simp at h1; linarith [hz.1, hz.2])
      rw [abs_of_pos hxp] at h0; rw [abs_of_neg (by linarith)] at h1
      simp [show x ∈ Icc (0 : ℝ) 1 from ⟨hx0, hx1⟩,
        show z ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    · rw [abs_of_pos (by linarith)] at h1
      simp [show x ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.2],
        show z ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.2, hz.1]]

/-- The compactly supported discontinuous indicator `1_{[0, 1]} : ℝ → ℝ` belongs to
`BV(ℝ, volume; ℝ) = B^1_{1,∞}(ℝ, volume; ℝ)`. -/
theorem memBV_indicator_Icc_zero_one :
    MemBV (volume : Measure ℝ) ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  let u : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hdiam_R : 0 < ediam (univ : Set ℝ) := by simp
  have hu_meas : Measurable u := measurable_const.indicator measurableSet_Icc
  have hedist_le : ∀ a b : ℝ, edist (u a) (u b) ≤ 1 := fun a b ↦ by
    by_cases ha : a ∈ Icc (0 : ℝ) 1 <;> by_cases hb : b ∈ Icc (0 : ℝ) 1 <;>
      simp [u, ha, hb, edist_dist]
  rw [memBV_iff, memBesov_iff]
  refine ⟨IsAhlforsRegular.hasPosFiniteBalls (s := 1) (volume : Measure ℝ) hdiam_R,
    zero_lt_one, zero_le_one, le_rfl, hu_meas.aemeasurable, ?_, ?_⟩
  · rw [memLocalLqProd_iff]
    refine ⟨((hu_meas.comp measurable_fst).edist (hu_meas.comp measurable_snd)).aemeasurable,
      fun x₁ x₂ {r} _ ↦ (lintegral_mono fun p : ℝ × ℝ ↦
        (ENNReal.rpow_one _).trans_le (hedist_le p.1 p.2)).trans_lt ?_⟩
    rw [setLIntegral_const, one_mul, Measure.prod_prod, Real.volume_closedBall,
      Real.volume_closedBall]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [besovEnergy_def]
    refine ((iSup₂_le fun t ht ↦ ?_) : _ ≤ (4 : ℝ≥0∞)).trans_lt (by norm_num)
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
    have h2t0 : ENNReal.ofReal (2 * t) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp_rw [mul_one, ENNReal.rpow_one]
    let E : Set ℝ := Icc (-t) t ∪ Icc (1 - t) (1 + t)
    have hdom : ∀ x : ℝ, (⨍⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume) ≤
        E.indicator (fun _ ↦ (ENNReal.ofReal t)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        refine (setLAverage_mono_ae _ (g := fun _ ↦ (ENNReal.ofReal t)⁻¹) (.of_forall fun z ↦ by
          dsimp only; rw [ENNReal.div_eq_inv_mul]
          exact (mul_le_mul_right (hedist_le x z) _).trans_eq (mul_one _))).trans_eq ?_
        rw [setLAverage_eq, setLIntegral_const, Real.volume_closedBall,
          ENNReal.mul_div_cancel_right h2t0 ENNReal.ofReal_ne_top]
      · rw [indicator_of_notMem hx, setLAverage_eq]
        have h0 : t < |x| := by
          rcases lt_or_ge x 0 with hneg | hpos
          · rw [abs_of_neg hneg]
            exact not_le.mp fun h ↦ hx (Or.inl ⟨by linarith, hneg.le.trans ht.le⟩)
          · rw [abs_of_nonneg hpos]
            exact not_le.mp fun h ↦ hx (Or.inl ⟨by linarith, h⟩)
        have h1 : t < |x - 1| := by
          rcases lt_or_ge x 1 with hlt1 | hge1
          · rw [abs_of_neg (by linarith)]
            exact not_le.mp fun h ↦ hx (Or.inr ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonneg (by linarith)]
            exact not_le.mp fun h ↦ hx (Or.inr ⟨by linarith, by linarith⟩)
        have hzero :
            ∫⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume = 0 := by
          calc ∫⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume
              = (ENNReal.ofReal t)⁻¹ * ∫⁻ z in closedBall x t, edist (u z) (u x) ∂volume := by
                rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ht0)]
                exact lintegral_congr fun z ↦ by rw [ENNReal.div_eq_inv_mul, edist_comm (u x)]
            _ = 0 := by rw [laverage_edist_indicator_Icc_eq_zero h0 h1, mul_zero]
        simp [hzero]
    have hvol_E : volume E ≤ 4 * ENNReal.ofReal t := (measure_union_le _ _).trans_eq (by
      rw [Real.volume_Icc, Real.volume_Icc, show t - -t = 2 * t by ring,
        show (1 + t) - (1 - t) = 2 * t by ring, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat]; ring)
    calc ∫⁻ x : ℝ, (⨍⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume) ∂volume
        ≤ ∫⁻ x : ℝ, E.indicator (fun _ ↦ (ENNReal.ofReal t)⁻¹) x ∂volume := lintegral_mono hdom
      _ = (ENNReal.ofReal t)⁻¹ * volume E := by
          rw [lintegral_indicator (measurableSet_Icc.union measurableSet_Icc), setLIntegral_const]
      _ ≤ (ENNReal.ofReal t)⁻¹ * (4 * ENNReal.ofReal t) := mul_le_mul_right hvol_E _
      _ = 4 := by
          rw [mul_comm (4 : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel ht0 ENNReal.ofReal_ne_top,
            one_mul]

/-- Exact jump-set calculation for `1_{[0, 1]} : ℝ → ℝ`: `nonLebesgueSet` equals `{0, 1}`. -/
theorem nonLebesgueSet_indicator_Icc_zero_one :
    nonLebesgueSet (volume : Measure ℝ) 1 ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) =
      {(0 : ℝ), 1} := by
  let u : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hjump : ∀ x₀ : ℝ, x₀ = 0 ∨ x₀ = 1 → x₀ ∈ nonLebesgueSet (volume : Measure ℝ) 1 u := by
    intro x₀ hx₀ y
    have hlb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 / 4) ≤
        ⨍⁻ z in closedBall x₀ ε, (edist (u z) y) ^ (1 : ℝ) ∂volume := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have h2ε_ne0 : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hhalf : (1 / 2 : ℝ) ≤ dist 0 y ∨ (1 / 2 : ℝ) ≤ dist 1 y := by
        by_contra! h
        have h1 : (1 : ℝ) = dist (0 : ℝ) 1 := by simp [Real.dist_eq]
        linarith [dist_triangle (0 : ℝ) y 1, dist_comm y (1 : ℝ)]
      have hsub_lb : ∀ (S : Set ℝ) (v : ℝ), MeasurableSet S → S ⊆ closedBall x₀ ε →
          volume S = ENNReal.ofReal ε → (∀ z ∈ S, u z = v) → (1 / 2 : ℝ) ≤ dist v y →
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal ε ≤
            ∫⁻ z in closedBall x₀ ε, (edist (u z) y) ^ (1 : ℝ) ∂volume := by
        intro S v hSm hSsub hSvol hSval hdv
        calc ENNReal.ofReal (1 / 2) * ENNReal.ofReal ε
            = ∫⁻ _ in S, ENNReal.ofReal (1 / 2) ∂volume := by rw [setLIntegral_const, hSvol]
          _ ≤ ∫⁻ z in S, (edist (u z) y) ^ (1 : ℝ) ∂volume := setLIntegral_mono' hSm fun z hz ↦ by
              rw [ENNReal.rpow_one, hSval z hz, edist_dist]; exact ENNReal.ofReal_le_ofReal hdv
          _ ≤ _ := lintegral_mono_set hSsub
      have hnum : ENNReal.ofReal (1 / 2) * ENNReal.ofReal ε ≤
          ∫⁻ z in closedBall x₀ ε, (edist (u z) y) ^ (1 : ℝ) ∂volume := by
        rcases hhalf with hd0 | hd1
        · let S₀ : Set ℝ := if x₀ = 0 then Ico (-ε) 0 else Ioc 1 (1 + ε)
          refine hsub_lb S₀ 0 (by by_cases h0 : x₀ = 0 <;>
              simp [S₀, h0, measurableSet_Ico, measurableSet_Ioc])
            (by rcases hx₀ with rfl | rfl <;>
                simp only [S₀, ↓reduceIte, one_ne_zero, Real.closedBall_eq_Icc] <;>
                exact fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
            (by rcases hx₀ with rfl | rfl <;> simp [S₀, Real.volume_Ico, Real.volume_Ioc])
            (fun z hz ↦ ?_) hd0
          rcases hx₀ with rfl | rfl <;> simp only [S₀, ↓reduceIte, one_ne_zero] at hz
          · exact indicator_of_notMem (fun h : z ∈ Icc 0 1 ↦ by linarith [h.1, hz.2]) _
          · exact indicator_of_notMem (fun h : z ∈ Icc 0 1 ↦ by linarith [h.2, hz.1]) _
        · let S₁ : Set ℝ := if x₀ = 0 then Icc 0 ε else Icc (1 - ε) 1
          refine hsub_lb S₁ 1 (by by_cases h0 : x₀ = 0 <;> simp [S₁, h0, measurableSet_Icc])
            (by rcases hx₀ with rfl | rfl <;>
                simp only [S₁, ↓reduceIte, one_ne_zero, Real.closedBall_eq_Icc] <;>
                exact fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
            (by rcases hx₀ with rfl | rfl <;> simp [S₁, Real.volume_Icc]) (fun z hz ↦ ?_) hd1
          rcases hx₀ with rfl | rfl <;> simp only [S₁, ↓reduceIte, one_ne_zero] at hz
          · exact indicator_of_mem (⟨hz.1, hz.2.trans hε1.le⟩ : z ∈ Icc 0 1) _
          · exact indicator_of_mem (⟨by linarith [hz.1], hz.2⟩ : z ∈ Icc 0 1) _
      rw [setLAverage_eq, Real.volume_closedBall]
      calc ENNReal.ofReal (1 / 4)
          = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ε) / ENNReal.ofReal (2 * ε) := by
            rw [show ENNReal.ofReal (1 / 2) * ENNReal.ofReal ε =
                ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 * ε) from by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring, ENNReal.mul_div_cancel_right h2ε_ne0 ENNReal.ofReal_ne_top]
        _ ≤ _ := ENNReal.div_le_div_right hnum _
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
      _ = limsup (fun _ : ℝ ↦ ENNReal.ofReal (1 / 4)) (𝓝[>] 0) :=
          tendsto_const_nhds.limsup_eq.symm
      _ ≤ _ := limsup_le_limsup hlb
  ext x; constructor
  · intro hx; by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    obtain ⟨hx0, hx1⟩ := hnot
    rw [nonLebesgueSet_eq_compl_isLebesguePoint, mem_ofPred_eq] at hx
    apply hx
    let δ : ℝ := min |x| |x - 1| / 2
    have hδ : 0 < δ := half_pos (lt_min (abs_pos.mpr hx0) (abs_pos.mpr (sub_ne_zero.mpr hx1)))
    refine isLebesguePoint_iff.mpr ⟨u x, isLebesguePointAt_iff.mpr (tendsto_const_nhds.congr' ?_)⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨_, hεδ⟩
    symm; rw [setLAverage_eq]
    have hε_lt0 : ε < |x| := hεδ.trans_le ((div_le_self (by positivity) one_le_two).trans
      (min_le_left _ _))
    have hε_lt1 : ε < |x - 1| := hεδ.trans_le ((div_le_self (by positivity) one_le_two).trans
      (min_le_right _ _))
    simp_rw [ENNReal.rpow_one]
    change (∫⁻ z in closedBall x ε, edist (u z) (u x) ∂volume) / volume (closedBall x ε) = 0
    rw [laverage_edist_indicator_Icc_eq_zero hε_lt0 hε_lt1, ENNReal.zero_div]
  · rintro (rfl | hx1)
    · exact hjump 0 (Or.inl rfl)
    · rw [mem_singleton_iff] at hx1; exact hjump x (Or.inr hx1)

/-- The jump endpoint `0` belongs to `nonLebesgueSet` of `1_{[0, 1]} : ℝ → ℝ`. -/
theorem zero_mem_nonLebesgueSet_indicator_Icc_zero_one :
    (0 : ℝ) ∈ nonLebesgueSet (volume : Measure ℝ) 1
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  rw [nonLebesgueSet_indicator_Icc_zero_one]; exact Or.inl rfl

/-- Sharpness of the critical endpoint bound `s - r * q = 1 - 1 * 1 = 0`: the non-empty jump set
of `1_{[0, 1]} ∈ BV(ℝ)` achieves `dimH (nonLebesgueSet ...) = 0`. -/
theorem dimH_nonLebesgueSet_indicator_Icc_zero_one :
    dimH (nonLebesgueSet (volume : Measure ℝ) 1
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)))) = 0 := by
  rw [nonLebesgueSet_indicator_Icc_zero_one, insert_eq, dimH_union, dimH_singleton,
    dimH_singleton, max_self]

/-- The compactly supported Lipschitz tent function `x ↦ max 0 (1 - |x|)` on `ℝ`. -/
def tentFun (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

/-- Definitional unfolding of `tentFun`. -/
theorem tentFun_def : tentFun = fun x : ℝ ↦ max 0 (1 - |x|) := by
  rfl

/-- Pointwise formula for `tentFun`. -/
@[simp, grind =]
theorem tentFun_apply (x : ℝ) : tentFun x = max 0 (1 - |x|) := by
  rfl

private lemma edist_tentFun_le (x z : ℝ) :
    edist (tentFun x) (tentFun z) ≤ edist x z ∧ edist (tentFun x) (tentFun z) ≤ 1 := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, tentFun_apply, tentFun_apply]
  refine ⟨ENNReal.ofReal_le_ofReal ?_,
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)⟩
  · refine le_trans (b := |(1 - |x|) - (1 - |z|)|) ?_ ?_
    · rcases le_total 0 (1 - |x|) with hx | hx <;> rcases le_total 0 (1 - |z|) with hz | hz
      · rw [max_eq_right hx, max_eq_right hz]
      · rw [max_eq_right hx, max_eq_left hz, sub_zero, abs_of_nonneg hx]
        exact (by linarith : 1 - |x| ≤ 1 - |x| - (1 - |z|)).trans (le_abs_self _)
      · rw [max_eq_left hx, max_eq_right hz, zero_sub, abs_neg, abs_of_nonneg hz]
        exact (by linarith : 1 - |z| ≤ -((1 - |x|) - (1 - |z|))).trans (neg_le_abs _)
      · rw [max_eq_left hx, max_eq_left hz, sub_self, abs_zero]; exact abs_nonneg _
    · rw [show (1 - |x|) - (1 - |z|) = -(|x| - |z|) by ring, abs_neg]
      exact abs_abs_sub_abs_le_abs_sub x z
  · have h1 : max 0 (1 - |x|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg x])
    have h2 : max 0 (1 - |z|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg z])
    exact ⟨by linarith [le_max_left 0 (1 - |x|)], by linarith [le_max_left 0 (1 - |z|)]⟩

/-- Concrete fractional Sobolev witness on `(ℝ, volume)`: `tentFun` belongs to
`W^{1/2, 2}(ℝ, volume; ℝ)` (`s = 1`, `r = 1 / 2`, `q = 2`). -/
theorem memFractionalSobolev_tentFun :
    MemFractionalSobolev (volume : Measure ℝ) 1 (1 / 2) 2 tentFun := by
  have hmeas : Measurable tentFun :=
    measurable_const.max (measurable_const.sub continuous_abs.measurable)
  have hlip : ∀ x z : ℝ, edist (tentFun x) (tentFun z) ≤ edist x z := fun x z ↦
    (edist_tentFun_le x z).1
  have hle1 : ∀ x z : ℝ, edist (tentFun x) (tentFun z) ≤ 1 := fun x z ↦
    (edist_tentFun_le x z).2
  have hsupp : ∀ x : ℝ, x ∉ Icc (-1) 1 → tentFun x = 0 := fun x hx ↦ by
    rw [tentFun_apply, max_eq_left_iff]; linarith [not_le.mp fun h ↦ hx (abs_le.mp h)]
  rw [memFractionalSobolev_iff]
  refine ⟨zero_lt_one, by norm_num, by norm_num, zero_lt_two, inferInstance,
    hmeas.aemeasurable, ?_, ?_⟩
  · rw [memLocalLqProd_iff]
    refine ⟨((hmeas.comp measurable_fst).edist (hmeas.comp measurable_snd)).aemeasurable,
      fun x₁ x₂ {r} _ ↦ ?_⟩
    refine (lintegral_mono fun p : ℝ × ℝ ↦ (ENNReal.rpow_le_rpow (hle1 p.1 p.2)
      zero_le_two).trans_eq (ENNReal.one_rpow 2)).trans_lt ?_
    rw [setLIntegral_const, one_mul, Measure.prod_prod, Real.volume_closedBall,
      Real.volume_closedBall]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [sobolevEnergy_eq_lintegral, show (1 / 2 : ℝ) * 2 + 1 = 2 by norm_num]
    let g : ℝ → ℝ → ℝ≥0∞ := fun x z ↦ min 1 (((edist x z) ^ (2 : ℝ))⁻¹)
    let S_tail : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    have hg_int : ∀ x : ℝ, ∫⁻ z : ℝ, g x z ∂volume ≤ 2 + 2 * S_tail := fun x ↦ by
      let S₀ : Set ℝ := Icc (x - 1) (x + 1)
      let S_pos : ℕ → Set ℝ := fun k ↦ Icc (x + (k : ℝ) + 1) (x + (k : ℝ) + 2)
      let S_neg : ℕ → Set ℝ := fun k ↦ Icc (x - (k : ℝ) - 2) (x - (k : ℝ) - 1)
      have hcov : (univ : Set ℝ) ⊆ S₀ ∪ (⋃ k : ℕ, S_pos k) ∪ (⋃ k : ℕ, S_neg k) := fun z _ ↦ by
        rcases le_or_gt |z - x| 1 with h1 | h1
        · left; left; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
        · rcases lt_abs.mp h1 with hgt | hlt
          · left; right; exact mem_iUnion.mpr ⟨⌊z - x - 1⌋₊,
              ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ z - x - 1)],
                by linarith [Nat.lt_floor_add_one (z - x - 1)]⟩⟩
          · right; refine mem_iUnion.mpr ⟨⌊x - z - 1⌋₊, ?_⟩
            have hle := Nat.floor_le (by linarith : 0 ≤ x - z - 1)
            have hlt' := Nat.lt_floor_add_one (x - z - 1)
            exact ⟨by linarith, by linarith⟩
      have h0 : ∫⁻ z in S₀, g x z ∂volume ≤ 2 := (lintegral_mono fun z ↦ min_le_left _ _).trans_eq
        (by rw [setLIntegral_const, one_mul, Real.volume_Icc,
          show (x + 1) - (x - 1) = 2 by ring, ENNReal.ofReal_ofNat])
      have hunit : ∀ (k : ℕ) (a b : ℝ), b - a = 1 →
          (∀ z ∈ Icc a b, ((k + 1 : ℕ) : ℝ) ≤ dist x z) →
          ∫⁻ z in Icc a b, g x z ∂volume ≤ ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by
        intro k a b hba hdist
        refine (setLIntegral_mono' measurableSet_Icc fun z hz ↦ ?_).trans_eq (by
          rw [setLIntegral_const, Real.volume_Icc, hba, ENNReal.ofReal_one, mul_one])
        have hpow : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ≤ (edist x z) ^ (2 : ℝ) := by
          rw [edist_dist, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hdist z hz)) zero_le_two
        exact (min_le_right _ _).trans ((ENNReal.inv_le_inv.mpr hpow).trans_eq
          (by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]))
      have hpos_k : ∀ k : ℕ, ∫⁻ z in S_pos k, g x z ∂volume ≤
          ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := fun k ↦
        hunit k _ _ (by ring) fun z hz ↦ by
          rw [Real.dist_eq, abs_sub_comm]
          exact (by push_cast; linarith [hz.1] : ((k + 1 : ℕ) : ℝ) ≤ z - x).trans (le_abs_self _)
      have hneg_k : ∀ k : ℕ, ∫⁻ z in S_neg k, g x z ∂volume ≤
          ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := fun k ↦
        hunit k _ _ (by ring) fun z hz ↦ by
          rw [Real.dist_eq]
          exact (by push_cast; linarith [hz.2] : ((k + 1 : ℕ) : ℝ) ≤ x - z).trans (le_abs_self _)
      calc ∫⁻ z : ℝ, g x z ∂volume
          ≤ ∫⁻ z in S₀ ∪ (⋃ k : ℕ, S_pos k) ∪ (⋃ k : ℕ, S_neg k), g x z ∂volume := by
            conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
            exact lintegral_mono_set hcov
        _ ≤ (∫⁻ z in S₀, g x z ∂volume + ∫⁻ z in ⋃ k : ℕ, S_pos k, g x z ∂volume) +
              ∫⁻ z in ⋃ k : ℕ, S_neg k, g x z ∂volume :=
            (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
        _ ≤ (2 + S_tail) + S_tail := add_le_add
            (add_le_add h0 ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hpos_k)))
            ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hneg_k))
        _ = 2 + 2 * S_tail := by ring
    let M : ℝ≥0∞ := 2 + 2 * S_tail
    have hM_lt : M < ⊤ := by
      have hts : S_tail < ⊤ := by
        have hsum_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
          (Real.summable_one_div_nat_rpow.mpr one_lt_two).comp_injective (add_left_injective 1)
        rw [show S_tail = ENNReal.ofReal (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) from
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_sq).symm]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top (by norm_num) hts⟩
    have hpt_dom : ∀ p : ℝ × ℝ,
        (edist (tentFun p.1) (tentFun p.2)) ^ (2 : ℝ) / (edist p.1 p.2) ^ (2 : ℝ) ≤
          (Icc (-1 : ℝ) 1).indicator (fun x ↦ g x p.2) p.1 +
            (Icc (-1 : ℝ) 1).indicator (fun z ↦ g z p.1) p.2 := fun ⟨x, z⟩ ↦ by
      have hbound_g : (edist (tentFun x) (tentFun z)) ^ (2 : ℝ) / (edist x z) ^ (2 : ℝ) ≤
          g x z := by
        refine le_min ?_ ?_
        · rcases eq_zero_or_pos (edist x z) with h0 | _
          · rw [le_antisymm ((hlip x z).trans_eq h0) zero_le,
              ENNReal.zero_rpow_of_pos zero_lt_two, ENNReal.zero_div]; exact zero_le
          · exact ENNReal.div_le_of_le_mul
              (by simpa using ENNReal.rpow_le_rpow (hlip x z) zero_le_two)
        · rw [ENNReal.div_eq_inv_mul]
          exact (mul_le_mul_right ((ENNReal.rpow_le_rpow (hle1 x z) zero_le_two).trans_eq
            (ENNReal.one_rpow 2)) _).trans_eq (mul_one _)
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hx]; exact hbound_g.trans le_self_add
      · by_cases hz : z ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem hz]
          exact (hbound_g.trans_eq (by dsimp [g]; rw [edist_comm])).trans (le_add_left le_rfl)
        · rw [indicator_of_notMem hx, indicator_of_notMem hz, hsupp x hx, hsupp z hz]; simp
    have h1_meas : Measurable fun p : ℝ × ℝ ↦
        (Icc (-1 : ℝ) 1).indicator (fun x ↦ g x p.2) p.1 := by
      rw [show (fun p : ℝ × ℝ ↦ (Icc (-1 : ℝ) 1).indicator (fun x ↦ g x p.2) p.1) =
        (Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ g p.1 p.2) from
        funext fun ⟨x, z⟩ ↦ by by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [hx]]
      exact (measurable_const.min ((continuous_edist.measurable.pow_const 2).inv)).indicator
        (measurableSet_Icc.prod MeasurableSet.univ)
    have hint1 : ∫⁻ p : ℝ × ℝ, (Icc (-1 : ℝ) 1).indicator (fun x ↦ g x p.2) p.1
        ∂(volume.prod volume) ≤ 2 * M := by
      rw [lintegral_prod _ h1_meas.aemeasurable]
      refine (lintegral_mono (g := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M)) fun x ↦ ?_).trans ?_
      · by_cases hx : x ∈ Icc (-1 : ℝ) 1
        · simp only [hx, indicator_of_mem]; exact hg_int x
        · simp [hx]
      · rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          show (1 : ℝ) - -1 = 2 by ring, ENNReal.ofReal_ofNat, mul_comm]
    have hint2 : ∫⁻ p : ℝ × ℝ, (Icc (-1 : ℝ) 1).indicator (fun z ↦ g z p.1) p.2
        ∂(volume.prod volume) ≤ 2 * M := by
      calc ∫⁻ p : ℝ × ℝ, (Icc (-1 : ℝ) 1).indicator (fun z ↦ g z p.1) p.2 ∂(volume.prod volume)
          = ∫⁻ q : ℝ × ℝ, (Icc (-1 : ℝ) 1).indicator (fun z ↦ g z q.2) q.1
            ∂((volume.prod volume).map Prod.swap) := (lintegral_map h1_meas measurable_swap).symm
        _ ≤ 2 * M := by rw [Measure.prod_swap]; exact hint1
    calc ∫⁻ p : ℝ × ℝ,
          (edist (tentFun p.1) (tentFun p.2)) ^ (2 : ℝ) / (edist p.1 p.2) ^ (2 : ℝ)
          ∂(volume.prod volume)
        ≤ ∫⁻ p : ℝ × ℝ, ((Icc (-1 : ℝ) 1).indicator (fun x ↦ g x p.2) p.1 +
            (Icc (-1 : ℝ) 1).indicator (fun z ↦ g z p.1) p.2) ∂(volume.prod volume) :=
          lintegral_mono hpt_dom
      _ = _ := lintegral_add_left h1_meas _
      _ ≤ 2 * M + 2 * M := add_le_add hint1 hint2
      _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) hM_lt, ENNReal.mul_lt_top (by norm_num) hM_lt⟩

/-- Concrete Besov witness deduced from `memFractionalSobolev_tentFun`: `tentFun` belongs to
`B^{1/2}_{2,∞}(ℝ, volume; ℝ)`. -/
theorem memBesov_tentFun :
    MemBesov (volume : Measure ℝ) (1 / 2) 2 tentFun :=
  memFractionalSobolev_tentFun.memBesov (by simp)

end ConcreteWitnesses

end Papers.arxiv_2603_12954

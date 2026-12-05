module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import Papers.arxiv_2609_30648.Environment
public import Papers.arxiv_2609_30648.RootedTreeWalk

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2609_30648.AppendixLimits
import Papers.arxiv_2609_30648.AppendixLogRaabe

/-!
# Random Spherically Symmetric Trees: Generation Growth, Level Indexing, and Trimmed Transience

Formalizes the `RSST` model of Oraby and Telcs (`arXiv:2609.30648v1`) under standard Lean axioms:
`IsRSST`, `rsstGenSize`, `HasRSSTLogGrowth`, `ae_tendsto_log_rsstGenSize_div_log`, canonical
enumeration `rsstMixedRadix` / `rsstLevelIndex`, `rsstConductance`, measurable ambient
`rsstAmbientConductance`, trimmed tree $T^*$ (`rsstTrimmedConductance`, `rsstTrimmedFlow`,
`rsstTrimmedEffectiveResistance_eq`, `\label{eq2}`),
`isTransient_rsstConductance_of_summable_lower_bound`, and level-uniform threshold criteria
(`rsstConductance_const_isRecurrent_iff`, `\label{remSSRT}`).

## Source correspondence & errata
`main__1_.tex` (`arXiv:2609.30648v1`): Section 1 (`\label{S1}`,
lines 87, 93–95) and Section 3 (lines 300–316, `\label{eq2}`, `\label{remSSRT}`). Errata: None.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. RSST standing predicates and generation growth -/
section RSSTGrowth

/-- Standing predicate for an RSST: independent out-degrees `1 ≤ dPlus n ω ≤ D` `P`-a.s. -/
def IsRSST {Ω_d : Type*} [MeasurableSpace Ω_d] (P : Measure Ω_d)
    (dPlus : ℕ → Ω_d → ℕ) (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ n, Measurable (dPlus n)) ∧ iIndepFun dPlus P ∧
    (∀ n, ∀ᵐ ω ∂P, 1 ≤ dPlus n ω ∧ dPlus n ω ≤ D)
/-- Definitional unfolding of `IsRSST`. -/
theorem isRSST_def {Ω_d : Type*} [MeasurableSpace Ω_d] (P : Measure Ω_d)
    (dPlus : ℕ → Ω_d → ℕ) (D : ℕ) : IsRSST P dPlus D = (1 ≤ D ∧ (∀ n, Measurable (dPlus n)) ∧
      iIndepFun dPlus P ∧ (∀ n, ∀ᵐ ω ∂P, 1 ≤ dPlus n ω ∧ dPlus n ω ≤ D)) := by rfl
/-- Characterization of `IsRSST`. -/
@[simp, grind =] theorem isRSST_iff {Ω_d : Type*} [MeasurableSpace Ω_d] {P : Measure Ω_d}
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} : IsRSST P dPlus D ↔ 1 ≤ D ∧ (∀ n, Measurable (dPlus n)) ∧
      iIndepFun dPlus P ∧ (∀ n, ∀ᵐ ω ∂P, 1 ≤ dPlus n ω ∧ dPlus n ω ≤ D) := by exact Iff.rfl

namespace IsRSST
variable {Ω_d : Type*} [MeasurableSpace Ω_d] {P : Measure Ω_d} {dPlus : ℕ → Ω_d → ℕ} {D : ℕ}
/-- Uniform upper bound `1 ≤ D`. -/
theorem one_le_D (h : IsRSST P dPlus D) : 1 ≤ D := h.1
/-- Measurability of each generation out-degree `dPlus n`. -/
theorem measurable (h : IsRSST P dPlus D) (n : ℕ) : Measurable (dPlus n) := h.2.1 n
/-- Mutual independence of `(dPlus n)_{n ≥ 0}` under `P`. -/
theorem iIndepFun (h : IsRSST P dPlus D) : ProbabilityTheory.iIndepFun dPlus P := h.2.2.1
/-- Almost-sure bounds `1 ≤ dPlus n ω ≤ D` at generation `n`. -/
theorem ae_bounds (h : IsRSST P dPlus D) (n : ℕ) :
    ∀ᵐ ω ∂P, 1 ≤ dPlus n ω ∧ dPlus n ω ≤ D := h.2.2.2 n
/-- Simultaneous almost-sure bounds `1 ≤ dPlus n ω ≤ D` across all generations `n`. -/
theorem ae_forall_bounds (h : IsRSST P dPlus D) :
    ∀ᵐ ω ∂P, ∀ n, 1 ≤ dPlus n ω ∧ dPlus n ω ≤ D := ae_all_iff.mpr h.2.2.2
end IsRSST

/-- Generation size `Z_n = ∏_{k < n} deg k` at level `n` of a spherically symmetric tree. -/
def rsstGenSize (deg : ℕ → ℕ) (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, deg k
/-- Function-level unfolding of `rsstGenSize`. -/
theorem rsstGenSize_def (deg : ℕ → ℕ) :
    rsstGenSize deg = fun n ↦ ∏ k ∈ Finset.range n, deg k := by rfl
/-- Pointwise evaluation of `rsstGenSize`. -/
@[simp, grind =] theorem rsstGenSize_apply (deg : ℕ → ℕ) (n : ℕ) :
    rsstGenSize deg n = ∏ k ∈ Finset.range n, deg k := by rfl
/-- At level `0`, `rsstGenSize deg 0 = 1`. -/
theorem rsstGenSize_zero (deg : ℕ → ℕ) : rsstGenSize deg 0 = 1 := by simp
/-- Step recurrence `Z_{n+1} = Z_n * deg n` for `rsstGenSize`. -/
theorem rsstGenSize_succ (deg : ℕ → ℕ) (n : ℕ) :
    rsstGenSize deg (n + 1) = rsstGenSize deg n * deg n := by simp [Finset.prod_range_succ]
/-- Positivity of `rsstGenSize deg n` when `0 < deg k` for all `k < n`. -/
theorem rsstGenSize_pos {deg : ℕ → ℕ} {n : ℕ} (hdeg : ∀ k < n, 0 < deg k) :
    0 < rsstGenSize deg n := Finset.prod_pos fun k hk ↦ hdeg k (Finset.mem_range.mp hk)
/-- Lower bound `1 ≤ rsstGenSize deg n` when `1 ≤ deg k` for all `k < n`. -/
theorem one_le_rsstGenSize {deg : ℕ → ℕ} {n : ℕ} (hdeg : ∀ k < n, 1 ≤ deg k) :
    1 ≤ rsstGenSize deg n := rsstGenSize_pos hdeg
/-- Exponential upper bound `rsstGenSize deg n ≤ D ^ n` when `deg k ≤ D` for all `k < n`. -/
theorem rsstGenSize_le_pow {deg : ℕ → ℕ} {n D : ℕ} (hdeg : ∀ k < n, deg k ≤ D) :
    rsstGenSize deg n ≤ D ^ n := by
  simpa using Finset.prod_le_pow_card (Finset.range n) deg D fun k hk ↦
    hdeg k (Finset.mem_range.mp hk)
/-- Multiplicative splitting `Z_m * Z_{n - m}^{(m+·)} = Z_n` for `m ≤ n`. -/
theorem rsstGenSize_mul_drop (deg : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    rsstGenSize deg m * rsstGenSize (fun i ↦ deg (m + i)) (n - m) = rsstGenSize deg n := by
  simp only [rsstGenSize_apply, ← Finset.prod_range_add, Nat.add_sub_of_le hmn]
/-- Level `n` of `sphericallySymmetricTree deg` has cardinality `rsstGenSize deg n`. -/
theorem card_levelFinset_sphericallySymmetricTree_eq_rsstGenSize (deg : ℕ → ℕ) (n : ℕ) :
    ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n).card =
      rsstGenSize deg n := card_levelFinset_sphericallySymmetricTree deg n

/-- Growth dimension condition `γ = lim_{n → ∞} n E_P[log(d_n^+)] ∈ EReal` for an RSST. -/
def HasRSSTLogGrowth {Ω_d : Type*} [MeasurableSpace Ω_d] (P : Measure Ω_d)
    (dPlus : ℕ → Ω_d → ℕ) (γ : EReal) : Prop :=
  Tendsto (fun n : ℕ ↦ (((n : ℝ) * ∫ ω, Real.log (dPlus n ω : ℝ) ∂P : ℝ) : EReal))
    atTop (𝓝 γ)
/-- Definitional unfolding of `HasRSSTLogGrowth`. -/
theorem hasRSSTLogGrowth_def {Ω_d : Type*} [MeasurableSpace Ω_d] (P : Measure Ω_d)
    (dPlus : ℕ → Ω_d → ℕ) (γ : EReal) : HasRSSTLogGrowth P dPlus γ = Tendsto (fun n : ℕ ↦
      (((n : ℝ) * ∫ ω, Real.log (dPlus n ω : ℝ) ∂P : ℝ) : EReal)) atTop (𝓝 γ) := by rfl
/-- Characterization of `HasRSSTLogGrowth`. -/
@[simp, grind =] theorem hasRSSTLogGrowth_iff {Ω_d : Type*} [MeasurableSpace Ω_d]
    {P : Measure Ω_d} {dPlus : ℕ → Ω_d → ℕ} {γ : EReal} : HasRSSTLogGrowth P dPlus γ ↔
      Tendsto (fun n : ℕ ↦ (((n : ℝ) * ∫ ω, Real.log (dPlus n ω : ℝ) ∂P : ℝ) : EReal))
        atTop (𝓝 γ) := by exact Iff.rfl

/-- Under `IsRSST P dPlus D`, any growth exponent `γ` satisfying `HasRSSTLogGrowth` is `≥ 0`. -/
theorem nonneg_of_hasRSSTLogGrowth {Ω_d : Type*} [MeasurableSpace Ω_d] {P : Measure Ω_d}
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ : EReal}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ) : 0 ≤ γ :=
  ge_of_tendsto hγ (.of_forall fun n ↦ EReal.coe_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n)
    (integral_nonneg_of_ae ((hRSST.ae_bounds n).mono fun _ hω ↦
      Real.log_nonneg (by exact_mod_cast hω.1)))))

private lemma summable_inv_sub_succ {f : ℕ → ℝ} (hpos : ∀ k, 0 < f k) (hmono : Monotone f) :
    Summable fun k ↦ 1 / f k - 1 / f (k + 1) :=
  summable_of_sum_range_le (c := 1 / f 0) (fun k ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (hpos k) (hmono (Nat.le_succ k)))) fun N ↦ by
    rw [Finset.sum_range_sub' (fun k ↦ 1 / f k) N]; exact sub_le_self _ (by positivity [hpos N])

private lemma summable_one_div_nat_mul_log_sq :
    Summable (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)) := by
  let l : ℕ → ℝ := fun k ↦ Real.log ((k + 2 : ℕ) : ℝ)
  have hl : ∀ k, 0 < l k := fun k ↦ Real.log_pos (by norm_cast; omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_inv_sub_succ hl (monotone_nat_of_le_succ fun k ↦
      Real.log_le_log (by positivity) (by norm_cast; omega))).mul_left 4)
  have hdiff : 1 / ((k + 3 : ℕ) : ℝ) ≤ l (k + 1) - l k := by
    have h1 := Real.one_sub_inv_le_log_of_pos
      (div_pos (by positivity : (0 : ℝ) < (k + 3 : ℕ)) (by positivity : (0 : ℝ) < (k + 2 : ℕ)))
    rwa [Real.log_div (by positivity) (by positivity), inv_div, one_sub_div (by positivity),
      show ((k + 3 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) = 1 by push_cast; ring] at h1
  have hle2 : l (k + 1) ≤ 2 * l k := (Real.log_le_log (by positivity)
    (show ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 by push_cast; nlinarith)).trans_eq
    (by dsimp only [l]; rw [Real.log_pow]; push_cast; ring)
  have hmul : ((k + 3 : ℕ) : ℝ) * l k * l (k + 1) ≤ 4 * (((k + 2 : ℕ) : ℝ) * (l k) ^ 2) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (show ((k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) by
      push_cast; linarith) (hl k).le) hle2 (hl (k + 1)).le (by positivity)).trans_eq (by ring)
  calc 1 / (((k + 2 : ℕ) : ℝ) * (l k) ^ 2)
      ≤ 4 / (((k + 3 : ℕ) : ℝ) * l k * l (k + 1)) := by
        rw [div_le_div_iff₀ (mul_pos (by positivity) (sq_pos_of_pos (hl k)))
          (mul_pos (mul_pos (by positivity) (hl k)) (hl (k + 1)))]; linarith
    _ = 4 * ((1 / ((k + 3 : ℕ) : ℝ)) / (l k * l (k + 1))) := by ring
    _ ≤ 4 * ((l (k + 1) - l k) / (l k * l (k + 1))) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hdiff (mul_pos (hl k) (hl (k + 1))).le) (by norm_num)
    _ = 4 * (1 / l k - 1 / l (k + 1)) := by
        rw [div_sub_div _ _ (hl k).ne' (hl (k + 1)).ne', one_mul, mul_one]

/-- **Almost-sure RSST generation log-growth law**: under `IsRSST P dPlus D` and
`HasRSSTLogGrowth P dPlus γ`, `log Z_n / log n → γ` in `EReal` `P`-almost surely. -/
theorem ae_tendsto_log_rsstGenSize_div_log {Ω_d : Type*} [MeasurableSpace Ω_d]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ : EReal}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ((Real.log (rsstGenSize (fun k ↦ dPlus k ω) n : ℝ) / Real.log n : ℝ) : EReal))
      atTop (𝓝 γ) := by
  let X : ℕ → Ω_d → ℝ := fun k ω ↦ Real.log (dPlus k ω : ℝ)
  let μ : ℕ → ℝ := fun k ↦ ∫ ω, X k ω ∂P; let C : ℝ := Real.log (D : ℝ)
  have hC_nn : 0 ≤ C := Real.log_nonneg (by exact_mod_cast hRSST.one_le_D)
  have hX_meas : ∀ k, Measurable (X k) :=
    fun k ↦ Real.measurable_log.comp (Measurable.of_discrete.comp (hRSST.measurable k))
  have hX_ae : ∀ k, ∀ᵐ ω ∂P, 0 ≤ X k ω ∧ X k ω ≤ C := fun k ↦ (hRSST.ae_bounds k).mono fun _ h ↦
    ⟨Real.log_nonneg (by exact_mod_cast h.1),
     Real.log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2)⟩
  have hLp : ∀ k, MemLp (X k) 2 P := fun k ↦ MemLp.of_bound (hX_meas k).aestronglyMeasurable C
    ((hX_ae k).mono fun _ ⟨h0, _⟩ ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  have hμ_bounds : ∀ k, 0 ≤ μ k ∧ μ k ≤ C := fun k ↦
    ⟨integral_nonneg_of_ae ((hX_ae k).mono fun _ h ↦ h.1), (integral_mono_ae
      ((hLp k).integrable one_le_two) (integrable_const C) ((hX_ae k).mono fun _ h ↦ h.2)).trans_eq
      (by simp)⟩
  have hvar : ∀ k, variance (X k) P ≤ C * μ k := fun k ↦ by
    rw [variance_eq_sub (hLp k)]
    exact (sub_le_self _ (sq_nonneg _)).trans ((integral_mono_ae (Integrable.of_mem_Icc 0 (C ^ 2)
      ((hX_meas k).pow_const 2).aemeasurable ((hX_ae k).mono fun _ ⟨h0, hC⟩ ↦
        ⟨sq_nonneg _, by nlinarith⟩)) (((hLp k).integrable one_le_two).const_mul C)
      ((hX_ae k).mono fun _ ⟨h0, hC⟩ ↦ by nlinarith)).trans_eq (integral_const_mul C (X k)))
  have hind : iIndepFun X P :=
    hRSST.iIndepFun.comp (fun _ d ↦ Real.log (d : ℝ)) fun _ ↦ .of_discrete
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_Z : ∀ᵐ ω ∂P, ∀ n,
      Real.log (rsstGenSize (fun k ↦ dPlus k ω) n : ℝ) = ∑ k ∈ Finset.range n, X k ω := by
    filter_upwards [hRSST.ae_forall_bounds] with ω hω n
    rw [rsstGenSize_apply, Nat.cast_prod, Real.log_prod fun k _ ↦ by
      exact_mod_cast (show dPlus k ω ≠ 0 by have := (hω k).1; omega)]
  have hrange_Icc : ∀ (f : ℕ → ℝ) (n : ℕ),
      (∑ k ∈ Finset.range n, f k) - ∑ k ∈ Finset.Icc 1 n, f k = f 0 - f n := fun f n ↦ by
    have h1 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hs := Finset.sum_range_succ f n; rw [h1, Finset.sum_insert (by simp)] at hs; linarith
  have hshift_zero : ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n ∧ f n ≤ C) →
      Tendsto (fun n : ℕ ↦ (f 0 - f n) / Real.log n) atTop (𝓝 0) := fun f hf ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x := C)).div_atTop hlog_top)
      (.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 2).mono fun n hn ↦ by
        have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hlp]
        exact div_le_div_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(hf 0).1, (hf n).2], by linarith [(hf 0).2, (hf n).1]⟩)
          hlp.le))
  induction γ using EReal.rec with
  | bot => exact absurd (nonneg_of_hasRSSTLogGrowth hRSST hγ) (by simp)
  | coe g =>
    have hsum_var : Summable (fun k : ℕ ↦ variance (X (k + 2)) P / (Real.log (k + 2)) ^ 2) := by
      refine Summable.of_norm_bounded_eventually_nat
        (summable_one_div_nat_mul_log_sq.mul_left (C * max (g + 1) 0)) ?_
      filter_upwards [(tendsto_add_atTop_nat 2).eventually
        ((EReal.tendsto_coe.mp hγ).eventually (ge_mem_nhds (by linarith : g < g + 1)))] with k hk
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hlp : Real.log ((k + 2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_cast; omega)).ne'
      have hμ_le : μ (k + 2) ≤ max (g + 1) 0 / ((k + 2 : ℕ) : ℝ) :=
        (le_div_iff₀ hk2).mpr ((mul_comm _ _).trans_le (hk.trans (le_max_left _ 0)))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
        show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; rfl]
      exact ((div_le_div_of_nonneg_right ((hvar (k + 2)).trans (mul_le_mul_of_nonneg_left hμ_le
        hC_nn)) (sq_nonneg _)).trans_eq (by field_simp [hk2.ne', hlp]))
    have hae_Icc := ae_tendsto_sum_Icc_sub_integral_div_log_zero_of_iIndepFun
      (fun k _ ↦ hLp k) (hind.precomp Subtype.val_injective) hsum_var
    have hM_lim := EReal.tendsto_coe.mp (tendsto_sum_Icc_div_log_ereal hγ)
    filter_upwards [hlog_Z, hRSST.ae_forall_bounds, hae_Icc] with ω hZ hω hS
    have hhead := hshift_zero (fun k ↦ X k ω) fun k ↦ ⟨Real.log_nonneg (by exact_mod_cast (hω k).1),
      Real.log_le_log (by exact_mod_cast (hω k).1) (by exact_mod_cast (hω k).2)⟩
    have hsum_lim : Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, (X k ω - ∫ ω', X k ω' ∂P)) / Real.log n +
          (∑ k ∈ Finset.Icc 1 n, μ k) / Real.log n + (X 0 ω - X n ω) / Real.log n)
        atTop (𝓝 g) := by simpa only [zero_add, add_zero] using (hS.add hM_lim).add hhead
    refine EReal.tendsto_coe.mpr (hsum_lim.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
      have hsplit := hrange_Icc (fun k ↦ X k ω) n; dsimp only
      rw [hZ n, Finset.sum_sub_distrib, ← add_div, ← add_div]; congr 1; linarith))
  | top =>
    let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, μ k; let b : ℕ → ℝ := fun k ↦ M k + 1
    have hM_div : Tendsto (fun n : ℕ ↦ M n / Real.log n) atTop atTop :=
      ((EReal.tendsto_coe_nhds_top_iff.mp (tendsto_sum_Icc_div_log_ereal hγ)).atTop_add
        ((hshift_zero μ hμ_bounds).congr fun n ↦ by rw [← hrange_Icc μ n])).congr
        fun n ↦ by dsimp only [M]; ring
    have hM_top : Tendsto M atTop atTop := (hM_div.atTop_mul_atTop₀ hlog_top).congr'
      ((eventually_ge_atTop 2).mono fun n hn ↦
        div_mul_cancel₀ (M n) (Real.log_pos (by exact_mod_cast hn)).ne')
    have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ Finset.sum_nonneg fun i _ ↦ (hμ_bounds i).1
    have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ by
      dsimp only [b, M]; rw [Finset.sum_range_succ]; linarith [(hμ_bounds k).1]
    have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp only [b]; linarith [hM_nn k]
    have hsum_var : Summable (fun k : ℕ ↦ variance (X k) P / (b k) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _))
        (fun k ↦ ?_) ((summable_inv_sub_succ hb_pos hb_mono).mul_left (C * (1 + C)))
      have hdiff : b (k + 1) - b k = μ k := by dsimp only [b, M]; rw [Finset.sum_range_succ]; ring
      have hb_le : b (k + 1) ≤ (1 + C) * b k := by
        have : 1 ≤ b k := by dsimp only [b]; linarith [hM_nn k]
        nlinarith [(hμ_bounds k).2]
      have hfrac : μ k / (b k) ^ 2 ≤ (1 + C) * (1 / b k - 1 / b (k + 1)) := by
        rw [one_div, one_div, inv_sub_inv (hb_pos k).ne' (hb_pos (k + 1)).ne', hdiff, sq,
          mul_div_assoc', div_le_div_iff₀ (mul_pos (hb_pos k) (hb_pos k))
            (mul_pos (hb_pos k) (hb_pos (k + 1)))]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le (hb_pos k).le)
          (hμ_bounds k).1).trans_eq (by ring)
      exact (div_le_div_of_nonneg_right (hvar k) (sq_nonneg _)).trans
        ((mul_div_assoc C (μ k) ((b k) ^ 2) ▸ mul_le_mul_of_nonneg_left hfrac hC_nn).trans_eq
          (mul_assoc C (1 + C) _).symm)
    filter_upwards [hlog_Z, ae_tendsto_sum_sub_integral_div_zero_of_iIndepFun
      hLp hind hb_mono hb_pos (hM_top.atTop_add tendsto_const_nhds) hsum_var] with ω hZ hS
    have hS_lim : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) / b n *
        (1 + 1 / M n) + 1) atTop (𝓝 1) := by
      simpa using (hS.mul ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM_top))).add_const 1
    have hSM : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, X k ω) / M n) atTop (𝓝 1) :=
      hS_lim.congr' ((hM_top.eventually_gt_atTop 0).mono fun n hp ↦ by
        have hs : ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P) =
            (∑ k ∈ Finset.range n, X k ω) - M n := by simp [M, μ, Finset.sum_sub_distrib]
        dsimp only [b] at *; rw [hs]; field_simp [(hb_pos n).ne', hp.ne']; ring)
    exact EReal.tendsto_coe_nhds_top_iff.mpr ((hSM.pos_mul_atTop zero_lt_one hM_div).congr'
      ((hM_top.eventually_gt_atTop 0).mono fun n hp ↦ by
        dsimp only; rw [hZ n, div_mul_div_cancel₀ hp.ne']))

end RSSTGrowth

/-! ### 2. Canonical level enumeration and RSST conductance networks -/
section RSSTNetwork

/-- Canonical 0-indexed mixed-radix enumeration of a vertex word `v : List ℕ`. -/
def rsstMixedRadix (deg : ℕ → ℕ) (v : List ℕ) : ℕ :=
  (v.foldl (fun p a ↦ (p.1 + 1, p.2 * deg p.1 + a)) (0, 0)).2
/-- Definitional unfolding of `rsstMixedRadix`. -/
theorem rsstMixedRadix_def (deg : ℕ → ℕ) (v : List ℕ) : rsstMixedRadix deg v =
    (v.foldl (fun p a ↦ (p.1 + 1, p.2 * deg p.1 + a)) (0, 0)).2 := by rfl
/-- At `[]`, `rsstMixedRadix deg [] = 0`. -/
@[simp, grind =] theorem rsstMixedRadix_nil (deg : ℕ → ℕ) : rsstMixedRadix deg [] = 0 := by rfl

private lemma rsstMixedRadix_foldl_fst (deg : ℕ → ℕ) (u : List ℕ) (s : ℕ × ℕ) :
    (u.foldl (fun p a ↦ (p.1 + 1, p.2 * deg p.1 + a)) s).1 = s.1 + u.length := by
  induction u generalizing s with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, List.length_cons, ih]; omega

/-- Snoc recurrence `rsstMixedRadix deg (u ++ [j]) = rsstMixedRadix deg u * deg u.length + j`. -/
@[simp, grind =] theorem rsstMixedRadix_snoc (deg : ℕ → ℕ) (u : List ℕ) (j : ℕ) :
    rsstMixedRadix deg (u ++ [j]) = rsstMixedRadix deg u * deg u.length + j := by
  rw [rsstMixedRadix, List.foldl_append, List.foldl_cons, List.foldl_nil,
    rsstMixedRadix_foldl_fst, zero_add]; rfl

/-- Canonical 1-indexed level enumeration `rsstLevelIndex deg v = rsstMixedRadix deg v + 1`. -/
def rsstLevelIndex (deg : ℕ → ℕ) (v : List ℕ) : ℕ := rsstMixedRadix deg v + 1
/-- Function-level unfolding of `rsstLevelIndex`. -/
theorem rsstLevelIndex_def (deg : ℕ → ℕ) :
    rsstLevelIndex deg = fun v ↦ rsstMixedRadix deg v + 1 := by rfl
/-- Pointwise evaluation of `rsstLevelIndex`. -/
@[simp, grind =] theorem rsstLevelIndex_apply (deg : ℕ → ℕ) (v : List ℕ) :
    rsstLevelIndex deg v = rsstMixedRadix deg v + 1 := by rfl

private lemma rsstMixedRadix_lt_rsstGenSize (deg : ℕ → ℕ) :
    ∀ l : List ℕ, (∀ i (hi : i < l.length), l[i] < deg i) →
      rsstMixedRadix deg l < rsstGenSize deg l.length := fun l ↦ by
  refine List.reverseRecOn l (fun _ ↦ by simp) fun u j ih hu ↦ ?_
  have hu' : ∀ i (hi : i < u.length), u[i] < deg i := fun i hi ↦ by
    have h := hu i (by simp; omega); rwa [List.getElem_append_left hi] at h
  have hj : j < deg u.length := by simpa using hu u.length (by simp)
  rw [rsstMixedRadix_snoc, List.length_append, List.length_singleton, rsstGenSize_succ]
  exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul_right _ (ih hu'))

/-- For `v : SphericallySymmetricVertex deg`, `rsstLevelIndex deg v.1 ∈ Icc 1 (Z_{|v|})`. -/
theorem rsstLevelIndex_mem_Icc (deg : ℕ → ℕ) (v : SphericallySymmetricVertex deg) :
    rsstLevelIndex deg v.1 ∈ Finset.Icc 1 (rsstGenSize deg v.1.length) :=
  Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, rsstMixedRadix_lt_rsstGenSize deg v.1 v.2⟩

/-- `rsstLevelIndex deg` is injective on vertices of depth `k`. -/
theorem rsstLevelIndex_injOn_level (deg : ℕ → ℕ) (k : ℕ) :
    Set.InjOn (fun v : SphericallySymmetricVertex deg ↦ rsstLevelIndex deg v.1)
      {v | v.1.length = k} := by
  induction k with
  | zero =>
    intro u hu v hv _
    exact Subtype.ext
      ((List.eq_nil_of_length_eq_zero hu).trans (List.eq_nil_of_length_eq_zero hv).symm)
  | succ m ih =>
    intro u hu v hv heq
    have hne : ∀ x : SphericallySymmetricVertex deg, x.1.length = m + 1 → x ≠ .root deg :=
      fun x hx h0 ↦ by simp [h0] at hx
    obtain ⟨ju, hju, hu_eq⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne u hu, rfl⟩
    obtain ⟨jv, hjv, hv_eq⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne v hv, rfl⟩
    have hu' : u.1.length = m + 1 := hu; have hv' : v.1.length = m + 1 := hv
    have hpu : u.parent.1.length = m := by simp [hu']
    have hpv : v.parent.1.length = m := by simp [hv']
    have hmeq : rsstMixedRadix deg u.parent.1 * deg m + ju =
        rsstMixedRadix deg v.parent.1 * deg m + jv := by
      have h1 : rsstMixedRadix deg u.1 = rsstMixedRadix deg v.1 := by
        dsimp only at heq; rw [rsstLevelIndex_apply, rsstLevelIndex_apply] at heq; omega
      rw [hu_eq, hv_eq, SphericallySymmetricVertex.snoc_val, SphericallySymmetricVertex.snoc_val,
        rsstMixedRadix_snoc, rsstMixedRadix_snoc, hpu, hpv] at h1; exact h1
    have hp_eq : rsstMixedRadix deg u.parent.1 = rsstMixedRadix deg v.parent.1 := by
      have hju' : ju < deg m := hpu ▸ hju; have hjv' : jv < deg m := hpv ▸ hjv
      by_contra hnp; rcases lt_or_gt_of_ne hnp with h | h <;> nlinarith
    have hj_eq : ju = jv := by rw [hp_eq] at hmeq; omega
    have hp_v := ih hpu hpv (by simp only [rsstLevelIndex_apply, hp_eq])
    exact Subtype.ext (by
      rw [hu_eq, hv_eq, SphericallySymmetricVertex.snoc_val, SphericallySymmetricVertex.snoc_val,
        congrArg Subtype.val hp_v, hj_eq])

/-- `rsstLevelIndex deg` maps `levelFinset (.root deg) k` bijectively onto `Icc 1 (Z_k)`. -/
theorem rsstLevelIndex_image_levelFinset (deg : ℕ → ℕ) (k : ℕ) :
    ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k).image
        (fun v ↦ rsstLevelIndex deg v.1) = Finset.Icc 1 (rsstGenSize deg k) := by
  classical
  have hlen : ∀ v ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k,
      v.1.length = k := fun v hv ↦ by
    simpa [dist_root_sphericallySymmetricTree] using
      (isTree_sphericallySymmetricTree deg).mem_levelFinset_iff.mp hv
  refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ ↦ ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hℓ; exact hlen v hv ▸ rsstLevelIndex_mem_Icc deg v
  · rw [Finset.card_image_of_injOn (fun u hu v hv heq ↦
        rsstLevelIndex_injOn_level deg k (hlen u hu) (hlen v hv) heq),
      card_levelFinset_sphericallySymmetricTree_eq_rsstGenSize, Nat.card_Icc]; omega

/-- The spine vertex `List.replicate k 0` always has canonical level index `1`. -/
theorem rsstLevelIndex_replicate_zero (deg : ℕ → ℕ) (k : ℕ) :
    rsstLevelIndex deg (List.replicate k 0) = 1 := by
  suffices h : rsstMixedRadix deg (List.replicate k 0) = 0 by simp [h]
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', rsstMixedRadix_snoc, ih, zero_mul, zero_add]

private lemma length_parent_lt {deg : ℕ → ℕ} {v : SphericallySymmetricVertex deg}
    (hv : v ≠ .root deg) : v.parent.1.length < v.1.length := by
  have := List.length_pos_of_ne_nil fun h ↦ hv (Subtype.ext h); simp; omega

private lemma not_parent_and_child {deg : ℕ → ℕ} {u v : SphericallySymmetricVertex deg}
    (huv : v ≠ .root deg ∧ v.parent = u) : ¬ (u ≠ .root deg ∧ u.parent = v) := fun ⟨hu, hp⟩ ↦ by
  have h1 := length_parent_lt huv.1; have h2 := length_parent_lt hu
  rw [huv.2] at h1; rw [hp] at h2; omega

private def treeEdgeFn {deg : ℕ → ℕ} {α : Type*} [Zero α] (neg : α → α)
    (f : SphericallySymmetricVertex deg → α) (u v : SphericallySymmetricVertex deg) : α :=
  if v ≠ .root deg ∧ v.parent = u then f v
  else if u ≠ .root deg ∧ u.parent = v then neg (f u) else 0

private def rsstWeight (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (v : SphericallySymmetricVertex deg) : ℝ≥0 := w v.1.length (rsstLevelIndex deg v.1)

private lemma treeEdgeFn_flip {deg : ℕ → ℕ} {α : Type*} [Zero α] (neg : α → α)
    (h0 : neg 0 = 0) (hinv : ∀ a, neg (neg a) = a)
    (f : SphericallySymmetricVertex deg → α) (u v : SphericallySymmetricVertex deg) :
    treeEdgeFn neg f u v = neg (treeEdgeFn neg f v u) := by
  dsimp only [treeEdgeFn]; by_cases huv : v ≠ .root deg ∧ v.parent = u
  · simp [huv, not_parent_and_child huv, hinv]
  · by_cases hvu : u ≠ .root deg ∧ u.parent = v <;> simp [huv, hvu, h0]

private lemma treeEdgeFn_supp_le {deg : ℕ → ℕ} (f : SphericallySymmetricVertex deg → ℝ≥0)
    {u v : SphericallySymmetricVertex deg} (hpos : 0 < treeEdgeFn id f u v) :
    (sphericallySymmetricTree deg).Adj u v := by
  dsimp only [treeEdgeFn] at hpos; split_ifs at hpos with huv hvu
  · exact sphericallySymmetricTree_adj.mpr
      (Or.inl (SphericallySymmetricVertex.eq_snoc_parent_iff.mpr huv))
  · exact sphericallySymmetricTree_adj.mpr
      (Or.inr (SphericallySymmetricVertex.eq_snoc_parent_iff.mpr hvu))
  · exact absurd hpos (lt_irrefl 0)

private lemma treeEdgeFn_isLocallyFinite {deg : ℕ → ℕ}
    (f : SphericallySymmetricVertex deg → ℝ≥0) : IsLocallyFiniteConductance (treeEdgeFn id f) :=
  isLocallyFiniteConductance_iff.mpr
    ⟨isConductanceNetwork_iff.mpr (treeEdgeFn_flip id rfl (fun _ ↦ rfl) f), fun u ↦
      ((sphericallySymmetricTree deg).neighborFinset u).finite_toSet.subset fun _ hv ↦ by
        simpa using treeEdgeFn_supp_le f (lt_of_le_of_ne bot_le (Ne.symm hv))⟩

private lemma treeEdgeFn_snoc {deg : ℕ → ℕ} {α : Type*} [Zero α] (neg : α → α)
    (f : SphericallySymmetricVertex deg → α) (u : SphericallySymmetricVertex deg)
    (j : ℕ) (hj : j < deg u.1.length) :
    treeEdgeFn neg f u (u.snoc j hj) = f (u.snoc j hj) :=
  ite_eq_left_iff.mpr
    fun h ↦ absurd (SphericallySymmetricVertex.eq_snoc_parent_iff.mp ⟨j, hj, rfl⟩) h

private lemma treeEdgeFn_parent {deg : ℕ → ℕ} {α : Type*} [Zero α] (neg : α → α)
    (f : SphericallySymmetricVertex deg → α) {v : SphericallySymmetricVertex deg}
    (hv : v ≠ .root deg) : treeEdgeFn neg f v.parent v = f v :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hv, rfl⟩ h

/-- Edge conductance network on `sphericallySymmetricTree deg` assigning weight `w k ℓ` to the
`ℓ`-th edge in cutset `k = v.1.length` (`ℓ = rsstLevelIndex deg v.1`). -/
def rsstConductance (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : SphericallySymmetricVertex deg) : ℝ≥0 :=
  if v ≠ .root deg ∧ v.parent = u then w v.1.length (rsstLevelIndex deg v.1)
  else if u ≠ .root deg ∧ u.parent = v then w u.1.length (rsstLevelIndex deg u.1) else 0
/-- Function-level unfolding of `rsstConductance`. -/
theorem rsstConductance_def (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    rsstConductance deg w = fun u v ↦
      if v ≠ .root deg ∧ v.parent = u then w v.1.length (rsstLevelIndex deg v.1)
      else if u ≠ .root deg ∧ u.parent = v then w u.1.length (rsstLevelIndex deg u.1)
      else 0 := by rfl
/-- Pointwise evaluation of `rsstConductance`. -/
@[simp, grind =] theorem rsstConductance_apply (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : SphericallySymmetricVertex deg) : rsstConductance deg w u v =
      if v ≠ .root deg ∧ v.parent = u then w v.1.length (rsstLevelIndex deg v.1)
      else if u ≠ .root deg ∧ u.parent = v then w u.1.length (rsstLevelIndex deg u.1)
      else 0 := by rfl
/-- Symmetry of `rsstConductance`. -/
theorem isConductanceNetwork_rsst (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    IsConductanceNetwork (rsstConductance deg w) :=
  isConductanceNetwork_iff.mpr (treeEdgeFn_flip id rfl (fun _ ↦ rfl) (rsstWeight deg w))
/-- Positive `rsstConductance` pairs are edges of `sphericallySymmetricTree deg`. -/
theorem rsstConductance_supp_le (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    {u v : SphericallySymmetricVertex deg} (hpos : 0 < rsstConductance deg w u v) :
    (sphericallySymmetricTree deg).Adj u v := treeEdgeFn_supp_le (rsstWeight deg w) hpos
/-- `rsstConductance deg w` is always locally finite. -/
theorem isLocallyFiniteConductance_rsst (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (rsstConductance deg w) :=
  treeEdgeFn_isLocallyFinite (rsstWeight deg w)

/-- When `0 < w k ℓ` for all `k ≥ 1`, `1 ≤ ℓ ≤ Z_k`, the support graph is connected. -/
theorem connected_conductanceSupportGraph_rsst (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (hw : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), 0 < w k ℓ) :
    (conductanceSupportGraph (rsstConductance deg w)).Connected := by
  refine (isTree_sphericallySymmetricTree deg).connected.mono fun u v hadj ↦
    (conductanceSupportGraph_adj _ u v).mpr ⟨hadj.ne, Or.inl ?_⟩
  rcases sphericallySymmetricTree_adj.mp hadj with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · change 0 < treeEdgeFn id (rsstWeight deg w) u (u.snoc j hj)
    rw [treeEdgeFn_snoc]; exact hw _ (by simp) _ (rsstLevelIndex_mem_Icc deg _)
  · rw [(isConductanceNetwork_rsst deg w).symm]
    change 0 < treeEdgeFn id (rsstWeight deg w) v (v.snoc j hj)
    rw [treeEdgeFn_snoc]; exact hw _ (by simp) _ (rsstLevelIndex_mem_Icc deg _)

/-- Exact level-cut conductance identity: `levelCutConductance` at depth `k` equals
`∑_{ℓ=1}^{Z_{k+1}} w_{k+1, ℓ}`. -/
theorem levelCutConductance_rsst (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (k : ℕ) :
    levelCutConductance (isTree_sphericallySymmetricTree deg) (.root deg)
        (rsstConductance deg w) k =
      ∑ ℓ ∈ Finset.Icc 1 (rsstGenSize deg (k + 1)), (w (k + 1) ℓ : ℝ) := by
  classical
  let hT := isTree_sphericallySymmetricTree deg; rw [levelCutConductance_apply]
  have hinner : ∀ u ∈ hT.levelFinset (.root deg) k,
      ∑ v ∈ hT.childrenFinset (.root deg) u, (rsstConductance deg w u v : ℝ) =
        ∑ v ∈ hT.childrenFinset (.root deg) u, (w (k + 1) (rsstLevelIndex deg v.1) : ℝ) := by
    intro u hu; refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := (isChild_sphericallySymmetricTree_iff deg).mp
      (hT.mem_childrenFinset_iff.mp hv)
    have hulen : u.1.length = k := by
      simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hu
    have hstep : rsstConductance deg w u (u.snoc j hj) = rsstWeight deg w (u.snoc j hj) :=
      treeEdgeFn_snoc id (rsstWeight deg w) u j hj
    rw [hstep]; simp [rsstWeight, hulen]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion fun u₁ _ u₂ _ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne
      ((hT.mem_childrenFinset_iff.mp hv₁).unique_parent (hT.mem_childrenFinset_iff.mp hv₂)),
    ← hT.levelFinset_succ_eq_biUnion_childrenFinset]
  have hinj : Set.InjOn (fun v : SphericallySymmetricVertex deg ↦ rsstLevelIndex deg v.1)
      (hT.levelFinset (.root deg) (k + 1) : Set _) := fun u hu v hv heq ↦
    rsstLevelIndex_injOn_level deg (k + 1)
      (by simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hu)
      (by simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hv) heq
  rw [← rsstLevelIndex_image_levelFinset deg (k + 1), Finset.sum_image (by simpa using hinj)]

/-- Valid vertex predicate `{l : List ℕ | ∀ i < l.length, l[i] < deg i}` inside `List ℕ`. -/
@[expose] def rsstValidSet (deg : ℕ → ℕ) : Set (List ℕ) :=
  {l : List ℕ | ∀ i (hi : i < l.length), l[i] < deg i}
/-- Definitional unfolding of `rsstValidSet`. -/
theorem rsstValidSet_def (deg : ℕ → ℕ) :
    rsstValidSet deg = {l : List ℕ | ∀ i (hi : i < l.length), l[i] < deg i} := by rfl
/-- Membership characterization for `rsstValidSet`. -/
@[simp, grind =] theorem mem_rsstValidSet_iff (deg : ℕ → ℕ) (l : List ℕ) :
    l ∈ rsstValidSet deg ↔ ∀ i (hi : i < l.length), l[i] < deg i := by exact Iff.rfl

/-- Ambient `List ℕ` conductance extending `rsstConductance` by `0` outside `rsstValidSet deg`. -/
noncomputable def rsstAmbientConductance (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : List ℕ) : ℝ≥0 := by
  classical
  exact if u ∈ rsstValidSet deg ∧ v ∈ rsstValidSet deg then
    if v ≠ [] ∧ v.dropLast = u then w v.length (rsstLevelIndex deg v)
    else if u ≠ [] ∧ u.dropLast = v then w u.length (rsstLevelIndex deg u) else 0 else 0
/-- Function-level unfolding of `rsstAmbientConductance`. -/
theorem rsstAmbientConductance_def (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    rsstAmbientConductance deg w = fun u v ↦ by
      classical
      exact if u ∈ rsstValidSet deg ∧ v ∈ rsstValidSet deg then
        if v ≠ [] ∧ v.dropLast = u then w v.length (rsstLevelIndex deg v)
        else if u ≠ [] ∧ u.dropLast = v then w u.length (rsstLevelIndex deg u) else 0 else 0 := by
  rfl
/-- Vanishing of `rsstAmbientConductance` outside `rsstValidSet deg`. -/
theorem rsstAmbientConductance_eq_zero_of_notMem (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    {u v : List ℕ} (h : u ∉ rsstValidSet deg ∨ v ∉ rsstValidSet deg) :
    rsstAmbientConductance deg w u v = 0 := by
  classical
  rw [rsstAmbientConductance]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm (not_and_or.mpr h)

/-- Restricting `rsstAmbientConductance` to `rsstValidSet deg` recovers `rsstConductance`. -/
theorem restrictConductance_rsstAmbientConductance (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    restrictConductance (rsstValidSet deg) (rsstAmbientConductance deg w) =
      rsstConductance deg w := by
  classical
  funext u v; rw [restrictConductance_apply]
  let u' : SphericallySymmetricVertex deg := ⟨u.1, u.2⟩
  let v' : SphericallySymmetricVertex deg := ⟨v.1, v.2⟩
  change rsstAmbientConductance deg w u'.1 v'.1 = rsstConductance deg w u' v'
  rw [rsstAmbientConductance, rsstConductance_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨u'.2, v'.2⟩ h]
  have hiff : ∀ a b : SphericallySymmetricVertex deg,
      (b.1 ≠ [] ∧ b.1.dropLast = a.1) ↔ (b ≠ .root deg ∧ b.parent = a) :=
    fun _ _ ↦ by simp [Subtype.ext_iff]
  by_cases h1 : v' ≠ .root deg ∧ v'.parent = u'
  · simp [h1, (hiff u' v').mpr h1]
  · by_cases h2 : u' ≠ .root deg ∧ u'.parent = v' <;> simp [h1, h2, hiff u' v', hiff v' u']

/-- `rsstAmbientConductance deg w` is locally finite on `List ℕ`. -/
theorem isLocallyFiniteConductance_rsstAmbient (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (rsstAmbientConductance deg w) := by
  have hsub : ∀ {u v : List ℕ} (hu : u ∈ rsstValidSet deg) (hv : v ∈ rsstValidSet deg),
      rsstAmbientConductance deg w u v = rsstConductance deg w ⟨u, hu⟩ ⟨v, hv⟩ :=
    fun {u v} hu hv ↦ by
      have h := congrFun
        (congrFun (restrictConductance_rsstAmbientConductance deg w) ⟨u, hu⟩) ⟨v, hv⟩
      rw [restrictConductance_apply] at h; exact h
  refine isLocallyFiniteConductance_iff.mpr ⟨isConductanceNetwork_iff.mpr fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu : u ∈ rsstValidSet deg <;> by_cases hv : v ∈ rsstValidSet deg
    · rw [hsub hu hv, hsub hv hu, (isConductanceNetwork_rsst deg w).symm]
    all_goals simp [rsstAmbientConductance_eq_zero_of_notMem, hu, hv]
  · by_cases hu : u ∈ rsstValidSet deg
    · refine (((isLocallyFiniteConductance_rsst deg w).finite_support ⟨u, hu⟩).image
        Subtype.val).subset fun v hv ↦ ?_
      have hvv : v ∈ rsstValidSet deg := by
        by_contra hnot; exact hv (rsstAmbientConductance_eq_zero_of_notMem deg w (Or.inr hnot))
      exact ⟨⟨v, hvv⟩, by rwa [Function.mem_support, ← hsub hu hvv], rfl⟩
    · simp [Function.support, rsstAmbientConductance_eq_zero_of_notMem deg w (Or.inl hu)]

private lemma measurable_rsstMixedRadix_foldl {Ω : Type*} [MeasurableSpace Ω]
    {deg : Ω → ℕ → ℕ} (hdeg : ∀ n, Measurable (fun ω ↦ deg ω n)) :
    ∀ (t : List ℕ) (i : ℕ) (acc : Ω → ℕ), Measurable acc →
      Measurable (fun ω ↦ (t.foldl (fun p a ↦ (p.1 + 1, p.2 * deg ω p.1 + a)) (i, acc ω)).2)
  | [], _, _, hacc => hacc
  | a :: t, i, acc, hacc => measurable_rsstMixedRadix_foldl hdeg t (i + 1)
      (fun ω ↦ acc ω * deg ω i + a) ((hacc.mul (hdeg i)).add_const a)

/-- Measurability of the ambient RSST conductance kernel with respect to random branching degrees
`deg ω` and random cutset weights `w ω`. -/
theorem measurable_rsstAmbientConductance {Ω : Type*} [MeasurableSpace Ω]
    {deg : Ω → ℕ → ℕ} {w : Ω → ℕ → ℕ → ℝ≥0}
    (hdeg : ∀ n, Measurable (fun ω ↦ deg ω n)) (hw : ∀ k ℓ, Measurable (fun ω ↦ w ω k ℓ))
    (u v : List ℕ) : Measurable (fun ω ↦ rsstAmbientConductance (deg ω) (w ω) u v) := by
  classical
  have hvalid : ∀ l : List ℕ, MeasurableSet {ω | l ∈ rsstValidSet (deg ω)} := fun l ↦ by
    rw [show {ω | l ∈ rsstValidSet (deg ω)} = ⋂ i : Fin l.length, {ω | l[i.1] < deg ω i.1} by
      ext ω; simp only [Set.mem_ofPred_eq, mem_rsstValidSet_iff, Set.mem_iInter]
      exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩]
    exact .iInter fun i ↦ (hdeg i.1) (.of_discrete (s := {d : ℕ | l[i.1] < d}))
  let g (x y : List ℕ) : Ω → ℝ≥0 := fun ω ↦
    if x ∈ rsstValidSet (deg ω) ∧ y ∈ rsstValidSet (deg ω) then
      w ω y.length (rsstLevelIndex (deg ω) y) else 0
  have hg : ∀ x y : List ℕ, Measurable (g x y) := fun x y ↦
    .ite ((hvalid x).inter (hvalid y)) (fun s hs ↦ by
      let ℓ : Ω → ℕ := fun ω ↦ rsstLevelIndex (deg ω) y
      have hℓ : Measurable ℓ :=
        (measurable_rsstMixedRadix_foldl hdeg y 0 (fun _ ↦ 0) measurable_const).add_const 1
      rw [show (fun ω ↦ w ω y.length (ℓ ω)) ⁻¹' s =
          ⋃ j : ℕ, ℓ ⁻¹' {j} ∩ (fun ω ↦ w ω y.length j) ⁻¹' s by ext ω; simp]
      exact .iUnion fun j ↦ (hℓ (measurableSet_singleton j)).inter ((hw y.length j) hs))
      measurable_const
  by_cases hvu : v ≠ [] ∧ v.dropLast = u
  · rw [show (fun ω ↦ rsstAmbientConductance (deg ω) (w ω) u v) = g u v from
      funext fun ω ↦ by simp [rsstAmbientConductance, g, hvu]]; exact hg u v
  · by_cases huv : u ≠ [] ∧ u.dropLast = v
    · rw [show (fun ω ↦ rsstAmbientConductance (deg ω) (w ω) u v) = g v u from
        funext fun ω ↦ by simp [rsstAmbientConductance, g, hvu, huv, and_comm]]; exact hg v u
    · rw [show (fun ω ↦ rsstAmbientConductance (deg ω) (w ω) u v) = fun _ ↦ 0 from
        funext fun ω ↦ by simp [rsstAmbientConductance, hvu, huv]]; exact measurable_const

end RSSTNetwork

/-! ### 3. Trimmed tree `T*`, exact resistance `\label{eq2}`, and transience -/
section TrimmedTreeTransience

private def trimmedWeight (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ) (wLow : ℕ → ℝ≥0)
    (v : SphericallySymmetricVertex deg) : ℝ≥0 :=
  if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then w v.1.length 1 else 0
  else if List.replicate n₀ 0 <+: v.1 then wLow v.1.length else 0

private noncomputable def trimmedFlowVal (deg : ℕ → ℕ) (n₀ : ℕ)
    (v : SphericallySymmetricVertex deg) : ℝ :=
  if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then 1 else 0
  else if List.replicate n₀ 0 <+: v.1 then
    (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg v.1.length : ℝ) else 0

/-- Conductance network of the trimmed tree `T*` (`main__1_.tex` lines 300–305). -/
def rsstTrimmedConductance (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ)
    (wLow : ℕ → ℝ≥0) (u v : SphericallySymmetricVertex deg) : ℝ≥0 :=
  if v ≠ .root deg ∧ v.parent = u then
    if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then w v.1.length 1 else 0
    else if List.replicate n₀ 0 <+: v.1 then wLow v.1.length else 0
  else if u ≠ .root deg ∧ u.parent = v then
    if u.1.length ≤ n₀ then if u.1 = List.replicate u.1.length 0 then w u.1.length 1 else 0
    else if List.replicate n₀ 0 <+: u.1 then wLow u.1.length else 0
  else 0
/-- Function-level unfolding of `rsstTrimmedConductance`. -/
theorem rsstTrimmedConductance_def (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ) (wLow : ℕ → ℝ≥0) :
    rsstTrimmedConductance deg w n₀ wLow = fun u v ↦
      if v ≠ .root deg ∧ v.parent = u then
        if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then w v.1.length 1 else 0
        else if List.replicate n₀ 0 <+: v.1 then wLow v.1.length else 0
      else if u ≠ .root deg ∧ u.parent = v then
        if u.1.length ≤ n₀ then if u.1 = List.replicate u.1.length 0 then w u.1.length 1 else 0
        else if List.replicate n₀ 0 <+: u.1 then wLow u.1.length else 0
      else 0 := by rfl
/-- Pointwise evaluation of `rsstTrimmedConductance`. -/
@[simp, grind =] theorem rsstTrimmedConductance_apply (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (n₀ : ℕ) (wLow : ℕ → ℝ≥0) (u v : SphericallySymmetricVertex deg) :
    rsstTrimmedConductance deg w n₀ wLow u v =
      if v ≠ .root deg ∧ v.parent = u then
        if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then w v.1.length 1 else 0
        else if List.replicate n₀ 0 <+: v.1 then wLow v.1.length else 0
      else if u ≠ .root deg ∧ u.parent = v then
        if u.1.length ≤ n₀ then if u.1 = List.replicate u.1.length 0 then w u.1.length 1 else 0
        else if List.replicate n₀ 0 <+: u.1 then wLow u.1.length else 0
      else 0 := by rfl
/-- Symmetry of `rsstTrimmedConductance`. -/
theorem isConductanceNetwork_rsstTrimmed (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ)
    (wLow : ℕ → ℝ≥0) : IsConductanceNetwork (rsstTrimmedConductance deg w n₀ wLow) :=
  isConductanceNetwork_iff.mpr (treeEdgeFn_flip id rfl (fun _ ↦ rfl) (trimmedWeight deg w n₀ wLow))

/-- Pointwise Rayleigh comparison `rsstTrimmedConductance ≤ rsstConductance`. -/
theorem rsstTrimmedConductance_le (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ)
    (wLow : ℕ → ℝ≥0) (hlow : ∀ k > n₀, ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), wLow k ≤ w k ℓ)
    (u v : SphericallySymmetricVertex deg) :
    rsstTrimmedConductance deg w n₀ wLow u v ≤ rsstConductance deg w u v := by
  have hpt : ∀ x : SphericallySymmetricVertex deg,
      trimmedWeight deg w n₀ wLow x ≤ rsstWeight deg w x := fun x ↦ by
    dsimp only [trimmedWeight, rsstWeight]; split_ifs with hlen hsp _
    · rw [hsp, rsstLevelIndex_replicate_zero]
    · exact bot_le
    · exact hlow x.1.length (Nat.lt_of_not_ge hlen) _ (rsstLevelIndex_mem_Icc deg x)
    · exact bot_le
  change treeEdgeFn id (trimmedWeight deg w n₀ wLow) u v ≤ treeEdgeFn id (rsstWeight deg w) u v
  dsimp only [treeEdgeFn]; split_ifs <;> [exact hpt v; exact hpt u; exact le_rfl]

/-- `rsstTrimmedConductance` is locally finite. -/
theorem isLocallyFiniteConductance_rsstTrimmed (deg : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ)
    (wLow : ℕ → ℝ≥0) : IsLocallyFiniteConductance (rsstTrimmedConductance deg w n₀ wLow) :=
  treeEdgeFn_isLocallyFinite (trimmedWeight deg w n₀ wLow)

/-- Canonical uniform unit flow from `.root deg` to infinity on `T*`. -/
noncomputable def rsstTrimmedFlow (deg : ℕ → ℕ) (n₀ : ℕ)
    (u v : SphericallySymmetricVertex deg) : ℝ :=
  if v ≠ .root deg ∧ v.parent = u then
    if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then 1 else 0
    else if List.replicate n₀ 0 <+: v.1 then
      (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg v.1.length : ℝ) else 0
  else if u ≠ .root deg ∧ u.parent = v then
    -(if u.1.length ≤ n₀ then if u.1 = List.replicate u.1.length 0 then 1 else 0
      else if List.replicate n₀ 0 <+: u.1 then
        (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg u.1.length : ℝ) else 0)
  else 0
/-- Function-level unfolding of `rsstTrimmedFlow`. -/
theorem rsstTrimmedFlow_def (deg : ℕ → ℕ) (n₀ : ℕ) :
    rsstTrimmedFlow deg n₀ = fun u v ↦
      if v ≠ .root deg ∧ v.parent = u then
        if v.1.length ≤ n₀ then if v.1 = List.replicate v.1.length 0 then 1 else 0
        else if List.replicate n₀ 0 <+: v.1 then
          (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg v.1.length : ℝ) else 0
      else if u ≠ .root deg ∧ u.parent = v then
        -(if u.1.length ≤ n₀ then if u.1 = List.replicate u.1.length 0 then 1 else 0
          else if List.replicate n₀ 0 <+: u.1 then
            (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg u.1.length : ℝ) else 0)
      else 0 := by rfl
/-- Pointwise evaluation of `rsstTrimmedFlow` along a parent-to-child edge `u → u.snoc j hj`. -/
@[simp, grind =] theorem rsstTrimmedFlow_snoc (deg : ℕ → ℕ) (n₀ : ℕ)
    (u : SphericallySymmetricVertex deg) (j : ℕ) (hj : j < deg u.1.length) :
    rsstTrimmedFlow deg n₀ u (u.snoc j hj) =
      if u.1.length + 1 ≤ n₀ then
        if u.1 ++ [j] = List.replicate (u.1.length + 1) 0 then 1 else 0
      else if List.replicate n₀ 0 <+: u.1 ++ [j] then
        (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg (u.1.length + 1) : ℝ) else 0 := by
  change treeEdgeFn Neg.neg (trimmedFlowVal deg n₀) u (u.snoc j hj) = _
  rw [treeEdgeFn_snoc]; simp [trimmedFlowVal]
/-- Antisymmetry of `rsstTrimmedFlow`. -/
theorem rsstTrimmedFlow_antisymm (deg : ℕ → ℕ) (n₀ : ℕ)
    (u v : SphericallySymmetricVertex deg) :
    rsstTrimmedFlow deg n₀ u v = -rsstTrimmedFlow deg n₀ v u :=
  treeEdgeFn_flip Neg.neg neg_zero neg_neg (trimmedFlowVal deg n₀) u v

private lemma rsstTrimmedFlow_sum_children {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    (n₀ : ℕ) (x : SphericallySymmetricVertex deg) :
    ∑ y ∈ (isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) x,
        rsstTrimmedFlow deg n₀ x y =
      if x = .root deg then 1 else trimmedFlowVal deg n₀ x := by
  classical
  let hT := isTree_sphericallySymmetricTree deg; set k : ℕ := x.1.length
  by_cases hk_lt : k < n₀
  · have hrhs : (if x = .root deg then 1 else trimmedFlowVal deg n₀ x) =
        if x.1 = List.replicate k 0 then 1 else 0 := by
      by_cases hx : x = .root deg <;> simp [hx, trimmedFlowVal, hk_lt.le, k]
    have hsnoc_sp : ∀ j, x.1 ++ [j] = List.replicate (k + 1) 0 ↔
        x.1 = List.replicate k 0 ∧ j = 0 := fun j ↦ by
      rw [List.replicate_succ']
      exact ⟨fun h ↦ by have := List.append_inj h (by simp [k]); simp_all,
        fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
    have hch : ∀ y ∈ hT.childrenFinset (.root deg) x, rsstTrimmedFlow deg n₀ x y =
        if x.1 = List.replicate k 0 ∧ y = x.snoc 0 (hdeg k) then 1 else 0 := fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := (isChild_sphericallySymmetricTree_iff deg).mp
        (hT.mem_childrenFinset_iff.mp hy)
      rw [rsstTrimmedFlow_snoc, ite_eq_left_iff.mpr fun h ↦ absurd (show k + 1 ≤ n₀ from hk_lt) h]
      simp only [k, hsnoc_sp, Subtype.ext_iff, SphericallySymmetricVertex.snoc_val,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [Finset.sum_congr rfl hch, hrhs]; by_cases hsp : x.1 = List.replicate k 0
    · have hy0 : x.snoc 0 (hdeg k) ∈ hT.childrenFinset (.root deg) x :=
        hT.mem_childrenFinset_iff.mpr ((isChild_sphericallySymmetricTree_iff deg).mpr
          ⟨0, hdeg k, rfl⟩)
      simp [hsp, hy0]
    · simp [hsp]
  · have hge : n₀ ≤ k := Nat.not_lt.mp hk_lt
    have hrhs : (if x = .root deg then 1 else trimmedFlowVal deg n₀ x) =
        if List.replicate n₀ 0 <+: x.1 then
          (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg k : ℝ) else 0 := by
      by_cases hx : x = .root deg
      · have hn0 : n₀ = 0 := by simp [hx, k] at hge; omega
        simp [hx, hn0, k]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        rcases eq_or_lt_of_le hge with rfl | hk_gt
        · have hZ : (rsstGenSize deg k : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (rsstGenSize_pos fun i _ ↦ hdeg i).ne'
          rw [trimmedFlowVal, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          by_cases hsp : x.1 = List.replicate k 0
          · have hpf : List.replicate k 0 <+: x.1 := by simp [hsp]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hsp h,
              ite_eq_left_iff.mpr fun h ↦ absurd hpf h, div_self hZ]
          · have hnpf : ¬ List.replicate k 0 <+: x.1 :=
              fun hp ↦ hsp (hp.eq_of_length (by simp [k])).symm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsp,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnpf]
        · rw [trimmedFlowVal, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hch : ∀ y ∈ hT.childrenFinset (.root deg) x, rsstTrimmedFlow deg n₀ x y =
        if List.replicate n₀ 0 <+: x.1 then
          (rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg (k + 1) : ℝ) else 0 := fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := (isChild_sphericallySymmetricTree_iff deg).mp
        (hT.mem_childrenFinset_iff.mp hy)
      have hpf : List.replicate n₀ 0 <+: x.1 ++ [j] ↔ List.replicate n₀ 0 <+: x.1 := by
        rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.length_replicate,
          List.take_append_of_le_length (by simpa using hge)]
      rw [rsstTrimmedFlow_snoc, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      simp only [k, hpf]
    rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset_sphericallySymmetricTree,
      nsmul_eq_mul, hrhs]
    by_cases hpf : List.replicate n₀ 0 <+: x.1
    · have hZk : (deg k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg k; omega)
      simp only [hpf, ↓reduceIte, mul_div_assoc', rsstGenSize_succ, Nat.cast_mul,
        show x.1.length = k from rfl]
      rw [mul_comm (deg k : ℝ) _, mul_div_mul_right _ _ hZk]
    · simp [hpf]

/-- `rsstTrimmedFlow` is a unit flow from `.root deg` to infinity on `rsstTrimmedConductance`. -/
theorem isUnitFlowToInf_rsstTrimmedFlow {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ) (wLow : ℕ → ℝ≥0)
    (hw_spine : ∀ k ∈ Finset.Icc 1 n₀, 0 < w k 1) (hwLow : ∀ k > n₀, 0 < wLow k) :
    IsUnitFlowToInf (rsstTrimmedConductance deg w n₀ wLow) (.root deg)
      (rsstTrimmedFlow deg n₀) := by
  classical
  let hT := isTree_sphericallySymmetricTree deg
  have hzero_dir : ∀ a b : SphericallySymmetricVertex deg, b ≠ .root deg ∧ b.parent = a →
      rsstTrimmedConductance deg w n₀ wLow a b = 0 → rsstTrimmedFlow deg n₀ a b = 0 :=
    fun a b hab hc ↦ by
      change treeEdgeFn id (trimmedWeight deg w n₀ wLow) a b = 0 at hc
      change treeEdgeFn Neg.neg (trimmedFlowVal deg n₀) a b = 0
      rw [← hab.2, treeEdgeFn_parent id _ hab.1] at hc
      rw [← hab.2, treeEdgeFn_parent Neg.neg _ hab.1]
      have hbl : 1 ≤ b.1.length := List.length_pos_of_ne_nil fun h ↦ hab.1 (Subtype.ext h)
      dsimp only [trimmedWeight, trimmedFlowVal] at hc ⊢; split_ifs at hc ⊢ with hle hsp hpf
      · exact absurd hc (hw_spine b.1.length (Finset.mem_Icc.mpr ⟨hbl, hle⟩)).ne'
      · rfl
      · exact absurd hc (hwLow b.1.length (Nat.lt_of_not_ge hle)).ne'
      · rfl
  have hsupp_gen : ∀ x : SphericallySymmetricVertex deg,
      Function.support (rsstTrimmedFlow deg n₀ x) ⊆
        ((insert x.parent (hT.childrenFinset (.root deg) x) : Finset _) : Set _) :=
    fun x y hy ↦ by
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, hT.mem_childrenFinset_iff,
        isChild_sphericallySymmetricTree_iff, not_or] at hnot
      exact hy (by
        rw [rsstTrimmedFlow, ite_eq_right_iff.mpr (fun h ↦
          absurd (SphericallySymmetricVertex.eq_snoc_parent_iff.mpr h) hnot.2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hnot.1)])
  have hpar_not : ∀ x : SphericallySymmetricVertex deg,
      x.parent ∉ hT.childrenFinset (.root deg) x := fun x hm ↦ by
    obtain ⟨_, _, h⟩ := (isChild_sphericallySymmetricTree_iff deg).mp
      (hT.mem_childrenFinset_iff.mp hm)
    have := congrArg (fun z : SphericallySymmetricVertex deg ↦ z.1.length) h; simp at this
  refine isUnitFlowToInf_iff.mpr
    ⟨rsstTrimmedFlow_antisymm deg n₀, fun u v hc0 ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases huv : v ≠ .root deg ∧ v.parent = u
    · exact hzero_dir u v huv hc0
    · by_cases hvu : u ≠ .root deg ∧ u.parent = v
      · rw [rsstTrimmedFlow_antisymm,
          hzero_dir v u hvu ((isConductanceNetwork_rsstTrimmed deg w n₀ wLow).symm u v ▸ hc0),
          neg_zero]
      · simp [rsstTrimmedFlow, huv, hvu]
  · have hrt : rsstTrimmedFlow deg n₀ (.root deg) (SphericallySymmetricVertex.root deg).parent =
        0 := by simp [rsstTrimmedFlow]
    rw [finsum_eq_sum_of_support_subset _ (hsupp_gen (.root deg)),
      Finset.sum_insert (hpar_not (.root deg)), hrt, zero_add,
      rsstTrimmedFlow_sum_children hdeg n₀ (.root deg)]; simp
  · rw [finsum_eq_sum_of_support_subset _ (hsupp_gen x), Finset.sum_insert (hpar_not x),
      rsstTrimmedFlow_antisymm, show rsstTrimmedFlow deg n₀ x.parent x = trimmedFlowVal deg n₀ x
        from treeEdgeFn_parent Neg.neg (trimmedFlowVal deg n₀) hx,
      rsstTrimmedFlow_sum_children hdeg n₀ x]; simp [hx]

private lemma card_filter_prefix_levelFinset {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {n₀ k : ℕ} (hnk : n₀ ≤ k) :
    (((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k).filter
        (fun v ↦ List.replicate n₀ 0 <+: v.1)).card * rsstGenSize deg n₀ = rsstGenSize deg k := by
  classical
  let hT := isTree_sphericallySymmetricTree deg
  let hTs := isTree_sphericallySymmetricTree (fun i ↦ deg (n₀ + i))
  have hcard : (hTs.levelFinset (.root _) (k - n₀)).card =
      ((hT.levelFinset (.root deg) k).filter (fun v ↦ List.replicate n₀ 0 <+: v.1)).card :=
    Finset.card_bij
      (fun t _ ↦ ⟨List.replicate n₀ 0 ++ t.1, fun i hi ↦ by
        rw [List.length_append, List.length_replicate] at hi
        by_cases hin : i < n₀
        · rw [List.getElem_append_left (by simpa using hin), List.getElem_replicate]; exact hdeg i
        · have hge : (List.replicate n₀ 0).length ≤ i := by simpa using Nat.not_lt.mp hin
          rw [List.getElem_append_right hge]; simp only [List.length_replicate] at hge ⊢
          convert t.2 (i - n₀) (by omega) using 2; omega⟩)
      (fun t ht ↦ by
        have hl : t.1.length = k - n₀ := by
          simpa [dist_root_sphericallySymmetricTree] using hTs.mem_levelFinset_iff.mp ht
        simp [Finset.mem_filter, hT.mem_levelFinset_iff, dist_root_sphericallySymmetricTree,
          hl, Nat.add_sub_of_le hnk])
      (fun _ _ _ _ h ↦ Subtype.ext (List.append_cancel_left (congrArg Subtype.val h)))
      fun v hv ↦ by
        simp only [Finset.mem_filter, hT.mem_levelFinset_iff, dist_root_sphericallySymmetricTree]
          at hv
        obtain ⟨t, ht⟩ := hv.2
        refine ⟨⟨v.1.drop n₀, fun i hi ↦ by
          rw [List.length_drop] at hi; rw [List.getElem_drop]; exact v.2 (n₀ + i) (by omega)⟩,
          by simp [hTs.mem_levelFinset_iff, dist_root_sphericallySymmetricTree, hv.1],
          Subtype.ext (by dsimp only; conv_lhs => rw [← ht, List.drop_left' List.length_replicate]
                          exact ht)⟩
  rw [← hcard, card_levelFinset_sphericallySymmetricTree_eq_rsstGenSize, mul_comm,
    rsstGenSize_mul_drop deg hnk]

private noncomputable def edgeEnergyTerm {deg : ℕ → ℕ}
    (c : SphericallySymmetricVertex deg → SphericallySymmetricVertex deg → ℝ≥0)
    (flow : SphericallySymmetricVertex deg → SphericallySymmetricVertex deg → ℝ)
    (v : SphericallySymmetricVertex deg) : ℝ≥0∞ :=
  if v = .root deg then 0 else if (c v.parent v : ℝ) = 0 then 0
  else ENNReal.ofReal ((flow v.parent v) ^ 2 / (c v.parent v : ℝ))

private lemma flowEnergy_treeEdges_eq_tsum_level {deg : ℕ → ℕ}
    {c : SphericallySymmetricVertex deg → SphericallySymmetricVertex deg → ℝ≥0}
    (hc : IsConductanceNetwork c)
    (hc_supp : ∀ u v, 0 < c u v → (sphericallySymmetricTree deg).Adj u v)
    {flow : SphericallySymmetricVertex deg → SphericallySymmetricVertex deg → ℝ}
    (hanti : ∀ u v, flow u v = -flow v u) :
    flowEnergy c flow =
      ∑' k : ℕ, ∑ v ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k,
        edgeEnergyTerm c flow v := by
  classical
  let V := SphericallySymmetricVertex deg; let N := {v : V // v ≠ .root deg}
  let g : V × V → ℝ≥0∞ := fun p ↦
    if (c p.1 p.2 : ℝ) = 0 then 0 else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ))
  let h : V → ℝ≥0∞ := edgeEnergyTerm c flow
  let e : N ⊕ N → V × V := Sum.elim (fun x ↦ (x.1.parent, x.1)) (fun x ↦ (x.1, x.1.parent))
  have he_inj : Function.Injective e := by
    rintro (x | x) (y | y) hxy <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
    · exact congrArg Sum.inl (Subtype.ext hxy.2)
    · have := length_parent_lt x.2; have := length_parent_lt y.2
      rw [hxy.1] at *; rw [hxy.2] at *; omega
    · have := length_parent_lt x.2; have := length_parent_lt y.2
      rw [hxy.1] at *; rw [hxy.2] at *; omega
    · exact congrArg Sum.inr (Subtype.ext hxy.1)
  have hg_out : ∀ p : V × V, p ∉ Set.range e → g p = 0 := fun p hp ↦ by
    dsimp only [g]; split_ifs with hc0; · rfl
    · exfalso; have hpos : 0 < c p.1 p.2 := lt_of_le_of_ne bot_le fun h ↦ hc0 (by simp [h])
      rcases sphericallySymmetricTree_adj.mp (hc_supp p.1 p.2 hpos) with
          ⟨j, hj, hp2⟩ | ⟨j, hj, hp1⟩
      · have h2 := SphericallySymmetricVertex.eq_snoc_parent_iff.mp ⟨j, hj, hp2⟩
        exact hp ⟨Sum.inl ⟨p.2, h2.1⟩, Prod.ext h2.2 rfl⟩
      · have h1 := SphericallySymmetricVertex.eq_snoc_parent_iff.mp ⟨j, hj, hp1⟩
        exact hp ⟨Sum.inr ⟨p.1, h1.1⟩, Prod.ext rfl h1.2⟩
  have htsum_N : ∑' x : N, g (x.1.parent, x.1) = ∑' v : V, h v := by
    rw [tsum_congr fun x : N ↦ show g (x.1.parent, x.1) = h x.1 by simp [h, edgeEnergyTerm, g, x.2]]
    exact Subtype.val_injective.tsum_eq fun v hv ↦
      ⟨⟨v, fun h0 ↦ hv (by simp [h, edgeEnergyTerm, h0])⟩, rfl⟩
  rw [flowEnergy_def]; change (1 / 2 : ℝ≥0∞) * ∑' p : V × V, g p = _
  rw [(he_inj.tsum_eq fun p hp ↦ by by_contra hnot; exact hp (hg_out p hnot)).symm,
    CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp only [e, Sum.elim_inl, Sum.elim_inr]
  rw [tsum_congr fun x : N ↦ show g (x.1, x.1.parent) = g (x.1.parent, x.1) by
      dsimp only [g]; rw [hc.symm x.1 x.1.parent, hanti x.1 x.1.parent, neg_sq],
    ← two_mul, htsum_N, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul, ← (Equiv.sigmaFiberEquiv (fun v : V ↦ v.1.length)).tsum_eq h, tsum_sigma']
  refine tsum_congr fun k ↦ ?_; simp only [Equiv.sigmaFiberEquiv_apply]
  let ek : {v : V // v.1.length = k} ≃
      ↥((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k) :=
    Equiv.subtypeEquivRight fun v ↦ by
      simp [(isTree_sphericallySymmetricTree deg).mem_levelFinset_iff,
        dist_root_sphericallySymmetricTree]
  rw [← ek.symm.tsum_eq (fun x ↦ h x.1), tsum_fintype]
  exact Finset.sum_coe_sort ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k) h

private lemma level_energy_rsstTrimmed {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ) (wLow : ℕ → ℝ≥0) (k : ℕ)
    (hk_w : 1 ≤ k → k ≤ n₀ → 0 < w k 1) (hk_low : n₀ < k → 0 < wLow k) :
    (∑ v ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) k,
        edgeEnergyTerm (rsstTrimmedConductance deg w n₀ wLow) (rsstTrimmedFlow deg n₀) v) =
      if k = 0 then 0 else if k ≤ n₀ then ENNReal.ofReal ((w k 1 : ℝ)⁻¹)
      else ENNReal.ofReal
        ((rsstGenSize deg n₀ : ℝ) / ((rsstGenSize deg k : ℝ) * (wLow k : ℝ))) := by
  classical
  let hT := isTree_sphericallySymmetricTree deg
  cases k with
  | zero => rw [hT.levelFinset_zero, Finset.sum_singleton]; simp [edgeEnergyTerm]
  | succ m =>
    set k := m + 1; rw [ite_eq_right_iff.mpr (by omega)]
    have hprep : ∀ v ∈ hT.levelFinset (.root deg) k, v ≠ .root deg ∧ v.1.length = k := fun v hv ↦ by
      have hl : v.1.length = k := by
        simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hv
      exact ⟨fun h ↦ by simp [h] at hl, hl⟩
    have hterm_eq : ∀ v ∈ hT.levelFinset (.root deg) k,
        edgeEnergyTerm (rsstTrimmedConductance deg w n₀ wLow) (rsstTrimmedFlow deg n₀) v =
        if (trimmedWeight deg w n₀ wLow v : ℝ) = 0 then 0
        else ENNReal.ofReal
          ((trimmedFlowVal deg n₀ v) ^ 2 / (trimmedWeight deg w n₀ wLow v : ℝ)) :=
      fun v hv ↦ by
        have hv_ne := (hprep v hv).1
        have hc_eq : rsstTrimmedConductance deg w n₀ wLow v.parent v =
            trimmedWeight deg w n₀ wLow v :=
          treeEdgeFn_parent id (trimmedWeight deg w n₀ wLow) hv_ne
        have hf_eq : rsstTrimmedFlow deg n₀ v.parent v = trimmedFlowVal deg n₀ v :=
          treeEdgeFn_parent Neg.neg (trimmedFlowVal deg n₀) hv_ne
        rw [edgeEnergyTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne, hc_eq, hf_eq]
    rw [Finset.sum_congr rfl hterm_eq]; by_cases hkn : k ≤ n₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
      let sp : SphericallySymmetricVertex deg :=
        ⟨List.replicate k 0, fun i _ ↦ by rw [List.getElem_replicate]; exact hdeg i⟩
      have hsp_mem : sp ∈ hT.levelFinset (.root deg) k := hT.mem_levelFinset_iff.mpr (by simp [sp])
      rw [Finset.sum_eq_single sp (fun v hv hvne ↦ by
          have hv_nsp : v.1 ≠ List.replicate k 0 := fun h ↦ hvne (Subtype.ext h)
          simp [trimmedWeight, (hprep v hv).2, hkn, hv_nsp])
        fun hnot ↦ absurd hsp_mem hnot]
      have hw_pos : (0 : ℝ) < (w k 1 : ℝ) := NNReal.coe_pos.mpr (hk_w (by omega) hkn)
      simp [trimmedWeight, trimmedFlowVal, sp, hkn, hw_pos.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
      have hlow_pos : (0 : ℝ) < (wLow k : ℝ) := NNReal.coe_pos.mpr (hk_low (Nat.lt_of_not_ge hkn))
      have hterm2 : ∀ v ∈ hT.levelFinset (.root deg) k,
          (if (trimmedWeight deg w n₀ wLow v : ℝ) = 0 then 0
          else ENNReal.ofReal
            ((trimmedFlowVal deg n₀ v) ^ 2 / (trimmedWeight deg w n₀ wLow v : ℝ))) =
          if List.replicate n₀ 0 <+: v.1 then
            ENNReal.ofReal
              (((rsstGenSize deg n₀ : ℝ) / (rsstGenSize deg k : ℝ)) ^ 2 / (wLow k : ℝ))
          else 0 := fun v hv ↦ by
        by_cases hpf : List.replicate n₀ 0 <+: v.1 <;>
          simp [trimmedWeight, trimmedFlowVal, (hprep v hv).2, hkn, hpf, hlow_pos.ne']
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hcard_real :
          (((hT.levelFinset (.root deg) k).filter (fun v ↦ List.replicate n₀ 0 <+: v.1)).card : ℝ) *
            (rsstGenSize deg n₀ : ℝ) = (rsstGenSize deg k : ℝ) := by
        exact_mod_cast card_filter_prefix_levelFinset hdeg (show n₀ ≤ k by omega)
      have hZk : (rsstGenSize deg k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (rsstGenSize_pos fun i _ ↦ hdeg i).ne'
      congr 1; field_simp [hZk, hlow_pos.ne']; rw [sq, ← mul_assoc, hcard_real]; ring

/-- **Exact finite-depth resistance formula `\label{eq2}`** (`main__1_.tex` line 302). -/
theorem rsstTrimmedEffectiveResistance_eq {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    (w : ℕ → ℕ → ℝ≥0) (n₀ n : ℕ) (hn : n₀ ≤ n) (wLow : ℕ → ℝ≥0)
    (hw_spine : ∀ k ∈ Finset.Icc 1 n₀, 0 < w k 1)
    (hwLow : ∀ k ∈ Finset.Icc (n₀ + 1) n, 0 < wLow k) :
    flowEnergy (rsstTrimmedConductance deg w n₀ wLow)
        (fun u v ↦ if u.1.length ≤ n ∧ v.1.length ≤ n then rsstTrimmedFlow deg n₀ u v else 0) =
      ENNReal.ofReal
        (∑ k ∈ Finset.Icc 1 n₀, (w k 1 : ℝ)⁻¹ +
          ∑ k ∈ Finset.Icc (n₀ + 1) n,
            (rsstGenSize deg n₀ : ℝ) / ((rsstGenSize deg k : ℝ) * (wLow k : ℝ))) := by
  classical
  let hT := isTree_sphericallySymmetricTree deg
  let flowN : SphericallySymmetricVertex deg → SphericallySymmetricVertex deg → ℝ :=
    fun u v ↦ if u.1.length ≤ n ∧ v.1.length ≤ n then rsstTrimmedFlow deg n₀ u v else 0
  have hanti : ∀ u v, flowN u v = -flowN v u := fun u v ↦ by
    dsimp only [flowN]; by_cases h1 : u.1.length ≤ n ∧ v.1.length ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.2, h1.1⟩ h, rsstTrimmedFlow_antisymm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2, h.1⟩ h1, neg_zero]
  rw [flowEnergy_treeEdges_eq_tsum_level (isConductanceNetwork_rsstTrimmed deg w n₀ wLow)
    (fun _ _ ↦ treeEdgeFn_supp_le (trimmedWeight deg w n₀ wLow)) hanti,
    tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ Finset.sum_eq_zero fun v hv ↦ by
      have hl : v.1.length = k := by
        simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hv
      by_cases hr : v = .root deg
      · simp [edgeEnergyTerm, hr]
      · have hk1 : 1 ≤ k := hl ▸ List.length_pos_of_ne_nil fun h ↦ hr (Subtype.ext h)
        have hkn : n < k := by simp only [Finset.mem_Icc] at hk; omega
        have hfl0 : flowN v.parent v = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
        simp [edgeEnergyTerm, hr, hfl0]]
  have hIcc : ∀ k ∈ Finset.Icc 1 n,
      (∑ v ∈ hT.levelFinset (.root deg) k,
        edgeEnergyTerm (rsstTrimmedConductance deg w n₀ wLow) flowN v) =
      if k ≤ n₀ then ENNReal.ofReal ((w k 1 : ℝ)⁻¹)
      else ENNReal.ofReal
        ((rsstGenSize deg n₀ : ℝ) / ((rsstGenSize deg k : ℝ) * (wLow k : ℝ))) := fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hsum_eq : (∑ v ∈ hT.levelFinset (.root deg) k,
        edgeEnergyTerm (rsstTrimmedConductance deg w n₀ wLow) flowN v) =
        ∑ v ∈ hT.levelFinset (.root deg) k,
          edgeEnergyTerm (rsstTrimmedConductance deg w n₀ wLow) (rsstTrimmedFlow deg n₀) v :=
      Finset.sum_congr rfl fun v hv ↦ by
        have hl : v.1.length = k := by
          simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hv
        have hfl : flowN v.parent v = rsstTrimmedFlow deg n₀ v.parent v :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by simp [hl]; omega, hl ▸ hkn⟩ h
        dsimp only [edgeEnergyTerm]; rw [hfl]
    rw [hsum_eq, level_energy_rsstTrimmed hdeg w n₀ wLow k
      (fun h1 h2 ↦ hw_spine k (Finset.mem_Icc.mpr ⟨h1, h2⟩))
      (fun h ↦ hwLow k (Finset.mem_Icc.mpr ⟨h, hkn⟩)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [Finset.sum_congr rfl hIcc, hsplit, Finset.sum_union (Finset.disjoint_left.mpr
    fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega),
    Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).2 h),
    Finset.sum_congr rfl (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by have := (Finset.mem_Icc.mp hk).1; omega)),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Energy upper bound for `rsstTrimmedFlow` on the trimmed tree `T*`. -/
theorem flowEnergy_rsstTrimmedFlow_le {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    (w : ℕ → ℕ → ℝ≥0) (n₀ : ℕ) (wLow : ℕ → ℝ≥0)
    (hw_spine : ∀ k ∈ Finset.Icc 1 n₀, 0 < w k 1) (hwLow : ∀ k > n₀, 0 < wLow k)
    (hsumm : Summable (fun m : ℕ ↦
      (rsstGenSize deg n₀ : ℝ) /
        ((rsstGenSize deg (n₀ + 1 + m) : ℝ) * (wLow (n₀ + 1 + m) : ℝ)))) :
    flowEnergy (rsstTrimmedConductance deg w n₀ wLow) (rsstTrimmedFlow deg n₀) ≤
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n₀, (w k 1 : ℝ)⁻¹ +
        ∑' m : ℕ, (rsstGenSize deg n₀ : ℝ) /
          ((rsstGenSize deg (n₀ + 1 + m) : ℝ) * (wLow (n₀ + 1 + m) : ℝ))) := by
  classical
  let L : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else if k ≤ n₀ then ENNReal.ofReal ((w k 1 : ℝ)⁻¹)
    else ENNReal.ofReal ((rsstGenSize deg n₀ : ℝ) / ((rsstGenSize deg k : ℝ) * (wLow k : ℝ)))
  rw [flowEnergy_treeEdges_eq_tsum_level (isConductanceNetwork_rsstTrimmed deg w n₀ wLow)
    (fun _ _ ↦ treeEdgeFn_supp_le (trimmedWeight deg w n₀ wLow)) (rsstTrimmedFlow_antisymm deg n₀),
    tsum_congr fun k ↦ level_energy_rsstTrimmed hdeg w n₀ wLow k
      (fun h1 h2 ↦ hw_spine k (Finset.mem_Icc.mpr ⟨h1, h2⟩)) (fun h ↦ hwLow k h),
    (Summable.sum_add_tsum_nat_add' (f := L) (k := n₀ + 1) CompleteLattice.summable).symm]
  have hhead : ∑ k ∈ Finset.range (n₀ + 1), L k =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n₀, (w k 1 : ℝ)⁻¹) := by
    have hr : Finset.range (n₀ + 1) = insert 0 (Finset.Icc 1 n₀) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), show L 0 = 0 by simp [L], zero_add,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [L, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2]
  have htail : ∑' m : ℕ, L (m + (n₀ + 1)) = ENNReal.ofReal (∑' m : ℕ, (rsstGenSize deg n₀ : ℝ) /
      ((rsstGenSize deg (n₀ + 1 + m) : ℝ) * (wLow (n₀ + 1 + m) : ℝ))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact tsum_congr fun m ↦ by
      rw [show m + (n₀ + 1) = n₀ + 1 + m by omega]; simp [L, show ¬ n₀ + 1 + m ≤ n₀ by omega]
  rw [hhead, htail, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)]

/-- **Deterministic-lower-bound transience theorem for RSSTs** (`main__1_.tex` lines 300–305). -/
theorem isTransient_rsstConductance_of_summable_lower_bound {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w : ℕ → ℕ → ℝ≥0} (hw : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), 0 < w k ℓ)
    {n₀ : ℕ} {wLow : ℕ → ℝ≥0} (hwLow : ∀ k > n₀, 0 < wLow k)
    (hlow : ∀ k > n₀, ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), wLow k ≤ w k ℓ)
    (hsumm : Summable (fun k : ℕ ↦ 1 / ((rsstGenSize deg (k + 1) : ℝ) * (wLow (k + 1) : ℝ)))) :
    (infConductanceKernel (rsstConductance deg w)).IsTransient (.root deg) := by
  have : Infinite (SphericallySymmetricVertex deg) :=
    infinite_sphericallySymmetricVertex_of_pos fun n ↦ hdeg n
  have hshift : Summable (fun m : ℕ ↦ (rsstGenSize deg n₀ : ℝ) /
      ((rsstGenSize deg (n₀ + 1 + m) : ℝ) * (wLow (n₀ + 1 + m) : ℝ))) :=
    (((summable_nat_add_iff n₀).mpr hsumm).mul_left (rsstGenSize deg n₀ : ℝ)).congr fun m ↦ by
      rw [show n₀ + 1 + m = m + n₀ + 1 by omega]; ring
  have hw_spine : ∀ k ∈ Finset.Icc 1 n₀, 0 < w k 1 := fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1 1
    (Finset.mem_Icc.mpr ⟨le_rfl, one_le_rsstGenSize fun i _ ↦ hdeg i⟩)
  let R : ℝ := ∑ k ∈ Finset.Icc 1 n₀, (w k 1 : ℝ)⁻¹ + ∑' m : ℕ, (rsstGenSize deg n₀ : ℝ) /
      ((rsstGenSize deg (n₀ + 1 + m) : ℝ) * (wLow (n₀ + 1 + m) : ℝ))
  have hEpos : 0 < R + 1 := by
    have hRnn : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (tsum_nonneg fun _ ↦ by positivity)
    linarith
  have hcond_trim :
      0 < effectiveConductanceInf (rsstTrimmedConductance deg w n₀ wLow) (.root deg) :=
    lt_of_lt_of_le (inv_pos.mpr hEpos) (inv_le_effectiveConductanceInf_of_isUnitFlowToInf
      (isLocallyFiniteConductance_rsstTrimmed deg w n₀ wLow)
      (isUnitFlowToInf_rsstTrimmedFlow hdeg w n₀ wLow hw_spine hwLow) hEpos
      ((flowEnergy_rsstTrimmedFlow_le hdeg w n₀ wLow hw_spine hwLow hshift).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))))
  exact (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos
    (isLocallyFiniteConductance_rsst deg w) (connected_conductanceSupportGraph_rsst deg w hw)
    (.root deg)).mpr (lt_of_lt_of_le hcond_trim (effectiveConductanceInf_mono
      (isLocallyFiniteConductance_rsst deg w) (rsstTrimmedConductance_le deg w n₀ wLow hlow)
      (.root deg)))

/-- **Level-uniform RSST recurrence equivalence** (`\label{remSSRT}`, `main__1_.tex` L314–316). -/
theorem rsstConductance_const_isRecurrent_iff {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) :
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsRecurrent (.root deg) ↔
      ¬ Summable (fun k : ℕ ↦ 1 / ((rsstGenSize deg (k + 1) : ℝ) * (w₀ (k + 1) : ℝ))) := by
  have : Infinite (SphericallySymmetricVertex deg) :=
    infinite_sphericallySymmetricVertex_of_pos fun n ↦ hdeg n
  refine ⟨fun hrec hsumm ↦ Kernel.isTransient_iff.mp
      (isTransient_rsstConductance_of_summable_lower_bound hdeg (fun k hk _ _ ↦ hw₀ k hk)
        (n₀ := 0) (wLow := w₀) (fun k hk ↦ hw₀ k hk) (fun _ _ _ _ ↦ le_rfl) hsumm) hrec,
    fun hdiv ↦ isRecurrent_of_not_summable_inv_levelCutConductance
      (isTree_sphericallySymmetricTree deg) (.root deg)
      (isLocallyFiniteConductance_rsst deg (fun k _ ↦ w₀ k))
      (connected_conductanceSupportGraph_rsst deg (fun k _ ↦ w₀ k) fun k hk _ _ ↦ hw₀ k hk)
      (fun _ _ ↦ rsstConductance_supp_le deg _) fun hsumm ↦ hdiv (hsumm.congr fun k ↦ ?_)⟩
  rw [levelCutConductance_rsst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    one_div]

/-- **Level-uniform RSST transience equivalence** (`\label{remSSRT}`). -/
theorem rsstConductance_const_isTransient_iff {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) :
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsTransient (.root deg) ↔
      Summable (fun k : ℕ ↦ 1 / ((rsstGenSize deg (k + 1) : ℝ) * (w₀ (k + 1) : ℝ))) := by
  rw [Kernel.isTransient_iff, rsstConductance_const_isRecurrent_iff hdeg hw₀, not_not]

private lemma tendsto_log_inv_mul_neg {deg : ℕ → ℕ} {w₀ : ℕ → ℝ≥0} {L : EReal}
    (hlim : Tendsto (fun n : ℕ ↦
      ((Real.log ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ)) / Real.log n : ℝ) : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦
      ((Real.log (1 / ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ))) / Real.log n : ℝ) : EReal))
      atTop (𝓝 (-L)) :=
  hlim.neg.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    dsimp only; rw [one_div, Real.log_inv, neg_div, EReal.coe_neg])

/-- Asymptotic level-uniform recurrence criterion (`\label{remSSRT}`): if
`log(Z_n * w₀ n) / log n → L < 1`, then `rsstConductance deg (fun k _ ↦ w₀ k)` is recurrent. -/
theorem rsstConductance_const_isRecurrent_of_tendsto_log_lt_one {deg : ℕ → ℕ}
    (hdeg : ∀ n, 1 ≤ deg n) {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) {L : EReal}
    (hlim : Tendsto (fun n : ℕ ↦
      ((Real.log ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ)) / Real.log n : ℝ) : EReal)) atTop (𝓝 L))
    (hL : L < 1) :
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsRecurrent (.root deg) := by
  rw [rsstConductance_const_isRecurrent_iff hdeg hw₀]
  let x : ℕ → ℝ := fun n ↦ 1 / ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ))
  have hx_pos : ∀ᶠ n in atTop, 0 < x n := (eventually_ge_atTop 1).mono fun n hn ↦ by
    have := rsstGenSize_pos (n := n) fun i _ ↦ hdeg i
    have := NNReal.coe_pos.mpr (hw₀ n hn); dsimp only [x]; positivity
  have hnegL : (-1 : EReal) < -L := by
    rw [show (-1 : EReal) = -(1 : EReal) by rfl, EReal.neg_lt_neg_iff]; exact hL
  have hpart := (tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one_ereal hx_pos hnegL
    (tendsto_log_inv_mul_neg hlim)).1
  intro hsumm
  have hbdd : ∀ n : ℕ, partialSum1 x n ≤ ∑' k : ℕ, x (k + 1) := fun n ↦ by
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, x k = ∑ k ∈ Finset.range n, x (k + 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    rw [partialSum1_apply, hsum_eq]
    exact hsumm.sum_le_tsum (Finset.range n) fun k _ ↦ by dsimp only [x]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpart.eventually_gt_atTop (∑' k : ℕ, x (k + 1)))
  linarith [hN N le_rfl, hbdd N]

/-- Asymptotic level-uniform transience criterion (`\label{remSSRT}`): if
`log(Z_n * w₀ n) / log n → L > 1`, then `rsstConductance deg (fun k _ ↦ w₀ k)` is transient. -/
theorem rsstConductance_const_isTransient_of_one_lt_tendsto_log {deg : ℕ → ℕ}
    (hdeg : ∀ n, 1 ≤ deg n) {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) {L : EReal}
    (hlim : Tendsto (fun n : ℕ ↦
      ((Real.log ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ)) / Real.log n : ℝ) : EReal)) atTop (𝓝 L))
    (hL : 1 < L) :
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsTransient (.root deg) := by
  rw [rsstConductance_const_isTransient_iff hdeg hw₀]
  have hnegL : -L < (-1 : EReal) := by
    rw [show (-1 : EReal) = -(1 : EReal) by rfl, EReal.neg_lt_neg_iff]; exact hL
  exact (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal
    (fun n _ ↦ by positivity) hnegL (tendsto_log_inv_mul_neg hlim)).1

end TrimmedTreeTransience

end Papers.arxiv_2609_30648

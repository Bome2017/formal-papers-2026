module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01614.Defs
public import Papers.arxiv_2607_01614.TheoremA
public import Papers.arxiv_2607_01614.UnconditionalAndRightClosed
public import Papers.arxiv_2607_01614.ShiftOperator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Section 4 of arXiv:2607.01614: Power Set Realization (`\ref{dlB}`)

Formalizes the remainder of Section 4 and Theorem `\ref{dlB}` of *On the Power Set of
Quasinilpotent Operators in Banach Spaces* (`arXiv:2607.01614`, Hu--Ji--Liang) under standard Lean
axioms:
* Proposition `\ref{Kej}` (`powerIndex_basisVec`): `powerIndex T (basisVec b m j) = √(r j)`.
* Proposition `\ref{R:lsubset}` (`subset_powerSet_weightedShiftOp`): `σ ⊆ powerSet T`.
* Proposition `\ref{T:subsetl}` (`prop_subsetl_counterexample` + `powerIndex_le_sqrt_sup`):
  counterexample to the literal `m > 0` quantifier and repaired bound over all `m ≥ 0`.
* Proposition `\ref{T:subsetr}` (`sqrt_le_powerIndex_of_coordFunctional_ne_zero`): Laurent
  coefficient and interval-integral proof that `f_j^{(n_0)}(x) ≠ 0 → √(r j) ≤ k_T(x)`.
* Proposition `\ref{Prop2}` (`powerSet_weightedShiftOp_subset`): `powerSet T ⊆ σ`.
* Theorem `\ref{dlB}` (`theoremB_nat`, `theoremB`): full realization `powerSet T = σ`, plus a
  concrete non-nilpotent witness `theoremB_lp_witness` on `ℓ^2(ℕ, ℂ)`.

## Formalization notes

* Proposition `\ref{T:subsetl}` (`L1292`): restricting to `m > 0` fails for
  `x = e_0^{(0)} + e_1^{(1)}` when `r_0 = 1`, `r_1 = 0`; repaired to `m ≥ 0` (`x ≠ 0`).
* `L1240-1242`, `L1313-1314`: missing `|λ|⁻¹` prefactor in front of `exp(√r_j / √|λ|)` and
  `exp(√l / √|λ|)`; proved cleanly with `‖lam‖⁻¹` restored.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp

section AsymptoticHelpers

private lemma nontrivial_of_range0_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : MatrixUnitSystem X}
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) :
    Nontrivial X :=
  let ⟨y, hy⟩ := @exists_ne _ b.nontrivial_of_nonempty 0; ⟨⟨y.1, 0, Subtype.coe_ne_coe.mpr hy⟩⟩

private lemma bound_pos_of_basis' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : MatrixUnitSystem X}
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) :
    0 < u.bound :=
  let _ := nontrivial_of_range0_basis b; zero_lt_one.trans_le u.one_le_bound

private lemma norm_proj_le_one_of_multiplier {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (b : UnconditionalSchauderBasis ℕ ℂ Y)
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (m : ℕ) :
    ‖b.toSchauderBasis.proj m‖ ≤ 1 := by
  classical
  let χ : ℓ^∞(ℕ, ℂ) := ⟨fun i : ℕ ↦ if i < m then (1 : ℂ) else 0,
    memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩
  have hχ : ‖χ‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    change ‖if i < m then (1 : ℂ) else 0‖ ≤ 1; split_ifs <;> norm_num
  have hproj : b.toSchauderBasis.proj m = b.multiplier χ := by
    symm; rw [UnconditionalSchauderBasis.multiplier_eq_iff]; intro i
    rw [UnconditionalSchauderBasis.toSchauderBasis_proj,
      GeneralSchauderBasis.proj_apply_basis_mem]; simp [χ]
  exact hproj ▸ (hmul χ).trans hχ

private lemma hasSum_inv_add_succ_mul (N : ℕ) :
    HasSum (fun d : ℕ ↦ (((d : ℝ) + N + 1) * ((d : ℝ) + N + 2))⁻¹) ((N : ℝ) + 1)⁻¹ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  simp_rw [show ∀ i : ℕ, (((i : ℝ) + N + 1) * ((i : ℝ) + N + 2))⁻¹ =
      ((i : ℝ) + N + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + N + 1)⁻¹ from
    fun i ↦ by push_cast; field_simp; ring,
    Finset.sum_range_sub' (fun i : ℕ ↦ ((i : ℝ) + N + 1)⁻¹), Nat.cast_zero, zero_add]
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + N + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| by simpa [add_assoc] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (N : ℝ) + 1))
  simpa using (tendsto_const_nhds (x := ((N : ℝ) + 1)⁻¹)).sub ht

private lemma summable_pow_div_factorial_even (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) :=
  (Real.summable_pow_div_factorial x).comp_injective (mul_right_injective₀ two_ne_zero)

private lemma pow_div_factorial_even_sum_le_exp {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤ Real.exp x := by
  let f : ℕ → ℝ := fun n ↦ x ^ n / (Nat.factorial n : ℝ)
  have hhas : HasSum f (Real.exp x) := by
    simpa [f, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial x).hasSum
  have he := summable_pow_div_factorial_even x
  have ho : Summable (fun k ↦ f (2 * k + 1)) := hhas.summable.comp_injective fun _ _ h ↦ by omega
  have htot := (tsum_even_add_odd he ho).trans hhas.tsum_eq
  have hodd : 0 ≤ ∑' k : ℕ, f (2 * k + 1) := tsum_nonneg fun _ ↦ by dsimp [f]; positivity
  change ∑' k : ℕ, f (2 * k) ≤ Real.exp x; linarith

private lemma tendsto_inv_sqrt_norm_nhdsNE_zero :
    Tendsto (fun lam : ℂ ↦ 1 / Real.sqrt ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop := by
  simp_rw [one_div]
  refine (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_norm_nhdsNE_zero (E := ℂ)).mono_right nhdsWithin_le_nhds)
  · exact eventually_mem_nhdsWithin.mono fun _ h ↦
      Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr h))

private lemma tendsto_aff_log_div {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l atTop) (a c α : ℝ) :
    Tendsto (fun x ↦ (a + c * Real.log (u x) + α * u x) / u x) l (𝓝 α) := by
  have hlog : Tendsto (fun v : ℝ ↦ Real.log v / v) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun x ↦ a / u x + c * (Real.log (u x) / u x) + α) l (𝓝 (0 + c * 0 + α)) :=
    ((tendsto_const_nhds.div_atTop hu).add (tendsto_const_nhds.mul (hlog.comp hu))).add
      tendsto_const_nhds
  rw [mul_zero, zero_add, zero_add] at h1
  exact h1.congr' ((hu.eventually_gt_atTop 0).mono fun x hx ↦ by field_simp [hx.ne'])

private lemma tendsto_aff_log_ratio {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l atTop) (a₁ c₁ α a₂ c₂ β : ℝ) (hβ : β ≠ 0) :
    Tendsto (fun x ↦ (a₁ + c₁ * Real.log (u x) + α * u x) /
      (a₂ + c₂ * Real.log (u x) + β * u x)) l (𝓝 (α / β)) :=
  ((tendsto_aff_log_div hu a₁ c₁ α).div (tendsto_aff_log_div hu a₂ c₂ β) hβ).congr'
    ((hu.eventually_gt_atTop 0).mono fun _ hx ↦ div_div_div_cancel_right₀ hx.ne' _ _)

private lemma powerIndex_le_of_exp_upper
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) {y : X} (hy : y ≠ 0)
    {α C D : ℝ} (hα : 0 ≤ α) (hC : 0 < C) (hD : 0 < D)
    (hnum : ∀ {lam : ℂ}, lam ≠ 0 →
      ‖resolvent T lam y‖ ≤ C * ‖lam‖⁻¹ * Real.exp (α / Real.sqrt ‖lam‖))
    (hden : ∀ {lam : ℂ}, lam ≠ 0 → Real.exp (1 / Real.sqrt ‖lam‖) /
        (D * ((Real.sqrt ‖lam‖ + 1) ^ 2 + 2 * ‖lam‖)) ≤ ‖resolvent T lam‖) :
    powerIndex T y ≤ α := by
  let u : ℂ → ℝ := fun lam ↦ 1 / Real.sqrt ‖lam‖
  have hu_tend : Tendsto u (𝓝[≠] (0 : ℂ)) atTop := tendsto_inv_sqrt_norm_nhdsNE_zero
  have hg_tend : Tendsto (fun lam : ℂ ↦ D * ((Real.sqrt ‖lam‖ + 1) ^ 2 + 2 * ‖lam‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 (D * 1)) := by
    have hn := (tendsto_norm_nhdsNE_zero (E := ℂ)).mono_right nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := D)).mul ((((Real.continuous_sqrt.tendsto 0).comp
      hn).add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2 |>.add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hn))
  let numU : ℂ → ℝ := fun lam ↦ Real.log C + 2 * Real.log (u lam) + α * u lam
  let denL : ℂ → ℝ := fun lam ↦ -Real.log (2 * D) + 0 * Real.log (u lam) + 1 * u lam
  have hqt : Tendsto (fun lam ↦ numU lam / denL lam) (𝓝[≠] (0 : ℂ)) (𝓝 α) := by
    simpa [numU, denL] using
      tendsto_aff_log_ratio hu_tend (Real.log C) 2 α (-Real.log (2 * D)) 0 1 one_ne_zero
  rw [powerIndex_def, ← hqt.limsup_eq]
  refine limsup_le_limsup ?_ (hT.isBoundedUnder_ratio hy).2.isCoboundedUnder_le
    hqt.isBoundedUnder_le
  filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin,
    hu_tend.eventually_gt_atTop
      (max 1 (max (Real.log (2 * D) + 1) (Real.exp (-(Real.log C / 2)) + 1))),
    hg_tend.eventually (eventually_le_nhds (by linarith : D * 1 < 2 * D))] with
    lam ⟨_, hlogR⟩ hlam hu_gt hg_le
  simp only [max_lt_iff] at hu_gt; rcases hu_gt with ⟨_, hlogD_lt, hlogC_lt⟩
  have hu_pos : 0 < u lam := by dsimp [u]; positivity
  have hden_pos : 0 < denL lam := by dsimp [denL]; linarith
  have hnum_pos : 0 < numU lam := by
    have hlog_gt : -(Real.log C / 2) < Real.log (u lam) := by
      rw [← Real.exp_lt_exp, Real.exp_log hu_pos]; linarith
    dsimp [numU]; nlinarith [mul_nonneg hα hu_pos.le]
  have hinv_eq : ‖lam‖⁻¹ = u lam ^ 2 := by
    dsimp [u]; rw [one_div, inv_pow, Real.sq_sqrt (norm_nonneg lam)]
  have hnum_le : Real.log ‖resolvent T lam y‖ ≤ numU lam := by
    refine (Real.log_le_log (hT.norm_resolvent_apply_pos hlam hy)
      (by simpa [u, div_eq_mul_inv, mul_comm α] using hnum hlam)).trans_eq ?_
    rw [hinv_eq, Real.log_mul (mul_pos hC (pow_pos hu_pos 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' (pow_pos hu_pos 2).ne', Real.log_pow, Real.log_exp]; dsimp [numU]; ring
  have hden_ge : denL lam ≤ Real.log ‖resolvent T lam‖ := by
    have hbd := (div_le_div_of_nonneg_left (Real.exp_pos (u lam)).le (by positivity) hg_le).trans
      (by simpa [u] using hden hlam)
    refine (le_of_eq ?_).trans (Real.log_le_log (by positivity) hbd)
    rw [Real.log_div (Real.exp_pos _).ne' (by linarith), Real.log_exp]; dsimp [denL]; ring
  exact (div_le_div_of_nonneg_right hnum_le hlogR.le).trans
    (div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_ge)

private lemma le_powerIndex_of_exp_lower
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) {y : X} (hy : y ≠ 0)
    {α C₁ D₁ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁) (hD₁ : 0 < D₁) (K : ℕ)
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0) (hlam_tend0 : Tendsto lam atTop (𝓝 0))
    (hnum : ∀ᶠ n : ℕ in atTop,
      C₁ * (Real.sqrt ‖lam n‖) ^ K * Real.exp (α / Real.sqrt ‖lam n‖) ≤ ‖resolvent T (lam n) y‖)
    (hden : ∀ᶠ n : ℕ in atTop, ‖resolvent T (lam n)‖ ≤
      D₁ * (1 / Real.sqrt ‖lam n‖) ^ (2 : ℕ) * Real.exp (1 / Real.sqrt ‖lam n‖)) :
    α ≤ powerIndex T y := by
  let u : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ‖lam n‖
  have hlam_within : Tendsto lam atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlam_tend0, Eventually.of_forall hlam_ne⟩
  have hu_tend : Tendsto u atTop atTop := tendsto_inv_sqrt_norm_nhdsNE_zero.comp hlam_within
  let numL : ℕ → ℝ := fun n ↦ Real.log C₁ + (-(K : ℝ)) * Real.log (u n) + α * u n
  let denU : ℕ → ℝ := fun n ↦ Real.log D₁ + 2 * Real.log (u n) + 1 * u n
  have hnum_div := tendsto_aff_log_div hu_tend (Real.log C₁) (-(K : ℝ)) α
  have hden_div := tendsto_aff_log_div hu_tend (Real.log D₁) 2 1
  have hqt : Tendsto (fun n ↦ numL n / denU n) atTop (𝓝 α) := by
    simpa [numL, denU] using tendsto_aff_log_ratio hu_tend (Real.log C₁) (-(K : ℝ)) α
      (Real.log D₁) 2 1 one_ne_zero
  have hbd : ∀ᶠ n : ℕ in atTop,
      numL n / denU n ≤ Real.log ‖resolvent T (lam n) y‖ / Real.log ‖resolvent T (lam n)‖ := by
    have hR := (hT.tendsto_norm_resolvent.comp hlam_within).eventually_gt_atTop 1
    filter_upwards [hnum, hden, hR, hu_tend.eventually_gt_atTop 1,
      hnum_div.eventually (eventually_gt_nhds (half_lt_self hα)),
      hden_div.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      n hn_le hd_le hR1 hu1 hnp hdp
    have hu_pos : 0 < u n := zero_lt_one.trans hu1
    have hnum_pos : 0 < numL n := by
      have h := mul_pos ((half_pos hα).trans hnp) hu_pos; rwa [div_mul_cancel₀ _ hu_pos.ne'] at h
    have hden_pos : 0 < denU n := by
      have h := mul_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans hdp) hu_pos
      rwa [div_mul_cancel₀ _ hu_pos.ne'] at h
    have hlogR_pos : 0 < Real.log ‖resolvent T (lam n)‖ := Real.log_pos hR1
    have hsq_u : Real.sqrt ‖lam n‖ = (u n)⁻¹ := by dsimp [u]; rw [one_div, inv_inv]
    have hnum_eq : numL n =
        Real.log (C₁ * (Real.sqrt ‖lam n‖) ^ K * Real.exp (α / Real.sqrt ‖lam n‖)) := by
      rw [hsq_u, div_inv_eq_mul, inv_pow,
        Real.log_mul (mul_pos hC₁ (inv_pos.mpr (pow_pos hu_pos K))).ne' (Real.exp_pos _).ne',
        Real.log_mul hC₁.ne' (inv_pos.mpr (pow_pos hu_pos K)).ne',
        Real.log_inv, Real.log_pow, Real.log_exp]; dsimp [numL]; ring
    have hden_eq : denU n = Real.log (D₁ * (u n) ^ (2 : ℕ) * Real.exp (u n)) := by
      rw [Real.log_mul (mul_pos hD₁ (pow_pos hu_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul hD₁.ne' (pow_pos hu_pos _).ne', Real.log_pow, Real.log_exp]
      dsimp [denU]; ring
    have harg_pos : 0 < C₁ * (Real.sqrt ‖lam n‖) ^ K * Real.exp (α / Real.sqrt ‖lam n‖) :=
      hsq_u ▸ mul_pos (mul_pos hC₁ (pow_pos (inv_pos.mpr hu_pos) K)) (Real.exp_pos _)
    exact (div_le_div_of_nonneg_left hnum_pos.le hlogR_pos
      (hden_eq ▸ Real.log_le_log (zero_lt_one.trans hR1) hd_le)).trans
      (div_le_div_of_nonneg_right (hnum_eq ▸ Real.log_le_log harg_pos hn_le) hlogR_pos.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0,
      α - ε ≤ Real.log ‖resolvent T z y‖ / Real.log ‖resolvent T z‖ := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨N, hN₁, hN₂, hN₃⟩ := ((hqt.eventually (eventually_ge_nhds
      (by linarith : α - ε < α))).and (hbd.and (hlam_within.eventually hU))).exists
    exact ⟨lam N, hN₃, hN₁.trans hN₂⟩
  rw [powerIndex_def]; linarith [le_limsup_of_frequently_le hfreq (hT.isBoundedUnder_ratio hy).1]

private lemma resolvent_weightedShiftOp_exp_upper
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {lam : ℂ} (hlam : lam ≠ 0)
    (hu1 : 1 < 1 / Real.sqrt ‖lam‖) :
    ‖resolvent (weightedShiftOp b r hr) lam‖ ≤
      (1 + 2 * u.bound ^ 2) * (1 / Real.sqrt ‖lam‖) ^ 2 * Real.exp (1 / Real.sqrt ‖lam‖) := by
  let _ := nontrivial_of_range0_basis b
  have hub := bound_pos_of_basis' b; have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  let v : ℝ := 1 / Real.sqrt ‖lam‖
  have hinv : ‖lam‖⁻¹ = v ^ 2 := by dsimp [v]; rw [one_div, inv_pow, Real.sq_sqrt hlam_pos.le]
  have h1exp : (1 : ℝ) ≤ Real.exp v := Real.one_le_exp (zero_lt_one.trans hu1).le
  have h3 : u.bound ^ 2 / ((Real.sqrt ‖lam‖ + 1) * ‖lam‖) ≤ u.bound ^ 2 * ‖lam‖⁻¹ :=
    (div_le_div_of_nonneg_left (sq_nonneg _) hlam_pos
      (by nlinarith [Real.sqrt_nonneg ‖lam‖])).trans_eq (div_eq_mul_inv _ _)
  refine ((norm_resolvent_weightedShiftOp_le hmul r hr hlam).trans <|
    add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) h1exp) le_rfl)
      (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)).trans_eq ?_
  change ‖lam‖⁻¹ * Real.exp v + u.bound ^ 2 * ‖lam‖⁻¹ * Real.exp v +
    u.bound ^ 2 * ‖lam‖⁻¹ * Real.exp v = (1 + 2 * u.bound ^ 2) * v ^ 2 * Real.exp v
  rw [hinv]; ring

end AsymptoticHelpers

section PropKejAndLeftSubset

private lemma norm_resolvent_basisVec_le_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {lam : ℂ} (hlam : lam ≠ 0) (m j : ℕ) :
    ‖resolvent (weightedShiftOp b r hr) lam (basisVec b m j)‖ ≤
      u.bound * (Nat.factorial (2 * m) : ℝ) * ‖lam‖⁻¹ *
        Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam‖) := by
  have hub := (bound_pos_of_basis' b).le; have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hrj0 : 0 ≤ r j := (hr j).1
  let C : ℝ := u.bound * (Nat.factorial (2 * m) : ℝ) * ‖lam‖⁻¹
  let x : ℝ := Real.sqrt (r j) / Real.sqrt ‖lam‖
  have hhas := hasSum_resolvent_basisVec hmul r hr hlam m j
  have hterm_bd : ∀ k : ℕ, ‖((Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
      ((Nat.factorial (2 * k + 2 * m) : ℂ) * lam ^ (k + 1))) • basisVec b (k + m) j‖ ≤
      C * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) := fun k ↦ by
    have hfac : (Nat.factorial (2 * k) : ℝ) ≤ (Nat.factorial (2 * k + 2 * m) : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    rw [norm_smul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hrj0, norm_mul, Complex.norm_natCast, Complex.norm_pow]
    have hle1 : (Nat.factorial (2 * m) : ℝ) * r j ^ k /
        ((Nat.factorial (2 * k + 2 * m) : ℝ) * ‖lam‖ ^ (k + 1)) * u.bound ≤
        (Nat.factorial (2 * m) : ℝ) * r j ^ k /
          ((Nat.factorial (2 * k) : ℝ) * ‖lam‖ ^ (k + 1)) * u.bound := by gcongr
    refine ((mul_le_mul_of_nonneg_left (norm_basisVec_le hb (k + m) j) (by positivity)).trans
      hle1).trans_eq ?_
    dsimp [C, x]; rw [div_pow, pow_mul, pow_mul, Real.sq_sqrt hrj0, Real.sq_sqrt hlam_pos.le,
      pow_succ']; field_simp [hlam_pos.ne']
  have hsum_rhs := (summable_pow_div_factorial_even x).mul_left C
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_rhs
  calc ‖resolvent (weightedShiftOp b r hr) lam (basisVec b m j)‖
      ≤ ∑' k : ℕ, ‖((Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
          ((Nat.factorial (2 * k + 2 * m) : ℂ) * lam ^ (k + 1))) • basisVec b (k + m) j‖ := by
        rw [← hhas.tsum_eq]; exact norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ C * ∑' k : ℕ, x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) :=
        (hsum_lhs.tsum_le_tsum hterm_bd hsum_rhs).trans_eq tsum_mul_left
    _ ≤ C * Real.exp x := mul_le_mul_of_nonneg_left
        (pow_div_factorial_even_sum_le_exp (by positivity)) (by positivity)

private lemma exp_tail_half_eventually {α : Type*} {l : Filter α} {x : α → ℝ}
    (hx : Tendsto x l atTop) (N : ℕ) :
    ∀ᶠ a in l, Real.exp (x a) / 2 ≤
      Real.exp (x a) - ∑ i ∈ Finset.range N, x a ^ i / (Nat.factorial i : ℝ) := by
  have hsum_tend : Tendsto (fun a ↦ ∑ i ∈ Finset.range N,
      (x a ^ i / (Nat.factorial i : ℝ)) * Real.exp (-x a)) l (𝓝 0) := by
    induction N with
    | zero => simp [tendsto_const_nhds]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      have hk := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hx).div_const
        (Nat.factorial k : ℝ)
      rw [zero_div] at hk; simpa [div_mul_eq_mul_div] using ih.add hk
  filter_upwards [hsum_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with a ha
  have hmul := mul_le_mul_of_nonneg_right ha (Real.exp_pos (x a)).le
  rw [Finset.sum_mul] at hmul
  simp_rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul; linarith

/-- **Proposition `\ref{Kej}` (`L1222-1276`)**: For every $m, j \ge 0$, the power index of
$e_j^{(m)} = u_{m, 0} e_j^{(0)}$ with respect to `weightedShiftOp b r hr` equals $\sqrt{r_j}$. -/
theorem powerIndex_basisVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (hr0 : r 0 = 1) (m j : ℕ) :
    powerIndex (weightedShiftOp b r hr) (basisVec b m j) = Real.sqrt (r j) := by
  let _ := nontrivial_of_range0_basis b; have hub := bound_pos_of_basis' b
  have hT := isQuasinilpotentOp_weightedShiftOp hmul r hr
  have hproj := norm_proj_le_one_of_multiplier b hmul
  have hupp : powerIndex (weightedShiftOp b r hr) (basisVec b m j) ≤ Real.sqrt (r j) :=
    powerIndex_le_of_exp_upper hT (basisVec_ne_zero b m j) (Real.sqrt_nonneg _)
      (mul_pos hub (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)
      (fun {lam} hlam ↦ norm_resolvent_basisVec_le_exp hb hmul r hr hlam m j)
      (fun {lam} hlam ↦ norm_resolvent_weightedShiftOp_ge_complex hb hmul hproj r hr hr0 hlam)
  refine le_antisymm hupp ?_
  rcases eq_or_lt_of_le (hr j).1 with hrj0 | hrj_pos
  · rw [← hrj0, Real.sqrt_zero]; exact hT.powerIndex_nonneg (basisVec_ne_zero b m j)
  · let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹; let lam : ℕ → ℂ := fun n ↦ (t n : ℂ)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have hlam_ne : ∀ n, lam n ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
    have hlam_tend0 : Tendsto lam atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp <| tendsto_inv_atTop_zero.comp <|
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).congr fun _ ↦ (rfl)
    have hu_tend : Tendsto (fun n ↦ 1 / Real.sqrt ‖lam n‖) atTop atTop :=
      tendsto_inv_sqrt_norm_nhdsNE_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlam_tend0, Eventually.of_forall hlam_ne⟩)
    have htail_ev := exp_tail_half_eventually
      (hu_tend.const_mul_atTop (Real.sqrt_pos.mpr hrj_pos)) (2 * m + 2)
    let C₁ : ℝ := (1 / (u.bound * (Real.pi ^ 2 / 6))) *
      ((Nat.factorial (2 * m) : ℝ) / (2 * r j ^ (m + 1))) / 2
    have hC₁ : 0 < C₁ := by positivity
    have hnum_ev : ∀ᶠ n : ℕ in atTop, C₁ * (Real.sqrt ‖lam n‖) ^ (2 * m + 1) *
        Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) ≤
        ‖resolvent (weightedShiftOp b r hr) (lam n) (basisVec b m j)‖ := by
      filter_upwards [htail_ev, hu_tend.eventually_gt_atTop 1] with n htail hu1
      have hlam_cast : (‖lam n‖ : ℂ) = lam n := by
        simp [lam, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
      have hbase := norm_resolvent_basisVec_ge hb hmul hproj r hr hrj_pos (hlam_ne n) (m := m)
      rw [hlam_cast] at hbase
      have hsq_pos : 0 < Real.sqrt ‖lam n‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr (hlam_ne n))
      have hsq_lt : Real.sqrt ‖lam n‖ < 1 := by simpa using (lt_div_iff₀ hsq_pos).mp hu1
      have hpow_m : (Real.sqrt ‖lam n‖) ^ (2 * m + 1) = Real.sqrt ‖lam n‖ * ‖lam n‖ ^ m := by
        rw [pow_succ', pow_mul, Real.sq_sqrt (norm_nonneg _)]
      have hsum_eq : ∑ i ∈ Finset.range (2 * m + 2),
          Real.sqrt (r j) ^ i / ((Nat.factorial i : ℝ) * Real.sqrt ‖lam n‖ ^ i) =
          ∑ i ∈ Finset.range (2 * m + 2),
            (Real.sqrt (r j) * (1 / Real.sqrt ‖lam n‖)) ^ i / (Nat.factorial i : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, one_div, inv_pow]; field_simp
      rw [← hsum_eq] at htail; simp_rw [mul_one_div] at htail
      have hden_le : r j ^ (m + 1) * (1 + Real.sqrt ‖lam n‖) ≤ 2 * r j ^ (m + 1) := by
        nlinarith [pow_pos hrj_pos (m + 1)]
      refine le_trans ?_ hbase
      calc C₁ * (Real.sqrt ‖lam n‖) ^ (2 * m + 1) *
              Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖)
          = (1 / (u.bound * (Real.pi ^ 2 / 6))) * ((Nat.factorial (2 * m) : ℝ) *
              Real.sqrt ‖lam n‖ * ‖lam n‖ ^ m / (2 * r j ^ (m + 1))) *
              (Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) / 2) := by
            dsimp [C₁]; rw [hpow_m]; ring
        _ ≤ _ := by gcongr
    exact le_powerIndex_of_exp_lower hT (basisVec_ne_zero b m j) (Real.sqrt_pos.mpr hrj_pos) hC₁
      (by positivity) (2 * m + 1) hlam_ne hlam_tend0 hnum_ev
      ((hu_tend.eventually_gt_atTop 1).mono fun n hu1 ↦
        resolvent_weightedShiftOp_exp_upper hmul r hr (hlam_ne n) hu1)

/-- **Proposition `\ref{R:lsubset}` (`L1278-1286`)**: If
$\lceil \{\sqrt{r_k} : k \ge 0\} \rceil = \sigma$, then $\sigma \subseteq \Lambda(T)$. -/
theorem subset_powerSet_weightedShiftOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (hr0 : r 0 = 1)
    {σ : Set ℝ} (hrc : rightClosure (Set.range fun k : ℕ ↦ Real.sqrt (r k)) = σ) :
    σ ⊆ powerSet (weightedShiftOp b r hr) := by
  let _ := nontrivial_of_range0_basis b
  rw [← hrc]
  refine rightClosure_subset_of_isRightClosed ?_
    (isQuasinilpotentOp_weightedShiftOp hmul r hr).isRightClosed_powerSet
  rintro _ ⟨k, rfl⟩
  exact mem_powerSet_iff.mpr
    ⟨basisVec b 0 k, basisVec_ne_zero b 0 k, powerIndex_basisVec hb hmul r hr hr0 0 k⟩

end PropKejAndLeftSubset

section PropSubsetl

private lemma coordFunctional_exists_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : MatrixUnitSystem X}
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    {x : X} (hx : x ≠ 0) : ∃ j m : ℕ, coordFunctional b j m x ≠ 0 := by
  by_contra! hall
  have hdiag0 : ∀ m : ℕ, u.op m m x = 0 := fun m ↦ by
    let y : LinearMap.range (u.op 0 0).toLinearMap := projRange0 u (u.op 0 m x)
    have hy0 : y = 0 := by
      have hhas := b.expansion y
      have hzero : (fun j : ℕ ↦ b.coord j y • b j) = 0 := by
        ext j; dsimp only [Pi.zero_apply]
        rw [← coordFunctional_apply b j m x, hall j m, zero_smul]
      rw [hzero] at hhas; exact hhas.unique hasSum_zero
    have hop0m : u.op 0 m x = 0 := by
      have hcoe := congrArg Subtype.val hy0
      rwa [projRange0_apply_coe, u.op_op_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        at hcoe
    calc u.op m m x = u.op m 0 (u.op 0 m x) := by simp
      _ = 0 := by rw [hop0m, map_zero]
  have hsum0 : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u.op k k x) = 0 := by ext N; simp [hdiag0]
  have ht := u.tendsto_sum_diag x; rw [hsum0] at ht
  exact hx (tendsto_nhds_unique ht tendsto_const_nhds)

private lemma multiplier_pow_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (b : UnconditionalSchauderBasis ℕ ℂ Y) (a : ℓ^∞(ℕ, ℂ)) (k : ℕ) :
    b.multiplier a ^ k = b.multiplier (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, UnconditionalSchauderBasis.multiplier_one,
      ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ContinuousLinearMap.mul_def,
      ← UnconditionalSchauderBasis.multiplier_mul]

private def diagTruncSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : MatrixUnitSystem X}
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (x : X) (m : ℕ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun j ↦ if coordFunctional b j m x = 0 then 0 else (r j : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩; dsimp only; split_ifs
    · simp
    · obtain ⟨h0, h1⟩ := hr j; simpa [Complex.norm_real, Real.norm_of_nonneg h0] using h1⟩⟩

private lemma diagOpA0_pow_projRange0_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (x : X) (m k : ℕ) :
    (diagOpA0 b r hr ^ k) (projRange0 u (u.op 0 m x)) =
      (b.multiplier (diagTruncSeq b r hr x m) ^ k) (projRange0 u (u.op 0 m x)) := by
  let y := projRange0 u (u.op 0 m x)
  rw [diagOpA0_pow_eq, multiplier_pow_eq]
  have hzero : (fun j : ℕ ↦ b.coord j (b.multiplier (diagMultiplierSeq r hr ^ k) y -
      b.multiplier (diagTruncSeq b r hr x m ^ k) y) • b j) = 0 := by
    ext j
    have htr : diagTruncSeq b r hr x m j =
        if coordFunctional b j m x = 0 then 0 else (r j : ℂ) := (rfl)
    rw [Pi.zero_apply, map_sub, UnconditionalSchauderBasis.coord_multiplier,
      UnconditionalSchauderBasis.coord_multiplier, lp.infty_coeFn_pow, lp.infty_coeFn_pow,
      Pi.pow_apply, Pi.pow_apply, diagMultiplierSeq_apply, htr]
    dsimp only [y]; rw [← coordFunctional_apply b j m x]
    split_ifs with hj
    · rw [hj, mul_zero, mul_zero, sub_self, zero_smul]
    · rw [sub_self, zero_smul]
  exact sub_eq_zero.mp ((b.expansion _).unique (hzero ▸ hasSum_zero))

private lemma shiftAlpha_one_le_one : shiftAlpha 1 1 ≤ 1 := by
  rw [shiftAlpha_def, one_pow, one_mul]; have hhas := hasSum_inv_add_succ_mul 0
  have hle : ∀ n : ℕ, (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * 1) : ℝ) ≤
      (((n : ℝ) + (0 : ℕ) + 1) * ((n : ℝ) + (0 : ℕ) + 2))⁻¹ := fun n ↦ by
    rw [Nat.cast_zero, add_zero, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact_mod_cast (show Nat.factorial (2 * n) * ((n + 1) * (n + 2)) ≤
        Nat.factorial (2 * n + 2 * 1) by
      rw [mul_one, show 2 * n + 2 = (2 * n + 1) + 1 by rfl, Nat.factorial_succ,
        Nat.factorial_succ]
      exact (Nat.mul_le_mul_left _
        (show (n + 1) * (n + 2) ≤ (2 * n + 1) * (2 * n + 2) by nlinarith)).trans_eq (by ring))
  exact ((summable_factorial_ratio 1 le_rfl).tsum_le_tsum hle hhas.summable).trans_eq
    (by simpa using hhas.tsum_eq)

private lemma summable_weightedShiftOp_pow_terms {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun m : ℕ ↦ ((Nat.factorial (2 * m) : ℂ) /
        (Nat.factorial (2 * m + 2 * k) : ℂ)) •
      blockRange0Op u (diagOpA0 b r hr ^ k) (m + k) m := by
  refine Summable.of_norm_bounded ((summable_factorial_ratio k hk).mul_left (u.bound ^ 2))
    fun m ↦ ?_
  rw [norm_smul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_blockRange0Op_le u _ (m + k) m).trans
    (mul_le_of_le_one_right (sq_nonneg _) (norm_diagOpA0_pow_le hmul r hr k))) (by positivity)

/-- **Repaired Proposition `\ref{T:subsetl}` (`L1289-1326`)**: For any $x \neq 0$, taking the
supremum over all $m \ge 0$ (not only $m > 0$) gives $k_T(x) \le \sqrt{l}$. -/
theorem powerIndex_le_sqrt_sup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (hr0 : r 0 = 1) {x : X} (hx : x ≠ 0) :
    powerIndex (weightedShiftOp b r hr) x ≤
      Real.sqrt (sSup {a : ℝ | ∃ j m : ℕ, coordFunctional b j m x ≠ 0 ∧ a = r j}) := by
  let _ := nontrivial_of_range0_basis b; have hub := bound_pos_of_basis' b
  have hT := isQuasinilpotentOp_weightedShiftOp hmul r hr
  have hproj := norm_proj_le_one_of_multiplier b hmul
  let S : Set ℝ := {a : ℝ | ∃ j m : ℕ, coordFunctional b j m x ≠ 0 ∧ a = r j}
  let l : ℝ := sSup S
  have hS_ne : S.Nonempty :=
    let ⟨j, m, h⟩ := coordFunctional_exists_ne_zero b hx; ⟨r j, j, m, h, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨j, _, _, rfl⟩; exact (hr j).2⟩
  have hl0 : 0 ≤ l :=
    let ⟨_, j, m, h, rfl⟩ := hS_ne; (hr j).1.trans (le_csSup hS_bdd ⟨j, m, h, rfl⟩)
  have hpow_bd : ∀ k : ℕ, 1 ≤ k → ‖(weightedShiftOp b r hr ^ k) x‖ ≤
      2 * u.bound ^ 2 * l ^ k / (Nat.factorial (2 * k) : ℝ) * ‖x‖ := fun k hk ↦ by
    have hterm_bd (m : ℕ) : ‖blockRange0Op u (diagOpA0 b r hr ^ k) (m + k) m x‖ ≤
        u.bound ^ 2 * l ^ k * ‖x‖ := by
      let d := diagTruncSeq b r hr x m
      have hd : ‖d‖ ≤ l := lp.norm_le_of_forall_le hl0 fun j ↦ by
        change ‖if coordFunctional b j m x = 0 then 0 else (r j : ℂ)‖ ≤ l
        split_ifs with hj
        · simpa using hl0
        · simpa [Complex.norm_real, Real.norm_of_nonneg (hr j).1] using
            le_csSup hS_bdd ⟨j, m, hj, rfl⟩
      have hdk : ‖d ^ k‖ ≤ l ^ k := lp.norm_le_of_forall_le (pow_nonneg hl0 k) fun j ↦ by
        rw [lp.infty_coeFn_pow, Pi.pow_apply, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((lp.norm_apply_le_norm ENNReal.top_ne_zero d j).trans hd) k
      have hp : ‖projRange0 u (u.op 0 m x)‖ ≤ u.bound * ‖x‖ :=
        (((projRange0 u).comp (u.op 0 m)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_projRange0_comp_op_le u m) (norm_nonneg x))
      rw [blockRange0Op_apply, diagOpA0_pow_projRange0_eq b r hr x m k, multiplier_pow_eq]
      calc ‖u.op (m + k) 0 (b.multiplier (d ^ k) (projRange0 u (u.op 0 m x))).1‖
          ≤ u.bound * ‖(b.multiplier (d ^ k) (projRange0 u (u.op 0 m x))).1‖ :=
            ((u.op (m + k) 0).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (u.norm_op_le_bound (m + k) 0) (norm_nonneg _))
        _ ≤ u.bound * (‖b.multiplier (d ^ k)‖ * ‖projRange0 u (u.op 0 m x)‖) := by
            gcongr; exact (b.multiplier (d ^ k)).le_opNorm _
        _ ≤ u.bound ^ 2 * l ^ k * ‖x‖ := (mul_le_mul_of_nonneg_left (mul_le_mul
            ((hmul (d ^ k)).trans hdk) hp (norm_nonneg _) (pow_nonneg hl0 k))
            u.bound_nonneg).trans_eq (by ring)
    have hα : shiftAlpha 1 k ≤ 2 / (Nat.factorial (2 * k) : ℝ) := (shiftAlpha_le 1 hk).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right zero_le_two shiftAlpha_one_le_one)
        (Nat.cast_nonneg _))
    have hser (m : ℕ) : ‖(((Nat.factorial (2 * m) : ℂ) / (Nat.factorial (2 * m + 2 * k) : ℂ)) •
        blockRange0Op u (diagOpA0 b r hr ^ k) (m + k) m) x‖ ≤ (u.bound ^ 2 * l ^ k * ‖x‖) *
        ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial (2 * m + 2 * k) : ℝ)) := by
      rw [smul_apply, norm_smul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm_bd m) (by positivity)
    have hvec := (summable_factorial_ratio k hk).mul_left (u.bound ^ 2 * l ^ k * ‖x‖)
    have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hser hvec
    calc ‖(weightedShiftOp b r hr ^ k) x‖
        ≤ ∑' m : ℕ, ‖(((Nat.factorial (2 * m) : ℂ) / (Nat.factorial (2 * m + 2 * k) : ℂ)) •
            blockRange0Op u (diagOpA0 b r hr ^ k) (m + k) m) x‖ := by
          rw [weightedShiftOp_pow_eq hmul r hr hk,
            tsum_apply (summable_weightedShiftOp_pow_terms hmul r hr hk)]
          exact norm_tsum_le_tsum_norm hnorm
      _ ≤ (u.bound ^ 2 * l ^ k * ‖x‖) * shiftAlpha 1 k := (hnorm.tsum_le_tsum hser hvec).trans_eq
          (by rw [tsum_mul_left, shiftAlpha_def, one_pow, one_mul])
      _ ≤ 2 * u.bound ^ 2 * l ^ k / (Nat.factorial (2 * k) : ℝ) * ‖x‖ :=
          (mul_le_mul_of_nonneg_left hα (by positivity)).trans_eq (by ring)
  have hres_bd : ∀ {lam : ℂ}, lam ≠ 0 → ‖resolvent (weightedShiftOp b r hr) lam x‖ ≤
      (2 * u.bound ^ 2 * ‖x‖) * ‖lam‖⁻¹ * Real.exp (Real.sqrt l / Real.sqrt ‖lam‖) :=
    fun {lam} hlam ↦ by
      have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      let y : ℝ := Real.sqrt l / Real.sqrt ‖lam‖
      have hhas := hasSum_apply (hasSum_resolvent_weightedShiftOp hmul r hr hlam) x
      have hterm : ∀ k : ℕ, ‖(lam ^ (k + 1))⁻¹ • ((weightedShiftOp b r hr ^ k) x)‖ ≤
          (2 * u.bound ^ 2 * ‖x‖ * ‖lam‖⁻¹) * (y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) := by
        rintro (_ | k)
        · have hub1 : 1 ≤ 2 * u.bound ^ 2 := by nlinarith [u.one_le_bound]
          simp only [pow_zero, zero_add, pow_one, one_apply_eq_self, norm_smul, norm_inv,
            Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          exact ((mul_le_mul_of_nonneg_right hub1 (by positivity)).trans_eq' (one_mul _)).trans_eq
            (by ring)
        · have hypow : y ^ (2 * (k + 1)) = l ^ (k + 1) / ‖lam‖ ^ (k + 1) := by
            dsimp [y]; rw [div_pow, pow_mul, pow_mul, Real.sq_sqrt hl0, Real.sq_sqrt hlam_pos.le]
          rw [norm_smul, norm_inv, Complex.norm_pow]
          refine (mul_le_mul_of_nonneg_left (hpow_bd (k + 1) (Nat.le_add_left 1 k))
            (by positivity)).trans_eq ?_
          rw [hypow, pow_succ']; field_simp [hlam_pos.ne']
      have hrhs := (summable_pow_div_factorial_even y).mul_left (2 * u.bound ^ 2 * ‖x‖ * ‖lam‖⁻¹)
      have hlhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs
      calc ‖resolvent (weightedShiftOp b r hr) lam x‖
          ≤ ∑' k : ℕ, ‖(lam ^ (k + 1))⁻¹ • ((weightedShiftOp b r hr ^ k) x)‖ := by
            rw [← hhas.tsum_eq]; exact norm_tsum_le_tsum_norm hlhs
        _ ≤ (2 * u.bound ^ 2 * ‖x‖ * ‖lam‖⁻¹) *
              ∑' k : ℕ, y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) :=
            (hlhs.tsum_le_tsum hterm hrhs).trans_eq tsum_mul_left
        _ ≤ (2 * u.bound ^ 2 * ‖x‖) * ‖lam‖⁻¹ * Real.exp (Real.sqrt l / Real.sqrt ‖lam‖) :=
            (mul_le_mul_of_nonneg_left (pow_div_factorial_even_sum_le_exp (by positivity))
              (by positivity)).trans_eq (by ring)
  exact powerIndex_le_of_exp_upper hT hx (Real.sqrt_nonneg _)
    (by have := norm_pos_iff.mpr hx; positivity) (by positivity) hres_bd
    fun {lam} hlam ↦ norm_resolvent_weightedShiftOp_ge_complex hb hmul hproj r hr hr0 hlam

end PropSubsetl

section PropSubsetrAndProp2

private lemma coordFunctional_weightedShiftOp_pow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (j s k : ℕ) (x : X) :
    coordFunctional b j s ((weightedShiftOp b r hr ^ k) x) =
      if k ≤ s then ((Nat.factorial (2 * (s - k)) : ℂ) / (Nat.factorial (2 * s) : ℂ)) *
        (r j : ℂ) ^ k * coordFunctional b j (s - k) x else 0 := by
  rcases k with _ | k
  · simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hk : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hhas : HasSum (fun m : ℕ ↦ (((Nat.factorial (2 * m) : ℂ) /
      (Nat.factorial (2 * m + 2 * (k + 1)) : ℂ)) •
        blockRange0Op u (diagOpA0 b r hr ^ (k + 1)) (m + (k + 1)) m) x)
      ((weightedShiftOp b r hr ^ (k + 1)) x) := by
    rw [weightedShiftOp_pow_eq hmul r hr hk]
    exact hasSum_apply (summable_weightedShiftOp_pow_terms hmul r hr hk).hasSum x
  have hhas_f :=
    hhas.map (coordFunctional b j s).toAddMonoidHom (coordFunctional b j s).continuous
  have hterm (m : ℕ) : coordFunctional b j s ((((Nat.factorial (2 * m) : ℂ) /
      (Nat.factorial (2 * m + 2 * (k + 1)) : ℂ)) •
        blockRange0Op u (diagOpA0 b r hr ^ (k + 1)) (m + (k + 1)) m) x) =
      if s = m + (k + 1) then ((Nat.factorial (2 * m) : ℂ) /
        (Nat.factorial (2 * m + 2 * (k + 1)) : ℂ)) *
        (r j : ℂ) ^ (k + 1) * coordFunctional b j m x else 0 := by
    rw [smul_apply, map_smul, smul_eq_mul, coordFunctional_apply, blockRange0Op_apply,
      projRange0_op_zero_op_zero]
    split_ifs with hs
    · rw [diagOpA0_pow_eq, UnconditionalSchauderBasis.coord_multiplier, lp.infty_coeFn_pow]
      simp [coordFunctional_apply]; ring
    · simp
  change (coordFunctional b j s).toAddMonoidHom ((weightedShiftOp b r hr ^ (k + 1)) x) = _
  have hcoe : ∀ z : X, (coordFunctional b j s).toAddMonoidHom z = coordFunctional b j s z :=
    fun _ ↦ (rfl)
  rw [← hhas_f.tsum_eq]; simp_rw [Function.comp_def, hcoe, hterm]
  split_ifs with hks
  · rw [tsum_eq_single (s - (k + 1)) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hm,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      show 2 * (s - (k + 1)) + 2 * (k + 1) = 2 * s by omega]
  · exact (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hks).trans tsum_zero

private def coeffA (m₀ N d : ℕ) : ℝ :=
  ((2 * ((d + N : ℕ) : ℝ) + 1) * (2 * ((d + N : ℕ) : ℝ) + 2))⁻¹ *
    ((Nat.factorial (2 * (d + m₀)) : ℝ) / (Nat.factorial (2 * (d + N + m₀)) : ℝ))

private lemma coeffA_nonneg (m₀ N d : ℕ) : 0 ≤ coeffA m₀ N d := by dsimp [coeffA]; positivity

private lemma lowerBoundFunctional_weightedShiftOp_pow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {x : X} {j m₀ : ℕ}
    (hm₀_min : ∀ m < m₀, coordFunctional b j m x = 0) (N : ℕ) :
    (Summable fun d : ℕ ↦ (coeffA m₀ N d : ℂ) * coordFunctional b j (d + m₀) x) ∧
      lowerBoundFunctional b m₀ j ((weightedShiftOp b r hr ^ N) x) = (r j : ℂ) ^ N *
        ∑' d : ℕ, (coeffA m₀ N d : ℂ) * coordFunctional b j (d + m₀) x := by
  have hproj := norm_proj_le_one_of_multiplier b hmul; let T := weightedShiftOp b r hr
  let g : ℕ → ℂ := fun n ↦ (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) *
    coordFunctional b j (n + m₀) ((T ^ N) x)
  have hg_sum : Summable g := (hasSum_apply (hasSum_lowerBoundFunctional hb hproj m₀ j)
    ((T ^ N) x)).summable.congr fun n ↦ by simp [g, smul_eq_mul]
  have hcoeff_sum : Summable fun d : ℕ ↦
      (coeffA m₀ N d : ℂ) * coordFunctional b j (d + m₀) x := by
    refine Summable.of_norm_bounded ((hasSum_inv_add_succ_mul N).summable.mul_left
      (2 * u.bound * ‖x‖)) fun d ↦ ?_
    have hfac : (Nat.factorial (2 * (d + m₀)) : ℝ) / (Nat.factorial (2 * (d + N + m₀)) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity)
    have hinv : ((2 * ((d + N : ℕ) : ℝ) + 1) * (2 * ((d + N : ℕ) : ℝ) + 2))⁻¹ ≤
        (((d : ℝ) + N + 1) * ((d : ℝ) + N + 2))⁻¹ :=
      inv_anti₀ (by positivity) (by push_cast; nlinarith)
    have hcA : ‖(coeffA m₀ N d : ℂ)‖ ≤ (((d : ℝ) + N + 1) * ((d : ℝ) + N + 2))⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg m₀ N d)]
      exact (mul_le_of_le_one_right (by positivity) hfac).trans hinv
    rw [norm_mul]; exact ((mul_le_mul hcA (((coordFunctional b j (d + m₀)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_coordFunctional_le hb hproj j _) (norm_nonneg x)))
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  refine ⟨hcoeff_sum, ?_⟩
  rw [lowerBoundFunctional_apply hb hproj]; change ∑' n : ℕ, g n = _
  rw [← hg_sum.sum_add_tsum_nat_add N]
  have hprefix : ∑ n ∈ Finset.range N, g n = 0 := Finset.sum_eq_zero fun n hn ↦ by
    have := Finset.mem_range.mp hn
    dsimp [g]; rw [coordFunctional_weightedShiftOp_pow hmul r hr j (n + m₀) N x]
    split_ifs <;> [rw [hm₀_min (n + m₀ - N) (by omega), mul_zero, mul_zero]; rw [mul_zero]]
  have hshift (d : ℕ) : g (d + N) =
      (r j : ℂ) ^ N * ((coeffA m₀ N d : ℂ) * coordFunctional b j (d + m₀) x) := by
    dsimp [g, coeffA]
    rw [coordFunctional_weightedShiftOp_pow hmul r hr j (d + N + m₀) N x,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), show d + N + m₀ - N = d + m₀ by omega]
    push_cast; ring
  simp_rw [hprefix, zero_add, hshift]; exact tsum_mul_left

private lemma factorial_two_mul_succ (n : ℕ) : (Nat.factorial (2 * (n + 1)) : ℝ) =
    (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private lemma factorial_two_mul_ratio_antitone {a b : ℕ} (hab : a ≤ b) (s : ℕ) :
    (Nat.factorial (2 * (a + s)) : ℝ) / (Nat.factorial (2 * (b + s)) : ℝ) ≤
      (Nat.factorial (2 * a) : ℝ) / (Nat.factorial (2 * b) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show a + (s + 1) = (a + s) + 1 by omega, show b + (s + 1) = (b + s) + 1 by omega,
      factorial_two_mul_succ (a + s), factorial_two_mul_succ (b + s), mul_div_mul_comm]
    have hstep : ((2 * ((a + s : ℕ) : ℝ) + 2) * (2 * ((a + s : ℕ) : ℝ) + 1)) /
        ((2 * ((b + s : ℕ) : ℝ) + 2) * (2 * ((b + s : ℕ) : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; gcongr
    exact (mul_le_mul hstep ih (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma coeffA_ratio_le (m₀ N d : ℕ) : coeffA m₀ N (d + 1) ≤ coeffA m₀ N 0 *
    ((2 * (m₀ : ℝ) + 1) * (2 * (m₀ : ℝ) + 2)) * (((d : ℝ) + N + 1) * ((d : ℝ) + N + 2))⁻¹ := by
  dsimp [coeffA]; rw [Nat.zero_add]
  have hanti := factorial_two_mul_ratio_antitone (a := m₀ + 1) (b := N + m₀ + 1) (by omega) d
  rw [show m₀ + 1 + d = d + 1 + m₀ by omega,
    show N + m₀ + 1 + d = d + 1 + N + m₀ by omega] at hanti
  have h1step : (Nat.factorial (2 * (m₀ + 1)) : ℝ) / (Nat.factorial (2 * (N + m₀ + 1)) : ℝ) ≤
      ((Nat.factorial (2 * m₀) : ℝ) / (Nat.factorial (2 * (N + m₀)) : ℝ)) *
        (((2 * (m₀ : ℝ) + 1) * (2 * (m₀ : ℝ) + 2)) /
          ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 2))) := by
    rw [factorial_two_mul_succ m₀, factorial_two_mul_succ (N + m₀)]
    have heq : ((2 * (m₀ : ℝ) + 2) * (2 * (m₀ : ℝ) + 1) * (Nat.factorial (2 * m₀) : ℝ)) /
        ((2 * ((N + m₀ : ℕ) : ℝ) + 2) * (2 * ((N + m₀ : ℕ) : ℝ) + 1) *
          (Nat.factorial (2 * (N + m₀)) : ℝ)) =
        ((Nat.factorial (2 * m₀) : ℝ) / (Nat.factorial (2 * (N + m₀)) : ℝ)) *
          (((2 * (m₀ : ℝ) + 1) * (2 * (m₀ : ℝ) + 2)) /
            ((2 * ((N + m₀ : ℕ) : ℝ) + 1) * (2 * ((N + m₀ : ℕ) : ℝ) + 2))) := by field_simp
    have hden : (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 2) ≤
        (2 * ((N + m₀ : ℕ) : ℝ) + 1) * (2 * ((N + m₀ : ℕ) : ℝ) + 2) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m₀]
    rw [heq]; exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
  have hd_le : ((d : ℝ) + N + 1) * ((d : ℝ) + N + 2) ≤
      (2 * ((d + 1 + N : ℕ) : ℝ) + 1) * (2 * ((d + 1 + N : ℕ) : ℝ) + 2) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
  exact (mul_le_mul (inv_anti₀ (by positivity) hd_le) (hanti.trans h1step)
    (by positivity) (by positivity)).trans_eq (by ring)

private lemma norm_lowerBoundFunctional_pow_ge
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {x : X} {j m₀ : ℕ}
    (hm₀_ne : coordFunctional b j m₀ x ≠ 0)
    (hm₀_min : ∀ m < m₀, coordFunctional b j m x = 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (‖coordFunctional b j m₀ x‖ / 2) * r j ^ N * coeffA m₀ N 0 ≤
        ‖lowerBoundFunctional b m₀ j ((weightedShiftOp b r hr ^ N) x)‖ := by
  have hproj := norm_proj_le_one_of_multiplier b hmul
  have ha₀ : 0 < ‖coordFunctional b j m₀ x‖ := norm_pos_iff.mpr hm₀_ne
  let K₀ : ℝ := (2 * u.bound * ‖x‖) * ((2 * (m₀ : ℝ) + 1) * (2 * (m₀ : ℝ) + 2))
  refine ⟨Nat.ceil (2 * K₀ / ‖coordFunctional b j m₀ x‖), fun N hN ↦ ?_⟩
  obtain ⟨hsum, heq⟩ := lowerBoundFunctional_weightedShiftOp_pow hb hmul r hr hm₀_min N
  rw [heq, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr j).1]
  have htail_sum := (summable_nat_add_iff 1).mpr hsum
  have htail_bd : ‖∑' d : ℕ, (coeffA m₀ N (d + 1) : ℂ) * coordFunctional b j (d + 1 + m₀) x‖ ≤
      (‖coordFunctional b j m₀ x‖ / 2) * coeffA m₀ N 0 := by
    let M₁ : ℝ := K₀ * coeffA m₀ N 0
    have hterm_bd (d : ℕ) : ‖(coeffA m₀ N (d + 1) : ℂ) * coordFunctional b j (d + 1 + m₀) x‖ ≤
        M₁ * (((d : ℝ) + N + 1) * ((d : ℝ) + N + 2))⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg m₀ N (d + 1))]
      have hc1 : ‖coordFunctional b j (d + 1 + m₀) x‖ ≤ 2 * u.bound * ‖x‖ :=
        ((coordFunctional b j (d + 1 + m₀)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_coordFunctional_le hb hproj j _) (norm_nonneg x))
      exact (mul_le_mul (coeffA_ratio_le m₀ N d) hc1 (norm_nonneg _) (mul_nonneg
        (mul_nonneg (coeffA_nonneg m₀ N 0) (by positivity)) (by positivity))).trans_eq
        (by dsimp [M₁, K₀]; ring)
    have hrhs := (hasSum_inv_add_succ_mul N).summable.mul_left M₁
    have hK : K₀ / ((N : ℝ) + 1) ≤ ‖coordFunctional b j m₀ x‖ / 2 := by
      have hc : 2 * K₀ / ‖coordFunctional b j m₀ x‖ < (N : ℝ) + 1 :=
        lt_of_le_of_lt ((Nat.le_ceil _).trans (by exact_mod_cast hN)) (lt_add_one _)
      rw [div_lt_iff₀ ha₀] at hc; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    exact (norm_tsum_le_tsum_norm htail_sum.norm).trans <| ((htail_sum.norm.tsum_le_tsum
      hterm_bd hrhs).trans_eq (by rw [tsum_mul_left, (hasSum_inv_add_succ_mul N).tsum_eq])).trans
      ((mul_le_mul_of_nonneg_right hK (coeffA_nonneg m₀ N 0)).trans_eq' (by dsimp [M₁]; ring))
  have hrev : (‖coordFunctional b j m₀ x‖ / 2) * coeffA m₀ N 0 ≤
      ‖∑' d : ℕ, (coeffA m₀ N d : ℂ) * coordFunctional b j (d + m₀) x‖ := by
    rw [hsum.tsum_eq_zero_add, Nat.zero_add]
    let B := ∑' d : ℕ, (coeffA m₀ N (d + 1) : ℂ) * coordFunctional b j (d + 1 + m₀) x
    have htri := norm_sub_le ((coeffA m₀ N 0 : ℂ) * coordFunctional b j m₀ x + B) B
    rw [add_sub_cancel_right] at htri
    have hmain : ‖(coeffA m₀ N 0 : ℂ) * coordFunctional b j m₀ x‖ =
        ‖coordFunctional b j m₀ x‖ * coeffA m₀ N 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg m₀ N 0), mul_comm]
    linarith [htail_bd]
  exact (mul_le_mul_of_nonneg_left hrev (pow_nonneg (hr j).1 N)).trans_eq' (by ring)

private lemma continuous_resolvent_circle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦ resolvent T ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let lam : ℝ → ℂ := fun θ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hmap : Continuous (fun θ : ℝ ↦ algebraMap ℂ (X →L[ℂ] X) (lam θ) - T) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).smul continuous_const).sub
        continuous_const
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have hu := hT.isUnit_sub (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
    (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)))
  have hinv : ContinuousAt Ring.inverse (algebraMap ℂ (X →L[ℂ] X) (lam θ) - T) := by
    simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  exact ContinuousAt.comp (f := fun θ' : ℝ ↦ algebraMap ℂ (X →L[ℂ] X) (lam θ') - T)
    hinv hmap.continuousAt

private lemma exists_angle_norm_resolvent_ge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (m₀ j : ℕ) (x : X)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ lam : ℂ, ‖lam‖ = t ∧
      ‖lowerBoundFunctional b m₀ j ((weightedShiftOp b r hr ^ N) x)‖ /
          (2 * u.bound * t ^ (N + 1)) ≤ ‖resolvent (weightedShiftOp b r hr) lam x‖ := by
  let _ := nontrivial_of_range0_basis b; have hub := bound_pos_of_basis' b
  have hproj := norm_proj_le_one_of_multiplier b hmul; let T := weightedShiftOp b r hr
  have hT := isQuasinilpotentOp_weightedShiftOp hmul r hr; let φ := lowerBoundFunctional b m₀ j
  let lam : ℝ → ℂ := fun θ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hlam_norm (θ : ℝ) : ‖lam θ‖ = t := by
    simp [lam, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp_ofReal_mul_I]
  have hlam_ne (θ : ℝ) : lam θ ≠ 0 := norm_ne_zero_iff.mp ((hlam_norm θ).symm ▸ ht.ne')
  let F : ℕ → ℝ → ℂ := fun k θ ↦ (φ ((T ^ k) x) * ((t : ℂ) ^ (k + 1))⁻¹) *
    Complex.exp (((N : ℤ) - (k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hF_sum (θ : ℝ) : HasSum (fun k ↦ F k θ)
      (φ (resolvent T (lam θ) x) * Complex.exp (((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    have hres := (hasSum_apply (hasSum_resolvent_weightedShiftOp hmul r hr (hlam_ne θ)) x).map
      φ.toAddMonoidHom φ.continuous
    refine (hres.mul_right _).congr_fun fun k ↦ ?_
    dsimp [F, Function.comp_def]; rw [smul_apply, map_smul, smul_eq_mul]
    have hlam_pow : lam θ ^ (k + 1) =
        (t : ℂ) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [lam]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hexp : Complex.exp (((N : ℤ) - (k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (-(((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hlam_pow, mul_inv, ← Complex.exp_neg, hexp]; ring
  have hF_int (k : ℕ) : Integrable (F k) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ((continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).integrableOn_Icc
        (a := 0) (b := 2 * Real.pi)).mono_set Set.Ioc_subset_Icc_self
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖F k θ‖ := by
    have hpow_bd : Summable fun k : ℕ ↦ (t ^ (k + 1))⁻¹ * ‖(T ^ k) x‖ := by
      let C := max 1 (2 * u.bound ^ 2)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial t⁻¹).mul_left (C * ‖x‖ * t⁻¹))
      have htk : ‖(T ^ k) x‖ ≤ C * ‖x‖ / (Nat.factorial k : ℝ) := by
        rcases k with _ | k
        · simpa using le_mul_of_one_le_left (norm_nonneg x) (le_max_left 1 _)
        · have hbd := ((norm_weightedShiftOp_pow_le_factorial hmul r hr
              (Nat.le_add_left 1 k)).trans (div_le_div_of_nonneg_right (le_max_right 1 _)
              (Nat.cast_nonneg _))).trans (div_le_div_of_nonneg_left (by positivity)
              (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr (Nat.factorial_le
                (by omega : k + 1 ≤ 2 * (k + 1)))))
          exact ((T ^ (k + 1)).le_opNorm x).trans
            ((mul_le_mul_of_nonneg_right hbd (norm_nonneg x)).trans_eq (by ring))
      rw [pow_succ', mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left htk (by positivity)).trans_eq (by ring)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hpow_bd.mul_left (2 * Real.pi * ‖φ‖))
    have hnc (θ : ℝ) : ‖F k θ‖ = ‖φ ((T ^ k) x)‖ * (t ^ (k + 1))⁻¹ := by
      dsimp [F]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht.le, show ((N : ℤ) - (k : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          ((((N : ℤ) - (k : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (φ.le_opNorm _) (by positivity))
      (by positivity)).trans_eq (by ring)
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htot_eq : ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        φ (resolvent T (lam θ) x) * Complex.exp (((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hsum_int.tsum_eq]; exact integral_congr_ae (ae_of_all _ fun θ ↦ (hF_sum θ).tsum_eq)
  have hterm_int (k : ℕ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
      if k = N then (2 * Real.pi : ℂ) * (φ ((T ^ N) x) * ((t : ℂ) ^ (N + 1))⁻¹) else 0 := by
    dsimp [F]; rw [intervalIntegral.integral_const_mul]
    split_ifs with hkN
    · subst hkN; simp; ring
    · have hc : (((N : ℤ) - (k : ℤ) : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (by omega : (N : ℤ) ≠ k)) Complex.I_ne_zero
      rw [show (fun θ : ℝ ↦ Complex.exp (((N : ℤ) - (k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
          fun θ : ℝ ↦ Complex.exp ((((N : ℤ) - (k : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) from
          funext fun θ ↦ by congr 1; ring,
        integral_exp_mul_complex hc (a := (0 : ℝ)) (b := 2 * Real.pi),
        show (((N : ℤ) - (k : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (((N : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]; simp
  simp_rw [hterm_int] at htot_eq
  rw [tsum_eq_single N fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htot_eq
  have hcont_g : Continuous fun θ : ℝ ↦ ‖φ (resolvent T (lam θ) x)‖ :=
    (φ.continuous.comp ((continuous_resolvent_circle hT ht).clm_apply continuous_const)).norm
  obtain ⟨θ₀, _, hθ₀_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ hcont_g.continuousOn
  have hint_le : (2 * Real.pi) * (‖φ ((T ^ N) x)‖ * (t ^ (N + 1))⁻¹) ≤
      ‖φ (resolvent T (lam θ₀) x)‖ * (2 * Real.pi) := by
    have hnorm_tot : ‖(2 * Real.pi : ℂ) * (φ ((T ^ N) x) * ((t : ℂ) ^ (N + 1))⁻¹)‖ =
        (2 * Real.pi) * (‖φ ((T ^ N) x)‖ * (t ^ (N + 1))⁻¹) := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_mul, norm_mul,
        norm_inv, Complex.norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le, Real.norm_of_nonneg ht.le]
    rw [← hnorm_tot, htot_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos Real.two_pi_pos])
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_mul, show ((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
        ((((N + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hθ₀_max (Set.Ioc_subset_Icc_self hθ)
  have hdiv : ‖φ ((T ^ N) x)‖ / t ^ (N + 1) ≤ ‖φ (resolvent T (lam θ₀) x)‖ := by
    rw [← mul_le_mul_iff_right₀ Real.two_pi_pos, div_eq_mul_inv]; linarith
  have hphi : ‖φ (resolvent T (lam θ₀) x)‖ ≤ 2 * u.bound * ‖resolvent T (lam θ₀) x‖ :=
    (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_lowerBoundFunctional_le hb hproj m₀ j) (norm_nonneg _))
  refine ⟨lam θ₀, hlam_norm θ₀, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hbd := mul_le_mul_of_nonneg_right (hdiv.trans hphi) (pow_nonneg ht.le (N + 1))
  rw [div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')] at hbd; exact hbd.trans_eq (by ring)

private lemma nat_factorial_add_le (k d : ℕ) :
    Nat.factorial (k + d) ≤ (k + d) ^ d * Nat.factorial k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    exact ((Nat.mul_le_mul_left _ ih).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ 1) _)))).trans_eq (by ring)

private lemma pow_div_factorial_ge_exp_div (M : ℕ) :
    Real.exp (M : ℝ) / (2 * (M : ℝ) + 2) ≤ (M : ℝ) ^ M / (Nat.factorial M : ℝ) := by
  have hMfac : ∀ k ≤ M,
      (M : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (M : ℝ) ^ M / (Nat.factorial M : ℝ) := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (nat_factorial_add_le k d |> Nat.mul_le_mul_left ((k + d) ^ k)).trans_eq
      (by rw [pow_add]; ring)
  have htail (s : ℕ) : (M : ℝ) ^ (M + s) / (Nat.factorial (M + s) : ℝ) ≤
      ((M : ℝ) ^ M / (Nat.factorial M : ℝ)) * ((M : ℝ) / ((M : ℝ) + 1)) ^ s := by
    have hnatN : (M + 1) ^ s * Nat.factorial M ≤ Nat.factorial (M + s) := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [← add_assoc, Nat.factorial_succ, pow_succ]
        nlinarith [show M + 1 ≤ M + s + 1 by omega]
    rw [pow_add, div_pow, ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [mul_comm]; exact_mod_cast hnatN)
  have hexp : Real.exp (M : ℝ) = ∑' n : ℕ, (M : ℝ) ^ n / (Nat.factorial n : ℝ) := by
    simp [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := ((Real.summable_pow_div_factorial (M : ℝ)).sum_add_tsum_nat_add M).symm
  have hsum1 : ∑ k ∈ Finset.range M, (M : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      (M : ℝ) * ((M : ℝ) ^ M / (Nat.factorial M : ℝ)) :=
    (Finset.sum_le_sum fun k hk ↦ hMfac k (Finset.mem_range.mp hk).le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hq_lt : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hsum_t : Summable fun s : ℕ ↦ (M : ℝ) ^ (M + s) / (Nat.factorial (M + s) : ℝ) := by
    simpa [add_comm] using (summable_nat_add_iff M).mpr (Real.summable_pow_div_factorial (M : ℝ))
  have hsum2 : ∑' s : ℕ, (M : ℝ) ^ (s + M) / (Nat.factorial (s + M) : ℝ) ≤
      ((M : ℝ) + 1) * ((M : ℝ) ^ M / (Nat.factorial M : ℝ)) := by
    simp_rw [add_comm _ M]
    refine (hsum_t.tsum_le_tsum htail ((summable_geometric_of_lt_one (by positivity)
      hq_lt).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq_lt,
      show 1 - (M : ℝ) / ((M : ℝ) + 1) = ((M : ℝ) + 1)⁻¹ by field_simp; ring, inv_inv, mul_comm]
  rw [div_le_iff₀ (by positivity), hexp, hsplit]
  nlinarith [show 0 ≤ (M : ℝ) ^ M / (Nat.factorial M : ℝ) by positivity]

/-- **Proposition `\ref{T:subsetr}` (`L1328-1410`)**: If there exists $n_0 \ge 0$ such that
$f_j^{(n_0)}(x) \neq 0$, then $k_T(x) \ge \sqrt{r_j}$. -/
theorem sqrt_le_powerIndex_of_coordFunctional_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {x : X} {j n₀ : ℕ}
    (hn₀ : coordFunctional b j n₀ x ≠ 0) :
    Real.sqrt (r j) ≤ powerIndex (weightedShiftOp b r hr) x := by
  let _ := nontrivial_of_range0_basis b; have hub := bound_pos_of_basis' b
  have hT := isQuasinilpotentOp_weightedShiftOp hmul r hr
  have hx : x ≠ 0 := fun h0 ↦ hn₀ (by rw [h0, map_zero])
  rcases eq_or_lt_of_le (hr j).1 with hrj0 | hrj_pos
  · rw [← hrj0, Real.sqrt_zero]; exact hT.powerIndex_nonneg hx
  classical
  let P : ℕ → Prop := fun m ↦ coordFunctional b j m x ≠ 0
  let m₀ : ℕ := Nat.find (⟨n₀, hn₀⟩ : ∃ m, P m)
  have hm₀_ne : coordFunctional b j m₀ x ≠ 0 := Nat.find_spec (⟨n₀, hn₀⟩ : ∃ m, P m)
  have hm₀_min : ∀ m < m₀, coordFunctional b j m x = 0 := fun m hm ↦
    not_not.mp (Nat.find_min (⟨n₀, hn₀⟩ : ∃ m, P m) hm)
  obtain ⟨N₀, hN₀⟩ := norm_lowerBoundFunctional_pow_ge hb hmul r hr hm₀_ne hm₀_min
  let N_seq : ℕ → ℕ := fun n ↦ n + N₀ + 1; let M_seq : ℕ → ℕ := fun n ↦ 2 * N_seq n
  let t_seq : ℕ → ℝ := fun n ↦ r j / (M_seq n : ℝ) ^ 2
  have hM_pos (n : ℕ) : 0 < (M_seq n : ℝ) := by dsimp [M_seq, N_seq]; positivity
  have ht_pos (n : ℕ) : 0 < t_seq n := by dsimp [t_seq]; positivity
  choose lam hlam_norm hlam_res using fun n ↦
    exists_angle_norm_resolvent_ge hb hmul r hr m₀ j x (ht_pos n) (N_seq n)
  have hlam_ne (n : ℕ) : lam n ≠ 0 := norm_ne_zero_iff.mp ((hlam_norm n).symm ▸ (ht_pos n).ne')
  have ht_tend0 : Tendsto t_seq atTop (𝓝 0) := by
    have hM_tend : Tendsto (fun n : ℕ ↦ (M_seq n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp <|
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (N₀ : ℝ) + 1))).const_mul_atTop zero_lt_two).congr fun n ↦ by
          dsimp [M_seq, N_seq]; push_cast; ring
    simpa [t_seq] using tendsto_const_nhds.div_atTop hM_tend
  have hlam_tend0 : Tendsto lam atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (ht_tend0.congr fun n ↦ (hlam_norm n).symm)
  let u_seq : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ‖lam n‖
  have hu_tend : Tendsto u_seq atTop atTop := tendsto_inv_sqrt_norm_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlam_tend0, Eventually.of_forall hlam_ne⟩)
  let C₁ : ℝ := (‖coordFunctional b j m₀ x‖ * (Nat.factorial (2 * m₀) : ℝ)) /
    (96 * u.bound * r j * (2 * (m₀ : ℝ) + 1) ^ (2 * m₀))
  have ha₀ : 0 < ‖coordFunctional b j m₀ x‖ := norm_pos_iff.mpr hm₀_ne
  have hC₁ : 0 < C₁ := by positivity
  have hnum_ev : ∀ᶠ n : ℕ in atTop, C₁ * (Real.sqrt ‖lam n‖) ^ (2 * m₀ + 1) *
      Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) ≤
      ‖resolvent (weightedShiftOp b r hr) (lam n) x‖ := by
    filter_upwards [hu_tend.eventually_gt_atTop 1] with n hu1
    have hu_pos : 0 < u_seq n := zero_lt_one.trans hu1
    have hsq_u : Real.sqrt ‖lam n‖ = (u_seq n)⁻¹ := by dsimp [u_seq]; rw [one_div, inv_inv]
    have hM_eq : (M_seq n : ℝ) = Real.sqrt (r j) * u_seq n := by
      have hsq : Real.sqrt (t_seq n) = Real.sqrt (r j) / (M_seq n : ℝ) := by
        dsimp [t_seq]; rw [Real.sqrt_div hrj_pos.le, Real.sqrt_sq (hM_pos n).le]
      dsimp [u_seq]; rw [hlam_norm n, hsq, one_div, inv_div]
      field_simp [(Real.sqrt_pos.mpr hrj_pos).ne']
    have hM_le_u : (M_seq n : ℝ) ≤ u_seq n :=
      hM_eq ▸ mul_le_of_le_one_left hu_pos.le (Real.sqrt_le_one.mpr (hr j).2)
    have hM1 : (1 : ℝ) ≤ M_seq n := by dsimp [M_seq, N_seq]; exact_mod_cast (by omega : 1 ≤ _)
    have hfac_prod : (Nat.factorial (M_seq n + 2 * m₀) : ℝ) ≤
        (Nat.factorial (M_seq n) : ℝ) * ((2 * (m₀ : ℝ) + 1) * u_seq n) ^ (2 * m₀) := by
      refine (Nat.cast_le (α := ℝ).mpr (nat_factorial_add_le (M_seq n) (2 * m₀))).trans ?_
      rw [mul_comm _ (Nat.factorial (M_seq n))]; push_cast; gcongr; nlinarith
    have ht_pow : t_seq n ^ (N_seq n + 1) =
        r j ^ (N_seq n + 1) / ((M_seq n : ℝ) ^ M_seq n * (M_seq n : ℝ) ^ 2) := by
      dsimp [t_seq]; rw [div_pow, ← pow_mul, show 2 * (N_seq n + 1) = M_seq n + 2 by
        dsimp [M_seq]; omega, pow_add (M_seq n : ℝ)]
    have hcoeff_eq : coeffA m₀ (N_seq n) 0 = (((M_seq n : ℝ) + 1) * ((M_seq n : ℝ) + 2))⁻¹ *
        ((Nat.factorial (2 * m₀) : ℝ) / (Nat.factorial (M_seq n + 2 * m₀) : ℝ)) := by
      dsimp [coeffA]; rw [Nat.zero_add, Nat.zero_add,
        show 2 * (N_seq n + m₀) = M_seq n + 2 * m₀ by dsimp [M_seq]; omega,
        show 2 * (N_seq n : ℝ) = (M_seq n : ℝ) by dsimp [M_seq]; push_cast; ring]
    have hcomb : (‖coordFunctional b j m₀ x‖ / 2) * r j ^ N_seq n * coeffA m₀ (N_seq n) 0 /
          (2 * u.bound * t_seq n ^ (N_seq n + 1)) =
        ((‖coordFunctional b j m₀ x‖ * (Nat.factorial (2 * m₀) : ℝ)) / (4 * u.bound * r j)) *
          ((M_seq n : ℝ) ^ 2 / (((M_seq n : ℝ) + 1) * ((M_seq n : ℝ) + 2))) *
          ((M_seq n : ℝ) ^ M_seq n / (Nat.factorial (M_seq n) : ℝ)) *
          ((Nat.factorial (M_seq n) : ℝ) / (Nat.factorial (M_seq n + 2 * m₀) : ℝ)) := by
      rw [hcoeff_eq, ht_pow, pow_succ (r j)]; field_simp [hrj_pos.ne', hub.ne', (hM_pos n).ne']
      ring
    have h1_6 :
        (1 / 6 : ℝ) ≤ (M_seq n : ℝ) ^ 2 / (((M_seq n : ℝ) + 1) * ((M_seq n : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hpow_fac_ge : Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) / (4 * u_seq n) ≤
        (M_seq n : ℝ) ^ M_seq n / (Nat.factorial (M_seq n) : ℝ) := by
      rw [hsq_u, div_inv_eq_mul, ← hM_eq]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (by linarith)).trans (pow_div_factorial_ge_exp_div (M_seq n))
    have hfac_inv : ((2 * (m₀ : ℝ) + 1) * u_seq n)⁻¹ ^ (2 * m₀) ≤
        (Nat.factorial (M_seq n) : ℝ) / (Nat.factorial (M_seq n + 2 * m₀) : ℝ) := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hfac_prod
    refine le_trans ?_ ((div_le_div_of_nonneg_right (hN₀ (N_seq n) (by dsimp [N_seq]; omega))
      (by positivity)).trans (hlam_res n))
    rw [hcomb]
    refine (show C₁ * (Real.sqrt ‖lam n‖) ^ (2 * m₀ + 1) *
        Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) =
        ((‖coordFunctional b j m₀ x‖ * (Nat.factorial (2 * m₀) : ℝ)) / (4 * u.bound * r j)) *
          (1 / 6) * (Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam n‖) / (4 * u_seq n)) *
          ((2 * (m₀ : ℝ) + 1) * u_seq n)⁻¹ ^ (2 * m₀) by
      dsimp [C₁]; rw [hsq_u, pow_succ', mul_inv, mul_pow, inv_pow, inv_pow]; ring).trans_le ?_
    gcongr
  exact le_powerIndex_of_exp_lower hT hx (Real.sqrt_pos.mpr hrj_pos) hC₁
    (by positivity) (2 * m₀ + 1) hlam_ne hlam_tend0 hnum_ev
    ((hu_tend.eventually_gt_atTop 1).mono fun n hu1 ↦
      resolvent_weightedShiftOp_exp_upper hmul r hr (hlam_ne n) hu1)

/-- **Proposition `\ref{Prop2}` (`L1412-1420`)**: If $\Lambda$ is the power set of
`weightedShiftOp b r hr` and $\lceil \{\sqrt{r_k} : k \ge 0\} \rceil = \sigma$ with $r_0 = 1$,
then $\Lambda(T) \subseteq \sigma$. -/
theorem powerSet_weightedShiftOp_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {u : MatrixUnitSystem X}
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (hr0 : r 0 = 1)
    {σ : Set ℝ} (hrc : rightClosure (Set.range fun k : ℕ ↦ Real.sqrt (r k)) = σ) :
    powerSet (weightedShiftOp b r hr) ⊆ σ := by
  intro _ hk; rw [mem_powerSet_iff] at hk; rcases hk with ⟨x, hx, rfl⟩
  let S : Set ℝ := {a : ℝ | ∃ j m : ℕ, coordFunctional b j m x ≠ 0 ∧ a = r j}
  let E : Set ℝ := Real.sqrt '' S
  have hS_ne : S.Nonempty :=
    let ⟨j, m, h⟩ := coordFunctional_exists_ne_zero b hx; ⟨r j, j, m, h, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨j, _, _, rfl⟩; exact (hr j).2⟩
  have hE_ne : E.Nonempty := hS_ne.image Real.sqrt
  have hE_bdd : BddAbove E :=
    ⟨1, by rintro _ ⟨_, ⟨j, _, _, rfl⟩, rfl⟩; exact Real.sqrt_le_one.mpr (hr j).2⟩
  have hE_le : sSup E ≤ powerIndex (weightedShiftOp b r hr) x := csSup_le hE_ne <| by
    rintro _ ⟨_, ⟨j, m, h, rfl⟩, rfl⟩
    exact sqrt_le_powerIndex_of_coordFunctional_ne_zero hb hmul r hr h
  have hsqrt_eq : Real.sqrt (sSup S) = sSup E := by
    refine le_antisymm ?_
      (csSup_le hE_ne fun _ ⟨a, ha, hya⟩ ↦ hya ▸ Real.sqrt_le_sqrt (le_csSup hS_bdd ha))
    rw [Real.sqrt_le_iff]
    refine ⟨Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _),
      csSup_le hS_ne fun a ha ↦ ?_⟩
    have ha0 : 0 ≤ a := by rcases ha with ⟨j, _, _, rfl⟩; exact (hr j).1
    exact (Real.sq_sqrt ha0).symm.trans_le (by gcongr; exact le_csSup hE_bdd ⟨a, ha, rfl⟩)
  have heq : powerIndex (weightedShiftOp b r hr) x = sSup E :=
    le_antisymm ((powerIndex_le_sqrt_sup hb hmul r hr hr0 hx).trans hsqrt_eq.le) hE_le
  rw [heq, ← hrc, mem_rightClosure_iff]
  exact ⟨E, hE_ne, hE_bdd, by rintro _ ⟨_, ⟨j, _, _, rfl⟩, rfl⟩; exact ⟨j, rfl⟩, rfl⟩

end PropSubsetrAndProp2

section TheoremBAndWitnesses

/-- **Theorem `\ref{dlB}` ($\mathbb{N}$-indexed form, `L374-377`, `L1422-1427`)**: For any
complex Banach space `X` with matrix unit system `u` such that `ran (u.op 0 0)` has an
`ℕ`-indexed unconditional Schauder basis, every right-closed `σ ⊆ [0, 1]` containing `1` is the
power set of a quasinilpotent operator `T : X →L[ℂ] X`. -/
theorem theoremB_nat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (u : MatrixUnitSystem X)
    (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    {σ : Set ℝ} (hσ_sub : σ ⊆ Set.Icc 0 1) (hσ_rc : IsRightClosed σ) (h1 : (1 : ℝ) ∈ σ) :
    ∃ T : X →L[ℂ] X, IsQuasinilpotentOp T ∧ powerSet T = σ := by
  obtain ⟨r, hr0, hr, hrc⟩ := exists_seq_sqrt_rightClosure_eq hσ_sub hσ_rc h1
  obtain ⟨Y, _, _, _, e, b', hb', hmul', _, _⟩ := exists_section4_renorm u b₀
  let _ := nontrivial_of_range0_basis b'; let T' : Y →L[ℂ] Y := weightedShiftOp b' r hr
  have hT' : IsQuasinilpotentOp T' := isQuasinilpotentOp_weightedShiftOp hmul' r hr
  have hps' : powerSet T' = σ := le_antisymm
    (powerSet_weightedShiftOp_subset hb' hmul' r hr hr0 hrc)
    (subset_powerSet_weightedShiftOp hb' hmul' r hr hr0 hrc)
  let T : X →L[ℂ] X := (e.symm : Y →L[ℂ] X).comp (T'.comp (e : X →L[ℂ] Y))
  have hconj : T = (e.symm : Y →L[ℂ] X).comp (T'.comp (e.symm.symm : X →L[ℂ] Y)) := (rfl)
  exact ⟨T, (isQuasinilpotentOp_conj_equiv e.symm hconj).mpr hT',
    (hT'.powerSet_conj_equiv e.symm hconj).2.trans hps'⟩

private lemma countable_of_separable_uncondBasis {ι Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    (b : UnconditionalSchauderBasis ι ℂ Y) : Countable ι := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩; · exact inferInstance
  let b' : UnconditionalSchauderBasis ι ℂ Y := b.normalize; let C : ℝ := (b'.nnNormProjBound : ℝ)
  have hC : ∀ A : Finset ι, ‖b'.proj A‖ ≤ C := b'.norm_proj_le_nnNormProjBound
  have hnorm1 (i : ι) : ‖b' i‖ = 1 :=
    GeneralSchauderBasis.isNormalized_iff.mp (GeneralSchauderBasis.isNormalized_normalize b) i
  have hC1 : 1 ≤ C := by
    have hact : b'.proj {i₀} (b' i₀) = b' i₀ := by
      rw [GeneralSchauderBasis.proj_apply_basis_mem]; simp
    exact ((hnorm1 i₀).symm.trans_le ((hact ▸ (b'.proj {i₀}).le_opNorm _).trans
      (mul_le_mul (hC {i₀}) (hnorm1 i₀).le (norm_nonneg _) (by positivity)))).trans_eq (mul_one _)
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hsep {i j : ι} (hij : i ≠ j) : C⁻¹ ≤ dist (b' i) (b' j) := by
    have hsub : b'.proj {i} (b' i - b' j) = b' i := by
      rw [map_sub, GeneralSchauderBasis.proj_apply_basis_mem,
        GeneralSchauderBasis.proj_apply_basis_mem]; simp [hij.symm]
    rw [inv_le_iff_one_le_mul₀ hCpos, dist_eq_norm, ← hnorm1 i, mul_comm]
    exact (hsub ▸ (b'.proj {i}).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC {i}) (norm_nonneg _))
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have hD_ball (i : ι) : ∃ y ∈ D, dist (b' i) y < (2 * C)⁻¹ := by
    obtain ⟨y, hy⟩ := hD_dense.inter_open_nonempty (Metric.ball (b' i) ((2 * C)⁻¹))
      Metric.isOpen_ball ⟨b' i, Metric.mem_ball_self (by positivity)⟩
    exact ⟨y, hy.2, by simpa [Metric.mem_ball, dist_comm] using hy.1⟩
  let g : ι → D := fun i ↦ ⟨(hD_ball i).choose, (hD_ball i).choose_spec.1⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    have hyeq : (hD_ball i).choose = (hD_ball j).choose := congrArg Subtype.val hij
    have hj' : dist (b' j) (hD_ball i).choose < (2 * C)⁻¹ := hyeq ▸ (hD_ball j).choose_spec.2
    have htri := (hsep hne).trans (dist_triangle (b' i) (hD_ball i).choose (b' j))
    rw [dist_comm (hD_ball i).choose (b' j)] at htri
    linarith [(hD_ball i).choose_spec.2, hj',
      show (2 * C)⁻¹ + (2 * C)⁻¹ = C⁻¹ by field_simp; ring]
  let _ : Countable D := hD_count.to_subtype; exact hg_inj.countable

private lemma infinite_of_not_finiteDimensional_uncondBasis {ι Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (b : UnconditionalSchauderBasis ι ℂ Y) (hinf : ¬ FiniteDimensional ℂ Y) :
    Infinite ι := by
  refine not_finite_iff_infinite.mp fun _ ↦ hinf ?_
  let _ : Fintype ι := Fintype.ofFinite ι
  have htop : Submodule.span ℂ (Set.range b) = ⊤ := eq_top_iff.mpr fun y _ ↦
    ((b.expansion y).unique (hasSum_fintype _)) ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  rw [htop] at hfin; exact (Submodule.topEquiv (R := ℂ) (M := Y)).finiteDimensional

/-- **Theorem `\ref{dlB}` (`L374-377`, proof `L1422-1427`)**: Suppose `X` is a separable complex
Banach space with matrix unit system `u` whose corner `ran (u.op 0 0)` is infinite-dimensional and
admits an unconditional Schauder basis (indexed by an arbitrary type `ι`). For every right-closed
subset `σ ⊆ [0, 1]` containing `1`, there exists a quasinilpotent operator `T : X →L[ℂ] X` with
`powerSet T = σ`. -/
theorem theoremB {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (u : MatrixUnitSystem X)
    (hinf0 : ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    {ι : Type*} (hb₀ : Nonempty (UnconditionalSchauderBasis ι ℂ
      (LinearMap.range (u.op 0 0).toLinearMap)))
    {σ : Set ℝ} (hσ_sub : σ ⊆ Set.Icc 0 1) (hσ_rc : IsRightClosed σ) (h1 : (1 : ℝ) ∈ σ) :
    ∃ T : X →L[ℂ] X, IsQuasinilpotentOp T ∧ powerSet T = σ := by
  obtain ⟨b₀⟩ := hb₀
  let _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let _ : Countable ι := countable_of_separable_uncondBasis b₀
  let _ : Infinite ι := infinite_of_not_finiteDimensional_uncondBasis b₀ hinf0
  let _ : Encodable ι := Encodable.ofCountable ι
  let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
  exact theoremB_nat u (b₀.reindex (Denumerable.eqv ι)) hσ_sub hσ_rc h1

section ConcreteWitnesses

private abbrev Lp2Prod : Type := lp (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2

private lemma norm_lp2_uncond_multiplier_le (a : ℓ^∞(ℕ, ℂ)) :
    ‖(lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top).multiplier a‖ ≤
      ‖a‖ := by
  let b₂ := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ (lp.norm_mono
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y := ‖a‖ • x) fun i ↦ ?_).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg a)])
  rw [show (b₂.multiplier a x) i = a i * x i by simpa [b₂] using b₂.coord_multiplier a i x,
    norm_mul, lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a i) (norm_nonneg _)

private def lp2MatrixUnits : MatrixUnitSystem Lp2Prod where
  op i j := (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 j)
  bdd' := ⟨1, by
    rintro _ ⟨⟨i, j⟩, rfl⟩; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x j⟩
  mul_eq' _ j k _ := by ext x s; by_cases hjk : j = k <;> simp [hjk, lp.single_apply]
  tendsto_sum_diag' x := (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat

private def lp2RangeZeroIso :
    LinearMap.range (lp2MatrixUnits.op 0 0).toLinearMap ≃ₗᵢ[ℂ] ℓ^2(ℕ, ℂ) where
  toFun y := y.1 0
  invFun v := ⟨lp.single 2 0 v, ⟨lp.single 2 0 v, by
    change lp.single (E := fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 0 ((lp.single 2 0 v : Lp2Prod) 0) = _
    rw [lp.single_apply_self]⟩⟩
  left_inv := fun ⟨w, ⟨_, hz⟩⟩ ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
    by_cases hk : k = 0 <;> [simp [lp.single_apply, hk]; simpa [lp2MatrixUnits,
      lp.single_apply, hk] using congrArg (fun u : Lp2Prod ↦ u k) hz]
  right_inv _ := by ext k; simp [lp.single_apply]
  map_add' _ _ := (rfl); map_smul' _ _ := (rfl)
  norm_map' := fun ⟨w, ⟨_, hz⟩⟩ ↦ by change ‖w 0‖ = ‖w‖; rw [← hz]; simp
    [lp2MatrixUnits, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private lemma not_finiteDimensional_lp2_nat : ¬ FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := by
  intro _; set n := Module.finrank ℂ ℓ^2(ℕ, ℂ) + 1
  have hli := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2)
    ENNReal.ofNat_ne_top).linearIndependent.comp (Fin.val : Fin n → ℕ) Fin.val_injective
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega

private lemma lp2_basis_props_of_isometry {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (b₀ : UnconditionalSchauderBasis ℕ ℂ Y) (hb₀ : b₀.IsNormalized)
    (hmul₀ : ∀ a : ℓ^∞(ℕ, ℂ), ‖b₀.multiplier a‖ ≤ ‖a‖) (e : Z ≃ₗᵢ[ℂ] Y) :
    let b : UnconditionalSchauderBasis ℕ ℂ Z := b₀.map e.symm.toContinuousLinearEquiv
    b.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) ∧
      (∀ n : ℕ, ‖b.toSchauderBasis.proj n‖ ≤ 1) := by
  let b : UnconditionalSchauderBasis ℕ ℂ Z := b₀.map e.symm.toContinuousLinearEquiv
  have hb_norm : b.IsNormalized := by
    rw [GeneralSchauderBasis.isNormalized_iff] at hb₀ ⊢; intro n
    rw [GeneralSchauderBasis.map_apply]; change ‖e.symm (b₀ n)‖ = 1; rw [e.symm.norm_map, hb₀ n]
  have hmul (a : ℓ^∞(ℕ, ℂ)) : ‖b.multiplier a‖ ≤ ‖a‖ := by
    have heq : b.multiplier a = e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((b₀.multiplier a).comp e.toLinearIsometry.toContinuousLinearMap) := by
      rw [UnconditionalSchauderBasis.multiplier_eq_iff]; intro i
      simp [b, GeneralSchauderBasis.map_apply, UnconditionalSchauderBasis.multiplier_apply_basis]
    rw [heq]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun y ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.symm.norm_map]
      exact ((b₀.multiplier a).le_opNorm (e y)).trans <| by
        rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (hmul₀ a) (norm_nonneg y)
  exact ⟨hb_norm, hmul, norm_proj_le_one_of_multiplier b hmul⟩

private noncomputable def lp2ProdRangeBasis :
    UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (lp2MatrixUnits.op 0 0).toLinearMap) :=
  (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top).map
    lp2RangeZeroIso.symm.toContinuousLinearEquiv

private lemma lp2ProdRangeBasis_props :
    lp2ProdRangeBasis.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖lp2ProdRangeBasis.multiplier a‖ ≤ ‖a‖) ∧
      (∀ n : ℕ, ‖lp2ProdRangeBasis.toSchauderBasis.proj n‖ ≤ 1) := by
  have hb₂ : (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2)
      ENNReal.ofNat_ne_top).IsNormalized := by
    rw [GeneralSchauderBasis.isNormalized_iff]; intro n; simp [lp.unconditionalBasis_apply]
  exact lp2_basis_props_of_isometry _ hb₂ norm_lp2_uncond_multiplier_le lp2RangeZeroIso

private lemma lp2_r : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma summable_pair_of_lp2 (x : ℓ^2(ℕ, ℂ)) :
    Summable fun q : ℕ × ℕ ↦ ‖x (Nat.pairEquiv q)‖ ^ (2 : ℝ) := by
  have hs := ((lp.memℓp x).summable (by norm_num)).comp_injective Nat.pairEquiv.injective
  simpa [Function.comp_def, lp2_r] using hs

private def lp2Slice (x : ℓ^2(ℕ, ℂ)) (k : ℕ) : ℓ^2(ℕ, ℂ) :=
  ⟨fun m ↦ x (Nat.pairEquiv (k, m)), (memℓp_gen_iff (by norm_num)).2 <| by
    rw [lp2_r]; exact ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1
      (summable_pair_of_lp2 x)).1 k⟩

private lemma norm_lp2Slice_sq (x : ℓ^2(ℕ, ℂ)) (k : ℕ) :
    ‖lp2Slice x k‖ ^ (2 : ℝ) = ∑' m : ℕ, ‖x (Nat.pairEquiv (k, m))‖ ^ (2 : ℝ) := by
  simpa [lp2Slice, lp2_r] using lp.norm_rpow_eq_tsum (by norm_num) (lp2Slice x k)

private def lp2EquivLpProd : ℓ^2(ℕ, ℂ) ≃ₗᵢ[ℂ] Lp2Prod :=
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let toProd : ℓ^2(ℕ, ℂ) → Lp2Prod := fun x ↦ ⟨lp2Slice x, (memℓp_gen_iff hp).2 <| by
    rw [lp2_r]; simp_rw [norm_lp2Slice_sq]
    exact ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_pair_of_lp2 x)).2⟩
  { toFun := toProd
    invFun := fun y ↦ ⟨fun n ↦ y (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2,
      (memℓp_gen_iff hp).2 <| by
        rw [lp2_r]
        have hy_row (k : ℕ) : Summable fun m : ℕ ↦ ‖y k m‖ ^ (2 : ℝ) := by
          simpa [lp2_r] using (lp.memℓp (y k)).summable hp
        have hy_col : Summable fun k : ℕ ↦ ∑' m : ℕ, ‖y k m‖ ^ (2 : ℝ) := by
          have hy := (lp.memℓp y).summable hp; simp only [lp2_r] at hy
          exact hy.congr fun k ↦ by simpa [lp2_r] using lp.norm_rpow_eq_tsum hp (y k)
        simpa [Function.comp_def] using
          ((summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦ ‖y q.1 q.2‖ ^ (2 : ℝ))
            (fun _ ↦ by positivity)).2 ⟨hy_row, hy_col⟩).comp_injective
            Nat.pairEquiv.symm.injective⟩
    left_inv := fun x ↦ lp.ext <| funext fun n ↦ by
      dsimp [toProd, lp2Slice]; rw [Nat.pairEquiv.apply_symm_apply]
    right_inv := fun y ↦ by ext k m; dsimp [toProd, lp2Slice]; rw [Nat.pairEquiv.symm_apply_apply]
    map_add' := fun _ _ ↦ by ext k m; rfl
    map_smul' := fun _ _ ↦ by ext k m; rfl
    norm_map' := fun x ↦ by
      have hx := summable_pair_of_lp2 x
      have hprod := (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hx
      have hrpow : ‖toProd x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, lp2_r]
        change ∑' k : ℕ, ‖lp2Slice x k‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)
        rw [tsum_congr (norm_lp2Slice_sq x), ← hx.tsum_prod' hprod.1]
        exact Nat.pairEquiv.tsum_eq fun n ↦ ‖x n‖ ^ (2 : ℝ)
      exact Real.rpow_left_injOn hp.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) hrpow }

/-- **Counterexample to literal Proposition `\ref{T:subsetl}` (`L1289-1294`)**: Restricting
the supremum to $m > 0$ fails on `lp (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2` with `σ = {0, 1}`, `r 0 = 1`,
`r (n + 1) = 0`, and `x = e_0^{(0)} + e_1^{(1)} ≠ 0`, where the `m > 0` set is nonempty (`= {0}`)
with supremum `0` while `k_T(x) = 1`. -/
theorem prop_subsetl_counterexample :
    ∃ (X : Type) (_instN : NormedAddCommGroup X) (_instS : NormedSpace ℂ X)
      (_instC : CompleteSpace X) (u : MatrixUnitSystem X)
      (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
      (σ : Set ℝ) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) (x : X),
      ¬ FiniteDimensional ℂ X ∧ TopologicalSpace.SeparableSpace X ∧
      ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) ∧
      b.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) ∧
      (∀ n : ℕ, ‖b.toSchauderBasis.proj n‖ ≤ 1) ∧
      σ ⊆ Set.Icc 0 1 ∧ IsRightClosed σ ∧ (1 : ℝ) ∈ σ ∧ r 0 = 1 ∧
      rightClosure (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ ∧ x ≠ 0 ∧
      {a : ℝ | ∃ j m : ℕ, 0 < m ∧ coordFunctional b j m x ≠ 0 ∧ a = r j}.Nonempty ∧
      Real.sqrt (sSup {a : ℝ | ∃ j m : ℕ, 0 < m ∧ coordFunctional b j m x ≠ 0 ∧ a = r j}) <
        powerIndex (weightedShiftOp b r hr) x := by
  obtain ⟨hb_norm, hmul, hproj⟩ := lp2ProdRangeBasis_props
  let σ : Set ℝ := {(0 : ℝ), 1}; let r : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hr (n : ℕ) : r n ∈ Set.Icc 0 1 := by dsimp [r]; split_ifs <;> norm_num
  have hσ_sub : σ ⊆ Set.Icc 0 1 := fun z hz ↦ by rcases hz with rfl | rfl <;> norm_num
  have hσ_rc : IsRightClosed σ := (isRightClosed_iff σ).mpr fun E hE hbdd hEσ ↦ by
    by_cases h1E : (1 : ℝ) ∈ E
    · exact Or.inr (le_antisymm (csSup_le hE fun y hy ↦ (hσ_sub (hEσ hy)).2) (le_csSup hbdd h1E))
    · have hE0 : ∀ y ∈ E, y = 0 := fun y hy ↦ (hEσ hy).resolve_right (fun h ↦ h1E (h ▸ hy))
      have ⟨y₀, hy₀⟩ := hE
      exact Or.inl (le_antisymm (csSup_le hE fun y hy ↦ (hE0 y hy).le)
        ((hE0 y₀ hy₀).symm.le.trans (le_csSup hbdd hy₀)))
  have hrc : rightClosure (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ := by
    have hr_rng : (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ := by
      ext z; simp only [Set.mem_range, σ, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_ | n, rfl⟩ <;> [right; left] <;> simp [r],
        by rintro (rfl | rfl); exacts [⟨1, by simp [r]⟩, ⟨0, by simp [r]⟩]⟩
    rw [hr_rng]; exact le_antisymm (rightClosure_subset_of_isRightClosed Subset.rfl hσ_rc)
      (subset_rightClosure σ)
  let x : Lp2Prod := basisVec lp2ProdRangeBasis 0 0 + basisVec lp2ProdRangeBasis 1 1
  have hx_coord (j m : ℕ) : coordFunctional lp2ProdRangeBasis j m x =
      (if m = 0 ∧ j = 0 then (1 : ℂ) else 0) + (if m = 1 ∧ j = 1 then 1 else 0) := by
    dsimp [x]; rw [map_add, coordFunctional_basisVec, coordFunctional_basisVec]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h := hx_coord 0 0; rw [h0, map_zero] at h; norm_num at h
  have hS_eq : {a : ℝ | ∃ j m : ℕ, 0 < m ∧ coordFunctional lp2ProdRangeBasis j m x ≠ 0 ∧
      a = r j} = {0} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨j, m, hm, hjm, rfl⟩
      rw [hx_coord, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add] at hjm
      by_cases h1 : m = 1 ∧ j = 1 <;> [simp [r, h1.2]; simp [h1] at hjm]
    · rintro rfl; refine ⟨1, 1, one_pos, ?_, by simp [r]⟩; rw [hx_coord]; norm_num
  have hinf_R0 : ¬ FiniteDimensional ℂ (LinearMap.range (lp2MatrixUnits.op 0 0).toLinearMap) :=
    fun _ ↦ not_finiteDimensional_lp2_nat lp2RangeZeroIso.toLinearEquiv.finiteDimensional
  have hinf_X : ¬ FiniteDimensional ℂ Lp2Prod :=
    fun _ ↦ not_finiteDimensional_lp2_nat lp2EquivLpProd.symm.toLinearEquiv.finiteDimensional
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℂ) := lp.separableSpace ENNReal.ofNat_ne_top
  refine ⟨Lp2Prod, inferInstance, inferInstance, inferInstance, lp2MatrixUnits,
    lp2ProdRangeBasis, σ, r, hr, x, hinf_X, lp.separableSpace ENNReal.ofNat_ne_top, hinf_R0,
    hb_norm, hmul, hproj, hσ_sub, hσ_rc, Or.inr rfl, by simp [r], hrc, hx_ne,
    hS_eq ▸ Set.singleton_nonempty 0, ?_⟩
  rw [hS_eq, csSup_singleton, Real.sqrt_zero]
  have h1_le := sqrt_le_powerIndex_of_coordFunctional_ne_zero hb_norm hmul r hr
    (by rw [hx_coord]; norm_num : coordFunctional lp2ProdRangeBasis 0 0 x ≠ 0)
  rw [show Real.sqrt (r 0) = 1 by simp [r]] at h1_le; linarith

/-- Concrete non-nilpotent quasinilpotent witness on `ℓ^2(ℕ, ℂ)` realizing the uncountable
right-closed interval `σ = [1 / 2, 1]`. -/
theorem theoremB_lp_witness :
    ∃ (u : MatrixUnitSystem ℓ^2(ℕ, ℂ))
      (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
      (T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)),
      ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) ∧
      b.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) ∧
      IsQuasinilpotentOp T ∧ ¬ IsNilpotent T ∧ powerSet T = Set.Icc (1 / 2 : ℝ) 1 := by
  let e := lp2EquivLpProd.toContinuousLinearEquiv
  let u : MatrixUnitSystem ℓ^2(ℕ, ℂ) := lp2MatrixUnits.congr e.symm
  let eRIso : LinearMap.range (u.op 0 0).toLinearMap ≃ₗᵢ[ℂ]
      LinearMap.range (lp2MatrixUnits.op 0 0).toLinearMap :=
    { toFun := fun y ↦ ⟨lp2EquivLpProd y.1, by rcases y with ⟨_, ⟨z, rfl⟩⟩; exact
        ⟨lp2EquivLpProd z, by simp [u, MatrixUnitSystem.congr_op_apply, e]⟩⟩
      invFun := fun w ↦ ⟨lp2EquivLpProd.symm w.1, by rcases w with ⟨_, ⟨z, rfl⟩⟩; exact
        ⟨lp2EquivLpProd.symm z, by simp [u, MatrixUnitSystem.congr_op_apply, e]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (lp2EquivLpProd.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (lp2EquivLpProd.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (lp2EquivLpProd.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (lp2EquivLpProd.map_smul _ _)
      norm_map' := fun y ↦ lp2EquivLpProd.norm_map y.1 }
  obtain ⟨hb₀_norm, hmul₀, _⟩ := lp2ProdRangeBasis_props
  let b := lp2ProdRangeBasis.map eRIso.symm.toContinuousLinearEquiv
  obtain ⟨hb_norm, hmul, _⟩ := lp2_basis_props_of_isometry lp2ProdRangeBasis hb₀_norm hmul₀ eRIso
  let _ := nontrivial_of_range0_basis b; let σ : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hσ_rc : IsRightClosed σ := (isRightClosed_iff σ).mpr fun E ⟨y₀, hy₀⟩ hbdd hEσ ↦
    ⟨(hEσ hy₀).1.trans (le_csSup hbdd hy₀), csSup_le ⟨y₀, hy₀⟩ fun _ hy ↦ (hEσ hy).2⟩
  obtain ⟨r, hr0, hr, hrc⟩ := exists_seq_sqrt_rightClosure_eq (σ := σ)
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) hσ_rc (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ σ)
  let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := weightedShiftOp b r hr
  have hnonnil : ¬ IsNilpotent T := by
    rintro ⟨k, hk⟩; have hpow := weightedShiftOp_pow_basisVec hmul r hr 0 0 k
    rw [hk, zero_apply, hr0, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one,
      Complex.ofReal_one, one_pow, one_mul, add_zero] at hpow
    exact basisVec_ne_zero b k 0 ((smul_eq_zero.mp hpow.symm).resolve_left
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
  have hinf_R0 : ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) := fun _ ↦
    not_finiteDimensional_lp2_nat
      ((lp2RangeZeroIso.toLinearEquiv).symm.trans eRIso.symm.toLinearEquiv).symm.finiteDimensional
  exact ⟨u, b, T, hinf_R0, hb_norm, hmul, isQuasinilpotentOp_weightedShiftOp hmul r hr,
    hnonnil, le_antisymm (powerSet_weightedShiftOp_subset hb_norm hmul r hr hr0 hrc)
      (subset_powerSet_weightedShiftOp hb_norm hmul r hr hr0 hrc)⟩

end ConcreteWitnesses

end TheoremBAndWitnesses

end Papers.arxiv_2607_01614

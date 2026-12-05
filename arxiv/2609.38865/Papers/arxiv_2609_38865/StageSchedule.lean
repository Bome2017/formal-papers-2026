module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Stage Scales, Dyadic Target Schedule, and Prime Isolation Extension

This module formalizes the geometric stage scales, dyadic valuation target-element schedule, and
inductive prime-sequence and basis-enumeration extension from Section 3 of Shi-Qiang Chen's
preprint `arXiv:2609.38865` under standard Lean axioms:

1. **Geometric stage scales (`stageScale`)**: defines `L_s = R ^ (s - 1) * L₁`, proves
   monotonicity, divergence `L_s → ∞`, initial scale admissibility, geometric `θ`-power partial
   sum bounds, multiplicative scale bracketing, and full integer coverage by overlapping stage
   windows `[λ L_s, μ L_s]`.
2. **Dyadic target schedule (`stageTargetIdx`)**: defines `i(s) = 1 + v_2(s)` via `padicValNat 2`,
   proves the odd-multiple characterization `s = 2 ^ (i - 1) * (2 * m + 1)`, bounded gap `2 ^ i`
   in every half-open block `(s₀, s₀ + 2 ^ i]`, and scale bracketing along target stages.
3. **Successive prime and enumeration extension (`extend_prime_isolation`)**: proves `#B = N` from
   `PairwiseResidueIsolated N e q B` and extends `(e, q)` from `A₀` to any finite superset
   `A₁ ⊆ [0, L]` while preserving `PrimeGrowthSeq` and `PairwiseResidueIsolated`.

## Main declarations

- `Papers.arxiv_2609_38865.stageScale`, `stageScale_def`, `stageScale_one`, `stageScale_succ`,
  `stageScale_pos`, `stageScale_mono`, `stageScale_strictMono`, `tendsto_stageScale_atTop`,
  `exists_initial_stageScale`, `stageScale_rpow_sum_le`, `exists_stageScale_bracket`,
  `stageScale_windows_cover`.
- `Papers.arxiv_2609_38865.stageTargetIdx`, `stageTargetIdx_def`, `one_le_stageTargetIdx`,
  `stageTargetIdx_eq_iff`, `exists_stageTargetIdx_in_Ioc`, `exists_stageTargetIdx_scale_bracket`.
- `Papers.arxiv_2609_38865.card_eq_of_pairwiseResidueIsolated`, `extend_prime_isolation`.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3, Proof of Theorem 1.1
(, lines 4495–4961):

- – (lines 4516–4555): `stageScale`, `stageScale_def`,
  `stageScale_one`, `stageScale_succ`, `stageScale_pos`, `stageScale_mono`,
  `stageScale_strictMono`, `tendsto_stageScale_atTop`, `exists_initial_stageScale`.
- – and lines 4788–4838: `stageScale_rpow_sum_le`,
  `exists_stageScale_bracket`, `stageScale_windows_cover`.
- , , ,  (lines 4585–4601,
  4748–4781, 4930–4961): `stageTargetIdx`, `stageTargetIdx_def`, `one_le_stageTargetIdx`,
  `stageTargetIdx_eq_iff`, `exists_stageTargetIdx_in_Ioc`, `exists_stageTargetIdx_scale_bracket`.
-  (lines 4643–4678): `card_eq_of_pairwiseResidueIsolated`,
  `extend_prime_isolation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset

/-! ### 1. Geometric Stage Scales -/

/-- Geometric stage scale `L_s = R ^ (s - 1) * L₁` for stage index `s ≥ 1`. -/
noncomputable def stageScale (R L₁ : ℝ) (s : ℕ) : ℝ := R ^ (s - 1) * L₁

/-- Definitional unfolding of `stageScale`. -/
theorem stageScale_def (R L₁ : ℝ) (s : ℕ) : stageScale R L₁ s = R ^ (s - 1) * L₁ := by rfl

/-- At initial stage `s = 1`, `stageScale R L₁ 1 = L₁`. -/
@[simp]
theorem stageScale_one (R L₁ : ℝ) : stageScale R L₁ 1 = L₁ := by simp [stageScale]

/-- Geometric step recurrence `stageScale R L₁ (s + 1) = R * stageScale R L₁ s` for `s ≥ 1`. -/
theorem stageScale_succ {R L₁ : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    stageScale R L₁ (s + 1) = R * stageScale R L₁ s := by
  have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
  rw [stageScale, stageScale, hsub, pow_succ']; ring

private lemma stageScale_add {R L₁ : ℝ} {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    stageScale R L₁ (s + k) = R ^ k * stageScale R L₁ s := by
  have hsub : s + k - 1 = k + (s - 1) := by omega
  rw [stageScale, stageScale, hsub, pow_add]; ring

/-- Strict positivity of `stageScale R L₁ s` when `0 < R` and `0 < L₁`. -/
theorem stageScale_pos {R L₁ : ℝ} (hR : 0 < R) (hL₁ : 0 < L₁) (s : ℕ) :
    0 < stageScale R L₁ s := by
  rw [stageScale]; positivity

/-- Monotonicity of `stageScale R L₁` for `1 ≤ s ≤ t` when `1 ≤ R` and `0 ≤ L₁`. -/
theorem stageScale_mono {R L₁ : ℝ} (hR : 1 ≤ R) (hL₁ : 0 ≤ L₁) {s t : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) : stageScale R L₁ s ≤ stageScale R L₁ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [stageScale_add hs k]
  have hLs_nn : 0 ≤ stageScale R L₁ s := by
    rw [stageScale]; exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) hL₁
  exact le_mul_of_one_le_left hLs_nn (one_le_pow₀ hR)

/-- Strict monotonicity of `stageScale R L₁` for `1 ≤ s < t` when `1 < R` and `0 < L₁`. -/
theorem stageScale_strictMono {R L₁ : ℝ} (hR : 1 < R) (hL₁ : 0 < L₁) {s t : ℕ}
    (hs : 1 ≤ s) (hst : s < t) : stageScale R L₁ s < stageScale R L₁ t := by
  rw [stageScale, stageScale]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hR (by omega : s - 1 < t - 1)) hL₁

/-- Divergence `stageScale R L₁ s → ∞` as `s → ∞` when `1 < R` and `0 < L₁`. -/
theorem tendsto_stageScale_atTop {R L₁ : ℝ} (hR : 1 < R) (hL₁ : 0 < L₁) :
    Filter.Tendsto (stageScale R L₁) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun s : ℕ ↦ s - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun s hs ↦ by omega⟩
  exact ((tendsto_pow_atTop_atTop_of_one_lt hR).comp hsub).atTop_mul_const hL₁

/-- Existence of an initial scale `L₁ ≥ max 1 L_star` ensuring uniform threshold admissibility
and initial prime-product bounds across every stage `s ≥ 1`. -/
theorem exists_initial_stageScale {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar L_star : ℝ} {q : ℕ → ℕ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hq : PrimeGrowthSeq h q₀ Cstar 1 q) :
    ∃ L₁ : ℝ, max 1 L_star ≤ L₁ ∧ ∀ s : ℕ, 1 ≤ s →
      let L_s : ℝ := stageScale R L₁ s
      let T_s : ℕ := ⌊σ * L_s ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      L_star ≤ L_s ∧ 1 ≤ L_s ∧
        (primeProd q 1 : ℝ) ≤ η * (T_s : ℝ) ∧
        ((q 1 ^ (h - 1) : ℕ) : ℝ) ≤ L_s ^ ((h : ℝ) * θ - 1) := by
  obtain ⟨_, _, _, _, hσ_pos, _, _, _, hη_pos, _, _, _, _, _⟩ := fixedParamBounds_iff.mp hbounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR, _, _, _⟩ := hbounds.derived_bounds hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hθ_pos : 0 < θ := lt_trans (div_pos one_pos hh_pos) hθ_lo
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  let γ : ℝ := (h : ℝ) * θ - 1
  have hκ_pos : 0 < κ := mul_pos hp_pos hθ_pos
  have hγ_pos : 0 < γ := by have := (div_lt_iff₀ hh_pos).mp hθ_lo; dsimp only [γ]; linarith
  have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := by
    exact_mod_cast ((primeGrowthSeq_iff.mp hq).1 1 (by simp)).pos
  let B₁ : ℝ := (((q 1 : ℝ) / η + 1) / σ) ^ (1 / κ)
  let B₂ : ℝ := (((q 1 ^ (h - 1) : ℕ) : ℝ)) ^ (1 / γ)
  let L₁ : ℝ := max (max 1 L_star) (max B₁ B₂)
  refine ⟨L₁, le_max_left _ _, fun s hs ↦ ?_⟩
  intro L_s T_s
  have h1_le_L₁ : 1 ≤ L₁ := (le_max_left 1 L_star).trans (le_max_left _ _)
  have hL₁_le_Ls : L₁ ≤ L_s := by
    simpa only [stageScale_one] using stageScale_mono hR.le (by linarith) le_rfl hs
  have hLs_nonneg : 0 ≤ L_s := by linarith
  have hB₁_le : B₁ ≤ L_s := ((le_max_left B₁ B₂).trans (le_max_right _ _)).trans hL₁_le_Ls
  have hB₁_pow : ((q 1 : ℝ) / η + 1) / σ ≤ L_s ^ κ := by
    have hr := Real.rpow_le_rpow (by positivity) hB₁_le hκ_pos.le
    dsimp only [B₁] at hr
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at hr
  have hQ1_le : (primeProd q 1 : ℝ) ≤ η * (T_s : ℝ) := by
    rw [primeProd_one]
    have hmul : (q 1 : ℝ) / η + 1 ≤ L_s ^ κ * σ := (div_le_iff₀ hσ_pos).mp hB₁_pow
    have hfloor : (q 1 : ℝ) / η < (T_s : ℝ) := by
      dsimp only [T_s]; linarith [Nat.lt_floor_add_one (σ * L_s ^ κ)]
    have hlt_η := (div_lt_iff₀ hη_pos).mp hfloor
    linarith
  have hB₂_le : B₂ ≤ L_s := ((le_max_right B₁ B₂).trans (le_max_right _ _)).trans hL₁_le_Ls
  have hq1_pow : ((q 1 ^ (h - 1) : ℕ) : ℝ) ≤ L_s ^ γ := by
    have hr := Real.rpow_le_rpow (by positivity) hB₂_le hγ_pos.le
    dsimp only [B₂] at hr
    have hpos2 : (0 : ℝ) ≤ ((q 1 ^ (h - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    rwa [← Real.rpow_mul hpos2, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hr
  exact ⟨((le_max_right 1 L_star).trans (le_max_left _ _)).trans hL₁_le_Ls,
    h1_le_L₁.trans hL₁_le_Ls, hQ1_le, hq1_pow⟩

/-- Geometric-series upper bound `∑_{1 ≤ t ≤ s} L_t ^ θ ≤ L_s ^ θ / (1 - R ^ (-θ))` for
`1 < R`, `0 < L₁`, `0 < θ`, and `1 ≤ s`. -/
theorem stageScale_rpow_sum_le {R L₁ θ : ℝ} (hR : 1 < R) (hL₁ : 0 < L₁) (hθ : 0 < θ)
    {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Icc 1 s, stageScale R L₁ t ^ θ ≤
      stageScale R L₁ s ^ θ / (1 - R ^ (-θ)) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hr_nonneg : 0 ≤ R ^ (-θ) := Real.rpow_nonneg hR_pos.le (-θ)
  have hr_lt_one : R ^ (-θ) < 1 := by
    rw [Real.rpow_neg hR_pos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hR hθ)
  have hden_pos : 0 < 1 - R ^ (-θ) := sub_pos.mpr hr_lt_one
  induction s with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp (by omega : 1 ≤ m + 1)) with h0 | hm1
    · have hm0 : m = 0 := by omega
      subst hm0; simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
      rw [le_div_iff₀ hden_pos]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (stageScale_pos hR_pos hL₁ 1).le θ)
        (by linarith)
    · have hm_ge1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep_scale : stageScale R L₁ m ^ θ = R ^ (-θ) * stageScale R L₁ (m + 1) ^ θ := by
        rw [stageScale_succ hm_ge1, Real.mul_rpow hR_pos.le (stageScale_pos hR_pos hL₁ m).le,
          ← mul_assoc, ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      calc stageScale R L₁ (m + 1) ^ θ + ∑ t ∈ Finset.Icc 1 m, stageScale R L₁ t ^ θ
          ≤ stageScale R L₁ (m + 1) ^ θ + stageScale R L₁ m ^ θ / (1 - R ^ (-θ)) := by
            linarith [ih hm_ge1]
        _ = stageScale R L₁ (m + 1) ^ θ +
              (R ^ (-θ) * stageScale R L₁ (m + 1) ^ θ) / (1 - R ^ (-θ)) := by rw [hstep_scale]
        _ = stageScale R L₁ (m + 1) ^ θ / (1 - R ^ (-θ)) := by field_simp [hden_pos.ne']; ring

/-- For `1 < R`, `0 < L₁`, `0 < c`, and `c * L₁ ≤ x`, there exists a stage `s ≥ 1` bracketing `x`
as `c * stageScale R L₁ s ≤ x < c * stageScale R L₁ (s + 1)`. -/
theorem exists_stageScale_bracket {R L₁ : ℝ} (c x : ℝ) (hR : 1 < R) (hL₁ : 0 < L₁)
    (hc : 0 < c) (hx : c * L₁ ≤ x) :
    ∃ s : ℕ, 1 ≤ s ∧ c * stageScale R L₁ s ≤ x ∧ x < c * stageScale R L₁ (s + 1) := by
  have htend := ((tendsto_stageScale_atTop hR hL₁).const_mul_atTop hc).eventually
    (Filter.eventually_gt_atTop x)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp htend
  let N : ℕ := max 2 N₀
  have hN_gt : x < c * stageScale R L₁ N := hN₀ N (le_max_right 2 N₀)
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun s ↦ c * stageScale R L₁ s ≤ x)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ N)⟩, by simpa only [stageScale_one] using hx⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  let s : ℕ := S.max' hSne
  obtain ⟨hsIcc, hs_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsIcc).1
  have hs_lt_N : s < N := by
    refine lt_of_le_of_ne (Finset.mem_Icc.mp hsIcc).2 fun hseq ↦ ?_
    dsimp only [s] at hseq; rw [hseq] at hs_le; linarith
  refine ⟨s, hs1, hs_le, ?_⟩
  by_contra hnot
  have hmem : s + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, le_of_not_gt hnot⟩
  have := Finset.le_max' S (s + 1) hmem
  omega

/-- Every natural number `n` with `paramLambda h R * L₁ ≤ n` belongs to one of the stage intervals
`intInterval (paramLambda h R * stageScale R L₁ s) (paramMu h * stageScale R L₁ s)` (`s ≥ 1`). -/
theorem stageScale_windows_cover {h b : ℕ} {ρ R σ ζ η q₀ Cstar L₁ : ℝ}
    (hh : 2 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hL₁ : 1 ≤ L₁)
    {n : ℕ} (hn : paramLambda h R * L₁ ≤ (n : ℝ)) :
    ∃ s : ℕ, 1 ≤ s ∧
      (n : ℤ) ∈ intInterval (paramLambda h R * stageScale R L₁ s)
        (paramMu h * stageScale R L₁ s) := by
  obtain ⟨_, _, _, _, hlamR_lt_mu, _, _, _, _, _, _, _, hR, _, _, _⟩ := hbounds.derived_bounds hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hlam_pos : 0 < paramLambda h R := by rw [paramLambda_def]; positivity
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  obtain ⟨s, hs1, hlo, hhi⟩ := exists_stageScale_bracket (paramLambda h R) (n : ℝ)
    hR hL₁_pos hlam_pos hn
  have hLs_pos : 0 < stageScale R L₁ s := stageScale_pos hR_pos hL₁_pos s
  rw [stageScale_succ hs1, ← mul_assoc] at hhi
  have hmu : (n : ℝ) ≤ paramMu h * stageScale R L₁ s :=
    (hhi.trans (mul_lt_mul_of_pos_right hlamR_lt_mu hLs_pos)).le
  exact ⟨s, hs1, mem_intInterval.mpr ⟨by simpa using hlo, by simpa using hmu⟩⟩

/-! ### 2. Dyadic Valuation Target Schedule -/

/-- Dyadic schedule index `i(s) = 1 + padicValNat 2 s` selecting the `i(s)`-th basis element at
stage `s`. -/
def stageTargetIdx (s : ℕ) : ℕ := 1 + padicValNat 2 s

/-- Definitional unfolding of `stageTargetIdx`. -/
theorem stageTargetIdx_def (s : ℕ) : stageTargetIdx s = 1 + padicValNat 2 s := by rfl

/-- Every dyadic schedule index satisfies `1 ≤ stageTargetIdx s`. -/
theorem one_le_stageTargetIdx (s : ℕ) : 1 ≤ stageTargetIdx s :=
  Nat.le_add_right 1 (padicValNat 2 s)

/-- For `s ≥ 1` and `i ≥ 1`, `stageTargetIdx s = i` holds if and only if
`s = 2 ^ (i - 1) * (2 * m + 1)` for some `m : ℕ`. -/
theorem stageTargetIdx_eq_iff {s i : ℕ} (hs : 1 ≤ s) (hi : 1 ≤ i) :
    stageTargetIdx s = i ↔ ∃ m : ℕ, s = 2 ^ (i - 1) * (2 * m + 1) := by
  constructor
  · intro hidx
    have hv : padicValNat 2 s = i - 1 := by rw [stageTargetIdx_def] at hidx; omega
    let u : ℕ := Nat.divMaxPow s 2
    have hmul : 2 ^ (i - 1) * u = s := by
      dsimp only [u]; rw [← hv, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
    have hndvd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : s ≠ 0)
    have hu_odd : u = 2 * (u / 2) + 1 := by omega
    exact ⟨u / 2, by rw [← hmul]; nth_rw 1 [hu_odd]⟩
  · rintro ⟨m, rfl⟩
    rw [stageTargetIdx_def, Nat.padicValNat_def,
      multiplicity_base_pow_mul (by decide : 1 < 2) (by omega : 2 * m + 1 ≠ 0) (i - 1),
      multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * m + 1)]
    omega

/-- Every half-open integer block `(s₀, s₀ + 2 ^ i]` of length `2 ^ i` (`i ≥ 1`) contains a stage
`t` with `stageTargetIdx t = i`. -/
theorem exists_stageTargetIdx_in_Ioc {i : ℕ} (hi : 1 ≤ i) (s₀ : ℕ) :
    ∃ t ∈ Finset.Ioc s₀ (s₀ + 2 ^ i), stageTargetIdx t = i := by
  let P : ℕ := 2 ^ (i - 1)
  have hP_pos : 0 < P := Nat.pow_pos (by decide)
  have h2P : 2 * P = 2 ^ i := by
    dsimp only [P]; rw [← pow_succ', Nat.sub_add_cancel hi]
  let m : ℕ := (s₀ + P) / (2 * P)
  let t : ℕ := P * (2 * m + 1)
  have hdiv : (2 * P) * m + (s₀ + P) % (2 * P) = s₀ + P := Nat.div_add_mod (s₀ + P) (2 * P)
  have hmod : (s₀ + P) % (2 * P) < 2 * P := Nat.mod_lt (s₀ + P) (by omega)
  have ht_eq : t = (2 * P) * m + P := by dsimp only [t]; ring
  have ht_gt : s₀ < t := by omega
  have ht_le : t ≤ s₀ + 2 ^ i := by omega
  exact ⟨t, Finset.mem_Ioc.mpr ⟨ht_gt, ht_le⟩,
    (stageTargetIdx_eq_iff (by omega) hi).mpr ⟨m, rfl⟩⟩

/-- For `i ≥ 1`, `S_i ≥ 1`, `0 < W`, `0 < L₁`, `1 < R`, and
`W * stageScale R L₁ S_i * R ^ (2 ^ i) ≤ x`, there exists `s ≥ S_i` with `stageTargetIdx s = i`
satisfying `W * stageScale R L₁ s ≤ x` and `x / (W * R ^ (2 ^ i)) < stageScale R L₁ s`. -/
theorem exists_stageTargetIdx_scale_bracket {i S_i : ℕ} {L₁ R : ℝ} (W x : ℝ)
    (hi : 1 ≤ i) (hS : 1 ≤ S_i) (hW : 0 < W) (hL₁ : 0 < L₁) (hR : 1 < R)
    (hx : W * stageScale R L₁ S_i * R ^ (2 ^ i) ≤ x) :
    ∃ s : ℕ, S_i ≤ s ∧ stageTargetIdx s = i ∧
      W * stageScale R L₁ s ≤ x ∧ x / (W * R ^ (2 ^ i)) < stageScale R L₁ s := by
  obtain ⟨t₀, ht₀_mem, ht₀_idx⟩ := exists_stageTargetIdx_in_Ioc hi (S_i - 1)
  obtain ⟨ht₀_gt, ht₀_le⟩ := Finset.mem_Ioc.mp ht₀_mem
  have hS_le_t₀ : S_i ≤ t₀ := by omega
  have ht₀_le_add : t₀ ≤ S_i + 2 ^ i := by omega
  have ht₀_scale : W * stageScale R L₁ t₀ ≤ x := by
    have hmono := stageScale_mono hR.le hL₁.le (hS.trans hS_le_t₀) ht₀_le_add
    rw [stageScale_add hS (2 ^ i)] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hW.le
    linarith [show W * (R ^ (2 ^ i) * stageScale R L₁ S_i) =
      W * stageScale R L₁ S_i * R ^ (2 ^ i) by ring]
  have htend := ((tendsto_stageScale_atTop hR hL₁).const_mul_atTop hW).eventually
    (Filter.eventually_gt_atTop x)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp htend
  let N : ℕ := max t₀ N₀
  have hN_gt : x < W * stageScale R L₁ N := hN₀ N (le_max_right t₀ N₀)
  let F : Finset ℕ := (Finset.Icc S_i N).filter
    (fun u ↦ stageTargetIdx u = i ∧ W * stageScale R L₁ u ≤ x)
  have ht₀F : t₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hS_le_t₀, le_max_left t₀ N₀⟩, ht₀_idx, ht₀_scale⟩
  have hFne : F.Nonempty := ⟨t₀, ht₀F⟩
  let s : ℕ := F.max' hFne
  obtain ⟨hsIcc, hs_idx, hs_le⟩ := Finset.mem_filter.mp (Finset.max'_mem F hFne)
  have hS_le_s : S_i ≤ s := (Finset.mem_Icc.mp hsIcc).1
  have hs1 : 1 ≤ s := hS.trans hS_le_s
  obtain ⟨t, ht_mem, ht_idx⟩ := exists_stageTargetIdx_in_Ioc hi s
  obtain ⟨hs_lt_t, ht_le_s⟩ := Finset.mem_Ioc.mp ht_mem
  have hx_lt_t : x < W * stageScale R L₁ t := by
    by_contra hnot
    have ht_le_x : W * stageScale R L₁ t ≤ x := le_of_not_gt hnot
    by_cases htN : t ≤ N
    · have htF : t ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, htN⟩, ht_idx, ht_le_x⟩
      have := Finset.le_max' F t htF
      omega
    · have hN1 : 1 ≤ N := (hS.trans hS_le_t₀).trans (le_max_left t₀ N₀)
      have hN_le_t := mul_le_mul_of_nonneg_left
        (stageScale_mono hR.le hL₁.le hN1 (by omega : N ≤ t)) hW.le
      linarith
  have ht_upper : W * stageScale R L₁ t ≤ (W * R ^ (2 ^ i)) * stageScale R L₁ s := by
    have hmono := stageScale_mono hR.le hL₁.le (by omega : 1 ≤ t) ht_le_s
    rw [stageScale_add hs1 (2 ^ i)] at hmono
    exact (mul_le_mul_of_nonneg_left hmono hW.le).trans_eq (by ring)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  exact ⟨s, hS_le_s, hs_idx, hs_le,
    (div_lt_iff₀' (by positivity : 0 < W * R ^ (2 ^ i))).mpr (hx_lt_t.trans_le ht_upper)⟩

/-! ### 3. Enumeration Cardinality and Prime-Sequence Extension -/

/-- Any finset `B` satisfying `PairwiseResidueIsolated N e q B` has cardinality `#B = N`. -/
theorem card_eq_of_pairwiseResidueIsolated {N : ℕ} {e q : ℕ → ℕ} {B : Finset ℕ}
    (hB : PairwiseResidueIsolated N e q B) : #B = N := by
  obtain ⟨hBeq, hinj, _⟩ := pairwiseResidueIsolated_iff.mp hB
  rw [hBeq, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj heij
    by_contra hne
    exact hinj i hi j hj hne heij

private lemma rpow_neg_inv_lt_two_pow {h r p : ℕ} (hh : 2 ≤ h)
    (hp2 : 2 ^ (h * (r + 10)) < p) (hp_pos_nat : 0 < p) :
    (p : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) < (2 : ℝ) ^ (-(r : ℝ) - 10) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hp2R : ((2 : ℝ) ^ (r + 10)) ^ h < (p : ℝ) := by
    have hcast : ((2 ^ (h * (r + 10)) : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    rwa [Nat.cast_pow, Nat.cast_ofNat, mul_comm h, pow_mul] at hcast
  have hrpow := Real.rpow_lt_rpow (by positivity) hp2R (by positivity : 0 < 1 / (h : ℝ))
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (r + 10)) h, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hh_pos.ne', Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) (r + 10),
    Nat.cast_add, Nat.cast_ofNat] at hrpow
  have hinv := inv_strictAnti₀ (by positivity) hrpow
  have h1 : (p : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) = ((p : ℝ) ^ (1 / (h : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg hp_pos.le]
  have h2 : (2 : ℝ) ^ (-(r : ℝ) - 10) = ((2 : ℝ) ^ ((r : ℝ) + 10))⁻¹ := by
    rw [show -(r : ℝ) - 10 = -((r : ℝ) + 10) by ring, Real.rpow_neg (by positivity)]
  rwa [h1, h2]

private lemma injOn_Icc_succ_ite {K val : ℕ} {f : ℕ → ℕ}
    (hinj : ∀ i ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc 1 K, i ≠ j → f i ≠ f j)
    (hfresh : ∀ i ∈ Finset.Icc 1 K, f i ≠ val) :
    ∀ i ∈ Finset.Icc 1 (K + 1), ∀ j ∈ Finset.Icc 1 (K + 1), i ≠ j →
      (if i = K + 1 then val else f i) ≠ (if j = K + 1 then val else f j) := by
  have hmemK : ∀ {u : ℕ}, u ∈ Finset.Icc 1 (K + 1) → u ≠ K + 1 → u ∈ Finset.Icc 1 K :=
    fun hu hne ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩
  intro i hi j hj hij
  by_cases hi1 : i = K + 1
  · have hj1 : j ≠ K + 1 := fun h ↦ hij (hi1.trans h.symm)
    simp only [hi1, hj1, ↓reduceIte]; exact (hfresh j (hmemK hj hj1)).symm
  · by_cases hj1 : j = K + 1
    · simp only [hi1, hj1, ↓reduceIte]; exact hfresh i (hmemK hi hi1)
    · simp only [hi1, hj1, ↓reduceIte]; exact hinj i (hmemK hi hi1) j (hmemK hj hj1) hij

private lemma extend_prime_isolation_step {h K : ℕ} {q₀ Cstar R L : ℝ} {eK qK : ℕ → ℕ}
    {B A₁ : Finset ℕ} {x : ℕ} (hh : 2 ≤ h) (hR : 1 < R) (hL : 0 ≤ L) (hK : 1 ≤ K)
    (hqK : PrimeGrowthSeq h q₀ Cstar K qK)
    (hBK : PairwiseResidueIsolated K eK qK B)
    (hBA₁ : B ⊆ A₁) (hxA₁ : x ∈ A₁) (hxB : x ∉ B) (hA₁L : ∀ y ∈ A₁, (y : ℝ) ≤ L)
    (hglob : ∀ i ∈ Finset.Icc 1 K, ∀ y ∈ A₁,
      (y : ℤ) ≡ (eK i : ℤ) [ZMOD (qK i : ℤ)] → y = eK i) :
    ∃ e' q' : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 K, e' i = eK i ∧ q' i = qK i) ∧
      PrimeGrowthSeq h q₀ Cstar (K + 1) q' ∧
      PairwiseResidueIsolated (K + 1) e' q' (insert x B) ∧
      (∀ i ∈ Finset.Icc 1 (K + 1), ∀ y ∈ A₁,
        (y : ℤ) ≡ (e' i : ℤ) [ZMOD (q' i : ℤ)] → y = e' i) := by
  classical
  obtain ⟨hq_pr, hq_inj, hq_q0, hq_exp, hq_gap⟩ := primeGrowthSeq_iff.mp hqK
  obtain ⟨hBeq, he_inj, _⟩ := pairwiseResidueIsolated_iff.mp hBK
  let B_real : ℝ := max (max q₀ (Cstar * (primeProd qK K : ℝ) ^ 4)) (R * L)
  have hQne : ((Finset.Icc 1 K).image qK).Nonempty := (Finset.nonempty_Icc.mpr hK).image qK
  let q_max : ℕ := ((Finset.Icc 1 K).image qK).max' hQne
  let M_nat : ℕ := max (max (⌈B_real⌉₊ + 1) (2 ^ (h * (K + 1 + 10)) + 1)) (q_max + 1)
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes M_nat
  have hp_gt_B : B_real < (p : ℝ) := by
    have h1 : ⌈B_real⌉₊ + 1 ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hpM
    have h2 : ((⌈B_real⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    have h3 : (⌈B_real⌉₊ : ℝ) < ((⌈B_real⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self ⌈B_real⌉₊
    exact (Nat.le_ceil B_real).trans_lt (h3.trans_le h2)
  have hp_gt_pow : 2 ^ (h * (K + 1 + 10)) < p := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hpM; omega
  have hp_gt_sup : ∀ i ∈ Finset.Icc 1 K, qK i < p := fun i hi ↦ by
    have hle : qK i ≤ q_max := Finset.le_max' _ _ (Finset.mem_image_of_mem qK hi)
    have hsup : q_max + 1 ≤ p := (le_max_right _ _).trans hpM
    omega
  let e' : ℕ → ℕ := fun i ↦ if i = K + 1 then x else eK i
  let q' : ℕ → ℕ := fun i ↦ if i = K + 1 then p else qK i
  have hagree : ∀ i ∈ Finset.Icc 1 K, e' i = eK i ∧ q' i = qK i := fun i hi ↦ by
    have hne : i ≠ K + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
    simp [e', q', hne]
  have hprod_eq : ∀ m ≤ K, primeProd q' m = primeProd qK m := fun m hm ↦ by
    rw [primeProd_def, primeProd_def]
    refine Finset.prod_congr rfl fun ν hν ↦ ?_
    exact (hagree ν (Finset.Icc_subset_Icc_right hm hν)).2
  have hglob' : ∀ i ∈ Finset.Icc 1 (K + 1), ∀ y ∈ A₁,
      (y : ℤ) ≡ (e' i : ℤ) [ZMOD (q' i : ℤ)] → y = e' i := by
    intro i hi y hy hmod
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hi_lt
    · simp only [e', q', ↓reduceIte] at hmod ⊢
      have hpRL : R * L < (p : ℝ) := (le_max_right _ _).trans_lt hp_gt_B
      exact (lem21_large_prime_isolation hR hL hA₁L hxA₁ hpRL).2 y hy hmod
    · have hiK : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
      rw [(hagree i hiK).1, (hagree i hiK).2] at hmod
      rw [(hagree i hiK).1]; exact hglob i hiK y hy hmod
  refine ⟨e', q', hagree, primeGrowthSeq_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
    pairwiseResidueIsolated_iff.mpr ⟨?_, ?_, ?_⟩, hglob'⟩
  · intro i hi
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hi_lt
    · simpa [q'] using hp_prime
    · have hiK : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
      rw [(hagree i hiK).2]; exact hq_pr i hiK
  · exact injOn_Icc_succ_ite hq_inj fun i hi ↦ (hp_gt_sup i hi).ne
  · intro i hi
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hi_lt
    · simp only [q', ↓reduceIte]
      exact (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hp_gt_B)
    · have hiK : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
      rw [(hagree i hiK).2]; exact hq_q0 i hiK
  · intro i hi
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hi_lt
    · simp only [q', ↓reduceIte]
      exact rpow_neg_inv_lt_two_pow hh hp_gt_pow hp_prime.pos
    · have hiK : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
      rw [(hagree i hiK).2]; exact hq_exp i hiK
  · intro i hi1 hi_lt
    rcases eq_or_lt_of_le (by omega : i ≤ K) with rfl | hi_lt_K
    · rw [hprod_eq i le_rfl]; simp only [q', ↓reduceIte]
      exact (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hp_gt_B)
    · have hi1K : i + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hprod_eq i hi_lt_K.le, (hagree (i + 1) hi1K).2]
      exact hq_gap i hi1 hi_lt_K
  · have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.image_insert, show e' (K + 1) = x by simp [e'], hBeq]
    congr 1; exact Finset.image_congr fun i hi ↦ (hagree i hi).1.symm
  · exact injOn_Icc_succ_ite he_inj fun u hu hxeq ↦
      hxB (hxeq ▸ hBeq ▸ Finset.mem_image_of_mem eK hu)
  · intro i hi b hb hmod
    have hbA₁ : b ∈ A₁ := by
      rcases Finset.mem_insert.mp hb with rfl | hbB; exacts [hxA₁, hBA₁ hbB]
    exact hglob' i hi b hbA₁ hmod

/-- Successive extension of the basis enumeration `e` and prime sequence `q` from `A₀` (`#A₀ = N`)
to a finite superset `A₁ ⊆ [0, L]`, preserving `e` and `q` on `[1, N]` and maintaining
`PrimeGrowthSeq` and `PairwiseResidueIsolated` on `A₁`. -/
theorem extend_prime_isolation {h N : ℕ} {q₀ Cstar R L : ℝ} {e q : ℕ → ℕ} {A₀ A₁ : Finset ℕ}
    (hh : 2 ≤ h) (hR : 1 < R) (hL : 0 ≤ L) (hN : 1 ≤ N)
    (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hA₀ : PairwiseResidueIsolated N e q A₀)
    (hsub : A₀ ⊆ A₁) (hA₁L : ∀ y ∈ A₁, (y : ℝ) ≤ L)
    (hprefix : ∀ i ∈ Finset.Icc 1 N, ∀ y ∈ A₁,
      (y : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → y = e i) :
    ∃ e' q' : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 N, e' i = e i ∧ q' i = q i) ∧
      PrimeGrowthSeq h q₀ Cstar #A₁ q' ∧
      PairwiseResidueIsolated #A₁ e' q' A₁ := by
  classical
  have hcard₀ : #A₀ = N := card_eq_of_pairwiseResidueIsolated hA₀
  have hind : ∀ D : Finset ℕ, Disjoint A₀ D → A₀ ∪ D ⊆ A₁ →
      ∃ e' q' : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 N, e' i = e i ∧ q' i = q i) ∧
        PrimeGrowthSeq h q₀ Cstar #(A₀ ∪ D) q' ∧
        PairwiseResidueIsolated #(A₀ ∪ D) e' q' (A₀ ∪ D) ∧
        (∀ i ∈ Finset.Icc 1 #(A₀ ∪ D), ∀ y ∈ A₁,
          (y : ℤ) ≡ (e' i : ℤ) [ZMOD (q' i : ℤ)] → y = e' i) := by
    intro D; induction D using Finset.induction_on with
    | empty =>
      intro _ _
      rw [Finset.union_empty, hcard₀]
      exact ⟨e, q, fun _ _ ↦ ⟨rfl, rfl⟩, hq, hA₀, hprefix⟩
    | insert x D₀ hxD₀ ih =>
      intro hdisj hUD_sub
      have hdisj₀ : Disjoint A₀ D₀ := hdisj.mono_right (Finset.subset_insert x D₀)
      have hB_sub : A₀ ∪ D₀ ⊆ A₁ :=
        (Finset.union_subset_union_right (Finset.subset_insert x D₀)).trans hUD_sub
      obtain ⟨eK, qK, hpreK, hqK, hBK, hglobK⟩ := ih hdisj₀ hB_sub
      let B : Finset ℕ := A₀ ∪ D₀
      have hxA₀ : x ∉ A₀ :=
        fun hx0 ↦ Finset.disjoint_left.mp hdisj hx0 (Finset.mem_insert_self x D₀)
      have hxB : x ∉ B := by simp [B, hxA₀, hxD₀]
      have hxA₁ : x ∈ A₁ :=
        hUD_sub (Finset.mem_union_right A₀ (Finset.mem_insert_self x D₀))
      have hN_le_B : N ≤ #B := by
        rw [← hcard₀]; exact Finset.card_le_card Finset.subset_union_left
      have h1_le_B : 1 ≤ #B := hN.trans hN_le_B
      obtain ⟨e', q', hstep_agree, hq', hB', hglob'⟩ :=
        extend_prime_isolation_step hh hR hL h1_le_B hqK hBK hB_sub hxA₁ hxB hA₁L hglobK
      have hunion_eq : A₀ ∪ insert x D₀ = insert x B := by
        ext u; simp only [B, Finset.mem_union, Finset.mem_insert]; tauto
      have hcard_ins : #(insert x B) = #B + 1 := Finset.card_insert_of_notMem hxB
      rw [hunion_eq, hcard_ins]
      refine ⟨e', q', fun i hi ↦ ?_, hq', hB', hglob'⟩
      have hiB : i ∈ Finset.Icc 1 #B := Finset.Icc_subset_Icc_right hN_le_B hi
      exact ⟨(hstep_agree i hiB).1.trans (hpreK i hi).1,
        (hstep_agree i hiB).2.trans (hpreK i hi).2⟩
  obtain ⟨e', q', hpre, hq', hB', _⟩ :=
    hind (A₁ \ A₀) disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hsub).le
  rw [Finset.union_sdiff_of_subset hsub] at hq' hB'
  exact ⟨e', q', hpre, hq', hB'⟩

end Papers.arxiv_2609_38865

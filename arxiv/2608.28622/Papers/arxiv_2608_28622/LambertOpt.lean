module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yang, Erik Edward Aldape, Beren
   Millidge, "PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora",
   arXiv:2608.28622, https://arxiv.org/abs/2608.28622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_28622.DigitSums

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Fanout Objective, Ordinary Lambert `W₀`, and Generalized-Lambert Optimization

This module formalizes Section 3 Eq. (1) (lines 665–669) and the second half of Appendix E
(`app:lambert`, lines 1285–1399) of `arXiv:2608.28622`
(*PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*).

## Main definitions

* `Papers.arxiv_2608_28622.lambertW0`: principal real branch `W₀` of the Lambert `W` function
  on `[-e⁻¹, ∞)` (the unique inverse of `w ↦ w e^w` on `[-1, ∞)`).
* `Papers.arxiv_2608_28622.smoothGamma`, `smoothH`, `smoothB`, `smoothD`, `smoothCost`:
  the smooth screening-plus-compaction objective `𝒞_smooth(T)` (`eq:csmooth`, lines 1286–1307).
* `Papers.arxiv_2608_28622.coarseCoeffA`, `coarseCost`, `lambertRho`, `lambertFanout`:
  the coarse objective `Ĉ(T)`, dimensionless cost ratio `ρ = 2 c_w / (c_r log₂ q)`, and closed-form
  ordinary-Lambert fanout `T_Lambert = exp(1 + W₀((ρ - 1) / e))`.
* `Papers.arxiv_2608_28622.scalarStationaryLHS`: left-hand side of the full scalar stationary
  equation (`eq:scalar`, line 1350).

## Main results

* `Papers.arxiv_2608_28622.smoothCost_eq_sum_components`: exact algebraic assembly of
  `𝒞_smooth(T)` from the three smooth component sums (`eq:csmooth`).
* `Papers.arxiv_2608_28622.novelBracket_split` and `novelBracket_remainder_ratio`: exact
  decomposition of the novel bracket and relative remainder ratio `ln(M / T) / (2 ln q)`.
* `Papers.arxiv_2608_28622.lambertFanout_isUniqueGlobalMin`: `T_Lambert` is the unique global
  minimizer of `Ĉ(T)` on `(1, ∞)`.
* `Papers.arxiv_2608_28622.lambertFanout_strictMonoOn_rho`,
  `lambertFanout_strictMono_costRatio`, and `lambertFanout_strictAnti_novelKeys`: monotonicity of
  `T_Lambert` in `ρ`, `c_w / c_r`, and `q = ν m` (Section 3, line 668).
* `Papers.arxiv_2608_28622.deriv_smoothCost_eq_zero_iff_scalar`: exact stationary equation
  `e^x [-(γ A - d) x² + γ H x - γ H] = B - γ H` (`eq:scalar`, line 1350).
* `Papers.arxiv_2608_28622.scalar_iff_lambert_of_lambda_eq_zero` and
  `scalar_iff_genLambert_of_lambda_ne_zero`: reduction to ordinary Lambert `W₀` when `λ = 0` and
  to the two-parameter generalized Lambert defining equation
  `e^x (x - r₊)(x - r₋) = (γ H - B) / λ` when `λ ≠ 0` (Mező–Baricz 2017).
* `Papers.arxiv_2608_28622.operatingPoint_rho_and_lambert_bounds` and
  `operatingPoint_genLambert_root_bounds`: rigorous verification of the numerical operating point
  (`K = 96`, `m = 25 × 10⁶`, `ν = 0.7`, `c_r = 1.24 ns`, `c_w = 34 ns`): `B_95̄ ∈ (29.236, 29.238)`,
  `ρ ∈ (2.279, 2.280)`, `T_Lambert ∈ (3.80, 3.81)`, and a stationary root `T_gen ∈ (3.49, 3.50)`.
-/

public section

namespace Papers.arxiv_2608_28622

section LambertW0

/-- Derivative of `w ↦ w * exp w` is `(w + 1) * exp w`. -/
private theorem hasDerivAt_mul_exp (w : ℝ) :
    HasDerivAt (fun t : ℝ => t * Real.exp t) ((w + 1) * Real.exp w) w := by
  have h : HasDerivAt (fun t : ℝ => t * Real.exp t) (1 * Real.exp w + w * Real.exp w) w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_exp w)
  exact h.congr_deriv (by ring)

/-- `w ↦ w * exp w` is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici (-1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1 : ℝ)) ?_ ?_
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro w hw
    rw [interior_Ici] at hw
    rw [(hasDerivAt_mul_exp w).deriv]
    have h1 : (0 : ℝ) < w + 1 := by linarith [Set.mem_Ioi.mp hw]
    exact mul_pos h1 (Real.exp_pos w)

/-- Existence of a preimage `w ≥ -1` with `w * exp w = y` for every `y ≥ -exp (-1)`. -/
private theorem exists_mul_exp_ge_neg_one {y : ℝ} (hy : -Real.exp (-1) ≤ y) :
    ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = y := by
  let b : ℝ := max 0 y
  have hle : (-1 : ℝ) ≤ b := le_trans (by norm_num) (le_max_left 0 y)
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc (-1 : ℝ) b) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hfa : (-1 : ℝ) * Real.exp (-1) ≤ y := by simpa using hy
  have hfb : y ≤ b * Real.exp b := by
    have hb0 : 0 ≤ b := le_max_left 0 y
    have hby : y ≤ b := le_max_right 0 y
    have hexp : 1 ≤ Real.exp b := Real.one_le_exp hb0
    nlinarith
  obtain ⟨w, hw, heq⟩ := intermediate_value_Icc hle hcont ⟨hfa, hfb⟩
  exact ⟨w, hw.1, heq⟩

/-- Principal real branch `W₀` of the Lambert `W` function on `[-e⁻¹, ∞)`
(Section 3 Eq. (1), line 666; Appendix E, line 1337). Returns `0` outside its domain. -/
noncomputable def lambertW0 (y : ℝ) : ℝ :=
  if h : -Real.exp (-1) ≤ y then (exists_mul_exp_ge_neg_one h).choose else 0

/-- For `y ≥ -e⁻¹`, `W₀(y) ≥ -1`. -/
theorem lambertW0_ge_neg_one {y : ℝ} (hy : -Real.exp (-1) ≤ y) : -1 ≤ lambertW0 y := by
  rw [lambertW0, dite_eq_left hy]
  exact (exists_mul_exp_ge_neg_one hy).choose_spec.1

/-- Defining functional equation `W₀(y) * exp(W₀(y)) = y` for `y ≥ -e⁻¹`. -/
theorem lambertW0_mul_exp {y : ℝ} (hy : -Real.exp (-1) ≤ y) :
    lambertW0 y * Real.exp (lambertW0 y) = y := by
  rw [lambertW0, dite_eq_left hy]
  exact (exists_mul_exp_ge_neg_one hy).choose_spec.2

/-- Uniqueness of the principal branch: if `w ≥ -1` and `w * exp w = y`, then `W₀(y) = w`. -/
theorem lambertW0_eq_of_mul_exp {w y : ℝ} (hw : -1 ≤ w) (h : w * Real.exp w = y) :
    lambertW0 y = w := by
  have hy : -Real.exp (-1) ≤ y := by
    rw [← h]
    have hle := strictMonoOn_mul_exp.monotoneOn Set.self_mem_Ici hw hw
    simpa using hle
  exact strictMonoOn_mul_exp.injOn (lambertW0_ge_neg_one hy) hw
    ((lambertW0_mul_exp hy).trans h.symm)

/-- For `y > -e⁻¹`, `W₀(y) > -1`. -/
theorem lambertW0_gt_neg_one {y : ℝ} (hy : -Real.exp (-1) < y) : -1 < lambertW0 y := by
  have hge := lambertW0_ge_neg_one hy.le
  refine lt_of_le_of_ne hge ?_
  intro heq
  have hm := lambertW0_mul_exp hy.le
  rw [← heq] at hm
  linarith

/-- `W₀` is strictly increasing on `[-e⁻¹, ∞)` (Section 3, line 668). -/
theorem lambertW0_strictMonoOn : StrictMonoOn lambertW0 (Set.Ici (-Real.exp (-1))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hge : lambertW0 y₂ ≤ lambertW0 y₁ := le_of_not_gt hnot
  have hle := strictMonoOn_mul_exp.monotoneOn (lambertW0_ge_neg_one hy₂) (lambertW0_ge_neg_one hy₁)
    hge
  rw [lambertW0_mul_exp hy₂, lambertW0_mul_exp hy₁] at hle
  linarith

/-- Order equivalence for bounding `W₀(y)` from below: for `-1 ≤ w` and `y ≥ -e⁻¹`,
`w < W₀(y) ↔ w * exp w < y`. -/
theorem lt_lambertW0_iff {w y : ℝ} (hw : -1 ≤ w) (hy : -Real.exp (-1) ≤ y) :
    w < lambertW0 y ↔ w * Real.exp w < y := by
  constructor
  · intro h
    have hlt := strictMonoOn_mul_exp hw (lambertW0_ge_neg_one hy) h
    dsimp only at hlt
    rwa [lambertW0_mul_exp hy] at hlt
  · intro h
    have hwy : -Real.exp (-1) ≤ w * Real.exp w := by
      have hle := strictMonoOn_mul_exp.monotoneOn Set.self_mem_Ici hw hw
      simpa using hle
    rw [← lambertW0_eq_of_mul_exp hw rfl]
    exact lambertW0_strictMonoOn hwy hy h

/-- Order equivalence for bounding `W₀(y)` from above: for `-1 ≤ w` and `y ≥ -e⁻¹`,
`W₀(y) < w ↔ y < w * exp w`. -/
theorem lambertW0_lt_iff {w y : ℝ} (hw : -1 ≤ w) (hy : -Real.exp (-1) ≤ y) :
    lambertW0 y < w ↔ y < w * Real.exp w := by
  constructor
  · intro h
    have hlt := strictMonoOn_mul_exp (lambertW0_ge_neg_one hy) hw h
    dsimp only at hlt
    rwa [lambertW0_mul_exp hy] at hlt
  · intro h
    have hwy : -Real.exp (-1) ≤ w * Real.exp w := by
      have hle := strictMonoOn_mul_exp.monotoneOn Set.self_mem_Ici hw hw
      simpa using hle
    rw [← lambertW0_eq_of_mul_exp hw rfl]
    exact lambertW0_strictMonoOn hy hwy h

/-- Helper: `0 < ρ → -exp (-1) < (ρ - 1) / exp 1`. -/
private theorem neg_exp_neg_one_lt_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    -Real.exp (-1) < (ρ - 1) / Real.exp 1 := by
  rw [Real.exp_neg, lt_div_iff₀ (Real.exp_pos 1), neg_mul, inv_mul_cancel₀ (Real.exp_pos 1).ne']
  linarith

end LambertW0

section SmoothObjective

/-- Coefficient `γ = c_r q / (4 ln 2)` in `𝒞_smooth(T)` (Appendix E, line 1300). -/
noncomputable def smoothGamma (c_r q : ℝ) : ℝ :=
  c_r * q / (4 * Real.log 2)

/-- Coefficient `H = A (A + 2 ln q)` in `𝒞_smooth(T)` (Appendix E, line 1302). -/
noncomputable def smoothH (A q : ℝ) : ℝ :=
  A * (A + 2 * Real.log q)

/-- Coefficient `B = c_w q A` in `𝒞_smooth(T)` (Appendix E, line 1303). -/
noncomputable def smoothB (c_w q A : ℝ) : ℝ :=
  c_w * q * A

/-- Coefficient `d = c_r o m B_M̄ / 4` in `𝒞_smooth(T)` (Appendix E, line 1305). -/
noncomputable def smoothD (c_r o m BM : ℝ) : ℝ :=
  c_r * o * m * BM / 4

/-- Full smooth fanout objective
`𝒞_smooth(T) = M { γ (T - 1) [H / ln T - A] + B / ln T + d (T + 3) }`
(Appendix E, `app:lambert`, Eq. `eq:csmooth`, lines 1289–1294). -/
noncomputable def smoothCost (M γ H A B d T : ℝ) : ℝ :=
  M * (γ * (T - 1) * (H / Real.log T - A) + B / Real.log T + d * (T + 3))

/-- **Exact algebraic derivation of `eq:csmooth`**: summing the smooth novel screening cost (minus
the `T`-independent constant `c_r q M log₂ q`), the smooth compaction write cost
`c_w q M (A / x)`, and the smooth duplicate screening cost `c_r o m M ((T + 3)/4) B_M̄` yields
`smoothCost` identically for all `T > 1` (Appendix E, `app:lambert`, lines 1247–1307). -/
theorem smoothCost_eq_sum_components {c_r c_w q o m BM M T : ℝ} (hT : 1 < T) :
    let A := Real.log M
    let L := Real.logb T M
    (c_r * q * M *
        (Real.logb 2 q + L * ((T - 1) / 2) * Real.logb 2 q +
          L * (L - 1) * ((T - 1) / 4) * Real.logb 2 T) +
      c_w * q * M * (A / Real.log T) +
      c_r * o * m * M * ((T + 3) / 4) * BM) -
      c_r * q * M * Real.logb 2 q =
      smoothCost M (smoothGamma c_r q) (smoothH A q) A (smoothB c_w q A)
        (smoothD c_r o m BM) T := by
  intro A L
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  unfold smoothCost smoothGamma smoothH smoothB smoothD
  dsimp only [A, L]
  simp only [Real.logb]
  field_simp [hlog2, hlogT]
  ring

end SmoothObjective

section OrdinaryLambert

/-- Retained leading novel-scan coefficient `a = (1/2) c_r q (log₂ q) A`
(Appendix E, `app:lambert`, line 1318). -/
noncomputable def coarseCoeffA (c_r q A : ℝ) : ℝ :=
  (1 / 2 : ℝ) * c_r * q * Real.logb 2 q * A

/-- Exact splitting of the novel bracket:
`γ (T - 1) [H / x - A] = a (T - 1) / x + γ (T - 1) [A² / x - A]`
(Appendix E, `app:lambert`, lines 1314–1317). -/
theorem novelBracket_split (c_r q A T : ℝ) (hT : 1 < T) :
    let x := Real.log T
    smoothGamma c_r q * (T - 1) * (smoothH A q / x - A) =
      coarseCoeffA c_r q A * (T - 1) / x +
        smoothGamma c_r q * (T - 1) * (A ^ 2 / x - A) := by
  intro x
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hx : x ≠ 0 := (Real.log_pos hT).ne'
  unfold smoothGamma smoothH coarseCoeffA
  rw [Real.logb]
  field_simp [hlog2, hx]
  ring

/-- Exact ratio of the dropped level-dependent remainder to the retained `a`-term equals
`ln(M / T) / (2 ln q)` (Appendix E, `app:lambert`, lines 1319–1321). -/
theorem novelBracket_remainder_ratio {c_r q M T : ℝ}
    (hcr : 0 < c_r) (hq : 1 < q) (hM : 1 < M) (hT : 1 < T) :
    let A := Real.log M
    let x := Real.log T
    (smoothGamma c_r q * (T - 1) * (A ^ 2 / x - A)) / (coarseCoeffA c_r q A * (T - 1) / x) =
      Real.log (M / T) / (2 * Real.log q) := by
  intro A x
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hA : A ≠ 0 := (Real.log_pos hM).ne'
  have hx : x ≠ 0 := (Real.log_pos hT).ne'
  have hTsub : T - 1 ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  unfold smoothGamma coarseCoeffA
  rw [Real.logb, Real.log_div (by linarith) (by linarith)]
  change ((c_r * q / (4 * Real.log 2)) * (T - 1) * (A ^ 2 / x - A)) /
      (((1 / 2 : ℝ) * c_r * q * (Real.log q / Real.log 2) * A) * (T - 1) / x) =
    (A - x) / (2 * Real.log q)
  field_simp [hlog2, hlogq, hA, hx, hTsub, hcr.ne', hq0]
  ring

/-- Simplified coarse objective `Ĉ(T) = (M / ln T) * (a (T - 1) + B)`
(Appendix E, `app:lambert`, line 1330). -/
noncomputable def coarseCost (M a B T : ℝ) : ℝ :=
  (M / Real.log T) * (a * (T - 1) + B)

/-- Dimensionless write-to-read ratio `ρ = 2 c_w / (c_r log₂ q)`
(Section 3 line 668; Appendix E line 1334). -/
noncomputable def lambertRho (c_r c_w q : ℝ) : ℝ :=
  2 * c_w / (c_r * Real.logb 2 q)

/-- Exact cancellation of `A = ln M` in `B / a = ρ = 2 c_w / (c_r log₂ q)`, showing `K` drops
out of the coarse optimum (Section 3 line 668; Appendix E lines 1334, 1340). -/
theorem lambertRho_eq_div {c_r c_w q A : ℝ} (hcr : c_r ≠ 0) (hq : 1 < q) (hA : A ≠ 0) :
    smoothB c_w q A / coarseCoeffA c_r q A = lambertRho c_r c_w q := by
  have hlogq : Real.logb 2 q ≠ 0 := (Real.logb_pos (by norm_num) hq).ne'
  have hq0 : q ≠ 0 := by linarith
  unfold smoothB coarseCoeffA lambertRho
  field_simp [hcr, hq0, hA, hlogq]

/-- Closed-form ordinary-Lambert fanout `T_Lambert = exp(1 + W₀((ρ - 1) / e))`
(Section 3 Eq. (1), line 666; Appendix E, line 1337). -/
noncomputable def lambertFanout (ρ : ℝ) : ℝ :=
  Real.exp (1 + lambertW0 ((ρ - 1) / Real.exp 1))

/-- For any `ρ > 0`, `1 < T_Lambert(ρ)`. -/
theorem lambertFanout_gt_one {ρ : ℝ} (hρ : 0 < ρ) : 1 < lambertFanout ρ := by
  have hw := lambertW0_gt_neg_one (neg_exp_neg_one_lt_of_pos hρ)
  unfold lambertFanout
  exact Real.one_lt_exp_iff.mpr (by linarith)

/-- Exact derivative of the coarse objective `Ĉ(T)` for `T > 1`:
`Ĉ'(T) = (M / (T (ln T)²)) * (a T (ln T - 1) - (B - a))`
(Appendix E, `app:lambert`, lines 1328–1332). -/
theorem hasDerivAt_coarseCost (M a B : ℝ) {T : ℝ} (hT : 1 < T) :
    HasDerivAt (coarseCost M a B)
      ((M / (T * (Real.log T) ^ 2)) * (a * (T * (Real.log T - 1)) - (B - a))) T := by
  have hTpos : 0 < T := by linarith
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have h1 : HasDerivAt (fun t : ℝ => M / Real.log t) (-M / (T * (Real.log T) ^ 2)) T := by
    have hd : HasDerivAt (fun t : ℝ => M / Real.log t)
        ((0 * Real.log T - M * T⁻¹) / (Real.log T) ^ 2) T :=
      (hasDerivAt_const T M).div (Real.hasDerivAt_log hTpos.ne') hlog
    exact hd.congr_deriv (by field_simp [hTpos.ne', hlog]; ring)
  have h2 : HasDerivAt (fun t : ℝ => a * (t - 1) + B) a T := by
    have hd : HasDerivAt (fun t : ℝ => a * (t - 1) + B) (0 * (T - 1) + a * (1 - 0) + 0) T :=
      ((hasDerivAt_const T a).mul ((hasDerivAt_id T).sub (hasDerivAt_const T 1))).add
        (hasDerivAt_const T B)
    exact hd.congr_deriv (by ring)
  have hprod : HasDerivAt (fun t : ℝ => (M / Real.log t) * (a * (t - 1) + B))
      ((-M / (T * (Real.log T) ^ 2)) * (a * (T - 1) + B) + (M / Real.log T) * a) T :=
    h1.mul h2
  change HasDerivAt (fun t : ℝ => (M / Real.log t) * (a * (t - 1) + B)) _ T
  exact hprod.congr_deriv (by field_simp [hTpos.ne', hlog]; ring)

/-- For `ρ > 0`, `T = T_Lambert(ρ)` is the unique solution in `(1, ∞)` to the stationary equation
`T (ln T - 1) = ρ - 1` (Appendix E, `app:lambert`, lines 1332–1338). -/
theorem lambertFanout_stationary_iff {ρ T : ℝ} (hρ : 0 < ρ) (hT : 1 < T) :
    T * (Real.log T - 1) = ρ - 1 ↔ T = lambertFanout ρ := by
  have hy : -Real.exp (-1) ≤ (ρ - 1) / Real.exp 1 := (neg_exp_neg_one_lt_of_pos hρ).le
  have hTpos : 0 < T := by linarith
  constructor
  · intro hstat
    have hw_ge : -1 ≤ Real.log T - 1 := by linarith [Real.log_pos hT]
    have hmul : (Real.log T - 1) * Real.exp (Real.log T - 1) = (ρ - 1) / Real.exp 1 := by
      rw [Real.exp_sub, Real.exp_log hTpos]
      calc
        (Real.log T - 1) * (T / Real.exp 1) = (T * (Real.log T - 1)) / Real.exp 1 := by ring
        _ = (ρ - 1) / Real.exp 1 := by rw [hstat]
    have hW := lambertW0_eq_of_mul_exp hw_ge hmul
    unfold lambertFanout
    rw [hW]
    have hadd : 1 + (Real.log T - 1) = Real.log T := by ring
    rw [hadd, Real.exp_log hTpos]
  · intro hEq
    subst hEq
    unfold lambertFanout
    rw [Real.log_exp]
    have h1 : 1 + lambertW0 ((ρ - 1) / Real.exp 1) - 1 = lambertW0 ((ρ - 1) / Real.exp 1) := by
      ring
    rw [h1, Real.exp_add]
    calc
      Real.exp 1 * Real.exp (lambertW0 ((ρ - 1) / Real.exp 1)) *
          lambertW0 ((ρ - 1) / Real.exp 1)
        = Real.exp 1 * (lambertW0 ((ρ - 1) / Real.exp 1) *
            Real.exp (lambertW0 ((ρ - 1) / Real.exp 1))) := by ring
      _ = Real.exp 1 * ((ρ - 1) / Real.exp 1) := by rw [lambertW0_mul_exp hy]
      _ = ρ - 1 := mul_div_cancel₀ _ (Real.exp_pos 1).ne'

/-- Helper: `T ↦ T (ln T - 1)` is strictly increasing on `(1, ∞)`. -/
private theorem strictMonoOn_mul_log_sub_one :
    StrictMonoOn (fun T : ℝ => T * (Real.log T - 1)) (Set.Ioi (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) ?_ ?_
  · refine continuousOn_id.mul ((Real.continuousOn_log.mono ?_).sub continuousOn_const)
    intro T hT; exact (show (0 : ℝ) < T by linarith [Set.mem_Ioi.mp hT]).ne'
  · intro T hT
    rw [interior_Ioi] at hT
    have hT1 : 1 < T := Set.mem_Ioi.mp hT
    have hT0 : 0 < T := by linarith
    have hd : HasDerivAt (fun t : ℝ => t * (Real.log t - 1)) (Real.log T) T := by
      have h : HasDerivAt (fun t : ℝ => t * (Real.log t - 1))
          (1 * (Real.log T - 1) + T * (T⁻¹ - 0)) T :=
        (hasDerivAt_id T).mul ((Real.hasDerivAt_log hT0.ne').sub (hasDerivAt_const T 1))
      exact h.congr_deriv (by field_simp [hT0.ne']; ring)
    rw [hd.deriv]
    exact Real.log_pos hT1

/-- **Unique global minimality of `T_Lambert`**: for `M > 0`, `a > 0`, `B > 0`, and `ρ = B / a`,
`T_Lambert(ρ)` is the unique global minimizer of `Ĉ(T)` on `(1, ∞)`
(Section 3 Eq. (1); Appendix E, lines 1328–1339). -/
theorem lambertFanout_isUniqueGlobalMin {M a B : ℝ} (hM : 0 < M) (ha : 0 < a) (hB : 0 < B) :
    let TStar := lambertFanout (B / a)
    1 < TStar ∧ ∀ T : ℝ, 1 < T → T ≠ TStar → coarseCost M a B TStar < coarseCost M a B T := by
  intro TStar
  have hρ : 0 < B / a := div_pos hB ha
  have hTStar : 1 < TStar := lambertFanout_gt_one hρ
  have hstat : TStar * (Real.log TStar - 1) = B / a - 1 :=
    (lambertFanout_stationary_iff hρ hTStar).mpr rfl
  refine ⟨hTStar, fun T hT hne => ?_⟩
  have hcont : ContinuousOn (coarseCost M a B) (Set.Ioi (1 : ℝ)) := by
    unfold coarseCost
    refine (continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_).mul
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add continuousOn_const)
    · intro t ht; exact (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
    · intro t ht; exact (Real.log_pos (Set.mem_Ioi.mp ht)).ne'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (coarseCost M a B) (Set.Ioc 1 TStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 1 TStar)
        (hcont.mono (fun _ hx => hx.1)) fun t ht => ?_
      rw [interior_Ioc] at ht
      have hd := (hasDerivAt_coarseCost M a B ht.1).deriv
      rw [hd]
      have hg : t * (Real.log t - 1) < TStar * (Real.log TStar - 1) :=
        strictMonoOn_mul_log_sub_one ht.1 hTStar ht.2
      rw [hstat] at hg
      have hfac : a * (t * (Real.log t - 1)) - (B - a) < 0 := by
        have hmul := mul_lt_mul_of_pos_left hg ha
        have hba : a * (B / a - 1) = B - a := by field_simp [ha.ne']
        linarith
      have hpos : 0 < M / (t * (Real.log t) ^ 2) := by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlog : 0 < Real.log t := Real.log_pos ht.1
        positivity
      exact mul_neg_of_pos_of_neg hpos hfac
    exact hanti ⟨hT, hlt.le⟩ ⟨hTStar, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (coarseCost M a B) (Set.Ici TStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici TStar)
        (hcont.mono (fun _ hx => lt_of_lt_of_le hTStar hx)) fun t ht => ?_
      rw [interior_Ici] at ht
      have ht1 : 1 < t := lt_trans hTStar ht
      have hd := (hasDerivAt_coarseCost M a B ht1).deriv
      rw [hd]
      have hg : TStar * (Real.log TStar - 1) < t * (Real.log t - 1) :=
        strictMonoOn_mul_log_sub_one hTStar ht1 ht
      rw [hstat] at hg
      have hfac : 0 < a * (t * (Real.log t - 1)) - (B - a) := by
        have hmul := mul_lt_mul_of_pos_left hg ha
        have hba : a * (B / a - 1) = B - a := by field_simp [ha.ne']
        linarith
      have hpos : 0 < M / (t * (Real.log t) ^ 2) := by
        have ht0 : 0 < t := by linarith
        have hlog : 0 < Real.log t := Real.log_pos ht1
        positivity
      exact mul_pos hpos hfac
    exact hmono le_rfl hgt.le hgt

/-- `T_Lambert(ρ)` is strictly increasing in `ρ` on `(0, ∞)` (Section 3, line 668). -/
theorem lambertFanout_strictMonoOn_rho : StrictMonoOn lambertFanout (Set.Ioi (0 : ℝ)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hy₁ : -Real.exp (-1) ≤ (ρ₁ - 1) / Real.exp 1 := (neg_exp_neg_one_lt_of_pos hρ₁).le
  have hy₂ : -Real.exp (-1) ≤ (ρ₂ - 1) / Real.exp 1 := (neg_exp_neg_one_lt_of_pos hρ₂).le
  have hylt : (ρ₁ - 1) / Real.exp 1 < (ρ₂ - 1) / Real.exp 1 :=
    div_lt_div_of_pos_right (by linarith) (Real.exp_pos 1)
  have hwlt := lambertW0_strictMonoOn hy₁ hy₂ hylt
  unfold lambertFanout
  exact Real.exp_lt_exp.mpr (by linarith)

/-- For fixed `q > 1`, `T_Lambert` strictly increases with the write-to-read cost ratio `c_w / c_r`
(Section 3, line 668). -/
theorem lambertFanout_strictMono_costRatio {q c_r₁ c_w₁ c_r₂ c_w₂ : ℝ}
    (hq : 1 < q) (hcr₁ : 0 < c_r₁) (hcw₁ : 0 < c_w₁) (hcr₂ : 0 < c_r₂) (hcw₂ : 0 < c_w₂)
    (hratio : c_w₁ / c_r₁ < c_w₂ / c_r₂) :
    lambertFanout (lambertRho c_r₁ c_w₁ q) < lambertFanout (lambertRho c_r₂ c_w₂ q) := by
  have hlogq : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) hq
  have hρ₁ : 0 < lambertRho c_r₁ c_w₁ q := by unfold lambertRho; positivity
  have hρ₂ : 0 < lambertRho c_r₂ c_w₂ q := by unfold lambertRho; positivity
  have hlt : lambertRho c_r₁ c_w₁ q < lambertRho c_r₂ c_w₂ q := by
    unfold lambertRho
    have h1 : 2 * c_w₁ / (c_r₁ * Real.logb 2 q) = (2 / Real.logb 2 q) * (c_w₁ / c_r₁) := by ring
    have h2 : 2 * c_w₂ / (c_r₂ * Real.logb 2 q) = (2 / Real.logb 2 q) * (c_w₂ / c_r₂) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hratio (div_pos (by norm_num) hlogq)
  exact lambertFanout_strictMonoOn_rho hρ₁ hρ₂ hlt

/-- For fixed `c_r, c_w > 0`, `T_Lambert` strictly decreases as the novel keys per dataset
`q = ν m` increase on `(1, ∞)` (Section 3, line 668). -/
theorem lambertFanout_strictAnti_novelKeys {c_r c_w q₁ q₂ : ℝ}
    (hcr : 0 < c_r) (hcw : 0 < c_w) (hq₁ : 1 < q₁) (hq : q₁ < q₂) :
    lambertFanout (lambertRho c_r c_w q₂) < lambertFanout (lambertRho c_r c_w q₁) := by
  have hq₂ : 1 < q₂ := lt_trans hq₁ hq
  have hlog₁ : 0 < Real.logb 2 q₁ := Real.logb_pos (by norm_num) hq₁
  have hlog₂ : 0 < Real.logb 2 q₂ := Real.logb_pos (by norm_num) hq₂
  have hlog_lt : Real.logb 2 q₁ < Real.logb 2 q₂ :=
    Real.logb_lt_logb (by norm_num) (by linarith) hq
  have hρ₁ : 0 < lambertRho c_r c_w q₁ := by unfold lambertRho; positivity
  have hρ₂ : 0 < lambertRho c_r c_w q₂ := by unfold lambertRho; positivity
  have hlt : lambertRho c_r c_w q₂ < lambertRho c_r c_w q₁ := by
    unfold lambertRho
    exact div_lt_div_of_pos_left (by positivity) (mul_pos hcr hlog₁)
      (mul_lt_mul_of_pos_left hlog_lt hcr)
  exact lambertFanout_strictMonoOn_rho hρ₂ hρ₁ hlt

end OrdinaryLambert

section GeneralizedLambert

/-- Left-hand side `e^x [-(γ A - d) x² + γ H x - γ H]` of the full scalar stationary equation
(`eq:scalar`, Appendix E, line 1350). -/
noncomputable def scalarStationaryLHS (γ H A d x : ℝ) : ℝ :=
  Real.exp x * (-((γ * A - d) * x ^ 2) + γ * H * x - γ * H)

/-- Exact derivative of the full smooth objective `𝒞_smooth(T)` for `T > 1`
(Appendix E, `app:lambert`, lines 1345–1351). -/
theorem hasDerivAt_smoothCost (M γ H A B d : ℝ) {T : ℝ} (hT : 1 < T) :
    HasDerivAt (smoothCost M γ H A B d)
      ((M / (T * (Real.log T) ^ 2)) *
        (scalarStationaryLHS γ H A d (Real.log T) - (B - γ * H))) T := by
  have hTpos : 0 < T := by linarith
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have h1 : HasDerivAt (fun t : ℝ => γ * (t - 1)) γ T := by
    have h : HasDerivAt (fun t : ℝ => γ * (t - 1)) (0 * (T - 1) + γ * (1 - 0)) T :=
      (hasDerivAt_const T γ).mul ((hasDerivAt_id T).sub (hasDerivAt_const T 1))
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => H / Real.log t - A) (-H / (T * (Real.log T) ^ 2)) T := by
    have h : HasDerivAt (fun t : ℝ => H / Real.log t - A)
        ((0 * Real.log T - H * T⁻¹) / (Real.log T) ^ 2 - 0) T :=
      ((hasDerivAt_const T H).div (Real.hasDerivAt_log hTpos.ne') hlog).sub
        (hasDerivAt_const T A)
    exact h.congr_deriv (by field_simp [hTpos.ne', hlog]; ring)
  have h3 : HasDerivAt (fun t : ℝ => B / Real.log t) (-B / (T * (Real.log T) ^ 2)) T := by
    have h : HasDerivAt (fun t : ℝ => B / Real.log t)
        ((0 * Real.log T - B * T⁻¹) / (Real.log T) ^ 2) T :=
      (hasDerivAt_const T B).div (Real.hasDerivAt_log hTpos.ne') hlog
    exact h.congr_deriv (by field_simp [hTpos.ne', hlog]; ring)
  have h4 : HasDerivAt (fun t : ℝ => d * (t + 3)) d T := by
    have h : HasDerivAt (fun t : ℝ => d * (t + 3)) (0 * (T + 3) + d * (1 + 0)) T :=
      (hasDerivAt_const T d).mul ((hasDerivAt_id T).add (hasDerivAt_const T 3))
    exact h.congr_deriv (by ring)
  have htot : HasDerivAt
      (fun t : ℝ => M * (γ * (t - 1) * (H / Real.log t - A) + B / Real.log t + d * (t + 3)))
      (0 * (γ * (T - 1) * (H / Real.log T - A) + B / Real.log T + d * (T + 3)) +
        M * ((γ * (H / Real.log T - A) + γ * (T - 1) * (-H / (T * (Real.log T) ^ 2))) +
          (-B / (T * (Real.log T) ^ 2)) + d)) T :=
    (hasDerivAt_const T M).mul (((h1.mul h2).add h3).add h4)
  change HasDerivAt
    (fun t : ℝ => M * (γ * (t - 1) * (H / Real.log t - A) + B / Real.log t + d * (t + 3))) _ T
  refine htot.congr_deriv ?_
  unfold scalarStationaryLHS
  rw [Real.exp_log hTpos]
  field_simp [hTpos.ne', hlog]
  ring

/-- **Full scalar stationary equation** (`eq:scalar`): for `M > 0` and `T > 1` (setting
`x = ln T`), `𝒞_smooth'(T) = 0 ↔ e^x [-(γ A - d) x² + γ H x - γ H] = B - γ H`
(Appendix E, `app:lambert`, line 1350). -/
theorem deriv_smoothCost_eq_zero_iff_scalar {M γ H A B d T : ℝ} (hM : 0 < M) (hT : 1 < T) :
    deriv (smoothCost M γ H A B d) T = 0 ↔
      scalarStationaryLHS γ H A d (Real.log T) = B - γ * H := by
  rw [(hasDerivAt_smoothCost M γ H A B d hT).deriv]
  have hfac : M / (T * (Real.log T) ^ 2) ≠ 0 := by
    have hTpos : 0 < T := by linarith
    have hlog : 0 < Real.log T := Real.log_pos hT
    positivity
  rw [mul_eq_zero, or_iff_right hfac, sub_eq_zero]

/-- **Special case `λ = γ A - d = 0`**: `eq:scalar` reduces to the ordinary-Lambert form
`T = exp(1 + W₀((B - γ H) / (e γ H)))` (Appendix E, `app:lambert`, lines 1353–1356). -/
theorem scalar_iff_lambert_of_lambda_eq_zero {γ H A B d T : ℝ}
    (hlam : γ * A - d = 0) (hgH : 0 < γ * H) (hB : 0 < B) (hT : 1 < T) :
    scalarStationaryLHS γ H A d (Real.log T) = B - γ * H ↔
      T = Real.exp (1 + lambertW0 ((B - γ * H) / (Real.exp 1 * (γ * H)))) := by
  have hTpos : 0 < T := by linarith
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : -Real.exp (-1) ≤ (B - γ * H) / (Real.exp 1 * (γ * H)) := by
    rw [Real.exp_neg, le_div_iff₀ (mul_pos hexp hgH)]
    have : -(Real.exp 1)⁻¹ * (Real.exp 1 * (γ * H)) = -(γ * H) := by
      rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hexp.ne', one_mul]
    linarith
  unfold scalarStationaryLHS
  rw [hlam, zero_mul, neg_zero, zero_add]
  constructor
  · intro hEq
    have hmul : (Real.log T - 1) * Real.exp (Real.log T - 1) =
        (B - γ * H) / (Real.exp 1 * (γ * H)) := by
      rw [Real.exp_sub, Real.exp_log hTpos]
      have hfactor : T * (Real.log T - 1) * (γ * H) = B - γ * H := by
        rw [Real.exp_log hTpos] at hEq
        linarith
      rw [← hfactor]
      have hgH0 : γ * H ≠ 0 := hgH.ne'
      field_simp [hexp.ne', hgH0]
      rw [mul_assoc, mul_div_cancel_right₀ _ hgH0]
    have hw_ge : -1 ≤ Real.log T - 1 := by linarith [Real.log_pos hT]
    have hW := lambertW0_eq_of_mul_exp hw_ge hmul
    rw [hW]
    have hadd : 1 + (Real.log T - 1) = Real.log T := by ring
    rw [hadd, Real.exp_log hTpos]
  · intro hTeq
    rw [hTeq, Real.log_exp]
    set w := lambertW0 ((B - γ * H) / (Real.exp 1 * (γ * H)))
    have hmw : w * Real.exp w = (B - γ * H) / (Real.exp 1 * (γ * H)) := lambertW0_mul_exp hy
    rw [Real.exp_add]
    calc
      Real.exp 1 * Real.exp w * (γ * H * (1 + w) - γ * H)
        = (Real.exp 1 * (γ * H)) * (w * Real.exp w) := by ring
      _ = (Real.exp 1 * (γ * H)) * ((B - γ * H) / (Real.exp 1 * (γ * H))) := by rw [hmw]
      _ = B - γ * H := mul_div_cancel₀ _ (mul_pos hexp hgH).ne'

/-- **General case `λ = γ A - d ≠ 0` (Mező–Baricz two-parameter generalized Lambert equation)**:
when the discriminant `Δ = γ² H² - 4 λ γ H ≥ 0`, `eq:scalar` is equivalent to
`e^x (x - r₊)(x - r₋) = (γ H - B) / λ` with
`r_± = (γ H ± √(γ² H² - 4 λ γ H)) / (2 λ)` (Appendix E, `app:lambert`, lines 1357–1368). -/
theorem scalar_iff_genLambert_of_lambda_ne_zero {γ H A B d x : ℝ}
    (hlam : γ * A - d ≠ 0) (hdisc : 0 ≤ (γ * H) ^ 2 - 4 * (γ * A - d) * (γ * H)) :
    let lam := γ * A - d
    let rPlus := (γ * H + Real.sqrt ((γ * H) ^ 2 - 4 * lam * (γ * H))) / (2 * lam)
    let rMinus := (γ * H - Real.sqrt ((γ * H) ^ 2 - 4 * lam * (γ * H))) / (2 * lam)
    scalarStationaryLHS γ H A d x = B - γ * H ↔
      Real.exp x * (x - rPlus) * (x - rMinus) = (γ * H - B) / lam := by
  intro lam rPlus rMinus
  have hlam' : lam ≠ 0 := hlam
  set s := Real.sqrt ((γ * H) ^ 2 - 4 * lam * (γ * H))
  have hsq : s ^ 2 = (γ * H) ^ 2 - 4 * lam * (γ * H) := Real.sq_sqrt hdisc
  have hquad : -(lam * x ^ 2) + γ * H * x - γ * H = -lam * ((x - rPlus) * (x - rMinus)) := by
    have h4 : 4 * lam * (-lam * ((x - rPlus) * (x - rMinus))) =
        4 * lam * (-(lam * x ^ 2) + γ * H * x - γ * H) := by
      have h2lam : 2 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam'
      have hr : (2 * lam) * (x - rPlus) = 2 * lam * x - (γ * H + s) := by
        dsimp only [rPlus]
        rw [mul_sub, mul_div_cancel₀ _ h2lam]
      have hl : (2 * lam) * (x - rMinus) = 2 * lam * x - (γ * H - s) := by
        dsimp only [rMinus]
        rw [mul_sub, mul_div_cancel₀ _ h2lam]
      have hmul : (2 * lam * (x - rPlus)) * (2 * lam * (x - rMinus)) =
          (2 * lam * x - (γ * H + s)) * (2 * lam * x - (γ * H - s)) := by rw [hr, hl]
      calc
        4 * lam * (-lam * ((x - rPlus) * (x - rMinus)))
          = -((2 * lam * (x - rPlus)) * (2 * lam * (x - rMinus))) := by ring
        _ = -((2 * lam * x - (γ * H + s)) * (2 * lam * x - (γ * H - s))) := by rw [hmul]
        _ = -(4 * lam ^ 2 * x ^ 2 - 4 * lam * (γ * H) * x + ((γ * H) ^ 2 - s ^ 2)) := by ring
        _ = -(4 * lam ^ 2 * x ^ 2 - 4 * lam * (γ * H) * x + 4 * lam * (γ * H)) := by
              rw [hsq]; ring
        _ = 4 * lam * (-(lam * x ^ 2) + γ * H * x - γ * H) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hlam') h4.symm
  unfold scalarStationaryLHS
  change Real.exp x * (-(lam * x ^ 2) + γ * H * x - γ * H) = B - γ * H ↔
    Real.exp x * (x - rPlus) * (x - rMinus) = (γ * H - B) / lam
  rw [hquad]
  constructor
  · intro h
    have h1 : Real.exp x * (x - rPlus) * (x - rMinus) * lam = γ * H - B := by linarith
    exact (eq_div_iff hlam').mpr h1
  · intro h
    have h1 : Real.exp x * (x - rPlus) * (x - rMinus) * lam = γ * H - B := (eq_div_iff hlam').mp h
    linarith

end GeneralizedLambert

section OperatingPointVerification

/-- Elementary two-sided Taylor bracket for `log(1 + x)` when `x ≥ 0`:
`x - x² / 2 ≤ log(1 + x) ≤ x - x² / 2 + x³ / 3`. -/
private theorem log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * (0 + 1)) t :=
        (Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_const t 1).add (hasDerivAt_id t))
      have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact (hlog.sub hpoly).congr_deriv (by push_cast; field_simp [hpos.ne']; ring)
    have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_).sub
          (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2))
        intro t ht; exact (show (0 : ℝ) < 1 + t by linarith [Set.mem_Ici.mp ht]).ne'
      · intro t ht; rw [interior_Ici] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hderiv t ht).deriv]
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hpos : 0 < 1 + t := by linarith
        positivity
    have h0 := hmono Set.self_mem_Ici hx hx
    simp only [f, add_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * (0 + 1)) t :=
        (Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_const t 1).add (hasDerivAt_id t))
      have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3)
          (1 - (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 3) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)
      exact (hpoly.sub hlog).congr_deriv (by push_cast; field_simp [hpos.ne']; ring)
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
          ((continuousOn_id.pow 3).div_const 3)).sub
          (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_)
        intro t ht; exact (show (0 : ℝ) < 1 + t by linarith [Set.mem_Ici.mp ht]).ne'
      · intro t ht; rw [interior_Ici] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hderiv t ht).deriv]
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hpos : 0 < 1 + t := by linarith
        positivity
    have h0 := hmono Set.self_mem_Ici hx hx
    simp only [g, add_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] at h0
    linarith

/-- Elementary two-sided Taylor bracket for `log(1 - x)` when `0 ≤ x ≤ 1 / 2`:
`-x - x² / 2 - x³ ≤ log(1 - x) ≤ -x - x² / 2`. -/
private theorem log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 - t) - (-t - t ^ 2 / 2 - t ^ 3)
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt f (t ^ 2 * (2 - 3 * t) / (1 - t)) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (0 - 1)) t :=
        (Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
      have hpoly : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2 - s ^ 3)
          (-1 - (2 : ℕ) * t ^ (2 - 1) / 2 - (3 : ℕ) * t ^ (3 - 1)) t :=
        (((hasDerivAt_id t).neg).sub ((hasDerivAt_pow 2 t).div_const 2)).sub (hasDerivAt_pow 3 t)
      exact (hlog.sub hpoly).congr_deriv (by push_cast; field_simp [hpos.ne']; ring)
    have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · refine (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_).sub
          (((continuousOn_id.neg).sub ((continuousOn_id.pow 2).div_const 2)).sub
            (continuousOn_id.pow 3))
        intro t ht; exact (show (0 : ℝ) < 1 - t by linarith [ht.2]).ne'
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        have hpos : 0 < 1 - t := by linarith [ht.2]
        have h23 : 0 ≤ 2 - 3 * t := by linarith [ht.2]
        positivity
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    simp only [f, sub_zero, Real.log_one, neg_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_div] at h0
    linarith
  · let g : ℝ → ℝ := fun t => (-t - t ^ 2 / 2) - Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (t ^ 2 / (1 - t)) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (0 - 1)) t :=
        (Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
      have hpoly : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        ((hasDerivAt_id t).neg).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact (hpoly.sub hlog).congr_deriv (by push_cast; field_simp [hpos.ne']; ring)
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · refine ((continuousOn_id.neg).sub ((continuousOn_id.pow 2).div_const 2)).sub
          (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_)
        intro t ht; exact (show (0 : ℝ) < 1 - t by linarith [ht.2]).ne'
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        have hpos : 0 < 1 - t := by linarith [ht.2]
        positivity
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    simp only [g, sub_zero, Real.log_one, neg_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h0
    linarith

/-- Bracket for `ln(17.5 × 10⁶)` via `17500000 = 2 ^ 24 * (1 + 22587 / 524288)`. -/
private theorem log_operating_q_bounds :
    (16.67768 : ℝ) < Real.log (17500000 : ℝ) ∧ Real.log (17500000 : ℝ) < (16.67772 : ℝ) := by
  have heq : (17500000 : ℝ) = (2 : ℝ) ^ 24 * (1 + (22587 : ℝ) / 524288) := by norm_num
  rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hb := log_one_add_bounds (x := (22587 : ℝ) / 524288) (by norm_num)
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  push_cast
  constructor <;> linarith

/-- Bracket for `ln 3` via `3 ^ 5 = 2 ^ 8 * (1 - 13 / 256)`. -/
private theorem log_three_bounds :
    (1.098595 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.098622 : ℝ) := by
  have heq : (3 : ℝ) ^ 5 = (2 : ℝ) ^ 8 * (1 - (13 : ℝ) / 256) := by norm_num
  have hlog : 5 * Real.log 3 = 8 * Real.log 2 + Real.log (1 - (13 : ℝ) / 256) := by
    have h := congrArg Real.log heq
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    push_cast at h
    exact h
  have hb := log_one_sub_bounds (x := (13 : ℝ) / 256) (by norm_num) (by norm_num)
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith

/-- Bracket for `ln 95` via `95 = 2 ^ 5 * 3 * (1 - 1 / 96)`. -/
private theorem log_95_bounds :
    (4.55385 : ℝ) < Real.log 95 ∧ Real.log 95 < (4.55389 : ℝ) := by
  have heq : (95 : ℝ) = (2 : ℝ) ^ 5 * 3 * (1 - (1 : ℝ) / 96) := by norm_num
  rw [heq, Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow]
  have hb := log_one_sub_bounds (x := (1 : ℝ) / 96) (by norm_num) (by norm_num)
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3 := log_three_bounds
  push_cast
  constructor <;> linarith

/-- Bracket for `B_95̄ = avgLogSize 17500000 95 ∈ (29.236, 29.238)`. -/
private theorem operatingPoint_BM_bounds :
    (29.236 : ℝ) < avgLogSize 17500000 95 ∧ avgLogSize 17500000 95 < (29.238 : ℝ) := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3 := log_three_bounds
  have hA := log_95_bounds
  have hq := log_operating_q_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hgam := avgLogSize_eq_gamma (q := (17500000 : ℝ)) (M := 95) (by norm_num) (by decide)
  rw [Real.Gamma_nat_eq_factorial 95, Real.logb] at hgam
  have hst := Stirling.log_stirlingSeq_formula 95
  push_cast at hst
  rw [Real.log_div (by norm_num : (95 : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp] at hst
  have hfac : Real.log (Nat.factorial 95 : ℝ) =
      Real.log (Stirling.stirlingSeq 95) + (1 / 2 : ℝ) * (Real.log 2 + Real.log 95) +
        95 * Real.log 95 - 95 := by
    have h295 : Real.log (2 * (95 : ℝ)) = Real.log 2 + Real.log 95 :=
      Real.log_mul (by norm_num) (by norm_num)
    rw [h295] at hst
    linarith
  have hBM_rew : avgLogSize 17500000 95 * (95 * Real.log 2) =
      95 * Real.log 17500000 + Real.log (Nat.factorial 95 : ℝ) := by
    push_cast at hgam
    rw [hgam]
    field_simp [hlog2_pos.ne']
  have hst_lo : Real.log 3 / 2 < Real.log (Stirling.stirlingSeq 95) := by
    have hsq : Real.sqrt 3 < Real.sqrt Real.pi := Real.sqrt_lt_sqrt (by norm_num) Real.pi_gt_three
    have hlt : Real.sqrt 3 < Stirling.stirlingSeq 95 :=
      lt_of_lt_of_le hsq (Stirling.sqrt_pi_le_stirlingSeq (by decide))
    have hlog := Real.log_lt_log (Real.sqrt_pos.mpr (by norm_num)) hlt
    rwa [Real.log_sqrt (by norm_num)] at hlog
  have hst_hi : Real.log (Stirling.stirlingSeq 95) ≤ 1 - Real.log 2 / 2 := by
    have hmono : Real.log (Stirling.stirlingSeq 95) ≤ Real.log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le 94)
    have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
      rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
        (Real.sqrt_pos.mpr (by norm_num)).ne', Real.log_exp, Real.log_sqrt (by norm_num)]
    exact hmono.trans_eq h1
  have hden : 0 < 95 * Real.log 2 := by positivity
  constructor
  · have hnum : (29.236 : ℝ) * (95 * Real.log 2) < avgLogSize 17500000 95 * (95 * Real.log 2) := by
      rw [hBM_rew, hfac]; linarith
    exact lt_of_mul_lt_mul_right hnum hden.le
  · have hnum : avgLogSize 17500000 95 * (95 * Real.log 2) < (29.238 : ℝ) * (95 * Real.log 2) := by
      rw [hBM_rew, hfac]; linarith
    exact lt_of_mul_lt_mul_right hnum hden.le

/-- Clean sign-separation helper for `scalarStationaryLHS` at `T = 3.49` and `T = 3.50` given
tight parameter brackets (avoids heavy `nlinarith` over unfolded `let`-terms). -/
private theorem operatingPoint_scalar_signs {γ H A B d x349 x350 : ℝ}
    (hgH_lo : (1.3511 : ℝ) < γ * H) (hgH_hi : γ * H < (1.3512 : ℝ))
    (hB_lo : (2.70954 : ℝ) < B) (hB_hi : B < (2.70957 : ℝ))
    (hmlam_lo : (0.03233 : ℝ) < -(γ * A - d)) (hmlam_hi : -(γ * A - d) < (0.03234 : ℝ))
    (hx349_lo : (1.24988 : ℝ) < x349) (hx349_hi : x349 < (1.249915 : ℝ))
    (hx350_lo : (1.25275 : ℝ) < x350) (hx350_hi : x350 < (1.25277 : ℝ)) :
    (3.49 : ℝ) * (-((γ * A - d) * x349 ^ 2) + γ * H * x349 - γ * H) - (B - γ * H) < 0 ∧
      0 < (3.50 : ℝ) * (-((γ * A - d) * x350 ^ 2) + γ * H * x350 - γ * H) - (B - γ * H) := by
  constructor
  · have h1 : (-(γ * A - d)) * x349 ^ 2 < (0.03234 : ℝ) * (1.249915 : ℝ) ^ 2 := by
      have hsq : x349 ^ 2 < (1.249915 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : (γ * H) * (x349 - 1) < (1.3512 : ℝ) * ((1.249915 : ℝ) - 1) := by nlinarith
    have heq : -((γ * A - d) * x349 ^ 2) + γ * H * x349 - γ * H =
        (-(γ * A - d)) * x349 ^ 2 + (γ * H) * (x349 - 1) := by ring
    rw [heq]
    linarith
  · have h1 : (0.03233 : ℝ) * (1.25275 : ℝ) ^ 2 < (-(γ * A - d)) * x350 ^ 2 := by
      have hsq : (1.25275 : ℝ) ^ 2 < x350 ^ 2 := by nlinarith
      nlinarith
    have h2 : (1.3511 : ℝ) * ((1.25275 : ℝ) - 1) < (γ * H) * (x350 - 1) := by nlinarith
    have heq : -((γ * A - d) * x350 ^ 2) + γ * H * x350 - γ * H =
        (-(γ * A - d)) * x350 ^ 2 + (γ * H) * (x350 - 1) := by ring
    rw [heq]
    linarith

/-- **Operating-point verification of `ρ ≈ 2.279` and `T_Lambert ≈ 3.80`**: at
`q = 17.5 × 10⁶`, `c_r = 1.24 ns`, `c_w = 34 ns`,
`2.279 < ρ < 2.280` and `3.80 < T_Lambert < 3.81`
(Section 3 line 669; Appendix E, `app:lambert`, lines 1371–1374). -/
theorem operatingPoint_rho_and_lambert_bounds :
    let q : ℝ := 17500000
    let c_r : ℝ := 124 / 10 ^ 11
    let c_w : ℝ := 34 / 10 ^ 9
    let ρ := lambertRho c_r c_w q
    (2.279 : ℝ) < ρ ∧ ρ < (2.280 : ℝ) ∧
      (3.80 : ℝ) < lambertFanout ρ ∧ lambertFanout ρ < (3.81 : ℝ) := by
  intro q c_r c_w ρ
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hq := log_operating_q_bounds
  have hlogq_pos : 0 < Real.log q := by linarith [hq.1]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hρ_eq : ρ = (1700 / 31 : ℝ) * Real.log 2 / Real.log q := by
    dsimp only [ρ, c_r, c_w, q]
    unfold lambertRho
    rw [Real.logb]
    field_simp [hlog2_pos.ne', hlogq_pos.ne']
    ring
  have hρ_lo : (2.279 : ℝ) < ρ := by
    rw [hρ_eq, lt_div_iff₀ hlogq_pos]
    nlinarith
  have hρ_hi : ρ < (2.280 : ℝ) := by
    rw [hρ_eq, div_lt_iff₀ hlogq_pos]
    nlinarith
  have hρ_pos : 0 < ρ := by linarith
  have hT_gt1 : 1 < lambertFanout ρ := lambertFanout_gt_one hρ_pos
  have hstat : lambertFanout ρ * (Real.log (lambertFanout ρ) - 1) = ρ - 1 :=
    (lambertFanout_stationary_iff hρ_pos hT_gt1).mpr rfl
  have hln380_hi : Real.log (3.80 : ℝ) < 1.3351 := by
    have heq : (3.80 : ℝ) = (2 : ℝ) ^ 2 * (1 - (1 : ℝ) / 20) := by norm_num
    rw [heq, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have hb := (log_one_sub_bounds (x := (1 : ℝ) / 20) (by norm_num) (by norm_num)).2
    push_cast
    linarith
  have hln381_lo : 1.3375 < Real.log (3.81 : ℝ) := by
    have heq : (3.81 : ℝ) = (2 : ℝ) ^ 2 * (1 - (19 : ℝ) / 400) := by norm_num
    rw [heq, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have hb := (log_one_sub_bounds (x := (19 : ℝ) / 400) (by norm_num) (by norm_num)).1
    push_cast
    linarith
  have hg380 : (3.80 : ℝ) * (Real.log (3.80 : ℝ) - 1) <
      lambertFanout ρ * (Real.log (lambertFanout ρ) - 1) := by
    rw [hstat]; linarith
  have hg381 : lambertFanout ρ * (Real.log (lambertFanout ρ) - 1) <
      (3.81 : ℝ) * (Real.log (3.81 : ℝ) - 1) := by
    rw [hstat]; linarith
  have hT_lo : (3.80 : ℝ) < lambertFanout ρ := by
    by_contra hle
    have hmono := strictMonoOn_mul_log_sub_one.monotoneOn hT_gt1 (by norm_num : (1 : ℝ) < 3.80)
      (le_of_not_gt hle)
    linarith
  have hT_hi : lambertFanout ρ < (3.81 : ℝ) := by
    by_contra hge
    have hmono := strictMonoOn_mul_log_sub_one.monotoneOn (by norm_num : (1 : ℝ) < 3.81) hT_gt1
      (le_of_not_gt hge)
    linarith
  exact ⟨hρ_lo, hρ_hi, hT_lo, hT_hi⟩

/-- **Operating-point verification of `B_95̄ ≈ 29.24` and `T_gen ≈ 3.49`**: at `K = 96` (`M = 95`),
`m = 25 × 10⁶`, `ν = 0.7`, `c_r = 1.24 ns`, `c_w = 34 ns`,
`29.236 < B_95̄ < 29.238`, and the full smooth cost `𝒞_smooth(T)` admits a stationary point
`T_gen ∈ (3.49, 3.50)` satisfying both `eq:scalar` and the Mező–Baricz generalized Lambert
equation (Appendix E, `app:lambert`, lines 1371–1375). -/
theorem operatingPoint_genLambert_root_bounds :
    let M : ℝ := 95
    let m : ℝ := 25000000
    let ν : ℝ := 7 / 10
    let o : ℝ := 1 - ν
    let q : ℝ := ν * m
    let c_r : ℝ := 124 / 10 ^ 11
    let c_w : ℝ := 34 / 10 ^ 9
    let BM := avgLogSize q 95
    let A := Real.log M
    let γ := smoothGamma c_r q
    let H := smoothH A q
    let B := smoothB c_w q A
    let d := smoothD c_r o m BM
    (29.236 : ℝ) < BM ∧ BM < (29.238 : ℝ) ∧
      ∃ T_gen : ℝ, (3.49 : ℝ) < T_gen ∧ T_gen < (3.50 : ℝ) ∧
        deriv (smoothCost M γ H A B d) T_gen = 0 ∧
        scalarStationaryLHS γ H A d (Real.log T_gen) = B - γ * H := by
  intro M m ν o q c_r c_w BM A γ H B d
  have hq_eq : q = 17500000 := by dsimp only [q, ν, m]; norm_num
  have hBM : (29.236 : ℝ) < BM ∧ BM < (29.238 : ℝ) := by
    dsimp only [BM]; rw [hq_eq]; exact operatingPoint_BM_bounds
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3 := log_three_bounds
  have hA := log_95_bounds
  have hq := log_operating_q_bounds
  rw [← hq_eq] at hq
  have hx350 : (1.25275 : ℝ) < Real.log (3.50 : ℝ) ∧ Real.log (3.50 : ℝ) < (1.25277 : ℝ) := by
    have heq : (3.50 : ℝ) ^ 2 = (2 : ℝ) ^ 2 * 3 * (1 + (1 : ℝ) / 48) := by norm_num
    have hlog : 2 * Real.log (3.50 : ℝ) =
        2 * Real.log 2 + Real.log 3 + Real.log (1 + (1 : ℝ) / 48) := by
      have h := congrArg Real.log heq
      rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
      push_cast at h
      exact h
    have hb := log_one_add_bounds (x := (1 : ℝ) / 48) (by norm_num)
    constructor <;> linarith
  have hx349 : (1.24988 : ℝ) < Real.log (3.49 : ℝ) ∧ Real.log (3.49 : ℝ) < (1.249915 : ℝ) := by
    have heq : (3.49 : ℝ) = (3.50 : ℝ) * (1 - (1 : ℝ) / 350) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num)]
    have hb := log_one_sub_bounds (x := (1 : ℝ) / 350) (by norm_num) (by norm_num)
    constructor <;> linarith
  have hγ_lo : (0.0078266 : ℝ) < γ := by
    dsimp only [γ]; unfold smoothGamma; rw [hq_eq]
    dsimp only [c_r]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hγ_hi : γ < (0.0078267 : ℝ) := by
    dsimp only [γ]; unfold smoothGamma; rw [hq_eq]
    dsimp only [c_r]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hH_lo : (172.632 : ℝ) < H := by
    have hA1 : (4.55385 : ℝ) < A := hA.1
    have hq1 : (16.67768 : ℝ) < Real.log q := hq.1
    have hHeq : H = A * (A + 2 * Real.log q) := rfl
    rw [hHeq]; nlinarith
  have hH_hi : H < (172.637 : ℝ) := by
    have hA2 : A < (4.55389 : ℝ) := hA.2
    have hq2 : Real.log q < (16.67772 : ℝ) := hq.2
    have hHeq : H = A * (A + 2 * Real.log q) := rfl
    rw [hHeq]; nlinarith
  have hgH_lo : (1.3511 : ℝ) < γ * H := by nlinarith
  have hgH_hi : γ * H < (1.3512 : ℝ) := by nlinarith
  have hB_lo : (2.70954 : ℝ) < B := by
    have hA1 : (4.55385 : ℝ) < A := hA.1
    have hBeq : B = (34 / 10 ^ 9 : ℝ) * 17500000 * A := by
      dsimp only [B, c_w]; unfold smoothB; rw [hq_eq]
    rw [hBeq]; linarith
  have hB_hi : B < (2.70957 : ℝ) := by
    have hA2 : A < (4.55389 : ℝ) := hA.2
    have hBeq : B = (34 / 10 ^ 9 : ℝ) * 17500000 * A := by
      dsimp only [B, c_w]; unfold smoothB; rw [hq_eq]
    rw [hBeq]; linarith
  have hd_lo : (0.067973 : ℝ) < d := by
    have hdeq : d = (124 / 10 ^ 11 : ℝ) * (1 - 7 / 10) * 25000000 * BM / 4 := rfl
    rw [hdeq]; linarith [hBM.1]
  have hd_hi : d < (0.067979 : ℝ) := by
    have hdeq : d = (124 / 10 ^ 11 : ℝ) * (1 - 7 / 10) * 25000000 * BM / 4 := rfl
    rw [hdeq]; linarith [hBM.2]
  have hmlam_lo : (0.03233 : ℝ) < -(γ * A - d) := by
    have hA2 : A < (4.55389 : ℝ) := hA.2
    nlinarith
  have hmlam_hi : -(γ * A - d) < (0.03234 : ℝ) := by
    have hA1 : (4.55385 : ℝ) < A := hA.1
    nlinarith
  have hsigns := operatingPoint_scalar_signs hgH_lo hgH_hi hB_lo hB_hi hmlam_lo hmlam_hi
    hx349.1 hx349.2 hx350.1 hx350.2
  let f : ℝ → ℝ := fun T => scalarStationaryLHS γ H A d (Real.log T) - (B - γ * H)
  have hf349 : f (3.49 : ℝ) < 0 := by
    dsimp only [f]; unfold scalarStationaryLHS
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3.49)]
    exact hsigns.1
  have hf350 : 0 < f (3.50 : ℝ) := by
    dsimp only [f]; unfold scalarStationaryLHS
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3.50)]
    exact hsigns.2
  have hcont : ContinuousOn f (Set.Icc (3.49 : ℝ) 3.50) := by
    dsimp only [f]; unfold scalarStationaryLHS
    have hlogc : ContinuousOn Real.log (Set.Icc (3.49 : ℝ) 3.50) :=
      Real.continuousOn_log.mono fun t ht => (show (0 : ℝ) < t by linarith [ht.1]).ne'
    refine ((Real.continuous_exp.comp_continuousOn hlogc).mul
      (((continuousOn_const.mul (hlogc.pow 2)).neg.add (continuousOn_const.mul hlogc)).sub
        continuousOn_const)).sub continuousOn_const
  obtain ⟨T_gen, hTmem, hTzero⟩ :=
    intermediate_value_Icc (by norm_num : (3.49 : ℝ) ≤ 3.50) hcont ⟨hf349.le, hf350.le⟩
  have hT_gt : (3.49 : ℝ) < T_gen :=
    lt_of_le_of_ne hTmem.1 (fun heq => by rw [← heq] at hTzero; linarith)
  have hT_lt : T_gen < (3.50 : ℝ) :=
    lt_of_le_of_ne hTmem.2 (fun heq => by rw [heq] at hTzero; linarith)
  have hstat : scalarStationaryLHS γ H A d (Real.log T_gen) = B - γ * H :=
    sub_eq_zero.mp hTzero
  have hderiv : deriv (smoothCost M γ H A B d) T_gen = 0 :=
    (deriv_smoothCost_eq_zero_iff_scalar (by norm_num : (0 : ℝ) < M) (by linarith)).mpr hstat
  exact ⟨hBM.1, hBM.2, T_gen, hT_gt, hT_lt, hderiv, hstat⟩

end OperatingPointVerification

end Papers.arxiv_2608_28622

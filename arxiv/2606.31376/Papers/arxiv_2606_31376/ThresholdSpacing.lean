module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2606_31376.FirstMoment

import Papers.arxiv_2606_31376.TreeReduction

/-!
# Critical-Threshold Forward Spacing and Density-One Exact Integer Threshold Set

Formalization of the unresolved-window collapse, integer separation around `criticalThreshold`,
forward-difference asymptotics, and asymptotic-density-one exact rounded threshold
$\lceil r_0(n) \rceil$ for rainbow stackings of random edge-colourings of $K_n$, from *The sharp
threshold for rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang,
and Zhifei Yan (`rainbow_stacking.tex`, lines 200–205 and
959–964).

## Main declarations

- **Rounded integer threshold & window separation**: `roundedThreshold`, `le_roundedThreshold`,
  `roundedThreshold_lt_add_one`, `one_le_roundedThreshold`, `two_le_roundedThreshold`,
  `one_le_roundedThreshold_sub_one`, `roundedThreshold_sub_one_le_criticalThreshold_sub`,
  `criticalThreshold_add_le_roundedThreshold`, `roundedThreshold_separation`, `sqrtLogWindow`,
  `tendsto_sqrtLogWindow_atTop`, `sqrtLogWindow_div_sq_log`, `exactThresholdNatSet`,
  `mem_exactThresholdNatSet_iff`.
- **Forward-difference asymptotics & quantitative monotonicity**:
  `criticalThreshold_succ_sub_eq_entropyThreshold_succ_sub`, `entropyThreshold_succ_sub_eq`,
  `criticalThreshold_succ_sub_eq`, `tendsto_criticalThreshold_succ_sub_mul_log`,
  `tendsto_criticalThreshold_div_div_log`, `tendsto_criticalThreshold_atTop`,
  `eventually_strictMonoOn_criticalThreshold`.
- **Asymptotic density one & subcritical limit along the exact-threshold set**:
  `hasAsymptoticDensity_exactThresholdNatSet`, `setAsymptoticDensity_exactThresholdNatSet`,
  `infinite_exactThresholdNatSet`,
  `tendsto_rainbowStackingProb_sub_one_zero_on_exactThresholdNatSet`,
  `tendsto_not_hasRainbowStacking_sub_one_one_on_exactThresholdNatSet`.
- **Concrete threshold & non-vacuity witnesses**: `two_lt_criticalThreshold_two_three`,
  `criticalThreshold_two_three_lt_five_halves`, `roundedThreshold_two_three`,
  `one_le_roundedThreshold_two_three`, `exists_mem_exactThresholdNatSet`,
  `three_notMem_exactThresholdNatSet_two`.

## Source correspondence

- Section 1 (`\label{thm:main_stacking}` discussion, lines 200–205): exact integer threshold
  $\lceil r_0(n) \rceil$ whenever $r_0(n)$ is separated from $\mathbb{Z}$ by
  $\omega(n) / (\log n)^2$, and asymptotic-density-one (hence infinite) set of integers $n$ for
  which the threshold is $\lceil r_0(n) \rceil$ (`roundedThreshold`,
  `roundedThreshold_sub_one_le_criticalThreshold_sub`,
  `criticalThreshold_add_le_roundedThreshold`, `exactThresholdNatSet`,
  `hasAsymptoticDensity_exactThresholdNatSet`, `infinite_exactThresholdNatSet`).
- Section 6 (`\label{sec:conclusion}`, lines 959–964): exact rounded threshold
  $\lceil \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6} \rceil$ on a density-one set of
  integers $n$ (`roundedThreshold`, `hasAsymptoticDensity_exactThresholdNatSet`,
  `tendsto_rainbowStackingProb_sub_one_zero_on_exactThresholdNatSet`).

## Formalization Notes

None.
-/

public section

open Filter ProbabilityTheory Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Rounded Integer Threshold, Window Width, and Integer Separation -/

section ThresholdWindow

/-- Exact rounded integer threshold
$\lceil r_0(n) \rceil = \lceil \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6} \rceil$
for rainbow stackings of $m$ uniform random edge-colourings of $K_n$. -/
noncomputable def roundedThreshold (m n : ℕ) : ℕ := ⌈criticalThreshold m n⌉₊

theorem roundedThreshold_def (m n : ℕ) :
    roundedThreshold m n = ⌈criticalThreshold m n⌉₊ := by rfl

/-- `criticalThreshold m n` never exceeds `(roundedThreshold m n : ℝ)`. -/
theorem le_roundedThreshold (m n : ℕ) :
    criticalThreshold m n ≤ (roundedThreshold m n : ℝ) :=
  Nat.le_ceil _

/-- Whenever `0 ≤ criticalThreshold m n`, `roundedThreshold m n` is strictly less than
`criticalThreshold m n + 1`. -/
theorem roundedThreshold_lt_add_one {m n : ℕ} (h : 0 ≤ criticalThreshold m n) :
    (roundedThreshold m n : ℝ) < criticalThreshold m n + 1 :=
  Nat.ceil_lt_add_one h

/-- Whenever `1 ≤ criticalThreshold m n`, the rounded threshold is at least `1`. -/
theorem one_le_roundedThreshold {m n : ℕ} (h : 1 ≤ criticalThreshold m n) :
    1 ≤ roundedThreshold m n := by
  have hpos : (0 : ℝ) < (roundedThreshold m n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (h.trans (le_roundedThreshold m n))
  have hnat : 0 < roundedThreshold m n := Nat.cast_pos.mp hpos
  omega

/-- Whenever `2 ≤ criticalThreshold m n`, the rounded threshold is at least `2`. -/
theorem two_le_roundedThreshold {m n : ℕ} (h : 2 ≤ criticalThreshold m n) :
    2 ≤ roundedThreshold m n := by
  have hlt : (1 : ℝ) < (roundedThreshold m n : ℝ) :=
    lt_of_lt_of_le one_lt_two (h.trans (le_roundedThreshold m n))
  have hnat : 1 < roundedThreshold m n := by exact_mod_cast hlt
  omega

/-- Whenever `2 ≤ criticalThreshold m n`, `roundedThreshold m n - 1` is at least `1` (hence a
positive palette size). -/
theorem one_le_roundedThreshold_sub_one {m n : ℕ} (h : 2 ≤ criticalThreshold m n) :
    1 ≤ roundedThreshold m n - 1 := by
  have h2 := two_le_roundedThreshold h
  omega

/-- Subcritical separation bound: if `1 ≤ criticalThreshold m n` and `criticalThreshold m n` lies
at distance at least `δ` from every integer, then
`((roundedThreshold m n - 1 : ℕ) : ℝ) ≤ criticalThreshold m n - δ`. -/
theorem roundedThreshold_sub_one_le_criticalThreshold_sub {m n : ℕ} {δ : ℝ}
    (h1 : 1 ≤ criticalThreshold m n)
    (hsep : ∀ k : ℤ, δ ≤ |criticalThreshold m n - (k : ℝ)|) :
    ((roundedThreshold m n - 1 : ℕ) : ℝ) ≤ criticalThreshold m n - δ := by
  have hR1 : 1 ≤ roundedThreshold m n := one_le_roundedThreshold h1
  have hlt : (roundedThreshold m n : ℝ) < criticalThreshold m n + 1 :=
    roundedThreshold_lt_add_one (by linarith)
  have hcast : (((roundedThreshold m n - 1 : ℕ) : ℤ) : ℝ) =
      ((roundedThreshold m n - 1 : ℕ) : ℝ) := Int.cast_natCast _
  have hsub : ((roundedThreshold m n - 1 : ℕ) : ℝ) = (roundedThreshold m n : ℝ) - 1 := by
    rw [Nat.cast_sub hR1, Nat.cast_one]
  have hk := hsep ((roundedThreshold m n - 1 : ℕ) : ℤ)
  rw [hcast, abs_of_pos (by linarith)] at hk
  linarith

/-- Supercritical separation bound: if `criticalThreshold m n` lies at distance at least `δ` from
every integer, then `criticalThreshold m n + δ ≤ (roundedThreshold m n : ℝ)`. -/
theorem criticalThreshold_add_le_roundedThreshold {m n : ℕ} {δ : ℝ}
    (hsep : ∀ k : ℤ, δ ≤ |criticalThreshold m n - (k : ℝ)|) :
    criticalThreshold m n + δ ≤ (roundedThreshold m n : ℝ) := by
  have hle : criticalThreshold m n ≤ (roundedThreshold m n : ℝ) := le_roundedThreshold m n
  have hcast : ((roundedThreshold m n : ℤ) : ℝ) = (roundedThreshold m n : ℝ) :=
    Int.cast_natCast _
  have hk := hsep (roundedThreshold m n : ℤ)
  rw [hcast, abs_of_nonpos (by linarith)] at hk
  linarith

/-- Combined integer separation around `criticalThreshold m n`: whenever
`1 ≤ criticalThreshold m n` and `criticalThreshold m n` is at distance at least `δ` from
$\mathbb{Z}$, `roundedThreshold m n - 1` lies at or below `criticalThreshold m n - δ` while
`roundedThreshold m n` lies at or above `criticalThreshold m n + δ`. -/
theorem roundedThreshold_separation {m n : ℕ} {δ : ℝ}
    (h1 : 1 ≤ criticalThreshold m n)
    (hsep : ∀ k : ℤ, δ ≤ |criticalThreshold m n - (k : ℝ)|) :
    1 ≤ roundedThreshold m n ∧
      ((roundedThreshold m n - 1 : ℕ) : ℝ) ≤ criticalThreshold m n - δ ∧
      criticalThreshold m n + δ ≤ (roundedThreshold m n : ℝ) :=
  ⟨one_le_roundedThreshold h1,
    roundedThreshold_sub_one_le_criticalThreshold_sub h1 hsep,
    criticalThreshold_add_le_roundedThreshold hsep⟩

/-- Canonical slowly growing window function $\omega(n) = \sqrt{\log n}$ used to define the
density-one exact-threshold set. -/
noncomputable def sqrtLogWindow (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ))

theorem sqrtLogWindow_def (n : ℕ) :
    sqrtLogWindow n = Real.sqrt (Real.log (n : ℝ)) := by rfl

/-- `sqrtLogWindow n` is nonnegative for every `n : ℕ`. -/
theorem sqrtLogWindow_nonneg (n : ℕ) : 0 ≤ sqrtLogWindow n :=
  Real.sqrt_nonneg _

/-- For `2 ≤ n`, `sqrtLogWindow n` is strictly positive. -/
theorem sqrtLogWindow_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sqrtLogWindow n := by
  rw [sqrtLogWindow_def]
  exact Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))

/-- `sqrtLogWindow n = √(log n)` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_sqrtLogWindow_atTop : Tendsto sqrtLogWindow atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max 0 B
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (M ^ 2)] with n hn
  rw [sqrtLogWindow_def]
  exact (le_max_right 0 B).trans (Real.le_sqrt_of_sq_le hn)

/-- For `2 ≤ n`, $\frac{\sqrt{\log n}}{(\log n)^2} = \frac{1}{(\log n) \sqrt{\log n}}$. -/
theorem sqrtLogWindow_div_sq_log {n : ℕ} (hn : 2 ≤ n) :
    sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 =
      1 / (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
    Real.mul_self_sqrt hlog_pos.le
  rw [sqrtLogWindow_def, div_eq_div_iff (pow_ne_zero 2 hlog_pos.ne')
    (mul_ne_zero hlog_pos.ne' hsqrt_pos.ne')]
  calc
    Real.sqrt (Real.log (n : ℝ)) * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
      = Real.log (n : ℝ) *
          (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
    _ = Real.log (n : ℝ) * Real.log (n : ℝ) := by rw [hsq]
    _ = 1 * (Real.log (n : ℝ)) ^ 2 := by ring

/-- Density-one set of vertex counts `n : ℕ` at which `2 ≤ criticalThreshold m n` and
`criticalThreshold m n` is separated from every integer by at least
$\frac{\sqrt{\log n}}{(\log n)^2}$. -/
noncomputable def exactThresholdNatSet (m : ℕ) : Set ℕ :=
  {n : ℕ |
    2 ≤ criticalThreshold m n ∧
      ∀ k : ℤ, sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ |criticalThreshold m n - (k : ℝ)|}

theorem exactThresholdNatSet_def (m : ℕ) :
    exactThresholdNatSet m =
      {n : ℕ |
        2 ≤ criticalThreshold m n ∧
          ∀ k : ℤ,
            sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ |criticalThreshold m n - (k : ℝ)|} := by
  rfl

@[simp, grind =]
theorem mem_exactThresholdNatSet_iff {m n : ℕ} :
    n ∈ exactThresholdNatSet m ↔
      2 ≤ criticalThreshold m n ∧
        ∀ k : ℤ,
          sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ |criticalThreshold m n - (k : ℝ)| :=
  Iff.rfl

/-- Every `n ∈ exactThresholdNatSet m` satisfies `2 ≤ criticalThreshold m n`. -/
theorem two_le_criticalThreshold_of_mem_exactThresholdNatSet {m n : ℕ}
    (hn : n ∈ exactThresholdNatSet m) : 2 ≤ criticalThreshold m n :=
  hn.1

/-- Every `n ∈ exactThresholdNatSet m` satisfies `1 ≤ roundedThreshold m n`. -/
theorem one_le_roundedThreshold_of_mem_exactThresholdNatSet {m n : ℕ}
    (hn : n ∈ exactThresholdNatSet m) : 1 ≤ roundedThreshold m n :=
  one_le_roundedThreshold (by linarith [hn.1])

/-- Every `n ∈ exactThresholdNatSet m` satisfies `1 ≤ roundedThreshold m n - 1`. -/
theorem one_le_roundedThreshold_sub_one_of_mem_exactThresholdNatSet {m n : ℕ}
    (hn : n ∈ exactThresholdNatSet m) : 1 ≤ roundedThreshold m n - 1 :=
  one_le_roundedThreshold_sub_one hn.1

/-- For `n ∈ exactThresholdNatSet m`, `roundedThreshold m n - 1` lies in the subcritical regime
`≤ criticalThreshold m n - sqrtLogWindow n / (log n) ^ 2`. -/
theorem roundedThreshold_sub_one_le_of_mem_exactThresholdNatSet {m n : ℕ}
    (hn : n ∈ exactThresholdNatSet m) :
    ((roundedThreshold m n - 1 : ℕ) : ℝ) ≤
      criticalThreshold m n - sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 :=
  roundedThreshold_sub_one_le_criticalThreshold_sub (by linarith [hn.1]) hn.2

/-- For `n ∈ exactThresholdNatSet m`, `roundedThreshold m n` lies in the supercritical regime
`≥ criticalThreshold m n + sqrtLogWindow n / (log n) ^ 2`. -/
theorem le_roundedThreshold_of_mem_exactThresholdNatSet {m n : ℕ}
    (hn : n ∈ exactThresholdNatSet m) :
    criticalThreshold m n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤
      (roundedThreshold m n : ℝ) :=
  criticalThreshold_add_le_roundedThreshold hn.2

end ThresholdWindow

/-! ### 2. Forward-Difference Asymptotics and Quantitative Monotonicity of `criticalThreshold` -/

section ForwardDifference

private lemma edgeCount_cast_eq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (edgeCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [edgeCount_def]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

private lemma logFact_succ (n : ℕ) :
    logFact (n + 1) = logFact n + Real.log ((n + 1 : ℕ) : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [logFact_def, logFact_def, Nat.factorial_succ, Nat.cast_mul, Real.log_mul h1 h2, add_comm]

/-- Forward differences of `criticalThreshold` and `entropyThreshold` agree identically since
`thresholdConst m` is independent of `n`. -/
theorem criticalThreshold_succ_sub_eq_entropyThreshold_succ_sub (m n : ℕ) :
    criticalThreshold m (n + 1) - criticalThreshold m n =
      entropyThreshold m (n + 1) - entropyThreshold m n := by
  rw [criticalThreshold_def, criticalThreshold_def]
  ring

/-- Exact algebraic formula for the forward difference `entropyThreshold m (n + 1) -
entropyThreshold m n` when `2 ≤ n`. -/
theorem entropyThreshold_succ_sub_eq {m n : ℕ} (hn : 2 ≤ n) :
    entropyThreshold m (n + 1) - entropyThreshold m n =
      (m : ℝ) * (n : ℝ) *
        (2 * logFact n - ((n : ℝ) - 1) * Real.log ((n + 1 : ℕ) : ℝ)) /
        (4 * logFact n * logFact (n + 1)) := by
  have hLn : logFact n ≠ 0 := (logFact_pos hn).ne'
  have hLn1 : logFact (n + 1) ≠ 0 := (logFact_pos (by omega)).ne'
  have hsucc : logFact (n + 1) = logFact n + Real.log ((n + 1 : ℕ) : ℝ) := logFact_succ n
  have hden : 4 * logFact n * logFact (n + 1) ≠ 0 := by positivity
  rw [entropyThreshold_def, entropyThreshold_def,
    edgeCount_cast_eq_of_one_le (by omega : 1 ≤ n + 1),
    edgeCount_cast_eq_of_one_le (by omega : 1 ≤ n), eq_div_iff hden]
  have hlhs :
      ((m : ℝ) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) / (2 * logFact (n + 1)) -
          (m : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) / (2 * logFact n)) *
        (4 * logFact n * logFact (n + 1)) =
      (m : ℝ) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) * logFact n -
        (m : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * logFact (n + 1) := by
    field_simp
    ring
  rw [hlhs, hsucc]
  push_cast
  ring

/-- Exact algebraic formula for the forward difference
`criticalThreshold m (n + 1) - criticalThreshold m n` when `2 ≤ n`. -/
theorem criticalThreshold_succ_sub_eq {m n : ℕ} (hn : 2 ≤ n) :
    criticalThreshold m (n + 1) - criticalThreshold m n =
      (m : ℝ) * (n : ℝ) *
        (2 * logFact n - ((n : ℝ) - 1) * Real.log ((n + 1 : ℕ) : ℝ)) /
        (4 * logFact n * logFact (n + 1)) := by
  rw [criticalThreshold_succ_sub_eq_entropyThreshold_succ_sub, entropyThreshold_succ_sub_eq hn]

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_succ_div_log :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ ↦ (1 : ℝ) + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    exact (one_le_div hlog_pos).mpr hle
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      push_cast
      linarith
    have hle : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
      calc
        Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) h2n
        _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul two_ne_zero hn_pos.ne'
    calc
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)
        ≤ (Real.log 2 + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hle hlog_pos.le
      _ = 1 + Real.log 2 / Real.log (n : ℝ) := by
        rw [add_div, div_self hlog_pos.ne', add_comm]

/-- Forward-difference asymptotic
$\big(r_0(n + 1) - r_0(n)\big) \log n \to \frac{m}{4}$ as $n \to \infty$. -/
theorem tendsto_criticalThreshold_succ_sub_mul_log (m : ℕ) :
    Tendsto
      (fun n ↦ (criticalThreshold m (n + 1) - criticalThreshold m n) * Real.log (n : ℝ))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_div, div_self hn0]
  have hadd1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hn0]
  have hL_succ :
      Tendsto
        (fun n : ℕ ↦
          logFact (n + 1) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 1) :=
    tendsto_logFact_div_mul_log.comp (tendsto_add_atTop_nat 1)
  have hnum :
      Tendsto
        (fun n : ℕ ↦
          (m : ℝ) *
            (2 * (logFact n / ((n : ℝ) * Real.log (n : ℝ))) -
              (((n : ℝ) - 1) / (n : ℝ)) *
                (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))))
        atTop (𝓝 (m : ℝ)) := by
    have h := (tendsto_const_nhds (x := (m : ℝ))).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_logFact_div_mul_log).sub
        (hsub1.mul tendsto_log_succ_div_log))
    have heq : (m : ℝ) * (2 * 1 - 1 * 1) = (m : ℝ) := by ring
    rwa [heq] at h
  have hden :
      Tendsto
        (fun n : ℕ ↦
          4 * (logFact n / ((n : ℝ) * Real.log (n : ℝ))) *
            (logFact (n + 1) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) *
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
            (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 4) := by
    have h :=
      ((((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_logFact_div_mul_log).mul hL_succ).mul
        hadd1).mul tendsto_log_succ_div_log
    simpa using h
  have hquot := hnum.div hden (by norm_num : (4 : ℝ) ≠ 0)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  dsimp only [Pi.div_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlog10 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  have hLn0 : logFact n ≠ 0 := (logFact_pos (by omega)).ne'
  have hLn10 : logFact (n + 1) ≠ 0 := (logFact_pos (by omega)).ne'
  rw [criticalThreshold_succ_sub_eq (by omega)]
  field_simp

private lemma tendsto_natCast_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  filter_upwards [h0.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos)),
      eventually_ge_atTop 3] with n hlt hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : M * Real.log (n : ℝ) < (n : ℝ) := by
    have := (div_lt_div_iff₀ hn_pos hM_pos).mp hlt
    linarith
  exact (le_max_left B 1).trans ((le_div_iff₀ hlog_pos).mpr hmul.le)

/-- First-order scaling $r_0(n) / (n / \log n) \to m / 4$ of `criticalThreshold m n`. -/
theorem tendsto_criticalThreshold_div_div_log (m : ℕ) :
    Tendsto (fun n : ℕ ↦ criticalThreshold m n / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have herr : Tendsto (fun n : ℕ ↦ thresholdConst m / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_div_log_atTop
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ)) +
            thresholdConst m / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 ((m : ℝ) / 4)) := by
    simpa using (tendsto_entropyThreshold_div_div_log m).add herr
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  rw [criticalThreshold_def, add_div]

/-- For `1 ≤ m`, `criticalThreshold m n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_criticalThreshold_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (criticalThreshold m) atTop atTop := by
  have hm_pos : 0 < (m : ℝ) / 8 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hlt : (m : ℝ) / 8 < (m : ℝ) / 4 := by linarith
  refine tendsto_atTop_mono' atTop ?_
    (Filter.Tendsto.const_mul_atTop hm_pos tendsto_natCast_div_log_atTop)
  filter_upwards [(tendsto_criticalThreshold_div_div_log m).eventually (lt_mem_nhds hlt),
      eventually_ge_atTop 3] with n hquo hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (le_div_iff₀ (div_pos hn_pos hlog_pos)).mp hquo.le

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (∑ i ∈ Finset.Ico n₁ n₂, (f (i + 1) - f i)) = f n₂ - f n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

/-- **Quantitative eventual strict monotonicity of `criticalThreshold`**: for `1 ≤ m`, there
exists `N₀` such that `criticalThreshold m` is strictly increasing on `[N₀, ∞)` and satisfies
`((n₂ - n₁ : ℕ) : ℝ) * (m / (8 * log n₂)) ≤ criticalThreshold m n₂ - criticalThreshold m n₁`
whenever `N₀ ≤ n₁ < n₂`. -/
theorem eventually_strictMonoOn_criticalThreshold {m : ℕ} (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, StrictMonoOn (criticalThreshold m) (Set.Ici N₀) ∧
      ∀ ⦃n₁ n₂ : ℕ⦄, N₀ ≤ n₁ → n₁ < n₂ →
        ((n₂ - n₁ : ℕ) : ℝ) * ((m : ℝ) / (8 * Real.log (n₂ : ℝ))) ≤
          criticalThreshold m n₂ - criticalThreshold m n₁ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) / 8 < (m : ℝ) / 4 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_criticalThreshold_succ_sub_mul_log m).eventually (lt_mem_nhds hlt)).and
      (eventually_ge_atTop 3))
  have hgap :
      ∀ ⦃n₁ n₂ : ℕ⦄, N₀ ≤ n₁ → n₁ < n₂ →
        ((n₂ - n₁ : ℕ) : ℝ) * ((m : ℝ) / (8 * Real.log (n₂ : ℝ))) ≤
          criticalThreshold m n₂ - criticalThreshold m n₁ := by
    intro n₁ n₂ hn₁ hn₁₂
    have hn₂_ge3 : 3 ≤ n₂ := by
      have := (hN₀ n₁ hn₁).2
      omega
    have hlog_n₂ : 0 < Real.log (n₂ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n₂))
    rw [← sum_Ico_succ_sub (criticalThreshold m) hn₁₂.le]
    calc
      ((n₂ - n₁ : ℕ) : ℝ) * ((m : ℝ) / (8 * Real.log (n₂ : ℝ)))
        = ∑ _i ∈ Finset.Ico n₁ n₂, ((m : ℝ) / (8 * Real.log (n₂ : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico n₁ n₂, (criticalThreshold m (i + 1) - criticalThreshold m i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          obtain ⟨hstep, hi3⟩ := hN₀ i (hn₁.trans hi.1)
          have hlog_i : 0 < Real.log (i : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < i))
          have hlog_le : Real.log (i : ℝ) ≤ Real.log (n₂ : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hi.2.le)
          have hstep' : (m : ℝ) / (8 * Real.log (i : ℝ)) ≤
              criticalThreshold m (i + 1) - criticalThreshold m i := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact (div_le_div_of_nonneg_left hm_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hlog_le (by norm_num))).trans hstep'
  refine ⟨N₀, fun n₁ hn₁ n₂ _ hn₁₂ ↦ ?_, hgap⟩
  have hn₂_ge3 : 3 ≤ n₂ := by
    have := (hN₀ n₁ hn₁).2
    omega
  have hlog_n₂ : 0 < Real.log (n₂ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n₂))
  have hdiff_pos : (0 : ℝ) < ((n₂ - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < ((n₂ - n₁ : ℕ) : ℝ) * ((m : ℝ) / (8 * Real.log (n₂ : ℝ))) := by positivity
  linarith [hgap hn₁ hn₁₂]

end ForwardDifference

/-! ### 3. Asymptotic Density One of `exactThresholdNatSet` and Subcritical Corollary -/

section AsymptoticDensityOne

private lemma tendsto_movedCutoffY_atTop : Tendsto movedCutoffY atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  filter_upwards [tendsto_natCast_div_log_atTop.eventually_ge_atTop (K : ℝ)] with N hN
  rw [movedCutoffY_def]
  exact Nat.le_floor hN

private lemma eventually_half_log_le_log_movedCutoffY :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / 2 ≤ Real.log (movedCutoffY N : ℝ) := by
  have hsq_log : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  filter_upwards [eventually_ge_atTop 3,
      tendsto_natCast_div_log_atTop.eventually_ge_atTop 2,
      tendsto_movedCutoffY_atTop.eventually_ge_atTop 1,
      hsq_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN3 hdiv2 hM1 hsq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < movedCutoffY N := Nat.cast_pos.mpr hM1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hfloor : (N : ℝ) / Real.log (N : ℝ) - 1 < (movedCutoffY N : ℝ) := by
    rw [movedCutoffY_def]
    exact Nat.sub_one_lt_floor _
  have hhalf : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (movedCutoffY N : ℝ) := by
    have : (N : ℝ) / (2 * Real.log (N : ℝ)) = ((N : ℝ) / Real.log (N : ℝ)) / 2 := by ring
    linarith
  have h4log : 4 * (Real.log (N : ℝ)) ^ 2 < (N : ℝ) := by
    rw [div_lt_iff₀ hN_pos] at hsq
    linarith
  have hN_le_sq : (N : ℝ) ≤ (movedCutoffY N : ℝ) ^ 2 := by
    have h1 : ((N : ℝ) / (2 * Real.log (N : ℝ))) ^ 2 ≤ (movedCutoffY N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have h2 : (N : ℝ) ≤ ((N : ℝ) / (2 * Real.log (N : ℝ))) ^ 2 := by
      have hrew : ((N : ℝ) / (2 * Real.log (N : ℝ))) ^ 2 =
          (N : ℝ) ^ 2 / (4 * (Real.log (N : ℝ)) ^ 2) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]
      nlinarith
    exact h2.trans h1
  have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.log (movedCutoffY N : ℝ) := by
    calc
      Real.log (N : ℝ) ≤ Real.log ((movedCutoffY N : ℝ) ^ 2) :=
        Real.log_le_log hN_pos hN_le_sq
      _ = 2 * Real.log (movedCutoffY N : ℝ) := by rw [Real.log_pow]; norm_num
  linarith

private lemma nearest_int_floor_eq {x : ℝ} {k : ℤ} (h : |x - (k : ℝ)| < 1 / 2) :
    ⌊x + 1 / 2⌋ = k := by
  rw [abs_lt] at h
  rw [Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Asymptotic density one of `exactThresholdNatSet`**: for every fixed `m ≥ 2`, the set of
vertex counts `n : ℕ` for which `2 ≤ criticalThreshold m n` and `criticalThreshold m n` lies at
distance at least $\frac{\sqrt{\log n}}{(\log n)^2}$ from $\mathbb{Z}$ has asymptotic natural
density `1`. -/
theorem hasAsymptoticDensity_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.HasAsymptoticDensity (exactThresholdNatSet m) 1 := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hcompl : ProbabilityTheory.HasAsymptoticDensity (exactThresholdNatSet m)ᶜ 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    obtain ⟨N₀, hmono, hgap⟩ := eventually_strictMonoOn_criticalThreshold hm1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_criticalThreshold_atTop hm1).eventually_ge_atTop 2)
    have hrat_lim :
        Tendsto (fun N : ℕ ↦ criticalThreshold m N / ((N : ℝ) / Real.log (N : ℝ)))
          atTop (𝓝 ((m : ℝ) / 4)) :=
      tendsto_criticalThreshold_div_div_log m
    have hm_lt : (m : ℝ) / 4 < (m : ℝ) := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      linarith
    have hupper_lim :
        Tendsto
          (fun N : ℕ ↦ (1 + (m : ℝ)) / Real.log (N : ℝ) + (2 : ℝ) / (N : ℝ))
          atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall (ProbabilityTheory.natInitialDensity_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 3,
        tendsto_log_natCast_atTop.eventually_ge_atTop 8,
        tendsto_sqrtLogWindow_atTop.eventually_ge_atTop 64,
        tendsto_movedCutoffY_atTop.eventually_ge_atTop (max 3 (max N₀ N₁)),
        eventually_half_log_le_log_movedCutoffY,
        hrat_lim.eventually (gt_mem_nhds hm_lt)] with N hN3 hlog8 hsqrt64 hMN hhalf_log hratN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hsqrtN_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := by
      rw [sqrtLogWindow_def] at hsqrt64
      linarith
    let badUpper : Finset ℕ :=
      (Finset.Ico (movedCutoffY N) N).filter (· ∉ exactThresholdNatSet m)
    let z : ℕ → ℤ := fun n ↦ ⌊criticalThreshold m n + 1 / 2⌋
    have hbad_dist :
        ∀ n ∈ badUpper,
          |criticalThreshold m n - (z n : ℝ)| <
            4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hMn_le, hn_ltN⟩, hnotMem⟩
      have hn_ge3 : 3 ≤ n := (le_max_left 3 _).trans (hMN.trans hMn_le)
      have hn_geN1 : N₁ ≤ n :=
        ((le_max_right N₀ N₁).trans (le_max_right 3 _)).trans (hMN.trans hMn_le)
      have hcrit2 : 2 ≤ criticalThreshold m n := hN₁ n hn_geN1
      rw [mem_exactThresholdNatSet_iff] at hnotMem
      push Not at hnotMem
      obtain ⟨k, hk⟩ := hnotMem hcrit2
      rw [sqrtLogWindow_div_sq_log (by omega : 2 ≤ n)] at hk
      have hlog_n_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) :=
        hhalf_log.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hMn_le))
      have hsqrt_n_ge : Real.sqrt (Real.log (N : ℝ)) / 2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) :=
          Real.sq_sqrt hlogN_pos.le
        calc
          (Real.sqrt (Real.log (N : ℝ)) / 2) ^ 2 = Real.log (N : ℝ) / 4 := by
            rw [div_pow, hsq]; norm_num
          _ ≤ Real.log (N : ℝ) / 2 := by linarith
          _ ≤ Real.log (n : ℝ) := hlog_n_ge
      have hprod_ge :
          Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / 4 ≤
            Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        calc
          Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / 4
            = (Real.log (N : ℝ) / 2) * (Real.sqrt (Real.log (N : ℝ)) / 2) := by ring
          _ ≤ Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
              mul_le_mul hlog_n_ge hsqrt_n_ge (by positivity) (by linarith)
      have hbound4 :
          1 / (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤
            4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
        have hpos_prod : 0 < Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / 4 := by positivity
        have hinv := one_div_le_one_div_of_le hpos_prod hprod_ge
        have hrew : 1 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / 4) =
            4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by field_simp
        rwa [hrew] at hinv
      have hk4 : |criticalThreshold m n - (k : ℝ)| <
          4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := hk.trans_le hbound4
      have h4_lt_half : 4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [sqrtLogWindow_def] at hsqrt64
        nlinarith
      have hzk : z n = k := nearest_int_floor_eq (hk4.trans_le h4_lt_half)
      simpa [hzk] using hk4
    have hinj : Set.InjOn z (badUpper : Set ℕ) := by
      have hlt_ne : ∀ {a b : ℕ}, a ∈ badUpper → b ∈ badUpper → a < b → z a ≠ z b := by
        intro a b ha hb hab heq
        have ha_mem := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1)
        have hb_mem := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1)
        have haN0 : N₀ ≤ a :=
          ((le_max_left N₀ N₁).trans (le_max_right 3 _)).trans (hMN.trans ha_mem.1)
        have hb3 : 3 ≤ b := (le_max_left 3 _).trans (hMN.trans hb_mem.1)
        have hlog_b_pos : 0 < Real.log (b : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < b))
        have hlog_b_le : Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hb_mem.2.le)
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have h1_le_diff : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hlow : (m : ℝ) / (8 * Real.log (N : ℝ)) ≤
            criticalThreshold m b - criticalThreshold m a := by
          calc
            (m : ℝ) / (8 * Real.log (N : ℝ))
              ≤ (m : ℝ) / (8 * Real.log (b : ℝ)) :=
                div_le_div_of_nonneg_left hm_pos.le (by positivity)
                  (mul_le_mul_of_nonneg_left hlog_b_le (by norm_num))
            _ ≤ ((b - a : ℕ) : ℝ) * ((m : ℝ) / (8 * Real.log (b : ℝ))) := by
                simpa using mul_le_mul_of_nonneg_right h1_le_diff (by positivity)
            _ ≤ criticalThreshold m b - criticalThreshold m a := hgap haN0 hab
        have hda := hbad_dist a ha
        have hdb := hbad_dist b hb
        have htri :
            criticalThreshold m b - criticalThreshold m a ≤
              |criticalThreshold m b - (z b : ℝ)| + |criticalThreshold m a - (z a : ℝ)| := by
          have hsub_eq :
              criticalThreshold m b - criticalThreshold m a =
                (criticalThreshold m b - (z b : ℝ)) - (criticalThreshold m a - (z a : ℝ)) := by
            rw [heq]; ring
          rw [hsub_eq]
          exact (le_abs_self _).trans (abs_sub _ _)
        have hup : criticalThreshold m b - criticalThreshold m a <
            8 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
          calc
            criticalThreshold m b - criticalThreshold m a
              ≤ |criticalThreshold m b - (z b : ℝ)| + |criticalThreshold m a - (z a : ℝ)| := htri
            _ < 4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) +
                  4 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := add_lt_add hdb hda
            _ = 8 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by ring
        have hcomb : (m : ℝ) / (8 * Real.log (N : ℝ)) <
            8 / (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := hlow.trans_lt hup
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hcomb
        have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
        rw [sqrtLogWindow_def] at hsqrt64
        have h64L :
            64 * Real.log (N : ℝ) ≤ Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) := by
          nlinarith
        have hmLS :
            Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
              (m : ℝ) * (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) :=
          le_mul_of_one_le_left (by positivity) hm_ge1
        linarith
      intro a ha b hb heq
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact False.elim (hlt_ne ha hb hab heq)
      · rfl
      · exact False.elim (hlt_ne hb ha hba heq.symm)
    let Z : ℤ := ⌊criticalThreshold m N + 1 / 2⌋
    have hNN1 : N₁ ≤ N := by
      have hMN_le : movedCutoffY N ≤ N := by
        rw [movedCutoffY_def]
        exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg N) (by linarith))
      exact ((le_max_right N₀ N₁).trans (le_max_right 3 _)).trans (hMN.trans hMN_le)
    have hZ_nonneg : 0 ≤ Z :=
      Int.floor_nonneg.mpr (by linarith [hN₁ N hNN1])
    have hmaps : Set.MapsTo z (badUpper : Set ℕ) (Finset.Icc (0 : ℤ) Z : Set ℤ) := by
      intro n hn
      have hn_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnN0 : N₀ ≤ n :=
        ((le_max_left N₀ N₁).trans (le_max_right 3 _)).trans (hMN.trans hn_mem.1)
      have hnN1 : N₁ ≤ n :=
        ((le_max_right N₀ N₁).trans (le_max_right 3 _)).trans (hMN.trans hn_mem.1)
      have hNN0 : N₀ ≤ N := hnN0.trans hn_mem.2.le
      have hzn0 : 0 ≤ z n := Int.floor_nonneg.mpr (by linarith [hN₁ n hnN1])
      have hznZ : z n ≤ Z :=
        Int.floor_mono (by linarith [hmono hnN0 hNN0 hn_mem.2])
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hzn0, hznZ⟩)
    have hcard_bad : badUpper.card ≤ (Finset.Icc (0 : ℤ) Z).card :=
      Finset.card_le_card_of_injOn z hmaps hinj
    have hIcc_card : ((Finset.Icc (0 : ℤ) Z).card : ℝ) ≤ criticalThreshold m N + 2 := by
      rw [Int.card_Icc, sub_zero]
      have htoNat : (((Z + 1).toNat : ℕ) : ℝ) = ((Z + 1 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [htoNat, Int.cast_add, Int.cast_one]
      have hZ_le : (Z : ℝ) ≤ criticalThreshold m N + 1 / 2 := Int.floor_le _
      linarith
    have hsub_union :
        (Finset.range N).filter (· ∈ (exactThresholdNatSet m)ᶜ) ⊆
          Finset.range (movedCutoffY N) ∪ badUpper := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_union, Finset.mem_range]
      rcases lt_or_ge n (movedCutoffY N) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hn.1⟩, hn.2⟩)
    have hcount_le :
        (ProbabilityTheory.natInitialCount (exactThresholdNatSet m)ᶜ N : ℝ) ≤
          (movedCutoffY N : ℝ) + criticalThreshold m N + 2 := by
      rw [ProbabilityTheory.natInitialCount_eq_card_filter]
      have hnat_le :
          ((Finset.range N).filter (· ∈ (exactThresholdNatSet m)ᶜ)).card ≤
            movedCutoffY N + (Finset.Icc (0 : ℤ) Z).card := by
        calc
          ((Finset.range N).filter (· ∈ (exactThresholdNatSet m)ᶜ)).card
            ≤ (Finset.range (movedCutoffY N) ∪ badUpper).card :=
              Finset.card_le_card hsub_union
          _ ≤ (Finset.range (movedCutoffY N)).card + badUpper.card :=
              Finset.card_union_le _ _
          _ ≤ movedCutoffY N + (Finset.Icc (0 : ℤ) Z).card := by
              rw [Finset.card_range]
              exact Nat.add_le_add_left hcard_bad _
      have hcast_le :
          (((Finset.range N).filter (· ∈ (exactThresholdNatSet m)ᶜ)).card : ℝ) ≤
            (movedCutoffY N : ℝ) + ((Finset.Icc (0 : ℤ) Z).card : ℝ) := by
        exact_mod_cast hnat_le
      linarith
    have hcrit_le : criticalThreshold m N ≤ (m : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) :=
      ((div_lt_iff₀ (div_pos hN_pos hlogN_pos)).mp hratN).le
    have hM_le : (movedCutoffY N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) :=
      movedCutoffY_le_div_log (by omega)
    rw [ProbabilityTheory.natInitialDensity_def]
    calc
      (ProbabilityTheory.natInitialCount (exactThresholdNatSet m)ᶜ N : ℝ) / (N : ℝ)
        ≤ ((movedCutoffY N : ℝ) + criticalThreshold m N + 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcount_le hN_pos.le
      _ ≤ ((N : ℝ) / Real.log (N : ℝ) +
            (m : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) + 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
      _ = (1 + (m : ℝ)) / Real.log (N : ℝ) + (2 : ℝ) / (N : ℝ) := by
          field_simp
  simpa using hcompl.compl

/-- Totalized asymptotic density `setAsymptoticDensity (exactThresholdNatSet m) = 1` for
`m ≥ 2`. -/
theorem setAsymptoticDensity_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.setAsymptoticDensity (exactThresholdNatSet m) = 1 :=
  (hasAsymptoticDensity_exactThresholdNatSet hm).setAsymptoticDensity_eq

/-- For `m ≥ 2`, `exactThresholdNatSet m` is infinite. -/
theorem infinite_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    (exactThresholdNatSet m).Infinite :=
  (hasAsymptoticDensity_exactThresholdNatSet hm).infinite_of_pos zero_lt_one

/-- **Subcritical non-existence along `exactThresholdNatSet`**: for `m ≥ 2`, at palette size
`roundedThreshold m n - 1 = ⌈r_0(n)⌉₊ - 1`, `rainbowStackingProb m n (roundedThreshold m n - 1)`
converges to `0` as `n → ∞` along `exactThresholdNatSet m`. -/
theorem tendsto_rainbowStackingProb_sub_one_zero_on_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n - 1))
      (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 0) := by
  classical
  let rAux : ℕ → ℕ := fun n ↦ if n ∈ exactThresholdNatSet m then roundedThreshold m n - 1 else 0
  have hwindow_zero : Tendsto (fun n : ℕ ↦ sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun n ↦ div_nonneg (sqrtLogWindow_nonneg n) (sq_nonneg _)) ?_
    filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with n hlog1
    have hsqrt_le : sqrtLogWindow n ≤ Real.log (n : ℝ) := by
      rw [sqrtLogWindow_def]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc
      sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2
        ≤ Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ = 1 / Real.log (n : ℝ) := by field_simp
  have hrAux :
      ∀ᶠ n in atTop,
        (rAux n : ℝ) ≤ criticalThreshold m n - sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [(tendsto_criticalThreshold_atTop (by omega : 1 ≤ m)).eventually_ge_atTop 1,
        hwindow_zero.eventually (gt_mem_nhds zero_lt_one)] with n hcrit1 hwin1
    by_cases hn : n ∈ exactThresholdNatSet m
    · simp only [rAux, hn, ↓reduceIte]
      exact roundedThreshold_sub_one_le_of_mem_exactThresholdNatSet hn
    · simp only [rAux, hn, ↓reduceIte, Nat.cast_zero]
      linarith
  have hfull : Tendsto (fun n ↦ rainbowStackingProb m n (rAux n)) atTop (𝓝 0) :=
    tendsto_rainbowStackingProb_zero hm tendsto_sqrtLogWindow_atTop hrAux
  refine (hfull.mono_left inf_le_left).congr' ?_
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 (exactThresholdNatSet m), n ∈ exactThresholdNatSet m :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem] with n hn
  simp only [rAux, hn, ↓reduceIte]

/-- Complementary high-probability non-existence form along `exactThresholdNatSet`: for `m ≥ 2`,
at positive palette size `roundedThreshold m n - 1 = ⌈r_0(n)⌉₊ - 1`, the probability that
$\chi_1, \dots, \chi_m$ admit *no* rainbow stacking converges to `1` as `n → ∞` along
`exactThresholdNatSet m`. -/
theorem tendsto_not_hasRainbowStacking_sub_one_one_on_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    Tendsto
      (fun n ↦
        (uniformEdgeColoringMeasure m n (roundedThreshold m n - 1)).real
          {χ | ¬ HasRainbowStacking χ})
      (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 1) := by
  have hzero := tendsto_rainbowStackingProb_sub_one_zero_on_exactThresholdNatSet hm
  have hone :
      Tendsto (fun n ↦ 1 - rainbowStackingProb m n (roundedThreshold m n - 1))
        (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine hone.congr' ?_
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 (exactThresholdNatSet m), n ∈ exactThresholdNatSet m :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem] with n hn
  have hpos : 1 ≤ roundedThreshold m n - 1 :=
    one_le_roundedThreshold_sub_one_of_mem_exactThresholdNatSet hn
  have : NeZero (roundedThreshold m n - 1) := ⟨by omega⟩
  exact (measureReal_not_hasRainbowStacking m n (roundedThreshold m n - 1)).symm

end AsymptoticDensityOne

/-! ### 4. Concrete Threshold Evaluations and Non-Vacuity / Non-Tautology Witnesses -/

section Witnesses

private lemma exp_one_bounds : (5 : ℝ) / 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one] at hsum
    linarith
  · have h1 : (5 : ℝ) / 6 ≤ Real.exp (-(1 : ℝ) / 6) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 6)
      linarith
    have hpow : ((5 : ℝ) / 6) ^ 6 ≤ (Real.exp (-(1 : ℝ) / 6)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h1 6
    have hexp_inv : (Real.exp (-(1 : ℝ) / 6)) ^ 6 * Real.exp 1 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have hmul : ((5 : ℝ) / 6) ^ 6 * Real.exp 1 ≤ 1 := by
      calc
        ((5 : ℝ) / 6) ^ 6 * Real.exp 1
          ≤ (Real.exp (-(1 : ℝ) / 6)) ^ 6 * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos 1).le
        _ = 1 := hexp_inv
    linarith

private lemma log_six_bounds : (3 : ℝ) / 2 < Real.log 6 ∧ Real.log 6 < 2 := by
  obtain ⟨hexp1_gt, hexp1_lt⟩ := exp_one_bounds
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hpow : (Real.exp ((3 : ℝ) / 2)) ^ 2 < (6 : ℝ) ^ 2 := by
      have heq : (Real.exp ((3 : ℝ) / 2)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [heq]
      have hcube : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by decide)
      linarith
    nlinarith [Real.exp_pos ((3 : ℝ) / 2)]
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    nlinarith

/-- Explicit lower bound `2 < criticalThreshold 2 3` at `(m, n) = (2, 3)`. -/
theorem two_lt_criticalThreshold_two_three : 2 < criticalThreshold 2 3 := by
  have hlog6 := log_six_bounds.2
  have hlog6_pos : 0 < Real.log 6 := lt_trans (by norm_num) log_six_bounds.1
  have hedge : (edgeCount 3 : ℝ) = 3 := by
    rw [edgeCount_def]
    norm_num
  have hfact : logFact 3 = Real.log 6 := by
    rw [logFact_def]
    norm_num
  rw [criticalThreshold_def, entropyThreshold_def, thresholdConst_def, hedge, hfact]
  have hdiv : (3 : ℝ) / 2 < (2 : ℝ) * 3 / (2 * Real.log 6) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- Explicit upper bound `criticalThreshold 2 3 < 5 / 2` at `(m, n) = (2, 3)`. -/
theorem criticalThreshold_two_three_lt_five_halves : criticalThreshold 2 3 < 5 / 2 := by
  have hlog6 := log_six_bounds.1
  have hlog6_pos : 0 < Real.log 6 := lt_trans (by norm_num) hlog6
  have hedge : (edgeCount 3 : ℝ) = 3 := by
    rw [edgeCount_def]
    norm_num
  have hfact : logFact 3 = Real.log 6 := by
    rw [logFact_def]
    norm_num
  rw [criticalThreshold_def, entropyThreshold_def, thresholdConst_def, hedge, hfact]
  have hdiv : (2 : ℝ) * 3 / (2 * Real.log 6) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Exact evaluation `roundedThreshold 2 3 = 3` at `(m, n) = (2, 3)`. -/
theorem roundedThreshold_two_three : roundedThreshold 2 3 = 3 := by
  rw [roundedThreshold_def]
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by norm_num; linarith [criticalThreshold_two_three_lt_five_halves])
  · exact two_le_roundedThreshold (by linarith [two_lt_criticalThreshold_two_three]) |> fun _ ↦ by
      have hgt : (2 : ℝ) < criticalThreshold 2 3 := two_lt_criticalThreshold_two_three
      have hle : criticalThreshold 2 3 ≤ (⌈criticalThreshold 2 3⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : (2 : ℝ) < (⌈criticalThreshold 2 3⌉₊ : ℝ) := hgt.trans_le hle
      have hnat : 2 < ⌈criticalThreshold 2 3⌉₊ := by exact_mod_cast hlt
      omega

/-- Concrete sanity witness `1 ≤ roundedThreshold 2 3`. -/
theorem one_le_roundedThreshold_two_three : 1 ≤ roundedThreshold 2 3 := by
  rw [roundedThreshold_two_three]
  decide

/-- Non-vacuity witness: for every `m ≥ 2`, `exactThresholdNatSet m` is nonempty. -/
theorem exists_mem_exactThresholdNatSet {m : ℕ} (hm : 2 ≤ m) :
    ∃ n : ℕ, n ∈ exactThresholdNatSet m :=
  (infinite_exactThresholdNatSet hm).nonempty

/-- Non-tautology witness: `3 ∉ exactThresholdNatSet 2` (since
`|criticalThreshold 2 3 - 2| < 1 / 2` while $\sqrt{\log 3} / (\log 3)^2 > 1 / 2$). -/
theorem three_notMem_exactThresholdNatSet_two : (3 : ℕ) ∉ exactThresholdNatSet 2 := by
  rw [mem_exactThresholdNatSet_iff]
  rintro ⟨_, hsep⟩
  have hk2 := hsep 2
  have hdist : |criticalThreshold 2 3 - ((2 : ℤ) : ℝ)| < 1 / 2 := by
    rw [Int.cast_ofNat, abs_of_pos (by linarith [two_lt_criticalThreshold_two_three])]
    linarith [criticalThreshold_two_three_lt_five_halves]
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log (3 : ℝ) < 4 / 3 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hexp1_gt : (5 : ℝ) / 2 < Real.exp 1 := exp_one_bounds.1
    have hpow : (3 : ℝ) ^ 3 < (Real.exp ((4 : ℝ) / 3)) ^ 3 := by
      have heq : (Real.exp ((4 : ℝ) / 3)) ^ 3 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [heq]
      have h4 : ((5 : ℝ) / 2) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ hexp1_gt (by positivity) (by decide)
      linarith
    by_contra! hle
    have hpow_le : (Real.exp ((4 : ℝ) / 3)) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hle 3
    linarith
  have hwin_gt : (1 : ℝ) / 2 < sqrtLogWindow 3 / (Real.log ((3 : ℕ) : ℝ)) ^ 2 := by
    rw [sqrtLogWindow_div_sq_log (by decide : 2 ≤ 3)]
    simp only [Nat.cast_ofNat]
    have hsqrt_lt : Real.sqrt (Real.log (3 : ℝ)) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hprod_lt : Real.log (3 : ℝ) * Real.sqrt (Real.log (3 : ℝ)) < 2 := by
      calc
        Real.log (3 : ℝ) * Real.sqrt (Real.log (3 : ℝ))
          < (4 / 3) * (3 / 2) :=
            mul_lt_mul'' hlog3_lt hsqrt_lt hlog3_pos.le (Real.sqrt_nonneg _)
        _ = 2 := by norm_num
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos hlog3_pos (Real.sqrt_pos.mpr hlog3_pos))]
    linarith
  linarith

end Witnesses

end Papers.arxiv_2606_31376

module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZeroChain.SmoothedEstimator
public import Papers.arxiv_2605_08871.StatLowerBound.TwoPoint

import TauCeti.Probability.Independence.InfinitePi

/-!
# Statistical Time Lower Bound: Hypercube Best-Iterate Repair

Hypercube $2^d$-corner Bernoulli-masked quadratic construction repairing the best-iterate
statistical lower bound `\label{lem:stat_lower_bound_time}` of `arXiv:2605.08871v1` and yielding
the minimax statistical time complexity lower bound $\Omega(T(\sigma^2 / \varepsilon))$ under
standard Lean axioms. Re-exports `Papers.arxiv_2605_08871.StatLowerBound.TwoPoint`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `hypercubeCenter`, `norm_hypercubeCenter_sq`, `norm_hypercubeCenter`: corners
  $\theta_s \in \{\pm r / \sqrt{d}\}^d$ of Euclidean norm $|r|$.
* `hypercubeObj`, `hypercubeGrad`, `hypercubeStochGrad`, `hypercubeStochGrad_zero`,
  `hypercubeRadius`, `hypercubeProb`, `inFuncClass_hypercubeObj`,
  `inOracleClass_hypercubeStochGrad`: shifted quadratic objectives, Bernoulli-masked stochastic
  gradient oracles, and membership in `InFuncClass` and `InOracleClass`.
* `hypercube_hammingBall_card_le`, `hypercube_good_corners_card_ge`: elementary Hamming-ball
  volume bound and union bound ensuring at least $2^d / 2$ corners stay separated from any
  fixed finite query set.
* `hypercube_stat_lower_bound_best_iterate_of_le`, `hypercube_stat_lower_bound_best_iterate`,
  `hypercube_minimaxTime_ge`: best-iterate statistical lower bound and minimax time lower bound
  $\frac{1}{384} T(\sigma^2 / \varepsilon) \le \mathrm{minimaxTime}$.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{lem:stat_lower_bound_time}` (`paper.tex` lines 2704–2919): best-iterate hypercube repair
  (`hypercube_stat_lower_bound_best_iterate`, `hypercube_minimaxTime_ge`), complementing the
  two-point counterexamples and single-output repair in
  `Papers.arxiv_2605_08871.StatLowerBound.TwoPoint`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2605_08871

/-! ### Part 3: Hypercube Best-Iterate Repair and Minimax Time Lower Bound -/

section HypercubeRepair

/-- Corner `θ_s ∈ {± r / √d}^d` of the `d`-dimensional hypercube of Euclidean radius `|r|`. -/
def hypercubeCenter (d : ℕ) (r : ℝ) (s : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (if s j then (1 : ℝ) else -1) * (r / Real.sqrt d)

theorem hypercubeCenter_def (d : ℕ) (r : ℝ) (s : Fin d → Bool) :
    hypercubeCenter d r s =
      WithLp.toLp 2 fun j : Fin d ↦ (if s j then (1 : ℝ) else -1) * (r / Real.sqrt d) := by rfl

@[simp, grind =]
theorem hypercubeCenter_apply (d : ℕ) (r : ℝ) (s : Fin d → Bool) (j : Fin d) :
    hypercubeCenter d r s j = (if s j then (1 : ℝ) else -1) * (r / Real.sqrt d) := by rfl

theorem norm_hypercubeCenter_sq {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (s : Fin d → Bool) :
    ‖hypercubeCenter d r s‖ ^ 2 = r ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin d, (hypercubeCenter d r s j) ^ 2 = r ^ 2 / (d : ℝ) := fun j ↦ by
    rw [hypercubeCenter_apply, mul_pow, div_pow, Real.sq_sqrt hd_pos.le]
    cases s j <;> simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

theorem norm_hypercubeCenter {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (s : Fin d → Bool) :
    ‖hypercubeCenter d r s‖ = |r| := by
  have h := norm_hypercubeCenter_sq hd r s
  rw [← sq_abs r] at h
  nlinarith [norm_nonneg (hypercubeCenter d r s), abs_nonneg r]

/-- Hypercube quadratic objective `f_s(x) = (Lbar / 2) * ‖x - θ_s‖ ^ 2`. -/
def hypercubeObj (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Lbar / 2) * ‖x - hypercubeCenter d r s‖ ^ 2

theorem hypercubeObj_def (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool) :
    hypercubeObj d Lbar r s = fun x ↦ (Lbar / 2) * ‖x - hypercubeCenter d r s‖ ^ 2 := by rfl

@[simp, grind =]
theorem hypercubeObj_apply (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    hypercubeObj d Lbar r s x = (Lbar / 2) * ‖x - hypercubeCenter d r s‖ ^ 2 := by rfl

/-- Exact gradient `∇ f_s(x) = Lbar • (x - θ_s)` of the hypercube quadratic objective. -/
def hypercubeGrad (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Lbar • (x - hypercubeCenter d r s)

theorem hypercubeGrad_def (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool) :
    hypercubeGrad d Lbar r s = fun x ↦ Lbar • (x - hypercubeCenter d r s) := by rfl

@[simp, grind =]
theorem hypercubeGrad_apply (d : ℕ) (Lbar r : ℝ) (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    hypercubeGrad d Lbar r s x = Lbar • (x - hypercubeCenter d r s) := by rfl

/-- Bernoulli-masked stochastic gradient `g_s(x, z) = Lbar • x - (Lbar / p * z) • θ_s`, which
equals `Lbar • x` (independent of `s`) whenever `z = 0`. -/
def hypercubeStochGrad (d : ℕ) (Lbar r p : ℝ) (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Lbar • x - (Lbar / p * z) • hypercubeCenter d r s

theorem hypercubeStochGrad_def (d : ℕ) (Lbar r p : ℝ) (s : Fin d → Bool) :
    hypercubeStochGrad d Lbar r p s =
      fun x z ↦ Lbar • x - (Lbar / p * z) • hypercubeCenter d r s := by rfl

@[simp, grind =]
theorem hypercubeStochGrad_apply (d : ℕ) (Lbar r p : ℝ) (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    hypercubeStochGrad d Lbar r p s x z =
      Lbar • x - (Lbar / p * z) • hypercubeCenter d r s := by rfl

theorem hypercubeStochGrad_zero (d : ℕ) (Lbar r p : ℝ) (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    hypercubeStochGrad d Lbar r p s x 0 = Lbar • x := by
  simp [hypercubeStochGrad_apply]

/-- Radius parameter `r = min (σ / (Lbar * √(2 * N)), √(2 * Δ / Lbar))` (with `√(2 * Δ / Lbar)`
for `N = 0`) for the hypercube best-iterate lower bound. -/
def hypercubeRadius (N : ℕ) (Δ Lbar σ : ℝ) : ℝ :=
  if N = 0 then Real.sqrt (2 * Δ / Lbar)
  else min (σ / (Lbar * Real.sqrt (2 * (N : ℝ)))) (Real.sqrt (2 * Δ / Lbar))

theorem hypercubeRadius_def (N : ℕ) (Δ Lbar σ : ℝ) :
    hypercubeRadius N Δ Lbar σ =
      if N = 0 then Real.sqrt (2 * Δ / Lbar)
      else min (σ / (Lbar * Real.sqrt (2 * (N : ℝ)))) (Real.sqrt (2 * Δ / Lbar)) := by rfl

/-- Bernoulli reveal probability `p = Lbar ^ 2 * r ^ 2 / σ ^ 2` (with `p = 1` for `N = 0`) for
the hypercube stochastic gradient oracle. -/
def hypercubeProb (N : ℕ) (Δ Lbar σ : ℝ) : ℝ :=
  if N = 0 then 1 else Lbar ^ 2 * hypercubeRadius N Δ Lbar σ ^ 2 / σ ^ 2

theorem hypercubeProb_def (N : ℕ) (Δ Lbar σ : ℝ) :
    hypercubeProb N Δ Lbar σ =
      if N = 0 then 1 else Lbar ^ 2 * hypercubeRadius N Δ Lbar σ ^ 2 / σ ^ 2 := by rfl

theorem inFuncClass_hypercubeObj {d : ℕ} (hd : 1 ≤ d) {Δ Lbar r : ℝ} (hL : 0 < Lbar)
    (hr : (Lbar / 2) * r ^ 2 ≤ Δ) (s : Fin d → Bool) :
    InFuncClass d Δ Lbar (hypercubeObj d Lbar r s) (hypercubeGrad d Lbar r s) := by
  refine inFuncClass_quadObj hL.le (hypercubeCenter d r s) ?_
  rwa [norm_hypercubeCenter_sq hd r s]

theorem inOracleClass_hypercubeStochGrad {d n B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Lbar σ r p : ℝ}
    (hL : 0 < Lbar) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hvar_cond : Lbar ^ 2 * r ^ 2 * ((1 - p) / p) ≤ σ ^ 2) (s : Fin d → Bool) :
    InOracleClass d n B τ σ Lbar (hypercubeGrad d Lbar r s)
      (fun _ ↦ Optimization.zeroChainBernoulliMeasure p)
      (fun _ ↦ hypercubeStochGrad d Lbar r p s) := by
  set μ := Optimization.zeroChainBernoulliMeasure p
  have : IsProbabilityMeasure μ :=
    Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
  have hsm : StronglyMeasurable (Function.uncurry (hypercubeStochGrad d Lbar r p s)) := by
    have hfun : Function.uncurry (hypercubeStochGrad d Lbar r p s) =
        fun xz : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Lbar • xz.1 - (Lbar / p * xz.2) • hypercubeCenter d r s := by
      ext ⟨x, z⟩ j
      simp [hypercubeStochGrad_apply]
    rw [hfun]
    have hc : Continuous (fun xz : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Lbar • xz.1 - (Lbar / p * xz.2) • hypercubeCenter d r s) := by fun_prop
    exact hc.stronglyMeasurable
  have hmem : ∀ x, MemLp (hypercubeStochGrad d Lbar r p s x) 2 μ := fun x ↦
    Optimization.memLp_zeroChainBernoulliMeasure 2 _
  have hunb : ∀ x, ∫ z, hypercubeStochGrad d Lbar r p s x z ∂μ = hypercubeGrad d Lbar r s x := by
    intro x
    rw [Optimization.integral_zeroChainBernoulliMeasure hp0.le hp1]
    simp only [hypercubeStochGrad_apply, mul_zero, zero_smul, sub_zero, mul_one,
      hypercubeGrad_apply, smul_sub, smul_smul]
    have h1 : (1 - p) * Lbar + p * Lbar = Lbar := by ring
    have h2 : p * (Lbar / p) = Lbar := mul_div_cancel₀ Lbar hp0.ne'
    rw [← add_sub_assoc, ← add_smul, h1, h2]
  have hvar : ∀ x,
      ∫ z, ‖hypercubeStochGrad d Lbar r p s x z - hypercubeGrad d Lbar r s x‖ ^ 2 ∂μ ≤ σ ^ 2 :=
    fun x ↦ by
      have hdiff : ∀ z : ℝ,
          ‖hypercubeStochGrad d Lbar r p s x z - hypercubeGrad d Lbar r s x‖ ^ 2 =
            Lbar ^ 2 * r ^ 2 * (z / p - 1) ^ 2 := fun z ↦ by
        have hv : hypercubeStochGrad d Lbar r p s x z - hypercubeGrad d Lbar r s x =
            (-(Lbar * (z / p - 1))) • hypercubeCenter d r s := by
          simp only [hypercubeStochGrad_apply, hypercubeGrad_apply, smul_sub]
          have hcoef : Lbar / p * z = Lbar * (z / p) := by ring
          rw [sub_sub_sub_cancel_left, hcoef]
          ext j; simp; cases s j <;> simp <;> ring
        rw [hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_hypercubeCenter_sq hd r s]
        ring
      simp_rw [hdiff]
      rw [integral_const_mul,
        Optimization.integral_div_sub_one_sq_zeroChainBernoulliMeasure hp0 hp1]
      exact hvar_cond
  have hmss : IsMeanSquaredSmooth μ (hypercubeStochGrad d Lbar r p s) Lbar := by
    have hc : ∀ x y (z : ℝ),
        ‖hypercubeStochGrad d Lbar r p s x z - hypercubeStochGrad d Lbar r p s y z‖ ^ 2 =
          Lbar ^ 2 * ‖x - y‖ ^ 2 := fun x y z ↦ by
      have hsub : hypercubeStochGrad d Lbar r p s x z - hypercubeStochGrad d Lbar r p s y z =
          Lbar • (x - y) := by
        simp only [hypercubeStochGrad_apply, sub_sub_sub_cancel_right, ← smul_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    refine ⟨hL, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp_rw [hc x y]; exact integrable_const _
    · simp_rw [hc x y]; simp
  exact ⟨hB, hτ, fun _ ↦ ⟨inferInstance, hσ.le, hsm, hmem, hunb, hvar⟩, fun _ ↦ hmss⟩

private lemma hamming_weight_sum {d : ℕ} (u : Fin d → Bool) :
    ∑ s : Fin d → Bool, (1 / 3 : ℝ) ^ (Finset.univ.filter fun j : Fin d ↦ s j ≠ u j).card =
      (4 / 3 : ℝ) ^ d := by
  have hterm : ∀ s : Fin d → Bool,
      (1 / 3 : ℝ) ^ (Finset.univ.filter fun j : Fin d ↦ s j ≠ u j).card =
        ∏ j : Fin d, if s j ≠ u j then (1 / 3 : ℝ) else 1 := fun s ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin d) (b : Bool) ↦ if b ≠ u j then (1 / 3 : ℝ) else 1)]
  have hfactor : ∀ j : Fin d,
      (∑ b : Bool, if b ≠ u j then (1 / 3 : ℝ) else 1) = (4 / 3 : ℝ) := fun j ↦ by
    cases u j <;> norm_num
  simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Elementary exponential Hamming-ball volume bound on `{0, 1}^d`: the fraction of corners `s`
differing from a reference `u` in fewer than `d / 4` coordinates is at most `2 ^ (-k)` whenever
`8 * k ≤ d`. -/
theorem hypercube_hammingBall_card_le {d k : ℕ} (u : Fin d → Bool) (hdk : 8 * k ≤ d) :
    let B := Finset.univ.filter fun s : Fin d → Bool ↦
      (Finset.univ.filter fun j : Fin d ↦ s j ≠ u j).card * 4 < d
    (B.card : ℝ) / (2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ k := by
  intro B
  by_cases hB : B.Nonempty
  · let c : (Fin d → Bool) → ℕ := fun s ↦ (Finset.univ.filter fun j : Fin d ↦ s j ≠ u j).card
    let cMax : ℕ := B.sup c
    have hcMax_lt : cMax * 4 < d := by
      obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup B hB c
      have hspec := (Finset.mem_filter.mp hs₀).2
      change c s₀ * 4 < d at hspec
      dsimp only [cMax]
      rw [hmax]
      exact hspec
    have hsum_ge : (B.card : ℝ) * (1 / 3 : ℝ) ^ cMax ≤ (4 / 3 : ℝ) ^ d := by
      calc
        (B.card : ℝ) * (1 / 3 : ℝ) ^ cMax
          = ∑ _s ∈ B, (1 / 3 : ℝ) ^ cMax := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ B, (1 / 3 : ℝ) ^ c s := Finset.sum_le_sum fun s hs ↦
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup (f := c) hs)
        _ ≤ ∑ s : Fin d → Bool, (1 / 3 : ℝ) ^ c s :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = (4 / 3 : ℝ) ^ d := hamming_weight_sum u
    have hpow4 : ((B.card : ℝ) / (2 : ℝ) ^ d) ^ 4 ≤ (16 / 27 : ℝ) ^ d := by
      have h4 := pow_le_pow_left₀ (by positivity) hsum_ge 4
      rw [mul_pow, ← pow_mul] at h4
      have hc4_le : (1 / 3 : ℝ) ^ d ≤ (1 / 3 : ℝ) ^ (cMax * 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcMax_lt.le
      have hstep : (B.card : ℝ) ^ 4 * (1 / 3 : ℝ) ^ d ≤ ((4 / 3 : ℝ) ^ d) ^ 4 :=
        (mul_le_mul_of_nonneg_left hc4_le (by positivity)).trans h4
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hident : (16 / 27 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ 4 * (1 / 3 : ℝ) ^ d =
          ((4 / 3 : ℝ) ^ d) ^ 4 := by
        have h2 : ((2 : ℝ) ^ d) ^ 4 = ((2 : ℝ) ^ 4) ^ d := by
          rw [← pow_mul, mul_comm, pow_mul]
        have h43 : ((4 / 3 : ℝ) ^ d) ^ 4 = ((4 / 3 : ℝ) ^ 4) ^ d := by
          rw [← pow_mul, mul_comm, pow_mul]
        rw [h2, h43, ← mul_pow, ← mul_pow]
        norm_num
      have hpos3 : (0 : ℝ) < (1 / 3 : ℝ) ^ d := by positivity
      nlinarith [hstep, hident]
    have hbase : (16 / 27 : ℝ) ^ d ≤ ((1 / 2 : ℝ) ^ k) ^ 4 := by
      calc
        (16 / 27 : ℝ) ^ d ≤ (16 / 27 : ℝ) ^ (8 * k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdk
        _ = ((16 / 27 : ℝ) ^ 8) ^ k := by rw [pow_mul]
        _ ≤ ((1 / 2 : ℝ) ^ 4) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k
        _ = ((1 / 2 : ℝ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm 4 k, pow_mul]
    have hle4 := hpow4.trans hbase
    have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    by_contra hgt
    push Not at hgt
    have hstrict := pow_lt_pow_left₀ hgt hnn2 (by decide : 4 ≠ 0)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- For any finite set `X` of at most `M` points in `ℝ^d` with
`d ≥ 8 * (Nat.log 2 (2 * M + 2) + 1)`, at least half of all `2^d` hypercube corners `s` satisfy
`r ^ 2 / 4 ≤ ‖x - hypercubeCenter d r s‖ ^ 2` for every `x ∈ X`. -/
theorem hypercube_good_corners_card_ge {d M : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (hd : 8 * (Nat.log 2 (2 * M + 2) + 1) ≤ d)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : X.card ≤ M) :
    let G := Finset.univ.filter fun s : Fin d → Bool ↦
      ∀ x ∈ X, r ^ 2 / 4 ≤ ‖x - hypercubeCenter d r s‖ ^ 2
    (2 : ℝ) ^ d / 2 ≤ (G.card : ℝ) := by
  intro G
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let signVec : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) := fun x j ↦ decide (0 ≤ x j)
  let ball : (Fin d → Bool) → Finset (Fin d → Bool) := fun u ↦
    Finset.univ.filter fun s ↦ (Finset.univ.filter fun j : Fin d ↦ s j ≠ u j).card * 4 < d
  let Bad : Finset (Fin d → Bool) :=
    Finset.univ.filter fun s ↦ ∃ x ∈ X, ‖x - hypercubeCenter d r s‖ ^ 2 < r ^ 2 / 4
  have hBad_sub : Bad ⊆ X.biUnion fun x ↦ ball (signVec x) := by
    intro s hs
    obtain ⟨x, hxX, hlt⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩⟩
    by_contra hge
    push Not at hge
    let D := Finset.univ.filter fun j : Fin d ↦ s j ≠ signVec x j
    have hcoord : ∀ j ∈ D, r ^ 2 / (d : ℝ) ≤ (x j - hypercubeCenter d r s j) ^ 2 := fun j hj ↦ by
      have hne := (Finset.mem_filter.mp hj).2
      have habs : r / Real.sqrt d ≤ |x j - hypercubeCenter d r s j| := by
        rw [hypercubeCenter_apply]
        cases hsb : s j with
        | true =>
          have hxneg : x j < 0 := by
            have hfalse : decide (0 ≤ x j) = false := by
              cases hdec : decide (0 ≤ x j)
              · rfl
              · exact absurd (hsb.trans hdec.symm) hne
            exact lt_of_not_ge (of_decide_eq_false hfalse)
          simp only [↓reduceIte, one_mul]
          rw [abs_of_neg (by linarith [div_nonneg hr (Real.sqrt_nonneg d)])]
          linarith
        | false =>
          have hxnonneg : 0 ≤ x j := by
            have htrue : decide (0 ≤ x j) = true := by
              cases hdec : decide (0 ≤ x j)
              · exact absurd (hsb.trans hdec.symm) hne
              · rfl
            exact of_decide_eq_true htrue
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
          rw [abs_of_nonneg (by linarith [div_nonneg hr (Real.sqrt_nonneg d)])]
          linarith
      calc
        r ^ 2 / (d : ℝ) = (r / Real.sqrt d) ^ 2 := by rw [div_pow, Real.sq_sqrt hd_pos.le]
        _ ≤ |x j - hypercubeCenter d r s j| ^ 2 := pow_le_pow_left₀ (by positivity) habs 2
        _ = (x j - hypercubeCenter d r s j) ^ 2 := sq_abs _
    have hnorm_ge : r ^ 2 / 4 ≤ ‖x - hypercubeCenter d r s‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum1 : (D.card : ℝ) * (r ^ 2 / (d : ℝ)) ≤
          ∑ j : Fin d, (x j - hypercubeCenter d r s j) ^ 2 := by
        calc
          (D.card : ℝ) * (r ^ 2 / (d : ℝ))
            = ∑ _j ∈ D, (r ^ 2 / (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ D, (x j - hypercubeCenter d r s j) ^ 2 := Finset.sum_le_sum hcoord
          _ ≤ ∑ j : Fin d, (x j - hypercubeCenter d r s j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hD_ge : (d : ℝ) / 4 ≤ (D.card : ℝ) := by
        have hcast : (d : ℝ) ≤ (D.card : ℝ) * 4 := by exact_mod_cast hge
        linarith
      calc
        r ^ 2 / 4 = ((d : ℝ) / 4) * (r ^ 2 / (d : ℝ)) := by field_simp [hd_pos.ne']
        _ ≤ (D.card : ℝ) * (r ^ 2 / (d : ℝ)) := mul_le_mul_of_nonneg_right hD_ge (by positivity)
        _ ≤ ∑ j : Fin d, (x j - hypercubeCenter d r s j) ^ 2 := hsum1
    linarith
  set k := Nat.log 2 (2 * M + 2) + 1
  have h2k : (2 * M + 2 : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * M + 2)
  have hM_mul : (M : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hBad_card : (Bad.card : ℝ) ≤ (2 : ℝ) ^ d / 2 := by
    have hle1 : Bad.card ≤ ∑ x ∈ X, (ball (signVec x)).card :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have hle2 : (Bad.card : ℝ) ≤ ∑ x ∈ X, ((ball (signVec x)).card : ℝ) := by
      exact_mod_cast hle1
    have hle3 : ∀ x ∈ X, ((ball (signVec x)).card : ℝ) ≤ (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ d :=
      fun x _ ↦ by
        have hb := hypercube_hammingBall_card_le (signVec x) hd
        exact (div_le_iff₀ (by positivity)).mp hb
    calc
      (Bad.card : ℝ) ≤ ∑ _x ∈ X, (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ d :=
        hle2.trans (Finset.sum_le_sum hle3)
      _ = (X.card : ℝ) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by positivity)
      _ = ((M : ℝ) * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ d := by ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right hM_mul (by positivity)
      _ = (2 : ℝ) ^ d / 2 := by ring
  have hpart : G.card + Bad.card = 2 ^ d := by
    have hcompl : Bad = Finset.univ.filter fun s : Fin d → Bool ↦
        ¬ (∀ x ∈ X, r ^ 2 / 4 ≤ ‖x - hypercubeCenter d r s‖ ^ 2) := by
      ext s; simp [Bad]
    rw [hcompl, Finset.card_filter_add_card_filter_not]
    simp
  have hpartR : (G.card : ℝ) + (Bad.card : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hpart
  linarith

private lemma one_sub_mul_le_pow_real {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * p ≤ (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    nlinarith [sq_nonneg p, Nat.cast_nonneg (α := ℝ) N]

/-- Best-iterate statistical lower bound for the `2^d`-corner hypercube family at any time `t`
whose sample budget `completedSampleBudget (fun i ↦ τ i 1) t` is bounded by `N₀`. -/
theorem hypercube_stat_lower_bound_best_iterate_of_le {d n B N₀ : ℕ} (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ t : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ)
    (hNle : completedSampleBudget (fun i ↦ τ i 1) t ≤ N₀)
    (hd : 8 * (Nat.log 2 (2 * N₀ * B + 2) + 1) ≤ d)
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg) :
    let r := hypercubeRadius N₀ Δ Lbar σ
    let p := hypercubeProb N₀ Δ Lbar σ
    ENNReal.ofReal (min (if N₀ = 0 then Lbar * Δ / 8 else σ ^ 2 / (32 * (N₀ : ℝ)))
        (Lbar * Δ / 8)) ≤
      (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
        ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
            (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            Optimization.zeroChainBernoulliMeasure p) := by
  intro r p
  have hd1 : 1 ≤ d := by omega
  set N := completedSampleBudget (fun i ↦ τ i 1) t
  by_cases hN0 : N = 0
  · have htop : ∀ s : Fin d → Bool, ∀ ξ : ℕ → Fin n → ℝ,
        infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
          (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t = ⊤ := fun s ξ ↦ by
      refine infGradNormSqByTime_eq_top_of_empty _ _ _ _ _ _ ?_
      have hfin :=
        completedPointsByTime_finite halg hτ (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
      have hcard :=
        completedPointsByTime_ncard_le halg hτ (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
      change (completedPointsByTime alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t).ncard ≤
        N * B at hcard
      rw [hN0, zero_mul, Nat.le_zero] at hcard
      exact (Set.ncard_eq_zero hfin).mp hcard
    have hp0 : 0 < p := by
      dsimp [p, hypercubeProb]; split_ifs with h0
      · norm_num
      · have h0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hr_pos : 0 < r := by
          dsimp [r, hypercubeRadius]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          exact lt_min (by positivity) (by positivity)
        positivity
    have hp1 : p ≤ 1 := by
      dsimp [p, hypercubeProb]; split_ifs with h0
      · exact le_rfl
      · have h0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hr_le : r ≤ σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ))) := by
          dsimp [r, hypercubeRadius]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          exact min_le_left _ _
        have hr_pos : 0 < r := by
          dsimp [r, hypercubeRadius]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          exact lt_min (by positivity) (by positivity)
        have hsq : r ^ 2 ≤ σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ))) := by
          calc
            r ^ 2 ≤ (σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ)))) ^ 2 :=
              pow_le_pow_left₀ hr_pos.le hr_le 2
            _ = σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ))) := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : Lbar ^ 2 * r ^ 2 / σ ^ 2 ≤ 1 / (2 * (N₀ : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hσ) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hsq
            (by positivity : 0 ≤ Lbar ^ 2 * (2 * (N₀ : ℝ)))
          have hcancel :
              Lbar ^ 2 * (2 * (N₀ : ℝ)) * (σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ)))) = σ ^ 2 := by
            field_simp [hL.ne', h0pos.ne']
          linarith
        have hN0_ge : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
        have h2 : 1 / (2 * (N₀ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact h1.trans h2
    have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure p) :=
      Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
    have hsum_top : (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
        ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
            (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            Optimization.zeroChainBernoulliMeasure p) = ⊤ := by
      simp_rw [htop, lintegral_const, measure_univ, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hne : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d two_ne_zero)
      rw [nsmul_eq_mul, ENNReal.mul_top hne, ENNReal.mul_top]
      exact ENNReal.inv_ne_zero.mpr (by simp)
    rw [hsum_top]; exact le_top
  · have hN0_ne : N₀ ≠ 0 := by omega
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0_ne)
    have hr_def : r = min (σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ)))) (Real.sqrt (2 * Δ / Lbar)) := by
      dsimp [r, hypercubeRadius]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hN0_ne
    have hp_def : p = Lbar ^ 2 * r ^ 2 / σ ^ 2 := by
      dsimp [p, hypercubeProb]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hN0_ne
    have hr_pos : 0 < r := by
      rw [hr_def]; exact lt_min (by positivity) (by positivity)
    have hr_sq_le : r ^ 2 ≤ σ ^ 2 / (2 * Lbar ^ 2 * (N₀ : ℝ)) := by
      calc
        r ^ 2 ≤ (σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ hr_pos.le (hr_def ▸ min_le_left _ _) 2
        _ = σ ^ 2 / (2 * Lbar ^ 2 * (N₀ : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hp0 : 0 < p := by rw [hp_def]; positivity
    have hNp_le : (N : ℝ) * p ≤ 1 / 2 := by
      have hN0p : (N₀ : ℝ) * p ≤ 1 / 2 := by
        rw [hp_def]
        have hmul := mul_le_mul_of_nonneg_left hr_sq_le
          (by positivity : 0 ≤ (N₀ : ℝ) * (Lbar ^ 2 / σ ^ 2))
        have h1 : (N₀ : ℝ) * (Lbar ^ 2 * r ^ 2 / σ ^ 2) =
            (N₀ : ℝ) * (Lbar ^ 2 / σ ^ 2) * r ^ 2 := by ring
        have h2 :
            (N₀ : ℝ) * (Lbar ^ 2 / σ ^ 2) * (σ ^ 2 / (2 * Lbar ^ 2 * (N₀ : ℝ))) = 1 / 2 := by
          field_simp [hN0_pos.ne', hL.ne', hσ.ne']
        linarith
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hNle) hp0.le).trans hN0p
    have hp1 : p ≤ 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0)
      nlinarith
    have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure p) :=
      Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
    set μ := Optimization.zeroChainBernoulliMeasure p
    set Q := Measure.infinitePi fun _ : ℕ ↦ μ
    set sg0 : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun _ x _ ↦ Lbar • x
    set ξ0 := protocolPoolSamples alg τ sg0 (fun _ : ℕ ↦ (0 : ℝ))
    have hhist_zero : ∀ (s : Fin d → Bool) (k : ℕ),
        protocolHistoryFromPool alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) (fun _ ↦ 0) k =
          protocolHistoryFromPool alg τ sg0 (fun _ ↦ 0) k := fun s k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [protocolHistoryFromPool_succ, protocolHistoryFromPool_succ, ih]
        congr 1
        rw [histReply_def, histReply_def]
        split_ifs with hc
        · ext j c; split_ifs <;> simp [sg0]
        · rfl
    have hS0_fin := completedPointsByTime_finite halg hτ sg0 ξ0 t
    have hS0_card : (completedPointsByTime alg τ sg0 ξ0 t).ncard ≤ N₀ * B :=
      (completedPointsByTime_ncard_le halg hτ sg0 ξ0 t).trans (Nat.mul_le_mul_right B hNle)
    let X : Finset (EuclideanSpace ℝ (Fin d)) :=
      hS0_fin.toFinset.image fun q ↦ protocolCompletedPoints alg τ sg0 ξ0 q.1 q.2
    have hX_card : X.card ≤ N₀ * B := by
      refine Finset.card_image_le.trans ?_
      rwa [← Set.ncard_eq_toFinset_card (completedPointsByTime alg τ sg0 ξ0 t) hS0_fin]
    let G : Finset (Fin d → Bool) := Finset.univ.filter fun s : Fin d → Bool ↦
      ∀ x ∈ X, r ^ 2 / 4 ≤ ‖x - hypercubeCenter d r s‖ ^ 2
    have hG_card : (2 : ℝ) ^ d / 2 ≤ (G.card : ℝ) :=
      hypercube_good_corners_card_ge r hr_pos.le (by simpa [mul_assoc] using hd) X hX_card
    let C : Set (ℕ → ℝ) := {pool | ∀ m < N, pool m = 0}
    have hC_meas : MeasurableSet C := by
      have hC_eq : C = (fun (pool : ℕ → ℝ) (m : Fin N) ↦ pool m.1) ⁻¹'
          Set.univ.pi (fun _ : Fin N ↦ ({0} : Set ℝ)) := by
        ext pool; simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          true_implies, Set.mem_singleton_iff]
        exact ⟨fun h m ↦ h m.1 m.2, fun h m hm ↦ h ⟨m, hm⟩⟩
      rw [hC_eq]
      exact (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1)
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0)
    have hQC : ENNReal.ofReal (1 / 2) ≤ Q C := by
      have hC_eq : C = (fun (pool : ℕ → ℝ) (m : Fin N) ↦ pool m.1) ⁻¹'
          Set.univ.pi (fun _ : Fin N ↦ ({0} : Set ℝ)) := by
        ext pool; simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          true_implies, Set.mem_singleton_iff]
        exact ⟨fun h m ↦ h m.1 m.2, fun h m hm ↦ h ⟨m, hm⟩⟩
      have hm_proj : Measurable (fun (pool : ℕ → ℝ) (m : Fin N) ↦ pool m.1) :=
        measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1
      have hμ0 : μ {0} = ENNReal.ofReal (1 - p) := by
        simp [μ, Optimization.zeroChainBernoulliMeasure_def]
      rw [hC_eq, ← Measure.map_apply hm_proj
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0),
        map_infinitePi_prefix μ N, Measure.pi_pi]
      simp_rw [hμ0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
      exact ENNReal.ofReal_le_ofReal (by linarith [one_sub_mul_le_pow_real hp0.le hp1 N])
    have hgood : ∀ s ∈ G,
        ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 8) ≤
          ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
              (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
            ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ) := by
      intro s hsG
      have hvar_cond : Lbar ^ 2 * r ^ 2 * ((1 - p) / p) ≤ σ ^ 2 := by
        rw [hp_def]; field_simp [hσ.ne', hL.ne', hr_pos.ne']
        have h1 : σ ^ 2 - Lbar ^ 2 * r ^ 2 ≤ σ ^ 2 := by linarith [sq_nonneg (Lbar * r)]
        nlinarith [sq_nonneg σ]
      have ho := inOracleClass_hypercubeStochGrad hd1 hB hτ hL hσ hp0 hp1 hvar_cond s
      have hr_Δ : (Lbar / 2) * r ^ 2 ≤ Δ := by
        have hle : r ≤ Real.sqrt (2 * Δ / Lbar) := hr_def ▸ min_le_right _ _
        have hsq : r ^ 2 ≤ 2 * Δ / Lbar := by
          calc
            r ^ 2 ≤ Real.sqrt (2 * Δ / Lbar) ^ 2 := pow_le_pow_left₀ hr_pos.le hle 2
            _ = 2 * Δ / Lbar := Real.sq_sqrt (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Lbar / 2)
        have hcancel : Lbar / 2 * (2 * Δ / Lbar) = Δ := by field_simp [hL.ne']
        linarith
      have hfg := inFuncClass_hypercubeObj hd1 hL hr_Δ s
      rw [lintegral_infGradNormSqByTime_eq_fromPool halg τ hfg.measurable_grad
        (fun i ↦ (ho.2.2.1 i).stronglyMeasurable_uncurry) μ t]
      have honC : ∀ pool ∈ C, ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 4) ≤
          infGradNormSqByTimeFromPool alg τ (hypercubeGrad d Lbar r s)
            (fun _ ↦ hypercubeStochGrad d Lbar r p s) pool t := fun pool hpool ↦ by
        rw [infGradNormSqByTimeFromPool_congr_budget halg hτ _ _ t hpool]
        refine (le_infGradNormSqByTime_iff _ _ _ _ _ _).mpr fun k j hkj ↦ ?_
        have hhist_k : protocolHistory alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
            (protocolPoolSamples alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) (fun _ ↦ 0)) k =
            protocolHistory alg τ sg0 ξ0 k := by
          rw [← protocolHistoryFromPool_eq_protocolHistory,
            ← protocolHistoryFromPool_eq_protocolHistory]
          exact hhist_zero s k
        have hcomp_eq : protocolIsCompletion alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
            (protocolPoolSamples alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) (fun _ ↦ 0)) k =
            protocolIsCompletion alg τ sg0 ξ0 k := by
          rw [protocolIsCompletion_def, protocolIsCompletion_def, hhist_k]
        have hws_eq : protocolWorkerStates alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
            (protocolPoolSamples alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) (fun _ ↦ 0)) k =
            protocolWorkerStates alg τ sg0 ξ0 k := by
          rw [protocolWorkerStates_def, protocolWorkerStates_def, hhist_k]
        have hw_eq : protocolWorker alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
            (protocolPoolSamples alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s) (fun _ ↦ 0)) k =
            protocolWorker alg τ sg0 ξ0 k := by
          rw [protocolWorker_def, protocolWorker_def, hhist_k]
        have hkj0 : (k, j) ∈ completedPointsByTime alg τ sg0 ξ0 t := by
          rcases hkj with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · rwa [← hcomp_eq]
          · rw [protocolQueryTime_def] at h2 ⊢; rwa [← hhist_k]
          · rw [protocolCompletedBatchSize_def] at h3 ⊢
            rwa [← hcomp_eq, ← hws_eq, ← hw_eq]
        have hpt_eq :
            protocolCompletedPoints alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
              (protocolPoolSamples alg τ (fun _ ↦ hypercubeStochGrad d Lbar r p s)
                (fun _ ↦ 0)) k j =
            protocolCompletedPoints alg τ sg0 ξ0 k j := by
          rw [protocolCompletedPoints_def, protocolCompletedPoints_def, hcomp_eq, hws_eq, hw_eq]
        have hxX : protocolCompletedPoints alg τ sg0 ξ0 k j ∈ X :=
          Finset.mem_image.mpr ⟨(k, j), hS0_fin.mem_toFinset.mpr hkj0, rfl⟩
        have hdist := (Finset.mem_filter.mp hsG).2 _ hxX
        rw [hpt_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hypercubeGrad_apply, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
        nlinarith [sq_nonneg Lbar]
      calc
        ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 8)
          = ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 4) * ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
        _ ≤ ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 4) * Q C := mul_le_mul_right hQC _
        _ = ∫⁻ _pool in C, ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 4) ∂Q := by rw [setLIntegral_const]
        _ ≤ ∫⁻ pool in C, infGradNormSqByTimeFromPool alg τ (hypercubeGrad d Lbar r s)
              (fun _ ↦ hypercubeStochGrad d Lbar r p s) pool t ∂Q :=
            setLIntegral_mono' hC_meas honC
        _ ≤ ∫⁻ pool, infGradNormSqByTimeFromPool alg τ (hypercubeGrad d Lbar r s)
              (fun _ ↦ hypercubeStochGrad d Lbar r p s) pool t ∂Q :=
            setLIntegral_le_lintegral _ _
    have havg : ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 16) ≤
        (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
          ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
              (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
            ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ) := by
      have hG_enn : ENNReal.ofReal (1 / 2) ≤ (2 ^ d : ℝ≥0∞)⁻¹ * (G.card : ℝ≥0∞) := by
        have h2d_ne0 : (2 ^ d : ℝ≥0∞) ≠ 0 := pow_ne_zero d (by norm_num)
        have h2d_top : (2 ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
        rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h2d_ne0) (Or.inl h2d_top)]
        rw [show (2 ^ d : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ d) by simp,
          ← ENNReal.ofReal_mul (by positivity),
          show (G.card : ℝ≥0∞) = ENNReal.ofReal (G.card : ℝ) by simp]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc
        ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 16)
          = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 8) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
        _ ≤ ((2 ^ d : ℝ≥0∞)⁻¹ * (G.card : ℝ≥0∞)) * ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 8) :=
            mul_le_mul_left hG_enn _
        _ = (2 ^ d : ℝ≥0∞)⁻¹ * ∑ _s ∈ G, ENNReal.ofReal (Lbar ^ 2 * r ^ 2 / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s ∈ G,
              ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
                  (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
                ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ) :=
            mul_le_mul_right (Finset.sum_le_sum hgood) _
        _ ≤ (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
              ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
                  (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
                ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ) :=
            mul_le_mul_right (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le) _
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) havg
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN0_ne, hr_def]
    rcases le_total (σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ)))) (Real.sqrt (2 * Δ / Lbar)) with
      hle | hle
    · rw [min_eq_left hle, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hval : Lbar ^ 2 * (σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ)))) / 16 =
          σ ^ 2 / (32 * (N₀ : ℝ)) := by field_simp [hL.ne', hN0_pos.ne']; ring
      rw [hval]; exact min_le_left _ _
    · rw [min_eq_right hle, Real.sq_sqrt (by positivity)]
      have hval : Lbar ^ 2 * (2 * Δ / Lbar) / 16 = Lbar * Δ / 8 := by field_simp [hL.ne']; ring
      rw [hval]; exact min_le_right _ _

/-- Best-iterate hypercube repair of `\label{lem:stat_lower_bound_time}`: for any valid protocol
algorithm `alg` (without even requiring `IsZeroRespecting`) and any time `t`, the uniform average
over all `2^d` hypercube instances of the expected infimal squared gradient norm by time `t` is at
least `min (σ ^ 2 / (32 * N(t)), Lbar * Δ / 8)` whenever
`d ≥ 8 * (Nat.log 2 (2 * N(t) * B + 2) + 1)`. -/
theorem hypercube_stat_lower_bound_best_iterate {d n B : ℕ} (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ t : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ)
    (hd : 8 * (Nat.log 2 (2 * completedSampleBudget (fun i ↦ τ i 1) t * B + 2) + 1) ≤ d)
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg) :
    let N := completedSampleBudget (fun i ↦ τ i 1) t
    let r := hypercubeRadius N Δ Lbar σ
    let p := hypercubeProb N Δ Lbar σ
    ENNReal.ofReal (min (if N = 0 then Lbar * Δ / 8 else σ ^ 2 / (32 * (N : ℝ)))
        (Lbar * Δ / 8)) ≤
      (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
        ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
            (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            Optimization.zeroChainBernoulliMeasure p) :=
  hypercube_stat_lower_bound_best_iterate_of_le hB hτ hΔ hL hσ le_rfl hd halg

/-- Statistical minimax time complexity lower bound: for
`n ≥ 1`, `1 ≤ B`, `IsBatchTimeModel τ`, `0 < Δ, Lbar, σ, ε`, `ε < Lbar * Δ / 8`, and
`d ≥ 8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1)`,
`ENNReal.ofReal ((1 / 384) * parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)) ≤ minimaxTime`. -/
theorem hypercube_minimaxTime_ge {d n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ ε : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε) (hε_ub : ε < Lbar * Δ / 8)
    (hd : 8 * (Nat.log 2 (2 * ⌊σ ^ 2 / (64 * ε)⌋₊ * B + 2) + 1) ≤ d) :
    ENNReal.ofReal ((1 / 384 : ℝ) * parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)) ≤
      minimaxTime d n B τ Δ Lbar σ ε := by
  have hd1 : 1 ≤ d := by omega
  set N₀ : ℕ := ⌊σ ^ 2 / (64 * ε)⌋₊
  set r : ℝ := hypercubeRadius N₀ Δ Lbar σ
  set p : ℝ := hypercubeProb N₀ Δ Lbar σ
  have hr_pos : 0 < r := by
    dsimp [r, hypercubeRadius]; split_ifs with h0
    · positivity
    · have h0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact lt_min (by positivity) (by positivity)
  have hr_Δ : (Lbar / 2) * r ^ 2 ≤ Δ := by
    have hle : r ≤ Real.sqrt (2 * Δ / Lbar) := by
      dsimp [r, hypercubeRadius]; split_ifs
      · exact le_rfl
      · exact min_le_right _ _
    have hsq : r ^ 2 ≤ 2 * Δ / Lbar := by
      calc
        r ^ 2 ≤ Real.sqrt (2 * Δ / Lbar) ^ 2 := pow_le_pow_left₀ hr_pos.le hle 2
        _ = 2 * Δ / Lbar := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Lbar / 2)
    have hcancel : Lbar / 2 * (2 * Δ / Lbar) = Δ := by field_simp [hL.ne']
    linarith
  have hp0 : 0 < p := by
    dsimp [p, hypercubeProb]; split_ifs with h0
    · norm_num
    · positivity
  have hp1 : p ≤ 1 := by
    dsimp [p, hypercubeProb]; split_ifs with h0
    · exact le_rfl
    · have h0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hr_le : r ≤ σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ))) := by
        dsimp [r, hypercubeRadius]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        exact min_le_left _ _
      have hsq : r ^ 2 ≤ σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ))) := by
        calc
          r ^ 2 ≤ (σ / (Lbar * Real.sqrt (2 * (N₀ : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ hr_pos.le hr_le 2
          _ = σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ))) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : Lbar ^ 2 * r ^ 2 / σ ^ 2 ≤ 1 / (2 * (N₀ : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hσ) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hsq
          (by positivity : 0 ≤ Lbar ^ 2 * (2 * (N₀ : ℝ)))
        have hcancel :
            Lbar ^ 2 * (2 * (N₀ : ℝ)) * (σ ^ 2 / (Lbar ^ 2 * (2 * (N₀ : ℝ)))) = σ ^ 2 := by
          field_simp [hL.ne', h0pos.ne']
        linarith
      have hN0_ge : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
      have h2 : 1 / (2 * (N₀ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact h1.trans h2
  have hvar_cond : Lbar ^ 2 * r ^ 2 * ((1 - p) / p) ≤ σ ^ 2 := by
    dsimp [p, hypercubeProb]; split_ifs with h0
    · simp only [sub_self, div_one, mul_zero]; positivity
    · change Lbar ^ 2 * r ^ 2 *
          ((1 - Lbar ^ 2 * r ^ 2 / σ ^ 2) / (Lbar ^ 2 * r ^ 2 / σ ^ 2)) ≤ σ ^ 2
      field_simp [hσ.ne', hL.ne', hr_pos.ne']
      nlinarith [sq_nonneg (Lbar * r), sq_nonneg σ]
  let equiv : Fin (2 ^ d) ≃ (Fin d → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Bool) = 2 ^ d)).symm
  let e : ℝ → EuclideanSpace ℝ (Fin d) := fun z ↦
    WithLp.toLp 2 fun j : Fin d ↦ if j = ⟨0, hd1⟩ then z else 0
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x ⟨0, hd1⟩
  have he : Measurable e :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp
      (continuous_pi fun j ↦ by
        by_cases hj : j = ⟨0, hd1⟩
        · simp only [hj, ↓reduceIte]; exact continuous_id
        · simp only [hj, ↓reduceIte]; exact continuous_const)).measurable
  have hg : Measurable g := (EuclideanSpace.proj (⟨0, hd1⟩ : Fin d)).continuous.measurable
  have hge : ∀ z : ℝ, g (e z) = z := fun z ↦ by simp [e, g]
  have hm1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  refine le_minimaxTime_of_retract_finite_uniform hm1
    (fun s ↦ hypercubeObj d Lbar r (equiv s))
    (fun s ↦ hypercubeGrad d Lbar r (equiv s))
    (fun _ _ ↦ Optimization.zeroChainBernoulliMeasure p)
    (fun s _ ↦ hypercubeStochGrad d Lbar r p (equiv s))
    (fun s ↦ ⟨inFuncClass_hypercubeObj hd1 hL hr_Δ (equiv s),
      inOracleClass_hypercubeStochGrad hd1 hB hτ hL hσ hp0 hp1 hvar_cond (equiv s)⟩)
    he hg hge (le_mixtureTimeToEps fun alg halg _ ↦
      le_algTimeToEps_of_lt fun t_e _ ht_lt ↦ ?_)
  set T₀ : ℝ := (1 / 384 : ℝ) * parallelBatchTime (fun i ↦ τ i 1) (σ ^ 2 / ε)
  have hT₀_nonneg : 0 ≤ T₀ := mul_nonneg (by positivity)
    (parallelBatchTime_nonneg hτ.unitTime_pos (by positivity))
  have ht_ltR : t_e.toReal < T₀ := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ht_lt
    rwa [ENNReal.toReal_ofReal hT₀_nonneg] at hlt
  have hNt_le : completedSampleBudget (fun i ↦ τ i 1) t_e.toReal ≤ N₀ := by
    by_cases hN1 : 1 ≤ completedSampleBudget (fun i ↦ τ i 1) t_e.toReal
    · by_contra hgt
      have hbad : ¬ (1 / 4 ≤ σ ^ 2 / (64 * ε) ∧
          (completedSampleBudget (fun i ↦ τ i 1) t_e.toReal : ℝ) ≤ σ ^ 2 / (64 * ε)) := by
        rintro ⟨_, hle⟩
        exact hgt (Nat.le_floor hle)
      have hge_T₀ := parallelBatchTime_div_384_le_of_completedSampleBudget hτ.unitTime_pos
        hτ.unitTime_mono hσ hε ENNReal.toReal_nonneg hN1 hbad
      dsimp only [T₀] at ht_ltR
      linarith
    · have h0 : completedSampleBudget (fun i ↦ τ i 1) t_e.toReal = 0 := by omega
      rw [h0]; exact Nat.zero_le N₀
  have hlb := hypercube_stat_lower_bound_best_iterate_of_le hB hτ hΔ hL hσ hNt_le hd halg
  have hsum_eq : ∑ s : Fin (2 ^ d), ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ *
        ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r (equiv s))
            (fun _ ↦ hypercubeStochGrad d Lbar r p (equiv s)) ξ t_e.toReal
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            Optimization.zeroChainBernoulliMeasure p) =
      (2 ^ d : ℝ≥0∞)⁻¹ * ∑ s : Fin d → Bool,
        ∫⁻ ξ, infGradNormSqByTime alg τ (hypercubeGrad d Lbar r s)
            (fun _ ↦ hypercubeStochGrad d Lbar r p s) ξ t_e.toReal
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            Optimization.zeroChainBernoulliMeasure p) := by
    rw [← Finset.mul_sum, show ((2 ^ d : ℕ) : ℝ≥0∞) = (2 ^ d : ℝ≥0∞) by norm_cast]
    congr 1
    exact Fintype.sum_equiv equiv _ _ fun _ ↦ rfl
  rw [hsum_eq]
  have hstrict : ε < min (if N₀ = 0 then Lbar * Δ / 8 else σ ^ 2 / (32 * (N₀ : ℝ)))
      (Lbar * Δ / 8) := by
    refine lt_min ?_ hε_ub
    split_ifs with h0
    · exact hε_ub
    · have h0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hN0_le : (N₀ : ℝ) ≤ σ ^ 2 / (64 * ε) := Nat.floor_le (by positivity)
      have h2ε : 2 * ε ≤ σ ^ 2 / (32 * (N₀ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hN0_le (by positivity : 0 ≤ 64 * ε)
        have hcancel : 64 * ε * (σ ^ 2 / (64 * ε)) = σ ^ 2 := by field_simp [hε.ne']
        linarith
      linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (hε.trans hstrict) |>.mpr hstrict).trans_le hlb

end HypercubeRepair

end Papers.arxiv_2605_08871

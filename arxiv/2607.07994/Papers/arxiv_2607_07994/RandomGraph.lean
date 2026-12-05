module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason Shurman, Scott Albert Sibley, "An
   Upper Bound on the Hat Guessing Number of Graphs", arXiv:2607.07994,
   https://arxiv.org/abs/2607.07994. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2607_07994.MainBound

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

/-!
# High-Probability Hat Guessing Upper Bound for the Random Graph $G(n, 1/2)$

Formalization under standard Lean axioms of the random-graph application in Mason Shurman and
Scott Albert Sibley, *"An Upper Bound on the Hat Guessing Number of Graphs"* (`arXiv:2607.07994`).

Combining the deterministic upper bound
$$\mathrm{HG}(G) \le 1 + \frac{\Delta}{2} +
  \frac{\sqrt{(\Delta + 2)^2 + 2(n^2 - 3n - n\Delta)}}{2}$$
with real-parameter monotonicity in the degree argument for $n \ge 2$ and multiplicative Chernoff
concentration of the maximum degree $\Delta(G) \le \frac{n}{2} + 2\sqrt{n \log n}$ in the binomial
random graph $G(\mathrm{Fin}\,n, 1/2)$, we establish that with probability tending to $1$ as
$n \to \infty$ (and equivalently for almost all labeled simple graphs on $\mathrm{Fin}\,n$),
$$\mathrm{HG}(G_{n, 1/2}) \le (1 + o(1)) \left(\frac{1 + \sqrt{5}}{4}\right) n,$$
together with the rational enclosure $0.809 < \frac{1 + \sqrt{5}}{4} < 0.810$ and the explicit
asymptotic upper bound $\mathrm{HG}(G_{n, 1/2}) \le 0.81\,n$.

## Main declarations

- **Real-parameter upper bound, monotonicity & deterministic `(n / 2 + o(n))` asymptotics**:
  `hatUpperBoundReal`, `hatUpperBoundReal_def`, `hatUpperBoundReal_natCast`,
  `hatUpperBoundReal_mono_right`, `tendsto_hatUpperBoundReal_half_add_div`.
- **Sublinear maximum-degree concentration in $G(\mathrm{Fin}\,n, 1/2)$**:
  `isLittleO_two_mul_sqrt_mul_log`, `tendsto_binomialRandom_half_maxDegree_le`.
- **High-probability and labeled-density hat-guessing bounds for $G(\mathrm{Fin}\,n, 1/2)$**:
  `binomialRandom_half_real_setOf`,
  `exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le`,
  `tendsto_binomialRandom_half_hatGuessingNumber_le`,
  `tendsto_erdosRenyiMeasure_half_hatGuessingNumber_le`,
  `almostAll_hatGuessingNumber_le`.
- **Numerical enclosure of `(1 + √5) / 4 ~ 0.809` and `0.81 * n` consequences**:
  `goldenHalf_bounds`,
  `tendsto_binomialRandom_half_hatGuessingNumber_le_eightyOne_hundredths`,
  `almostAll_hatGuessingNumber_le_eightyOne_hundredths`.

## Source correspondence

Corresponds to `draft.tex` (`arXiv:2607.07994`):
- Section 1, Corollary 1 (, lines 245–247) and Section 4 proof (lines 469–479):
  - Real-parameter degree monotonicity and `(n / 2 + γ)` expansion (lines 471–478):
    `hatUpperBoundReal`, `hatUpperBoundReal_def`, `hatUpperBoundReal_natCast`,
    `hatUpperBoundReal_mono_right`, `tendsto_hatUpperBoundReal_half_add_div`.
  - Maximum-degree concentration in $G_{n, 1/2}$ (line 470, Bollobás citation):
    `isLittleO_two_mul_sqrt_mul_log`, `tendsto_binomialRandom_half_maxDegree_le`.
  - High-probability `(1 + o(1)) ((1 + √5) / 4) n` and `~ 0.809 n` upper bounds (lines 245–247):
    `binomialRandom_half_real_setOf`,
    `exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le`,
    `tendsto_binomialRandom_half_hatGuessingNumber_le`,
    `tendsto_erdosRenyiMeasure_half_hatGuessingNumber_le`,
    `almostAll_hatGuessingNumber_le`, `goldenHalf_bounds`,
    `tendsto_binomialRandom_half_hatGuessingNumber_le_eightyOne_hundredths`,
    `almostAll_hatGuessingNumber_le_eightyOne_hundredths`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped Finset ProbabilityTheory SimpleGraph Topology

namespace Papers.arxiv_2607_07994

/-! ### 1. Real-Parameter Upper Bound, Monotonicity, and Deterministic Asymptotics -/

section RealUpperBound

/-- Real-parameter extension
$$1 + \frac{x}{2} + \frac{\sqrt{(x + 2)^2 + 2(n^2 - 3n - nx)}}{2}$$
of the deterministic hat-guessing upper bound `hatUpperBound`. -/
noncomputable def hatUpperBoundReal (n x : ℝ) : ℝ :=
  1 + x / 2 + Real.sqrt ((x + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * x)) / 2

/-- Definitional expansion of `hatUpperBoundReal`. -/
theorem hatUpperBoundReal_def (n x : ℝ) :
    hatUpperBoundReal n x =
      1 + x / 2 + Real.sqrt ((x + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * x)) / 2 := rfl

/-- On natural-number casts `(n : ℝ)` and `(Δ : ℝ)`, `hatUpperBoundReal` agrees with
`hatUpperBound n Δ`. -/
@[simp, grind =]
theorem hatUpperBoundReal_natCast (n Δ : ℕ) :
    hatUpperBoundReal (n : ℝ) (Δ : ℝ) = hatUpperBound n Δ := rfl

private lemma le_sqrt_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  by_cases hx : x ≤ 0
  · exact hx.trans (Real.sqrt_nonneg y)
  · push Not at hx
    exact (Real.sqrt_sq hx.le).symm.trans_le (Real.sqrt_le_sqrt h)

/-- Monotonicity of `hatUpperBoundReal n` in its second argument whenever `2 ≤ n`: if `2 ≤ n` and
`x₁ ≤ x₂`, then `hatUpperBoundReal n x₁ ≤ hatUpperBoundReal n x₂`. -/
theorem hatUpperBoundReal_mono_right {n x₁ x₂ : ℝ} (hn : 2 ≤ n) (hx : x₁ ≤ x₂) :
    hatUpperBoundReal n x₁ ≤ hatUpperBoundReal n x₂ := by
  rw [hatUpperBoundReal_def, hatUpperBoundReal_def]
  set A : ℝ := (n - 1) ^ 2 - 1
  set y : ℝ := n - 2 - x₂
  set d : ℝ := x₂ - x₁
  have hA : 0 ≤ A := by
    dsimp only [A]
    nlinarith
  have hd : 0 ≤ d := sub_nonneg.mpr hx
  have hyA : 0 ≤ y ^ 2 + A := add_nonneg (sq_nonneg y) hA
  have hrad₁ : (x₁ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * x₁) = (y + d) ^ 2 + A := by
    dsimp only [y, d, A]
    ring
  have hrad₂ : (x₂ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * x₂) = y ^ 2 + A := by
    dsimp only [y, A]
    ring
  rw [hrad₁, hrad₂]
  set S₂ : ℝ := Real.sqrt (y ^ 2 + A)
  have hS₂_nn : 0 ≤ S₂ := Real.sqrt_nonneg _
  have hS₂_sq : S₂ ^ 2 = y ^ 2 + A := Real.sq_sqrt hyA
  have hy_le : y ≤ S₂ := le_sqrt_of_sq_le (by linarith)
  have hdy : 2 * d * y ≤ 2 * d * S₂ :=
    mul_le_mul_of_nonneg_left hy_le (by positivity)
  have hsq : (y + d) ^ 2 + A ≤ (d + S₂) ^ 2 := by
    calc (y + d) ^ 2 + A
        = (y ^ 2 + A) + 2 * d * y + d ^ 2 := by ring
      _ = S₂ ^ 2 + 2 * d * y + d ^ 2 := by rw [hS₂_sq]
      _ ≤ S₂ ^ 2 + 2 * d * S₂ + d ^ 2 := by linarith
      _ = (d + S₂) ^ 2 := by ring
  have hsqrt : Real.sqrt ((y + d) ^ 2 + A) ≤ d + S₂ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hxd : x₂ - x₁ = d := rfl
  linarith

/-- Deterministic asymptotic expansion at degree `n / 2 + γ n`: for any error sequence `γ : ℕ → ℝ`
with `γ =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))`, the normalized bound
`hatUpperBoundReal (n : ℝ) ((n : ℝ) / 2 + γ n) / (n : ℝ)` converges to `(1 + Real.sqrt 5) / 4`. -/
theorem tendsto_hatUpperBoundReal_half_add_div {γ : ℕ → ℝ}
    (hγ : γ =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Filter.Tendsto
      (fun n : ℕ ↦ hatUpperBoundReal (n : ℝ) ((n : ℝ) / 2 + γ n) / (n : ℝ))
      Filter.atTop (nhds ((1 + Real.sqrt 5) / 4)) := by
  let r : ℕ → ℝ := fun n ↦ γ n / (n : ℝ)
  let u : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  let Q : ℕ → ℝ := fun n ↦
    5 / 4 - r n + r n ^ 2 - 4 * u n + 4 * r n * u n + 4 * u n ^ 2
  have hr : Tendsto r atTop (nhds 0) := hγ.tendsto_div_nhds_zero
  have hu : Tendsto u atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hQ : Tendsto Q atTop (nhds (5 / 4)) := by
    have hlim : Tendsto Q atTop
        (nhds (5 / 4 - 0 + 0 ^ 2 - 4 * 0 + 4 * 0 * 0 + 4 * 0 ^ 2)) :=
      (((((tendsto_const_nhds.sub hr).add (hr.pow 2)).sub (hu.const_mul 4)).add
        ((hr.const_mul 4).mul hu)).add ((hu.pow 2).const_mul 4))
    simpa using hlim
  have hsqrtQ : Tendsto (fun n ↦ Real.sqrt (Q n)) atTop (nhds (Real.sqrt 5 / 2)) := by
    have hsqrt54 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5) 4,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← hsqrt54]
    exact (Real.continuous_sqrt.tendsto (5 / 4)).comp hQ
  have hcomb : Tendsto (fun n ↦ u n + (1 / 2 + r n) / 2 + Real.sqrt (Q n) / 2)
      atTop (nhds ((1 + Real.sqrt 5) / 4)) := by
    have hlim :=
      (hu.add ((tendsto_const_nhds (x := (1 / 2 : ℝ)).add hr).div_const 2)).add
        (hsqrtQ.div_const 2)
    have hval : (0 : ℝ) + (1 / 2 + 0) / 2 + (Real.sqrt 5 / 2) / 2 = (1 + Real.sqrt 5) / 4 := by
      ring
    rwa [hval] at hlim
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrad : (((n : ℝ) / 2 + γ n + 2) ^ 2 +
      2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * ((n : ℝ) / 2 + γ n))) =
      (n : ℝ) ^ 2 * Q n := by
    dsimp only [Q, r, u]
    field_simp [hn_ne]
    ring
  rw [hatUpperBoundReal_def, hrad, Real.sqrt_mul (sq_nonneg (n : ℝ)) (Q n),
    Real.sqrt_sq hn_pos.le]
  dsimp only [r, u]
  field_simp [hn_ne]

end RealUpperBound

/-! ### 2. High-Probability Maximum-Degree Concentration in $G(\mathrm{Fin}\,n, 1/2)$ -/

section MaxDegreeConcentration

private lemma tendsto_fourthRoot_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  by_cases hb : b ≤ 0
  · refine Eventually.of_forall fun n ↦ hb.trans (Real.sqrt_nonneg _)
  · push Not at hb
    filter_upwards [eventually_ge_atTop ⌈b ^ 4⌉₊] with n hn
    have hb4 : b ^ 4 ≤ (n : ℝ) := (Nat.le_ceil (b ^ 4)).trans (by exact_mod_cast hn)
    have hb2_sq : (b ^ 2) ^ 2 ≤ (n : ℝ) := by nlinarith [hb4]
    have hb2 : b ^ 2 ≤ Real.sqrt (n : ℝ) := le_sqrt_of_sq_le hb2_sq
    exact le_sqrt_of_sq_le hb2

private lemma tendsto_two_mul_sqrt_mul_log_div_nhds_zero :
    Tendsto (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_fourthRoot_natCast_atTop
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set y : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hy2 : y ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hy4 : y ^ 4 = (n : ℝ) := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hy2]
        _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hy_ge1 : 1 ≤ y := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := le_sqrt_of_sq_le (by linarith)
      exact le_sqrt_of_sq_le (by linarith)
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
    have hlog_y : Real.log y ≤ y := by
      have hexp := Real.add_one_le_exp (Real.log y)
      rw [Real.exp_log hy_pos] at hexp
      linarith
    have hlog_n : Real.log (n : ℝ) ≤ 4 * y := by
      rw [← hy4, Real.log_pow]
      push_cast
      linarith
    have hy56 : y ^ 5 ≤ y ^ 6 := by
      have hdiff : y ^ 6 - y ^ 5 = y ^ 5 * (y - 1) := by ring
      have hsub : 0 ≤ y - 1 := sub_nonneg.mpr hy_ge1
      have hprod : 0 ≤ y ^ 5 * (y - 1) := mul_nonneg (pow_nonneg hy_nn 5) hsub
      linarith
    have hprod_le : (n : ℝ) * Real.log (n : ℝ) ≤ (2 * y ^ 3) ^ 2 := by
      calc (n : ℝ) * Real.log (n : ℝ)
          ≤ (n : ℝ) * (4 * y) := mul_le_mul_of_nonneg_left hlog_n hn_pos.le
        _ = 4 * y ^ 5 := by rw [← hy4]; ring
        _ ≤ 4 * y ^ 6 := by linarith
        _ = (2 * y ^ 3) ^ 2 := by ring
    have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * y ^ 3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
    calc 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)
        ≤ 2 * (2 * y ^ 3) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = 4 / y := by
          rw [← hy4]
          field_simp [hy_pos.ne']
          ring

/-- The sublinear degree-deviation sequence `n ↦ 2 * Real.sqrt (n * Real.log n)` is `o(n)` as
`n → ∞`. -/
theorem isLittleO_two_mul_sqrt_mul_log :
    (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine isLittleO_of_tendsto' ?_ tendsto_two_mul_sqrt_mul_log_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 h0
  exfalso
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact hn_pos.ne' h0

/-- Multiplicative Chernoff concentration for the maximum degree of the fair binomial random graph
$G(\mathrm{Fin}\,n, 1/2)$: with probability tending to `1` as `n → ∞`, every vertex has degree at
most `n / 2 + 2 * Real.sqrt (n * Real.log n)`. -/
theorem tendsto_binomialRandom_half_maxDegree_le :
    Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) |
            (by classical exact (G.maxDegree : ℝ)) ≤
              (n : ℝ) / 2 + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let γ : ℕ → ℝ := fun n ↦ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) | (G.maxDegree : ℝ) ≤ (n : ℝ) / 2 + γ n}
  have hbad : Tendsto (fun n : ℕ ↦ (G(Fin n, half)).real (A n)ᶜ) atTop (nhds 0) := by
    have hsmall : ∀ᶠ n : ℕ in atTop, γ n / (n : ℝ) < 3 / 4 :=
      (tendsto_order.mp tendsto_two_mul_sqrt_mul_log_div_nhds_zero).2 (3 / 4) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall] with n hn2 hγn
    have hn1 : 1 ≤ n := by omega
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    set μ : ℝ := ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * (half : ℝ)
    have hμ_eq : μ = ((n : ℝ) - 1) / 2 := by
      dsimp only [μ, half]
      rw [Fintype.card_fin, Nat.cast_sub hn1, Nat.cast_one]
      ring
    have hμ_lo : (n : ℝ) / 4 ≤ μ := by linarith
    have hμ_hi : μ ≤ (n : ℝ) / 2 := by linarith
    have hμ_pos : 0 < μ := by linarith
    have hγ_nn : 0 ≤ γ n := by positivity
    set δ : ℝ := γ n / μ
    have hδ_nn : 0 ≤ δ := div_nonneg hγ_nn hμ_pos.le
    have hγ_le : γ n ≤ 3 / 4 * (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hγn
      linarith
    have hδ_le3 : δ ≤ 3 := (div_le_iff₀ hμ_pos).mpr (by linarith)
    have hthresh : (1 + δ) * μ ≤ (n : ℝ) / 2 + γ n := by
      have hmul : δ * μ = γ n := div_mul_cancel₀ (γ n) hμ_pos.ne'
      linarith
    have hsub : (A n)ᶜ ⊆ {G : SimpleGraph (Fin n) | (1 + δ) * μ ≤ (G.maxDegree : ℝ)} := by
      intro G hG
      have hgt : (n : ℝ) / 2 + γ n < (G.maxDegree : ℝ) := not_le.mp hG
      exact hthresh.trans hgt.le
    have hchern := SimpleGraph.binomialRandom_real_maxDegree_ge_le_exp (V := Fin n) half hδ_nn
    have hprob_le : (G(Fin n, half)).real (A n)ᶜ ≤
        (n : ℝ) * Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) := by
      simpa only [Fintype.card_fin, μ] using
        (measureReal_mono hsub (measure_ne_top _ _)).trans hchern
    have hγ_sq : (γ n) ^ 2 = 4 * (n : ℝ) * Real.log (n : ℝ) := by
      dsimp only [γ]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)]
      ring
    have hnum_eq : μ * δ ^ 2 / (2 + 2 * δ / 3) =
        (4 * (n : ℝ) * Real.log (n : ℝ)) / (μ * (2 + 2 * δ / 3)) := by
      have h1 : μ * δ ^ 2 = (γ n) ^ 2 / μ := by
        dsimp only [δ]
        field_simp [hμ_pos.ne']
      rw [h1, hγ_sq, div_div]
    have hden_pos : 0 < μ * (2 + 2 * δ / 3) := by positivity
    have hden_le : μ * (2 + 2 * δ / 3) ≤ 2 * (n : ℝ) := by nlinarith
    have hquot_ge : 2 * Real.log (n : ℝ) ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) := by
      rw [hnum_eq, le_div_iff₀ hden_pos]
      have hmul :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_nn)
      linarith
    have hexp_le : Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) ≤
        Real.exp (-(2 * Real.log (n : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg : -μ * δ ^ 2 / (2 + 2 * δ / 3) = -(μ * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
      linarith
    have hexp_eval : (n : ℝ) * Real.exp (-(2 * Real.log (n : ℝ))) = 1 / (n : ℝ) := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
        norm_num, Real.exp_nat_mul, Real.exp_log hn_pos]
      field_simp [hn_pos.ne']
    calc (G(Fin n, half)).real (A n)ᶜ
        ≤ (n : ℝ) * Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) := hprob_le
      _ ≤ (n : ℝ) * Real.exp (-(2 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le hn_pos.le
      _ = 1 / (n : ℝ) := hexp_eval
  have hcompl : ∀ n : ℕ, (G(Fin n, half)).real (A n) = 1 - (G(Fin n, half)).real (A n)ᶜ :=
    fun n ↦ by
      rw [← compl_compl (A n), probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
        compl_compl]
  change Tendsto (fun n : ℕ ↦ (G(Fin n, half)).real (A n)) atTop (nhds 1)
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hbad

end MaxDegreeConcentration

/-! ### 3. High-Probability and Almost-All Hat Guessing Bounds for $G(\mathrm{Fin}\,n, 1/2)$ -/

section RandomGraphHatBound

private lemma edgeSet_ncard_le_choose_two_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  have htop : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard = n.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
      Fintype.card_fin]
  rw [← htop]
  exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)

/-- At `p = 1 / 2`, the probability of `{G : SimpleGraph (Fin n) | P G}` under Mathlib's binomial
random graph measure `G(Fin n, 1/2)` equals the uniform labeled-graph ratio
`SimpleGraph.labeledGraphCount P n / 2 ^ n.choose 2`. -/
theorem binomialRandom_half_real_setOf (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real {G : SimpleGraph (Fin n) | P G} =
      (SimpleGraph.labeledGraphCount P n : ℝ) / (2 : ℝ) ^ n.choose 2 := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | P G}
  change (G(Fin n, half)).real A = _
  rw [← integral_indicator_one (Set.toFinite A).measurableSet,
    SimpleGraph.integral_binomialRandom_eq_sum]
  have hsing : ∀ G₀ : SimpleGraph (Fin n),
      (G(Fin n, half)).real {G₀} = ((2 : ℝ) ^ n.choose 2)⁻¹ := fun G₀ ↦ by
    rw [SimpleGraph.binomialRandom_real_singleton, Fintype.card_fin]
    have hm : G₀.edgeSet.ncard ≤ n.choose 2 := edgeSet_ncard_le_choose_two_fin G₀
    rw [show (half : ℝ) = (2 : ℝ)⁻¹ by norm_num [half],
      show 1 - ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, ← pow_add, Nat.add_sub_of_le hm, inv_pow]
  simp_rw [hsing, ← Finset.mul_sum]
  have hsum : (∑ G : SimpleGraph (Fin n), A.indicator (1 : SimpleGraph (Fin n) → ℝ) G) =
      (SimpleGraph.labeledGraphCount P n : ℝ) := by
    have hind : ∀ G : SimpleGraph (Fin n),
        A.indicator (1 : SimpleGraph (Fin n) → ℝ) G = if P G then 1 else 0 := fun G ↦ by
      by_cases hG : P G <;> simp [A, hG]
    simp_rw [hind]
    rw [Finset.sum_boole, SimpleGraph.labeledGraphCount_def, ← Fintype.card_eq_nat_card,
      Fintype.card_subtype]
  rw [hsum, inv_mul_eq_div]

private lemma hatGuessingNumber_le_hatUpperBoundReal_of_maxDegree_le {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) {x : ℝ} (hx : (by classical exact (G.maxDegree : ℝ)) ≤ x) :
    (G.hatGuessingNumber : ℝ) ≤ hatUpperBoundReal (n : ℝ) x := by
  classical
  have hmain : (G.hatGuessingNumber : ℝ) ≤ hatUpperBound n G.maxDegree := by
    simpa only [Fintype.card_fin] using hatGuessingNumber_le_hatUpperBound G
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hmain.trans ((hatUpperBoundReal_natCast n G.maxDegree).symm.trans_le
    (hatUpperBoundReal_mono_right hn_real hx))

/-- Explicit `o(1)` high-probability hat-guessing upper bound for $G(\mathrm{Fin}\,n, 1/2)$: there
exists `ψ : ℕ → ℝ` with `ψ =o[Filter.atTop] 1` such that
`(G.hatGuessingNumber : ℝ) ≤ (1 + ψ n) * ((1 + Real.sqrt 5) / 4) * n` holds with probability
tending to `1` as `n → ∞`. -/
theorem exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le :
    ∃ ψ : ℕ → ℝ, ψ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
            {G : SimpleGraph (Fin n) |
              (G.hatGuessingNumber : ℝ) ≤
                (1 + ψ n) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)})
        Filter.atTop (nhds 1) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let c : ℝ := (1 + Real.sqrt 5) / 4
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  let γ : ℕ → ℝ := fun n ↦ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  let ψ : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else (hatUpperBoundReal (n : ℝ) ((n : ℝ) / 2 + γ n) / (n : ℝ)) / c - 1
  have hψ_tendsto : Tendsto ψ atTop (nhds 0) := by
    have hdiv :=
      ((tendsto_hatUpperBoundReal_half_add_div isLittleO_two_mul_sqrt_mul_log).div_const c).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    rw [div_self hc_pos.ne', sub_self] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn0 : n ≠ 0 := by omega
    simp only [ψ, hn0, ↓reduceIte, γ]
  have hψ_littleO : ψ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr hψ_tendsto
  refine ⟨ψ, hψ_littleO, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_binomialRandom_half_maxDegree_le tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hbound := hatGuessingNumber_le_hatUpperBoundReal_of_maxDegree_le hn2 G hG
  have hrhs : (1 + ψ n) * c * (n : ℝ) =
      hatUpperBoundReal (n : ℝ) ((n : ℝ) / 2 + γ n) := by
    simp only [ψ, hn0, ↓reduceIte]
    field_simp [hc_pos.ne', hn_ne]
    ring
  change (G.hatGuessingNumber : ℝ) ≤ (1 + ψ n) * c * (n : ℝ)
  rwa [hrhs]

/-- High-probability asymptotic upper bound for the hat guessing number of the fair binomial random
graph $G(\mathrm{Fin}\,n, 1/2)$: for every `ε > 0`,
`P(HG(G) ≤ (1 + ε) * ((1 + √5) / 4) * n) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_half_hatGuessingNumber_le {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) |
            (G.hatGuessingNumber : ℝ) ≤
              (1 + ε) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)})
      Filter.atTop (nhds 1) := by
  obtain ⟨ψ, hψ_o, hψ_prob⟩ := exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le
  have hψ_tendsto : Tendsto ψ atTop (nhds 0) := (isLittleO_one_iff ℝ).mp hψ_o
  have hψ_lt : ∀ᶠ n : ℕ in atTop, ψ n < ε := (tendsto_order.mp hψ_tendsto).2 ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hψ_prob tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp))
  filter_upwards [hψ_lt] with n hn
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  change (G.hatGuessingNumber : ℝ) ≤ (1 + ψ n) * ((1 + Real.sqrt 5) / 4) * (n : ℝ) at hG
  change (G.hatGuessingNumber : ℝ) ≤ (1 + ε) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)
  have hc_nn : 0 ≤ ((1 + Real.sqrt 5) / 4) * (n : ℝ) := by positivity
  have hmul : (1 + ψ n) * (((1 + Real.sqrt 5) / 4) * (n : ℝ)) ≤
      (1 + ε) * (((1 + Real.sqrt 5) / 4) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc_nn
  linarith

/-- Uniform labeled-graph asymptotic density version: for every `ε > 0`, almost all labeled simple
graphs on `Fin n` satisfy `HG(G) ≤ (1 + ε) * ((1 + √5) / 4) * n`. -/
theorem almostAll_hatGuessingNumber_le {ε : ℝ} (hε : 0 < ε) :
    SimpleGraph.AlmostAll
      (fun {n} (G : SimpleGraph (Fin n)) ↦
        (G.hatGuessingNumber : ℝ) ≤
          (1 + ε) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)) := by
  rw [SimpleGraph.almostAll_iff]
  refine (tendsto_binomialRandom_half_hatGuessingNumber_le hε).congr fun n ↦ ?_
  exact binomialRandom_half_real_setOf
    (fun {n} (G : SimpleGraph (Fin n)) ↦
      (G.hatGuessingNumber : ℝ) ≤ (1 + ε) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)) n

/-- Equivalent high-probability formulation under `ProbabilityTheory.erdosRenyiMeasure` at
`p = 1 / 2`: for every `ε > 0`, the probability of
`HG(G) ≤ (1 + ε) * ((1 + √5) / 4) * n` tends to `1` as `n → ∞`. -/
theorem tendsto_erdosRenyiMeasure_half_hatGuessingNumber_le {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
          {G : SimpleGraph (Fin n) |
            (G.hatGuessingNumber : ℝ) ≤
              (1 + ε) * ((1 + Real.sqrt 5) / 4) * (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hall := SimpleGraph.almostAll_iff.mp (almostAll_hatGuessingNumber_le hε)
  exact hall.congr fun n ↦ (ProbabilityTheory.erdosRenyiMeasure_half_real _ n).symm

end RandomGraphHatBound

/-! ### 4. Numerical Enclosure of `(1 + √5) / 4 ~ 0.809` and `0.81 * n` Consequences -/

section NumericalEnclosure

/-- Sharp three-decimal rational enclosure of the asymptotic random-graph hat-guessing constant:
`0.809 < (1 + Real.sqrt 5) / 4 < 0.810`. -/
theorem goldenHalf_bounds :
    (809 / 1000 : ℝ) < (1 + Real.sqrt 5) / 4 ∧
      (1 + Real.sqrt 5) / 4 < (810 / 1000 : ℝ) := by
  have hlo : (559 / 250 : ℝ) < Real.sqrt 5 := by
    have hsq : (559 / 250 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    by_contra! hge
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg 5) hge 2
    linarith
  have hhi : Real.sqrt 5 < (56 / 25 : ℝ) := by
    have hsq : (Real.sqrt 5) ^ 2 < (56 / 25 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    by_contra! hge
    have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 56 / 25) hge 2
    linarith
  constructor <;> linarith

/-- Explicit numerical high-probability upper bound: under $G(\mathrm{Fin}\,n, 1/2)$,
`P(HG(G) ≤ (81 / 100) * n) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_half_hatGuessingNumber_le_eightyOne_hundredths :
    Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) |
            (G.hatGuessingNumber : ℝ) ≤ (81 / 100 : ℝ) * (n : ℝ)})
      Filter.atTop (nhds 1) := by
  set c : ℝ := (1 + Real.sqrt 5) / 4
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hc_lt : c < 81 / 100 := by
    dsimp only [c]
    linarith [goldenHalf_bounds.2]
  set ε : ℝ := (81 / 100) / c - 1
  have hε : 0 < ε := sub_pos.mpr ((one_lt_div hc_pos).mpr hc_lt)
  have hmul : (1 + ε) * c = 81 / 100 := by
    dsimp only [ε]
    field_simp [hc_pos.ne']
    ring
  simpa only [c, hmul] using tendsto_binomialRandom_half_hatGuessingNumber_le hε

/-- Explicit numerical labeled-graph density bound: almost all labeled simple graphs on `Fin n`
satisfy `HG(G) ≤ (81 / 100) * n`. -/
theorem almostAll_hatGuessingNumber_le_eightyOne_hundredths :
    SimpleGraph.AlmostAll
      (fun {n} (G : SimpleGraph (Fin n)) ↦
        (G.hatGuessingNumber : ℝ) ≤ (81 / 100 : ℝ) * (n : ℝ)) := by
  rw [SimpleGraph.almostAll_iff]
  refine tendsto_binomialRandom_half_hatGuessingNumber_le_eightyOne_hundredths.congr fun n ↦ ?_
  exact binomialRandom_half_real_setOf
    (fun {n} (G : SimpleGraph (Fin n)) ↦
      (G.hatGuessingNumber : ℝ) ≤ (81 / 100 : ℝ) * (n : ℝ)) n

end NumericalEnclosure

end Papers.arxiv_2607_07994

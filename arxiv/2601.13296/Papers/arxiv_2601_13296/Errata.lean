module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_13296.DigitDistribution

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Real.Irrational

/-!
# Source Clarifications and Counterexamples for `arXiv:2601.13296v1`

This module provides self-contained Lean 4 counterexamples on the genuine carriers of the
$\theta$-expansion dynamical system (`thetaGaussMap`, `thetaDigit`, `thetaCylinder1`, and
`thetaGaussMeasure`) documenting four minor points in
`RSL-2025.tex` (`arXiv:2601.13296v1`), all proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.erratum_irrational_terminating_expansion`: at $m = 2$,
  $\theta = 1 / \sqrt{2}$, the irrational point $x = \theta / 2 \in (0, \theta]$ satisfies
  $T_\theta(x) = 0$, $T_\theta^n(x) = 0$ for all $n \ge 1$, $\ell_1(x) = 4$, and
  $x = 1 / (4\theta)$, so the orbit terminates and no infinite $\theta$-expansion exists,
  confirming that the exact non-termination condition is $x / \theta \notin \mathbb{Q}$
  (cf. `Papers.arxiv_2601_13296.theta_expansion_of_irrational`).
- `Papers.arxiv_2601_13296.erratum_distortion_sum_unbounded`: at $m = 2$,
  $\theta = 1 / \sqrt{2}$, $\beta = 1 / \theta^2$, the single-term distortion sum
  $\theta (i + 1) \beta^{-1}$ is unbounded over admissible rank-1 cylinders $I_\theta(i)$
  ($i \ge 2$).
- `Papers.arxiv_2601_13296.erratum_converge_in_prob_not_ae`: for every $\theta > 0$, the
  typewriter sequence on $([0, \theta], \gamma_\theta)$ converges to $0$ in
  $\gamma_\theta$-measure yet diverges at every point of $[0, \theta]$, illustrating that
  convergence in measure alone does not yield almost-sure convergence.
- `Papers.arxiv_2601_13296.erratum_cov_denominator_three_halves`: for the regular norming
  sequence $a(n) = n^2$ satisfying $a(n) > 0$, $a(n)/n$ nondecreasing, and $\sum_{n \ge 1} 1/a(n)
  < \infty$, the strict reverse inequality $1 / a(2)^{3/2} < 1 / \sqrt{a(2) a(3)}$ holds at
  $p = 2, k = 1$.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 1.1 (`RSL-2025.tex:82-91`):
    `Papers.arxiv_2601_13296.erratum_irrational_terminating_expansion`.
  - Section 2.2 (`RSL-2025.tex:346-352`):
    `Papers.arxiv_2601_13296.erratum_distortion_sum_unbounded`.
  - Section 4 (`RSL-2025.tex:576-579`):
    `Papers.arxiv_2601_13296.erratum_converge_in_prob_not_ae`.
  - Section 5 (`RSL-2025.tex:774-775`):
    `Papers.arxiv_2601_13296.erratum_cov_denominator_three_halves`.

## Formalization Notes

This module supplies the four compiling counterexamples corresponding to Items 1–4 of
`README.md#formalization-notes` for `RSL-2025.tex`
(`arXiv:2601.13296v1`).
-/

public section

namespace Papers.arxiv_2601_13296

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Terminating $\theta$-Expansion at an Irrational Point -/

section TerminatingExpansion

/-- At $m = 2$ and $\theta = 1 / \sqrt{2}$, the point $x = \theta / 2 \in (0, \theta]$ is
irrational while all standing assumptions on $\theta$ hold, yet $T_\theta(x) = 0$, every
subsequent iterate $T_\theta^n(x)$ ($n \ge 1$) vanishes, $\ell_1(x) = 4$, and $x$ equals its
terminating length-$1$ convergent $1 / (4\theta)$, so the second digit
$\ell_2(x) = \lfloor 1 / (\theta T_\theta(x)) \rfloor$ is undefined. -/
theorem erratum_irrational_terminating_expansion :
    let θ : ℝ := 1 / Real.sqrt 2
    let x : ℝ := θ / 2
    (0 < θ ∧ θ < 1 ∧ Irrational θ ∧ θ ^ 2 = 1 / (2 : ℝ)) ∧
      (x ∈ Set.Ioc 0 θ ∧ Irrational x) ∧
      thetaGaussMap θ x = 0 ∧ (∀ n, 1 ≤ n → (thetaGaussMap θ)^[n] x = 0) ∧
      thetaDigit θ 1 x = 4 ∧ x = thetaFoldr θ (fun _ ↦ 4) 1 0 := by
  let θ : ℝ := 1 / Real.sqrt 2
  let x : ℝ := θ / 2
  have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_pos : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hsqrt)
  have hθ_lt : θ < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hθ_sq : θ ^ 2 = 1 / (2 : ℝ) := by
    dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hθ_irr : Irrational θ := by
    have hθ_inv : θ = (Real.sqrt 2)⁻¹ := one_div _
    rw [hθ_inv]; exact irrational_sqrt_two.inv
  have hx_mem : x ∈ Set.Ioc 0 θ := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hx_irr : Irrational x := by
    have hx_div : x = θ / ((2 : ℚ) : ℝ) := by norm_num [x]
    rw [hx_div]; exact hθ_irr.div_ratCast (by norm_num)
  have hθx : 1 / (θ * x) = 4 := by
    have hmul : θ * x = 1 / 4 := by dsimp only [x]; nlinarith [hθ_sq]
    rw [hmul]; norm_num
  have hmap : thetaGaussMap θ x = 0 := by
    rw [thetaGaussMap_eq_mul_fract hθ_pos.ne', hθx,
      show (4 : ℝ) = ((4 : ℤ) : ℝ) by norm_num, Int.fract_intCast, mul_zero]
  have hiter : ∀ n, 1 ≤ n → (thetaGaussMap θ)^[n] x = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_succ_apply, hmap, Function.iterate_fixed (thetaGaussMap_zero θ)]
  have hdig1 : thetaDigit θ 1 x = 4 := by
    rw [thetaDigit_one, hθx, show (4 : ℝ) = ((4 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
    rfl
  have hfold : x = thetaFoldr θ (fun _ ↦ 4) 1 0 := by
    rw [thetaFoldr_succ, thetaFoldr_zero, add_zero, Nat.cast_ofNat]
    have h4θ : θ * (4 : ℝ) ≠ 0 := by positivity
    dsimp only [x]
    rw [eq_div_iff h4θ]
    nlinarith [hθ_sq]
  exact ⟨⟨hθ_pos, hθ_lt, hθ_irr, hθ_sq⟩, ⟨hx_mem, hx_irr⟩, hmap, hiter, hdig1, hfold⟩

end TerminatingExpansion

/-! ### 2. Unboundedness of the Intermediate Distortion Sum -/

section DistortionSum

/-- At $m = 2$, $\theta = 1 / \sqrt{2}$, and $\beta = 1 / \theta^2$, the quantity
$\theta (i + 1) \beta^{-1}$ exceeds every real constant $C$ for some admissible rank-1 cylinder
digit $i \ge 2$ with nonempty cylinder $I_\theta(i) \subseteq (0, \theta]$. -/
theorem erratum_distortion_sum_unbounded :
    let θ : ℝ := 1 / Real.sqrt 2
    let β : ℝ := 1 / θ ^ 2
    (0 < θ ∧ θ < 1 ∧ θ ^ 2 = 1 / (2 : ℝ) ∧ 1 < β) ∧
      ∀ C : ℝ, ∃ i : ℕ, 2 ≤ i ∧ (thetaCylinder1 θ i).Nonempty ∧
        thetaCylinder1 θ i ⊆ Set.Ioc 0 θ ∧ C < θ * ((i : ℝ) + 1) * β⁻¹ := by
  let θ : ℝ := 1 / Real.sqrt 2
  let β : ℝ := 1 / θ ^ 2
  have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_pos : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hsqrt)
  have hθ_lt : θ < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hθ_sq : θ ^ 2 = 1 / (2 : ℝ) := by
    dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hβ_eq : β = 2 := by dsimp only [β]; rw [hθ_sq]; norm_num
  have hβ_gt : 1 < β := by rw [hβ_eq]; norm_num
  refine ⟨⟨hθ_pos, hθ_lt, hθ_sq, hβ_gt⟩, fun C ↦ ?_⟩
  have hc_pos : 0 < θ * β⁻¹ := mul_pos hθ_pos (inv_pos.mpr (zero_lt_one.trans hβ_gt))
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (θ * β⁻¹))
  refine ⟨N + 2, Nat.le_add_left 2 N, ?_, ?_, ?_⟩
  · refine ⟨1 / (θ * ((N + 2 : ℕ) : ℝ)), (mem_thetaCylinder1_iff θ (N + 2) _).mpr ⟨?_, le_rfl⟩⟩
    have hi_pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    exact div_lt_div_of_pos_left one_pos (mul_pos hθ_pos hi_pos) (by nlinarith)
  · rw [← iUnion_thetaCylinder1_eq_Ioc hθ_pos (by decide : 1 ≤ 2) hθ_sq]
    exact Set.subset_iUnion₂_of_subset (N + 2) (Nat.le_add_left 2 N) subset_rfl
  · have hC : C < (N : ℝ) * (θ * β⁻¹) := (div_lt_iff₀ hc_pos).mp hN
    have hN_lt : (N : ℝ) < ((N + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hmul : (N : ℝ) * (θ * β⁻¹) < (((N + 2 : ℕ) : ℝ) + 1) * (θ * β⁻¹) :=
      mul_lt_mul_of_pos_right hN_lt hc_pos
    calc C < (((N + 2 : ℕ) : ℝ) + 1) * (θ * β⁻¹) := hC.trans hmul
      _ = θ * (((N + 2 : ℕ) : ℝ) + 1) * β⁻¹ := by ring

end DistortionSum

/-! ### 3. Convergence in $\gamma_\theta$-Probability Without Almost-Sure Convergence -/

section TypewriterSequence

private noncomputable def typewriterInterval (θ : ℝ) (n : ℕ) : Set ℝ :=
  if n = 0 then ∅
  else
    let k := Nat.log 2 n
    let j := n - 2 ^ k
    Set.Icc ((j : ℝ) * θ / (2 : ℝ) ^ k) (((j : ℝ) + 1) * θ / (2 : ℝ) ^ k)

private noncomputable def typewriterFn (θ : ℝ) (n : ℕ) : ℝ → ℝ :=
  (typewriterInterval θ n).indicator fun _ ↦ (1 : ℝ)

private lemma measurableSet_typewriterInterval (θ : ℝ) (n : ℕ) :
    MeasurableSet (typewriterInterval θ n) := by
  by_cases hn : n = 0
  · simp [typewriterInterval, hn]
  · simp only [typewriterInterval, hn, ↓reduceIte]
    exact measurableSet_Icc

private lemma measurable_typewriterFn (θ : ℝ) (n : ℕ) : Measurable (typewriterFn θ n) :=
  measurable_const.indicator (measurableSet_typewriterInterval θ n)

private lemma thetaGaussMeasure_real_typewriterInterval_le {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (hn : 1 ≤ n) :
    (thetaGaussMeasure θ).real (typewriterInterval θ n) ≤
      (2 * θ ^ 2 / Real.log (1 + θ ^ 2)) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  set k := Nat.log 2 n
  set j := n - 2 ^ k
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h2pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hj_lt : j < 2 ^ k := by omega
  set a : ℝ := (j : ℝ) * θ / (2 : ℝ) ^ k
  set b : ℝ := ((j : ℝ) + 1) * θ / (2 : ℝ) ^ k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ha_nn : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hθ.le) h2k_pos.le
  have hb_le : b ≤ θ := by
    have hj1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    dsimp only [b]; rw [div_le_iff₀ h2k_pos, mul_comm θ]
    exact mul_le_mul_of_nonneg_right hj1 hθ.le
  have hsub : Set.Icc a b ⊆ Set.Icc 0 θ := fun _ hx ↦ ⟨ha_nn.trans hx.1, hx.2.trans hb_le⟩
  have hI : typewriterInterval θ n = Set.Icc a b := by simp [typewriterInterval, hn0, k, j, a, b]
  rw [hI, thetaGaussMeasure_real_apply hθ measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  let M : ℝ := θ / Real.log (1 + θ ^ 2)
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hdens_le : ∀ x ∈ Set.Icc a b, thetaGaussDensity θ x ≤ M := fun x hx ↦ by
    rw [thetaGaussDensity_def]
    have hx_nn : 0 ≤ x := ha_nn.trans hx.1
    exact div_le_div_of_nonneg_left hθ.le hlog_pos
      (le_mul_of_one_le_right hlog_pos.le (by nlinarith))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_le : ∫ x in Set.Icc a b, thetaGaussDensity θ x ≤ ∫ _ in Set.Icc a b, M :=
    setIntegral_mono_on ((integrableOn_thetaGaussDensity_Icc hθ).mono_set hsub) hint_const
      measurableSet_Icc hdens_le
  have hconst_eval : ∫ _ in Set.Icc a b, M = (θ / (2 : ℝ) ^ k) * M := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab,
      show b - a = θ / (2 : ℝ) ^ k by dsimp only [a, b]; ring]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have : n ≤ 2 * 2 ^ k := by omega
    exact_mod_cast this
  calc ∫ x in Set.Icc a b, thetaGaussDensity θ x
      ≤ (θ / (2 : ℝ) ^ k) * M := hint_le.trans_eq hconst_eval
    _ = (θ ^ 2 / Real.log (1 + θ ^ 2)) / (2 : ℝ) ^ k := by dsimp only [M]; ring
    _ = (2 * θ ^ 2 / Real.log (1 + θ ^ 2)) / (2 * (2 : ℝ) ^ k) := by
        field_simp [hlog_pos.ne', h2k_pos.ne']
    _ ≤ (2 * θ ^ 2 / Real.log (1 + θ ^ 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn_pos hn_le

private lemma exists_typewriterFn_eq_one {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ∈ Set.Icc 0 θ)
    (k : ℕ) : ∃ n : ℕ, 2 ^ k ≤ n ∧ typewriterFn θ n x = 1 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hj_ex : ∃ j : ℕ, j < 2 ^ k ∧
      x ∈ Set.Icc ((j : ℝ) * θ / (2 : ℝ) ^ k) (((j : ℝ) + 1) * θ / (2 : ℝ) ^ k) := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · refine ⟨2 ^ k - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) one_pos, ?_, ?_⟩
      · have hle : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.sub_le (2 ^ k) 1
        rw [div_le_iff₀ h2k_pos, mul_comm x]
        exact mul_le_mul_of_nonneg_right hle hθ.le
      · have heq : (((2 ^ k - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))
        rw [heq, mul_div_cancel_left₀ _ h2k_pos.ne']
    · set y : ℝ := x / θ * (2 : ℝ) ^ k
      have hy_nn : 0 ≤ y := by dsimp only [y]; positivity [hx.1]
      have hy_lt : y < (2 : ℝ) ^ k := by
        have h1 : x / θ < 1 := (div_lt_one hθ).mpr hlt
        dsimp only [y]; nlinarith
      have hyθ : y * θ = x * (2 : ℝ) ^ k := by dsimp only [y]; field_simp [hθ.ne']
      refine ⟨⌊y⌋₊, (Nat.floor_lt hy_nn).mpr (by exact_mod_cast hy_lt), ?_, ?_⟩
      · rw [div_le_iff₀ h2k_pos]
        have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hy_nn) hθ.le
        linarith
      · rw [le_div_iff₀ h2k_pos]
        have hmul := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le hθ.le
        linarith
  obtain ⟨j, hj_lt, hx_mem⟩ := hj_ex
  refine ⟨2 ^ k + j, Nat.le_add_right _ _, ?_⟩
  have hn0 : 2 ^ k + j ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  have h2pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hlog : Nat.log 2 (2 ^ k + j) = k :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, hn0⟩)).mpr ⟨Nat.le_add_right _ _, by omega⟩
  have hmem : x ∈ typewriterInterval θ (2 ^ k + j) := by
    simp only [typewriterInterval, hn0, ↓reduceIte, hlog, Nat.add_sub_cancel_left]
    exact hx_mem
  exact Set.indicator_of_mem hmem _

/-- For every $\theta > 0$, there exists a sequence of measurable functions on
$([0, \theta], \gamma_\theta)$ that converges to $0$ in $\gamma_\theta$-probability yet fails to
converge to $0$ at every point of $[0, \theta]$ (hence fails to converge $\gamma_\theta$-a.e.). -/
theorem erratum_converge_in_prob_not_ae {θ : ℝ} (hθ : 0 < θ) :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Measurable (f n)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | ε < |f n x|})
          atTop (𝓝 0)) ∧
      (∀ x ∈ Set.Icc 0 θ, ¬ Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      ¬ (∀ᵐ x ∂(thetaGaussMeasure θ), Tendsto (fun n ↦ f n x) atTop (𝓝 0)) := by
  have hprob : IsProbabilityMeasure (thetaGaussMeasure θ) :=
    isProbabilityMeasure_thetaGaussMeasure hθ
  have hdiv : ∀ x ∈ Set.Icc 0 θ, ¬ Tendsto (fun n ↦ typewriterFn θ n x) atTop (𝓝 0) := by
    intro x hx ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨n, h2n, hfn⟩ := exists_typewriterFn_eq_one hθ hx N
    have hlt := hN n (Nat.lt_two_pow_self.le.trans h2n)
    linarith
  refine ⟨typewriterFn θ, measurable_typewriterFn θ, ?_, hdiv, ?_⟩
  · intro ε hε
    have hupper : Tendsto (fun n : ℕ ↦ (2 * θ ^ 2 / Real.log (1 + θ ^ 2)) / (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hsub : {x ∈ Set.Icc 0 θ | ε < |typewriterFn θ n x|} ⊆ typewriterInterval θ n := by
      intro x hx
      by_contra hnot
      have hgt := hx.2
      rw [typewriterFn, Set.indicator_of_notMem hnot _, abs_zero] at hgt
      linarith
    exact (measureReal_mono hsub).trans (thetaGaussMeasure_real_typewriterInterval_le hθ hn)
  · intro hae
    have hIcc : ∀ᵐ x ∂(thetaGaussMeasure θ), x ∈ Set.Icc 0 θ :=
      ae_iff.mpr (thetaGaussMeasure_compl_Icc θ)
    have hfalse : ∀ᵐ x ∂(thetaGaussMeasure θ), False := by
      filter_upwards [hIcc, hae] with x hx ht using hdiv x hx ht
    have huniv : thetaGaussMeasure θ Set.univ = 0 := by simpa using ae_iff.mp hfalse
    rw [measure_univ] at huniv
    exact one_ne_zero huniv

end TypewriterSequence

/-! ### 4. Exponent in the Covariance Denominator Bound -/

section CovarianceDenominator

/-- For the regular norming sequence $a(n) = n^2$, we have $a(n) > 0$ for $n \ge 1$, $a(n) / n$
nondecreasing on $\{n \ge 1\}$, and $\sum_{n \ge 1} 1 / a(n) < \infty$, yet at $p = 2, k = 1$,
$1 / a(2)^{3/2} < 1 / \sqrt{a(2) a(3)}$. -/
theorem erratum_cov_denominator_three_halves :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n} ∧
      Summable (fun n : ℕ ↦ 1 / a (n + 1)) ∧
      1 / (a 2) ^ (3 / 2 : ℝ) < 1 / Real.sqrt (a 2 * a (2 + 1)) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [a]; positivity
  · intro m hm n hn hmn
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    dsimp only [a]
    rw [sq, mul_div_cancel_right₀ _ hm0, sq, mul_div_cancel_right₀ _ hn0]
    exact_mod_cast hmn
  · have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa only [a, one_div] using (summable_nat_add_iff 1).mpr h2
  · have h4 : (((2 : ℕ) : ℝ) ^ 2) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (((2 : ℕ) : ℝ) ^ 2) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    have h36 : Real.sqrt (((2 : ℕ) : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ 2) = 6 := by
      rw [show ((2 : ℕ) : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ 2 = 6 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    dsimp only [a]
    rw [h4, h36]
    norm_num

end CovarianceDenominator

end Papers.arxiv_2601_13296

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.Asymptotics.ControlledSlowVariation
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

/-!
# Hardy–Littlewood Tauberian Theorem for Power Series

This module formalizes the Hardy–Littlewood power-series Tauberian theorem used in the study of
the moments of the range of once-reinforced random walk on the half-line, proved under standard
Lean axioms by specializing the discrete Hardy–Littlewood–Karamata Tauberian theory in
`PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood` and
`PaperLib.Analysis.Asymptotics.ControlledSlowVariation` to the constant slowly varying function
$L \equiv 1$ (and handling the degenerate $A = 0$ case directly).

## Main declarations

- `Papers.«arxiv-2602.10721».tauberian_hardyLittlewood_partialSum`:
  if $a_n \ge 0$ for $n \ge 1$, $\sum_{n=1}^\infty a_n x^n$ converges for $|x| < 1$, and
  $\sum_{n=1}^\infty a_n x^n \sim A / (1 - x)^\alpha$ as $x \uparrow 1$ with $\alpha, A \ge 0$,
  then $\sum_{k=1}^n a_k \sim \frac{A}{\Gamma(\alpha + 1)} n^\alpha$ as $n \to \infty$.
- `Papers.«arxiv-2602.10721».tauberian_hardyLittlewood_monotone`:
  under the same hypotheses with $\alpha > 1$ and $a_n$ nondecreasing for $n \ge 1$,
  $a_n \sim \frac{A \alpha}{\Gamma(\alpha + 1)} n^{\alpha - 1}$ as $n \to \infty$.
- `Papers.«arxiv-2602.10721».tauberian_hardyLittlewood`:
  combined statement packaging both conclusions.

## Source correspondence

Corresponds to `Hu-Ma-Song-Wang-3-6-1.tex` (`arXiv:2602.10721v2`), Section 2.1 (Theorem 2.1):
- `\label{thm-3.1}` (partial-sum asymptotic):
  `Papers.arxiv_2602_10721.tauberian_hardyLittlewood_partialSum`.
- `\label{thm-3.1}`, `(2.2)` (source label `\eqref{3.2-a}`, monotone term asymptotic):
  `Papers.arxiv_2602_10721.tauberian_hardyLittlewood_monotone`.
- `\label{thm-3.1}` (full statement):
  `Papers.arxiv_2602_10721.tauberian_hardyLittlewood`.
-/

public section

open Filter Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2602_10721

private def shiftSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a n

private lemma shiftSeq_succ (a : ℕ → ℝ) (n : ℕ) : shiftSeq a (n + 1) = a (n + 1) := by
  simp [shiftSeq]

private lemma shiftSeq_of_one_le {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) : shiftSeq a n = a n := by
  simp [shiftSeq, show n ≠ 0 by omega]

private lemma shiftSeq_nonneg {a : ℕ → ℝ} (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n) (n : ℕ) :
    0 ≤ shiftSeq a n := by
  rcases n with _ | n
  · simp [shiftSeq]
  · simp [shiftSeq, ha0 (n + 1) (Nat.succ_pos n)]

private lemma summable_shiftSeq_mul_pow {a : ℕ → ℝ} {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1))) :
    Summable (fun n : ℕ ↦ shiftSeq a n * x ^ n) := by
  rw [← summable_nat_add_iff 1]
  simpa [shiftSeq] using hsum

private lemma tsum_shiftSeq_mul_pow {a : ℕ → ℝ} {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1))) :
    ∑' n : ℕ, shiftSeq a n * x ^ n = ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
  rw [(summable_shiftSeq_mul_pow hsum).tsum_eq_zero_add]
  simp [shiftSeq]

private lemma sum_range_succ_shiftSeq (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), shiftSeq a k = ∑ k ∈ Finset.Icc 1 n, a k := by
  induction n with
  | zero => simp [shiftSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n), shiftSeq_succ]

private lemma eq_zero_of_isEquivalent_zero_div {a : ℕ → ℝ} {α : ℝ}
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hsum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)))
    (heq : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1]
      (fun x ↦ (0 : ℝ) / (1 - x) ^ α)) :
    ∀ n, 1 ≤ n → a n = 0 := by
  have heq0 : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1] (0 : ℝ → ℝ) :=
    heq.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ zero_div _))
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∑' n : ℕ, a (n + 1) * x ^ (n + 1) = 0 :=
    Asymptotics.isEquivalent_zero_iff_eventually_zero.mp heq0
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  obtain ⟨x, hx_eq, hx_mem⟩ := (hev.and hIoo).exists
  have hs : Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)) :=
    hsum x (abs_lt.mpr ⟨by linarith [hx_mem.1], hx_mem.2⟩)
  have hnn : ∀ n : ℕ, 0 ≤ a (n + 1) * x ^ (n + 1) := fun n ↦
    mul_nonneg (ha0 (n + 1) (Nat.succ_pos n)) (pow_nonneg hx_mem.1.le _)
  have hterm : ∀ n : ℕ, a (n + 1) * x ^ (n + 1) = 0 := fun n ↦
    le_antisymm ((hs.le_tsum n fun j _ ↦ hnn j).trans hx_eq.le) (hnn n)
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (mul_eq_zero.mp (hterm k)).resolve_right (pow_ne_zero _ hx_mem.1.ne')

private lemma isEquivalent_natCast_add_one_rpow (α : ℝ) :
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α) ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  have hdiv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    push_cast
    field_simp [hn0]
  have hrpow : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ α) atTop (𝓝 (1 ^ α)) :=
    hdiv.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  refine Asymptotics.isEquivalent_of_tendsto_one
    (hrpow.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_))
  exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α

/-- Hardy–Littlewood power-series Tauberian theorem (partial-sum asymptotic): if
$a_n \ge 0$ for all $n \ge 1$, $\sum_{n=1}^\infty a_n x^n$ converges for $|x| < 1$, and
$\sum_{n=1}^\infty a_n x^n \sim A / (1 - x)^\alpha$ as $x \uparrow 1$ for some $\alpha, A \ge 0$,
then $\sum_{k=1}^n a_k \sim \frac{A}{\Gamma(\alpha + 1)} n^\alpha$ as $n \to \infty$. -/
theorem tauberian_hardyLittlewood_partialSum {a : ℕ → ℝ} {α A : ℝ}
    (hα : 0 ≤ α) (hA : 0 ≤ A) (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hsum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)))
    (heq : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1]
      (fun x ↦ A / (1 - x) ^ α)) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) ~[atTop]
      (fun n : ℕ ↦ (A / Real.Gamma (α + 1)) * (n : ℝ) ^ α) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hzero := eq_zero_of_isEquivalent_zero_div ha0 hsum heq
    refine EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_)
    have hsum_zero : ∑ k ∈ Finset.Icc 1 n, a k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_Icc.mp hk).1
    dsimp only
    rw [hsum_zero, zero_div, zero_mul]
  · have hL : Asymptotics.IsSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isSlowlyVarying_const zero_lt_one
    have hsum' : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ shiftSeq a n * r ^ n) :=
      fun r hr ↦ summable_shiftSeq_mul_pow
        (hsum r (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩))
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have heq' : (fun r : ℝ ↦ ∑' n : ℕ, shiftSeq a n * r ^ n) ~[𝓝[<] 1]
        (fun r : ℝ ↦ A * (1 - r) ^ (-α) * (fun _ : ℝ ↦ (1 : ℝ)) (1 - r)⁻¹) := by
      refine (heq.congr_left ?_).congr_right ?_
      · filter_upwards [hIoo] with r hr
        exact (tsum_shiftSeq_mul_pow (hsum r (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩))).symm
      · filter_upwards [hIoo] with r hr
        rw [Real.rpow_neg (sub_pos.mpr hr.2).le, ← div_eq_mul_inv, mul_one]
    have hrange := hL.isEquivalent_sum_range_of_isEquivalent_powerSeries measurable_const
      hα hA_pos (shiftSeq_nonneg ha0) hsum' heq'
    have hsucc := hrange.comp_tendsto (tendsto_add_atTop_nat 1)
    have hrhs : (fun n : ℕ ↦ (A / Real.Gamma (α + 1)) * ((n + 1 : ℕ) : ℝ) ^ α * 1) ~[atTop]
        (fun n : ℕ ↦ (A / Real.Gamma (α + 1)) * (n : ℝ) ^ α) := by
      have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ A / Real.Gamma (α + 1))).mul
        (isEquivalent_natCast_add_one_rpow α)
      exact (hmul.congr_left (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; ring)).congr_right
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply])
    exact (hsucc.congr_left (Eventually.of_forall fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [sum_range_succ_shiftSeq])).trans hrhs

/-- Hardy–Littlewood power-series Tauberian theorem (monotone density form): if $a_n \ge 0$ is
nondecreasing for $n \ge 1$, $\sum_{n=1}^\infty a_n x^n$ converges for $|x| < 1$, and
$\sum_{n=1}^\infty a_n x^n \sim A / (1 - x)^\alpha$ as $x \uparrow 1$ with $\alpha > 1$ and
$A \ge 0$, then $a_n \sim \frac{A \alpha}{\Gamma(\alpha + 1)} n^{\alpha - 1}$ as
$n \to \infty$. -/
theorem tauberian_hardyLittlewood_monotone {a : ℕ → ℝ} {α A : ℝ}
    (hα : 1 < α) (hA : 0 ≤ A) (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → a m ≤ a n)
    (hsum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)))
    (heq : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1]
      (fun x ↦ A / (1 - x) ^ α)) :
    a ~[atTop] (fun n : ℕ ↦ (A * α / Real.Gamma (α + 1)) * (n : ℝ) ^ (α - 1)) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hzero := eq_zero_of_isEquivalent_zero_div ha0 hsum heq
    refine EventuallyEq.isEquivalent ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [hzero n hn, zero_mul, zero_div, zero_mul]
  · have hα_pos : 0 < α := zero_lt_one.trans hα
    have hL : Asymptotics.IsSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isSlowlyVarying_const zero_lt_one
    have hmono' : ∀ m n, 1 ≤ m → m ≤ n → shiftSeq a m ≤ shiftSeq a n := by
      intro m n hm hmn
      rw [shiftSeq_of_one_le hm, shiftSeq_of_one_le (hm.trans hmn)]
      exact hmono m n hm hmn
    have hsumm_exp : ∀ s > 0, Summable (fun n : ℕ ↦ shiftSeq a n * Real.exp (-s * (n : ℝ))) := by
      intro s hs
      have hx : |Real.exp (-s)| < 1 :=
        abs_lt.mpr ⟨by linarith [Real.exp_pos (-s)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
      have hsumm := summable_shiftSeq_mul_pow (hsum (Real.exp (-s)) hx)
      refine hsumm.congr fun n ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-s)]
    have h_rmap : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.rexp.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    have h_exp_div : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hd : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) 1 0 :=
        (((hasDerivAt_neg' (0 : ℝ)).exp).neg).congr_deriv (by simp)
      refine hd.tendsto_slope_zero_right.congr' (eventually_mem_nhdsWithin.mono fun s _ ↦ ?_)
      dsimp only
      rw [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
      ring
    have h_pow : Tendsto (fun s : ℝ ↦ ((1 - Real.exp (-s)) / s) ^ (-α))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using h_exp_div.rpow_const (Or.inl one_ne_zero)
    have hrhs_eq : (fun s : ℝ ↦ A / (1 - Real.exp (-s)) ^ α) ~[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ A * s ^ (-α) * (fun _ : ℝ ↦ (1 : ℝ)) s⁻¹) := by
      refine Asymptotics.isEquivalent_of_tendsto_one (h_pow.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h1s : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
      dsimp only [Pi.div_apply]
      rw [Real.div_rpow h1s.le hs.le, Real.rpow_neg h1s.le, mul_one]
      field_simp [hA_pos.ne']
    have heq_exp : (fun s : ℝ ↦ ∑' n : ℕ, shiftSeq a n * Real.exp (-s * (n : ℝ))) ~[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ A * s ^ (-α) * (fun _ : ℝ ↦ (1 : ℝ)) s⁻¹) := by
      have hcomp := (heq.comp_tendsto h_rmap).trans hrhs_eq
      refine hcomp.congr_left ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hx : |Real.exp (-s)| < 1 :=
        abs_lt.mpr ⟨by linarith [Real.exp_pos (-s)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
      dsimp only [Function.comp_apply]
      rw [← tsum_shiftSeq_mul_pow (hsum (Real.exp (-s)) hx)]
      refine tsum_congr fun n ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-s)]
    have hres := hL.isEquivalent_of_tsum_exp_of_monotone (N₀ := 1) measurable_const hα_pos hA_pos
      (shiftSeq_nonneg ha0) (Or.inl hmono') hsumm_exp heq_exp
    have hΓ : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα_pos.ne'
    have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
    refine (hres.congr_left ((eventually_ge_atTop 1).mono fun n hn ↦
      shiftSeq_of_one_le hn)).congr_right (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [hΓ, mul_one]
    field_simp [hα_pos.ne', hΓ_pos.ne']

/-- Full Hardy–Littlewood power-series Tauberian theorem: partial-sum asymptotic for
$\alpha, A \ge 0$, together with the monotone term asymptotic when $\alpha > 1$ and $n \mapsto a_n$
is nondecreasing for $n \ge 1$. -/
theorem tauberian_hardyLittlewood {a : ℕ → ℝ} {α A : ℝ}
    (hα : 0 ≤ α) (hA : 0 ≤ A) (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hsum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)))
    (heq : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1]
      (fun x ↦ A / (1 - x) ^ α)) :
    ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) ~[atTop]
      (fun n : ℕ ↦ (A / Real.Gamma (α + 1)) * (n : ℝ) ^ α)) ∧
    (1 < α → (∀ m n, 1 ≤ m → m ≤ n → a m ≤ a n) →
      a ~[atTop] (fun n : ℕ ↦ (A * α / Real.Gamma (α + 1)) * (n : ℝ) ^ (α - 1))) :=
  ⟨tauberian_hardyLittlewood_partialSum hα hA ha0 hsum heq,
    fun hα1 hmono ↦ tauberian_hardyLittlewood_monotone hα1 hA ha0 hmono hsum heq⟩

end Papers.arxiv_2602_10721

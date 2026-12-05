module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2601_18599.AlphaAsymptotics
public import Papers.arxiv_2601_18599.CalculusBounds

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Limit Inferior of Adjacent Ratios and Resolution of the Heim–Neuhauser Conjecture

This module formalizes under standard Lean axioms the exact limit inferior formulas for the
adjacent second-difference ratios of the normalized d'Arcais coefficients $\alpha(n, k)$ and of the
two-dimensional d'Arcais numbers $A(2, n, k)$ at fixed small $k$ as $n \to \infty$, resolving the
Heim–Neuhauser log-concavity conjecture in the fixed-$k$, large-$n$ regime.

Specifically, we establish:

1. Stability of `Filter.liminf` along `Filter.atTop` under asymptotic equivalence with a positive
   scalar multiple of an eventually nonnegative bounded sequence, together with explicit eventual
   lower-bound, upper-bound, and coboundedness guards for the normalized log-concavity ratio
   $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ when $k \ge 2$.
2. The exact limit inferior evaluations for the normalized ratio
   $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$:
   - at $k = 2$,
     $$\liminf_{n \to \infty} \frac{\alpha(n, 2)^2}{\alpha(n, 1) \, \alpha(n, 3)} = 0;$$
   - for every integer $k \ge 3$,
     $$\liminf_{n \to \infty} \frac{\alpha(n, k)^2}{\alpha(n, k - 1) \, \alpha(n, k + 1)}
       = \frac{k}{k - 1} \cdot \frac{\zeta(2k + 2) \zeta(2k - 2)}{\zeta(2k)^2} \cdot
         \frac{\zeta(2k - 1)^2}{\zeta(2k - 3) \zeta(2k + 1)} > 1.$$
3. The exact factorial cancellation identity relating the unnormalized and normalized ratios for
   all $n \in \mathbb{N}$ and $k \ge 1$:
   $$\frac{A(2, n, k)^2}{A(2, n, k - 1) \, A(2, n, k + 1)}
     = \frac{k + 1}{k} \cdot \frac{\alpha(n, k)^2}{\alpha(n, k - 1) \, \alpha(n, k + 1)},$$
   together with eventual boundedness and coboundedness guards on the $A(2, n, k)$ ratio for
   $k \ge 2$.
4. Resolution of the Heim–Neuhauser log-concavity conjecture for $A(2, n, k)$ at fixed $k$:
   - Disproof at $k = 2$:
     $\liminf_{n \to \infty} A(2, n, 2)^2 / (A(2, n, 1) \, A(2, n, 3)) = 0$, so infinitely many
     $n$ satisfy $A(2, n, 2) / A(2, n, 1) < A(2, n, 3) / A(2, n, 2)$ and
     $A(2, n, 2)^2 < A(2, n, 1) \, A(2, n, 3)$, refuting universal log-concavity at $k = 2$.
   - Eventual strict log-concavity for every fixed $k \ge 3$:
     $\liminf_{n \to \infty} A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1)) > 1$, so for all
     sufficiently large $n$,
     $$\frac{A(2, n, k + 1)}{A(2, n, k)} < \frac{A(2, n, k)}{A(2, n, k - 1)}
       \quad \text{and} \quad
       A(2, n, k - 1) \, A(2, n, k + 1) < A(2, n, k)^2.$$
5. Concrete intended-domain specializations at $k = 3$ and small-$n$ strict log-concavity checks at
   $(n, k) = (3, 2)$, $(4, 2)$, and $(4, 3)$ illustrating that the $k = 2$ violation is genuinely
   asymptotic along highly composite integers rather than a small-$n$ boundary artifact.

## Main declarations

- `Papers.arxiv_2601_18599.isBoundedUnder_ge_alpha_sq_div`,
  `Papers.arxiv_2601_18599.isBoundedUnder_le_alpha_sq_div`,
  `Papers.arxiv_2601_18599.isCoboundedUnder_ge_alpha_sq_div`: boundedness and coboundedness
  guards for $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ when $k \ge 2$.
- `Papers.arxiv_2601_18599.liminf_alpha_sq_div_two`,
  `Papers.arxiv_2601_18599.liminf_alpha_sq_div_eq_alphaLiminfConst`,
  `Papers.arxiv_2601_18599.liminf_alpha_sq_div`,
  `Papers.arxiv_2601_18599.one_lt_liminf_alpha_sq_div`: exact `Filter.liminf` evaluations for
  $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ at $k = 2$ and $k \ge 3$, and strict
  inequality exceeding $1$ for $k \ge 3$.
- `Papers.arxiv_2601_18599.dArcais_sq_div_eq_mul_alpha_sq_div`,
  `Papers.arxiv_2601_18599.isBoundedUnder_ge_dArcais_sq_div`,
  `Papers.arxiv_2601_18599.isBoundedUnder_le_dArcais_sq_div`,
  `Papers.arxiv_2601_18599.isCoboundedUnder_ge_dArcais_sq_div`: exact $(k + 1)/k$ ratio relation
  between $A(2, n, k)$ and $\alpha(n, k)$, and `Filter.liminf` guards for $A(2, n, k)$.
- `Papers.arxiv_2601_18599.liminf_dArcais_sq_div_two`,
  `Papers.arxiv_2601_18599.frequently_dArcais_two_not_logConcave_div`,
  `Papers.arxiv_2601_18599.frequently_dArcais_two_sq_lt`,
  `Papers.arxiv_2601_18599.not_forall_dArcais_two_logConcave`: failure of the Heim–Neuhauser
  log-concavity inequality at $k = 2$ for infinitely many $n$.
- `Papers.arxiv_2601_18599.liminf_dArcais_sq_div`,
  `Papers.arxiv_2601_18599.one_lt_liminf_dArcais_sq_div`,
  `Papers.arxiv_2601_18599.eventually_dArcais_strict_logConcave_div`,
  `Papers.arxiv_2601_18599.eventually_dArcais_logConcave_div`,
  `Papers.arxiv_2601_18599.eventually_dArcais_strict_logConcave_mul`: eventual strict and weak
  log-concavity of $A(2, n, k)$ for every fixed $k \ge 3$ and all sufficiently large $n$.
- `Papers.arxiv_2601_18599.eventually_dArcais_three_strict_logConcave_mul`,
  `Papers.arxiv_2601_18599.dArcais_three_two_strict_logConcave_mul`,
  `Papers.arxiv_2601_18599.dArcais_four_three_strict_logConcave_mul`: concrete $k = 3$ and
  small-$n$ benchmarks.

## Source correspondence

Source file: `dArcaisSmall.tex`:

- Abstract (lines 101–103) and Section 1 (line 201): Heim–Neuhauser log-concavity conjecture
  $A(2, n, k) / A(2, n, k - 1) \ge A(2, n, k + 1) / A(2, n, k)$, its failure at $k = 2$, and its
  validity for $k = 3, 4, \dots$ when $n$ is sufficiently large.
- Section 2, `\label{cor:alpha}` and proof (lines 356–391): exact $\liminf_{n \to \infty}$ formulas
  for $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ at $k = 2$ and $k \ge 3$, and strict
  lower bound $> 1$ for $k \ge 3$.
- Appendix B, Remark B.2 (lines 816–821): factorial scaling identity relating the adjacent ratios
  of $A(2, n, k)$ and $\alpha(n, k)$ by $((k + 1)! (k - 1)!) / (k!)^2 = (k + 1) / k$, yielding
  $\liminf = 0$ at $k = 2$ and $\liminf > 1$ for $k \ge 3$.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2601_18599

/-! ### Private `Filter.liminf` helpers under positive asymptotic equivalence -/

private lemma liminf_const_mul_nonneg {w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop w)
    (hw_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop w) :
    Filter.liminf (fun n : ℕ ↦ c * w n) Filter.atTop = c * Filter.liminf w Filter.atTop :=
  (Monotone.map_liminf_of_continuousAt (F := Filter.atTop) (f := fun x : ℝ ↦ c * x)
    (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc) w
    (continuous_const.mul continuous_id).continuousAt hw_cobdd hw_ge).symm

private lemma isBoundedUnder_ge_const_mul_nonneg {w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop w) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ c * w n) := by
  rcases hw_ge with ⟨m, hm⟩
  rw [Filter.eventually_map] at hm
  exact ⟨c * m, Filter.eventually_map.mpr (hm.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc)⟩

private lemma isBoundedUnder_le_const_mul_nonneg {w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop w) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ c * w n) := by
  rcases hw_le with ⟨M, hM⟩
  rw [Filter.eventually_map] at hM
  exact ⟨c * M, Filter.eventually_map.mpr (hM.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc)⟩

private lemma eventually_mul_le_and_le_mul_of_isEquivalent {u w : ℕ → ℝ} {c ε : ℝ}
    (heq : u ~[Filter.atTop] fun n : ℕ ↦ c * w n) (hc : 0 < c)
    (hw_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ w n) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((1 - ε) * c) * w n ≤ u n ∧ u n ≤ ((1 + ε) * c) * w n := by
  have ho := (Asymptotics.isLittleO_iff.mp heq.isLittleO) hε
  filter_upwards [ho, hw_nn] with n hn hwn
  have hcw_nn : 0 ≤ c * w n := mul_nonneg hc.le hwn
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hcw_nn] at hn
  rcases abs_le.mp hn with ⟨hlow, hhigh⟩
  have hr1 : ((1 - ε) * c) * w n = c * w n - ε * (c * w n) := by ring
  have hr2 : ((1 + ε) * c) * w n = c * w n + ε * (c * w n) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma eventually_nonneg_of_isEquivalent_const_mul {u w : ℕ → ℝ} {c : ℝ}
    (heq : u ~[Filter.atTop] fun n : ℕ ↦ c * w n) (hc : 0 < c)
    (hw_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ w n) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n := by
  have hev := eventually_mul_le_and_le_mul_of_isEquivalent heq hc hw_nn
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hev, hw_nn] with n hn hwn
  have hpos : 0 ≤ ((1 - (1 / 2 : ℝ)) * c) * w n :=
    mul_nonneg (mul_nonneg (by norm_num) hc.le) hwn
  linarith [hn.1]

private lemma isBoundedUnder_ge_of_isEquivalent_const_mul {u w : ℕ → ℝ} {c : ℝ}
    (heq : u ~[Filter.atTop] fun n : ℕ ↦ c * w n) (hc : 0 < c)
    (hw_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ w n) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
  ⟨0, Filter.eventually_map.mpr (eventually_nonneg_of_isEquivalent_const_mul heq hc hw_nn)⟩

private lemma isBoundedUnder_le_of_isEquivalent_const_mul {u w : ℕ → ℝ} {c : ℝ}
    (heq : u ~[Filter.atTop] fun n : ℕ ↦ c * w n) (hc : 0 < c)
    (hw_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ w n)
    (hw_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop w) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
  rcases hw_le with ⟨M, hM⟩
  rw [Filter.eventually_map] at hM
  have hev := eventually_mul_le_and_le_mul_of_isEquivalent heq hc hw_nn
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨((1 + (1 / 2 : ℝ)) * c) * M, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hev, hM] with n hn hnM
  exact hn.2.trans (mul_le_mul_of_nonneg_left hnM (mul_nonneg (by norm_num) hc.le))

private lemma liminf_eq_const_mul_of_isEquivalent {u w : ℕ → ℝ} {c : ℝ}
    (heq : u ~[Filter.atTop] fun n : ℕ ↦ c * w n) (hc : 0 < c)
    (hw_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ w n)
    (hw_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop w)
    (hw_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop w) :
    Filter.liminf u Filter.atTop = c * Filter.liminf w Filter.atTop := by
  let L : ℝ := Filter.liminf w Filter.atTop
  have hw_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop w := hw_le.isCobounded_flip
  have hu_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    isBoundedUnder_ge_of_isEquivalent_const_mul heq hc hw_nn
  have hu_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    isBoundedUnder_le_of_isEquivalent_const_mul heq hc hw_nn hw_le
  have hu_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u := hu_le.isCobounded_flip
  have hL_nn : 0 ≤ L := le_liminf_of_le hw_cobdd hw_nn
  have hden_pos : 0 < c * L + 1 := by positivity
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (c * L + 1)
    have hε_pos : 0 < ε := div_pos hδ hden_pos
    have h1ε_nn : 0 ≤ (1 + ε) * c := mul_nonneg (by linarith) hc.le
    have hev_up : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ ((1 + ε) * c) * w n :=
      (eventually_mul_le_and_le_mul_of_isEquivalent heq hc hw_nn hε_pos).mono fun _ hn ↦ hn.2
    have hlim_up : Filter.liminf u Filter.atTop ≤ ((1 + ε) * c) * L := by
      rw [← liminf_const_mul_nonneg h1ε_nn hw_ge hw_cobdd]
      exact liminf_le_liminf hev_up hu_ge
        (isBoundedUnder_le_const_mul_nonneg h1ε_nn hw_le).isCobounded_flip
    have hεcL : ε * (c * L) ≤ δ := by
      calc ε * (c * L)
          ≤ ε * (c * L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ = δ := div_mul_cancel₀ δ hden_pos.ne'
    have hring : ((1 + ε) * c) * L = c * L + ε * (c * L) := by ring
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (1 / 2) (δ / (c * L + 1))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hden_pos)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_div : ε ≤ δ / (c * L + 1) := min_le_right _ _
    have h1ε_nn : 0 ≤ (1 - ε) * c := mul_nonneg (by linarith) hc.le
    have hev_low : ∀ᶠ n : ℕ in Filter.atTop, ((1 - ε) * c) * w n ≤ u n :=
      (eventually_mul_le_and_le_mul_of_isEquivalent heq hc hw_nn hε_pos).mono fun _ hn ↦ hn.1
    have hlim_low : ((1 - ε) * c) * L ≤ Filter.liminf u Filter.atTop := by
      rw [← liminf_const_mul_nonneg h1ε_nn hw_ge hw_cobdd]
      exact liminf_le_liminf hev_low (isBoundedUnder_ge_const_mul_nonneg h1ε_nn hw_ge) hu_cobdd
    have hεcL : ε * (c * L) ≤ δ := by
      calc ε * (c * L)
          ≤ ε * (c * L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ ≤ (δ / (c * L + 1)) * (c * L + 1) := mul_le_mul_of_nonneg_right hε_le_div hden_pos.le
        _ = δ := div_mul_cancel₀ δ hden_pos.ne'
    have hring : ((1 - ε) * c) * L = c * L - ε * (c * L) := by ring
    linarith

/-! ### Boundedness guards and exact `Filter.liminf` formulas for the $\alpha$-ratio -/

private noncomputable def alphaSqDivLeadConst (k : ℕ) : ℝ :=
  ((k : ℝ) / ((k : ℝ) - 1)) *
    (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) / (realZeta (2 * (k : ℝ))) ^ 2)

private lemma alphaSqDivLeadConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaSqDivLeadConst k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz_add2 : 0 < realZeta (2 * (k : ℝ) + 2) := realZeta_pos (by linarith)
  have hz_sub2 : 0 < realZeta (2 * (k : ℝ) - 2) := realZeta_pos (by linarith)
  have hz_zero : 0 < realZeta (2 * (k : ℝ)) := realZeta_pos (by linarith)
  have hk_div : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [alphaSqDivLeadConst]
  positivity

/-- Nonnegativity $0 \le \alpha(n, k)$ for all $n, k \in \mathbb{N}$. -/
theorem alpha_nonneg (n k : ℕ) : 0 ≤ alpha n k := by
  rw [alpha_def]
  positivity

/-- Pointwise nonnegativity of the adjacent normalized ratio
$\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ for all $n, k \in \mathbb{N}$. -/
theorem alpha_sq_div_nonneg (n k : ℕ) :
    0 ≤ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)) :=
  div_nonneg (sq_nonneg _) (mul_nonneg (alpha_nonneg n (k - 1)) (alpha_nonneg n (k + 1)))

/-- Strict positivity of $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ when $2 \le k$
and $k + 1 \le n$. -/
theorem alpha_sq_div_pos {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    0 < (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)) := by
  have hak : 0 < alpha n k := alpha_pos (by omega) (by omega)
  have hakm1 : 0 < alpha n (k - 1) := alpha_pos (by omega) (by omega)
  have hakp1 : 0 < alpha n (k + 1) := alpha_pos (by omega) hkn
  positivity

/-- Eventual lower boundedness of $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ along
`Filter.atTop` for $k \ge 2$. -/
theorem isBoundedUnder_ge_alpha_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) :=
  isBoundedUnder_ge_of_isEquivalent_const_mul (isEquivalent_alpha_sq_div hk)
    (alphaSqDivLeadConst_pos hk) (Eventually.of_forall (divisorRatio_nonneg k))

/-- Eventual upper boundedness of $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ along
`Filter.atTop` for $k \ge 2$. -/
theorem isBoundedUnder_le_alpha_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) :=
  isBoundedUnder_le_of_isEquivalent_const_mul (isEquivalent_alpha_sq_div hk)
    (alphaSqDivLeadConst_pos hk) (Eventually.of_forall (divisorRatio_nonneg k))
    (isBoundedUnder_le_divisorRatio hk)

/-- Coboundedness of $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ with respect to
`(· ≥ ·)` along `Filter.atTop` for $k \ge 2$. -/
theorem isCoboundedUnder_ge_alpha_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) :=
  (isBoundedUnder_le_alpha_sq_div hk).isCobounded_flip

/-- Reduction of $\liminf_{n \to \infty} \alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$
to the limit inferior of `divisorRatio k` for every $k \ge 2$. -/
theorem liminf_alpha_sq_div_eq_mul_liminf_divisorRatio {k : ℕ} (hk : 2 ≤ k) :
    Filter.liminf (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)))
      Filter.atTop =
      ((k : ℝ) / ((k : ℝ) - 1)) *
        (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) /
          (realZeta (2 * (k : ℝ))) ^ 2) *
        Filter.liminf (divisorRatio k) Filter.atTop :=
  liminf_eq_const_mul_of_isEquivalent (isEquivalent_alpha_sq_div hk)
    (alphaSqDivLeadConst_pos hk) (Eventually.of_forall (divisorRatio_nonneg k))
    isBoundedUnder_ge_divisorRatio (isBoundedUnder_le_divisorRatio hk)

/-- Exact limit inferior of the adjacent normalized d'Arcais ratio at $k = 2$:
$\liminf_{n \to \infty} \alpha(n, 2)^2 / (\alpha(n, 1) \, \alpha(n, 3)) = 0$. -/
theorem liminf_alpha_sq_div_two :
    Filter.liminf (fun n : ℕ ↦ (alpha n 2) ^ 2 / (alpha n 1 * alpha n 3)) Filter.atTop = 0 := by
  rw [liminf_alpha_sq_div_eq_mul_liminf_divisorRatio (by decide : 2 ≤ 2),
    liminf_divisorRatio_two, mul_zero]

/-- Exact limit inferior formula for $\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ in
terms of the six-factor Riemann zeta product for every integer $k \ge 3$. -/
theorem liminf_alpha_sq_div {k : ℕ} (hk : 3 ≤ k) :
    Filter.liminf (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)))
      Filter.atTop =
      ((k : ℝ) / ((k : ℝ) - 1)) *
        (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) /
          (realZeta (2 * (k : ℝ))) ^ 2) *
        ((realZeta (2 * (k : ℝ) - 1)) ^ 2 /
          (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1))) := by
  rw [liminf_alpha_sq_div_eq_mul_liminf_divisorRatio (by omega : 2 ≤ k), liminf_divisorRatio hk]

/-- Identification of the limit inferior of
$\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ with `alphaLiminfConst k` for every
integer $k \ge 3$. -/
theorem liminf_alpha_sq_div_eq_alphaLiminfConst {k : ℕ} (hk : 3 ≤ k) :
    Filter.liminf (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)))
      Filter.atTop = alphaLiminfConst k := by
  rw [liminf_alpha_sq_div hk, alphaLiminfConst_def, zetaCrossRatio_def, mul_assoc]

/-- For every integer $k \ge 3$, the limit inferior of
$\alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$ as $n \to \infty$ strictly exceeds $1$. -/
theorem one_lt_liminf_alpha_sq_div {k : ℕ} (hk : 3 ≤ k) :
    1 < Filter.liminf (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)))
      Filter.atTop := by
  rw [liminf_alpha_sq_div_eq_alphaLiminfConst hk]
  exact one_lt_alphaLiminfConst hk

/-- At $k = 2$, the normalized d'Arcais coefficients frequently violate log-concavity:
$\alpha(n, 2)^2 < \alpha(n, 1) \, \alpha(n, 3)$ for infinitely many $n \in \mathbb{N}$. -/
theorem frequently_alpha_two_sq_lt :
    ∃ᶠ n : ℕ in Filter.atTop, (alpha n 2) ^ 2 < alpha n 1 * alpha n 3 := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      (alpha n 2) ^ 2 / (alpha n 1 * alpha n 3) < 1 := by
    refine frequently_lt_of_liminf_lt (isCoboundedUnder_ge_alpha_sq_div (by decide : 2 ≤ 2)) ?_
    rw [liminf_alpha_sq_div_two]
    exact zero_lt_one
  refine (hfreq.and_eventually (Filter.eventually_ge_atTop 3)).mono fun n ⟨hlt, hn3⟩ ↦ ?_
  have hden_pos : 0 < alpha n 1 * alpha n 3 :=
    mul_pos (alpha_pos (by decide) (by omega)) (alpha_pos (by decide) hn3)
  exact (div_lt_one hden_pos).mp hlt

/-- For every fixed $k \ge 3$ and all sufficiently large $n$, the normalized d'Arcais coefficients
satisfy strict log-concavity $\alpha(n, k - 1) \, \alpha(n, k + 1) < \alpha(n, k)^2$. -/
theorem eventually_alpha_strict_logConcave {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop, alpha n (k - 1) * alpha n (k + 1) < (alpha n k) ^ 2 := by
  have hev := eventually_lt_of_lt_liminf (one_lt_liminf_alpha_sq_div hk)
    (isBoundedUnder_ge_alpha_sq_div (by omega : 2 ≤ k))
  filter_upwards [hev, Filter.eventually_ge_atTop (k + 1)] with n hgt hkn
  have hden_pos : 0 < alpha n (k - 1) * alpha n (k + 1) :=
    mul_pos (alpha_pos (by omega) (by omega)) (alpha_pos (by omega) hkn)
  exact (one_lt_div hden_pos).mp hgt

/-! ### Exact ratio relation between $A(2, n, k)$ and $\alpha(n, k)$ and boundedness guards -/

/-- Exact factorial scaling relation between the adjacent second-difference ratios of $A(2, n, k)$
and $\alpha(n, k)$ for all $n \in \mathbb{N}$ and $k \ge 1$:
$A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1)) =
((k + 1) / k) \cdot \alpha(n, k)^2 / (\alpha(n, k - 1) \, \alpha(n, k + 1))$. -/
theorem dArcais_sq_div_eq_mul_alpha_sq_div (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)) =
      (((k : ℝ) + 1) / (k : ℝ)) *
        ((alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) := by
  by_cases hkm1 : dArcais n (k - 1) = 0
  · rw [alpha_def n (k - 1), hkm1]
    simp
  · by_cases hkp1 : dArcais n (k + 1) = 0
    · rw [alpha_def n (k + 1), hkp1]
      simp
    · have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hkp1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfkm1_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      have hdkm1_ne : (dArcais n (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkm1
      have hdkp1_ne : (dArcais n (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkp1
      have hfac_k : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hk, Nat.cast_mul]
      have hfac_kp1 :
          ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) * ((k - 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hfac_k]
      rw [alpha_def n k, alpha_def n (k - 1), alpha_def n (k + 1), hfac_k, hfac_kp1]
      field_simp [hk_ne, hkp1_ne, hfn_ne, hfkm1_ne, hdkm1_ne, hdkp1_ne]

/-- Pointwise nonnegativity of $A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ over $\mathbb{R}$
for all $n, k \in \mathbb{N}$. -/
theorem dArcais_sq_div_nonneg (n k : ℕ) :
    0 ≤ (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)) := by
  positivity

private lemma dArcais_sq_div_fun_eq {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦
      (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ))) =
      fun n : ℕ ↦ (((k : ℝ) + 1) / (k : ℝ)) *
        ((alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1))) :=
  funext fun n ↦ dArcais_sq_div_eq_mul_alpha_sq_div n hk

/-- Eventual lower boundedness of $A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ along
`Filter.atTop` for $k \ge 2$. -/
theorem isBoundedUnder_ge_dArcais_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ))) := by
  rw [dArcais_sq_div_fun_eq (by omega : 1 ≤ k)]
  exact isBoundedUnder_ge_const_mul_nonneg (by positivity) (isBoundedUnder_ge_alpha_sq_div hk)

/-- Eventual upper boundedness of $A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ along
`Filter.atTop` for $k \ge 2$. -/
theorem isBoundedUnder_le_dArcais_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ))) := by
  rw [dArcais_sq_div_fun_eq (by omega : 1 ≤ k)]
  exact isBoundedUnder_le_const_mul_nonneg (by positivity) (isBoundedUnder_le_alpha_sq_div hk)

/-- Coboundedness of $A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ with respect to `(· ≥ ·)`
along `Filter.atTop` for $k \ge 2$. -/
theorem isCoboundedUnder_ge_dArcais_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ))) :=
  (isBoundedUnder_le_dArcais_sq_div hk).isCobounded_flip

/-- Scaling identity for the limit inferior of the adjacent $A(2, n, k)$ ratio in terms of the
adjacent $\alpha(n, k)$ ratio for every $k \ge 2$. -/
theorem liminf_dArcais_sq_div_eq_mul_liminf_alpha_sq_div {k : ℕ} (hk : 2 ≤ k) :
    Filter.liminf
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)))
      Filter.atTop =
      (((k : ℝ) + 1) / (k : ℝ)) *
        Filter.liminf
          (fun n : ℕ ↦ (alpha n k) ^ 2 / (alpha n (k - 1) * alpha n (k + 1)))
          Filter.atTop := by
  rw [dArcais_sq_div_fun_eq (by omega : 1 ≤ k)]
  exact liminf_const_mul_nonneg (by positivity) (isBoundedUnder_ge_alpha_sq_div hk)
    (isCoboundedUnder_ge_alpha_sq_div hk)

/-! ### Resolution of the Heim–Neuhauser Conjecture at $k = 2$ (Failure) -/

/-- Exact limit inferior of the unnormalized d'Arcais ratio at $k = 2$:
$\liminf_{n \to \infty} A(2, n, 2)^2 / (A(2, n, 1) \, A(2, n, 3)) = 0$. -/
theorem liminf_dArcais_sq_div_two :
    Filter.liminf
      (fun n : ℕ ↦ (dArcais n 2 : ℝ) ^ 2 / ((dArcais n 1 : ℝ) * (dArcais n 3 : ℝ)))
      Filter.atTop = 0 := by
  rw [liminf_dArcais_sq_div_eq_mul_liminf_alpha_sq_div (by decide : 2 ≤ 2),
    liminf_alpha_sq_div_two, mul_zero]

/-- Infinitely many $n \in \mathbb{N}$ violate the multiplicative log-concavity inequality for
$A(2, n, k)$ at $k = 2$: $A(2, n, 2)^2 < A(2, n, 1) \, A(2, n, 3)$ frequently along
`Filter.atTop`. -/
theorem frequently_dArcais_two_sq_lt :
    ∃ᶠ n : ℕ in Filter.atTop,
      (dArcais n 2) ^ 2 < dArcais n 1 * dArcais n 3 := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      (dArcais n 2 : ℝ) ^ 2 / ((dArcais n 1 : ℝ) * (dArcais n 3 : ℝ)) < 1 := by
    refine frequently_lt_of_liminf_lt (isCoboundedUnder_ge_dArcais_sq_div (by decide : 2 ≤ 2)) ?_
    rw [liminf_dArcais_sq_div_two]
    exact zero_lt_one
  refine (hfreq.and_eventually (Filter.eventually_ge_atTop 3)).mono fun n ⟨hlt, hn3⟩ ↦ ?_
  have hd1_pos : 0 < (dArcais n 1 : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by decide : 1 ≤ 1) (by omega))
  have hd3_pos : 0 < (dArcais n 3 : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by decide : 1 ≤ 3) hn3)
  have hreal_lt : (dArcais n 2 : ℝ) ^ 2 < (dArcais n 1 : ℝ) * (dArcais n 3 : ℝ) :=
    (div_lt_one (mul_pos hd1_pos hd3_pos)).mp hlt
  exact_mod_cast hreal_lt

/-- Infinitely many $n \in \mathbb{N}$ violate the Heim–Neuhauser ratio inequality at $k = 2$:
$A(2, n, 2) / A(2, n, 1) < A(2, n, 3) / A(2, n, 2)$ frequently along `Filter.atTop`. -/
theorem frequently_dArcais_two_not_logConcave_div :
    ∃ᶠ n : ℕ in Filter.atTop,
      (dArcais n 2 : ℝ) / (dArcais n 1 : ℝ) < (dArcais n 3 : ℝ) / (dArcais n 2 : ℝ) := by
  refine (frequently_dArcais_two_sq_lt.and_eventually (Filter.eventually_ge_atTop 3)).mono
    fun n ⟨hlt, hn3⟩ ↦ ?_
  have hd1_pos : 0 < (dArcais n 1 : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by decide : 1 ≤ 1) (by omega))
  have hd2_pos : 0 < (dArcais n 2 : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by decide : 1 ≤ 2) (by omega))
  have hreal_lt : (dArcais n 2 : ℝ) ^ 2 < (dArcais n 1 : ℝ) * (dArcais n 3 : ℝ) := by
    exact_mod_cast hlt
  rw [div_lt_div_iff₀ hd1_pos hd2_pos]
  linarith [sq (dArcais n 2 : ℝ), mul_comm (dArcais n 1 : ℝ) (dArcais n 3 : ℝ)]

/-- Disproof of the Heim–Neuhauser log-concavity conjecture at $k = 2$ in quotient form: it is
false that $A(2, n, 3) / A(2, n, 2) \le A(2, n, 2) / A(2, n, 1)$ for all $n \ge 3$. -/
theorem not_forall_dArcais_two_logConcave :
    ¬ ∀ n : ℕ, 3 ≤ n →
      (dArcais n 3 : ℝ) / (dArcais n 2 : ℝ) ≤ (dArcais n 2 : ℝ) / (dArcais n 1 : ℝ) := by
  intro hall
  obtain ⟨n, hlt, hn3⟩ :=
    (frequently_dArcais_two_not_logConcave_div.and_eventually
      (Filter.eventually_ge_atTop 3)).exists
  linarith [hall n hn3]

/-- Disproof of the Heim–Neuhauser log-concavity conjecture at $k = 2$ in multiplicative form: it
is false that $A(2, n, 1) \, A(2, n, 3) \le A(2, n, 2)^2$ for all $n \in \mathbb{N}$. -/
theorem not_forall_dArcais_two_logConcave_mul :
    ¬ ∀ n : ℕ, dArcais n 1 * dArcais n 3 ≤ (dArcais n 2) ^ 2 := by
  intro hall
  obtain ⟨n, hlt⟩ := frequently_dArcais_two_sq_lt.exists
  exact (not_le_of_gt hlt) (hall n)

/-! ### Resolution of the Heim–Neuhauser Conjecture for $k \ge 3$ (Eventual Validity) -/

/-- Exact limit inferior of the unnormalized d'Arcais ratio for every fixed $k \ge 3$:
$\liminf_{n \to \infty} A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1)) =
((k + 1) / k) \cdot \mathrm{alphaLiminfConst}(k)$. -/
theorem liminf_dArcais_sq_div {k : ℕ} (hk : 3 ≤ k) :
    Filter.liminf
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)))
      Filter.atTop =
      (((k : ℝ) + 1) / (k : ℝ)) * alphaLiminfConst k := by
  rw [liminf_dArcais_sq_div_eq_mul_liminf_alpha_sq_div (by omega : 2 ≤ k),
    liminf_alpha_sq_div_eq_alphaLiminfConst hk]

/-- Expanded Riemann zeta formula for the limit inferior of
$A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ when $k \ge 3$:
$\liminf_{n \to \infty} A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1)) =
((k + 1) / (k - 1)) \cdot \mathrm{zetaCrossRatio}(k)$. -/
theorem liminf_dArcais_sq_div_eq_zetaCrossRatio {k : ℕ} (hk : 3 ≤ k) :
    Filter.liminf
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)))
      Filter.atTop =
      (((k : ℝ) + 1) / ((k : ℝ) - 1)) * zetaCrossRatio k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [liminf_dArcais_sq_div hk, alphaLiminfConst_def, ← mul_assoc]
  congr 1
  field_simp [hk_ne, hkm1_ne]

/-- For every integer $k \ge 3$, the limit inferior of
$A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ as $n \to \infty$ strictly exceeds
$(k + 1) / k$, and in particular strictly exceeds $1$. -/
theorem div_lt_liminf_dArcais_sq_div {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) + 1) / (k : ℝ) <
      Filter.liminf
        (fun n : ℕ ↦
          (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)))
        Filter.atTop := by
  rw [liminf_dArcais_sq_div hk]
  have hfac_pos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  simpa using mul_lt_mul_of_pos_left (one_lt_alphaLiminfConst hk) hfac_pos

/-- For every integer $k \ge 3$, the limit inferior of
$A(2, n, k)^2 / (A(2, n, k - 1) \, A(2, n, k + 1))$ as $n \to \infty$ strictly exceeds $1$. -/
theorem one_lt_liminf_dArcais_sq_div {k : ℕ} (hk : 3 ≤ k) :
    1 < Filter.liminf
      (fun n : ℕ ↦
        (dArcais n k : ℝ) ^ 2 / ((dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ)))
      Filter.atTop := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have h1 : 1 < ((k : ℝ) + 1) / (k : ℝ) := (one_lt_div hk_pos).mpr (by linarith)
  exact h1.trans (div_lt_liminf_dArcais_sq_div hk)

/-- Eventual strict multiplicative log-concavity of $A(2, n, k)$ for every fixed $k \ge 3$:
$A(2, n, k - 1) \, A(2, n, k + 1) < A(2, n, k)^2$ for all sufficiently large $n$. -/
theorem eventually_dArcais_strict_logConcave_mul {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dArcais n (k - 1) * dArcais n (k + 1) < (dArcais n k) ^ 2 := by
  have hev := eventually_lt_of_lt_liminf (one_lt_liminf_dArcais_sq_div hk)
    (isBoundedUnder_ge_dArcais_sq_div (by omega : 2 ≤ k))
  filter_upwards [hev, Filter.eventually_ge_atTop (k + 1)] with n hgt hkn
  have hkm1_pos : 0 < (dArcais n (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by omega) (by omega))
  have hkp1_pos : 0 < (dArcais n (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by omega) hkn)
  have hreal_lt : (dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ) < (dArcais n k : ℝ) ^ 2 :=
    (one_lt_div (mul_pos hkm1_pos hkp1_pos)).mp hgt
  exact_mod_cast hreal_lt

/-- Eventual weak multiplicative log-concavity of $A(2, n, k)$ for every fixed $k \ge 3$:
$A(2, n, k - 1) \, A(2, n, k + 1) \le A(2, n, k)^2$ for all sufficiently large $n$. -/
theorem eventually_dArcais_logConcave_mul {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dArcais n (k - 1) * dArcais n (k + 1) ≤ (dArcais n k) ^ 2 :=
  (eventually_dArcais_strict_logConcave_mul hk).mono fun _ h ↦ h.le

/-- Eventual strict Heim–Neuhauser ratio inequality for every fixed $k \ge 3$:
$A(2, n, k + 1) / A(2, n, k) < A(2, n, k) / A(2, n, k - 1)$ for all sufficiently large $n$. -/
theorem eventually_dArcais_strict_logConcave_div {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (dArcais n (k + 1) : ℝ) / (dArcais n k : ℝ) <
        (dArcais n k : ℝ) / (dArcais n (k - 1) : ℝ) := by
  filter_upwards [eventually_dArcais_strict_logConcave_mul hk,
    Filter.eventually_ge_atTop (k + 1)] with n hlt hkn
  have hk_pos : 0 < (dArcais n k : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by omega) (by omega))
  have hkm1_pos : 0 < (dArcais n (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (dArcais_pos (by omega) (by omega))
  have hreal_lt : (dArcais n (k - 1) : ℝ) * (dArcais n (k + 1) : ℝ) < (dArcais n k : ℝ) ^ 2 := by
    exact_mod_cast hlt
  rw [div_lt_div_iff₀ hk_pos hkm1_pos]
  linarith [sq (dArcais n k : ℝ), mul_comm (dArcais n (k - 1) : ℝ) (dArcais n (k + 1) : ℝ)]

/-- Resolution of the Heim–Neuhauser log-concavity conjecture for every fixed $k \ge 3$ and all
sufficiently large $n$:
$A(2, n, k + 1) / A(2, n, k) \le A(2, n, k) / A(2, n, k - 1)$ eventually along `Filter.atTop`. -/
theorem eventually_dArcais_logConcave_div {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (dArcais n (k + 1) : ℝ) / (dArcais n k : ℝ) ≤
        (dArcais n k : ℝ) / (dArcais n (k - 1) : ℝ) :=
  (eventually_dArcais_strict_logConcave_div hk).mono fun _ h ↦ h.le

/-! ### Concrete $k = 3$ witnesses and small-$n$ strict log-concavity benchmarks -/

/-- Explicit limit inferior formula at $k = 3$:
$\liminf_{n \to \infty} \alpha(n, 3)^2 / (\alpha(n, 2) \, \alpha(n, 4)) =
\frac{3}{2} \cdot \frac{\zeta(8) \zeta(4)}{\zeta(6)^2} \cdot
\frac{\zeta(5)^2}{\zeta(3) \zeta(7)}$. -/
theorem liminf_alpha_sq_div_three :
    Filter.liminf (fun n : ℕ ↦ (alpha n 3) ^ 2 / (alpha n 2 * alpha n 4)) Filter.atTop =
      (3 / 2 : ℝ) *
        (realZeta 8 * realZeta 4 / (realZeta 6) ^ 2) *
        ((realZeta 5) ^ 2 / (realZeta 3 * realZeta 7)) := by
  have h := liminf_alpha_sq_div (by decide : 3 ≤ 3)
  norm_num at h
  exact h

/-- Quantitative lower bound at $k = 3$:
$4 / 3 < \liminf_{n \to \infty} A(2, n, 3)^2 / (A(2, n, 2) \, A(2, n, 4))$. -/
theorem four_thirds_lt_liminf_dArcais_sq_div_three :
    (4 / 3 : ℝ) <
      Filter.liminf
        (fun n : ℕ ↦ (dArcais n 3 : ℝ) ^ 2 / ((dArcais n 2 : ℝ) * (dArcais n 4 : ℝ)))
        Filter.atTop := by
  have h := div_lt_liminf_dArcais_sq_div (by decide : 3 ≤ 3)
  norm_num at h
  exact h

/-- Concrete intended-domain specialization at $k = 3$: for all sufficiently large $n$,
$A(2, n, 2) \, A(2, n, 4) < A(2, n, 3)^2$. -/
theorem eventually_dArcais_three_strict_logConcave_mul :
    ∀ᶠ n : ℕ in Filter.atTop, dArcais n 2 * dArcais n 4 < (dArcais n 3) ^ 2 :=
  eventually_dArcais_strict_logConcave_mul (by decide : 3 ≤ 3)

/-- Concrete intended-domain specialization at $k = 3$ in quotient form: for all sufficiently large
$n$, $A(2, n, 4) / A(2, n, 3) \le A(2, n, 3) / A(2, n, 2)$. -/
theorem eventually_dArcais_three_logConcave_div :
    ∀ᶠ n : ℕ in Filter.atTop,
      (dArcais n 4 : ℝ) / (dArcais n 3 : ℝ) ≤ (dArcais n 3 : ℝ) / (dArcais n 2 : ℝ) :=
  eventually_dArcais_logConcave_div (by decide : 3 ≤ 3)

/-- Small-$n$ strict log-concavity check at $n = 3, k = 2$:
$A(2, 3, 1) \, A(2, 3, 3) = 8 < 81 = A(2, 3, 2)^2$, showing that the $k = 2$ violation does not
occur at the minimal index $n = 3$ and instead emerges asymptotically along highly composite $n$. -/
theorem dArcais_three_two_strict_logConcave_mul :
    dArcais 3 1 * dArcais 3 3 < (dArcais 3 2) ^ 2 := by
  rw [dArcais_three_one, dArcais_three_two, dArcais_three_three]
  decide

/-- Small-$n$ strict log-concavity check at $n = 3, k = 2$ in quotient form:
$A(2, 3, 3) / A(2, 3, 2) < A(2, 3, 2) / A(2, 3, 1)$. -/
theorem dArcais_three_two_strict_logConcave_div :
    (dArcais 3 3 : ℝ) / (dArcais 3 2 : ℝ) < (dArcais 3 2 : ℝ) / (dArcais 3 1 : ℝ) := by
  rw [dArcais_three_one, dArcais_three_two, dArcais_three_three]
  norm_num

/-- Concrete evaluation $A(2, 4, 1) = 42$. -/
theorem dArcais_four_one : dArcais 4 1 = 42 := by
  rw [dArcais_one (by decide), ArithmeticFunction.sigma_apply]
  decide

/-- Concrete evaluation $A(2, 4, 2) = 59$. -/
theorem dArcais_four_two : dArcais 4 2 = 59 := by
  have ha1 : alpha 1 1 = 1 := alpha_self 1
  have ha2 : alpha 2 1 = 3 / 2 := by rw [alpha_def, dArcais_two_one]; norm_num
  have ha3 : alpha 3 1 = 4 / 3 := by rw [alpha_def, dArcais_three_one]; norm_num
  have ha42 : alpha 4 2 = 59 / 12 := by
    rw [alpha_succ_eq_sum (K := 1) (n := 4) le_rfl,
      show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), ha1, ha2, ha3]
    norm_num
  rw [alpha_def] at ha42
  have hcast : (dArcais 4 2 : ℝ) = (59 : ℕ) := by norm_num [Nat.factorial] at ha42 ⊢; linarith
  exact Nat.cast_injective hcast

/-- Concrete evaluation $A(2, 4, 3) = 18$. -/
theorem dArcais_four_three : dArcais 4 3 = 18 := by
  have ha11 : alpha 1 1 = 1 := alpha_self 1
  have ha21 : alpha 2 1 = 3 / 2 := by rw [alpha_def, dArcais_two_one]; norm_num
  have ha31 : alpha 3 1 = 4 / 3 := by rw [alpha_def, dArcais_three_one]; norm_num
  have ha12 : alpha 1 2 = 0 := alpha_eq_zero_of_lt (by decide)
  have ha22 : alpha 2 2 = 1 := alpha_self 2
  have ha32 : alpha 3 2 = 3 := by rw [alpha_def, dArcais_three_two]; norm_num
  have ha43 : alpha 4 3 = 9 / 2 := by
    rw [alpha_succ_eq_sum (K := 2) (n := 4) (by decide),
      show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      ha12, ha31, ha22, ha21, ha32, ha11]
    norm_num
  rw [alpha_def] at ha43
  have hcast : (dArcais 4 3 : ℝ) = (18 : ℕ) := by norm_num [Nat.factorial] at ha43 ⊢; linarith
  exact Nat.cast_injective hcast

/-- Small-$n$ strict log-concavity check at $n = 4, k = 2$:
$A(2, 4, 1) \, A(2, 4, 3) = 756 < 3481 = A(2, 4, 2)^2$. -/
theorem dArcais_four_two_strict_logConcave_mul :
    dArcais 4 1 * dArcais 4 3 < (dArcais 4 2) ^ 2 := by
  rw [dArcais_four_one, dArcais_four_two, dArcais_four_three]
  decide

/-- Small-$n$ strict log-concavity check at $n = 4, k = 3$:
$A(2, 4, 2) \, A(2, 4, 4) = 59 < 324 = A(2, 4, 3)^2$. -/
theorem dArcais_four_three_strict_logConcave_mul :
    dArcais 4 2 * dArcais 4 4 < (dArcais 4 3) ^ 2 := by
  rw [dArcais_four_two, dArcais_four_three, dArcais_self 4]
  decide

end Papers.arxiv_2601_18599

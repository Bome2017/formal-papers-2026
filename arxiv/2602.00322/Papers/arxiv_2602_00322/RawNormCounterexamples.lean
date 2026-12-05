module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Defs

import Mathlib.Analysis.PSeries

/-!
# Discrete Bourgain–Morrey Spaces: Unnormalized Functional Divergence Counterexamples

This module formalizes the scale-normalization discrepancy for the literal unnormalized centered
and dyadic-length functionals in Definition 3.5 (`\label{def:equivalent_norms}`, equations
`\eqref{eq:norm_S}` and `\eqref{eq:norm_A}`) of `arXiv:2602.00322` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.00322».centeredENormRaw`: literal unnormalized centered functional with
  weight $(2N + 1)^{r(1/q - 1/p)}$.
* `Papers.«arxiv-2602.00322».dyadicLengthENormRaw`: literal unnormalized dyadic-length
  functional with weight $(2^{N+1} + 1)^{r(1/q - 1/p)}$.
* `Papers.«arxiv-2602.00322».centeredENormRaw_eq_top_of_ne_zero`: divergence on every nonzero
  sequence whenever $r(1/p - 1/q) \le 2$ (in particular when $r = p$).
* `Papers.«arxiv-2602.00322».dyadicLengthENormRaw_eq_top_of_ne_zero`: divergence on every nonzero
  sequence whenever $r(1/p - 1/q) \le 1$ (in particular when $r = p$).
* `Papers.«arxiv-2602.00322».not_equiv_centeredENormRaw_dyadic`: failure of equivalence with the
  dyadic norm on `BourgainMorreySeq 1 2 6` even in the supercritical regime $p = 1, q = 2, r = 6$.

## Source correspondence

* Section 3.2: Definition 3.5 (`\label{def:equivalent_norms}`), equations `\eqref{eq:norm_S}` and
  `\eqref{eq:norm_A}` (unnormalized counterexamples).

## Formalization notes

* Definition 3.5 (`\label{def:equivalent_norms}`): the unnormalized centered weight
  $(2N+1)^{r(1/q-1/p)}$ and dyadic-length weight $(2^{N+1}+1)^{r(1/q-1/p)}$ diverge for every
  nonzero sequence in the subcritical/critical ranges and are inequivalent to the dyadic norm even
  when convergent on point masses; the scale-normalized norms are established in
  `Papers.arxiv-2602.00322.NormEquivConv`.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-- The literal unnormalized centered Bourgain–Morrey functional with weight
$(2N + 1)^{r(1/q - 1/p)}$, taking values in $\mathbb{R}_{\ge 0}^\infty$ so divergence is exact
equality to $\infty$. -/
def centeredENormRaw (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ≥0∞ :=
  (∑' Nm : ℕ × ℤ,
    ENNReal.ofReal
      (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
    (1 / r.toReal)

/-- Explicit unfolding of `centeredENormRaw`. -/
theorem centeredENormRaw_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    centeredENormRaw p q r x =
      (∑' Nm : ℕ × ℤ,
        ENNReal.ofReal
          (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
            (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
        (1 / r.toReal) := rfl

/-- The literal unnormalized dyadic-length Bourgain–Morrey functional with weight
$(2^{N + 1} + 1)^{r(1/q - 1/p)}$, taking values in $\mathbb{R}_{\ge 0}^\infty$. -/
def dyadicLengthENormRaw (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ≥0∞ :=
  (∑' Nm : ℕ × ℤ,
    ENNReal.ofReal
      (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
    (1 / r.toReal)

/-- Explicit unfolding of `dyadicLengthENormRaw`. -/
theorem dyadicLengthENormRaw_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    dyadicLengthENormRaw p q r x =
      (∑' Nm : ℕ × ℤ,
        ENNReal.ofReal
          (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
            (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^
              (r.toReal / p.toReal))) ^
        (1 / r.toReal) := rfl

private theorem inv_toReal_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp

private theorem centered_single_contrib_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {x : ℤ → ℝ} (l₀ : ℤ) (N : ℕ) (m : ℤ) (hm : m ∈ centeredInterval l₀ N) :
    ENNReal.ofReal
        (|x l₀| ^ r.toReal * ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ≤
      ENNReal.ofReal
        (((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hr_nn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hl₀ : l₀ ∈ centeredInterval m N := mem_centeredInterval_comm.mp hm
  have hsingle : |x l₀| ^ p.toReal ≤ ∑ l ∈ centeredInterval m N, |x l| ^ p.toReal :=
    Finset.single_le_sum (fun l _ ↦ Real.rpow_nonneg (abs_nonneg (x l)) p.toReal) hl₀
  have hrpow :
      |x l₀| ^ r.toReal ≤
        (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
    have h1 : (|x l₀| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
        (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsingle
        (div_nonneg hr_nn hp_pos.le)
    rwa [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne'] at h1
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm (|x l₀| ^ r.toReal)]
  exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem tsum_ofReal_eq_top_of_not_summable {α : Type*} {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf : ¬ Summable f) :
    (∑' a : α, ENNReal.ofReal (f a)) = ∞ := by
  by_contra hne
  have htsum : Summable (fun a : α ↦ (ENNReal.ofReal (f a)).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hne
  apply hf
  refine (NNReal.summable_coe.mpr htsum).congr fun a ↦ ?_
  change (ENNReal.ofReal (f a)).toReal = f a
  exact ENNReal.toReal_ofReal (hf_nn a)

/-- When $1 \le p < q < \infty$, $1 \le r < \infty$, and $r(1/p - 1/q) \le 2$ (in particular
whenever $r = p$), the unnormalized centered functional `centeredENormRaw p q r x` equals $\infty$
for every nonzero sequence $x : \mathbb{Z} \to \mathbb{R}$. -/
theorem centeredENormRaw_eq_top_of_ne_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (_hq : q ≠ ∞) (hr : r ≠ ∞)
    (hsub : r.toReal * (p⁻¹.toReal - q⁻¹.toReal) ≤ 2) {x : ℤ → ℝ} (hx : x ≠ 0) :
    centeredENormRaw p q r x = ∞ := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hr_pos : 0 < r.toReal := inv_toReal_pos hr
  have hx0 : ∃ l₀ : ℤ, x l₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨l₀, hl₀⟩ := hx0
  let F : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦
    ENNReal.ofReal
      (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
  have hsum_top : (∑' Nm : ℕ × ℤ, F Nm) = ∞ := by
    rw [tsum_prod']
    have hc_pos : 0 < |x l₀| ^ r.toReal := Real.rpow_pos_of_pos (abs_pos.mpr hl₀) _
    have hlevel : ∀ N : ℕ,
        ENNReal.ofReal (|x l₀| ^ r.toReal * ((2 * N + 1 : ℕ) : ℝ)⁻¹) ≤ ∑' m : ℤ, F (N, m) := by
      intro N
      have hsubsum : (∑ m ∈ centeredInterval l₀ N, F (N, m)) ≤ ∑' m : ℤ, F (N, m) :=
        sum_le_tsum (centeredInterval l₀ N)
      have hterm :
          ENNReal.ofReal
              ((2 * N + 1 : ℕ) *
                (|x l₀| ^ r.toReal *
                  ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))) ≤
            ∑ m ∈ centeredInterval l₀ N, F (N, m) := by
        calc
          ENNReal.ofReal
              ((2 * N + 1 : ℕ) *
                (|x l₀| ^ r.toReal *
                  ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))))
              = ∑ _m ∈ centeredInterval l₀ N,
                  ENNReal.ofReal
                    (|x l₀| ^ r.toReal *
                      ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
                rw [Finset.sum_const, card_centeredInterval, nsmul_eq_mul,
                  ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ∑ m ∈ centeredInterval l₀ N, F (N, m) :=
              Finset.sum_le_sum fun m hm ↦ centered_single_contrib_le hp l₀ N m hm
      refine le_trans ?_ (hterm.trans hsubsum)
      refine ENNReal.ofReal_le_ofReal ?_
      have h2N_ge1 : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      have h2N_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one h2N_ge1
      have hexp_ge : (-1 : ℝ) ≤ 1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal) := by linarith
      have hrpow_ge :
          ((2 * N + 1 : ℕ) : ℝ)⁻¹ ≤
            ((2 * N + 1 : ℕ) : ℝ) ^ (1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) := by
        rw [← Real.rpow_neg_one ((2 * N + 1 : ℕ) : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le h2N_ge1 hexp_ge
      calc
        |x l₀| ^ r.toReal * ((2 * N + 1 : ℕ) : ℝ)⁻¹
            ≤ |x l₀| ^ r.toReal *
                ((2 * N + 1 : ℕ) : ℝ) ^ (1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) :=
              mul_le_mul_of_nonneg_left hrpow_ge hc_pos.le
        _ = ((2 * N + 1 : ℕ) : ℝ) *
              (|x l₀| ^ r.toReal *
                ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
              rw [Real.rpow_add h2N_pos, Real.rpow_one]; ring
    have hdiv : ¬ Summable fun N : ℕ ↦ |x l₀| ^ r.toReal * ((2 * N + 1 : ℕ) : ℝ)⁻¹ := by
      intro hs
      have hs' : Summable fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹ := by
        simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hs.mul_left (|x l₀| ^ r.toReal)⁻¹
      have hcmp : Summable fun N : ℕ ↦ (2 : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)⁻¹ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hs'
        have hposN : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
        have hle : ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc
          (2 : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)⁻¹ = (2 * ((N + 1 : ℕ) : ℝ))⁻¹ := by
            rw [mul_inv]
          _ ≤ ((2 * N + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ hposN hle
      have hnat : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ := by
        simpa using hcmp.mul_left (2 : ℝ)
      exact Real.not_summable_natCast_inv
        ((_root_.summable_nat_add_iff 1).mp (by simpa using hnat))
    have htsum_inf :
        (∑' N : ℕ, ENNReal.ofReal (|x l₀| ^ r.toReal * ((2 * N + 1 : ℕ) : ℝ)⁻¹)) = ∞ :=
      tsum_ofReal_eq_top_of_not_summable (fun _ ↦ by positivity) hdiv
    exact top_unique (htsum_inf ▸ _root_.tsum_le_tsum hlevel)
  rw [centeredENormRaw_def]
  change (∑' Nm : ℕ × ℤ, F Nm) ^ (1 / r.toReal) = ∞
  rw [hsum_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)]

/-- When $1 \le p < q < \infty$, $1 \le r < \infty$, and $r(1/p - 1/q) \le 1$ (in particular
whenever $r = p$), the unnormalized dyadic-length functional `dyadicLengthENormRaw p q r x` equals
$\infty$ for every nonzero sequence $x : \mathbb{Z} \to \mathbb{R}$. -/
theorem dyadicLengthENormRaw_eq_top_of_ne_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (_hq : q ≠ ∞) (hr : r ≠ ∞)
    (hsub : r.toReal * (p⁻¹.toReal - q⁻¹.toReal) ≤ 1) {x : ℤ → ℝ} (hx : x ≠ 0) :
    dyadicLengthENormRaw p q r x = ∞ := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hr_pos : 0 < r.toReal := inv_toReal_pos hr
  have hx0 : ∃ l₀ : ℤ, x l₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨l₀, hl₀⟩ := hx0
  let F : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦
    ENNReal.ofReal
      (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
  have hsum_top : (∑' Nm : ℕ × ℤ, F Nm) = ∞ := by
    rw [tsum_prod']
    have hc_pos : 0 < |x l₀| ^ r.toReal := Real.rpow_pos_of_pos (abs_pos.mpr hl₀) _
    have hlevel : ∀ N : ℕ, ENNReal.ofReal (|x l₀| ^ r.toReal) ≤ ∑' m : ℤ, F (N, m) := by
      intro N
      have hsubsum : (∑ m ∈ centeredInterval l₀ (2 ^ N), F (N, m)) ≤ ∑' m : ℤ, F (N, m) :=
        sum_le_tsum (centeredInterval l₀ (2 ^ N))
      have hcard : (centeredInterval l₀ (2 ^ N)).card = 2 ^ (N + 1) + 1 := by
        rw [card_centeredInterval]; ring
      have hterm :
          ENNReal.ofReal
              (((2 ^ (N + 1) + 1 : ℕ) : ℝ) *
                (|x l₀| ^ r.toReal *
                  ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))) ≤
            ∑ m ∈ centeredInterval l₀ (2 ^ N), F (N, m) := by
        calc
          ENNReal.ofReal
              (((2 ^ (N + 1) + 1 : ℕ) : ℝ) *
                (|x l₀| ^ r.toReal *
                  ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))))
              = ∑ _m ∈ centeredInterval l₀ (2 ^ N),
                  ENNReal.ofReal
                    (|x l₀| ^ r.toReal *
                      ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul,
                  ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ∑ m ∈ centeredInterval l₀ (2 ^ N), F (N, m) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              simpa [F, show 2 * 2 ^ N + 1 = 2 ^ (N + 1) + 1 by ring] using
                centered_single_contrib_le (q := q) (r := r) hp l₀ (2 ^ N) m hm
      refine le_trans ?_ (hterm.trans hsubsum)
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase_ge1 : (1 : ℝ) ≤ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      have hbase_pos : (0 : ℝ) < ((2 ^ (N + 1) + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le zero_lt_one hbase_ge1
      have hexp_ge : (0 : ℝ) ≤ 1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal) := by linarith
      have hrpow_ge :
          (1 : ℝ) ≤ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) :=
        Real.one_le_rpow hbase_ge1 hexp_ge
      calc
        |x l₀| ^ r.toReal
            ≤ |x l₀| ^ r.toReal *
                ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (1 + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) :=
              le_mul_of_one_le_right hc_pos.le hrpow_ge
        _ = ((2 ^ (N + 1) + 1 : ℕ) : ℝ) *
              (|x l₀| ^ r.toReal *
                ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
              rw [Real.rpow_add hbase_pos, Real.rpow_one]; ring
    have htsum_inf : (∑' _N : ℕ, ENNReal.ofReal (|x l₀| ^ r.toReal)) = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hc_pos)
    exact top_unique (htsum_inf ▸ _root_.tsum_le_tsum hlevel)
  rw [dyadicLengthENormRaw_def]
  change (∑' Nm : ℕ × ℤ, F Nm) ^ (1 / r.toReal) = ∞
  rw [hsum_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)]

private local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

private theorem indicator_dyadicInterval_mem (K : ℕ) :
    MemBourgainMorrey 1 2 6 (fun l : ℤ ↦ if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) := by
  let x : BourgainMorreySeq 1 2 6 :=
    ∑ m ∈ dyadicInterval K 0,
      BourgainMorreySeq.unitVec (p := 1) (q := 2) (r := 6) (by norm_num) m
  have hx : ⇑x = fun l : ℤ ↦ if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0 := by
    ext l
    rw [BourgainMorreySeq.coe_sum, Finset.sum_apply]
    simp only [BourgainMorreySeq.coe_unitVec, unitSeq_apply]
    split_ifs with hl
    · rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hl'; exact absurd hl hl'
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : l ≠ m := fun h ↦ hl (h ▸ hm)
      simp [hne]
  exact hx ▸ x.mem

private noncomputable def indicatorDyadicVec (K : ℕ) : BourgainMorreySeq 1 2 6 :=
  ⟨fun l ↦ if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0,
    by exact indicator_dyadicInterval_mem K⟩

private theorem norm_indicatorDyadicVec_le (K : ℕ) :
    ‖indicatorDyadicVec K‖ ≤ 3 * (2 : ℝ) ^ ((K : ℝ) / 2) := by
  have hp1 : (1 : ℝ≥0∞) ≠ ∞ := by simp
  have hr6 : (6 : ℝ≥0∞) ≠ ∞ := by simp
  have hnorm6 : ‖indicatorDyadicVec K‖ ^ (6 : ℝ) =
      ∑' j : ℕ, ∑' k : ℤ,
        ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
          (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ) := by
    have hn := BourgainMorreySeq.norm_eq_tsum_rpow hp1 hr6 (indicatorDyadicVec K)
    have hr6' : (6 : ℝ≥0∞).toReal = 6 := by simp
    have hp1' : (1 : ℝ≥0∞).toReal = 1 := by simp
    have hexp : (6 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) = -3 := by
      simp [ENNReal.toReal_inv]; norm_num
    rw [hexp, hr6', hp1'] at hn
    simp only [Real.rpow_one, div_one] at hn
    have htsum_nn : 0 ≤ ∑' j : ℕ, ∑' k : ℤ,
        ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
          (∑ l ∈ dyadicInterval j k, |(indicatorDyadicVec K) l|) ^ (6 : ℝ) :=
      tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)
    have hpow := congrArg (· ^ (6 : ℝ)) hn
    rw [← Real.rpow_mul htsum_nn, one_div_mul_cancel (by norm_num), Real.rpow_one] at hpow
    rw [hpow]
    refine tsum_congr fun j ↦ tsum_congr fun k ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change |if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0| = _
    split_ifs <;> simp
  have hsum_j : ∀ j : ℕ,
      (∑' k : ℤ,
        ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
          (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ)) ≤
        if j ≤ K then (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(2 : ℝ))) ^ (K - j : ℕ)
        else (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (j - K : ℕ) := by
    intro j
    have hdisj : ∀ k : ℤ, k ≠ 0 → j ≥ K →
        (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) = 0 := by
      intro k hk hjk
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [ite_eq_right]
      intro hlK
      rw [mem_dyadicInterval] at hl hlK
      simp only [mul_zero, zero_add, mul_one] at hlK
      have h2j : (2 : ℤ) ^ K ≤ (2 : ℤ) ^ j := pow_right_mono₀ (by norm_num) hjk
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · have : (2 : ℤ) ^ j * (k + 1) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        linarith
      · have : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ j * k := le_mul_of_one_le_right (by positivity) (by omega)
        linarith
    have hcard_le : ∀ k : ℤ,
        (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ≤
          min ((2 : ℝ) ^ j) ((2 : ℝ) ^ K) := by
      intro k
      have hsum_le_card :
          (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) =
            (((dyadicInterval j k).filter (fun l ↦ l ∈ dyadicInterval K 0)).card : ℝ) := by
        rw [Finset.card_filter]; simp
      have hsub1 : (dyadicInterval j k).filter (fun l ↦ l ∈ dyadicInterval K 0) ⊆
          dyadicInterval j k := Finset.filter_subset _ _
      have hsub2 : (dyadicInterval j k).filter (fun l ↦ l ∈ dyadicInterval K 0) ⊆
          dyadicInterval K 0 := fun l hl ↦ (Finset.mem_filter.mp hl).2
      rw [hsum_le_card]
      exact le_min
        (by exact_mod_cast (Finset.card_le_card hsub1).trans_eq (card_dyadicInterval j k))
        (by exact_mod_cast (Finset.card_le_card hsub2).trans_eq (card_dyadicInterval K 0))
    split_ifs with hjk
    · let S : Finset ℤ := Finset.Ico 0 ((2 : ℤ) ^ (K - j))
      have hsupp : ∀ k : ℤ, k ∉ S →
          ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
            (∑ l ∈ dyadicInterval j k,
              if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ) = 0 := by
        intro k hkS
        have hzero :
            (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          rw [ite_eq_right]
          intro hlK
          apply hkS
          rw [mem_dyadicInterval] at hl hlK
          simp only [mul_zero, zero_add, mul_one] at hlK
          rw [Finset.mem_Ico]
          have hpowK : (2 : ℤ) ^ K = (2 : ℤ) ^ j * (2 : ℤ) ^ (K - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hjk]
          have h2j_pos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
          constructor
          · by_contra hneg
            have hk_le : k + 1 ≤ 0 := by omega
            have : (2 : ℤ) ^ j * (k + 1) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos h2j_pos.le hk_le
            linarith
          · by_contra hge
            have hge' : (2 : ℤ) ^ (K - j) ≤ k := by omega
            have : (2 : ℤ) ^ K ≤ (2 : ℤ) ^ j * k := by
              rw [hpowK]; exact Int.mul_le_mul_of_nonneg_left hge' h2j_pos.le
            linarith
        rw [hzero]; simp
      rw [tsum_eq_sum hsupp]
      have hcardS : S.card = 2 ^ (K - j) := by
        rw [Int.card_Ico, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
      calc
        ∑ k ∈ S, ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
            (∑ l ∈ dyadicInterval j k,
              if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ)
            ≤ ∑ _k ∈ S, ((2 : ℝ) ^ j) ^ (-3 : ℝ) * ((2 : ℝ) ^ j) ^ (6 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              gcongr
              · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
              · exact (hcard_le k).trans (min_le_left _ _)
        _ = (2 : ℝ) ^ (K - j : ℕ) * (((2 : ℝ) ^ j) ^ (-3 : ℝ) * ((2 : ℝ) ^ j) ^ (6 : ℝ)) := by
              rw [Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]
        _ = (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(2 : ℝ))) ^ (K - j : ℕ) := by
              have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
              have hpow3 : ((2 : ℝ) ^ j) ^ (-3 : ℝ) * ((2 : ℝ) ^ j) ^ (6 : ℝ) =
                  ((2 : ℝ) ^ j) ^ (3 : ℝ) := by
                rw [← Real.rpow_add h2j]; norm_num
              have hK_eq : (K : ℝ) = (j : ℝ) + ((K - j : ℕ) : ℝ) := by
                exact_mod_cast (Nat.add_sub_cancel' hjk).symm
              rw [hpow3, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) (K - j),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 : ℝ))) (K - j),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), hK_eq]
              congr 1; ring
    · have hjge : j ≥ K := Nat.le_of_not_ge hjk
      have hsupp : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) →
          ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
            (∑ l ∈ dyadicInterval j k,
              if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ) = 0 := by
        intro k hk
        rw [hdisj k (Finset.notMem_singleton.mp hk) hjge]; simp
      rw [tsum_eq_sum hsupp, Finset.sum_singleton]
      calc
        ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
            (∑ l ∈ dyadicInterval j 0,
              if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ)
            ≤ ((2 : ℝ) ^ j) ^ (-3 : ℝ) * ((2 : ℝ) ^ K) ^ (6 : ℝ) := by
              gcongr
              · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
              · exact (hcard_le 0).trans (min_le_right _ _)
        _ = (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (j - K : ℕ) := by
              have hj_eq : (j : ℝ) = (K : ℝ) + ((j - K : ℕ) : ℝ) := by
                exact_mod_cast (Nat.add_sub_cancel' hjge).symm
              rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) K,
                ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ))) (j - K),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), hj_eq]
              congr 1; ring
  have htsum_le :
      ‖indicatorDyadicVec K‖ ^ (6 : ℝ) ≤ (3 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ)) := by
    rw [hnorm6]
    let g : ℕ → ℝ := fun j ↦
      if j ≤ K then (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(2 : ℝ))) ^ (K - j : ℕ)
      else (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (j - K : ℕ)
    have hg_sum : Summable g := by
      have htail : Summable fun j : ℕ ↦
          (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (j - K : ℕ) := by
        rw [← _root_.summable_nat_add_iff (K + 1)]
        refine ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ) ^ (-(3 : ℝ)) < 1)).mul_left
            ((2 : ℝ) ^ (3 * (K : ℝ)) * (2 : ℝ) ^ (-(3 : ℝ)))).congr fun n ↦ ?_
        rw [add_comm n (K + 1), add_assoc, Nat.add_sub_cancel_left]
        simp [pow_add, mul_assoc]
      refine htail.congr_atTop ?_
      refine Filter.eventually_atTop.mpr ⟨K + 1, fun n hn ↦ ?_⟩
      simp [g, Nat.not_le.mpr (Nat.lt_of_succ_le hn)]
    have hnorm_sum : Summable fun j : ℕ ↦
        ∑' k : ℤ, ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
          (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ) :=
      Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun _ ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
        hsum_j hg_sum
    have h1 : (∑' j : ℕ, ∑' k : ℤ, ((2 : ℝ) ^ j) ^ (-3 : ℝ) *
          (∑ l ∈ dyadicInterval j k, if l ∈ dyadicInterval K 0 then (1 : ℝ) else 0) ^ (6 : ℝ)) ≤
        ∑' j : ℕ, g j := hnorm_sum.tsum_le_tsum hsum_j hg_sum
    have hg_split : (∑' j : ℕ, g j) =
        (∑ j ∈ Finset.range (K + 1), g j) + ∑' n : ℕ, g (n + (K + 1)) :=
      (hg_sum.sum_add_tsum_nat_add (K + 1)).symm
    have hpart1 : (∑ j ∈ Finset.range (K + 1), g j) ≤ (2 : ℝ) ^ (3 * (K : ℝ)) * 2 := by
      have hsum_eq : (∑ j ∈ Finset.range (K + 1), g j) =
          (2 : ℝ) ^ (3 * (K : ℝ)) * ∑ m ∈ Finset.range (K + 1), ((2 : ℝ) ^ (-(2 : ℝ))) ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hidx : K + 1 - 1 - j = K - j := by omega
        have hsub : K - (K - j) = j := Nat.sub_sub_self hjK
        rw [hidx]
        simp [g, hsub]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ∑ m ∈ Finset.range (K + 1), ((2 : ℝ) ^ (-(2 : ℝ))) ^ m
            ≤ ∑' m : ℕ, ((2 : ℝ) ^ (-(2 : ℝ))) ^ m :=
              (summable_geometric_of_lt_one (by positivity) (by norm_num)).sum_le_tsum _
                fun _ _ ↦ by positivity
        _ = (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := tsum_geometric_of_lt_one (by positivity) (by norm_num)
        _ ≤ 2 := by norm_num
    have hpart2 : (∑' n : ℕ, g (n + (K + 1))) ≤ (2 : ℝ) ^ (3 * (K : ℝ)) * 1 := by
      have hterm : ∀ n : ℕ, g (n + (K + 1)) =
          (2 : ℝ) ^ (3 * (K : ℝ)) * (2 : ℝ) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ))) ^ n := by
        intro n
        have hnot : ¬ n + (K + 1) ≤ K := by omega
        simp [g, hnot, show n + (K + 1) - K = n + 1 by omega, pow_succ', mul_assoc]
      simp_rw [hterm, tsum_mul_left]
      have hgeom : (∑' n : ℕ, ((2 : ℝ) ^ (-(3 : ℝ))) ^ n) = (1 - (2 : ℝ) ^ (-(3 : ℝ)))⁻¹ :=
        tsum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ) ^ (-(3 : ℝ)) < 1)
      rw [hgeom]
      calc
        (2 : ℝ) ^ (3 * (K : ℝ)) * (2 : ℝ) ^ (-(3 : ℝ)) * (1 - (2 : ℝ) ^ (-(3 : ℝ)))⁻¹
            = (2 : ℝ) ^ (3 * (K : ℝ)) * ((2 : ℝ) ^ (-(3 : ℝ)) * (1 - (2 : ℝ) ^ (-(3 : ℝ)))⁻¹) := by
                ring
        _ ≤ (2 : ℝ) ^ (3 * (K : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    refine h1.trans ?_
    rw [hg_split]
    calc
      (∑ j ∈ Finset.range (K + 1), g j) + ∑' n : ℕ, g (n + (K + 1))
          ≤ (2 : ℝ) ^ (3 * (K : ℝ)) * 2 + (2 : ℝ) ^ (3 * (K : ℝ)) * 1 := add_le_add hpart1 hpart2
      _ = 3 * (2 : ℝ) ^ (3 * (K : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hnorm_le : (‖indicatorDyadicVec K‖ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) ≤
      ((3 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ))) ^ (1 / (6 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) htsum_le (by norm_num)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by norm_num), Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)] at hnorm_le
  have h1 : (3 : ℝ) ^ ((6 : ℝ) * (1 / (6 : ℝ))) = 3 := by
    rw [mul_one_div_cancel (by norm_num), Real.rpow_one]
  have h2 : (3 * (K : ℝ)) * (1 / (6 : ℝ)) = (K : ℝ) / 2 := by ring
  rwa [h1, h2] at hnorm_le

/-- Even in the supercritical parameter regime $p = 1, q = 2, r = 6$ (where the unnormalized
centered weight exponent $r(1/q - 1/p) = -3 < -2$ gives finite values on point masses),
`centeredENormRaw 1 2 6` is not bounded by any constant multiple of the dyadic norm on
`BourgainMorreySeq 1 2 6`. -/
theorem not_equiv_centeredENormRaw_dyadic :
    ¬ ∃ C : ℝ, ∀ x : BourgainMorreySeq 1 2 6,
      centeredENormRaw 1 2 6 x ≤ ENNReal.ofReal (C * ‖x‖) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (6 * max C 1)
  have h2n : 6 * max C 1 < (2 : ℝ) ^ n := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    linarith
  let K : ℕ := 6 * n
  have hnorm_x : ‖indicatorDyadicVec K‖ ≤ 3 * (2 : ℝ) ^ (3 * (n : ℝ)) := by
    have h := norm_indicatorDyadicVec_le K
    have hK2 : (K : ℝ) / 2 = 3 * (n : ℝ) := by
      simp only [K, Nat.cast_mul, Nat.cast_ofNat]; ring
    rwa [hK2] at h
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hbound : C * ‖indicatorDyadicVec K‖ ≤ max C 1 * (3 * (2 : ℝ) ^ (3 * (n : ℝ))) :=
    mul_le_mul (le_max_left C 1) hnorm_x (norm_nonneg _) hC_pos.le
  let N : ℕ := 2 ^ K
  have hsub : ∀ m ∈ dyadicInterval K 0, dyadicInterval K 0 ⊆ centeredInterval m N := by
    intro m hm l hl
    rw [mem_dyadicInterval] at hm hl
    rw [mem_centeredInterval]
    simp only [mul_zero, zero_add, mul_one] at hm hl
    have hN : (N : ℤ) = (2 : ℤ) ^ K := rfl
    omega
  have hexp : (6 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) = -3 := by
    simp [ENNReal.toReal_inv]; norm_num
  have hdiv : (6 : ℝ≥0∞).toReal / (1 : ℝ≥0∞).toReal = 6 := by simp
  have hp1 : (1 : ℝ≥0∞).toReal = 1 := by simp
  have hterm_ge : ∀ m ∈ dyadicInterval K 0,
      ENNReal.ofReal ((2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ))) ≤
        ENNReal.ofReal
          (((2 * N + 1 : ℕ) : ℝ) ^ (-3 : ℝ) *
            (∑ l ∈ centeredInterval m N, |indicatorDyadicVec K l| ^ (1 : ℝ)) ^ (6 : ℝ)) := by
    intro m hm
    refine ENNReal.ofReal_le_ofReal ?_
    have h2N1_le : ((2 * N + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ K := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have h2 : ((2 * N + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ K + 1 := by simp [N]
      linarith
    have hw_ge : (2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (-3 * (K : ℝ)) ≤
        ((2 * N + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
      have hr : (4 * (2 : ℝ) ^ K) ^ (-3 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpos h2N1_le (by norm_num)
      refine le_trans ?_ hr
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (2 : ℝ) K,
        ← Real.rpow_mul (by norm_num), show (4 : ℝ) ^ (-3 : ℝ) = (2 : ℝ) ^ (-6 : ℝ) by norm_num,
        mul_comm (K : ℝ) (-3)]
    have hsum_ge : (2 : ℝ) ^ K ≤
        ∑ l ∈ centeredInterval m N, |indicatorDyadicVec K l| ^ (1 : ℝ) := by
      calc (2 : ℝ) ^ K = ∑ _l ∈ dyadicInterval K 0, (1 : ℝ) := by
            rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, mul_one, Nat.cast_pow,
              Nat.cast_two]
        _ = ∑ l ∈ dyadicInterval K 0, |indicatorDyadicVec K l| ^ (1 : ℝ) :=
            Finset.sum_congr rfl fun l hl ↦ by
              have hl1 : indicatorDyadicVec K l = 1 := ite_eq_left hl
              simp [hl1]
        _ ≤ ∑ l ∈ centeredInterval m N, |indicatorDyadicVec K l| ^ (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub m hm) fun _ _ _ ↦ by positivity
    have hpow_ge : (2 : ℝ) ^ (6 * (K : ℝ)) ≤
        (∑ l ∈ centeredInterval m N, |indicatorDyadicVec K l| ^ (1 : ℝ)) ^ (6 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hsum_ge (by norm_num))
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm (K : ℝ) 6]
    refine le_trans ?_ (mul_le_mul hw_ge hpow_ge (by positivity) (by positivity))
    rw [mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num),
      show (-6 : ℝ) + 3 * (K : ℝ) = -6 + (-3 * (K : ℝ) + 6 * (K : ℝ)) by ring]
  have hsum_ge : ENNReal.ofReal ((2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (4 * (K : ℝ))) ≤
      ∑' Nm : ℕ × ℤ, ENNReal.ofReal
        (((2 * Nm.1 + 1 : ℕ) : ℝ) ^
            ((6 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal)) *
          (∑ l ∈ centeredInterval Nm.2 Nm.1, |indicatorDyadicVec K l| ^ (1 : ℝ≥0∞).toReal) ^
            ((6 : ℝ≥0∞).toReal / (1 : ℝ≥0∞).toReal)) := by
    rw [tsum_prod']
    refine le_trans ?_ ((sum_le_tsum (dyadicInterval K 0)).trans (le_tsum (f := fun j : ℕ ↦
      ∑' m : ℤ, ENNReal.ofReal (((2 * j + 1 : ℕ) : ℝ) ^
          ((6 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal)) *
        (∑ l ∈ centeredInterval m j, |indicatorDyadicVec K l| ^ (1 : ℝ≥0∞).toReal) ^
          ((6 : ℝ≥0∞).toReal / (1 : ℝ≥0∞).toReal))) N))
    calc ENNReal.ofReal ((2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (4 * (K : ℝ)))
        = ENNReal.ofReal
            (((2 ^ K : ℕ) : ℝ) * ((2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ)))) := by
            congr 1; rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast (2 : ℝ) K,
              show (4 * (K : ℝ)) = (K : ℝ) + 3 * (K : ℝ) by ring, Real.rpow_add (by norm_num)]; ring
      _ = ∑ _m ∈ dyadicInterval K 0,
            ENNReal.ofReal ((2 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (3 * (K : ℝ))) := by
          rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∑ m ∈ dyadicInterval K 0, ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^
                ((6 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal)) *
              (∑ l ∈ centeredInterval m N, |indicatorDyadicVec K l| ^ (1 : ℝ≥0∞).toReal) ^
                ((6 : ℝ≥0∞).toReal / (1 : ℝ≥0∞).toReal)) :=
          Finset.sum_le_sum fun m hm ↦ by rw [hexp, hdiv, hp1]; exact hterm_ge m hm
  have hrpow_ge : ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ))) ≤
      centeredENormRaw 1 2 6 (indicatorDyadicVec K) := by
    rw [centeredENormRaw_def, show (1 : ℝ) / (6 : ℝ≥0∞).toReal = 1 / 6 by simp]
    refine le_trans ?_ (ENNReal.rpow_le_rpow hsum_ge (by norm_num))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num),
      show (4 * (K : ℝ)) * (1 / 6 : ℝ) = 4 * (n : ℝ) by simp [K]; ring,
      show (-6 : ℝ) * (1 / 6 : ℝ) = -1 by norm_num]
  have hle_ofReal :
      ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ))) ≤
        ENNReal.ofReal (max C 1 * (3 * (2 : ℝ) ^ (3 * (n : ℝ)))) :=
    (hrpow_ge.trans (hC (indicatorDyadicVec K))).trans (ENNReal.ofReal_le_ofReal hbound)
  have hreal : (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ)) ≤
      max C 1 * (3 * (2 : ℝ) ^ (3 * (n : ℝ))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal
  have h2n_pow : (2 : ℝ) ^ (4 * (n : ℝ)) = (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * (n : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [h2n_pow] at hreal
  have hcancel : (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ n ≤ max C 1 * 3 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * (n : ℝ)))
  have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := by norm_num
  rw [h2m1] at hcancel
  linarith

end Papers.arxiv_2602_00322

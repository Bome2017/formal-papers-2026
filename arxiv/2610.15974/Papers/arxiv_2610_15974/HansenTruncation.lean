module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Papers.arxiv_2610_15974.HansenCore

import Mathlib.Analysis.PSeries

/-!
# Hansen Truncation and Single-Block Deviation Bounds under Polynomial Strong Mixing

This module formalizes the Hansen level-truncation $L^1$ and tail-probability bounds for shifted
and unshifted sample averages of identically distributed centered $\alpha$-mixing sequences with
finite $r$-th absolute moment ($r > 1$), covering general polynomial mixing rates ($a > 0$,
$a \neq 1$), summable mixing ($a > 1$), and the critical boundary rate ($a = 1$).

## Main declarations

- `Papers.«arxiv-2610.15974».one_sub_posPart_one_sub_eq_min`: algebraic identity
  $1 - (1 - a)_+ = \min(a, 1)$.
- `Papers.«arxiv-2610.15974».integral_abs_avg_shifted_le_of_sum_alphaMixing_le`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le`: general
  Hansen
  truncation $L^1$ and Markov tail bounds for shifted block averages given an explicit partial-sum
  bound $\sum_{k=0}^{n-1} \alpha^X(k) \le c' n^{(1-a)_+}$.
- `Papers.«arxiv-2610.15974».exists_pos_sum_natProcessAlphaMixing_le_rpow`,
  `Papers.«arxiv-2610.15974».hansenConst`, `Papers.«arxiv-2610.15974».hansenConst_def`,
  `Papers.«arxiv-2610.15974».hansenConst_pos`: polynomial mixing partial-sum bound for $a > 0$, $a
  \neq 1$,
  and canonical positive constant $c(r, \mathbb{E}|X_0|^r, \alpha^X, a) > 0$.
- `Papers.«arxiv-2610.15974».integral_abs_avg_shifted_le_hansen`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_hansen`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_ge_le_hansen`,
  `Papers.«arxiv-2610.15974».exists_pos_const_measureReal_abs_avg_ge_le_hansen`: single-block and
  sample-average polynomial deviation bounds under $\alpha^X(n) = O(n^{-a})$ ($a > 0$, $a \neq 1$).
- `Papers.«arxiv-2610.15974».summable_natProcessAlphaMixing_of_isBigO_rpow`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_summable`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_one_lt`: summability of mixing
  coefficients for $a > 1$ and explicit constant $c = \sqrt{32 \sum_{k=0}^\infty \alpha^X(k)}
  + 2 \mathbb{E}|X_0|^r$.
- `Papers.«arxiv-2610.15974».exists_pos_sum_natProcessAlphaMixing_le_one_add_log`,
  `Papers.«arxiv-2610.15974».integral_abs_avg_shifted_le_of_sum_alphaMixing_le_one_add_log`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le_one_add_log`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_eq_one`: logarithmic partial-sum
  bound
  and $\sqrt{1 + \log n}$-adjusted deviation bound in the boundary regime $\alpha^X(n) = O(n^{-1})$.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):

- `\label{lem:Hansen}` (Lemma 2.2, lines 276–346) and `\label{eq:decomp}`,
  `\label{eq:final-bound}`:
  `one_sub_posPart_one_sub_eq_min`, `integral_abs_avg_shifted_le_of_sum_alphaMixing_le`,
  `measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le`,
  `exists_pos_sum_natProcessAlphaMixing_le_rpow`, `hansenConst`, `hansenConst_def`,
  `hansenConst_pos`, `integral_abs_avg_shifted_le_hansen`,
  `measureReal_abs_avg_shifted_ge_le_hansen`, `measureReal_abs_avg_ge_le_hansen`,
  `exists_pos_const_measureReal_abs_avg_ge_le_hansen`.
- Remark 2.3 (lines 348–368, case $a = 1$):
  `exists_pos_sum_natProcessAlphaMixing_le_one_add_log`,
  `integral_abs_avg_shifted_le_of_sum_alphaMixing_le_one_add_log`,
  `measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le_one_add_log`,
  `measureReal_abs_avg_shifted_ge_le_of_eq_one`.
- `\label{cor:specmix}` (Corollary 2.5, lines 463–468, explicit $a > 1$ constant):
  `summable_natProcessAlphaMixing_of_isBigO_rpow`,
  `measureReal_abs_avg_shifted_ge_le_of_summable`,
  `measureReal_abs_avg_shifted_ge_le_of_one_lt`.

-/

@[expose] public section

open Filter Finset MeasureTheory

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section MixingSumBounds

private lemma exists_pos_pointwise_rpow_of_isBigO {αseq : ℕ → ℝ} {a : ℝ}
    (hα : αseq =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    ∃ Cα > 0, ∀ k : ℕ, 1 ≤ k → |αseq k| ≤ Cα * (k : ℝ) ^ (-a) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hα
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC₀
  let B₁ : ℝ := ∑ j ∈ Finset.Ico 1 N₀, |αseq j| * (j : ℝ) ^ a
  let Cα : ℝ := max 1 (max C₀ B₁)
  refine ⟨Cα, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hge : N₀ ≤ k
  · have h := hN₀ k hge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ B₁).trans (le_max_right 1 _)) (Real.rpow_nonneg hk_pos.le _))
  · have hk_mem : k ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hk, not_le.mp hge⟩
    have hterm_le : |αseq k| * (k : ℝ) ^ a ≤ B₁ :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg j.cast_nonneg a))
        hk_mem
    have hB₁_le : |αseq k| * (k : ℝ) ^ a ≤ Cα :=
      hterm_le.trans ((le_max_right C₀ B₁).trans (le_max_right 1 _))
    calc
      |αseq k| = (|αseq k| * (k : ℝ) ^ a) * (k : ℝ) ^ (-a) := by
        rw [mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ Cα * (k : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right hB₁_le (Real.rpow_nonneg hk_pos.le _)

private lemma sum_Ico_rpow_neg_le_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-a) ≤ (1 / (1 - a)) * (n : ℝ) ^ (1 - a) := by
  have hstep : ∀ m : ℕ,
      (1 - a) * ((m : ℝ) + 1) ^ (-a) ≤ ((m : ℝ) + 1) ^ (1 - a) - (m : ℝ) ^ (1 - a) := by
    intro m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hamgm : (m : ℝ) ^ (1 - a) * ((m : ℝ) + 1) ^ a ≤ (m : ℝ) + a := by
      calc
        (m : ℝ) ^ (1 - a) * ((m : ℝ) + 1) ^ a ≤
            (1 - a) * (m : ℝ) + a * ((m : ℝ) + 1) :=
          Real.geom_mean_le_arith_mean2_weighted (by linarith) ha0.le
            m.cast_nonneg hm1_pos.le (by ring)
        _ = (m : ℝ) + a := by ring
    have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_nonneg hm1_pos.le (-a))
    have hlhs : (m : ℝ) ^ (1 - a) * ((m : ℝ) + 1) ^ a * ((m : ℝ) + 1) ^ (-a) =
        (m : ℝ) ^ (1 - a) := by
      rw [mul_assoc, ← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hrhs : ((m : ℝ) + a) * ((m : ℝ) + 1) ^ (-a) =
        ((m : ℝ) + 1) ^ (1 - a) - (1 - a) * ((m : ℝ) + 1) ^ (-a) := by
      calc
        ((m : ℝ) + a) * ((m : ℝ) + 1) ^ (-a) =
            ((m : ℝ) + 1) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ (-a) -
              (1 - a) * ((m : ℝ) + 1) ^ (-a) := by
          rw [Real.rpow_one]
          ring
        _ = ((m : ℝ) + 1) ^ (1 - a) - (1 - a) * ((m : ℝ) + 1) ^ (-a) := by
          rw [← Real.rpow_add hm1_pos, show (1 : ℝ) + -a = 1 - a by ring]
    linarith
  have hshift : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-a) =
      ∑ m ∈ Finset.range (n - 1), ((m : ℝ) + 1) ^ (-a) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_comm 1 m, Nat.cast_add, Nat.cast_one]
  have htel : (1 - a) * ∑ m ∈ Finset.range (n - 1), ((m : ℝ) + 1) ^ (-a) ≤
      (n : ℝ) ^ (1 - a) := by
    calc
      (1 - a) * ∑ m ∈ Finset.range (n - 1), ((m : ℝ) + 1) ^ (-a) =
          ∑ m ∈ Finset.range (n - 1), (1 - a) * ((m : ℝ) + 1) ^ (-a) := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range (n - 1), (((m : ℝ) + 1) ^ (1 - a) - (m : ℝ) ^ (1 - a)) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
      _ = ((n - 1 : ℕ) : ℝ) ^ (1 - a) - (0 : ℝ) ^ (1 - a) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
          Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ (1 - a)) (n - 1)
      _ = ((n - 1 : ℕ) : ℝ) ^ (1 - a) := by
        rw [Real.zero_rpow (by linarith), sub_zero]
      _ ≤ (n : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : n - 1 ≤ n)) (by linarith)
  rw [hshift]
  have hpos : 0 < 1 - a := by linarith
  have hdiv : ∑ m ∈ Finset.range (n - 1), ((m : ℝ) + 1) ^ (-a) ≤ (n : ℝ) ^ (1 - a) / (1 - a) :=
    (le_div_iff₀' hpos).mpr htel
  exact hdiv.trans_eq (by ring)

private lemma exists_pos_sum_range_le_rpow_of_isBigO {αseq : ℕ → ℝ} {a : ℝ}
    (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : αseq =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, αseq k ≤ c' * (n : ℝ) ^ max (0 : ℝ) (1 - a) := by
  obtain ⟨Cα, hCα_pos, hCα⟩ := exists_pos_pointwise_rpow_of_isBigO hα
  rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
  · let c' : ℝ := |αseq 0| + Cα * (1 / (1 - a)) + 1
    refine ⟨c', by positivity, fun n hn ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmax : max (0 : ℝ) (1 - a) = 1 - a := max_eq_right (by linarith)
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - a) :=
      Real.one_le_rpow hn_ge1 (by linarith)
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n), hmax]
    calc
      αseq 0 + ∑ k ∈ Finset.Ico 1 n, αseq k ≤
          |αseq 0| + ∑ k ∈ Finset.Ico 1 n, Cα * (k : ℝ) ^ (-a) :=
        add_le_add (le_abs_self _)
          (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans (hCα k (Finset.mem_Ico.mp hk).1))
      _ = |αseq 0| + Cα * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-a) := by rw [Finset.mul_sum]
      _ ≤ |αseq 0| + Cα * ((1 / (1 - a)) * (n : ℝ) ^ (1 - a)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_Ico_rpow_neg_le_of_lt_one ha_pos ha_lt hn) hCα_pos.le)
      _ ≤ (|αseq 0| + 1) * (n : ℝ) ^ (1 - a) + Cα * (1 / (1 - a)) * (n : ℝ) ^ (1 - a) := by
        nlinarith [abs_nonneg (αseq 0)]
      _ = c' * (n : ℝ) ^ (1 - a) := by dsimp only [c']; ring
  · exact absurd rfl ha_ne
  · have hsum_p : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-a)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    let c' : ℝ := |αseq 0| + Cα * (∑' k : ℕ, (k : ℝ) ^ (-a)) + 1
    have htsum_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (-a) :=
      tsum_nonneg fun k ↦ Real.rpow_nonneg k.cast_nonneg (-a)
    refine ⟨c', by positivity, fun n hn ↦ ?_⟩
    have hmax : max (0 : ℝ) (1 - a) = 0 := max_eq_left (by linarith)
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n), hmax, Real.rpow_zero, mul_one]
    have hIco_le : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-a) ≤ ∑' k : ℕ, (k : ℝ) ^ (-a) :=
      hsum_p.sum_le_tsum (Finset.Ico 1 n) fun k _ ↦ Real.rpow_nonneg k.cast_nonneg (-a)
    calc
      αseq 0 + ∑ k ∈ Finset.Ico 1 n, αseq k ≤
          |αseq 0| + Cα * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-a) := by
        rw [Finset.mul_sum]
        exact add_le_add (le_abs_self _)
          (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans (hCα k (Finset.mem_Ico.mp hk).1))
      _ ≤ |αseq 0| + Cα * ∑' k : ℕ, (k : ℝ) ^ (-a) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hIco_le hCα_pos.le)
      _ ≤ c' := by dsimp only [c']; linarith

/-- **Polynomial strong mixing partial-sum bound**: if $\alpha^X(n) = O(n^{-a})$ with $a > 0$ and
$a \neq 1$, there exists a constant $c' > 0$ such that
$\sum_{k=0}^{n-1} \alpha^X(k) \le c' n^{(1-a)_+}$ for every $n \ge 1$. -/
theorem exists_pos_sum_natProcessAlphaMixing_le_rpow
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {X : ℕ → Ω → E}
    {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
        c' * (n : ℝ) ^ max (0 : ℝ) (1 - a) :=
  exists_pos_sum_range_le_rpow_of_isBigO ha_pos ha_ne hα

/-- Canonical positive constant $c > 0$ in Hansen's truncation bound, depending only on the moment
exponent `r`, the absolute $r$-th moment `mom`, the mixing coefficient sequence `αseq`, and the
decay exponent `a`. -/
noncomputable def hansenConst (r mom : ℝ) (αseq : ℕ → ℝ) (a : ℝ) : ℝ :=
  Real.sqrt
    (32 * @dite ℝ (1 < r ∧ ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range n, αseq k ≤ c' * (n : ℝ) ^ max (0 : ℝ) (1 - a))
      (Classical.propDecidable _)
      (fun h ↦ Classical.choose h.2) (fun _ ↦ 1)) + 2 * mom

/-- Definitional unfolding of `hansenConst`. -/
lemma hansenConst_def (r mom : ℝ) (αseq : ℕ → ℝ) (a : ℝ) :
    hansenConst r mom αseq a =
      Real.sqrt
        (32 * @dite ℝ (1 < r ∧ ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
            ∑ k ∈ Finset.range n, αseq k ≤ c' * (n : ℝ) ^ max (0 : ℝ) (1 - a))
          (Classical.propDecidable _)
          (fun h ↦ Classical.choose h.2) (fun _ ↦ 1)) + 2 * mom :=
  rfl

/-- Positivity of `hansenConst` whenever the moment parameter `mom` is nonnegative. -/
theorem hansenConst_pos {r mom : ℝ} {αseq : ℕ → ℝ} {a : ℝ} (hmom : 0 ≤ mom) :
    0 < hansenConst r mom αseq a := by
  rw [hansenConst_def]
  split_ifs with h
  · have hc' : 0 < Classical.choose h.2 := (Classical.choose_spec h.2).1
    positivity
  · positivity

/-- **Summability of strong mixing coefficients under $O(n^{-a})$ decay with $a > 1$**. -/
theorem summable_natProcessAlphaMixing_of_isBigO_rpow
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {X : ℕ → Ω → E}
    {a : ℝ} (ha : 1 < a)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    Summable (natProcessAlphaMixing X μ) := by
  obtain ⟨Cα, hCα_pos, hCα⟩ := exists_pos_pointwise_rpow_of_isBigO hα
  have hsum_p : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-a)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ natProcessAlphaMixing_nonneg X μ (k + 1))
    (fun k ↦ ?_) (hsum_p.mul_left Cα)
  exact (le_abs_self _).trans (hCα (k + 1) (by omega))

private lemma sum_Ico_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hstep : ∀ m : ℕ, 1 ≤ m →
        ((m : ℝ) + 1) ^ (-1 : ℝ) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : -(((m : ℝ) + 1)⁻¹) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']; ring
      have hexp : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-(((m : ℝ) + 1)⁻¹)) := by
        simpa only [h1] using Real.add_one_le_exp (-(((m : ℝ) + 1)⁻¹))
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
      rw [Real.rpow_neg_one]; linarith
    have hsplit : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-1 : ℝ) =
        1 + ∑ m ∈ Finset.Ico 1 (n - 1), ((m : ℝ) + 1) ^ (-1 : ℝ) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hn2, Nat.cast_one, Real.one_rpow]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show n - 2 = n - 1 - 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    have htel : ∑ m ∈ Finset.Ico 1 (n - 1), ((m : ℝ) + 1) ^ (-1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub := Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log (m : ℝ)) (by omega : 1 ≤ n - 1)
      simp only [Nat.cast_add, Nat.cast_one, Real.log_one, sub_zero] at hsub
      exact ((Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).1).trans_eq hsub).trans
        (Real.log_le_log hn1_pos (by exact_mod_cast (by omega : n - 1 ≤ n)))
    linarith

/-- **Harmonic strong mixing partial-sum bound ($a = 1$)**: if $\alpha^X(n) = O(n^{-1})$, there
exists $c' > 0$ such that $\sum_{k=0}^{n-1} \alpha^X(k) \le c' (1 + \log n)$ for all $n \ge 1$. -/
theorem exists_pos_sum_natProcessAlphaMixing_le_one_add_log
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {X : ℕ → Ω → E}
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) :
    ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤ c' * (1 + Real.log (n : ℝ)) := by
  obtain ⟨Cα, hCα_pos, hCα⟩ := exists_pos_pointwise_rpow_of_isBigO hα
  let c' : ℝ := |natProcessAlphaMixing X μ 0| + Cα + 1
  refine ⟨c', by positivity, fun n hn ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n)]
  calc
    natProcessAlphaMixing X μ 0 + ∑ k ∈ Finset.Ico 1 n, natProcessAlphaMixing X μ k ≤
        |natProcessAlphaMixing X μ 0| + Cα * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-1 : ℝ) := by
      rw [Finset.mul_sum]
      exact add_le_add (le_abs_self _)
        (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans (hCα k (Finset.mem_Ico.mp hk).1))
    _ ≤ |natProcessAlphaMixing X μ 0| + Cα * (1 + Real.log (n : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_Ico_inv_le_one_add_log hn) hCα_pos.le)
    _ ≤ c' * (1 + Real.log (n : ℝ)) := by
      dsimp only [c']
      nlinarith [abs_nonneg (natProcessAlphaMixing X μ 0)]

end MixingSumBounds

/-! ### Main Hansen deviation bounds ($a \neq 1$, $a > 1$, and $a = 1$) -/

section MainBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma exists_hansenConst_witness {X : ℕ → Ω → ℝ} {r mom a : ℝ} (hr : 1 < r)
    (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    ∃ c' > 0,
      hansenConst r mom (natProcessAlphaMixing X μ) a = Real.sqrt (32 * c') + 2 * mom ∧
      ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
        c' * (n : ℝ) ^ max (0 : ℝ) (1 - a) := by
  have hcond : 1 < r ∧ ∃ c' > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
        c' * (n : ℝ) ^ max (0 : ℝ) (1 - a) :=
    ⟨hr, exists_pos_sum_natProcessAlphaMixing_le_rpow ha_pos ha_ne hα⟩
  obtain ⟨hc'_pos, hc'_sum⟩ := Classical.choose_spec hcond.2
  refine ⟨Classical.choose hcond.2, hc'_pos, ?_, hc'_sum⟩
  rw [hansenConst_def, dite_eq_left_of_eq_true (eq_true hcond)]

/-- **$L^1$ bound for shifted block averages under polynomial strong mixing**: for an identically
distributed centered sequence `X` with $\mathbb{E}|X_0|^r < \infty$ ($r > 1$) and
$\alpha^X(n) = O(n^{-a})$ ($a > 0$, $a \neq 1$), every shifted average of length $n \ge 1$ obeys
$\mathbb{E}[\frac{1}{n}|\sum_{k=1}^n X_{m+k}|] \le c \, n^{-\frac{1}{2}(1-(1-a)_+)(1-1/r)}$ with
$c = \mathrm{hansenConst}(r, \mathbb{E}|X_0|^r, \alpha^X, a)$. -/
theorem integral_abs_avg_shifted_le_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
      hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) := by
  obtain ⟨c', hc'_pos, hc_eq, hc'_sum⟩ := exists_hansenConst_witness hr ha_pos ha_ne hα
  rw [hc_eq]
  exact integral_abs_avg_shifted_le_of_sum_alphaMixing_le hX_meas hX_id hX_zero hr hX_mom
    hc'_pos.le m hn (hc'_sum n hn)

/-- **Hansen deviation inequality for shifted partial averages under polynomial strong mixing**:
for an identically distributed centered sequence `X` with $\mathbb{E}|X_0|^r < \infty$ ($r > 1$)
and $\alpha^X(n) = O(n^{-a})$ ($a > 0$, $a \neq 1$), for all $m \in \mathbb{N}$, $n \ge 1$, and
$\delta > 0$,
$\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le c \, \delta^{-1}
n^{-\frac{1}{2}(1-(1-a)_+)(1-1/r)}$ with
$c = \mathrm{hansenConst}(r, \mathbb{E}|X_0|^r, \alpha^X, a)$. -/
theorem measureReal_abs_avg_shifted_ge_le_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
      hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a * δ⁻¹ *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) := by
  obtain ⟨c', hc'_pos, hc_eq, hc'_sum⟩ := exists_hansenConst_witness hr ha_pos ha_ne hα
  rw [hc_eq]
  exact measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le hX_meas hX_id hX_zero hr hX_mom
    hc'_pos.le m hn (hc'_sum n hn) hδ

/-- **Hansen deviation inequality for unshifted sample averages**: specialization of
`measureReal_abs_avg_shifted_ge_le_hansen` to $S_n = \sum_{k=1}^n X_k$ ($m = 0$). -/
theorem measureReal_abs_avg_ge_le_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X k ω|} ≤
      hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a * δ⁻¹ *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) := by
  simpa only [zero_add] using
    measureReal_abs_avg_shifted_ge_le_hansen hX_meas hX_id hX_zero hr hX_mom ha_pos ha_ne hα 0 hn
      hδ

/-- **Existential form of Hansen's polynomial mixing deviation bound**: there exists $c > 0$
(witnessed by `hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a`) bounding the
tail probabilities of both $\frac{1}{n}|\sum_{k=1}^n X_k|$ and all shifted averages
$\frac{1}{n}|\sum_{k=1}^n X_{m+k}|$ uniformly in $m \in \mathbb{N}$, $n \ge 1$, and $\delta > 0$. -/
theorem exists_pos_const_measureReal_abs_avg_ge_le_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    ∃ c > 0,
      (∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
        μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X k ω|} ≤
          c * δ⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r))) ∧
      (∀ m n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
        μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
          c * δ⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r))) :=
  ⟨hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a,
    hansenConst_pos (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X 0 ω)) r),
    fun _ hn _ hδ ↦
      measureReal_abs_avg_ge_le_hansen hX_meas hX_id hX_zero hr hX_mom ha_pos ha_ne hα hn hδ,
    fun m _ hn _ hδ ↦
      measureReal_abs_avg_shifted_ge_le_hansen hX_meas hX_id hX_zero hr hX_mom ha_pos ha_ne hα m
        hn hδ⟩

/-- **Explicit-constant Hansen deviation inequality under summable strong mixing**: if `X` is
identically distributed, centered, has finite $r$-th absolute moment ($r > 1$), and has summable
strong mixing coefficients $\sum_{k=0}^\infty \alpha^X(k) < \infty$, then for all
$m \in \mathbb{N}$, $n \ge 1$, and $\delta > 0$,
$\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le
(\sqrt{32 \sum_{k=0}^\infty \alpha^X(k)} + 2 \mathbb{E}|X_0|^r) \delta^{-1}
n^{-\frac{1}{2}(1-1/r)}$. -/
theorem measureReal_abs_avg_shifted_ge_le_of_summable [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) (hsum : Summable (natProcessAlphaMixing X μ))
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
      (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
        δ⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) := by
  have htsum_nn : 0 ≤ ∑' k : ℕ, natProcessAlphaMixing X μ k :=
    tsum_nonneg (natProcessAlphaMixing_nonneg X μ)
  have hpart : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
      (∑' k : ℕ, natProcessAlphaMixing X μ k) * (n : ℝ) ^ max (0 : ℝ) (1 - (2 : ℝ)) := by
    rw [max_eq_left (by norm_num : 1 - (2 : ℝ) ≤ 0), Real.rpow_zero, mul_one]
    exact hsum.sum_le_tsum (Finset.range n) fun k _ ↦ natProcessAlphaMixing_nonneg X μ k
  have hbound := measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le hX_meas hX_id hX_zero hr
    hX_mom htsum_nn m hn hpart hδ
  simpa only [max_eq_left (by norm_num : 1 - (2 : ℝ) ≤ 0), sub_zero, mul_one] using hbound

/-- **Explicit-constant Hansen deviation inequality for polynomial strong mixing with $a > 1$**:
under $\alpha^X(n) = O(n^{-a})$ with $a > 1$, the mixing series $c' = \sum_{k=0}^\infty \alpha^X(k)$
converges and $\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le
(\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r) \delta^{-1} n^{-\frac{1}{2}(1-1/r)}$. -/
theorem measureReal_abs_avg_shifted_ge_le_of_one_lt [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a : ℝ} (ha : 1 < a)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
      (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
        δ⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) :=
  measureReal_abs_avg_shifted_ge_le_of_summable hX_meas hX_id hX_zero hr hX_mom
    (summable_natProcessAlphaMixing_of_isBigO_rpow ha hα) m hn hδ

/-- **Hansen truncation $L^1$ bound under logarithmic mixing-sum growth ($a = 1$)**: if
$\sum_{k=0}^{n-1} \alpha^X(k) \le c' (1 + \log n)$ with $c' \ge 0$ and $n \ge 1$, then choosing
$\tau = \frac{1}{2r}$ gives
$\mathbb{E}[\frac{1}{n}|\sum_{k=1}^n X_{m+k}|] \le (\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r)
n^{-\frac{1}{2}(1-1/r)} \sqrt{1 + \log n}$. -/
theorem integral_abs_avg_shifted_le_of_sum_alphaMixing_le_one_add_log [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hα_sum : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
      c' * (1 + Real.log (n : ℝ))) :
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
      (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) * Real.sqrt (1 + Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hr_ne : r ≠ 0 := by linarith
  have hSα_nn : 0 ≤ c' * (1 + Real.log (n : ℝ)) := by positivity
  have hbase := integral_abs_avg_shifted_le_of_sum_le hX_meas hX_id hX_zero hr hX_mom
    hSα_nn (1 / (2 * r)) m hn hα_sum
  have hexp₁ : (1 / (2 * r) : ℝ) - 1 / 2 = -(1 / 2 : ℝ) * (1 - 1 / r) := by
    field_simp [hr_ne]; ring
  have hexp₂ : -(1 / (2 * r) : ℝ) * (r - 1) = -(1 / 2 : ℝ) * (1 - 1 / r) := by
    field_simp [hr_ne]
  have hsqrt_split : Real.sqrt (32 * (c' * (1 + Real.log (n : ℝ)))) =
      Real.sqrt (32 * c') * Real.sqrt (1 + Real.log (n : ℝ)) := by
    rw [show 32 * (c' * (1 + Real.log (n : ℝ))) = (32 * c') * (1 + Real.log (n : ℝ)) by ring,
      Real.sqrt_mul (by positivity)]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + Real.log (n : ℝ)) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hmom_nn : 0 ≤ 2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X 0 ω)) r))
      (Real.rpow_nonneg hn_pos.le _)
  calc
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
        Real.sqrt (32 * (c' * (1 + Real.log (n : ℝ)))) * (n : ℝ) ^ ((1 / (2 * r) : ℝ) - 1 / 2) +
          2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-(1 / (2 * r) : ℝ) * (r - 1)) := hbase
    _ = Real.sqrt (32 * c') * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) *
          Real.sqrt (1 + Real.log (n : ℝ)) +
          2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) * 1 := by
      rw [hsqrt_split, hexp₁, hexp₂]
      ring
    _ ≤ Real.sqrt (32 * c') * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) *
          Real.sqrt (1 + Real.log (n : ℝ)) +
          2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) *
            Real.sqrt (1 + Real.log (n : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_ge1 hmom_nn)
    _ = (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
          (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) * Real.sqrt (1 + Real.log (n : ℝ)) := by ring

/-- **Hansen truncation tail inequality under logarithmic mixing-sum growth ($a = 1$)**: if
$\sum_{k=0}^{n-1} \alpha^X(k) \le c' (1 + \log n)$ with $c' \ge 0$, $n \ge 1$, and $\delta > 0$,
then $\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le
(\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r) \delta^{-1} n^{-\frac{1}{2}(1-1/r)} \sqrt{1 + \log n}$. -/
theorem measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le_one_add_log [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {c' : ℝ} (hc' : 0 ≤ c')
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hα_sum : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤ c' * (1 + Real.log (n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
      (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) * δ⁻¹ *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) * Real.sqrt (1 + Real.log (n : ℝ)) :=
  (measureReal_abs_avg_shifted_ge_le_of_integral_le hX_meas hX_id hr hX_mom m n hδ
    (integral_abs_avg_shifted_le_of_sum_alphaMixing_le_one_add_log hX_meas hX_id hX_zero hr hX_mom
      hc' m hn hα_sum)).trans_eq (by ring)

/-- **Hansen deviation inequality in the critical boundary regime $\alpha^X(n) = O(n^{-1})$**:
there exists $c' > 0$ such that $\sum_{k=0}^{n-1} \alpha^X(k) \le c' (1 + \log n)$ for all $n \ge 1$
and, for all $m \in \mathbb{N}$, $n \ge 1$, and $\delta > 0$,
$\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le (\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r)
\delta^{-1} n^{-\frac{1}{2}(1-1/r)} \sqrt{1 + \log n}$. -/
theorem measureReal_abs_avg_shifted_ge_le_of_eq_one [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    (hα : (natProcessAlphaMixing X μ) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) :
    ∃ c' > 0,
      (∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤ c' * (1 + Real.log (n : ℝ))) ∧
      (∀ m n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
        μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
          (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) * δ⁻¹ *
            (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - 1 / r)) * Real.sqrt (1 + Real.log (n : ℝ))) := by
  obtain ⟨c', hc'_pos, hc'_sum⟩ := exists_pos_sum_natProcessAlphaMixing_le_one_add_log hα
  exact ⟨c', hc'_pos, hc'_sum, fun m n hn δ hδ ↦
    measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le_one_add_log hX_meas hX_id hX_zero hr
      hX_mom hc'_pos.le m hn (hc'_sum n hn) hδ⟩

end MainBounds

end Papers.arxiv_2610_15974

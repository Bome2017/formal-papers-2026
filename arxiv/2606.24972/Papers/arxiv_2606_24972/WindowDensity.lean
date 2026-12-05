module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.InteriorContribution
public import Papers.arxiv_2606_24972.Normalization
public import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2606_24972.ExteriorContribution
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Polynomial-Window Density, Density and Gap Corollaries, and Erdős Problem 260

This module completes the formalization of `arXiv:2606.24972v4` under standard Lean axioms by
proving the main uniform polynomial-window density theorem (`\label{thm:main}`), all density,
logarithmic/subpower gap, and irrationality assertions of Corollary 1.2 (`\label{cor:erdos}`),
the motivating Erdős Problem 260 on $\sum_{j \ge 1} a_j 2^{-a_j}$, and the arithmetic-progression
counterexample showing that the uniform density constant cannot be independent of the rational
value.

## Main declarations

- `Papers.«arxiv-2606.24972».polynomial_window_density`,
  `Papers.«arxiv-2606.24972».polynomial_window_density_int`: Theorem 1.1 (`\label{thm:main}`),
  establishing a uniform lower bound $|S \cap (N, N + W]| \ge c W$ for $N \ge N_0$ and
  $N^\theta \le W \le N$ with $c > 0$ depending only on $b, p, \theta$, and the part of the
  reduced denominator of $A_p \Phi_{b,p}(S)$ coprime to $b$.
- `Papers.«arxiv-2606.24972».lowerAsymptoticDensity_pos_of_rat_weightedSeries`,
  `Papers.«arxiv-2606.24972».supportGap_le_logb_add_of_rat_weightedSeries`,
  `Papers.«arxiv-2606.24972».supportGap_le_rpow_of_rat_weightedSeries`,
  `Papers.«arxiv-2606.24972».supportGap_subpower_of_rat_weightedSeries`,
  `Papers.«arxiv-2606.24972».irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero`,
  `Papers.«arxiv-2606.24972».irrational_weightedSeries_of_limsup_enum_div_top`,
  `Papers.«arxiv-2606.24972».cor_erdos`: Corollary 1.2 (`\label{cor:erdos}`).
- `Papers.«arxiv-2606.24972».erdos_problem_260`,
  `Papers.«arxiv-2606.24972».erdos_problem_260_seq`: resolution of Erdős Problem 260 for
  $\sum_{j \ge 1} a_j 2^{-a_j}$ when $a_j / j \to \infty$.
- `Papers.«arxiv-2606.24972».nonuniformity_window_density_const`: non-uniformity of the
  window-density constant $c$ over all rational values via $S = q \mathbb{N}_+$.

## Source correspondence

- `EP260_v5.tex`, lines 97–102, 162–255, 303–306, and 894–928
  (`arXiv:2606.24972v4`), covering `\label{thm:main}`, `\label{cor:erdos}`, the arithmetic
  progression example, and Erdős Problem 260.

-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Fixed-coprime-denominator uniform window density on tail-positive weights -/

private theorem exists_delta_of_positive_degree {b Q d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (w : ℚ[X]) {θ : ℝ} (hθ_pos : 0 < θ) :
    let C₀ := minLongSpanConst b Q d w
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      wordEntropyExp b (lockConst d + (d : ℝ) + 1) (Real.sqrt δ₀) < θ / 2 ∧
      wordEntropyExp b (lockConst d + (d : ℝ) + 1) (Real.sqrt δ₀) +
        wordEntropyExp b (extConst d + (d : ℝ) + 1) (Real.sqrt δ₀) < θ ∧
      interiorErrorBound b Q d C₀ w δ₀ < 1 / 8 ∧
      2 * C₀ * Real.sqrt δ₀ ≤ 1 / 16 := by
  intro C₀
  have hC₀_pos : 0 < C₀ := minLongSpanConst_pos b Q d w
  have hClock_nn : 0 ≤ lockConst d + (d : ℝ) + 1 := by
    rw [lockConst_def]; positivity
  have hCext_nn : 0 ≤ extConst d + (d : ℝ) + 1 := by
    rw [extConst_def]; positivity
  have ht₁ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_wordEntropyExp_nhdsGT_zero b hClock_nn) (θ / 2) (half_pos hθ_pos)
  have ht₂ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_wordEntropyExp_nhdsGT_zero b hCext_nn) (θ / 2) (half_pos hθ_pos)
  have ht₃ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_interiorErrorBound_nhdsGT_zero (Q := Q) hb hd C₀ hC₀_pos w) (1 / 8) (by norm_num)
  rcases ht₁ with ⟨ρ₁, hρ₁_pos, hρ₁⟩
  rcases ht₂ with ⟨ρ₂, hρ₂_pos, hρ₂⟩
  rcases ht₃ with ⟨δ₃, hδ₃_pos, hδ₃⟩
  let ρ₀ : ℝ :=
    min (min (ρ₁ / 2) (ρ₂ / 2)) (min (1 / 2) (min (Real.sqrt (δ₃ / 2)) (1 / (32 * C₀))))
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    refine lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₂_pos))
      (lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr (half_pos hδ₃_pos)) (by positivity)))
  let δ₀ : ℝ := ρ₀ ^ 2
  have hδ₀_pos : 0 < δ₀ := sq_pos_of_pos hρ₀_pos
  have hsqrt_δ₀ : Real.sqrt δ₀ = ρ₀ := Real.sqrt_sq hρ₀_pos.le
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le : δ₀ ≤ 1 / 4 := by
    dsimp [δ₀]
    nlinarith only [hρ₀_pos, hρ₀_le_half]
  have hρ₀_lt₁ : ρ₀ < ρ₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hρ₁_pos)
  have hρ₀_lt₂ : ρ₀ < ρ₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ₂_pos)
  have hδ₀_lt₃ : δ₀ < δ₃ := by
    have hρ₀_sq : ρ₀ ≤ Real.sqrt (δ₃ / 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : δ₀ ≤ δ₃ / 2 := by
      calc
        δ₀ = ρ₀ ^ 2 := rfl
        _ ≤ (Real.sqrt (δ₃ / 2)) ^ 2 := pow_le_pow_left₀ hρ₀_pos.le hρ₀_sq 2
        _ = δ₃ / 2 := Real.sq_sqrt (half_pos hδ₃_pos).le
    linarith only [hsq, hδ₃_pos]
  have hw₁ : wordEntropyExp b (lockConst d + (d : ℝ) + 1) ρ₀ < θ / 2 := by
    have h := hρ₁ (Set.mem_Ioi.mpr hρ₀_pos)
      (by simpa [Real.dist_eq, abs_of_pos hρ₀_pos] using hρ₀_lt₁)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hw₂ : wordEntropyExp b (extConst d + (d : ℝ) + 1) ρ₀ < θ / 2 := by
    have h := hρ₂ (Set.mem_Ioi.mpr hρ₀_pos)
      (by simpa [Real.dist_eq, abs_of_pos hρ₀_pos] using hρ₀_lt₂)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hw₃ : interiorErrorBound b Q d C₀ w δ₀ < 1 / 8 := by
    have h := hδ₃ (Set.mem_Ioi.mpr hδ₀_pos)
      (by simpa [Real.dist_eq, abs_of_pos hδ₀_pos] using hδ₀_lt₃)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hshort : 2 * C₀ * ρ₀ ≤ 1 / 16 := by
    have hρ₀_C : ρ₀ ≤ 1 / (32 * C₀) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      2 * C₀ * ρ₀ ≤ 2 * C₀ * (1 / (32 * C₀)) :=
        mul_le_mul_of_nonneg_left hρ₀_C (by positivity)
      _ = 1 / 16 := by field_simp [hC₀_pos.ne']; norm_num
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, ?_, ?_, hw₃, ?_⟩ <;> rw [hsqrt_δ₀]
  · exact hw₁
  · linarith only [hw₁, hw₂]
  · exact hshort

private theorem exists_window_density_of_tail_pos_fixed_coprime
    {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]} (hw_int : w ∈ Polynomial.intValuedInt)
    {d : ℕ} (hw_deg : w.natDegree ≤ d) (hw_top : 1 ≤ newtonCoeff w d)
    (Q : ℕ) {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {N_pos : ℕ}, (∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) →
        ∀ {S : Set ℕ}, S.Infinite →
          ∀ {P_num : ℤ} {Q_full : ℕ}, 1 ≤ Q_full →
            Nat.radicalCoprimePart b Q_full = Q →
            (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S →
            ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
              c * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hw_deg0 : w.natDegree = 0 := Nat.eq_zero_of_le_zero hw_deg
    let G_max := Nat.ceil (gapBoundConst b Q w 0)
    have hG1 : 1 ≤ G_max := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (gapBoundConst_pos b Q w 0)).ne'
    refine ⟨1 / (2 * (G_max : ℝ)), by positivity,
      fun {N_pos} hw_pos {S} hS_inf {P_num} {Q_full} hQ_full hQ_eq hser ↦ ?_⟩
    have hdeg0 := window_density_of_natDegree_eq_zero hb hw_int hw_deg0 hw_pos hS_inf
      hQ_full hser hθ_pos
    rcases hdeg0 with ⟨_, N₀, hN₀⟩
    refine ⟨N₀, fun N hN W hW_lo _ ↦ ?_⟩
    simpa only [G_max, hQ_eq] using hN₀ N hN W hW_lo
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let C₀ : ℝ := minLongSpanConst b Q d w
    have hC₀_pos : 0 < C₀ := minLongSpanConst_pos b Q d w
    rcases exists_delta_of_positive_degree hb hd1 w hθ_pos with
      ⟨δ₀, hδ₀_pos, hδ₀_le, hent_half, hent_sum, hint_lt, hshort_le⟩
    refine ⟨δ₀, hδ₀_pos,
      fun {N_pos} hw_pos {S} hS_inf {P_num} {Q_full} hQ_full hQ_eq hser ↦ ?_⟩
    have hC₀_le : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀ := by
      rw [hQ_eq]
    rcases windowWordLen_tendsto_unif hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos 1
      with ⟨N₁, hN₁⟩
    rcases sum_windowSpan_ge_one_sub_mul hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
      (by norm_num : (0 : ℝ) < 1 / 16) with ⟨N₂, hN₂⟩
    rcases sum_rareLongWindowSet_le hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀_le
      hθ_pos hδ₀_pos hδ₀_le (lt_trans hent_half (half_lt_self hθ_pos))
      (by norm_num : (0 : ℝ) < 1 / 16) with ⟨N₃, hN₃⟩
    rcases sum_exteriorWindowSet_le hb hw_int hd1 hw_deg hw_top hw_pos hS_inf hQ_full hser
      hC₀_le hθ_pos hδ₀_pos hδ₀_le hent_sum (by norm_num : (0 : ℝ) < 1 / 16) with ⟨N₄, hN₄⟩
    rcases sum_interiorWindowSet_le hb hw_int hd1 hw_deg hw_top hw_pos hS_inf hQ_full hser
      hC₀_le hθ_pos hδ₀_pos hδ₀_le hent_half (by norm_num : (0 : ℝ) < 1 / 16) with ⟨N₅, hN₅⟩
    refine ⟨max 1 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))), fun N hN W hW_lo hWN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN₁' : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN₂' : N₂ ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
    have hN₃' : N₃ ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
    have hN₄' : N₄ ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
    have hN₅' : N₅ ≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
    have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) :=
      (Real.one_le_rpow (by exact_mod_cast hN1) hθ_pos.le).trans hW_lo
    have hW_pos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le zero_lt_one hW_ge1
    set m := windowWordLen b S N W
    have hm1 : 1 ≤ m := hN₁ N hN₁' W hW_lo hWN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    by_contra hlt
    have hlt' : ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) < δ₀ * (W : ℝ) := not_le.mp hlt
    have hδ_le : windowDensity S N W ≤ δ₀ := by
      rw [windowDensity_def, windowCount_def]
      exact (div_lt_iff₀ hW_pos).mpr hlt' |>.le
    have hmass := hN₂ N hN₂' W hW_lo hWN
    have hrare := hN₃ N hN₃' W hW_lo hWN hδ_le
    have hext := hN₄ N hN₄' W hW_lo hWN hδ_le
    have hint := hN₅ N hN₅' W hW_lo hWN hδ_le
    rw [hQ_eq] at hint
    have hshort_base := sum_short_windowSpan_le (b := b) (C₀ := C₀) hS_inf hC₀_pos.le hδ_le
      (half_mul_le_windowWordLen_of_pos hm1)
    have hshort :
        ∑ k ∈ shortWindowSet b C₀ S N W, (windowSpan S k m : ℝ) ≤
          (1 / 16) * (m : ℝ) * (W : ℝ) := by
      rw [shortWindowSet_def]
      refine hshort_base.trans ?_
      have hmW_nn : 0 ≤ (m : ℝ) * (W : ℝ) := mul_nonneg hm_pos.le hW_pos.le
      calc
        2 * C₀ * Real.sqrt δ₀ * (m : ℝ) * (W : ℝ)
          = (2 * C₀ * Real.sqrt δ₀) * ((m : ℝ) * (W : ℝ)) := by ring
        _ ≤ (1 / 16) * ((m : ℝ) * (W : ℝ)) := mul_le_mul_of_nonneg_right hshort_le hmW_nn
        _ = (1 / 16) * (m : ℝ) * (W : ℝ) := by ring
    have hint_le :
        ∑ k ∈ interiorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ) ≤
          (3 / 16 : ℝ) * (m : ℝ) * (W : ℝ) := by
      have hmW_nn : 0 ≤ (m : ℝ) * (W : ℝ) := mul_nonneg hm_pos.le hW_pos.le
      calc
        ∑ k ∈ interiorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ)
          ≤ (interiorErrorBound b Q d C₀ w δ₀ + 1 / 16) * ((m : ℝ) * (W : ℝ)) := by
            simpa only [mul_assoc] using hint
        _ ≤ (1 / 8 + 1 / 16 : ℝ) * ((m : ℝ) * (W : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hint_lt]) hmW_nn
        _ = (3 / 16 : ℝ) * (m : ℝ) * (W : ℝ) := by ring
    have hfour := sum_windowSpan_four_way_eq b Q d w C₀ S N W
    dsimp only at hfour
    rw [hQ_eq] at hext
    have hmW_pos : 0 < (m : ℝ) * (W : ℝ) := mul_pos hm_pos hW_pos
    nlinarith only [hmass, hfour, hshort, hrare, hext, hint_le, hmW_pos]

/-! ### Theorem 1.1: Uniform polynomial-window density -/

/-- **Theorem 1.1 (Polynomial-window density)**: For every base $b \ge 2$, nonzero polynomial
$p \in \mathbb{Q}[X]$, exponent $\theta > 0$ (in particular $0 < \theta \le 1$), and coprime
denominator bound $Q_0 \ge 1$, there exists $c > 0$ depending only on $(b, p, \theta, Q_0)$ such
that for every infinite support $S \subseteq \mathbb{N}$ whose weighted expansion
$\Phi_{b,p}(S) = \sum_{n \in S} p(n) b^{-n}$ is a rational number $q_{\mathrm{rat}}$ with
`Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den ∣ Q₀`, there is a threshold
$N_0$ such that
$$|S \cap (N, N + W]| \ge c W$$
for all $N \ge N_0$ and $N^\theta \le W \le N$. -/
theorem polynomial_window_density {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]} (hp : p ≠ 0)
    {θ : ℝ} (hθ_pos : 0 < θ) (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Set ℕ}, S.Infinite →
        ∀ {q_rat : ℚ}, (q_rat : ℝ) = weightedSeries b p S →
          Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den ∣ Q₀ →
          ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
            c * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  classical
  set w := normalizedWeight p
  set d := p.natDegree
  have hw_int : w ∈ Polynomial.intValuedInt := normalizedWeight_mem_intValuedInt p
  have hw_deg : w.natDegree ≤ d := (natDegree_normalizedWeight p).le
  have hw_top : 1 ≤ newtonCoeff w d := by
    rcases newtonCoeff_normalizedWeight_top_pos hp with ⟨ω_d, hω_pos, hω_eq⟩
    rw [← hω_eq]
    exact_mod_cast hω_pos
  have hex_Q : ∀ Q : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ {N_pos : ℕ}, (∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) →
        ∀ {S : Set ℕ}, S.Infinite →
          ∀ {P_num : ℤ} {Q_full : ℕ}, 1 ≤ Q_full →
            Nat.radicalCoprimePart b Q_full = Q →
            (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S →
            ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
              c * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) :=
    fun Q ↦ exists_window_density_of_tail_pos_fixed_coprime hb hw_int hw_deg hw_top Q hθ_pos
  let cOf : ℕ → ℝ := fun Q ↦ Classical.choose (hex_Q Q)
  obtain ⟨Q_min, _, hQ_min_le⟩ :=
    Q₀.divisors.exists_min_image cOf (Nat.nonempty_divisors.mpr (by omega))
  have hc_pos : 0 < cOf Q_min := (Classical.choose_spec (hex_Q Q_min)).1
  refine ⟨cOf Q_min, hc_pos, fun {S} hS_inf {q_rat} hq_eq hQ_dvd ↦ ?_⟩
  rcases exists_rat_weightedSeries_tailPosCutoff hb p S hq_eq with ⟨q_tail, hq_tail, hcop_dvd⟩
  set N_cut := tailPosCutoff p
  set S_tail := S \ Set.Iic N_cut
  have hS_tail_inf : S_tail.Infinite := diff_Iic_infinite hS_inf N_cut
  have hw_pos : ∀ n > N_cut, 1 ≤ w.eval (n : ℚ) := fun _ hn ↦
    one_le_eval_normalizedWeight_of_tailPosCutoff_lt hp hn
  have hQ_tail_dvd : Nat.radicalCoprimePart b q_tail.den ∣ Q₀ := hcop_dvd.trans hQ_dvd
  have hQ_tail_mem : Nat.radicalCoprimePart b q_tail.den ∈ Q₀.divisors :=
    Nat.mem_divisors.mpr ⟨hQ_tail_dvd, by omega⟩
  have hq_tail_div : (q_tail.num : ℝ) / (q_tail.den : ℝ) = weightedSeries b w S_tail := by
    rw [← Rat.cast_def, hq_tail]
  obtain ⟨N₁, hN₁⟩ :=
    (Classical.choose_spec (hex_Q (Nat.radicalCoprimePart b q_tail.den))).2 hw_pos hS_tail_inf
      (Nat.pos_of_ne_zero q_tail.den_nz) rfl hq_tail_div
  refine ⟨max N₁ N_cut, fun N hN W hW_lo hWN ↦ ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN) W hW_lo hWN
  rw [diff_Iic_inter_Ioc_eq ((le_max_right _ _).trans hN)] at h1
  have hc_le : cOf Q_min ≤ cOf (Nat.radicalCoprimePart b q_tail.den) :=
    hQ_min_le _ hQ_tail_mem
  exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg W)).trans h1

/-- Integer-coordinate form of `polynomial_window_density` for all $N, W \in \mathbb{Z}$ with
$N \ge N_0$ and $N^\theta \le W \le N$. -/
theorem polynomial_window_density_int {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]} (hp : p ≠ 0)
    {θ : ℝ} (hθ_pos : 0 < θ) (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Set ℕ}, S.Infinite →
        ∀ {q_rat : ℚ}, (q_rat : ℝ) = weightedSeries b p S →
          Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den ∣ Q₀ →
          ∃ N₀ : ℕ, ∀ N W : ℤ, (N₀ : ℤ) ≤ N → (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
            c * (W : ℝ) ≤ (((Nat.cast '' S : Set ℤ) ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  obtain ⟨c, hc_pos, hc_nat⟩ := polynomial_window_density hb hp hθ_pos Q₀ hQ₀
  refine ⟨c, hc_pos, fun {S} hS_inf {q_rat} hq_eq hQ_dvd ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hc_nat hS_inf hq_eq hQ_dvd
  refine ⟨max N₀ 1, fun N W hN hW_lo hWN ↦ ?_⟩
  have hN1 : (1 : ℤ) ≤ N := le_trans (by exact_mod_cast le_max_right N₀ 1) hN
  have hN_nonneg : 0 ≤ N := by omega
  have hW_ge1_real : (1 : ℝ) ≤ (W : ℝ) :=
    (Real.one_le_rpow (by exact_mod_cast hN1) hθ_pos.le).trans hW_lo
  have hW1 : (1 : ℤ) ≤ W := by exact_mod_cast hW_ge1_real
  have hW_nonneg : 0 ≤ W := by omega
  have hN_eq : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN_nonneg
  have hW_eq : (W.toNat : ℤ) = W := Int.toNat_of_nonneg hW_nonneg
  have hN_ge : N₀ ≤ N.toNat := by omega
  have hWN_nat : W.toNat ≤ N.toNat := by omega
  have hN_cast : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by rw [← Int.cast_natCast, hN_eq]
  have hW_cast : ((W.toNat : ℕ) : ℝ) = (W : ℝ) := by rw [← Int.cast_natCast, hW_eq]
  have hW_lo_nat : ((N.toNat : ℕ) : ℝ) ^ θ ≤ ((W.toNat : ℕ) : ℝ) := by
    rw [hN_cast, hW_cast]; exact hW_lo
  have hnat := hN₀ N.toNat hN_ge W.toNat hW_lo_nat hWN_nat
  have himg :
      (Nat.cast '' (S ∩ Set.Ioc N.toNat (N.toNat + W.toNat)) : Set ℤ) =
        (Nat.cast '' S : Set ℤ) ∩ Set.Ioc N (N + W) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨m, ⟨hmS, hm_lo, hm_hi⟩, rfl⟩
      exact ⟨⟨m, hmS, rfl⟩, by omega, by omega⟩
    · rintro ⟨⟨m, hmS, rfl⟩, hz_lo, hz_hi⟩
      exact ⟨m, ⟨hmS, by omega, by omega⟩, rfl⟩
  have hcard_eq :
      (S ∩ Set.Ioc N.toNat (N.toNat + W.toNat)).ncard =
        ((Nat.cast '' S : Set ℤ) ∩ Set.Ioc N (N + W)).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Nat.cast_injective]
  rw [← hcard_eq, ← hW_cast]
  exact hnat

/-! ### Corollary 1.2: Positive lower density, logarithmic/subpower gaps, and irrationality -/

/-- If $\Phi_{b,p}(S) \in \mathbb{Q}$ for $b \ge 2$, $p \ne 0$, and infinite $S$, then $S$ has
strictly positive lower asymptotic density $\underline{d}(S) > 0$. -/
theorem lowerAsymptoticDensity_pos_of_rat_weightedSeries {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hrat : ∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) :
    0 < ProbabilityTheory.lowerAsymptoticDensity S := by
  rcases hrat with ⟨q_rat, hq_rat⟩
  set Q₀ := Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den
  obtain ⟨c, hc_pos, hc_unif⟩ := polynomial_window_density hb hp zero_lt_one Q₀
    (Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos _ _))
  obtain ⟨N₀, hN₀⟩ := hc_unif hS_inf hq_rat dvd_rfl
  refine pos_lowerAsymptoticDensity_of_dyadic_windows hc_pos (N₀ := max N₀ 1) fun N hN ↦ ?_
  have h1 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hW_lo : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) := by rw [Real.rpow_one]
  simpa only [show N + N = 2 * N by omega] using hN₀ N h1 N hW_lo le_rfl

/-- Real-variable $\liminf_{x \to \infty} |S \cap [1, x]| / x > 0$ formulation of
`lowerAsymptoticDensity_pos_of_rat_weightedSeries`. -/
theorem liminf_prefixCard_div_pos_of_rat_weightedSeries {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hrat : ∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) :
    0 < Filter.liminf (fun x : ℝ ↦ ((S ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / x) Filter.atTop := by
  have hpos := lowerAsymptoticDensity_pos_of_rat_weightedSeries hb hp hS_inf hrat
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div] at hpos
  simpa only [Dynamics.prefixCardIcc_def] using hpos

/-- Eventual logarithmic gap bound $a_{j+1} - a_j \le (\deg p) \log_b a_j + C$ when
$\Phi_{b,p}(S) \in \mathbb{Q}$. -/
theorem supportGap_le_logb_add_of_rat_weightedSeries {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hrat : ∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) :
    ∃ C : ℝ, ∀ᶠ j in Filter.atTop,
      (supportGap S j : ℝ) ≤
        (p.natDegree : ℝ) * Real.logb (b : ℝ) (supportEnum S j : ℝ) + C := by
  rcases hrat with ⟨q_rat, hq_rat⟩
  rcases exists_rat_weightedSeries_tailPosCutoff hb p S hq_rat with ⟨q_tail, hq_tail, _⟩
  set w := normalizedWeight p
  set N_cut := tailPosCutoff p
  set S_tail := S \ Set.Iic N_cut
  have hS_tail_inf : S_tail.Infinite := diff_Iic_infinite hS_inf N_cut
  have hw_pos : ∀ n > N_cut, 1 ≤ w.eval (n : ℚ) := fun _ hn ↦
    one_le_eval_normalizedWeight_of_tailPosCutoff_lt hp hn
  have hq_tail_div : (q_tail.num : ℝ) / (q_tail.den : ℝ) = weightedSeries b w S_tail := by
    rw [← Rat.cast_def, hq_tail]
  obtain ⟨i₀, hi₀⟩ := supportGap_le_logb_add hb (normalizedWeight_mem_intValuedInt p)
    (natDegree_normalizedWeight p).le hw_pos hS_tail_inf (Nat.pos_of_ne_zero q_tail.den_nz)
    hq_tail_div
  obtain ⟨k₀, hshift_enum, hshift_gap⟩ := exists_shift_supportEnum_diff_Iic hS_inf N_cut
  refine ⟨gapBoundConst b (Nat.radicalCoprimePart b q_tail.den) w p.natDegree,
    Filter.eventually_atTop.mpr ⟨i₀ + k₀, fun j hj ↦ ?_⟩⟩
  have hsub_ge : i₀ ≤ j - k₀ := by omega
  have hj_eq : j - k₀ + k₀ = j := Nat.sub_add_cancel (by omega)
  have hbound := hi₀ (j - k₀) hsub_ge
  rw [hshift_enum, hshift_gap, hj_eq] at hbound
  exact hbound

/-- Eventual subpower gap bound $a_{j+1} - a_j \le a_j^\varepsilon$ for every $\varepsilon > 0$
when $\Phi_{b,p}(S) \in \mathbb{Q}$. -/
theorem supportGap_le_rpow_of_rat_weightedSeries {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hrat : ∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, (supportGap S j : ℝ) ≤ (supportEnum S j : ℝ) ^ ε := by
  rcases supportGap_le_logb_add_of_rat_weightedSeries hb hp hS_inf hrat with ⟨C, hgap⟩
  exact eventually_supportGap_le_rpow hS_inf hgap hε

/-- Subpower asymptotic $a_{j+1} - a_j = a_j^{o(1)}$ (both as
$\log(g_j)/\log(a_j) \to 0$ and as an explicit $o(1)$ exponent representation) when
$\Phi_{b,p}(S) \in \mathbb{Q}$. -/
theorem supportGap_subpower_of_rat_weightedSeries {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hrat : ∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) :
    Filter.Tendsto
        (fun j : ℕ ↦ Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ))
        Filter.atTop (nhds 0) ∧
      ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ᶠ j in Filter.atTop, (supportGap S j : ℝ) = (supportEnum S j : ℝ) ^ (o j) := by
  rcases supportGap_le_logb_add_of_rat_weightedSeries hb hp hS_inf hrat with ⟨C, hgap⟩
  have htend := tendsto_log_supportGap_div_log_supportEnum hS_inf hgap
  refine ⟨htend, fun j ↦ Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ),
    htend, Filter.eventually_atTop.mpr ⟨2, fun j hj ↦ ?_⟩⟩
  have hmono : StrictMono (supportEnum S) := supportEnum_strictMono hS_inf
  have hg_pos : (0 : ℝ) < (supportGap S j : ℝ) := by
    exact_mod_cast supportGap_pos hS_inf j
  have ha_ge2 : 2 ≤ supportEnum S j := le_trans hj (hmono.id_le j)
  have ha_pos : (0 : ℝ) < (supportEnum S j : ℝ) := by
    exact_mod_cast (by omega : 0 < supportEnum S j)
  have hloga_ne : Real.log (supportEnum S j : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < supportEnum S j))).ne'
  rw [Real.rpow_def_of_pos ha_pos, mul_div_cancel₀ _ hloga_ne, Real.exp_log hg_pos]

/-- Zero lower asymptotic density forces irrationality of $\Phi_{b,p}(S)$. -/
theorem irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero {b : ℕ} (hb : 2 ≤ b)
    {p : ℚ[X]} (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hzero : ProbabilityTheory.lowerAsymptoticDensity S = 0) :
    Irrational (weightedSeries b p S) := by
  by_contra hnot
  rcases exists_rat_of_not_irrational hnot with ⟨q_rat, hq_rat⟩
  have hpos := lowerAsymptoticDensity_pos_of_rat_weightedSeries hb hp hS_inf ⟨q_rat, hq_rat.symm⟩
  linarith only [hzero, hpos]

/-- Unbounded enumeration ratio $\limsup_{j \to \infty} a_j / j = \infty$ forces irrationality of
$\Phi_{b,p}(S)$. -/
theorem irrational_weightedSeries_of_limsup_enum_div_top {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hlim :
      Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / (j : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤) :
    Irrational (weightedSeries b p S) :=
  irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero hb hp hS_inf
    ((lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_nat_top hS_inf).mpr hlim)

/-- 0-based denominator shift variant of `irrational_weightedSeries_of_limsup_enum_div_top`
using $a_j / (j + 1)$. -/
theorem irrational_weightedSeries_of_limsup_enum_div_succ_top {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]}
    (hp : p ≠ 0) {S : Set ℕ} (hS_inf : S.Infinite)
    (hlim :
      Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / ((j + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤) :
    Irrational (weightedSeries b p S) :=
  irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero hb hp hS_inf
    ((lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_top hS_inf).mpr hlim)

/-- **Corollary 1.2 (Density and gaps)**: Bundled summary of all five conclusions of
`\label{cor:erdos}`:
1. Rationality of $\Phi_{b,p}(S)$ forces $\underline{d}(S) > 0$, logarithmic gaps
   $g_j \le d \log_b a_j + C$, subpower gaps $g_j \le a_j^\varepsilon$ for every $\varepsilon > 0$,
   and $g_j = a_j^{o(1)}$.
2. Independently, $\underline{d}(S) = 0 \iff \limsup_{j \to \infty} a_j / j = \infty$, and either
   condition forces $\Phi_{b,p}(S)$ to be irrational. -/
theorem cor_erdos {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]} (hp : p ≠ 0) {S : Set ℕ}
    (hS_inf : S.Infinite) :
    ((∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) →
      0 < ProbabilityTheory.lowerAsymptoticDensity S ∧
      (∃ C : ℝ, ∀ᶠ j in Filter.atTop,
        (supportGap S j : ℝ) ≤
          (p.natDegree : ℝ) * Real.logb (b : ℝ) (supportEnum S j : ℝ) + C) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
        (supportGap S j : ℝ) ≤ (supportEnum S j : ℝ) ^ ε) ∧
      Filter.Tendsto
        (fun j : ℕ ↦ Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ))
        Filter.atTop (nhds 0)) ∧
    ((ProbabilityTheory.lowerAsymptoticDensity S = 0 ↔
        Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / (j : ℝ) : ℝ) : EReal))
          Filter.atTop = ⊤) ∧
      ((ProbabilityTheory.lowerAsymptoticDensity S = 0 ∨
          Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / (j : ℝ) : ℝ) : EReal))
            Filter.atTop = ⊤) →
        Irrational (weightedSeries b p S))) := by
  refine ⟨fun hrat ↦ ?_,
    lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_nat_top hS_inf, ?_⟩
  · exact ⟨lowerAsymptoticDensity_pos_of_rat_weightedSeries hb hp hS_inf hrat,
      supportGap_le_logb_add_of_rat_weightedSeries hb hp hS_inf hrat,
      fun _ hε ↦ supportGap_le_rpow_of_rat_weightedSeries hb hp hS_inf hrat hε,
      (supportGap_subpower_of_rat_weightedSeries hb hp hS_inf hrat).1⟩
  · rintro (hz | hlim)
    · exact irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero hb hp hS_inf hz
    · exact irrational_weightedSeries_of_limsup_enum_div_top hb hp hS_inf hlim

/-! ### Erdős Problem 260 and arithmetic-progression non-uniformity example -/

/-- Exact identification $\Phi_{2,X}(S) = \sum_{j=0}^\infty a_j 2^{-a_j}$ along the increasing
enumeration $a_j = \mathrm{supportEnum}(S, j)$ of an infinite set $S \subseteq \mathbb{N}$. -/
theorem weightedSeries_X_eq_tsum_supportEnum {S : Set ℕ} (hS_inf : S.Infinite) :
    weightedSeries 2 Polynomial.X S =
      ∑' j : ℕ, (supportEnum S j : ℝ) / (2 : ℝ) ^ (supportEnum S j) := by
  classical
  let e : ℕ ≃ S :=
    { toFun := fun j ↦ ⟨supportEnum S j, supportEnum_mem hS_inf j⟩
      invFun := fun n ↦ Nat.count (· ∈ S) (n : ℕ)
      left_inv := fun j ↦ by
        dsimp only
        rw [supportEnum_def]
        exact Nat.count_nth_of_infinite hS_inf j
      right_inv := fun ⟨n, hn⟩ ↦ by
        ext
        dsimp only
        rw [supportEnum_def]
        exact Nat.nth_count hn }
  rw [weightedSeries_eq_tsum_subtype, ← Equiv.tsum_eq e]
  refine tsum_congr fun j ↦ ?_
  have he : (e j : ℕ) = supportEnum S j := rfl
  simp only [he, Polynomial.eval_X, Rat.cast_natCast, Nat.cast_ofNat]

/-- **Erdős Problem 260** (support enumeration form): for any infinite set $S \subseteq \mathbb{N}$
whose increasing enumeration $a_0 < a_1 < \cdots$ satisfies $a_j / (j + 1) \to \infty$, the series
$\sum_{j=0}^\infty a_j 2^{-a_j}$ is irrational. -/
theorem erdos_problem_260 {S : Set ℕ} (hS_inf : S.Infinite)
    (htend :
      Filter.Tendsto (fun j : ℕ ↦ (supportEnum S j : ℝ) / ((j + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop) :
    Irrational (∑' j : ℕ, (supportEnum S j : ℝ) / (2 : ℝ) ^ (supportEnum S j)) := by
  rw [← weightedSeries_X_eq_tsum_supportEnum hS_inf]
  refine irrational_weightedSeries_of_limsup_enum_div_succ_top (le_refl 2) Polynomial.X_ne_zero
    hS_inf ?_
  rw [Filter.limsup_eq, eq_top_iff, le_sInf_iff]
  intro c hc
  induction c using EReal.rec with
  | bot =>
    rcases Filter.eventually_atTop.mp hc with ⟨J, hJ⟩
    exact absurd (le_bot_iff.mp (hJ J le_rfl))
      (EReal.coe_ne_bot ((supportEnum S J : ℝ) / ((J + 1 : ℕ) : ℝ)))
  | coe M =>
    rcases Filter.eventually_atTop.mp hc with ⟨J₁, hJ₁⟩
    rcases Filter.eventually_atTop.mp (htend.eventually_gt_atTop M) with ⟨J₂, hJ₂⟩
    have h1 := EReal.coe_le_coe_iff.mp (hJ₁ (max J₁ J₂) (le_max_left _ _))
    have h2 := hJ₂ (max J₁ J₂) (le_max_right _ _)
    linarith only [h1, h2]
  | top => exact le_rfl

/-- **Erdős Problem 260** (1-indexed sequence form): if $a_1 < a_2 < \cdots$ is a strictly
increasing sequence of positive integers with $a_j / j \to \infty$, then
$\sum_{j \ge 1} a_j 2^{-a_j}$ is irrational. -/
theorem erdos_problem_260_seq {a : ℕ → ℕ} (ha_mono : StrictMonoOn a (Set.Ici 1))
    (htend : Filter.Tendsto (fun j : ℕ ↦ (a j : ℝ) / (j : ℝ)) Filter.atTop Filter.atTop) :
    Irrational (∑' j : Set.Ici 1, (a (j : ℕ) : ℝ) / (2 : ℝ) ^ (a (j : ℕ))) := by
  let f : ℕ → ℕ := fun j ↦ a (j + 1)
  have hf_mono : StrictMono f := fun x y hxy ↦
    ha_mono (by simp : 1 ≤ x + 1) (by simp : 1 ≤ y + 1) (by omega)
  let S : Set ℕ := Set.range f
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hf_mono.injective
  have henum : ∀ j : ℕ, supportEnum S j = f j := by
    intro j
    classical
    have hcount : Nat.count (· ∈ S) (f j) = j := by
      rw [Nat.count_eq_card_filter_range]
      have hcard : ({n ∈ Finset.range (f j) | n ∈ S} : Finset ℕ) = (Finset.range j).image f := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, S]
        constructor
        · rintro ⟨hn_lt, i, rfl⟩
          exact ⟨i, hf_mono.lt_iff_lt.mp hn_lt, rfl⟩
        · rintro ⟨i, hi_lt, rfl⟩
          exact ⟨hf_mono hi_lt, i, rfl⟩
      rw [hcard, Finset.card_image_of_injective _ hf_mono.injective, Finset.card_range]
    rw [supportEnum_def]
    have hmem : f j ∈ S := ⟨j, rfl⟩
    calc
      Nat.nth (· ∈ S) j = Nat.nth (· ∈ S) (Nat.count (· ∈ S) (f j)) := by rw [hcount]
      _ = f j := Nat.nth_count hmem
  have htend_enum :
      Filter.Tendsto (fun j : ℕ ↦ (supportEnum S j : ℝ) / ((j + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop := by
    refine (htend.comp (Filter.tendsto_add_atTop_nat 1)).congr fun j ↦ ?_
    simp only [Function.comp_apply, henum, f]
  have hirr := erdos_problem_260 hS_inf htend_enum
  let e : Set.Ici (1 : ℕ) ≃ ℕ :=
    { toFun := fun j ↦ (j : ℕ) - 1
      invFun := fun k ↦ ⟨k + 1, by simp⟩
      left_inv := fun ⟨j, hj⟩ ↦ by ext; dsimp; have : 1 ≤ j := hj; omega
      right_inv := fun k ↦ by dsimp }
  have htsum_eq :
      (∑' j : ℕ, (supportEnum S j : ℝ) / (2 : ℝ) ^ (supportEnum S j)) =
        ∑' j : Set.Ici 1, (a (j : ℕ) : ℝ) / (2 : ℝ) ^ (a (j : ℕ)) := by
    rw [← Equiv.tsum_eq e.symm]
    refine tsum_congr fun j ↦ ?_
    simp [e, henum, f]
  rwa [← htsum_eq]

/-- **Arithmetic-progression example and non-uniformity of the density constant**: for fixed
$b \ge 2$, $p \in \mathbb{Q}[X]$, and $\theta \le 1$, no single constant $c > 0$ can satisfy
$|S \cap (N, N + W]| \ge c W$ eventually for all infinite $S \subseteq \mathbb{N}_+$ with
$\Phi_{b,p}(S) \in \mathbb{Q}$. -/
theorem nonuniformity_window_density_const {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X])
    {θ : ℝ} (hθ_le : θ ≤ 1) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {S : Set ℕ}, S.Infinite → S ⊆ Set.Ici 1 →
        (∃ q_rat : ℚ, (q_rat : ℝ) = weightedSeries b p S) →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
          c * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  rintro ⟨c, hc_pos, hc_unif⟩
  let q : ℕ := max 1 (Nat.ceil (4 / c) + 1)
  have hq : 1 ≤ q := le_max_left _ _
  have hq_gt : 4 / c < (q : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast Nat.lt_of_add_one_le (le_max_right 1 (Nat.ceil (4 / c) + 1)))
  have hc_div_gt : 1 / (q : ℝ) < c / 3 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [div_lt_div_iff₀ hq_pos (by norm_num)]
    have h4 : 4 < c * (q : ℝ) := (div_lt_iff₀' hc_pos).mp hq_gt
    linarith only [h4]
  obtain ⟨N₀, hN₀⟩ := hc_unif (progSupport_infinite hq) (progSupport_subset_Ici_one q)
    (weightedSeries_progSupport_mem_rat hb p hq)
  have hdyad :
      ∀ N ≥ max N₀ 1, c * (N : ℝ) ≤ ((progSupport q ∩ Set.Ioc N (2 * N)).ncard : ℝ) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right _ _).trans hN
    have hW_lo : (N : ℝ) ^ θ ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 hθ_le).trans_eq (Real.rpow_one _)
    simpa only [show N + N = 2 * N by omega] using
      hN₀ N ((le_max_left _ _).trans hN) N hW_lo le_rfl
  have hlow := le_lowerAsymptoticDensity_of_dyadic_windows hc_pos.le hdyad
  rw [lowerAsymptoticDensity_progSupport hq] at hlow
  linarith only [hlow, hc_div_gt]

/-! ### Concrete intended-domain non-vacuity checks -/

/-- Joint non-vacuity check for `polynomial_window_density`: $b = 2$, $p(X) = X$, $\theta = 1/2$,
$S = 2\mathbb{N}_+$, and a valid coprime bound $Q_0$ simultaneously satisfy every hypothesis. -/
theorem polynomial_window_density_nonvacuous :
    ∃ (q_rat : ℚ),
      (q_rat : ℝ) = weightedSeries 2 Polynomial.X (progSupport 2) ∧
      (2 ≤ 2) ∧ (Polynomial.X ≠ (0 : ℚ[X])) ∧ (0 < (1 / 2 : ℝ)) ∧
      (progSupport 2).Infinite ∧
      1 ≤ Nat.radicalCoprimePart 2 ((leastIntMultiplier Polynomial.X : ℚ) * q_rat).den := by
  obtain ⟨q_rat, hq⟩ := weightedSeries_progSupport_mem_rat (le_refl 2) Polynomial.X (q := 2)
    (by decide)
  exact ⟨q_rat, hq, le_refl 2, Polynomial.X_ne_zero, by norm_num, progSupport_infinite (by decide),
    Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos _ _)⟩

/-- Joint non-vacuity check for `erdos_problem_260_seq` on the sparse sequence $a_j = 2^j$. -/
theorem erdos_problem_260_pow_two_irrational :
    Irrational (∑' j : Set.Ici (1 : ℕ), ((2 ^ (j : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (j : ℕ))) := by
  refine erdos_problem_260_seq (a := fun j : ℕ ↦ 2 ^ j) (fun x _ y _ hxy ↦ ?_) ?_
  · exact Nat.pow_lt_pow_right (by norm_num) hxy
  · have hlim :
        Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 5] with j hj
    have hpow_ge : j * (j + 1) ≤ 2 ^ j := by
      clear hlim
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have h1 : (k + 1) * (k + 2) ≤ 2 * (k * (k + 1)) := by nlinarith only [hk]
        calc
          (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := by ring
          _ ≤ 2 * (k * (k + 1)) := h1
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by ring
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    rw [le_div_iff₀ hj_pos]
    exact_mod_cast (by simpa [mul_comm] using hpow_ge : (j + 1) * j ≤ 2 ^ j)

end Papers.arxiv_2606_24972

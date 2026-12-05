module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "A Rigorous Proof of a Ramanujan
   Machine Identity for $-π/4$ via Exact Recurrence Solving", arXiv:2601.08461 (v2),
   https://arxiv.org/abs/2601.08461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08461.Defs
public import Papers.arxiv_2601_08461.RecurrenceSolution
public import Papers.arxiv_2601_08461.AbelSummation
public import Papers.arxiv_2601_08461.BetaIntegralLimit
public import PaperLib.Algebra.ContinuedFractions.Pincherle
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit Value, Nested Fraction Equivalence, and Pincherle Minimality

This module completes the formalization of Theorem 1.1 and Theorem 4.1 of Chao Wang, *A Rigorous
Proof of a Ramanujan Machine Identity for $-\pi/4$ via Exact Recurrence Solving*
(`arXiv:2601.08461v2`, `amsart_minus_pi4.tex`):

1. **Limit value (Theorem 4.1, Step 3 conclusion)**: evaluating
   $\sum_{n=0}^{\infty} D_n = \sum_{n=1}^{\infty} D_n = -\pi/4$ and concluding
   `ramanujanPiGCF.convs → -Real.pi / 4`.
2. **Top-down nested evaluation `convs'` (Theorem 1.1)**: proving all backward continued-fraction
   denominators remain strictly negative, whence `ramanujanPiGCF.convs n = ramanujanPiGCF.convs' n`
   for all $n$ and `ramanujanPiGCF.convs' → -Real.pi / 4`, together with the displayed initial
   partial quotients and low-order convergents.
3. **Minimal solution clarification (Section 4, Step 2)**: disproving $p_n / q_n \to 0$, showing
   $|p_n|$ grows super-exponentially, and exhibiting the genuine minimal solution
   $y = \mathrm{pincherleSol}$ with $y_{n-1} / q_n = -\pi/4 - p_n/q_n \to 0$.
-/

public section

namespace Papers.arxiv_2601_08461

noncomputable section

/-! ### 1. Conclusion of Theorem 4.1 -/

/-- Exact value $\sum_{n=0}^{\infty} D_n = -\pi / 4$ of the telescoping series. -/
theorem tsum_telescopingTerm_eq : (∑' n : ℕ, telescopingTerm n) = -Real.pi / 4 := by
  rw [tsum_telescopingTerm_eq_abel_beta summable_telescopingTerm, eulerBetaSeries_eq]
  ring

/-- Exact value $\sum_{n=1}^{\infty} D_n = -\pi / 4$ matching the paper's $n \ge 1$ indexing. -/
theorem tsum_telescopingTerm_succ_eq : (∑' n : ℕ, telescopingTerm (n + 1)) = -Real.pi / 4 := by
  rw [telescopingTerm_tsum_succ_eq_tsum, tsum_telescopingTerm_eq]

/-- Main convergence theorem (Theorem 4.1): the convergents `ramanujanPiGCF.convs` tend to
$-\pi / 4$. -/
theorem tendsto_ramanujanPiGCF_convs :
    Filter.Tendsto ramanujanPiGCF.convs Filter.atTop (nhds (-Real.pi / 4)) := by
  rw [← tsum_telescopingTerm_eq]
  exact tendsto_ramanujanPiGCF_convs_tsum

/-! ### 2. Top-Down Nested Evaluation (`convs'`) and Theorem 1.1 -/

private def a₀ (k : ℕ) : ℝ := ramanujanPiNum (k + 1)

private def b₀ (k : ℕ) : ℝ := ramanujanPiDen (k + 1)

private theorem a₀_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    a₀ k = -((k : ℝ) * (2 * (k : ℝ) - 3)) := by
  rw [a₀, ramanujanPiNum_of_three_le (by omega)]
  push_cast
  ring

private theorem b₀_of_two_le {k : ℕ} (hk : 2 ≤ k) : b₀ k = -(3 * (k : ℝ) + 1) := by
  rw [b₀, ramanujanPiDen_of_one_le (by omega)]
  push_cast
  ring

private theorem backwardEval_bounds :
    ∀ D k : ℕ, 2 ≤ k →
      0 ≤ GenContFract.backwardEval a₀ b₀ D k ∧
        GenContFract.backwardEval a₀ b₀ D k ≤ (k : ℝ) - 1 := by
  intro D k hk
  induction hdk : D - k generalizing k with
  | zero =>
    rw [GenContFract.backwardEval_of_le a₀ b₀ (by omega : D ≤ k)]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨le_rfl, by linarith⟩
  | succ d ih =>
    have hih := ih (k + 1) (by omega) (by omega)
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hv_le : GenContFract.backwardEval a₀ b₀ D (k + 1) ≤ (k : ℝ) := by
      have h := hih.2
      push_cast at h
      linarith
    have hden_le : b₀ k + GenContFract.backwardEval a₀ b₀ D (k + 1) ≤ -(2 * (k : ℝ) + 1) := by
      rw [b₀_of_two_le hk]
      linarith
    have hnum_nonneg : 0 ≤ (k : ℝ) * (2 * (k : ℝ) - 3) := mul_nonneg (by linarith) (by linarith)
    rw [GenContFract.backwardEval_of_lt a₀ b₀ (by omega : k < D), a₀_of_two_le hk,
      neg_div, ← div_neg]
    constructor
    · exact div_nonneg hnum_nonneg (neg_pos.mpr (by linarith)).le
    · calc
        (k : ℝ) * (2 * (k : ℝ) - 3) / -(b₀ k + GenContFract.backwardEval a₀ b₀ D (k + 1))
          ≤ (k : ℝ) * (2 * (k : ℝ) - 3) / (2 * (k : ℝ) + 1) :=
            div_le_div_of_nonneg_left hnum_nonneg (by linarith) (by linarith)
        _ ≤ (k : ℝ) - 1 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith

private theorem backwardEval_den_neg (D k : ℕ) (hk : k < D) :
    b₀ k + GenContFract.backwardEval a₀ b₀ D (k + 1) < 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show b₀ 0 = -1 from ramanujanPiDen_one]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hD2
    · rw [GenContFract.backwardEval_of_le a₀ b₀ le_rfl]
      norm_num
    · have h2 := (backwardEval_bounds D 2 le_rfl).2
      norm_num at h2
      rw [GenContFract.backwardEval_of_lt a₀ b₀ hD2, show a₀ 1 = 1 from ramanujanPiNum_two,
        show b₀ 1 = -4 from ramanujanPiDen_two, show (1 : ℕ) + 1 = 2 by rfl]
      linarith [div_neg_of_pos_of_neg zero_lt_one
        (by linarith : (-4 : ℝ) + GenContFract.backwardEval a₀ b₀ D 2 < 0)]
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [show b₀ 1 = -4 from ramanujanPiDen_two, show (1 : ℕ) + 1 = 2 by rfl]
      have h2 := (backwardEval_bounds D 2 le_rfl).2
      norm_num at h2
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hih := (backwardEval_bounds D (k + 1) (by omega)).2
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      push_cast at hih
      rw [b₀_of_two_le hk2]
      linarith

/-- Coincidence `ramanujanPiGCF.convs n = ramanujanPiGCF.convs' n` between the continuant
recurrence convergents and top-down nested fraction evaluation for all $n \ge 0$. -/
theorem ramanujanPiGCF_convs_eq_convs' (n : ℕ) :
    ramanujanPiGCF.convs n = ramanujanPiGCF.convs' n := by
  rw [ramanujanPiGCF_def]
  exact GenContFract.convs_eq_convs'_of_backwardEval_ne_zero 0 a₀ b₀ n
    fun k hk ↦ (backwardEval_den_neg n k hk).ne

/-- Convergence of the top-down nested continued fraction `ramanujanPiGCF.convs'` to $-\pi / 4$
(Theorem 1.1). -/
theorem tendsto_ramanujanPiGCF_convs' :
    Filter.Tendsto ramanujanPiGCF.convs' Filter.atTop (nhds (-Real.pi / 4)) :=
  tendsto_ramanujanPiGCF_convs.congr ramanujanPiGCF_convs_eq_convs'

/-- First five partial-quotient pairs of `ramanujanPiGCF` matching Theorem 1.1:
$(1, -1)$, $(1, -4)$, $(-2, -7)$, $(-9, -10)$, and $(-20, -13)$. -/
theorem ramanujanPiGCF_initial_pairs :
    ramanujanPiGCF.s.get? 0 = some ⟨1, -1⟩ ∧
      ramanujanPiGCF.s.get? 1 = some ⟨1, -4⟩ ∧
      ramanujanPiGCF.s.get? 2 = some ⟨-2, -7⟩ ∧
      ramanujanPiGCF.s.get? 3 = some ⟨-9, -10⟩ ∧
      ramanujanPiGCF.s.get? 4 = some ⟨-20, -13⟩ := by
  simp only [ramanujanPiGCF_s_get?]
  norm_num [ramanujanPiNum_one, ramanujanPiNum_two, ramanujanPiNum_three, ramanujanPiNum_four,
    ramanujanPiNum_five, ramanujanPiDen_one, ramanujanPiDen_two, ramanujanPiDen_three,
    ramanujanPiDen_four, ramanujanPiDen_five]

/-- First convergent $p_1 / q_1 = -1$. -/
theorem ramanujanPiGCF_convs_one : ramanujanPiGCF.convs 1 = -1 := by
  rw [GenContFract.conv_eq_num_div_den, ramanujanPiGCF_nums_one, ramanujanPiGCF_dens_one]
  norm_num

/-- Second convergent $p_2 / q_2 = -4 / 5$. -/
theorem ramanujanPiGCF_convs_two : ramanujanPiGCF.convs 2 = -(4 / 5 : ℝ) := by
  rw [GenContFract.conv_eq_num_div_den, ramanujanPiGCF_nums_two, ramanujanPiGCF_dens_two]
  norm_num

/-! ### 3. Minimal Solution Clarification (Section 4, Step 2) -/

/-- The ratio $p_n / q_n$ does not converge to $0$ (since it converges to $-\pi / 4 \ne 0$). -/
theorem not_tendsto_nums_div_dens_zero :
    ¬ Filter.Tendsto (fun n : ℕ ↦ ramanujanPiGCF.nums n / ramanujanPiGCF.dens n)
        Filter.atTop (nhds 0) := by
  intro h0
  have hconv :
      Filter.Tendsto (fun n : ℕ ↦ ramanujanPiGCF.nums n / ramanujanPiGCF.dens n)
        Filter.atTop (nhds (-Real.pi / 4)) :=
    tendsto_ramanujanPiGCF_convs.congr fun _ ↦ GenContFract.conv_eq_num_div_den
  have heq : (-Real.pi / 4 : ℝ) = 0 := tendsto_nhds_unique hconv h0
  linarith [Real.pi_pos]

/-- Super-exponential numerator growth: $|p_n| / c^n \to +\infty$ for every $c > 0$. -/
theorem tendsto_ramanujanPiGCF_nums_div_pow_atTop (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ |ramanujanPiGCF.nums n| / c ^ n) Filter.atTop Filter.atTop := by
  have habs :
      Filter.Tendsto (fun n : ℕ ↦ |ramanujanPiGCF.convs n|) Filter.atTop (nhds (Real.pi / 4)) := by
    simpa [abs_div, abs_of_pos Real.pi_pos] using tendsto_ramanujanPiGCF_convs.abs
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.pi / 8 < |ramanujanPiGCF.convs n| :=
    habs.eventually (lt_mem_nhds (by linarith [Real.pi_pos]))
  have hscaled :
      Filter.Tendsto (fun n : ℕ ↦ (Real.pi / 8) * (|ramanujanPiGCF.dens n| / c ^ n))
        Filter.atTop Filter.atTop :=
    (tendsto_ramanujanPiGCF_dens_div_pow_atTop c hc).const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  filter_upwards [hev] with n hn
  have hdn : ramanujanPiGCF.dens n ≠ 0 := ramanujanPiGCF_dens_ne_zero_all n
  have hnum_eq : |ramanujanPiGCF.nums n| = |ramanujanPiGCF.convs n| * |ramanujanPiGCF.dens n| := by
    rw [GenContFract.conv_eq_num_div_den, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hdn)]
  rw [hnum_eq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hn.le (div_nonneg (abs_nonneg _) (pow_pos hc n).le)

/-- Genuine minimal solution $y$ of the three-term recurrence via Pincherle's theorem:
$y_{n-1} / q_n = -\pi / 4 - p_n / q_n \to 0$. -/
theorem ramanujanPi_pincherleSol_minimal :
    let a₀ : ℕ → ℝ := fun k ↦ ramanujanPiNum (k + 1)
    let b₀ : ℕ → ℝ := fun k ↦ ramanujanPiDen (k + 1)
    ∃ y : ℤ → ℝ,
      LinearRecurrence.IsThreeTermRec a₀ b₀ y ∧
      (∀ n : ℕ, y ((n : ℤ) - 1) / ramanujanPiGCF.dens n =
        -Real.pi / 4 - ramanujanPiGCF.convs n) ∧
      Filter.Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 1) / ramanujanPiGCF.dens n)
        Filter.atTop (nhds 0) := by
  intro a₀' b₀'
  have hg : ramanujanPiGCF = ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a₀' k, b₀' k⟩⟩ :=
    ramanujanPiGCF_def
  have ha0 : a₀' 0 ≠ 0 := by simp [a₀', ramanujanPiNum_one]
  have hdens : ∀ᶠ n in Filter.atTop,
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a₀' k, b₀' k⟩⟩ : GenContFract ℝ).dens n ≠ 0 :=
    hg ▸ Filter.Eventually.of_forall ramanujanPiGCF_dens_ne_zero_all
  have hconv : Filter.Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a₀' k, b₀' k⟩⟩ : GenContFract ℝ).convs
      Filter.atTop (nhds (-Real.pi / 4)) := hg ▸ tendsto_ramanujanPiGCF_convs
  obtain ⟨y, hy, _, _, _, _, hrem, hlim⟩ :=
    GenContFract.exists_minimal_of_tendsto_convs a₀' b₀' ha0 hdens hconv
  refine ⟨y, hy, fun n ↦ ?_, ?_⟩
  · have hn := hrem n (by rw [← hg]; exact ramanujanPiGCF_dens_ne_zero_all n)
    rwa [← hg] at hn
  · rwa [← hg] at hlim

end

end Papers.arxiv_2601_08461

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2606_29554.OptimizerKernels
public import Papers.arxiv_2606_29554.OrderVarianceFloor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimizer-Class Kernel Contrasts, Asymptotic Floor, and Seed Budgets

Formalization of the optimizer-class kernel contrast hierarchy (`V_K = 0` for regular families,
`V_K = \Theta(\eta^2)` and `\mathrm{Var}_w = O(\eta^4)` / `\Theta(\eta^4)` for matched-clock
constant-denominator and exact geometric kernels, `\Theta(1)` contrast and `\Theta(\eta^2)`
variance for raw heavy-ball momentum under decay scaling, and `V_K > 0` with an asymptotic
`\eta^2 \mathcal{A}_K` variance floor), two-domain rearrangement extremes and `SD/range` identity,
and per-side shuffle-seed budget from Sections 2–3, Appendix A.3 (`app:variance-floor-proof`),
Appendix A.5 (`app:potential-sorting`), and Appendix C.10 (`app:floor-scope`) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.regular_contrastFactor_eq_zero`,
  `Papers.arxiv_2606_29554.matchedClock_affine_contrastFactor`, and
  `Papers.arxiv_2606_29554.affineApprox_contrastFactor_asymptotic`: Zero contrast for constant
  weights, affine-ramp closed form `c^2 (K^3 - K) / 12`, and leading `O(\eta^3)` asymptotic of
  `V_K` under affine weight expansions.
- `Papers.arxiv_2606_29554.heavyBall_matchedDecay_contrastFactor_tendsto`,
  `Papers.arxiv_2606_29554.heavyBall_matchedDecay_contrastFactor_isTheta`, and
  `Papers.arxiv_2606_29554.heavyBall_matchedDecay_variance_isTheta`: Non-flattening `\Theta(1)`
  contrast and `\Theta(\eta^2)` first-order variance of raw heavy-ball momentum under `\beta =`
  `e^{-a\eta}` (`sections/02_setup.tex:88`).
- `Papers.arxiv_2606_29554.matchedClock_kernelContrast_asymptotic`,
  `Papers.arxiv_2606_29554.matchedClock_kernelContrast_isBigO`,
  `Papers.arxiv_2606_29554.matchedClock_kernelContrast_isTheta`,
  `Papers.arxiv_2606_29554.matchedClock_firstOrder_variance_isTheta`, and
  `Papers.arxiv_2606_29554.matchedClock_readout_variance_isBigO`: Matched-clock contrast scaling
  `V_K(\eta) = \Theta(\eta^2)` and order-variance restoration `\Theta(\eta^4)` / `O(\eta^4)` for
  `matchedClockWeight`.
- `Papers.arxiv_2606_29554.matchedClockExactKernel_taylor_err`,
  `Papers.arxiv_2606_29554.matchedClock_exactKernelContrast_asymptotic`,
  `Papers.arxiv_2606_29554.matchedClock_exactKernelContrast_isBigO`,
  `Papers.arxiv_2606_29554.matchedClock_exactKernelContrast_isTheta`,
  `Papers.arxiv_2606_29554.matchedClockExact_firstOrder_variance_isTheta`, and
  `Papers.arxiv_2606_29554.matchedClockExact_readout_variance_isBigO`: First-order Taylor
  expansion, `V_K(\eta) = \Theta(\eta^2)`, and order-variance restoration `\Theta(\eta^4)` /
  `O(\eta^4)` for `matchedClockExactKernel`.
- `Papers.arxiv_2606_29554.adamW_kernel_antitone`,
  `Papers.arxiv_2606_29554.adamW_kernelContrast_pos`, and
  `Papers.arxiv_2606_29554.orderFluctuation_variance_asymptotic_floor`: Fixed-clock AdamW
  positive contrast `V_K > 0` and asymptotic `(1 - \gamma) \eta^2 \mathcal{A}_K` variance floor.
- `Papers.arxiv_2606_29554.revPerm`,
  `Papers.arxiv_2606_29554.antitone_sum_mul_perm_le`,
  `Papers.arxiv_2606_29554.antitone_rev_sum_mul_le_perm`,
  `Papers.arxiv_2606_29554.twoDomainPot`,
  `Papers.arxiv_2606_29554.twoDomain_orbit_extremes`,
  `Papers.arxiv_2606_29554.twoDomain_scaled_orbit_extremes`,
  `Papers.arxiv_2606_29554.twoDomain_orbit_range`,
  `Papers.arxiv_2606_29554.twoDomainSDRange`,
  `Papers.arxiv_2606_29554.twoDomainSDRange_pos`,
  `Papers.arxiv_2606_29554.twoDomain_sd_div_range_eq`,
  `Papers.arxiv_2606_29554.shuffleSeedBudget`,
  `Papers.arxiv_2606_29554.shuffleSeedBudget_le_of_power_bound`, and
  `Papers.arxiv_2606_29554.shuffleSeedBudget_iff_of_pos`: Two-domain rearrangement extremes,
  closed-form `SD/range` identity (`appendix/A_proofs.tex:117-130`), and per-side shuffle-seed
  budget (`eq:seed-count`).

## Source correspondence

- `sections/02_setup.tex`: Heavy-ball non-flattening (`line 88`).
- `sections/03_first_order.tex`: Matched-clock restoration (`lines 58-60`),
  .
- `appendix/A_proofs.tex`:  (`lines 87-135`),
   (`lines 159-162`).
- `appendix/C_additional_results.tex`:  (`line 175`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology

section OptimizerClassContrasts

/-- **Regular-optimizer zero contrast** (`appendix/A_proofs.tex:87-92`): Constant first-order
impulse weights `a_r \equiv c` have `V_K(a) = 0`. -/
theorem regular_contrastFactor_eq_zero (K : ℕ) (c : ℝ) :
    weightedSumContrastFactor (fun _ : Fin K => c) = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [weightedSumContrastFactor_def]; simp
  · have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [weightedSumContrastFactor_def]
    simp_rw [finitePopMean_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : c - (K : ℝ) * c / (K : ℝ) = 0 := by field_simp; ring
    simp [hsub]

private lemma sum_rev_nat_pow (K d : ℕ) :
    ∑ r : Fin K, (((K - r.1 : ℕ) : ℝ)) ^ d =
      ∑ j ∈ Finset.range K, (((j + 1 : ℕ) : ℝ)) ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (((K - r : ℕ) : ℝ)) ^ d)]
  refine Finset.sum_bij (fun r _ => K - 1 - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_range] at hr₁ hr₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨K - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr; simp only [Finset.mem_range] at hr
    rw [show K - 1 - r + 1 = K - r by omega]

private lemma sum_range_succ_nat (K : ℕ) :
    2 * ∑ j ∈ Finset.range K, (j + 1) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith

private lemma sum_range_succ_sq_nat (K : ℕ) :
    6 * ∑ j ∈ Finset.range K, (j + 1) ^ 2 = K * (K + 1) * (2 * K + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc 6 * ((∑ j ∈ Finset.range n, (j + 1) ^ 2) + (n + 1) ^ 2)
        = 6 * (∑ j ∈ Finset.range n, (j + 1) ^ 2) + 6 * (n + 1) ^ 2 := by ring
      _ = n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2 := by rw [ih]
      _ = (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) := by ring

/-- **Affine ramp contrast closed form** (`appendix/A_proofs.tex:98-105`): For `a_r = c (K - r)`
(`0`-indexed `r : Fin K`), `V_K(a) = c^2 (K^3 - K) / 12`. -/
theorem matchedClock_affine_contrastFactor (K : ℕ) (c : ℝ) :
    weightedSumContrastFactor (fun r : Fin K => c * ((K - r.1 : ℕ) : ℝ)) =
      c ^ 2 * ((K : ℝ) ^ 3 - (K : ℝ)) / 12 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [weightedSumContrastFactor_def]; simp
  · have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ∑ r : Fin K, ((K - r.1 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
      have hpow := sum_rev_nat_pow K 1
      simp only [pow_one] at hpow
      have hnat : ((2 * ∑ j ∈ Finset.range K, (j + 1) : ℕ) : ℝ) = ((K * (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_range_succ_nat K
      push_cast at hnat
      have hreal : (2 : ℝ) * ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) =
          (K : ℝ) * ((K : ℝ) + 1) := by simpa [Nat.cast_add, Nat.cast_one] using hnat
      linarith
    have h2 : ∑ r : Fin K, (((K - r.1 : ℕ) : ℝ)) ^ 2 =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 := by
      have hpow := sum_rev_nat_pow K 2
      have hnat : ((6 * ∑ j ∈ Finset.range K, (j + 1) ^ 2 : ℕ) : ℝ) =
          ((K * (K + 1) * (2 * K + 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_range_succ_sq_nat K
      push_cast at hnat
      have hreal : (6 : ℝ) * ∑ j ∈ Finset.range K, (((j + 1 : ℕ) : ℝ)) ^ 2 =
          (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hnat
      linarith
    rw [weightedSumContrastFactor_eq_sum_sq_sub hK, ← Finset.mul_sum, h1]
    have hsum_sq : ∑ r : Fin K, (c * ((K - r.1 : ℕ) : ℝ)) ^ 2 =
        c ^ 2 * ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6) := by
      simp_rw [mul_pow, ← Finset.mul_sum, h2]
    rw [hsum_sq]; field_simp; ring

/-- **Leading quadratic asymptotic of `V_K` under affine weight expansion**
(`appendix/A_proofs.tex:98-105`): If `W_r(\eta) = \ell_r \eta + O(\eta^2)` as `\eta \to 0^+`,
then `V_K(W(\eta)) = V_K(\ell)\,\eta^2 + O(\eta^3)`. -/
theorem affineApprox_contrastFactor_asymptotic {K : ℕ} (hK : 1 ≤ K) (W : Fin K → ℝ → ℝ)
    (ℓ : Fin K → ℝ)
    (hW : ∀ r : Fin K, (fun η : ℝ => W r η - ℓ r * η) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun η : ℝ => η ^ 2) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => W r η) -
          weightedSumContrastFactor ℓ * η ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun η : ℝ => η ^ 3 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have herr_bd : ∀ r : Fin K, ∃ C_r ≥ 0, ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |W r η - ℓ r * η| ≤ C_r * η ^ 2 := fun r => by
    rcases (Asymptotics.isBigO_iff.mp (hW r)) with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC] with η hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)] at hη
    exact le_trans hη (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η))
  choose C hC_nonneg hC_ev using herr_bd
  have hall_ev := eventually_all.mpr hC_ev
  let C_bar : ℝ := (∑ i : Fin K, C i) / (K : ℝ)
  let L_max : ℝ := ∑ r : Fin K, |ℓ r - finitePopMean K ℓ|
  let D_max : ℝ := ∑ r : Fin K, (C r + C_bar)
  let M : ℝ := 2 * L_max * D_max + (K : ℝ) * D_max ^ 2
  have hCbar_nn : 0 ≤ C_bar :=
    div_nonneg (Finset.sum_nonneg fun j _ => hC_nonneg j) (by positivity)
  have hD_nn : 0 ≤ D_max := Finset.sum_nonneg fun i _ => add_nonneg (hC_nonneg i) hCbar_nn
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [hall_ev, Ioo_mem_nhdsGT zero_lt_one] with η hη ⟨hη_pos, hη_lt1⟩
  have hmean_lin : finitePopMean K (fun r : Fin K => ℓ r * η) = finitePopMean K ℓ * η := by
    rw [finitePopMean_def, finitePopMean_def, ← Finset.sum_mul]; ring
  have hmean_diff : |finitePopMean K (fun r : Fin K => W r η) - finitePopMean K ℓ * η| ≤
      C_bar * η ^ 2 := by
    rw [← hmean_lin, finitePopMean_def, finitePopMean_def]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (Nat.cast_pos.mpr hK : (0 : ℝ) < (K : ℝ))]
    calc |∑ i : Fin K, (W i η - ℓ i * η)| / (K : ℝ)
        ≤ (∑ i : Fin K, |W i η - ℓ i * η|) / (K : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ ≤ (∑ i : Fin K, C i * η ^ 2) / (K : ℝ) := by gcongr with i _; exact hη i
      _ = C_bar * η ^ 2 := by dsimp [C_bar]; rw [← Finset.sum_mul]; ring
  have hlin_id : weightedSumContrastFactor ℓ * η ^ 2 =
      ∑ r : Fin K, ((ℓ r - finitePopMean K ℓ) * η) ^ 2 := by
    rw [weightedSumContrastFactor_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hlin_id, weightedSumContrastFactor_def]
  rw [← Finset.sum_sub_distrib, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hη_pos 3)]
  have hterm : ∀ r : Fin K,
      |(W r η - finitePopMean K (fun i => W i η)) ^ 2 - ((ℓ r - finitePopMean K ℓ) * η) ^ 2| ≤
        (2 * |ℓ r - finitePopMean K ℓ| * D_max + D_max ^ 2) * η ^ 3 := fun r => by
    set u := W r η - finitePopMean K (fun i => W i η)
    set v := (ℓ r - finitePopMean K ℓ) * η
    have huv_diff : |u - v| ≤ D_max * η ^ 2 := by
      have hid : u - v = (W r η - ℓ r * η) -
          (finitePopMean K (fun i => W i η) - finitePopMean K ℓ * η) := by dsimp [u, v]; ring
      have hci_le : C r + C_bar ≤ D_max :=
        Finset.single_le_sum (fun i _ => add_nonneg (hC_nonneg i) hCbar_nn) (Finset.mem_univ r)
      calc |u - v| ≤ |W r η - ℓ r * η| +
            |finitePopMean K (fun i => W i η) - finitePopMean K ℓ * η| := by
            rw [hid]; exact abs_sub _ _
        _ ≤ C r * η ^ 2 + C_bar * η ^ 2 := add_le_add (hη r) hmean_diff
        _ ≤ D_max * η ^ 2 := by
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right hci_le (sq_nonneg η)
    have hsq_id : u ^ 2 - v ^ 2 = (u - v) * (2 * v + (u - v)) := by ring
    have hv_abs : |v| = |ℓ r - finitePopMean K ℓ| * η := by
      dsimp [v]; rw [abs_mul, abs_of_pos hη_pos]
    have h2v_bd : |2 * v + (u - v)| ≤ 2 * (|ℓ r - finitePopMean K ℓ| * η) + D_max * η ^ 2 := by
      calc |2 * v + (u - v)| ≤ |2 * v| + |u - v| := abs_add_le _ _
        _ = 2 * |v| + |u - v| := by rw [abs_mul 2 v, abs_of_pos two_pos]
        _ ≤ 2 * (|ℓ r - finitePopMean K ℓ| * η) + D_max * η ^ 2 := by rw [hv_abs]; gcongr
    have hη2_le : η ^ 2 ≤ η := by nlinarith
    calc |u ^ 2 - v ^ 2| = |u - v| * |2 * v + (u - v)| := by rw [hsq_id, abs_mul]
      _ ≤ (D_max * η ^ 2) * (2 * (|ℓ r - finitePopMean K ℓ| * η) + D_max * η ^ 2) :=
          mul_le_mul huv_diff h2v_bd (abs_nonneg _) (mul_nonneg hD_nn (sq_nonneg η))
      _ ≤ (D_max * η ^ 2) * (2 * (|ℓ r - finitePopMean K ℓ| * η) + D_max * η) := by
          have h1 : D_max * η ^ 2 ≤ D_max * η := mul_le_mul_of_nonneg_left hη2_le hD_nn
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD_nn (sq_nonneg η))
      _ = (2 * |ℓ r - finitePopMean K ℓ| * D_max + D_max ^ 2) * η ^ 3 := by ring
  calc |∑ r : Fin K,
          ((W r η - finitePopMean K (fun i => W i η)) ^ 2 - ((ℓ r - finitePopMean K ℓ) * η) ^ 2)|
      ≤ ∑ r : Fin K,
          |(W r η - finitePopMean K (fun i => W i η)) ^ 2 - ((ℓ r - finitePopMean K ℓ) * η) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin K, (2 * |ℓ r - finitePopMean K ℓ| * D_max + D_max ^ 2) * η ^ 3 :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = M * η ^ 3 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        have h1 : ∑ r : Fin K, 2 * |ℓ r - finitePopMean K ℓ| * D_max = 2 * L_max * D_max := by
          dsimp [L_max]; rw [← Finset.sum_mul, ← Finset.mul_sum]
        have h2 : ∑ _r : Fin K, D_max ^ 2 = (K : ℝ) * D_max ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2]

private lemma matchedClockWeight_taylor_err {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (r K : ℕ) :
    (fun η : ℝ => matchedClockWeight a Tc r K η -
      (a * ((K - r : ℕ) : ℝ) / (1 - Real.exp (-a * Tc))) * η) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun η : ℝ => η ^ 2 := by
  let D₀ : ℝ := 1 - Real.exp (-a * Tc)
  have hD₀_pos : 0 < D₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hD₀_ne : D₀ ≠ 0 := hD₀_pos.ne'
  let k : ℝ := (K - r : ℕ)
  let s₁ : ℝ := (r + 1 : ℕ)
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have hs₁_nn : 0 ≤ s₁ := Nat.cast_nonneg _
  let δ : ℝ := min (1 / (a * (k + 1))) (1 / (a * (s₁ + 1)))
  have hδ_pos : 0 < δ := lt_min (one_div_pos.mpr (by positivity)) (one_div_pos.mpr (by positivity))
  let C : ℝ := (a ^ 2 * k ^ 2 + 2 * a ^ 2 * k * s₁ / D₀) / D₀
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with η ⟨hη_pos, hη_lt⟩
  have hmul_le : ∀ x : ℝ, 0 ≤ x → η ≤ 1 / (a * (x + 1)) → a * η * x ≤ 1 := fun x hx hle => by
    have h2 : η * (a * (x + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith
  have hη_le_k : a * η * k ≤ 1 := hmul_le k hk_nn (hη_lt.le.trans (min_le_left _ _))
  have hη_le_s : a * η * s₁ ≤ 1 := hmul_le s₁ hs₁_nn (hη_lt.le.trans (min_le_right _ _))
  let Dη : ℝ := 1 - Real.exp (-a * (Tc + η * s₁))
  have hDη_ge : D₀ ≤ Dη := by
    dsimp [D₀, Dη]
    have hηs : 0 ≤ η * s₁ := mul_nonneg hη_pos.le hs₁_nn
    linarith [Real.exp_le_exp.mpr (show -a * (Tc + η * s₁) ≤ -a * Tc by nlinarith [ha, hηs])]
  have hDη_pos : 0 < Dη := lt_of_lt_of_le hD₀_pos hDη_ge
  have hnum_err : |1 - Real.exp (-a * η * k) - a * k * η| ≤ a ^ 2 * k ^ 2 * η ^ 2 := by
    have hnonpos : -a * η * k ≤ 0 := by
      have hηk : 0 ≤ η * k := mul_nonneg hη_pos.le hk_nn
      nlinarith [ha, hηk]
    have hx : |-a * η * k| ≤ 1 := by rw [abs_of_nonpos hnonpos]; linarith
    calc |1 - Real.exp (-a * η * k) - a * k * η|
        = |Real.exp (-a * η * k) - 1 - (-a * η * k)| := by
          rw [← abs_neg]; congr 1; ring
      _ ≤ (-a * η * k) ^ 2 := Real.abs_exp_sub_one_sub_id_le hx
      _ = a ^ 2 * k ^ 2 * η ^ 2 := by ring
  have hden_err : |Dη - D₀| ≤ 2 * a * s₁ * η := by
    have hnonpos : -a * η * s₁ ≤ 0 := by
      have hηs : 0 ≤ η * s₁ := mul_nonneg hη_pos.le hs₁_nn
      nlinarith [ha, hηs]
    have hx : |-a * η * s₁| ≤ 1 := by rw [abs_of_nonpos hnonpos]; linarith
    have heq : Dη - D₀ = Real.exp (-a * Tc) * (1 - Real.exp (-a * η * s₁)) := by
      dsimp [Dη, D₀]; rw [show -a * (Tc + η * s₁) = -a * Tc + -a * η * s₁ by ring, Real.exp_add]
      ring
    calc |Dη - D₀| = |Real.exp (-a * Tc)| * |1 - Real.exp (-a * η * s₁)| := by rw [heq, abs_mul]
      _ ≤ 1 * |Real.exp (-a * η * s₁) - 1| := by
          rw [abs_of_nonneg (Real.exp_pos _).le, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (abs_nonneg _)
      _ ≤ 2 * |-a * η * s₁| := by rw [one_mul]; exact Real.abs_exp_sub_one_le hx
      _ = 2 * a * s₁ * η := by rw [abs_of_nonpos hnonpos]; ring
  have hsplit : matchedClockWeight a Tc r K η - (a * k / D₀) * η =
      ((1 - Real.exp (-a * η * k) - a * k * η) * D₀ - (a * k * η) * (Dη - D₀)) / (Dη * D₀) := by
    rw [matchedClockWeight_def]
    change (1 - Real.exp (-a * η * k)) / Dη - (a * k / D₀) * η = _
    have hDη_ne : Dη ≠ 0 := hDη_pos.ne'
    field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η), hsplit, abs_div,
    abs_of_pos (mul_pos hDη_pos hD₀_pos)]
  have hnum_tri : |(1 - Real.exp (-a * η * k) - a * k * η) * D₀ - (a * k * η) * (Dη - D₀)| ≤
      (a ^ 2 * k ^ 2 * D₀ + 2 * a ^ 2 * k * s₁) * η ^ 2 := by
    calc |(1 - Real.exp (-a * η * k) - a * k * η) * D₀ - (a * k * η) * (Dη - D₀)|
        ≤ |(1 - Real.exp (-a * η * k) - a * k * η) * D₀| + |(a * k * η) * (Dη - D₀)| :=
          abs_sub _ _
      _ = |1 - Real.exp (-a * η * k) - a * k * η| * D₀ + (a * k * η) * |Dη - D₀| := by
          rw [abs_mul, abs_mul, abs_of_pos hD₀_pos, abs_of_nonneg (by positivity : 0 ≤ a * k * η)]
      _ ≤ (a ^ 2 * k ^ 2 * η ^ 2) * D₀ + (a * k * η) * (2 * a * s₁ * η) := by gcongr
      _ = (a ^ 2 * k ^ 2 * D₀ + 2 * a ^ 2 * k * s₁) * η ^ 2 := by ring
  calc |(1 - Real.exp (-a * η * k) - a * k * η) * D₀ - (a * k * η) * (Dη - D₀)| / (Dη * D₀)
      ≤ ((a ^ 2 * k ^ 2 * D₀ + 2 * a ^ 2 * k * s₁) * η ^ 2) / (D₀ * D₀) :=
        div_le_div₀ (by positivity) hnum_tri (mul_pos hD₀_pos hD₀_pos)
          (mul_le_mul_of_nonneg_right hDη_ge hD₀_pos.le)
    _ = C * η ^ 2 := by dsimp [C]; field_simp

private lemma contrastFactor_isBigO_of_asymptotic {f : ℝ → ℝ} {c₀ : ℝ}
    (hasymp : (fun η : ℝ => f η - c₀ * η ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 3) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  have hcube : (fun η : ℝ => η ^ 3) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η ⟨hη0, hη1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hη0 3),
      abs_of_pos (sq_pos_of_pos hη0), one_mul]
    nlinarith
  have hrem := hasymp.trans hcube
  have hlead : (fun η : ℝ => c₀ * η ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 :=
    (Asymptotics.isBigO_refl (fun η : ℝ => η ^ 2) _).const_mul_left c₀
  simpa [sub_add_cancel] using hrem.add hlead

private lemma contrastFactor_isTheta_of_asymptotic {f : ℝ → ℝ} {c₀ : ℝ}
    (hf_nn : ∀ η, 0 ≤ f η) (hc₀_pos : 0 < c₀)
    (hasymp : (fun η : ℝ => f η - c₀ * η ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 3) :
    f =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  refine ⟨contrastFactor_isBigO_of_asymptotic hasymp, ?_⟩
  rcases Asymptotics.isBigO_iff.mp hasymp with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let δ : ℝ := min 1 (c₀ / (2 * (C' + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / c₀, ?_⟩
  filter_upwards [hC, Ioo_mem_nhdsGT hδ_pos] with η hη ⟨hη_pos, hη_lt⟩
  have hη_le1 : C' * η ≤ c₀ / 2 := by
    have h2 : η * (2 * (C' + 1)) ≤ c₀ :=
      (le_div_iff₀ (by positivity)).mp (hη_lt.le.trans (min_le_right _ _))
    nlinarith [le_max_right C 0]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hη_pos 3)] at hη
  have hrem_le : |f η - c₀ * η ^ 2| ≤ (c₀ / 2) * η ^ 2 := by
    calc |f η - c₀ * η ^ 2|
        ≤ C * η ^ 3 := hη
      _ ≤ C' * η ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hη_pos.le 3)
      _ = (C' * η) * η ^ 2 := by ring
      _ ≤ (c₀ / 2) * η ^ 2 := mul_le_mul_of_nonneg_right hη_le1 (sq_nonneg η)
  have hlow : (c₀ / 2) * η ^ 2 ≤ f η := by linarith [(abs_le.mp hrem_le).1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η), abs_of_nonneg (hf_nn η)]
  calc η ^ 2 = (2 / c₀) * ((c₀ / 2) * η ^ 2) := by field_simp
    _ ≤ (2 / c₀) * f η := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Matched-clock `V_K` leading asymptotic** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-105`): For `a > 0`, `T_c > 0`, and `K \ge 1`,
`V_K(\eta) = \frac{a^2 (K^3 - K)}{12 (1 - e^{-a T_c})^2} \eta^2 + O(\eta^3)` as `\eta \to 0^+`. -/
theorem matchedClock_kernelContrast_asymptotic {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 1 ≤ K) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockWeight a Tc r.1 K η) -
          a ^ 2 * ((K : ℝ) ^ 3 - (K : ℝ)) / (12 * (1 - Real.exp (-a * Tc)) ^ 2) * η ^ 2)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 3 := by
  let D₀ : ℝ := 1 - Real.exp (-a * Tc)
  have hD₀_ne : D₀ ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  let c : ℝ := a / D₀
  let ℓ : Fin K → ℝ := fun r => c * ((K - r.1 : ℕ) : ℝ)
  have hℓ : ∀ r : Fin K, (fun η : ℝ => matchedClockWeight a Tc r.1 K η - ℓ r * η)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := fun r => by
    convert matchedClockWeight_taylor_err ha hTc r.1 K using 1
    ext η; dsimp [ℓ, c, D₀]; ring
  have hasymp := affineApprox_contrastFactor_asymptotic hK
    (fun r : Fin K => fun η => matchedClockWeight a Tc r.1 K η) ℓ hℓ
  have haff : weightedSumContrastFactor ℓ =
      a ^ 2 * ((K : ℝ) ^ 3 - (K : ℝ)) / (12 * D₀ ^ 2) := by
    rw [show ℓ = fun r : Fin K => c * ((K - r.1 : ℕ) : ℝ) from rfl,
      matchedClock_affine_contrastFactor K c]
    dsimp [c]; field_simp
  simpa only [haff] using hasymp

/-- **Matched-clock `V_K = O(\eta^2)` scaling** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-106`): For `a > 0` and `T_c > 0`, the matched-clock contrast factor
satisfies `V_K(\eta) = O(\eta^2)` as `\eta \to 0^+`. -/
theorem matchedClock_kernelContrast_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (K : ℕ) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockWeight a Tc r.1 K η))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hconst : (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin 0 => matchedClockWeight a Tc r.1 0 η)) =
        fun _ => (0 : ℝ) := by ext η; rw [weightedSumContrastFactor_def]; simp
    rw [hconst]; exact Asymptotics.isBigO_zero _ _
  · exact contrastFactor_isBigO_of_asymptotic (matchedClock_kernelContrast_asymptotic ha hTc hK)

/-- **Matched-clock `V_K = \Theta(\eta^2)` exact order** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-105`): For `a > 0`, `T_c > 0`, and `K \ge 2`,
`V_K(\eta) = \Theta(\eta^2)` as `\eta \to 0^+`. -/
theorem matchedClock_kernelContrast_isTheta {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 2 ≤ K) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockWeight a Tc r.1 K η))
      =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  have hD₀_pos : 0 < 1 - Real.exp (-a * Tc) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcube : 0 < (K : ℝ) ^ 3 - (K : ℝ) := by
    rw [show (K : ℝ) ^ 3 - (K : ℝ) = (K : ℝ) * ((K : ℝ) ^ 2 - 1) by ring]
    exact mul_pos (by linarith) (sub_pos.mpr (by nlinarith))
  exact contrastFactor_isTheta_of_asymptotic
    (fun _ => weightedSumContrastFactor_nonneg _)
    (by positivity)
    (matchedClock_kernelContrast_asymptotic ha hTc (by omega : 1 ≤ K))

/-- **Exact matched-clock first-order Taylor expansion** (`sections/03_first_order.tex`,
`appendix/A_proofs.tex`): For `a > 0` and `T_c > 0`, the exact geometric-series matched-clock
impulse weight satisfies
`W_{r,K}^{\mathrm{matched,exact}}(\eta) = \frac{a (K - r)}{1 - e^{-a T_c}} \eta + O(\eta^2)`
as `\eta \to 0^+`. -/
theorem matchedClockExactKernel_taylor_err {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (r K : ℕ) :
    (fun η : ℝ => matchedClockExactKernel a Tc r K η -
      (a * ((K - r : ℕ) : ℝ) / (1 - Real.exp (-a * Tc))) * η) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun η : ℝ => η ^ 2 := by
  have h1 := matchedClockExactKernel_sub_matchedClockWeight ha hTc r K
  have h2 := matchedClockWeight_taylor_err ha hTc r K
  simpa [sub_add_sub_cancel] using h1.add h2

/-- **Exact matched-clock `V_K` leading asymptotic** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-105`): For `a > 0`, `T_c > 0`, and `K \ge 1`, the contrast factor of
the exact matched-clock kernel satisfies
`V_K^{\mathrm{exact}}(\eta) = \frac{a^2 (K^3 - K)}{12 (1 - e^{-a T_c})^2} \eta^2 + O(\eta^3)`
as `\eta \to 0^+`. -/
theorem matchedClock_exactKernelContrast_asymptotic {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 1 ≤ K) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockExactKernel a Tc r.1 K η) -
          a ^ 2 * ((K : ℝ) ^ 3 - (K : ℝ)) / (12 * (1 - Real.exp (-a * Tc)) ^ 2) * η ^ 2)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 3 := by
  let D₀ : ℝ := 1 - Real.exp (-a * Tc)
  have hD₀_ne : D₀ ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  let c : ℝ := a / D₀
  let ℓ : Fin K → ℝ := fun r => c * ((K - r.1 : ℕ) : ℝ)
  have hℓ : ∀ r : Fin K, (fun η : ℝ => matchedClockExactKernel a Tc r.1 K η - ℓ r * η)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := fun r => by
    convert matchedClockExactKernel_taylor_err ha hTc r.1 K using 1
    ext η; dsimp [ℓ, c, D₀]; ring
  have hasymp := affineApprox_contrastFactor_asymptotic hK
    (fun r : Fin K => fun η => matchedClockExactKernel a Tc r.1 K η) ℓ hℓ
  have haff : weightedSumContrastFactor ℓ =
      a ^ 2 * ((K : ℝ) ^ 3 - (K : ℝ)) / (12 * D₀ ^ 2) := by
    rw [show ℓ = fun r : Fin K => c * ((K - r.1 : ℕ) : ℝ) from rfl,
      matchedClock_affine_contrastFactor K c]
    dsimp [c]; field_simp
  simpa only [haff] using hasymp

/-- **Exact matched-clock `V_K = O(\eta^2)` scaling** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-106`): For `a > 0` and `T_c > 0`, the contrast factor of
`matchedClockExactKernel` satisfies `V_K^{\mathrm{exact}}(\eta) = O(\eta^2)` as
`\eta \to 0^+`. -/
theorem matchedClock_exactKernelContrast_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (K : ℕ) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockExactKernel a Tc r.1 K η))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hconst : (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin 0 => matchedClockExactKernel a Tc r.1 0 η)) =
        fun _ => (0 : ℝ) := by ext η; rw [weightedSumContrastFactor_def]; simp
    rw [hconst]; exact Asymptotics.isBigO_zero _ _
  · exact contrastFactor_isBigO_of_asymptotic
      (matchedClock_exactKernelContrast_asymptotic ha hTc hK)

/-- **Exact matched-clock `V_K = \Theta(\eta^2)` exact order** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:103-105`): For `a > 0`, `T_c > 0`, and `K \ge 2`,
`V_K^{\mathrm{exact}}(\eta) = \Theta(\eta^2)` as `\eta \to 0^+`. -/
theorem matchedClock_exactKernelContrast_isTheta {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 2 ≤ K) :
    (fun η : ℝ =>
        weightedSumContrastFactor (fun r : Fin K => matchedClockExactKernel a Tc r.1 K η))
      =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  have hD₀_pos : 0 < 1 - Real.exp (-a * Tc) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcube : 0 < (K : ℝ) ^ 3 - (K : ℝ) := by
    rw [show (K : ℝ) ^ 3 - (K : ℝ) = (K : ℝ) * ((K : ℝ) ^ 2 - 1) by ring]
    exact mul_pos (by linarith) (sub_pos.mpr (by nlinarith))
  exact contrastFactor_isTheta_of_asymptotic
    (fun _ => weightedSumContrastFactor_nonneg _)
    (by positivity)
    (matchedClock_exactKernelContrast_asymptotic ha hTc (by omega : 1 ≤ K))

private lemma tendsto_finset_sum_cb {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : ι → ℝ} {F : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (nhds (l i))) :
    Tendsto (fun η : ℝ => ∑ i ∈ s, f i η) F (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_weightedSumContrastFactor {K : ℕ} {F : Filter ℝ}
    {w : Fin K → ℝ → ℝ} {ℓ : Fin K → ℝ}
    (hw : ∀ r : Fin K, Tendsto (w r) F (nhds (ℓ r))) :
    Tendsto (fun η : ℝ => weightedSumContrastFactor (fun r : Fin K => w r η)) F
      (nhds (weightedSumContrastFactor ℓ)) := by
  have hmean : Tendsto (fun η : ℝ => finitePopMean K (fun r : Fin K => w r η)) F
      (nhds (finitePopMean K ℓ)) := by
    simp_rw [finitePopMean_def]
    exact (tendsto_finset_sum_cb Finset.univ fun r _ => hw r).div_const (K : ℝ)
  simp_rw [weightedSumContrastFactor_def]
  exact tendsto_finset_sum_cb Finset.univ fun r _ => ((hw r).sub hmean).pow 2

private lemma isTheta_one_of_tendsto_pos {F : Filter ℝ} {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto f F (nhds L)) : f =Θ[F] fun _ : ℝ => (1 : ℝ) := by
  have hev : ∀ᶠ η in F, L / 2 ≤ f η ∧ f η ≤ 3 * L / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hf (L / 2) (by linarith)] with η hη
    rw [Real.dist_eq, abs_lt] at hη
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3 * L / 2, ?_⟩
    filter_upwards [hev] with η ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (by linarith)]
    exact hhi
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 / L, ?_⟩
    filter_upwards [hev] with η ⟨hlo, _⟩
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 : ℝ) = (2 / L) * (L / 2) := by field_simp
      _ ≤ (2 / L) * f η := mul_le_mul_of_nonneg_left hlo (by positivity)

private lemma permLinearStat_firstOrder_variance_eq {K : ℕ} (hK : 2 ≤ K)
    (c₀ : ℝ → ℝ) (W : ℝ → Fin K → ℝ) (φ : Fin K → ℝ) (η : ℝ) :
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => η * (c₀ η - permLinearStat K (W η) φ σ)) (uniformPermMeasure K) =
      η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ *
        weightedSumContrastFactor (W η)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  have hmeas : Measurable (fun σ => c₀ η - permLinearStat K (W η) φ σ) := fun _ _ => trivial
  change Var[fun σ => η * (c₀ η - permLinearStat K (W η) φ σ); μ] = _
  rw [variance_const_mul, var_const_sub_permStat, waldWolfowitz_variance_uniformPermMeasure hK]

private lemma variance_matched_firstOrder_isTheta {K : ℕ} (hK : 2 ≤ K)
    {F : Filter ℝ} {c₀ : ℝ → ℝ} {W : ℝ → Fin K → ℝ} {φ : Fin K → ℝ}
    {g : ℝ → ℝ} (hφ : 0 < finitePopVar K φ)
    (hV : (fun η : ℝ => weightedSumContrastFactor (W η)) =Θ[F] g) :
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => η * (c₀ η - permLinearStat K (W η) φ σ)) (uniformPermMeasure K)) =Θ[F]
      fun η : ℝ => η ^ 2 * g η := by
  let coeff : ℝ := (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcoeff_pos : 0 < coeff := by
    dsimp [coeff]
    exact mul_pos (div_pos (by linarith) (by linarith)) hφ
  have hfun : (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => η * (c₀ η - permLinearStat K (W η) φ σ)) (uniformPermMeasure K)) =
      fun η : ℝ => η ^ 2 * (coeff * weightedSumContrastFactor (W η)) := by
    ext η; rw [permLinearStat_firstOrder_variance_eq hK c₀ W φ η]
  rw [hfun]
  exact (Asymptotics.isTheta_refl (fun η : ℝ => η ^ 2) F).mul (hV.const_mul_left hcoeff_pos.ne')

private lemma var_le_of_uniform_bound_cb {Ω : Type*} [Finite Ω]
    {μ : @Measure Ω ⊤} [IsProbabilityMeasure μ] (V : Ω → ℝ) {C : ℝ}
    (hV : ∀ ω, |V ω| ≤ C) :
    let _ : MeasurableSpace Ω := ⊤
    Var[V; μ] ≤ (2 * C) ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have hmeas : Measurable V := fun _ _ => trivial
  obtain ⟨M, hM⟩ := Finite.exists_le (fun ω => ‖V ω‖)
  have hV_mem : MemLp V 2 μ := MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all μ hM)
  have hV_int : Integrable V μ := hV_mem.integrable one_le_two
  have hmeanV : |μ[V]| ≤ C := by
    calc |∫ ω', V ω' ∂μ| ≤ ∫ ω', |V ω'| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', C ∂μ := integral_mono hV_int.abs (integrable_const C) hV
      _ = C := by simp
  have hV_cent : ∀ ω, (V ω - μ[V]) ^ 2 ≤ (2 * C) ^ 2 := fun ω => by
    have habs : |V ω - μ[V]| ≤ 2 * C := by
      calc |V ω - μ[V]| ≤ |V ω| + |μ[V]| := abs_sub _ _
        _ ≤ C + C := add_le_add (hV ω) hmeanV
        _ = 2 * C := by ring
    have hsq : |V ω - μ[V]| ^ 2 ≤ (2 * C) ^ 2 := by gcongr
    simpa [sq_abs] using hsq
  have hsq_int : Integrable (fun ω => (V ω - μ[V]) ^ 2) μ := by
    have hm := (hV_mem.sub (memLp_const (μ[V]))).integrable_mul (hV_mem.sub (memLp_const (μ[V])))
    exact hm.congr (ae_of_all μ fun ω => by dsimp [Pi.mul_apply, Pi.sub_apply]; ring)
  rw [variance_eq_integral hV_mem.aemeasurable]
  calc ∫ ω, (V ω - μ[V]) ^ 2 ∂μ
      ≤ ∫ _ω, (2 * C) ^ 2 ∂μ := integral_mono hsq_int (integrable_const _) hV_cent
    _ = (2 * C) ^ 2 := by simp

private lemma variance_matched_readout_isBigO {K : ℕ} (W : ℕ → ℕ → ℝ → ℝ)
    (hW : ∀ r : Fin K, (fun η : ℝ => W r.1 K η) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η)
    (c₀ : ℝ → ℝ) (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ)
    (R : ℝ → Equiv.Perm (Fin K) → ℝ) (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ η - permLinearStat K (fun r => W r.1 K η) φ σ) + η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, 0 < η → η ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
      (readout η) (uniformPermMeasure K)) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 4 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  have hW_bd : ∀ r : Fin K, ∃ C_r ≥ 0, ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |W r.1 K η| ≤ C_r * η := fun r => by
    rcases Asymptotics.isBigO_iff.mp (hW r) with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with η hη (hη_pos : 0 < η)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos] at hη
    exact le_trans hη (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le)
  choose C hC_nn hC_ev using hW_bd
  have hall_W := eventually_all.mpr hC_ev
  rcases hR with ⟨η₀, hη₀, C_R, hCR, hR_bd⟩
  let C_W : ℝ := ∑ r : Fin K, C r
  let Φ : ℝ := ∑ i : Fin K, |φ i|
  let C_Q : ℝ := ∑ σ : Equiv.Perm (Fin K), |Q σ|
  have hCW_nn : 0 ≤ C_W := Finset.sum_nonneg fun r _ => hC_nn r
  have hΦ_nn : 0 ≤ Φ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hCQ_nn : 0 ≤ C_Q := Finset.sum_nonneg fun σ _ => abs_nonneg _
  let M : ℝ := C_W * Φ + C_Q + C_R
  have hM_nn : 0 ≤ M := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * M) ^ 2, ?_⟩
  filter_upwards [hall_W, Ioo_mem_nhdsGT (lt_min hη₀ zero_lt_one)] with η hη ⟨hη_pos, hη_lt⟩
  have hη_le0 : η ≤ η₀ := hη_lt.le.trans (min_le_left _ _)
  have hη_le1 : η ≤ 1 := hη_lt.le.trans (min_le_right _ _)
  let centered : Equiv.Perm (Fin K) → ℝ := fun σ =>
    -η * permLinearStat K (fun r => W r.1 K η) φ σ + η ^ 2 * Q σ + η ^ 3 * R η σ
  have hvar_eq : Var[readout η; μ] = Var[centered; μ] := by
    have hsplit : readout η = fun σ => (η * c₀ η) + centered σ := by
      ext σ; dsimp [centered]; rw [hread]; ring
    have hmeas : Measurable centered := fun _ _ => trivial
    rw [hsplit]
    exact variance_const_add hmeas.aestronglyMeasurable (η * c₀ η)
  have hstat_bd : ∀ σ : Equiv.Perm (Fin K),
      |permLinearStat K (fun r => W r.1 K η) φ σ| ≤ C_W * Φ * η := fun σ => by
    rw [permLinearStat_def]
    calc |∑ r : Fin K, W r.1 K η * φ (σ r)|
        ≤ ∑ r : Fin K, |W r.1 K η * φ (σ r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin K, |W r.1 K η| * |φ (σ r)| := by simp_rw [abs_mul]
      _ ≤ ∑ r : Fin K, (C r * η) * Φ := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hφ_le : |φ (σ r)| ≤ Φ :=
            Finset.single_le_sum (fun i _ => abs_nonneg (φ i)) (Finset.mem_univ (σ r))
          exact mul_le_mul (hη r) hφ_le (abs_nonneg _) (mul_nonneg (hC_nn r) hη_pos.le)
      _ = C_W * Φ * η := by dsimp [C_W]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hcent_bd : ∀ σ : Equiv.Perm (Fin K), |centered σ| ≤ M * η ^ 2 := fun σ => by
    have hQ_le : |Q σ| ≤ C_Q :=
      Finset.single_le_sum (fun τ _ => abs_nonneg (Q τ)) (Finset.mem_univ σ)
    have hR_le : |R η σ| ≤ C_R := hR_bd η hη_pos hη_le0 σ
    have hη3_le : η ^ 3 ≤ η ^ 2 := by nlinarith
    have h1 : |-η * permLinearStat K (fun r => W r.1 K η) φ σ| ≤ C_W * Φ * η ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hη_pos]
      calc η * |permLinearStat K (fun r => W r.1 K η) φ σ|
          ≤ η * (C_W * Φ * η) := mul_le_mul_of_nonneg_left (hstat_bd σ) hη_pos.le
        _ = C_W * Φ * η ^ 2 := by ring
    have h2 : |η ^ 2 * Q σ| ≤ C_Q * η ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
      calc η ^ 2 * |Q σ| ≤ η ^ 2 * C_Q := mul_le_mul_of_nonneg_left hQ_le (sq_nonneg η)
        _ = C_Q * η ^ 2 := by ring
    have h3 : |η ^ 3 * R η σ| ≤ C_R * η ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hη_pos.le 3)]
      calc η ^ 3 * |R η σ| ≤ η ^ 2 * C_R := mul_le_mul hη3_le hR_le (abs_nonneg _) (sq_nonneg η)
        _ = C_R * η ^ 2 := by ring
    calc |centered σ|
        ≤ |-η * permLinearStat K (fun r => W r.1 K η) φ σ + η ^ 2 * Q σ| + |η ^ 3 * R η σ| :=
          abs_add_le _ _
      _ ≤ |-η * permLinearStat K (fun r => W r.1 K η) φ σ| + |η ^ 2 * Q σ| + |η ^ 3 * R η σ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ C_W * Φ * η ^ 2 + C_Q * η ^ 2 + C_R * η ^ 2 := by linarith
      _ = M * η ^ 2 := by dsimp [M]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _),
    abs_of_nonneg (by positivity : 0 ≤ η ^ 4)]
  change Var[readout η; μ] ≤ (2 * M) ^ 2 * η ^ 4
  rw [hvar_eq]
  calc Var[centered; μ] ≤ (2 * (M * η ^ 2)) ^ 2 := var_le_of_uniform_bound_cb centered hcent_bd
    _ = (2 * M) ^ 2 * η ^ 4 := by ring

/-- **Raw heavy-ball non-flattening contrast limit** (`sections/02_setup.tex:88`):
Under `\beta = e^{-a \eta}`, the unnormalized heavy-ball contrast factor converges to
`(K^3 - K) / 12` as `\eta \to 0` rather than shrinking as `O(\eta^2)`. -/
theorem heavyBall_matchedDecay_contrastFactor_tendsto (a : ℝ) (K : ℕ) :
    Tendsto
      (fun η : ℝ =>
        weightedSumContrastFactor
          (fun r : Fin K => heavyBallImpulseWeight (Real.exp (-a * η)) r.1 K))
      (nhds (0 : ℝ)) (nhds (((K : ℝ) ^ 3 - (K : ℝ)) / 12)) := by
  have haff := matchedClock_affine_contrastFactor K 1
  simp only [one_pow, one_mul] at haff
  rw [← haff]
  exact tendsto_weightedSumContrastFactor (K := K) (F := nhds (0 : ℝ))
    (w := fun r : Fin K => fun η : ℝ => heavyBallImpulseWeight (Real.exp (-a * η)) r.1 K)
    (ℓ := fun r : Fin K => ((K - r.1 : ℕ) : ℝ))
    (fun r => by
      simpa only [Nat.card_Ico] using heavyBallImpulseWeight_matchedDecay_tendsto a r.1 K)

/-- **Raw heavy-ball `\Theta(1)` contrast scaling under decay scaling**
(`sections/02_setup.tex:88`): For `K \ge 2`, `V_K(\beta = e^{-a \eta}) = \Theta(1)` as
`\eta \to 0`. -/
theorem heavyBall_matchedDecay_contrastFactor_isTheta {K : ℕ} (hK : 2 ≤ K) (a : ℝ) :
    (fun η : ℝ =>
      weightedSumContrastFactor
        (fun r : Fin K => heavyBallImpulseWeight (Real.exp (-a * η)) r.1 K))
      =Θ[nhds (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcube : (K : ℝ) ^ 3 - (K : ℝ) = (K : ℝ) * ((K : ℝ) ^ 2 - 1) := by ring
  have hpos : 0 < ((K : ℝ) ^ 3 - (K : ℝ)) / 12 := by
    rw [hcube]
    have : 0 < (K : ℝ) ^ 2 - 1 := sub_pos.mpr (by nlinarith)
    exact div_pos (mul_pos (by linarith) this) (by norm_num)
  exact isTheta_one_of_tendsto_pos hpos (heavyBall_matchedDecay_contrastFactor_tendsto a K)

/-- **Raw heavy-ball `\Theta(\eta^2)` first-order order variance** (`sections/02_setup.tex:88`):
For `K \ge 2` and `0 < \sigma_\phi^2`, scaling `\beta = e^{-a \eta}` alone leaves the first-order
heavy-ball permutation variance in the `\Theta(\eta^2)` fixed-clock regime rather than restoring
`O(\eta^4)` scaling. -/
theorem heavyBall_matchedDecay_variance_isTheta {K : ℕ} (hK : 2 ≤ K) (a : ℝ)
    (c₀ : ℝ → ℝ) {φ : Fin K → ℝ} (hφ : 0 < finitePopVar K φ) :
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => η * (c₀ η - permLinearStat K
          (fun r => heavyBallImpulseWeight (Real.exp (-a * η)) r.1 K) φ σ))
        (uniformPermMeasure K)) =Θ[nhds (0 : ℝ)] fun η : ℝ => η ^ 2 := by
  simpa using variance_matched_firstOrder_isTheta hK hφ
    (heavyBall_matchedDecay_contrastFactor_isTheta hK a)

/-- **Matched-clock first-order `\Theta(\eta^4)` variance restoration**
(`sections/03_first_order.tex:58-60`, `appendix/A_proofs.tex:106`): For `a > 0`, `T_c > 0`,
`K \ge 2`, and `0 < \sigma_\phi^2`, the matched-clock first-order permutation variance scales as
`\Theta(\eta^4)` as `\eta \to 0^+`. -/
theorem matchedClock_firstOrder_variance_isTheta {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 2 ≤ K) (c₀ : ℝ → ℝ) {φ : Fin K → ℝ} (hφ : 0 < finitePopVar K φ) :
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => η * (c₀ η - permLinearStat K (fun r => matchedClockWeight a Tc r.1 K η) φ σ))
        (uniformPermMeasure K)) =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 4 := by
  convert variance_matched_firstOrder_isTheta hK hφ
    (matchedClock_kernelContrast_isTheta ha hTc hK) using 1
  ext η; ring

/-- **Matched-clock full-readout `O(\eta^4)` variance restoration**
(`sections/03_first_order.tex:59`, `appendix/A_proofs.tex:106`): When the first-order kernel
follows `matchedClockWeight` and the cubic remainder is uniformly bounded near `\eta = 0^+`,
the full readout variance returns to the regular `O(\eta^4)` class. -/
theorem matchedClock_readout_variance_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (c₀ : ℝ → ℝ) (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ)
    (R : ℝ → Equiv.Perm (Fin K) → ℝ) (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ η - permLinearStat K (fun r => matchedClockWeight a Tc r.1 K η) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, 0 < η → η ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
      (readout η) (uniformPermMeasure K)) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 4 :=
  variance_matched_readout_isBigO (matchedClockWeight a Tc)
    (fun r => matchedClockWeight_isBigO ha hTc r.1 K) c₀ φ Q R readout hread hR

/-- **Exact matched-clock first-order `\Theta(\eta^4)` variance restoration**
(`sections/03_first_order.tex:58-60`, `appendix/A_proofs.tex:106`): For `a > 0`, `T_c > 0`,
`K \ge 2`, and `0 < \sigma_\phi^2`, the exact geometric-series matched-clock first-order
permutation variance scales as `\Theta(\eta^4)` as `\eta \to 0^+`. -/
theorem matchedClockExact_firstOrder_variance_isTheta {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (hK : 2 ≤ K) (c₀ : ℝ → ℝ) {φ : Fin K → ℝ} (hφ : 0 < finitePopVar K φ) :
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ =>
          η * (c₀ η - permLinearStat K (fun r => matchedClockExactKernel a Tc r.1 K η) φ σ))
        (uniformPermMeasure K)) =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 4 := by
  convert variance_matched_firstOrder_isTheta hK hφ
    (matchedClock_exactKernelContrast_isTheta ha hTc hK) using 1
  ext η; ring

/-- **Exact matched-clock full-readout `O(\eta^4)` variance restoration**
(`sections/03_first_order.tex:59`, `appendix/A_proofs.tex:106`): Under `matchedClockExactKernel`
and a uniformly bounded cubic remainder near `\eta = 0^+`, the full readout permutation variance
returns to the regular `O(\eta^4)` class. -/
theorem matchedClockExact_readout_variance_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    {K : ℕ} (c₀ : ℝ → ℝ) (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ)
    (R : ℝ → Equiv.Perm (Fin K) → ℝ) (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ η - permLinearStat K (fun r => matchedClockExactKernel a Tc r.1 K η) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, 0 < η → η ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
      (readout η) (uniformPermMeasure K)) =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 4 :=
  variance_matched_readout_isBigO (matchedClockExactKernel a Tc)
    (fun r => matchedClockExactKernel_isBigO ha hTc r.1 K) c₀ φ Q R readout hread hR

/-- Antitonicity of `r \mapsto W_{r,K}^{(s,\beta)}` on `Fin K` for `0 < \beta < 1`. -/
theorem adamW_kernel_antitone {s K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Antitone (fun r : Fin K => adamWKernel s β r.1 K) := by
  intro r₁ r₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (adamWKernel_strictAnti hβ0 hβ1 r₁.2 r₂.2 hlt).le

/-- **Fixed-clock AdamW positive contrast** (`appendix/A_proofs.tex:111-115`): For `0 < \beta < 1`
and `2 \le K`, `V_K = \sum_{r : \mathrm{Fin}\,K} (W_{r,K}^{(s,\beta)} - \bar W)^2 > 0`. -/
theorem adamW_kernelContrast_pos {s K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 2 ≤ K) :
    0 < kernelContrastFactor s β K := by
  by_contra hle
  push Not at hle
  have heq0 : kernelContrastFactor s β K = 0 :=
    le_antisymm hle (kernelContrastFactor_nonneg s β K)
  rw [kernelContrastFactor_def] at heq0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp heq0
  let r₀ : Fin K := ⟨0, by omega⟩
  let r₁ : Fin K := ⟨1, by omega⟩
  have h0 : adamWKernel s β r₀.1 K =
      finitePopMean K (fun i => adamWKernel s β i.1 K) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hall r₀ (Finset.mem_univ r₀)))
  have h1 : adamWKernel s β r₁.1 K =
      finitePopMean K (fun i => adamWKernel s β i.1 K) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hall r₁ (Finset.mem_univ r₁)))
  have hlt : adamWKernel s β r₁.1 K < adamWKernel s β r₀.1 K :=
    adamWKernel_succ_lt hβ0 hβ1 (by omega : 0 + 1 < K)
  linarith

/-- **Asymptotic order-variance floor** (`thm:variance-floor`, `app:floor-scope`):
For `2 \le K`, `0 < \beta < 1`, non-degenerate potentials (`\sigma_\phi^2 > 0`), and any relative
tolerance `\gamma > 0`, the permutation variance obeys
`\mathrm{Var}_\sigma[\mathrm{readout}(\eta, \sigma)] \ge (1 - \gamma) \eta^2 \mathcal{A}_K`
for all sufficiently small `\eta` around `0`. -/
theorem orderFluctuation_variance_asymptotic_floor {K s : ℕ} (hK : 2 ≤ K) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (c₀ : ℝ) (φ : Fin K → ℝ)
    (hφ : 0 < finitePopVar K φ) (Q : Equiv.Perm (Fin K) → ℝ)
    (R : ℝ → Equiv.Perm (Fin K) → ℝ) (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, |η| ≤ η₀ → ∀ σ, |R η σ| ≤ C_R)
    {γ : ℝ} (hγ : 0 < γ) :
    let A_K : ℝ := (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K
    ∀ᶠ η in nhds (0 : ℝ),
      (1 - γ) * (η ^ 2 * A_K) ≤
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η)
          (uniformPermMeasure K) := by
  intro A_K
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hfrac_pos : 0 < (K : ℝ) / ((K : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hV_pos : 0 < kernelContrastFactor s β K := adamW_kernelContrast_pos hβ0 hβ1 hK
  have hA_pos : 0 < A_K := mul_pos (mul_pos hfrac_pos hφ) hV_pos
  let L : Equiv.Perm (Fin K) → ℝ :=
    fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
  let B : ℝ := 2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) ⊤ L Q (uniformPermMeasure K)
  have hexp := orderFluctuation_variance_expansion hK β c₀ φ Q R readout hread hR
  rcases Asymptotics.isBigO_iff.mp hexp with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  let M : ℝ := |B| + C' + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg B]
  let δ : ℝ := min 1 (γ * A_K / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hγ hA_pos) hM_pos)
  have hnhds : Set.Icc (-δ) δ ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hδ_pos
  filter_upwards [hC, hnhds] with η hη ⟨hη_lo, hη_hi⟩
  have habs_le : |η| ≤ δ := abs_le.mpr ⟨hη_lo, hη_hi⟩
  have hη_le1 : |η| ≤ 1 := le_trans habs_le (min_le_left _ _)
  have hη_leM : M * |η| ≤ γ * A_K := by
    have hle : |η| ≤ γ * A_K / M := le_trans habs_le (min_le_right _ _)
    have hmul := (le_div_iff₀ hM_pos).mp hle
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ η ^ 4)] at hη
  have hη4_le : η ^ 4 ≤ |η| * η ^ 2 := by
    have h1 : |η| ^ 2 ≤ |η| := by nlinarith [abs_nonneg η]
    have h2 : η ^ 4 = |η| ^ 2 * η ^ 2 := by rw [sq_abs]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg η)
  have hη3_abs : |η ^ 3 * B| = |B| * |η| * η ^ 2 := by
    rw [abs_mul, abs_pow, show |η| ^ 3 = |η| * |η| ^ 2 by ring, sq_abs]; ring
  have hpert :
      |@ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η) (uniformPermMeasure K) -
          η ^ 2 * A_K| ≤ γ * (η ^ 2 * A_K) := by
    have hsplit :
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η) (uniformPermMeasure K) -
          η ^ 2 * A_K =
        (@ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η) (uniformPermMeasure K) -
          (η ^ 2 * A_K + 2 * η ^ 3 *
            @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) ⊤ L Q (uniformPermMeasure K))) +
          η ^ 3 * B := by dsimp [B]; ring
    rw [hsplit]
    calc |(@ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η) (uniformPermMeasure K) -
              (η ^ 2 * A_K + 2 * η ^ 3 *
                @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) ⊤ L Q (uniformPermMeasure K))) +
              η ^ 3 * B|
        ≤ |@ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (readout η) (uniformPermMeasure K) -
              (η ^ 2 * A_K + 2 * η ^ 3 *
                @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) ⊤ L Q (uniformPermMeasure K))| +
            |η ^ 3 * B| := abs_add_le _ _
      _ ≤ C * η ^ 4 + |B| * |η| * η ^ 2 := by rw [hη3_abs]; exact add_le_add hη le_rfl
      _ ≤ C' * (|η| * η ^ 2) + |B| * |η| * η ^ 2 := by
          have hC1 : C * η ^ 4 ≤ C' * η ^ 4 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have hC2 : C' * η ^ 4 ≤ C' * (|η| * η ^ 2) :=
            mul_le_mul_of_nonneg_left hη4_le hC'_nn
          linarith
      _ ≤ (M * |η|) * η ^ 2 := by
          have hle_M : (|B| + C') * |η| ≤ M * |η| := by
            dsimp [M]; nlinarith [abs_nonneg η]
          have := mul_le_mul_of_nonneg_right hle_M (sq_nonneg η)
          linarith
      _ ≤ (γ * A_K) * η ^ 2 := mul_le_mul_of_nonneg_right hη_leM (sq_nonneg η)
      _ = γ * (η ^ 2 * A_K) := by ring
  exact orderFluctuation_variance_perturbative_lower_bound β φ readout hpert

end OptimizerClassContrasts

section TwoDomainRearrangementAndBudget

/-- Order-reversing permutation `r \mapsto \mathrm{Fin.rev}\,r` on `Fin K`. -/
def revPerm (K : ℕ) : Equiv.Perm (Fin K) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp]
theorem revPerm_apply {K : ℕ} (r : Fin K) : revPerm K r = Fin.rev r := by rfl

/-- **Rearrangement upper bound** (`appendix/A_proofs.tex:122-123`, `app:potential-sorting`):
For antitone weights `a : \mathrm{Fin}\,K \to \mathbb{R}` and antitone potentials
`\phi : \mathrm{Fin}\,K \to \mathbb{R}`, pairing largest weights with largest potentials
(`r \mapsto \phi(r)`) maximizes `\sum_r a_r \phi_{\sigma(r)}` over all permutations `\sigma`. -/
theorem antitone_sum_mul_perm_le :
    ∀ {K : ℕ} {a φ : Fin K → ℝ}, Antitone a → Antitone φ →
      ∀ σ : Equiv.Perm (Fin K), ∑ r : Fin K, a r * φ (σ r) ≤ ∑ r : Fin K, a r * φ r
  | 0, _, _, _, _, _ => by simp
  | K + 1, a, φ, ha, hφ, σ => by
    let i₀ : Fin (K + 1) := σ.symm 0
    let σ₁ : Equiv.Perm (Fin (K + 1)) := σ * Equiv.swap 0 i₀
    have hσ₁0 : σ₁ 0 = 0 := by simp [σ₁, i₀]
    have hswap_step : ∑ r : Fin (K + 1), a r * φ (σ r) ≤ ∑ r : Fin (K + 1), a r * φ (σ₁ r) := by
      by_cases hi₀ : i₀ = 0
      · rw [show σ₁ = σ by ext x; simp [σ₁, hi₀]]
      · have hsplit2 : ∀ g : Fin (K + 1) → ℝ,
            ∑ r : Fin (K + 1), g r =
              g 0 + g i₀ + ∑ r ∈ (Finset.univ.erase 0).erase i₀, g r := fun g => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1))),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩)]
          ring
        have hrest : ∑ r ∈ (Finset.univ.erase 0).erase i₀, a r * φ (σ₁ r) =
            ∑ r ∈ (Finset.univ.erase 0).erase i₀, a r * φ (σ r) :=
          Finset.sum_congr rfl fun r hr => by
            have hr1 := Finset.mem_erase.mp hr
            simp [σ₁, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hr1.2).1 hr1.1]
        have hprod : 0 ≤ (a 0 - a i₀) * (φ 0 - φ (σ 0)) :=
          mul_nonneg (sub_nonneg.mpr (ha (Fin.zero_le i₀)))
            (sub_nonneg.mpr (hφ (Fin.zero_le (σ 0))))
        rw [hsplit2 (fun r => a r * φ (σ r)), hsplit2 (fun r => a r * φ (σ₁ r)), hrest, hσ₁0,
          show σ₁ i₀ = σ 0 by simp [σ₁], show σ i₀ = 0 by simp [i₀]]
        linarith
    have hsucc_inj : ∀ j : Fin K, (σ₁ j.succ).1 ≠ 0 := fun j h0 =>
      Fin.succ_ne_zero j (σ₁.injective ((Fin.ext h0).trans hσ₁0.symm))
    let f' : Fin K → Fin K := fun j =>
      ⟨(σ₁ j.succ).1 - 1, by have := (σ₁ j.succ).2; have := hsucc_inj j; omega⟩
    have hf'_succ : ∀ j : Fin K, (f' j).succ = σ₁ j.succ := fun j => by
      ext; simp only [f', Fin.val_succ]; have := hsucc_inj j; omega
    have hf'_inj : Function.Injective f' := fun j₁ j₂ h =>
      Fin.succ_injective _ (σ₁.injective (by rw [← hf'_succ j₁, ← hf'_succ j₂, h]))
    let σ' : Equiv.Perm (Fin K) :=
      Equiv.ofBijective f' ((Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'_inj, rfl⟩)
    have hIH := antitone_sum_mul_perm_le
      (fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h))
      (fun _ _ h => hφ (Fin.succ_le_succ_iff.mpr h)) σ'
    have hsplit1 : ∑ r : Fin (K + 1), a r * φ (σ₁ r) =
        a 0 * φ 0 + ∑ j : Fin K, a j.succ * φ ((σ' j).succ) := by
      rw [Fin.sum_univ_succ, hσ₁0]
      exact congrArg (a 0 * φ 0 + ·) (Finset.sum_congr rfl fun j _ => by
        rw [show σ' j = f' j from rfl, hf'_succ])
    have hsplit2 : ∑ r : Fin (K + 1), a r * φ r =
        a 0 * φ 0 + ∑ j : Fin K, a j.succ * φ j.succ := Fin.sum_univ_succ _
    linarith

/-- **Rearrangement lower bound** (`appendix/A_proofs.tex:122-123`, `app:potential-sorting`):
For antitone weights `a` and antitone potentials `\phi`, reversing `\phi`
(`r \mapsto \phi(\mathrm{rev}\,r)`) minimizes `\sum_r a_r \phi_{\sigma(r)}` over all permutations
`\sigma`. -/
theorem antitone_rev_sum_mul_le_perm {K : ℕ} {a φ : Fin K → ℝ} (ha : Antitone a) (hφ : Antitone φ)
    (σ : Equiv.Perm (Fin K)) :
    ∑ r : Fin K, a r * φ (Fin.rev r) ≤ ∑ r : Fin K, a r * φ (σ r) := by
  let φ' : Fin K → ℝ := fun r => -φ (Fin.rev r)
  have hφ' : Antitone φ' := fun r₁ r₂ hle => neg_le_neg (hφ (Fin.rev_le_rev.mpr hle))
  have hup := antitone_sum_mul_perm_le ha hφ' (revPerm K * σ)
  have hlhs : ∑ r : Fin K, a r * φ' ((revPerm K * σ) r) = -∑ r : Fin K, a r * φ (σ r) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by simp [φ']
  have hrhs : ∑ r : Fin K, a r * φ' r = -∑ r : Fin K, a r * φ (Fin.rev r) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by dsimp [φ']; ring
  rw [hlhs, hrhs] at hup
  linarith

/-- Balanced two-domain potential vector taking value `\phi_A` on the first `h` positions and
`\phi_B` on the last `h` positions (`K = 2h`, `appendix/A_proofs.tex:120-124`). -/
def twoDomainPot (φA φB : ℝ) (h : ℕ) (r : Fin (2 * h)) : ℝ :=
  if r.1 < h then φA else φB

theorem twoDomainPot_def (φA φB : ℝ) (h : ℕ) (r : Fin (2 * h)) :
    twoDomainPot φA φB h r = if r.1 < h then φA else φB := by
  rfl

/-- When `\phi_B \le \phi_A`, `twoDomainPot \phi_A \phi_B h` is antitone. -/
theorem twoDomainPot_antitone {φA φB : ℝ} (hφ : φB ≤ φA) (h : ℕ) :
    Antitone (twoDomainPot φA φB h) := by
  intro r₁ r₂ hle
  unfold twoDomainPot
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have : r₁.1 ≤ r₂.1 := hle; omega
  · exact hφ
  · exact le_rfl

private lemma split_two_half_sum (h : ℕ) (f : Fin (2 * h) → ℝ) :
    ∑ r : Fin (2 * h), f r =
      (∑ r ∈ Finset.range h, if hr : r < 2 * h then f ⟨r, hr⟩ else 0) +
        (∑ r ∈ Finset.Ico h (2 * h), if hr : r < 2 * h then f ⟨r, hr⟩ else 0) := by
  have hIco : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
    ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) :=
    Finset.disjoint_left.mpr fun r hr1 hr2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
  have huniv : ∑ r : Fin (2 * h), f r =
      ∑ r ∈ Finset.range (2 * h), if hr : r < 2 * h then f ⟨r, hr⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by simp
  rw [huniv, hIco, Finset.sum_union hdisj]

/-- Evaluation of `permLinearStat` on the `A^h B^h` ordering (`\sigma = 1`). -/
theorem twoDomain_permLinearStat_one {h : ℕ} (a : Fin (2 * h) → ℝ) (φA φB : ℝ) :
    permLinearStat (2 * h) a (twoDomainPot φA φB h) 1 =
      (∑ r ∈ Finset.range h, if hr : r < 2 * h then a ⟨r, hr⟩ else 0) * φA +
        (∑ r ∈ Finset.Ico h (2 * h), if hr : r < 2 * h then a ⟨r, hr⟩ else 0) * φB := by
  rw [permLinearStat_def]
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [split_two_half_sum]
  congr 1 <;> rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun r hr => ?_
  · have hlt := Finset.mem_range.mp hr
    simp only [show r < 2 * h by omega, ↓reduceDIte, twoDomainPot, hlt, ↓reduceIte]
  · rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
    simp only [h2, ↓reduceDIte, twoDomainPot, not_lt.mpr h1, ↓reduceIte]

/-- Evaluation of `permLinearStat` on the `B^h A^h` ordering (`\sigma = \mathrm{revPerm}`). -/
theorem twoDomain_permLinearStat_rev {h : ℕ} (a : Fin (2 * h) → ℝ) (φA φB : ℝ) :
    permLinearStat (2 * h) a (twoDomainPot φA φB h) (revPerm (2 * h)) =
      (∑ r ∈ Finset.range h, if hr : r < 2 * h then a ⟨r, hr⟩ else 0) * φB +
        (∑ r ∈ Finset.Ico h (2 * h), if hr : r < 2 * h then a ⟨r, hr⟩ else 0) * φA := by
  rw [permLinearStat_def]
  rw [split_two_half_sum]
  congr 1 <;> rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun r hr => ?_
  · have hlt := Finset.mem_range.mp hr
    simp only [show r < 2 * h by omega, ↓reduceDIte, revPerm_apply, twoDomainPot, Fin.val_rev,
      show ¬ (2 * h - (r + 1) < h) by omega, ↓reduceIte]
  · rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
    simp only [h2, ↓reduceDIte, revPerm_apply, twoDomainPot, Fin.val_rev,
      show 2 * h - (r + 1) < h by omega, ↓reduceIte]

/-- **Two-domain rearrangement extremes** (`appendix/A_proofs.tex:121-125`):
For `0 < \beta < 1` and `\phi_B \le \phi_A`, every permutation `\sigma \in S_{2h}` satisfies
`stat(B^h A^h) \le stat(\sigma) \le stat(A^h B^h)`. -/
theorem twoDomain_orbit_extremes {s h : ℕ} {β φA φB : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hφ : φB ≤ φA) (σ : Equiv.Perm (Fin (2 * h))) :
    permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) (revPerm (2 * h)) ≤
        permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) σ ∧
      permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) σ ≤
        permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) 1 := by
  have ha : Antitone (fun r : Fin (2 * h) => adamWKernel s β r.1 (2 * h)) :=
    adamW_kernel_antitone hβ0 hβ1
  have hpot : Antitone (twoDomainPot φA φB h) := twoDomainPot_antitone hφ h
  refine ⟨?_, ?_⟩
  · simpa [permLinearStat_def, revPerm_apply] using antitone_rev_sum_mul_le_perm ha hpot σ
  · simpa [permLinearStat_def] using antitone_sum_mul_perm_le ha hpot σ

/-- Scaled first-order orbit extremes (`\eta \ge 0`): under `0 < \beta < 1` and
`\phi_B \le \phi_A`, `revPerm (2 * h)` and `1` achieve the minimum and maximum of
`\eta \sum_r W_{r, 2h}^{(s,\beta)} \phi_{\sigma(r)}` across all `\sigma \in S_{2h}`. -/
theorem twoDomain_scaled_orbit_extremes {s h : ℕ} {β η φA φB : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 ≤ η) (hφ : φB ≤ φA)
    (σ : Equiv.Perm (Fin (2 * h))) :
    η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) (revPerm (2 * h)) ≤
        η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) σ ∧
      η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) σ ≤
        η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) 1 := by
  rcases twoDomain_orbit_extremes (s := s) hβ0 hβ1 hφ σ with ⟨hlo, hhi⟩
  exact ⟨mul_le_mul_of_nonneg_left hlo hη, mul_le_mul_of_nonneg_left hhi hη⟩

/-- **Two-domain exact orbit range** (`appendix/A_proofs.tex:123-125`): For `\phi_B \le \phi_A`,
the exact difference between the maximum (`A^h B^h`) and minimum (`B^h A^h`) first-order orbit
statistics is `\eta |\phi_A - \phi_B| S_{2h, s, \beta}`. -/
theorem twoDomain_orbit_range {s h : ℕ} {β η φA φB : ℝ} (hφ : φB ≤ φA) :
    η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) 1 -
        η * permLinearStat (2 * h) (fun r => adamWKernel s β r.1 (2 * h))
          (twoDomainPot φA φB h) (revPerm (2 * h)) =
      η * |φA - φB| * balancedKernelSum s β h := by
  rw [twoDomain_permLinearStat_one, twoDomain_permLinearStat_rev,
    abs_of_nonneg (sub_nonneg.mpr hφ)]
  have h1 : (∑ r ∈ Finset.range h,
        if hr : r < 2 * h then adamWKernel s β r (2 * h) else 0) =
      ∑ r ∈ Finset.range h, adamWKernel s β r (2 * h) :=
    Finset.sum_congr rfl fun r hr => by
      simp [show r < 2 * h by have := Finset.mem_range.mp hr; omega]
  have h2 : (∑ r ∈ Finset.Ico h (2 * h),
        if hr : r < 2 * h then adamWKernel s β r (2 * h) else 0) =
      ∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h) :=
    Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_Ico.mp hr).2]
  rw [h1, h2, balancedKernelSum_def]; ring

/-- Finite-population mean of `twoDomainPot \phi_A \phi_B h` is `(\phi_A + \phi_B) / 2`
for `1 \le h`. -/
theorem finitePopMean_twoDomainPot {h : ℕ} (hh : 1 ≤ h) (φA φB : ℝ) :
    finitePopMean (2 * h) (twoDomainPot φA φB h) = (φA + φB) / 2 := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finitePopMean_def, split_two_half_sum]
  have hA : (∑ r ∈ Finset.range h,
      if hr : r < 2 * h then twoDomainPot φA φB h ⟨r, hr⟩ else 0) = (h : ℝ) * φA := by
    trans ∑ _r ∈ Finset.range h, φA
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hlt := Finset.mem_range.mp hr
      simp [show r < 2 * h by omega, twoDomainPot, hlt]
    · simp
  have hB : (∑ r ∈ Finset.Ico h (2 * h),
      if hr : r < 2 * h then twoDomainPot φA φB h ⟨r, hr⟩ else 0) = (h : ℝ) * φB := by
    trans ∑ _r ∈ Finset.Ico h (2 * h), φB
    · refine Finset.sum_congr rfl fun r hr => ?_
      rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
      simp [h2, twoDomainPot, not_lt.mpr h1]
    · simp [Nat.two_mul]
  rw [hA, hB, Nat.cast_mul, Nat.cast_ofNat]; field_simp

/-- Finite-population variance of `twoDomainPot \phi_A \phi_B h` is `(\phi_A - \phi_B)^2 / 4`
for `1 \le h`. -/
theorem finitePopVar_twoDomainPot {h : ℕ} (hh : 1 ≤ h) (φA φB : ℝ) :
    finitePopVar (2 * h) (twoDomainPot φA φB h) = (φA - φB) ^ 2 / 4 := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finitePopVar_def, finitePopMean_twoDomainPot hh]
  have hterm : ∀ r : Fin (2 * h),
      (twoDomainPot φA φB h r - (φA + φB) / 2) ^ 2 = (φA - φB) ^ 2 / 4 := fun r => by
    unfold twoDomainPot; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Dimensionless two-domain standard-deviation-to-range ratio
`\mathrm{SD}/\mathrm{range} = \frac{\sqrt{K \, V_K / (4(K - 1))}}{S_{K,s,\beta}}`
(`appendix/A_proofs.tex:127`). -/
noncomputable def twoDomainSDRange (s : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt ((K : ℝ) * kernelContrastFactor s β K / (4 * ((K : ℝ) - 1))) /
    balancedKernelSum s β (K / 2)

theorem twoDomainSDRange_def (s : ℕ) (β : ℝ) (K : ℕ) :
    twoDomainSDRange s β K =
      Real.sqrt ((K : ℝ) * kernelContrastFactor s β K / (4 * ((K : ℝ) - 1))) /
        balancedKernelSum s β (K / 2) := by
  rfl

/-- Strict positivity of `twoDomainSDRange s \beta (2 * h)` for `1 \le h` and `0 < \beta < 1`. -/
theorem twoDomainSDRange_pos {s h : ℕ} {β : ℝ} (hh : 1 ≤ h) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < twoDomainSDRange s β (2 * h) := by
  have hK : 2 ≤ 2 * h := by omega
  have hV_pos : 0 < kernelContrastFactor s β (2 * h) := adamW_kernelContrast_pos hβ0 hβ1 hK
  have hS_pos : 0 < balancedKernelSum s β h := balancedKernelSum_pos hβ0 hβ1 hh
  have hK_real : (2 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast hK
  have hnum_pos : 0 < ((2 * h : ℕ) : ℝ) * kernelContrastFactor s β (2 * h) /
      (4 * (((2 * h : ℕ) : ℝ) - 1)) :=
    div_pos (mul_pos (by linarith) hV_pos) (by linarith)
  unfold twoDomainSDRange
  rw [Nat.mul_div_right h two_pos]
  exact div_pos (Real.sqrt_pos.mpr hnum_pos) hS_pos

/-- Equivalence with the `\sigma_W^2 = V_K / K` form
`\sqrt{K^2 \sigma_W^2 / (4(K - 1))} / S_{K,s,\beta}` (`appendix/A_proofs.tex:128-129`). -/
theorem twoDomainSDRange_eq_sigmaW (s : ℕ) (β : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    Real.sqrt ((K : ℝ) ^ 2 * (kernelContrastFactor s β K / (K : ℝ)) / (4 * ((K : ℝ) - 1))) /
        balancedKernelSum s β (K / 2) =
      twoDomainSDRange s β K := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold twoDomainSDRange; congr 2; field_simp

/-- **Closed-form two-domain `SD/range` identity** (`appendix/A_proofs.tex:126-130`):
For a balanced two-domain multiset `A^h B^h` (`K = 2h \ge 2`) with `0 < \beta < 1`, `\eta > 0`,
and `\phi_B < \phi_A`, the ratio of first-order orbit standard deviation to strictly positive orbit
range equals `twoDomainSDRange s \beta (2h)`. -/
theorem twoDomain_sd_div_range_eq {s h : ℕ} {β η φA φB : ℝ} (hh : 1 ≤ h)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hφ : φB < φA) :
    Real.sqrt (η ^ 2 * ((2 * h : ℝ) / ((2 * h : ℝ) - 1) *
        finitePopVar (2 * h) (twoDomainPot φA φB h) * kernelContrastFactor s β (2 * h))) /
        (η * |φA - φB| * balancedKernelSum s β h) =
      twoDomainSDRange s β (2 * h) := by
  have hS_pos : 0 < balancedKernelSum s β h := balancedKernelSum_pos hβ0 hβ1 hh
  have hgap_pos : 0 < φA - φB := sub_pos.mpr hφ
  have hscale_pos : 0 < η * (φA - φB) := mul_pos hη hgap_pos
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (2 * (h : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  rw [finitePopVar_twoDomainPot hh, abs_of_pos hgap_pos]
  have hrad : η ^ 2 * ((2 * (h : ℝ)) / (2 * (h : ℝ) - 1) * ((φA - φB) ^ 2 / 4) *
      kernelContrastFactor s β (2 * h)) =
      (η * (φA - φB)) ^ 2 * (((2 * h : ℕ) : ℝ) * kernelContrastFactor s β (2 * h) /
        (4 * (((2 * h : ℕ) : ℝ) - 1))) := by
    push_cast; field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale_pos.le]
  unfold twoDomainSDRange
  rw [Nat.mul_div_right h two_pos]
  have hS_ne : balancedKernelSum s β h ≠ 0 := hS_pos.ne'
  field_simp [hscale_pos.ne', hS_ne]

/-- Per-side shuffle-seed budget threshold
`n^* = \frac{2 \sigma_{\mathrm{ord}}^2 (z_{\alpha} + z_{\beta})^2}{\Delta^2}` (`eq:seed-count`). -/
noncomputable def shuffleSeedBudget (σ_ord z_α z_β Δ : ℝ) : ℝ :=
  2 * σ_ord ^ 2 * (z_α + z_β) ^ 2 / Δ ^ 2

theorem shuffleSeedBudget_def (σ_ord z_α z_β Δ : ℝ) :
    shuffleSeedBudget σ_ord z_α z_β Δ = 2 * σ_ord ^ 2 * (z_α + z_β) ^ 2 / Δ ^ 2 := by
  rfl

/-- Nonnegativity of `shuffleSeedBudget`. -/
theorem shuffleSeedBudget_nonneg (σ_ord z_α z_β Δ : ℝ) :
    0 ≤ shuffleSeedBudget σ_ord z_α z_β Δ := by
  unfold shuffleSeedBudget; positivity

/-- **Shuffle-seed budget inequality** (`eq:seed-count`, `sections/03_first_order.tex:65`):
If `n > 0` per-side shuffle seeds satisfy
`(z_\alpha + z_\beta)^2 (2 \sigma_{\mathrm{ord}}^2 / n) \le \Delta^2` for true gap
`\Delta \ne 0`, then `n \ge 2 \sigma_{\mathrm{ord}}^2 (z_\alpha + z_\beta)^2 / \Delta^2`. -/
theorem shuffleSeedBudget_le_of_power_bound {n : ℕ} {σ_ord z_α z_β Δ : ℝ} (hn : 0 < n)
    (hΔ : Δ ≠ 0) (hpow : (z_α + z_β) ^ 2 * (2 * σ_ord ^ 2 / (n : ℝ)) ≤ Δ ^ 2) :
    shuffleSeedBudget σ_ord z_α z_β Δ ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  unfold shuffleSeedBudget
  rw [div_le_iff₀ hΔ2_pos]
  have h1 := (mul_le_mul_iff_of_pos_right hn_pos).mpr hpow
  have hsimp : (z_α + z_β) ^ 2 * (2 * σ_ord ^ 2 / (n : ℝ)) * (n : ℝ) =
      (z_α + z_β) ^ 2 * (2 * σ_ord ^ 2) := by field_simp
  linarith

/-- Equivalence between `shuffleSeedBudget \le n` and the two-sample power/level variance
bound. -/
theorem shuffleSeedBudget_iff_of_pos {n : ℕ} {σ_ord z_α z_β Δ : ℝ} (hn : 0 < n) (hΔ : Δ ≠ 0) :
    shuffleSeedBudget σ_ord z_α z_β Δ ≤ (n : ℝ) ↔
      (z_α + z_β) ^ 2 * (2 * σ_ord ^ 2 / (n : ℝ)) ≤ Δ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  unfold shuffleSeedBudget
  constructor
  · intro h
    have hmul : 2 * σ_ord ^ 2 * (z_α + z_β) ^ 2 ≤ (n : ℝ) * Δ ^ 2 := (div_le_iff₀ hΔ2_pos).mp h
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]; linarith
  · exact shuffleSeedBudget_le_of_power_bound hn hΔ

end TwoDomainRearrangementAndBudget

end Papers.arxiv_2606_29554

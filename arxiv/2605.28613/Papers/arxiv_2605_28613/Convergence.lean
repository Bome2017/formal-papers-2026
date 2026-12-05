module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.SpectralTools
public import Papers.arxiv_2605_28613.ScalarPlateau
public import Papers.arxiv_2605_28613.GeneralRatesConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbed Spectral Convergence, Iteration Complexity, and Eigenvalue Recovery
  (`arXiv:2605.28613`, Section 4)

Formalizes Section 4.2–4.3 and Appendix A.1–A.2 of Wang and Chou (2026):
- `lemma_convergence_scalar` and `lemma_convergence` (`main.tex` Lemma 4.2): scalar convergence and
  invariant intervals for `N = 1` and `N ≥ 2` under additive symmetric perturbation `E`.
- `thm_iter_complexity` (`main.tex` Theorem 4.3): perturbed iteration complexity upper and lower
  bounds in terms of `β = |λ̃_+^{1/N} - λ_+^{1/N}|`.
- `thm_dp_pos_eigen_recov` (`main.tex` Theorem 4.4): asymptotic recovery of the positive-part
  spectrum and unconditional non-asymptotic diagonal eigenvalue recovery bound `(30)` under
  `tNId N λ̃_i ε̃ α η ≤ k` for all `N ≥ 2`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 1. Perturbed Scalar Convergence & Invariant Intervals (`lemma:convergence`) -/

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma rpow_one_div_diff_le {N : ℕ} (hN : 2 ≤ N) {x y : ℝ}
    (hmin_pos : 0 < min (max x 0) (max y 0)) :
    |(max x 0) ^ ((1 : ℝ) / (N : ℝ)) - (max y 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
      (1 / (N : ℝ)) * (min (max x 0) (max y 0)) ^ ((1 : ℝ) / (N : ℝ) - 1) * |x - y| := by
  let u := max x 0
  let v := max y 0
  let a := min u v
  let b := max u v
  have ha_pos : 0 < a := hmin_pos
  have hab : a ≤ b := min_le_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hexp_nonpos : (1 : ℝ) / (N : ℝ) - 1 ≤ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [sub_nonpos, div_le_one hN_pos]; linarith
  have hu_nn : 0 ≤ u := le_max_right x 0
  have hv_nn : 0 ≤ v := le_max_right y 0
  have hab_rpow :
      |u ^ ((1 : ℝ) / (N : ℝ)) - v ^ ((1 : ℝ) / (N : ℝ))| =
        b ^ ((1 : ℝ) / (N : ℝ)) - a ^ ((1 : ℝ) / (N : ℝ)) := by
    dsimp only [a, b]
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (Real.rpow_le_rpow hu_nn huv (by positivity))
    · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg]
      exact sub_nonneg.mpr (Real.rpow_le_rpow hv_nn hvu (by positivity))
  have hab_diff : b - a = |u - v| := by
    dsimp only [a, b]
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
  have hslope : b ^ ((1 : ℝ) / (N : ℝ)) - a ^ ((1 : ℝ) / (N : ℝ)) ≤
      (1 / (N : ℝ)) * a ^ ((1 : ℝ) / (N : ℝ) - 1) * (b - a) := by
    rcases eq_or_lt_of_le hab with heq | hlt
    · simp [heq]
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ((1 : ℝ) / (N : ℝ))) (Set.Icc a b) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t ((1 : ℝ) / (N : ℝ))
          (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun s : ℝ ↦ s ^ ((1 : ℝ) / (N : ℝ)))
            ((1 / (N : ℝ)) * t ^ ((1 : ℝ) / (N : ℝ) - 1)) t := fun t ht ↦ by
        simpa using Real.hasDerivAt_rpow_const (p := (1 : ℝ) / (N : ℝ))
          (Or.inl (lt_trans ha_pos ht.1).ne')
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (fun t : ℝ ↦ t ^ ((1 : ℝ) / (N : ℝ)))
        (fun t ↦ (1 / (N : ℝ)) * t ^ ((1 : ℝ) / (N : ℝ) - 1)) hlt hcont hderiv
      have hξ_eq' : b ^ ((1 : ℝ) / (N : ℝ)) - a ^ ((1 : ℝ) / (N : ℝ)) =
          ((1 / (N : ℝ)) * ξ ^ ((1 : ℝ) / (N : ℝ) - 1)) * (b - a) :=
        (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
      rw [hξ_eq']
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha_pos hξ.1.le hexp_nonpos) (by positivity)
  rw [hab_rpow]
  calc
    b ^ ((1 : ℝ) / (N : ℝ)) - a ^ ((1 : ℝ) / (N : ℝ))
        ≤ (1 / (N : ℝ)) * a ^ ((1 : ℝ) / (N : ℝ) - 1) * (b - a) := hslope
    _ = (1 / (N : ℝ)) * a ^ ((1 : ℝ) / (N : ℝ) - 1) * |u - v| := by rw [hab_diff]
    _ ≤ (1 / (N : ℝ)) * a ^ ((1 : ℝ) / (N : ℝ) - 1) * |x - y| :=
      mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) (by positivity)

/-- Scalar version of **Lemma 4.2** (`main.tex`, `lemma:convergence`):
1. For `N = 1` and `η ∈ (0, 1)`, `|d(k) - λ| ≤ (1 - η)^k * |α - λ̃| + E_norm` for all `k`.
2. For `N ≥ 2` under `regimeStepCond` (matching `main.tex` eq. (27)–(28) for `λ̃ > 0` and
   `λ̃ = 0`, and extending `(3N - 2)` to all `λ̃ < 0`), any limit `L` of `d(k)` satisfies
   `|L - λ_+^{1/N}| ≤ (1 / N) * min(λ̃_+, λ_+)^{1/N - 1} * E_norm` whenever `min(λ̃_+, λ_+) > 0`;
   moreover, `d(k) ∈ [α, (λ + E_norm)^{1/N}]` if `λ̃ ≥ α^N + E_norm`, and
   `d(k) ∈ [(max(λ_+ - E_norm, 0))^{1/N}, α]` if `λ̃ < α^N`. -/
theorem lemma_convergence_scalar {α η lam lamtilde errBound : ℝ} (hα : 0 < α)
    (hweyl : |lamtilde - lam| ≤ errBound) :
    (0 < η → η < 1 → ∀ k : ℕ,
      |scalarRec 1 α η lamtilde k - lam| ≤ (1 - η) ^ k * |α - lamtilde| + errBound) ∧
    (∀ {N : ℕ}, 2 ≤ N → regimeStepCond N α η lamtilde →
      (0 < min (max lamtilde 0) (max lam 0) →
        ∀ L : ℝ, Tendsto (scalarRec N α η lamtilde) atTop (nhds L) →
          |L - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
            (1 / (N : ℝ)) * (min (max lamtilde 0) (max lam 0)) ^ ((1 : ℝ) / (N : ℝ) - 1) *
              errBound) ∧
      (α ^ N + errBound ≤ lamtilde →
        ∀ k : ℕ, scalarRec N α η lamtilde k ∈
          Set.Icc α ((lam + errBound) ^ ((1 : ℝ) / (N : ℝ)))) ∧
      (lamtilde < α ^ N →
        ∀ k : ℕ, scalarRec N α η lamtilde k ∈
          Set.Icc ((max (max lam 0 - errBound) 0) ^ ((1 : ℝ) / (N : ℝ))) α)) := by
  have herr_nn : 0 ≤ errBound := le_trans (abs_nonneg _) hweyl
  refine ⟨fun hη₀ hη₁ k ↦ ?_, fun {N} hN hη ↦ ?_⟩
  · have h1η : 0 ≤ 1 - η := by linarith
    calc
      |scalarRec 1 α η lamtilde k - lam|
          = |(1 - η) ^ k * (α - lamtilde) + (lamtilde - lam)| := by
            congr 1; linear_combination scalarRec_N1_eq α η lamtilde k
      _ ≤ |(1 - η) ^ k * (α - lamtilde)| + |lamtilde - lam| := abs_add_le _ _
      _ = (1 - η) ^ k * |α - lamtilde| + |lamtilde - lam| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg h1η k)]
      _ ≤ (1 - η) ^ k * |α - lamtilde| + errBound := add_le_add_right hweyl _
  · obtain ⟨hη₀, hη_reg⟩ := hη
    refine ⟨fun hmin_pos L hL ↦ ?_, fun hgt k ↦ ?_, fun hlt k ↦ ?_⟩
    · have hL_eq : L = (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) :=
        tendsto_nhds_unique hL (tendsto_scalarRec_of_regimeStepCond hN hα ⟨hη₀, hη_reg⟩)
      rw [hL_eq]
      exact le_trans (rpow_one_div_diff_le hN hmin_pos)
        (mul_le_mul_of_nonneg_left hweyl (by positivity))
    · have hlamtilde_ge : α ^ N ≤ lamtilde := by linarith
      have hlamtilde_nn : 0 ≤ lamtilde := le_trans (pow_nonneg hα.le N) hlamtilde_ge
      have hlamtilde_pos : 0 < lamtilde := lt_of_lt_of_le (pow_pos hα N) hlamtilde_ge
      have hlamtilde_le : lamtilde ≤ lam + errBound := by linarith [(abs_le.mp hweyl).2]
      rcases eq_or_lt_of_le hlamtilde_ge with h_eq | h_lt
      · have hM_le : lamtilde ^ ((1 : ℝ) / (N : ℝ)) ≤ α := by
          rw [← h_eq, ← Real.rpow_natCast, ← Real.rpow_mul hα.le,
            mul_one_div_cancel (by positivity), Real.rpow_one]
        have hstep : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) := by
          rw [ite_eq_left hlamtilde_pos, max_eq_left hM_le] at hη_reg
          exact hη_reg
        have hinv := scalarRec_mem_Icc_of_nonneg_le hN hα hlamtilde_nn h_eq.symm.le hη₀ hstep k
        have hα_eq_rpow : α = lamtilde ^ ((1 : ℝ) / (N : ℝ)) := by
          rw [← h_eq, ← Real.rpow_natCast, ← Real.rpow_mul hα.le,
            mul_one_div_cancel (by positivity), Real.rpow_one]
        refine ⟨hα_eq_rpow.symm ▸ hinv.1, ?_⟩
        exact le_trans hinv.2.2
          (le_trans hα_eq_rpow.le (Real.rpow_le_rpow hlamtilde_nn hlamtilde_le (by positivity)))
      · have hαM : α ≤ lamtilde ^ ((1 : ℝ) / (N : ℝ)) := by
          by_contra hlt'; push Not at hlt'
          have : (lamtilde ^ ((1 : ℝ) / (N : ℝ))) ^ N < α ^ N :=
            pow_lt_pow_left₀ hlt' (Real.rpow_nonneg hlamtilde_nn _) (by omega)
          rw [rpow_one_div_pow_nat hlamtilde_nn (by omega)] at this; linarith
        have hstep : η < 1 / ((N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ))) := by
          rw [ite_eq_left hlamtilde_pos, max_eq_right hαM,
            rpow_one_div_pow_two_sub hlamtilde_nn hN] at hη_reg
          exact hη_reg
        have hinv := scalarRec_mem_Icc_of_gt hN hα h_lt hη₀ hstep k
        exact ⟨hinv.1,
          le_trans hinv.2.2 (Real.rpow_le_rpow hlamtilde_nn hlamtilde_le (by positivity))⟩
    · have hlower_le : max (max lam 0 - errBound) 0 ≤ max lamtilde 0 := by
        apply max_le _ (le_max_right _ _)
        have h1 : lam ≤ max lamtilde 0 + errBound := by
          linarith [(abs_le.mp hweyl).1, le_max_left lamtilde 0]
        have h2 : (0 : ℝ) ≤ max lamtilde 0 + errBound :=
          add_nonneg (le_max_right _ _) herr_nn
        have h3 : max lam 0 ≤ max lamtilde 0 + errBound := max_le h1 h2
        exact sub_le_iff_le_add.mpr h3
      have hlower_rpow :
          (max (max lam 0 - errBound) 0) ^ ((1 : ℝ) / (N : ℝ)) ≤
            (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) :=
        Real.rpow_le_rpow (le_max_right _ _) hlower_le (by positivity)
      rcases lt_trichotomy 0 lamtilde with hpos | rfl | hneg
      · have hMα : lamtilde ^ ((1 : ℝ) / (N : ℝ)) ≤ α := by
          by_contra hlt'; push Not at hlt'
          have : α ^ N < (lamtilde ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
            pow_lt_pow_left₀ hlt' hα.le (by omega)
          rw [rpow_one_div_pow_nat hpos.le (by omega)] at this; linarith
        have hstep : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) := by
          rw [ite_eq_left hpos, max_eq_left hMα] at hη_reg
          exact hη_reg
        have hinv := scalarRec_mem_Icc_of_nonneg_le hN hα hpos.le hlt.le hη₀ hstep k
        rw [max_eq_left hpos.le] at hlower_rpow
        exact ⟨le_trans hlower_rpow hinv.1, hinv.2.2⟩
      · have hstep : η < 1 / α ^ (2 * N - 2) := by
          rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl] at hη_reg
          exact hη_reg
        have hinv := scalarRec_mem_Ioc_of_zero hN hα hη₀ hstep k
        rw [max_self, Real.zero_rpow (by positivity)] at hlower_rpow
        exact ⟨le_trans hlower_rpow hinv.1.le, hinv.2.2⟩
      · have hstep :
            η < 1 / ((3 * (N : ℝ) - 2) *
              (max α (|lamtilde| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
          rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne] at hη_reg
          exact hη_reg
        have hinv := scalarRec_mem_Ioc_of_neg hN hα hneg hη₀ hstep k
        rw [max_eq_right hneg.le, Real.zero_rpow (by positivity)] at hlower_rpow
        exact ⟨le_trans hlower_rpow hinv.1.le, hinv.2.2⟩

/-- Matrix-eigenvalue form of **Lemma 4.2** (`main.tex`, `lemma:convergence`): applies
`lemma_convergence_scalar` to the `i`-th sorted eigenvalues of Hermitian `What` and `What + E` via
Weyl's eigenvalue perturbation bound. -/
theorem lemma_convergence {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (i : Fin n) {α η : ℝ} (hα : 0 < α) :
    (0 < η → η < 1 → ∀ k : ℕ,
      |scalarRec 1 α η (sortedEig hWtilde i) k - sortedEig hWhat i| ≤
        (1 - η) ^ k * |α - sortedEig hWtilde i| + Matrix.spectralNorm E) ∧
    (∀ {N : ℕ}, 2 ≤ N → regimeStepCond N α η (sortedEig hWtilde i) →
      (0 < min (max (sortedEig hWtilde i) 0) (max (sortedEig hWhat i) 0) →
        ∀ L : ℝ, Tendsto (scalarRec N α η (sortedEig hWtilde i)) atTop (nhds L) →
          |L - (max (sortedEig hWhat i) 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
            (1 / (N : ℝ)) *
              (min (max (sortedEig hWtilde i) 0) (max (sortedEig hWhat i) 0)) ^
                ((1 : ℝ) / (N : ℝ) - 1) *
              Matrix.spectralNorm E) ∧
      (α ^ N + Matrix.spectralNorm E ≤ sortedEig hWtilde i →
        ∀ k : ℕ, scalarRec N α η (sortedEig hWtilde i) k ∈
          Set.Icc α ((sortedEig hWhat i + Matrix.spectralNorm E) ^ ((1 : ℝ) / (N : ℝ)))) ∧
      (sortedEig hWtilde i < α ^ N →
        ∀ k : ℕ, scalarRec N α η (sortedEig hWtilde i) k ∈
          Set.Icc ((max (max (sortedEig hWhat i) 0 - Matrix.spectralNorm E) 0) ^
            ((1 : ℝ) / (N : ℝ))) α)) :=
  lemma_convergence_scalar hα (weyl_eigenvalue_bound hWhat hE hWtilde i)

/-! ### 2. Perturbed Iteration Complexity (`thm:iter-complexity`) -/

/-- **Theorem 4.3** (`main.tex`, `thm:iter-complexity`): for `N ≥ 2` and step size `η` satisfying
the stability condition (`eq:cond:stepsize`), let `β = |λ̃_+^{1/N} - λ_+^{1/N}|`, `ε' = ε̃ + β`,
`T̃ = min {k : |d(k) - λ̃_+^{1/N}| ≤ ε̃}`, and `T = min {k : |d(k) - λ_+^{1/N}| ≤ ε'}`.
1. Upper bound: `T ≤ T̃ ≤ ⌈T_N^{Id}(λ̃, ε̃, α, η)⌉_+` (when `N ≤ 3` or `λ̃ ≤ α^N`, and
   `≤ ⌈tNIdExact⌉_+` for all `N ≥ 2`).
2. Lower bound (`λ̃ > α^N`): `T ≥ min {k : |d(k) - λ̃_+^{1/N}| ≤ ε̃ + 2β}` and the explicit
   two-branch lower bound in terms of `T_N^+`, `c_N`, and `λ̃`. -/
theorem thm_iter_complexity {N : ℕ} (hN : 2 ≤ N) {lamtilde lam α η εtilde : ℝ}
    (hα : 0 < α) (hη : chouStepCond N α η lamtilde)
    (hεtilde₀ : 0 < εtilde) :
    let β := |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
    let Ttilde := minHitTime (scalarRec N α η lamtilde)
      ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) εtilde
    let T := minHitTime (scalarRec N α η lamtilde)
      ((max lam 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + β)
    T ≤ Ttilde ∧
    (Ttilde : ℝ) ≤ (⌈tNIdExact N lamtilde εtilde α η⌉₊ : ℝ) ∧
    ((N ≤ 3 ∨ lamtilde ≤ α ^ N) → (Ttilde : ℝ) ≤ (⌈tNId N lamtilde εtilde α η⌉₊ : ℝ)) ∧
    (α ^ N < lamtilde →
      minHitTime (scalarRec N α η lamtilde)
        ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + 2 * β) ≤ T) ∧
    (α ^ N < lamtilde →
      (if α ^ N < cConst N * lamtilde ∧
          εtilde + 2 * β ≤ lamtilde ^ ((1 : ℝ) / (N : ℝ)) -
            (cConst N * lamtilde) ^ ((1 : ℝ) / (N : ℝ)) then
        (1 / η) * tNPlus N lamtilde ((cConst N * lamtilde) ^ ((1 : ℝ) / (N : ℝ))) α +
          (Real.log (lamtilde ^ ((1 : ℝ) / (N : ℝ)) / (εtilde + 2 * β)) -
            |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))|) /
            |Real.log (1 - η * (N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ)))|
      else
        Real.log ((lamtilde ^ ((1 : ℝ) / (N : ℝ)) - α) / (εtilde + 2 * β)) /
          |Real.log (1 - η * (N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ)))|) ≤
        (T : ℝ)) := by
  intro β Ttilde T
  have hβ_nn : 0 ≤ β := abs_nonneg _
  have hconv : ∃ k : ℕ, |scalarRec N α η lamtilde k - (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
      εtilde := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_scalarRec hN hα hη) εtilde hεtilde₀
    exact ⟨K, (hK K le_rfl).le⟩
  have hT_le_Ttilde : T ≤ Ttilde := by
    refine le_csInf
      (show {k : ℕ | |scalarRec N α η lamtilde k - (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
        εtilde}.Nonempty from hconv) fun k hk ↦ ?_
    refine minHitTime_le_of_le ?_
    calc
      |scalarRec N α η lamtilde k - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
          ≤ |scalarRec N α η lamtilde k - (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))| +
              |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| :=
            abs_sub_le _ _ _
      _ ≤ εtilde + β := add_le_add_left hk _
  have hTtilde_exact : (Ttilde : ℝ) ≤ (⌈tNIdExact N lamtilde εtilde α η⌉₊ : ℝ) :=
    Nat.cast_le.mpr (minHitTime_le_of_le
      (scalarRec_close_of_ge_tNIdExact hN hα hεtilde₀ hη (Nat.le_ceil _)))
  refine ⟨hT_le_Ttilde, hTtilde_exact,
    fun hbranch ↦ minHitTime_le_tNId hN hα hεtilde₀ hη hbranch,
    fun hgt ↦ ?_, fun hgt ↦ ?_⟩
  · have hconvT : ∃ k : ℕ, |scalarRec N α η lamtilde k - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
        εtilde + β := by
      obtain ⟨k, hk⟩ := hconv
      refine ⟨k, ?_⟩
      calc
        |scalarRec N α η lamtilde k - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
            ≤ |scalarRec N α η lamtilde k - (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))| +
                |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| :=
              abs_sub_le _ _ _
        _ ≤ εtilde + β := add_le_add_left hk _
    have hpert := minHitTime_perturbed_ge
      (target₁ := (max lam 0) ^ ((1 : ℝ) / (N : ℝ)))
      (target₂ := (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)))
      (eps := εtilde) (β := β) (by rw [abs_sub_comm]) hconvT
    have heq : εtilde + β + β = εtilde + 2 * β := by ring
    simpa only [heq] using hpert
  · have hconvT : ∃ k : ℕ, |scalarRec N α η lamtilde k - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
        εtilde + β := by
      obtain ⟨k, hk⟩ := hconv
      refine ⟨k, ?_⟩
      calc
        |scalarRec N α η lamtilde k - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
            ≤ |scalarRec N α η lamtilde k - (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))| +
                |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))| :=
              abs_sub_le _ _ _
        _ ≤ εtilde + β := add_le_add_left hk _
    have hpert := minHitTime_perturbed_ge
      (target₁ := (max lam 0) ^ ((1 : ℝ) / (N : ℝ)))
      (target₂ := (max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)))
      (eps := εtilde) (β := β) (by rw [abs_sub_comm]) hconvT
    have heq : εtilde + β + β = εtilde + 2 * β := by ring
    have hpert' :
        minHitTime (scalarRec N α η lamtilde)
          ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + 2 * β) ≤ T := by
      simpa only [heq] using hpert
    have hlb := tNPlus_lower_bound hN hα hgt
      (by linarith only [hεtilde₀, hβ_nn] : 0 < εtilde + 2 * β) hη
    have hlamtilde_nn : 0 ≤ lamtilde := (lt_of_le_of_lt (pow_nonneg hα.le N) hgt).le
    have hT_cast :
        (minHitTime (scalarRec N α η lamtilde)
          (lamtilde ^ ((1 : ℝ) / (N : ℝ))) (εtilde + 2 * β) : ℝ) ≤ (T : ℝ) := by
      have h1 := Nat.cast_le (α := ℝ).mpr hpert'
      rwa [max_eq_left hlamtilde_nn] at h1
    exact le_trans hlb hT_cast

/-! ### 3. Perturbed Recovery of Nonnegative Eigenvalues (`thm:dp-pos-eigen-recov`) -/

private lemma globalStep_imp_chouStepCond {N n : ℕ} (hN : 2 ≤ N) {α η : ℝ} (hα : 0 < α)
    {Wtilde : Matrix (Fin n) (Fin n) ℝ} (hWtilde : Wtilde.IsHermitian)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    (i : Fin n) :
    chouStepCond N α η (sortedEig hWtilde i) := by
  set M := max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le hα (le_max_left _ _)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N_pos : 0 < 3 * (N : ℝ) - 2 := by linarith
  have h2N_le_3N : 2 * (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
  have heig_le_M : max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ))) ≤ M := by
    apply max_le (le_max_left _ _)
    exact le_trans (Real.rpow_le_rpow (abs_nonneg _) (spectralNorm_sortedEig_le hWtilde i)
      (by positivity)) (le_max_right _ _)
  have hpow_le : (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) ≤
      M ^ (2 * N - 2) :=
    pow_le_pow_left₀ (le_trans hα.le (le_max_left _ _)) heig_le_M _
  have h2N_bound : η < 1 / ((2 * (N : ℝ)) *
      (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
    refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul h2N_le_3N hpow_le (by positivity) (by positivity)
  have h3N_bound : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
    refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left hpow_le h3N_pos.le
  refine ⟨hη₀, ?_⟩
  split_ifs
  · exact h2N_bound
  · exact h3N_bound

private lemma scalarRec_pow_le_M_pow {N n : ℕ} (hN : 2 ≤ N) {α η : ℝ} (hα : 0 < α)
    {Wtilde : Matrix (Fin n) (Fin n) ℝ} (hWtilde : Wtilde.IsHermitian)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    (i : Fin n) (k : ℕ) :
    0 ≤ scalarRec N α η (sortedEig hWtilde i) k ∧
      (scalarRec N α η (sortedEig hWtilde i) k) ^ N ≤
        (max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))) ^ N := by
  set M := max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))
  have hchou := globalStep_imp_chouStepCond hN hα hWtilde hη₀ hη₁ i
  obtain ⟨_, hreg⟩ := chouStepCond_imp_regimeStepCond hN hα hchou
  have heig_le_M : |sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)) ≤ M :=
    le_trans (Real.rpow_le_rpow (abs_nonneg _) (spectralNorm_sortedEig_le hWtilde i)
      (by positivity)) (le_max_right _ _)
  by_cases hgt : α ^ N < sortedEig hWtilde i
  · have hμ₀ : 0 < sortedEig hWtilde i := lt_trans (pow_pos hα N) hgt
    have hαM : α ≤ (sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ)) := by
      by_contra hlt; push Not at hlt
      have : ((sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ))) ^ N < α ^ N :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hμ₀.le _) (by omega)
      rw [rpow_one_div_pow_nat hμ₀.le (by omega)] at this; linarith
    have hstep : η < 1 / ((N : ℝ) * (sortedEig hWtilde i) ^ (2 - 2 / (N : ℝ))) := by
      rw [ite_eq_left hμ₀, max_eq_right hαM, rpow_one_div_pow_two_sub hμ₀.le hN] at hreg
      exact hreg
    have hinv := scalarRec_mem_Icc_of_gt hN hα hgt hη₀ hstep k
    have hd_nn : 0 ≤ scalarRec N α η (sortedEig hWtilde i) k := le_trans hα.le hinv.1
    rw [abs_of_pos hμ₀] at heig_le_M
    exact ⟨hd_nn, pow_le_pow_left₀ hd_nn (le_trans hinv.2.2 heig_le_M) N⟩
  · push Not at hgt
    rcases le_or_gt 0 (sortedEig hWtilde i) with hnn | hneg
    · have hMα : (sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ)) ≤ α := by
        by_contra hlt; push Not at hlt
        have : α ^ N < ((sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
          pow_lt_pow_left₀ hlt hα.le (by omega)
        rw [rpow_one_div_pow_nat hnn (by omega)] at this; linarith
      have hstep_chou :
          η < 1 / (2 * (N : ℝ) *
            (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
        have h2 := hchou.2
        rw [ite_eq_left hnn] at h2
        exact h2
      rw [abs_of_nonneg hnn, max_eq_left hMα] at hstep_chou
      have hstep : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) := by
        refine lt_of_lt_of_le hstep_chou (one_div_le_one_div_of_le (by positivity) ?_)
        have : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hα.le _)
      have hinv := scalarRec_mem_Icc_of_nonneg_le hN hα hnn hgt hη₀ hstep k
      have hd_nn : 0 ≤ scalarRec N α η (sortedEig hWtilde i) k :=
        le_trans (Real.rpow_nonneg hnn _) hinv.1
      exact ⟨hd_nn, pow_le_pow_left₀ hd_nn (le_trans hinv.2.2 (le_max_left _ _)) N⟩
    · have hstep : η < 1 / ((3 * (N : ℝ) - 2) *
          (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
        rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne] at hreg
        exact hreg
      have hinv := scalarRec_mem_Ioc_of_neg hN hα hneg hη₀ hstep k
      exact ⟨hinv.1.le, pow_le_pow_left₀ hinv.1.le (le_trans hinv.2.2 (le_max_left _ _)) N⟩

private lemma orth_proj_sq_sum {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hVr : V * Vᵀ = 1)
    (x : Fin n → ℝ) :
    ∑ j : Fin n, (∑ r : Fin n, V r j * x r) ^ 2 = ∑ r : Fin n, x r ^ 2 := by
  calc
    ∑ j : Fin n, (∑ r : Fin n, V r j * x r) ^ 2
        = ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, x r * x s * (V r j * V s j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r : Fin n, ∑ s : Fin n, x r * x s * ∑ j : Fin n, V r j * V s j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ r : Fin n, ∑ s : Fin n, x r * x s * (if r = s then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          have h := congrFun (congrFun hVr r) s
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
          rw [h]
    _ = ∑ r : Fin n, x r ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [sq]

private lemma quad_form_conj_diagonal_le {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hVr : V * Vᵀ = 1)
    {d : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ j : Fin n, |d j| ≤ B) (x y : Fin n → ℝ) :
    |∑ r : Fin n, ∑ s : Fin n, x r * (V * Matrix.diagonal d * Vᵀ) r s * y s| ≤
      B * Real.sqrt (∑ r : Fin n, x r ^ 2) * Real.sqrt (∑ s : Fin n, y s ^ 2) := by
  let tx : Fin n → ℝ := fun j ↦ ∑ r : Fin n, V r j * x r
  let ty : Fin n → ℝ := fun j ↦ ∑ s : Fin n, V s j * y s
  have hrew : ∑ r : Fin n, ∑ s : Fin n, x r * (V * Matrix.diagonal d * Vᵀ) r s * y s =
      ∑ j : Fin n, tx j * (d j * ty j) := by
    have hentry : ∀ r s : Fin n,
        (V * Matrix.diagonal d * Vᵀ) r s = ∑ j : Fin n, V r j * d j * V s j := fun r s ↦ by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq']
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Finset.mem_univ]
    calc
      ∑ r : Fin n, ∑ s : Fin n, x r * (V * Matrix.diagonal d * Vᵀ) r s * y s
          = ∑ r : Fin n, ∑ s : Fin n, x r * (∑ j : Fin n, V r j * d j * V s j) * y s := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hentry r s]
      _ = ∑ r : Fin n, ∑ s : Fin n, ∑ j : Fin n, (V r j * x r) * (d j * (V s j * y s)) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, (V r j * x r) * (d j * (V s j * y s)) := by
            calc
              ∑ r : Fin n, ∑ s : Fin n, ∑ j : Fin n, (V r j * x r) * (d j * (V s j * y s))
                  = ∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n,
                      (V r j * x r) * (d j * (V s j * y s)) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                    (V r j * x r) * (d j * (V s j * y s)) := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ r : Fin n, V r j * x r) * (d j * ∑ s : Fin n, V s j * y s) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hrew]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |tx j|) (fun j ↦ |d j * ty j|)
  have habs_le :
      |∑ j : Fin n, tx j * (d j * ty j)| ≤ ∑ j : Fin n, |tx j| * |d j * ty j| := by
    simpa [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j : Fin n ↦ tx j * (d j * ty j)) Finset.univ
  have hy_sq : ∑ j : Fin n, |d j * ty j| ^ 2 ≤ B ^ 2 * ∑ s : Fin n, y s ^ 2 := by
    calc
      ∑ j : Fin n, |d j * ty j| ^ 2 = ∑ j : Fin n, |d j| ^ 2 * ty j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_pow, sq_abs, sq_abs]
      _ ≤ ∑ j : Fin n, B ^ 2 * ty j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd j) 2) (sq_nonneg _)
      _ = B ^ 2 * ∑ j : Fin n, ty j ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = B ^ 2 * ∑ s : Fin n, y s ^ 2 := by rw [orth_proj_sq_sum hVr y]
  have hsqrt_y :
      Real.sqrt (∑ j : Fin n, |d j * ty j| ^ 2) ≤ B * Real.sqrt (∑ s : Fin n, y s ^ 2) := by
    calc
      Real.sqrt (∑ j : Fin n, |d j * ty j| ^ 2)
          ≤ Real.sqrt (B ^ 2 * ∑ s : Fin n, y s ^ 2) := Real.sqrt_le_sqrt hy_sq
      _ = B * Real.sqrt (∑ s : Fin n, y s ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  calc
    |∑ j : Fin n, tx j * (d j * ty j)|
        ≤ ∑ j : Fin n, |tx j| * |d j * ty j| := habs_le
    _ ≤ Real.sqrt (∑ j : Fin n, |tx j| ^ 2) * Real.sqrt (∑ j : Fin n, |d j * ty j| ^ 2) := hcs
    _ = Real.sqrt (∑ r : Fin n, x r ^ 2) * Real.sqrt (∑ j : Fin n, |d j * ty j| ^ 2) := by
          simp_rw [sq_abs]; rw [orth_proj_sq_sum hVr x]
    _ ≤ Real.sqrt (∑ r : Fin n, x r ^ 2) * (B * Real.sqrt (∑ s : Fin n, y s ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_y (Real.sqrt_nonneg _)
    _ = B * Real.sqrt (∑ r : Fin n, x r ^ 2) * Real.sqrt (∑ s : Fin n, y s ^ 2) := by ring

/-- **Theorem 4.4** (`main.tex`, `thm:dp-pos-eigen-recov`):
1. Asymptotic convergence: under `0 < η < ((3N - 2) M^{2N - 2})^{-1}`, the product trajectory
   `W(k) = W_N(k) ⋯ W_1(k)` converges as `k → ∞` to the positive-part projection
   `Ṽ Σ̃_+ Ṽᵀ = posPart hWtilde` (and to `V Σ_+ Vᵀ = posPart hWhat` when `E = 0`).
2. Non-asymptotic eigenvalue recovery bound (`eq:error-estimate`): for any mode `i` with positive
   spectral gap `δ_s = spectralGap (sortedEig hWhat) > 0`, `Matrix.spectralNorm E ≤ δ_s / 2`,
   `(0 < λ̃_i → α^N ≤ λ̃_i)`, and `k ≥ tNId N λ̃_i ε̃ α η` unconditionally for all `N ≥ 2`,
   `|(Vᵀ W(k) V)_{ii} - max(λ_i, 0)| ≤ (4√2 M^N / δ_s + 1) ‖E‖ + ε̃ N λ̃_i^{1 - 1/N}` if `λ̃_i > 0`,
   and `≤ (4√2 M^N / δ_s + 1) ‖E‖ + ε̃^N` if `λ̃_i ≤ 0`. -/
theorem thm_dp_pos_eigen_recov {N n : ℕ} (hN : 2 ≤ N) {alpha η εtilde : ℝ}
    (hα : 0 < alpha) (hεtilde : 0 < εtilde)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max alpha ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2))) :
    Tendsto (dmfProdTraj N n alpha η (What + E)) atTop (nhds (posPart hWtilde)) ∧
    (∀ (i : Fin n),
      0 < spectralGap (sortedEig hWhat) →
      Matrix.spectralNorm E ≤ spectralGap (sortedEig hWhat) / 2 →
      (0 < sortedEig hWtilde i → alpha ^ N ≤ sortedEig hWtilde i) →
      ∀ k : ℕ, tNId N (sortedEig hWtilde i) εtilde alpha η ≤ (k : ℝ) →
        |((eigMatrix hWhat)ᵀ * dmfProdTraj N n alpha η (What + E) k * eigMatrix hWhat) i i -
            max (sortedEig hWhat i) 0| ≤
          let M := max alpha ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))
          let δs := spectralGap (sortedEig hWhat)
          if 0 < sortedEig hWtilde i then
            (4 * Real.sqrt 2 * M ^ N / δs + 1) * Matrix.spectralNorm E +
              εtilde * (N : ℝ) * (sortedEig hWtilde i) ^ (1 - 1 / (N : ℝ))
          else
            (4 * Real.sqrt 2 * M ^ N / δs + 1) * Matrix.spectralNorm E + εtilde ^ N) := by
  let V := eigMatrix hWhat
  let Vtilde := eigMatrix hWtilde
  have hVl := eigMatrix_transpose_mul_self hWhat
  have hVr := eigMatrix_mul_transpose_self hWhat
  have hVtl := eigMatrix_transpose_mul_self hWtilde
  have hVtr := eigMatrix_mul_transpose_self hWtilde
  refine ⟨?_, ?_⟩
  · have hdiag_tendsto :
        Tendsto (fun k : ℕ ↦ Matrix.diagonal
          (fun i : Fin n ↦ (scalarRec N alpha η (sortedEig hWtilde i) k) ^ N))
          atTop (nhds (Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hWtilde i) 0))) := by
      change Tendsto (fun k : ℕ ↦ fun r c : Fin n ↦ Matrix.diagonal
        (fun i : Fin n ↦ (scalarRec N alpha η (sortedEig hWtilde i) k) ^ N) r c) atTop
        (nhds (fun r c : Fin n ↦
          Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) r c))
      rw [tendsto_pi_nhds]; intro r
      rw [tendsto_pi_nhds]; intro c
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.diagonal_apply_eq]
        have ht := (tendsto_scalarRec hN hα
          (globalStep_imp_chouStepCond hN hα hWtilde hη₀ hη₁ r)).pow N
        have hrpow : ((max (sortedEig hWtilde r) 0) ^ ((1 : ℝ) / (N : ℝ))) ^ N =
            max (sortedEig hWtilde r) 0 :=
          rpow_one_div_pow_nat (le_max_right _ _) (by omega)
        rwa [hrpow] at ht
      · simp [Matrix.diagonal_apply_ne _ hrc]
    have hmul_tendsto :
        Tendsto (fun k : ℕ ↦ Vtilde * Matrix.diagonal
          (fun i : Fin n ↦ (scalarRec N alpha η (sortedEig hWtilde i) k) ^ N) * Vtildeᵀ)
          atTop (nhds (Vtilde *
            Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) * Vtildeᵀ)) :=
      (tendsto_const_nhds.mul hdiag_tendsto).mul tendsto_const_nhds
    have heq_fn : dmfProdTraj N n alpha η (What + E) = fun k : ℕ ↦ Vtilde * Matrix.diagonal
        (fun i : Fin n ↦ (scalarRec N alpha η (sortedEig hWtilde i) k) ^ N) * Vtildeᵀ :=
      funext (lemma_dp_dynamics_prod N n alpha η hWtilde)
    rw [heq_fn, posPart_def]
    exact hmul_tendsto
  · intro i hδs_pos hE_le hα_init k hk
    dsimp only
    set M := max alpha ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))
    set δs := spectralGap (sortedEig hWhat)
    have hM_nn : 0 ≤ M := le_trans hα.le (le_max_left _ _)
    have hWk := lemma_dp_dynamics_prod N n alpha η hWtilde k
    set d : Fin n → ℝ := fun j ↦ (scalarRec N alpha η (sortedEig hWtilde j) k) ^ N
    have hd_bound : ∀ j : Fin n, |d j| ≤ M ^ N := fun j ↦ by
      have hb := scalarRec_pow_le_M_pow hN hα hWtilde hη₀ hη₁ j k
      dsimp only [d]
      rw [abs_of_nonneg (pow_nonneg hb.1 N)]
      exact hb.2
    have hVtilde_diag : (Vtildeᵀ * dmfProdTraj N n alpha η (What + E) k * Vtilde) i i = d i := by
      rw [hWk]
      have hassoc : Vtildeᵀ * (Vtilde * Matrix.diagonal d * Vtildeᵀ) * Vtilde =
          (Vtildeᵀ * Vtilde) * Matrix.diagonal d * (Vtildeᵀ * Vtilde) := by
        simp only [Matrix.mul_assoc]
      change (Vtildeᵀ * (Vtilde * Matrix.diagonal d * Vtildeᵀ) * Vtilde) i i = d i
      rw [hassoc, hVtl, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    obtain ⟨s, hs_or, hdk⟩ := davis_kahan_eigvec_sign_bound hWhat hE hWtilde hδs_pos hE_le i
    have hs2 : s ^ 2 = 1 := by rcases hs_or with rfl | rfl <;> norm_num
    let vi : Fin n → ℝ := fun r ↦ V r i
    let vtildei : Fin n → ℝ := fun r ↦ s * Vtilde r i
    have hvi_norm : ∑ r : Fin n, vi r ^ 2 = 1 := by
      have h := congrFun (congrFun hVl i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq, Matrix.one_apply_eq] at h
      exact h
    have hvtildei_norm : ∑ r : Fin n, vtildei r ^ 2 = 1 := by
      have h := congrFun (congrFun hVtl i) i
      have hv : ∑ r : Fin n, Vtilde r i ^ 2 = 1 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq, Matrix.one_apply_eq] at h
        exact h
      calc
        ∑ r : Fin n, vtildei r ^ 2 = s ^ 2 * ∑ r : Fin n, Vtilde r i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [vtildei]; ring
        _ = 1 := by rw [hs2, hv, mul_one]
    have hA1_eq :
        (Vᵀ * dmfProdTraj N n alpha η (What + E) k * V) i i -
          (Vtildeᵀ * dmfProdTraj N n alpha η (What + E) k * Vtilde) i i =
        (∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
          (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vi c) +
        (∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
          (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vtildei c) := by
      rw [hWk]
      set W := Vtilde * Matrix.diagonal d * Vtildeᵀ
      have hW_symm : ∀ r c : Fin n, W c r = W r c := fun r c ↦ by
        have hT : Wᵀ = W := by simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
        exact congrFun (congrFun hT r) c
      have hvt_quad :
          (Vtildeᵀ * W * Vtilde) i i = ∑ r : Fin n, ∑ c : Fin n, vtildei r * W r c * vtildei c := by
        calc
          (Vtildeᵀ * W * Vtilde) i i
              = ∑ c : Fin n, (∑ r : Fin n, Vtilde r i * W r c) * Vtilde c i := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
          _ = ∑ c : Fin n, ∑ r : Fin n, Vtilde r i * W r c * Vtilde c i :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
          _ = ∑ r : Fin n, ∑ c : Fin n, Vtilde r i * W r c * Vtilde c i := Finset.sum_comm
          _ = ∑ r : Fin n, ∑ c : Fin n, vtildei r * W r c * vtildei c := by
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
                dsimp only [vtildei]
                calc
                  Vtilde r i * W r c * Vtilde c i
                      = s ^ 2 * (Vtilde r i * W r c * Vtilde c i) := by rw [hs2, one_mul]
                  _ = (s * Vtilde r i) * W r c * (s * Vtilde c i) := by ring
      have hv_quad :
          (Vᵀ * W * V) i i = ∑ r : Fin n, ∑ c : Fin n, vi r * W r c * vi c := by
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, vi, Finset.sum_mul]
      rw [hv_quad, hvt_quad, ← Finset.sum_sub_distrib]
      calc
        ∑ r : Fin n, (∑ c : Fin n, vi r * W r c * vi c -
            ∑ c : Fin n, vtildei r * W r c * vtildei c)
            = ∑ r : Fin n, ∑ c : Fin n, (vi r * W r c * vi c - vtildei r * W r c * vtildei c) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
        _ = (∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) * W r c * vi c) +
              (∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) * W r c * vtildei c) := by
              have hswap :
                  ∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) * W r c * vtildei c =
                    ∑ r : Fin n, ∑ c : Fin n, vtildei r * W r c * (vi c - vtildei c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hW_symm]; ring
              rw [hswap, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hdiff_sqrt :
        Real.sqrt (∑ r : Fin n, (vi r - vtildei r) ^ 2) =
          ‖WithLp.toLp 2 (⇑(sortedEigBasis hWhat i)) -
            s • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde i))‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [vi, vtildei, V, Vtilde, eigMatrix_apply, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hA1 :
        |(Vᵀ * dmfProdTraj N n alpha η (What + E) k * V) i i -
          (Vtildeᵀ * dmfProdTraj N n alpha η (What + E) k * Vtilde) i i| ≤
        (4 * Real.sqrt 2 * M ^ N / δs) * Matrix.spectralNorm E := by
      rw [hA1_eq]
      have hb1 := quad_form_conj_diagonal_le hVtr (pow_nonneg hM_nn N) hd_bound
        (fun r ↦ vi r - vtildei r) vi
      have hb2 := quad_form_conj_diagonal_le hVtr (pow_nonneg hM_nn N) hd_bound
        (fun r ↦ vi r - vtildei r) vtildei
      rw [hvi_norm, Real.sqrt_one, mul_one, hdiff_sqrt] at hb1
      rw [hvtildei_norm, Real.sqrt_one, mul_one, hdiff_sqrt] at hb2
      calc
        |(∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
              (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vi c) +
            (∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
              (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vtildei c)|
            ≤ |∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
                (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vi c| +
              |∑ r : Fin n, ∑ c : Fin n, (vi r - vtildei r) *
                (Vtilde * Matrix.diagonal d * Vtildeᵀ) r c * vtildei c| := abs_add_le _ _
        _ ≤ M ^ N * (2 * Real.sqrt 2 * Matrix.spectralNorm E / δs) +
              M ^ N * (2 * Real.sqrt 2 * Matrix.spectralNorm E / δs) :=
            add_le_add (le_trans hb1 (mul_le_mul_of_nonneg_left hdk (pow_nonneg hM_nn N)))
              (le_trans hb2 (mul_le_mul_of_nonneg_left hdk (pow_nonneg hM_nn N)))
        _ = (4 * Real.sqrt 2 * M ^ N / δs) * Matrix.spectralNorm E := by ring
    have hA3 : |max (sortedEig hWtilde i) 0 - max (sortedEig hWhat i) 0| ≤
        Matrix.spectralNorm E :=
      weyl_posPart_eigenvalue_bound hWhat hE hWtilde i
    have hη₁_i : η < 1 / ((3 * (N : ℝ) - 2) *
        (max alpha (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3N_pos : 0 < 3 * (N : ℝ) - 2 := by linarith
      have heig_le_M : max alpha (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ))) ≤ M := by
        apply max_le (le_max_left _ _)
        exact le_trans (Real.rpow_le_rpow (abs_nonneg _) (spectralNorm_sortedEig_le hWtilde i)
          (by positivity)) (le_max_right _ _)
      have hpow_le : (max alpha (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) ≤
          M ^ (2 * N - 2) :=
        pow_le_pow_left₀ (le_trans hα.le (le_max_left _ _)) heig_le_M _
      refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le ?_ ?_)
      · have hmax_pos : 0 < max alpha (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ))) :=
          lt_of_lt_of_le hα (le_max_left _ _)
        positivity
      · exact mul_le_mul_of_nonneg_left hpow_le h3N_pos.le
    have hA2 : |d i - max (sortedEig hWtilde i) 0| ≤
        if 0 < sortedEig hWtilde i then
          εtilde * (N : ℝ) * (sortedEig hWtilde i) ^ (1 - 1 / (N : ℝ))
        else εtilde ^ N :=
      scalarRec_pow_close_of_ge_tNId hN hα hεtilde hη₀ hη₁_i hα_init hk
    have htri :
        |((eigMatrix hWhat)ᵀ * dmfProdTraj N n alpha η (What + E) k * eigMatrix hWhat) i i -
            max (sortedEig hWhat i) 0| ≤
          |(Vᵀ * dmfProdTraj N n alpha η (What + E) k * V) i i -
            (Vtildeᵀ * dmfProdTraj N n alpha η (What + E) k * Vtilde) i i| +
          (|d i - max (sortedEig hWtilde i) 0| +
            |max (sortedEig hWtilde i) 0 - max (sortedEig hWhat i) 0|) := by
      have hid :
          ((eigMatrix hWhat)ᵀ * dmfProdTraj N n alpha η (What + E) k * eigMatrix hWhat) i i -
            max (sortedEig hWhat i) 0 =
          ((Vᵀ * dmfProdTraj N n alpha η (What + E) k * V) i i -
            (Vtildeᵀ * dmfProdTraj N n alpha η (What + E) k * Vtilde) i i) +
          ((d i - max (sortedEig hWtilde i) 0) +
            (max (sortedEig hWtilde i) 0 - max (sortedEig hWhat i) 0)) := by
        rw [hVtilde_diag]; dsimp only [V]; ring
      rw [hid]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
    split_ifs at hA2 ⊢
    · linarith [show (4 * Real.sqrt 2 * M ^ N / δs) * Matrix.spectralNorm E +
          (εtilde * (N : ℝ) * (sortedEig hWtilde i) ^ (1 - 1 / (N : ℝ)) +
            Matrix.spectralNorm E) =
          (4 * Real.sqrt 2 * M ^ N / δs + 1) * Matrix.spectralNorm E +
            εtilde * (N : ℝ) * (sortedEig hWtilde i) ^ (1 - 1 / (N : ℝ)) by ring]
    · linarith [show (4 * Real.sqrt 2 * M ^ N / δs) * Matrix.spectralNorm E +
          (εtilde ^ N + Matrix.spectralNorm E) =
          (4 * Real.sqrt 2 * M ^ N / δs + 1) * Matrix.spectralNorm E + εtilde ^ N by ring]

end Papers.arxiv_2605_28613

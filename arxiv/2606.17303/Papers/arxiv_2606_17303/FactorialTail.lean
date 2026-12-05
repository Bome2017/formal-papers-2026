module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Tail Criteria, No-Go Audits,
   and Apéry-Type Certificate Obstructions for the Irrationality of e+π", arXiv:2606.17303 (v1),
   https://arxiv.org/abs/2606.17303v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Factorial Tail Criteria for the Rationality Hypothesis $e + \pi \in \mathbb{Q}$

This module formalizes Section 3 of Runlong Yu, *"Tail Criteria, No-Go Audits, and Apéry-Type
Certificate Obstructions for the Irrationality of $e+\pi$"* (`arXiv:2606.17303v1`):

- **Factorial tail of $e$** (`expPartialSum`, `expTail`, `scaledExpTail`,
  `hasSum_scaledExpTail`, `scaledExpTail_pos`, `scaledExpTail_lt_one`, `scaledExpTail_succ`):
  the scaled remainder $\rho_N = N!(e - \sum_{k=0}^N 1/k!)$ satisfies $0 < \rho_N < 1$ for all
  $N \ge 1$ and $\rho_{N+1} = (N+1)\rho_N - 1$.
- **Ceiling recurrence criterion** (`piFactorialCeil`,
  `not_irrational_exp_add_pi_iff_ceiling_recurrence`): $e + \pi \in \mathbb{Q}$ if and only if
  $A_N = \lceil N! \pi \rceil$ eventually satisfies $A_{N+1} = (N+1)A_N - 1$.
- **Factorial-Cantor digits** (`factorialDigit`, `hasSum_factorialDigit`,
  `factorialDigit_not_eventually_maximal`, `factorialDigit_eq_of_expansion`,
  `not_irrational_exp_add_pi_iff_factorialDigit`): digit extraction $d_n(x) = \lfloor n! x \rfloor -
  n\lfloor (n-1)! x \rfloor$ for irrational $x$ and equivalence of $e + \pi \in \mathbb{Q}$ with
  $d_n(\pi) = n - 2$ for all sufficiently large $n$.
- **Divisibility platform** (`expFactorialFloor`, `platformSeq`,
  `not_irrational_exp_add_pi_iff_platform_dvd`,
  `not_irrational_exp_add_pi_iff_platform_div_factorial_eventually_const`,
  `irrational_exp_add_pi_iff_tail_failures`): equivalence of $e + \pi \in \mathbb{Q}$ with
  eventual divisibility $N \mid Q_N$ and eventual constancy of $Q_N / N!$ for
  $Q_N = \lceil N! \pi \rceil + \lfloor N!e \rfloor$, and contrapositive tail-failure reformulations
  of $e + \pi \notin \mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2606_17303.expPartialSum`
- `Papers.arxiv_2606_17303.expTail`
- `Papers.arxiv_2606_17303.scaledExpTail`
- `Papers.arxiv_2606_17303.hasSum_scaledExpTail`
- `Papers.arxiv_2606_17303.scaledExpTail_pos`
- `Papers.arxiv_2606_17303.scaledExpTail_lt_one`
- `Papers.arxiv_2606_17303.scaledExpTail_succ`
- `Papers.arxiv_2606_17303.piFactorialCeil`
- `Papers.arxiv_2606_17303.not_irrational_exp_add_pi_iff_ceiling_recurrence`
- `Papers.arxiv_2606_17303.factorialDigit`
- `Papers.arxiv_2606_17303.factorialDigit_eq_of_expansion`
- `Papers.arxiv_2606_17303.not_irrational_exp_add_pi_iff_factorialDigit`
- `Papers.arxiv_2606_17303.expFactorialFloor`
- `Papers.arxiv_2606_17303.platformSeq`
- `Papers.arxiv_2606_17303.not_irrational_exp_add_pi_iff_platform_dvd`
- `Papers.arxiv_2606_17303.not_irrational_exp_add_pi_iff_platform_div_factorial_eventually_const`
- `Papers.arxiv_2606_17303.irrational_exp_add_pi_iff_tail_failures`

## Source correspondence

- Section 3.1, Equations–:
  `expPartialSum`, `expTail`, `scaledExpTail`, `hasSum_scaledExpTail`, `scaledExpTail_pos`,
  `scaledExpTail_lt_one`, `scaledExpTail_succ`
- Section 3.2, Theorem 3.1:
  `piFactorialCeil`, `not_irrational_exp_add_pi_iff_ceiling_recurrence`
- Section 3.3, Lemma 3.2, Theorem 3.3: `factorialDigit`, `hasSum_factorialDigit`,
  `factorialDigit_not_eventually_maximal`, `factorialDigit_eq_of_expansion`,
  `hasSum_maximal_factorial_tail`, `not_irrational_exp_add_pi_iff_factorialDigit`
- Section 3.4, Theorem 3.4, Corollary 3.5:
  `expFactorialFloor`, `platformSeq`, `not_irrational_exp_add_pi_iff_platform_dvd`,
  `not_irrational_exp_add_pi_iff_platform_div_factorial_eventually_const`,
  `irrational_exp_add_pi_iff_tail_failures`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17303

section ExpFactorialTail

/-- The $N$-th partial sum $E_N = \sum_{k=0}^N \frac{1}{k!}$ of the exponential series. -/
noncomputable def expPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ))⁻¹

/-- Definitional equality for `expPartialSum`. -/
theorem expPartialSum_def (N : ℕ) :
    expPartialSum N = ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ))⁻¹ :=
  rfl

/-- Successor formula $E_{N+1} = E_N + \frac{1}{(N+1)!}$. -/
@[simp]
theorem expPartialSum_succ (N : ℕ) :
    expPartialSum (N + 1) = expPartialSum N + (((N + 1).factorial : ℝ))⁻¹ := by
  simp [expPartialSum, Finset.sum_range_succ]

/-- The $N$-th factorial tail remainder $R_N = e - E_N$. -/
noncomputable def expTail (N : ℕ) : ℝ :=
  Real.exp 1 - expPartialSum N

/-- Definitional equality for `expTail`. -/
theorem expTail_def (N : ℕ) :
    expTail N = Real.exp 1 - expPartialSum N :=
  rfl

/-- The scaled factorial remainder $\rho_N = N! R_N = N!(e - E_N)$. -/
noncomputable def scaledExpTail (N : ℕ) : ℝ :=
  (N.factorial : ℝ) * expTail N

/-- Definitional equality for `scaledExpTail`. -/
theorem scaledExpTail_def (N : ℕ) :
    scaledExpTail N = (N.factorial : ℝ) * expTail N :=
  rfl

/-- Infinite series expansion $R_N = \sum_{m=0}^\infty \frac{1}{(N + m + 1)!}$. -/
theorem hasSum_expTail (N : ℕ) :
    HasSum (fun m : ℕ ↦ (((N + m + 1).factorial : ℝ))⁻¹) (expTail N) := by
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ))⁻¹) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine (Summable.hasSum ?_).congr_fun fun k ↦ by simp [div_eq_mul_inv]
    simpa [div_eq_mul_inv] using (NormedSpace.expSeries_div_summable (x := (1 : ℝ)))
  have hexp' : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ))⁻¹)
      (expTail N + ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ))⁻¹) := by
    simpa [expTail, expPartialSum] using hexp
  have hshift := (hasSum_nat_add_iff (N + 1)).mpr hexp'
  refine hshift.congr_fun fun m ↦ ?_
  have hidx : m + (N + 1) = N + m + 1 := by omega
  rw [hidx]

/-- Infinite series expansion $\rho_N = \sum_{m=0}^\infty \frac{N!}{(N + m + 1)!}$. -/
theorem hasSum_scaledExpTail (N : ℕ) :
    HasSum (fun m : ℕ ↦ (N.factorial : ℝ) / ((N + m + 1).factorial : ℝ)) (scaledExpTail N) := by
  simpa only [scaledExpTail, div_eq_mul_inv] using
    (hasSum_expTail N).mul_left (N.factorial : ℝ)

/-- For every $N \in \mathbb{N}$, $\rho_N > 0$. -/
theorem scaledExpTail_pos (N : ℕ) : 0 < scaledExpTail N := by
  have hs := hasSum_scaledExpTail N
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos (fun m ↦ by positivity) 0 ?_
  positivity

/-- For every $N \ge 1$, $\rho_N < 1$. -/
theorem scaledExpTail_lt_one {N : ℕ} (hN : 1 ≤ N) : scaledExpTail N < 1 := by
  have hb := Real.exp_bound (show |(1 : ℝ)| ≤ 1 by norm_num) (n := N + 1) (by omega)
  rw [abs_le, abs_one, one_pow, one_mul, Nat.succ_eq_add_one] at hb
  have hrem : expTail N ≤
      ((N + 1 + 1 : ℕ) : ℝ) / (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
    have hsum_eq : ∑ i ∈ Finset.range (N + 1), (1 : ℝ) ^ i / (i.factorial : ℝ) =
        expPartialSum N := by
      simp [expPartialSum, div_eq_mul_inv]
    rw [expTail, ← hsum_eq]
    exact hb.2
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hn1_ne : (N + 1 : ℝ) ≠ 0 := by positivity
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc scaledExpTail N
    _ = (N.factorial : ℝ) * expTail N := rfl
    _ ≤ (N.factorial : ℝ) *
          (((N + 1 + 1 : ℕ) : ℝ) / (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg _)
    _ = (N + 2 : ℝ) / ((N + 1 : ℝ) ^ 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        field_simp [hfac_ne, hn1_ne]
        ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith [show ((N : ℝ) + 1) ^ 2 = ((N : ℝ) + 2) + ((N : ℝ) ^ 2 + (N : ℝ) - 1) by ring,
          show (1 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith]

/-- Recurrence $\rho_{N+1} = (N + 1)\rho_N - 1$ for every $N \in \mathbb{N}$. -/
theorem scaledExpTail_succ (N : ℕ) :
    scaledExpTail (N + 1) = (N + 1 : ℝ) * scaledExpTail N - 1 := by
  simp only [scaledExpTail, expTail, expPartialSum_succ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  have hcancel : ((N + 1 : ℝ) * (N.factorial : ℝ)) *
      (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  calc ((N + 1 : ℝ) * (N.factorial : ℝ)) *
        (Real.exp 1 - (expPartialSum N + (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹))
    _ = (N + 1 : ℝ) * ((N.factorial : ℝ) * (Real.exp 1 - expPartialSum N)) -
          ((N + 1 : ℝ) * (N.factorial : ℝ)) * (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹ := by
        ring
    _ = (N + 1 : ℝ) * ((N.factorial : ℝ) * (Real.exp 1 - expPartialSum N)) - 1 := by
        rw [hcancel]

end ExpFactorialTail

section CeilingRecurrence

/-- The ceiling sequence $A_N = \lceil N! \pi \rceil$. -/
noncomputable def piFactorialCeil (N : ℕ) : ℤ :=
  ⌈(N.factorial : ℝ) * Real.pi⌉

/-- Definitional equality for `piFactorialCeil`. -/
theorem piFactorialCeil_def (N : ℕ) :
    piFactorialCeil N = ⌈(N.factorial : ℝ) * Real.pi⌉ :=
  rfl

/-- Since $\pi$ is irrational, $N! \pi$ is never an integer, so $A_N - N! \pi > 0$. -/
theorem piFactorialCeil_sub_pos (N : ℕ) :
    0 < (piFactorialCeil N : ℝ) - (N.factorial : ℝ) * Real.pi := by
  rw [sub_pos]
  refine lt_of_le_of_ne (Int.le_ceil _) fun heq ↦ ?_
  apply irrational_pi
  refine ⟨(piFactorialCeil N : ℚ) / (N.factorial : ℚ), ?_⟩
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← heq, mul_div_cancel_left₀ _ hfac_ne]

/-- For every $N \in \mathbb{N}$, $A_N - N! \pi < 1$. -/
theorem piFactorialCeil_sub_lt_one (N : ℕ) :
    (piFactorialCeil N : ℝ) - (N.factorial : ℝ) * Real.pi < 1 := by
  have hlt := Int.ceil_lt_add_one ((N.factorial : ℝ) * Real.pi)
  change (piFactorialCeil N : ℝ) < (N.factorial : ℝ) * Real.pi + 1 at hlt
  linarith

/-- Integer identity $N! E_N \in \mathbb{Z}$ represented as $\sum_{k=0}^N N!/k!$. -/
private def factorialExpInt (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (N + 1), (N.factorial / k.factorial : ℕ)

private theorem factorialExpInt_cast (N : ℕ) :
    (factorialExpInt N : ℝ) = (N.factorial : ℝ) * expPartialSum N := by
  simp only [factorialExpInt, expPartialSum, Int.cast_sum, Int.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hdvd : k.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp hk)
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), div_eq_mul_inv]

private theorem factorialExpInt_succ (N : ℕ) :
    factorialExpInt (N + 1) = (N + 1 : ℤ) * factorialExpInt N + 1 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [factorialExpInt_cast, factorialExpInt_cast, expPartialSum_succ,
    Nat.factorial_succ, Nat.cast_mul]
  push_cast
  have hcancel : ((N + 1 : ℝ) * (N.factorial : ℝ)) *
      (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  calc ((N + 1 : ℝ) * (N.factorial : ℝ)) *
        (expPartialSum N + (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹)
    _ = (N + 1 : ℝ) * ((N.factorial : ℝ) * expPartialSum N) +
          ((N + 1 : ℝ) * (N.factorial : ℝ)) * (((N + 1 : ℝ) * (N.factorial : ℝ)))⁻¹ := by
        ring
    _ = (N + 1 : ℝ) * ((N.factorial : ℝ) * expPartialSum N) + 1 := by
        rw [hcancel]

/-- Ceiling recurrence criterion: $e + \pi \in \mathbb{Q}$ if and only if there exists $N_0 \in
\mathbb{N}$ such that $A_{N+1} = (N+1)A_N - 1$ for every $N \ge N_0$. -/
theorem not_irrational_exp_add_pi_iff_ceiling_recurrence :
    ¬ Irrational (Real.exp 1 + Real.pi) ↔
      ∃ N₀ : ℕ, ∀ N ≥ N₀, piFactorialCeil (N + 1) = (N + 1 : ℤ) * piFactorialCeil N - 1 := by
  constructor
  · intro hnot
    rw [Irrational, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot
    refine ⟨r.den, fun N hN ↦ ?_⟩
    have hceil_eq : ∀ M : ℕ, r.den ≤ M →
        piFactorialCeil M =
          (r.num * ((M.factorial / r.den : ℕ) : ℤ)) - factorialExpInt M := by
      intro M hM
      have hM1 : 1 ≤ M := le_trans r.pos hM
      have hdvd : r.den ∣ M.factorial := Nat.dvd_factorial r.pos hM
      have hMr : (M.factorial : ℝ) * (r : ℝ) =
          ((r.num * ((M.factorial / r.den : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hrq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
          exact_mod_cast (Rat.num_div_den r).symm
        rw [hrq, Int.cast_mul, Int.cast_natCast,
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr r.den_nz)]
        field_simp [Nat.cast_ne_zero.mpr r.den_nz]
      have hMpi : (M.factorial : ℝ) * Real.pi =
          ((r.num * ((M.factorial / r.den : ℕ) : ℤ) - factorialExpInt M : ℤ) : ℝ) -
            scaledExpTail M := by
        have hsum : Real.pi = (r : ℝ) - Real.exp 1 := by linarith
        rw [hsum, mul_sub, hMr, Int.cast_sub, factorialExpInt_cast]
        simp only [scaledExpTail, expTail]
        ring
      rw [piFactorialCeil, Int.ceil_eq_iff]
      constructor
      · linarith [scaledExpTail_lt_one hM1]
      · linarith [scaledExpTail_pos M]
    have hAN := hceil_eq N hN
    have hAN1 := hceil_eq (N + 1) (Nat.le_succ_of_le hN)
    have hdvdN : r.den ∣ N.factorial := Nat.dvd_factorial r.pos hN
    have hdiv_succ : ((N + 1).factorial / r.den : ℕ) = (N + 1) * (N.factorial / r.den) := by
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvdN]
    rw [hAN1, hAN, hdiv_succ, factorialExpInt_succ]
    push_cast
    ring
  · rintro ⟨N₀, hrec⟩
    let N₁ : ℕ := max N₀ 1
    have hN₁_ge : N₀ ≤ N₁ := le_max_left N₀ 1
    have hN₁_pos : 1 ≤ N₁ := le_max_right N₀ 1
    let δ : ℕ → ℝ := fun N ↦ (piFactorialCeil N : ℝ) - (N.factorial : ℝ) * Real.pi
    let η : ℕ → ℝ := fun N ↦ δ N - scaledExpTail N
    have hδ_succ : ∀ N ≥ N₀, δ (N + 1) = (N + 1 : ℝ) * δ N - 1 := by
      intro N hN
      simp only [δ]
      have hAN1 : (piFactorialCeil (N + 1) : ℝ) =
          (N + 1 : ℝ) * (piFactorialCeil N : ℝ) - 1 := by
        exact_mod_cast hrec N hN
      rw [hAN1, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hη_succ : ∀ N ≥ N₀, η (N + 1) = (N + 1 : ℝ) * η N := by
      intro N hN
      simp only [η]
      rw [hδ_succ N hN, scaledExpTail_succ N]
      ring
    have hη_shift : ∀ k : ℕ,
        η (N₁ + k) = (((N₁ + k).factorial : ℝ) / (N₁.factorial : ℝ)) * η N₁ := by
      intro k
      induction k with
      | zero =>
        simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₁)]
      | succ k ih =>
        have hstep := hη_succ (N₁ + k) (le_trans hN₁_ge (Nat.le_add_right N₁ k))
        rw [← Nat.add_assoc, hstep, ih, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
    have hη_zero : η N₁ = 0 := by
      by_contra hne
      have habs_pos : 0 < |η N₁| := abs_pos.mpr hne
      have hbound : ∀ k : ℕ, |η (N₁ + k)| ≤ 2 := by
        intro k
        have hδ_pos := piFactorialCeil_sub_pos (N₁ + k)
        have hδ_lt := piFactorialCeil_sub_lt_one (N₁ + k)
        have hρ_pos := scaledExpTail_pos (N₁ + k)
        have hρ_lt := scaledExpTail_lt_one (le_trans hN₁_pos (Nat.le_add_right N₁ k))
        rw [abs_le]
        constructor <;> dsimp [η, δ] <;> linarith
      have htend_fac : Filter.Tendsto (fun k : ℕ ↦ ((N₁ + k).factorial : ℝ))
          Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun k : ℕ ↦ (k.factorial : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
        have h2 : Filter.Tendsto (fun k : ℕ ↦ N₁ + k) Filter.atTop Filter.atTop := by
          simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat N₁
        exact h1.comp h2
      have hev := (Filter.tendsto_atTop.mp htend_fac) (3 * (N₁.factorial : ℝ) / |η N₁|)
      obtain ⟨k, hk⟩ := hev.exists
      have hfac_N₁ : (0 : ℝ) < (N₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N₁)
      have h3 : 3 ≤ (((N₁ + k).factorial : ℝ) / (N₁.factorial : ℝ)) * |η N₁| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hfac_N₁]
        have hk' := (div_le_iff₀ habs_pos).mp hk
        linarith
      have h2 := hbound k
      rw [hη_shift k, abs_mul,
        abs_of_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_N₁)] at h2
      linarith
    have hδ_eq : δ N₁ = scaledExpTail N₁ := sub_eq_zero.mp hη_zero
    have hrat_eq : (N₁.factorial : ℝ) * (Real.exp 1 + Real.pi) =
        ((piFactorialCeil N₁ + factorialExpInt N₁ : ℤ) : ℝ) := by
      have h1 : (piFactorialCeil N₁ : ℝ) - (N₁.factorial : ℝ) * Real.pi =
          (N₁.factorial : ℝ) * (Real.exp 1 - expPartialSum N₁) := hδ_eq
      rw [Int.cast_add, factorialExpInt_cast]
      linarith
    apply not_not.mpr
    refine ⟨((piFactorialCeil N₁ + factorialExpInt N₁ : ℤ) : ℚ) / (N₁.factorial : ℚ), ?_⟩
    have hfac_ne : (N₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₁)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← hrat_eq, mul_div_cancel_left₀ _ hfac_ne]

end CeilingRecurrence

section FactorialCantorDigits

/-- The $n$-th factorial-Cantor digit $d_n(x) = \lfloor n! x \rfloor - n \lfloor (n-1)! x \rfloor$
for $n \ge 2$. -/
noncomputable def factorialDigit (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(n.factorial : ℝ) * x⌋ - (n : ℤ) * ⌊((n - 1).factorial : ℝ) * x⌋

/-- Definitional equality for `factorialDigit`. -/
theorem factorialDigit_def (x : ℝ) (n : ℕ) :
    factorialDigit x n = ⌊(n.factorial : ℝ) * x⌋ - (n : ℤ) * ⌊((n - 1).factorial : ℝ) * x⌋ :=
  rfl

/-- For every $x \in \mathbb{R}$ and $n \ge 1$, $0 \le d_n(x)$. -/
theorem factorialDigit_nonneg (x : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ factorialDigit x n := by
  rw [factorialDigit, sub_nonneg, ← Int.cast_le (R := ℝ), Int.cast_mul, Int.cast_natCast]
  have hle : ((n : ℝ) * (⌊((n - 1).factorial : ℝ) * x⌋ : ℝ)) ≤ (n.factorial : ℝ) * x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  have hfloor : ⌊((n : ℝ) * (⌊((n - 1).factorial : ℝ) * x⌋ : ℝ))⌋ ≤
      ⌊(n.factorial : ℝ) * x⌋ := Int.floor_le_floor hle
  have hint : ⌊((n : ℝ) * (⌊((n - 1).factorial : ℝ) * x⌋ : ℝ))⌋ =
      (n : ℤ) * ⌊((n - 1).factorial : ℝ) * x⌋ := by
    have heq : ((n : ℝ) * (⌊((n - 1).factorial : ℝ) * x⌋ : ℝ)) =
        (((n : ℤ) * ⌊((n - 1).factorial : ℝ) * x⌋ : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [heq, Int.floor_intCast]
  rw [hint] at hfloor
  have hfloor' : (((n : ℤ) * ⌊((n - 1).factorial : ℝ) * x⌋ : ℤ) : ℝ) ≤
      (⌊(n.factorial : ℝ) * x⌋ : ℝ) := Int.cast_le.mpr hfloor
  push_cast at hfloor'
  exact hfloor'

/-- For every $x \in \mathbb{R}$ and $n \ge 1$, $d_n(x) \le n - 1$. -/
theorem factorialDigit_le (x : ℝ) {n : ℕ} (hn : 1 ≤ n) : factorialDigit x n ≤ (n : ℤ) - 1 := by
  suffices hlt : factorialDigit x n < (n : ℤ) by omega
  rw [factorialDigit, sub_lt_iff_lt_add, ← Int.cast_lt (R := ℝ)]
  push_cast
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  have hfl2 : (m.factorial : ℝ) * x < (⌊(m.factorial : ℝ) * x⌋ : ℝ) + (1 : ℝ) :=
    Int.lt_floor_add_one ((m.factorial : ℝ) * x)
  have hmul : ((m + 1 : ℝ) * (m.factorial : ℝ)) * x <
      (m + 1 : ℝ) * ((⌊(m.factorial : ℝ) * x⌋ : ℝ) + 1) := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hfl2 (by positivity)
  linarith [Int.floor_le (((m + 1 : ℝ) * (m.factorial : ℝ)) * x)]

/-- Partial sum telescoping identity for canonical factorial digits:
$\sum_{k=0}^{K-1} \frac{d_{k+2}(x)}{(k+2)!} =
\frac{\lfloor (K+1)! x \rfloor}{(K+1)!} - \lfloor x \rfloor$. -/
theorem sum_factorialDigit_div (x : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (factorialDigit x (k + 2) : ℝ) / ((k + 2).factorial : ℝ) =
      (⌊((K + 1).factorial : ℝ) * x⌋ : ℝ) / ((K + 1).factorial : ℝ) - (⌊x⌋ : ℝ) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hfac_ne : ((K + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K + 1))
    have hk2_ne : (K + 2 : ℝ) ≠ 0 := by positivity
    have hsub : K + 2 - 1 = K + 1 := by omega
    simp only [factorialDigit, hsub, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hfac_ne, hk2_ne]
    ring

/-- Every real number $x$ satisfies
$x - \lfloor x \rfloor = \sum_{k=0}^\infty \frac{d_{k+2}(x)}{(k+2)!}$. -/
theorem hasSum_factorialDigit (x : ℝ) :
    HasSum (fun k : ℕ ↦ (factorialDigit x (k + 2) : ℝ) / ((k + 2).factorial : ℝ))
      (x - (⌊x⌋ : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_factorialDigit_div]
    have htend : Filter.Tendsto
        (fun K : ℕ ↦ (⌊((K + 1).factorial : ℝ) * x⌋ : ℝ) / ((K + 1).factorial : ℝ))
        Filter.atTop (nhds x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun K : ℕ ↦ x - (((K + 1).factorial : ℝ))⁻¹)
        (h := fun _ : ℕ ↦ x) ?_ tendsto_const_nhds ?_ ?_
      · have hfac : Filter.Tendsto (fun K : ℕ ↦ ((K + 1).factorial : ℝ))
            Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).comp
            (Filter.tendsto_add_atTop_nat 1)
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hfac)
      · intro K
        have hpos : (0 : ℝ) < ((K + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (K + 1))
        rw [sub_le_iff_le_add]
        have hlt := Int.lt_floor_add_one (((K + 1).factorial : ℝ) * x)
        have hdiv_add : (⌊((K + 1).factorial : ℝ) * x⌋ : ℝ) / ((K + 1).factorial : ℝ) +
            (((K + 1).factorial : ℝ))⁻¹ =
            ((⌊((K + 1).factorial : ℝ) * x⌋ : ℝ) + 1) / ((K + 1).factorial : ℝ) := by
          rw [inv_eq_one_div, add_div]
        rw [hdiv_add, le_div_iff₀ hpos]
        linarith
      · intro K
        have hpos : (0 : ℝ) < ((K + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (K + 1))
        rw [div_le_iff₀ hpos]
        simpa [mul_comm] using Int.floor_le (((K + 1).factorial : ℝ) * x)
    exact htend.sub tendsto_const_nhds
  · intro k
    have hnonneg : (0 : ℝ) ≤ (factorialDigit x (k + 2) : ℝ) := by
      exact_mod_cast factorialDigit_nonneg x (by omega)
    exact div_nonneg hnonneg (Nat.cast_nonneg _)

/-- Telescoping maximal-tail identity: for $N \ge 1$,
$\sum_{k=0}^\infty \frac{N + k - 1}{(N + k)!} = \frac{1}{(N - 1)!}$. -/
theorem hasSum_maximal_factorial_tail {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ ((N + k - 1 : ℝ) / ((N + k).factorial : ℝ)))
      (1 / ((N - 1).factorial : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, ((N + k - 1 : ℝ) / ((N + k).factorial : ℝ)) =
          1 / ((N - 1).factorial : ℝ) - 1 / ((N + K - 1).factorial : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        have h1 : m + 1 + K - 1 = m + K := by omega
        have h2 : m + 1 + (K + 1) - 1 = m + K + 1 := by omega
        have h3 : m + 1 + K = m + K + 1 := by omega
        rw [h1, h2, h3, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have hfac_ne : ((m + K).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + K))
        have hmk1_ne : (m + K + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hfac_ne, hmk1_ne]
        ring
    simp_rw [hsum]
    have htend0 : Filter.Tendsto (fun K : ℕ ↦ 1 / ((N + K - 1).factorial : ℝ))
        Filter.atTop (nhds 0) := by
      have hfac : Filter.Tendsto (fun K : ℕ ↦ ((N + K - 1).factorial : ℝ))
          Filter.atTop Filter.atTop := by
        refine (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).comp ?_
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b + 1, fun K hK ↦ by omega⟩
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hfac
    simpa using tendsto_const_nhds.sub htend0
  · intro k
    have h1 : (1 : ℝ) ≤ (N + k : ℝ) := by
      have : 1 ≤ N + k := by omega
      exact_mod_cast this
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- For any irrational $x \in \mathbb{R}$, the canonical factorial-Cantor digits $d_n(x)$ are not
eventually maximal (i.e., $d_n(x) = n - 1$ cannot hold for all sufficiently large $n$). -/
theorem factorialDigit_not_eventually_maximal {x : ℝ} (hx : Irrational x) (N₀ : ℕ) :
    ∃ n ≥ N₀, 2 ≤ n ∧ factorialDigit x n ≠ (n : ℤ) - 1 := by
  by_contra hall
  push Not at hall
  let N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right N₀ 2
  have hs : HasSum (fun k : ℕ ↦ (factorialDigit x (k + 2) : ℝ) / ((k + 2).factorial : ℝ))
      ((x - (⌊x⌋ : ℝ) -
        ∑ i ∈ Finset.range (N - 2), (factorialDigit x (i + 2) : ℝ) / ((i + 2).factorial : ℝ)) +
        ∑ i ∈ Finset.range (N - 2), (factorialDigit x (i + 2) : ℝ) / ((i + 2).factorial : ℝ)) := by
    rw [sub_add_cancel]
    exact hasSum_factorialDigit x
  have hs_shift := (hasSum_nat_add_iff (N - 2)).mpr hs
  have htail_eq : HasSum (fun k : ℕ ↦ ((N + k - 1 : ℝ) / ((N + k).factorial : ℝ)))
      (x - (⌊x⌋ : ℝ) -
        ∑ i ∈ Finset.range (N - 2), (factorialDigit x (i + 2) : ℝ) / ((i + 2).factorial : ℝ)) := by
    refine hs_shift.congr_fun fun k ↦ ?_
    have hidx : k + (N - 2) + 2 = N + k := by omega
    rw [hidx]
    have hd := hall (N + k) (le_trans (le_max_left N₀ 2) (Nat.le_add_right N k)) (by omega)
    rw [hd]
    push_cast
    ring
  have hval := htail_eq.unique (hasSum_maximal_factorial_tail (by omega : 1 ≤ N))
  rw [sum_factorialDigit_div] at hval
  have hN1 : N - 2 + 1 = N - 1 := by omega
  rw [hN1] at hval
  apply hx
  refine ⟨((⌊((N - 1).factorial : ℝ) * x⌋ + 1 : ℤ) : ℚ) / (((N - 1).factorial : ℕ) : ℚ), ?_⟩
  have hfac_ne : (((N - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - 1))
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_add, Int.cast_one]
  rw [div_eq_iff hfac_ne]
  have hval' : x = (⌊((N - 1).factorial : ℝ) * x⌋ : ℝ) / ((N - 1).factorial : ℝ) +
      1 / ((N - 1).factorial : ℝ) := by linarith
  nth_rw 2 [hval']
  rw [add_mul, div_mul_cancel₀ _ hfac_ne, one_div, inv_mul_cancel₀ hfac_ne]

/-- Digit extraction lemma: if $x \in \mathbb{R}$ is irrational and
$x = m + \sum_{k=2}^\infty \frac{d_k}{k!}$ with $m \in \mathbb{Z}$, $0 \le d_k \le k - 1$, and
no eventually maximal tail, then $d_n = \lfloor n! x \rfloor - n \lfloor (n-1)! x \rfloor$ for
every $n \ge 2$. -/
theorem factorialDigit_eq_of_expansion {x : ℝ} {m : ℤ} {d : ℕ → ℤ}
    (hdigit_nonneg : ∀ k ≥ 2, 0 ≤ d k) (hdigit_le : ∀ k ≥ 2, d k ≤ (k : ℤ) - 1)
    (hnot_max : ∀ N₀ : ℕ, ∃ k ≥ N₀, 2 ≤ k ∧ d k < (k : ℤ) - 1)
    (hexp : HasSum (fun k : ℕ ↦ (d (k + 2) : ℝ) / ((k + 2).factorial : ℝ)) (x - (m : ℝ)))
    {n : ℕ} (hn : 2 ≤ n) :
    d n = factorialDigit x n := by
  have hfloor : ∀ M : ℕ, 1 ≤ M →
      ⌊(M.factorial : ℝ) * x⌋ =
        (M.factorial : ℤ) * m +
          ∑ i ∈ Finset.range (M - 1), d (i + 2) * ((M.factorial / (i + 2).factorial : ℕ) : ℤ) := by
    intro M hM
    have hexp' : HasSum (fun k : ℕ ↦ (d (k + 2) : ℝ) / ((k + 2).factorial : ℝ))
        ((x - (m : ℝ) -
          ∑ i ∈ Finset.range (M - 1), (d (i + 2) : ℝ) / ((i + 2).factorial : ℝ)) +
          ∑ i ∈ Finset.range (M - 1), (d (i + 2) : ℝ) / ((i + 2).factorial : ℝ)) := by
      rw [sub_add_cancel]
      exact hexp
    have hshift := (hasSum_nat_add_iff (M - 1)).mpr hexp'
    have hmul := hshift.mul_left (M.factorial : ℝ)
    have htail_bound : 0 ≤ (M.factorial : ℝ) *
        ∑' k : ℕ, (d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ) ∧
        (M.factorial : ℝ) *
          ∑' k : ℕ, (d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ) < 1 := by
      have hterm_nonneg : ∀ k : ℕ,
          0 ≤ (M.factorial : ℝ) *
            ((d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ)) := by
        intro k
        have hd_nn : (0 : ℝ) ≤ (d (k + (M - 1) + 2) : ℝ) := by
          exact_mod_cast hdigit_nonneg _ (by omega)
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hd_nn (Nat.cast_nonneg _))
      have hterm_le : ∀ k : ℕ,
          (M.factorial : ℝ) *
            ((d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ)) ≤
            (M.factorial : ℝ) *
              (((M + 1 + k - 1 : ℝ) / ((M + 1 + k).factorial : ℝ))) := by
        intro k
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hidx : k + (M - 1) + 2 = M + 1 + k := by omega
        rw [hidx]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hle' : (d (M + 1 + k) : ℝ) ≤ ((M + 1 + k : ℤ) - 1 : ℝ) := by
          exact_mod_cast hdigit_le (M + 1 + k) (by omega)
        push_cast at hle'
        exact hle'
      have hmax_sum : HasSum
          (fun k : ℕ ↦ (M.factorial : ℝ) *
            (((M + 1 + k - 1 : ℝ) / ((M + 1 + k).factorial : ℝ)))) 1 := by
        have h1 := (hasSum_maximal_factorial_tail (N := M + 1) (by omega)).mul_left
          (M.factorial : ℝ)
        have hM1 : M + 1 - 1 = M := by omega
        rw [hM1, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))] at h1
        push_cast at h1
        exact h1
      obtain ⟨k₀, hk₀_ge, _, hk₀_lt⟩ := hnot_max (M + 1)
      let j₀ : ℕ := k₀ - (M + 1)
      have hj₀_idx : j₀ + (M - 1) + 2 = k₀ := by omega
      have hstrict :
          (M.factorial : ℝ) *
            ((d (j₀ + (M - 1) + 2) : ℝ) / ((j₀ + (M - 1) + 2).factorial : ℝ)) <
            (M.factorial : ℝ) *
              (((M + 1 + j₀ - 1 : ℝ) / ((M + 1 + j₀).factorial : ℝ))) := by
        refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos M))
        have hidx : M + 1 + j₀ = k₀ := by omega
        rw [hj₀_idx, hidx]
        refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr (Nat.factorial_pos k₀))
        have hlt' : (d k₀ : ℝ) < ((k₀ : ℤ) - 1 : ℝ) := by exact_mod_cast hk₀_lt
        have hrhs : ((k₀ : ℤ) - 1 : ℝ) = (M : ℝ) + 1 + (j₀ : ℝ) - 1 := by
          rw [← hidx]
          push_cast
          ring
        linarith
      have htsum_eq :
          (M.factorial : ℝ) *
            ∑' k : ℕ, (d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ) =
            ∑' k : ℕ, (M.factorial : ℝ) *
              ((d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ)) := by
        rw [hmul.tsum_eq, hshift.tsum_eq]
      rw [htsum_eq]
      refine ⟨tsum_nonneg hterm_nonneg, ?_⟩
      rw [← hmax_sum.tsum_eq]
      exact Summable.tsum_lt_tsum hterm_le hstrict hmul.summable hmax_sum.summable
    have hpart_cast :
        (((M.factorial : ℤ) * m +
          ∑ i ∈ Finset.range (M - 1), d (i + 2) * ((M.factorial / (i + 2).factorial : ℕ) : ℤ) : ℤ) :
          ℝ) =
          (M.factorial : ℝ) * (m : ℝ) +
            (M.factorial : ℝ) *
              ∑ i ∈ Finset.range (M - 1), (d (i + 2) : ℝ) / ((i + 2).factorial : ℝ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hdvd : (i + 2).factorial ∣ M.factorial := Nat.factorial_dvd_factorial (by omega)
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 2)))]
      ring
    have hx_split : (M.factorial : ℝ) * x =
        (((M.factorial : ℤ) * m +
          ∑ i ∈ Finset.range (M - 1), d (i + 2) * ((M.factorial / (i + 2).factorial : ℕ) : ℤ) : ℤ) :
          ℝ) +
          (M.factorial : ℝ) *
            ∑' k : ℕ, (d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ) := by
      have hx' : x = (m : ℝ) +
          (∑ i ∈ Finset.range (M - 1), (d (i + 2) : ℝ) / ((i + 2).factorial : ℝ) +
            ∑' k : ℕ, (d (k + (M - 1) + 2) : ℝ) / ((k + (M - 1) + 2).factorial : ℝ)) := by
        linarith [hshift.tsum_eq]
      rw [hpart_cast, hx']
      ring
    rw [Int.floor_eq_iff]
    constructor
    · linarith [htail_bound.1]
    · linarith [htail_bound.2]
  rw [factorialDigit, hfloor n (by omega), hfloor (n - 1) (by omega)]
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 = (n - 2) + 1 := by omega
  rw [hsub1, hsub2, Finset.sum_range_succ]
  have hidx : n - 2 + 2 = n := by omega
  rw [hidx, Nat.div_self (Nat.factorial_pos n), Nat.cast_one, mul_one]
  have hfac_eq : (n.factorial : ℤ) = (n : ℤ) * ((n - 1).factorial : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have hsum_eq :
      ∑ i ∈ Finset.range (n - 2), d (i + 2) * ((n.factorial / (i + 2).factorial : ℕ) : ℤ) =
        (n : ℤ) * ∑ i ∈ Finset.range (n - 2),
          d (i + 2) * (((n - 1).factorial / (i + 2).factorial : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hdvd : (i + 2).factorial ∣ (n - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hdiv : n.factorial / (i + 2).factorial = n * ((n - 1).factorial / (i + 2).factorial) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [Nat.succ_sub_one] at hdvd ⊢
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
    rw [hdiv, Nat.cast_mul]
    ring
  rw [hfac_eq, hsum_eq, ← hsub2]
  ring

/-- Relation $A_n = \lfloor n! \pi \rfloor + 1$ for $n \in \mathbb{N}$. -/
theorem piFactorialCeil_eq_floor_add_one (n : ℕ) :
    piFactorialCeil n = ⌊(n.factorial : ℝ) * Real.pi⌋ + 1 := by
  have hpos := piFactorialCeil_sub_pos n
  have hlt := piFactorialCeil_sub_lt_one n
  have hfl : ⌊(n.factorial : ℝ) * Real.pi⌋ = piFactorialCeil n - 1 := by
    rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  linarith

/-- Factorial digit criterion: $e + \pi \in \mathbb{Q}$ if and only if $d_n(\pi) = n - 2$ for all
sufficiently large $n$. -/
theorem not_irrational_exp_add_pi_iff_factorialDigit :
    ¬ Irrational (Real.exp 1 + Real.pi) ↔
      ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 ≤ n → factorialDigit Real.pi n = (n : ℤ) - 2 := by
  rw [not_irrational_exp_add_pi_iff_ceiling_recurrence]
  constructor
  · rintro ⟨N₀, hrec⟩
    refine ⟨N₀ + 1, fun n hn hn2 ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : N₀ ≤ m := by omega
    have hstep := hrec m hm
    rw [piFactorialCeil_eq_floor_add_one (m + 1), piFactorialCeil_eq_floor_add_one m] at hstep
    rw [factorialDigit, Nat.succ_sub_one]
    push_cast at hstep ⊢
    linarith
  · rintro ⟨N₀, hdig⟩
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hdig' := hdig (N + 1) (by omega) (by omega)
    rw [factorialDigit, Nat.succ_sub_one] at hdig'
    rw [piFactorialCeil_eq_floor_add_one (N + 1), piFactorialCeil_eq_floor_add_one N]
    push_cast at hdig' ⊢
    linarith

end FactorialCantorDigits

section DivisibilityPlatform

/-- The floor sequence $B_N = \lfloor N! e \rfloor$. -/
noncomputable def expFactorialFloor (N : ℕ) : ℤ :=
  ⌊(N.factorial : ℝ) * Real.exp 1⌋

/-- Definitional equality for `expFactorialFloor`. -/
theorem expFactorialFloor_def (N : ℕ) :
    expFactorialFloor N = ⌊(N.factorial : ℝ) * Real.exp 1⌋ :=
  rfl

/-- Closed form $B_N = \sum_{k=0}^N \frac{N!}{k!}$ for $N \ge 1$. -/
theorem expFactorialFloor_eq_sum {N : ℕ} (hN : 1 ≤ N) :
    expFactorialFloor N = ∑ k ∈ Finset.range (N + 1), (N.factorial / k.factorial : ℕ) := by
  rw [expFactorialFloor, Int.floor_eq_iff]
  have hcast : (((∑ k ∈ Finset.range (N + 1), (N.factorial / k.factorial : ℕ) : ℕ) : ℤ) : ℝ) =
      (N.factorial : ℝ) * expPartialSum N := by
    rw [Int.cast_natCast, Nat.cast_sum]
    have hfe := factorialExpInt_cast N
    simp only [factorialExpInt, Int.cast_sum, Int.cast_natCast] at hfe
    exact hfe
  rw [hcast]
  have hdiff : (N.factorial : ℝ) * Real.exp 1 - (N.factorial : ℝ) * expPartialSum N =
      scaledExpTail N := by
    simp only [scaledExpTail, expTail]
    ring
  constructor
  · linarith [scaledExpTail_pos N]
  · linarith [scaledExpTail_lt_one hN]

/-- Recurrence $B_{N+1} = (N + 1)B_N + 1$ for every $N \ge 1$. -/
theorem expFactorialFloor_succ {N : ℕ} (hN : 1 ≤ N) :
    expFactorialFloor (N + 1) = (N + 1 : ℤ) * expFactorialFloor N + 1 := by
  rw [expFactorialFloor_eq_sum (by omega : 1 ≤ N + 1), expFactorialFloor_eq_sum hN]
  simpa [factorialExpInt] using factorialExpInt_succ N

/-- The combined integer platform sequence $Q_N = A_N + B_N =
\lceil N!\pi \rceil + \lfloor N!e \rfloor$. -/
noncomputable def platformSeq (N : ℕ) : ℤ :=
  piFactorialCeil N + expFactorialFloor N

/-- Definitional equality for `platformSeq`. -/
theorem platformSeq_def (N : ℕ) :
    platformSeq N = piFactorialCeil N + expFactorialFloor N :=
  rfl

/-- Fundamental step relation $Q_N - N Q_{N-1} = d_N(\pi) - (N - 2)$ for $N \ge 2$. -/
theorem platformSeq_sub_mul {N : ℕ} (hN : 2 ≤ N) :
    platformSeq N - (N : ℤ) * platformSeq (N - 1) = factorialDigit Real.pi N - ((N : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hm : 1 ≤ m := by omega
  simp only [platformSeq, Nat.succ_sub_one, expFactorialFloor_succ hm,
    piFactorialCeil_eq_floor_add_one, factorialDigit]
  push_cast
  ring

private theorem platformSeq_eq_mul_rat_of_eq {r : ℚ} (hr : (r : ℝ) = Real.exp 1 + Real.pi)
    {N : ℕ} (hN : r.den ≤ N) :
    platformSeq N = r.num * ((N.factorial / r.den : ℕ) : ℤ) := by
  have hN_pos : 1 ≤ N := le_trans r.pos hN
  have hdvd : r.den ∣ N.factorial := Nat.dvd_factorial r.pos hN
  have hfl_cast : (expFactorialFloor N : ℝ) = (N.factorial : ℝ) * expPartialSum N := by
    rw [expFactorialFloor_eq_sum hN_pos]
    push_cast
    simpa [factorialExpInt] using factorialExpInt_cast N
  have hMr : (N.factorial : ℝ) * (r : ℝ) =
      ((r.num * ((N.factorial / r.den : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hrq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    rw [hrq, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr r.den_nz)]
    field_simp [Nat.cast_ne_zero.mpr r.den_nz]
  have hpi : (N.factorial : ℝ) * Real.pi =
      ((r.num * ((N.factorial / r.den : ℕ) : ℤ) - expFactorialFloor N : ℤ) : ℝ) -
        scaledExpTail N := by
    have hsum : Real.pi = (r : ℝ) - Real.exp 1 := by linarith
    rw [hsum, mul_sub, hMr, Int.cast_sub, hfl_cast]
    simp only [scaledExpTail, expTail]
    ring
  have hceil_int : piFactorialCeil N =
      r.num * ((N.factorial / r.den : ℕ) : ℤ) - expFactorialFloor N := by
    rw [piFactorialCeil, Int.ceil_eq_iff]
    constructor
    · linarith [scaledExpTail_lt_one hN_pos]
    · linarith [scaledExpTail_pos N]
  simp only [platformSeq, hceil_int]
  ring

/-- Platform divisibility criterion: $e + \pi \in \mathbb{Q}$ if and only if $N \mid Q_N$ for all
sufficiently large $N$. -/
theorem not_irrational_exp_add_pi_iff_platform_dvd :
    ¬ Irrational (Real.exp 1 + Real.pi) ↔
      ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℤ) ∣ platformSeq N := by
  constructor
  · intro hnot
    rw [Irrational, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot
    refine ⟨r.den + 1, fun N hN ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hm_ge : r.den ≤ m := by omega
    have hQm1 := platformSeq_eq_mul_rat_of_eq hr (Nat.le_succ_of_le hm_ge)
    have hdvd : r.den ∣ m.factorial := Nat.dvd_factorial r.pos hm_ge
    have hdiv_succ : ((m + 1).factorial / r.den : ℕ) = (m + 1) * (m.factorial / r.den) := by
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
    rw [hQm1, hdiv_succ]
    refine ⟨r.num * ((m.factorial / r.den : ℕ) : ℤ), ?_⟩
    change r.num * (((m + 1 : ℕ) : ℤ) * ((m.factorial / r.den : ℕ) : ℤ)) =
      ((m + 1 : ℕ) : ℤ) * (r.num * ((m.factorial / r.den : ℕ) : ℤ))
    ring
  · rintro ⟨N₀, hdvd⟩
    rw [not_irrational_exp_add_pi_iff_factorialDigit]
    refine ⟨max N₀ 2, fun N hN _ ↦ ?_⟩
    have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hstep := platformSeq_sub_mul hN2
    have hdvd_diff : (N : ℤ) ∣ factorialDigit Real.pi N - ((N : ℤ) - 2) := by
      rw [← hstep]
      exact dvd_sub (hdvd N hN_ge) (dvd_mul_right (N : ℤ) _)
    obtain ⟨k, hk⟩ := hdvd_diff
    have hd_nonneg := factorialDigit_nonneg Real.pi (by omega : 1 ≤ N)
    have hd_le := factorialDigit_le Real.pi (by omega : 1 ≤ N)
    have hN_int : (2 : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr hN2
    have hk_zero : k = 0 := by nlinarith
    rw [hk_zero, mul_zero] at hk
    linarith

/-- Equivalent formulation of the platform criterion: $e + \pi \in \mathbb{Q}$ if and only if
the rational sequence $Q_N / N!$ is eventually constant. -/
theorem not_irrational_exp_add_pi_iff_platform_div_factorial_eventually_const :
    ¬ Irrational (Real.exp 1 + Real.pi) ↔
      ∃ N₀ : ℕ, ∃ c : ℚ, ∀ N ≥ N₀, (platformSeq N : ℚ) / (N.factorial : ℚ) = c := by
  constructor
  · intro hnot
    rw [Irrational, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot
    refine ⟨r.den, r, fun N hN ↦ ?_⟩
    have hdvd : r.den ∣ N.factorial := Nat.dvd_factorial r.pos hN
    rw [platformSeq_eq_mul_rat_of_eq hr hN, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr r.den_nz)]
    have hfac_ne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    field_simp [hfac_ne, hden_ne]
    have hr_div : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    rw [div_eq_iff hden_ne] at hr_div
    rw [hr_div, mul_comm]
  · rintro ⟨N₀, c, hconst⟩
    rw [not_irrational_exp_add_pi_iff_platform_dvd]
    refine ⟨max N₀ 1 + 1, fun N hN ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hm_ge : N₀ ≤ m := by
      have h1 : N₀ ≤ max N₀ 1 := le_max_left N₀ 1
      have h2 : max N₀ 1 + 1 ≤ m + 1 := hN
      omega
    have h1 := hconst m hm_ge
    have h2 := hconst (m + 1) (Nat.le_succ_of_le hm_ge)
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hrel : (platformSeq (m + 1) : ℚ) = (m + 1 : ℚ) * (platformSeq m : ℚ) := by
      rw [div_eq_iff hm1_ne] at h2
      rw [div_eq_iff hm_ne] at h1
      rw [h2, h1, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hrel_int : platformSeq (m + 1) = (m + 1 : ℤ) * platformSeq m := by
      exact_mod_cast hrel
    rw [hrel_int]
    exact dvd_mul_right _ _

/-- Contrapositive tail-failure reformulation: $e + \pi$ is irrational if and only if each of
the three tail conditions fails infinitely often. -/
theorem irrational_exp_add_pi_iff_tail_failures :
    (Irrational (Real.exp 1 + Real.pi) ↔
      ∀ N₀ : ℕ, ∃ N ≥ N₀, piFactorialCeil (N + 1) ≠ (N + 1 : ℤ) * piFactorialCeil N - 1) ∧
    (Irrational (Real.exp 1 + Real.pi) ↔
      ∀ N₀ : ℕ, ∃ n ≥ N₀, 2 ≤ n ∧ factorialDigit Real.pi n ≠ (n : ℤ) - 2) ∧
    (Irrational (Real.exp 1 + Real.pi) ↔
      ∀ N₀ : ℕ, ∃ N ≥ N₀, ¬ ((N : ℤ) ∣ platformSeq N)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← not_iff_not, not_irrational_exp_add_pi_iff_ceiling_recurrence]
    push Not
    rfl
  · rw [← not_iff_not, not_irrational_exp_add_pi_iff_factorialDigit]
    push Not
    rfl
  · rw [← not_iff_not, not_irrational_exp_add_pi_iff_platform_dvd]
    push Not
    rfl

end DivisibilityPlatform

end Papers.arxiv_2606_17303

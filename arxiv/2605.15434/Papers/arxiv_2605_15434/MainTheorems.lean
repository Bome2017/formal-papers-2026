module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.SignDecomposition
public import Papers.arxiv_2605_15434.MainTermAsymptotics
public import Papers.arxiv_2605_15434.DifferenceMainTerm
public import Papers.arxiv_2605_15434.GeneralErrorBounds
public import Papers.arxiv_2605_15434.SingularSeries
public import Papers.arxiv_2605_15434.DilogarithmFormulae

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Asymptotic Theorems for the Quadratic Determinant Equation

This module assembles the local-to-global singular series and Archimedean density evaluations,
the additive-type and difference-type progression main-term asymptotics, and the Kloosterman and
Ramanujan sawtooth error bounds to establish all main results of Chapman and Mudgal's paper
*Counting solutions to the quadratic determinant equation* (`arXiv:2605.15434v1`), under standard
Lean axioms.

## Main declarations

- `singularSeries_and_sigmaInf_eq`: combined singular-series and orthant-sum formula
  $\mathfrak{S}_h = \zeta(2)^{-1} \sum_{d \mid h} d^{-1}$ and
  $\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$.
- `abs_solCount_sub_mainTerm_le`, `solCount_asymptotic`: existence of $\sigma_\infty(h / N^2)$ and
  $\mathfrak{S}_h$ together with the uniform $O_\varepsilon(N^{3/2 + \varepsilon})$ asymptotic
  formula for $T(h, N)$.
- `abs_solCount_sub_shifted_mainTerm_le`, `solCount_shift_asymptotic`: shifted-parameter asymptotic
  formula $T(h, N) = \sigma_\infty(\lambda) \zeta(2)^{-1} (\sum_{d \mid h} d^{-1}) N^2 +
  O_\varepsilon(N^{3/2 + \varepsilon} + N^\varepsilon |\Delta|)$ for $\lambda \in [0, 2)$ and
  $\Delta = h - \lambda N^2$.
- `abs_solCount_near_sq_sub_le`: square-root cancellation asymptotic formula
  $T(h, N) = (8 \zeta(2)^{-1} - 4) (\sum_{d \mid h} d^{-1}) N^2 +
  O_\varepsilon(N^{1 + \varepsilon} + N^\varepsilon |h - N^2|)$ for $1 \le h \le 2 N^2$.
- `abs_quadDetError_le`: near-square bound $E(h, N) \ll_\varepsilon N^{1 + \varepsilon}$ whenever
  $h = N^2 + O(N)$.
- `solCount_one_one`, `near_sq_intended_domain_witness`: concrete non-vacuity checks on genuine
  quadruples and prime-power parameters in the $h = N^2 + O(N)$ regime.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 1 (`\ref{thm1.1}`, `\ref{cor1.2}`, `\ref{thm1.3}`, `\ref{cor1.4}`, `\ref{prop1.5}`,
  `\eqref{eqn1.4}`): `solCount_asymptotic`, `abs_solCount_sub_mainTerm_le`,
  `solCount_shift_asymptotic`, `abs_solCount_sub_shifted_mainTerm_le`,
  `abs_solCount_near_sq_sub_le`, `abs_quadDetError_le`, `singularSeries_and_sigmaInf_eq`.
- Section 7 (`\ref{sec7}`, `\eqref{eqn7.2}`): proof of `\ref{thm1.1}` and `\ref{cor1.2}`.
- Section 8 (`\ref{sec8}`): proof of `\ref{thm1.3}` and `\ref{cor1.4}`.
-/

public section

namespace Papers.arxiv_2605_15434

open Filter Set
open scoped BigOperators Topology

/-! ### Auxiliary Divisor-Sum and Logarithmic Growth Estimates -/

private lemma reciprocalDivisorSum_le_card_divisors (h : ℕ) :
    Nat.reciprocalDivisorSum h ≤ (h.divisors.card : ℝ) := by
  rw [Nat.reciprocalDivisorSum_def]
  calc ∑ d ∈ h.divisors, (d : ℝ)⁻¹
      ≤ ∑ _d ∈ h.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    _ = (h.divisors.card : ℝ) := by simp

private lemma reciprocalDivisorSum_le_self (h : ℕ) :
    Nat.reciprocalDivisorSum h ≤ (h : ℝ) :=
  (reciprocalDivisorSum_le_card_divisors h).trans
    (by exact_mod_cast Nat.card_divisors_le_self h)

private lemma log_sq_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 ≤ C * x ^ δ := by
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  refine ⟨(η⁻¹) ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ η⁻¹ * x ^ η := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)
    rw [Real.log_rpow hx_pos] at h1
    exact ((le_div_iff₀' hη).mpr (by linarith)).trans_eq (div_eq_inv_mul _ _)
  calc (Real.log x) ^ 2 ≤ (η⁻¹ * x ^ η) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2
    _ = (η⁻¹) ^ 2 * x ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ η) 2, ← Real.rpow_mul hx_pos.le]
        congr 1; dsimp [η]; ring

private lemma log_sq_mul_reciprocalDivisorSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
      (Real.log N) ^ 2 * Nat.reciprocalDivisorSum h ≤ C * (N : ℝ) ^ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C₁, hC₁, hlog⟩ := log_sq_le_rpow hε2
  set C₂ : ℝ := Nat.divisorRpowBoundConst (ε / 4) * (2 : ℝ) ^ (ε / 4)
  have hC₂_pos : 0 < C₂ := by
    have := Nat.divisorRpowBoundConst_pos hε4; positivity
  refine ⟨C₁ * C₂, by positivity, fun h N _ hN hhN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hrec : Nat.reciprocalDivisorSum h ≤ C₂ * (N : ℝ) ^ (ε / 2) := by
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε4 h
    have hh_le : (h : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hhN
    have hrpow : (h : ℝ) ^ (ε / 4) ≤ (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
      calc (h : ℝ) ^ (ε / 4)
          ≤ (2 * (N : ℝ) ^ 2) ^ (ε / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg h) hh_le hε4.le
        _ = (2 : ℝ) ^ (ε / 4) * ((N : ℝ) ^ (2 : ℕ)) ^ (ε / 4) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ = (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num; ring
    calc Nat.reciprocalDivisorSum h
        ≤ (h.divisors.card : ℝ) := reciprocalDivisorSum_le_card_divisors h
      _ ≤ Nat.divisorRpowBoundConst (ε / 4) * (h : ℝ) ^ (ε / 4) := htau
      _ ≤ Nat.divisorRpowBoundConst (ε / 4) * ((2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hrpow (Nat.divisorRpowBoundConst_pos hε4).le
      _ = C₂ * (N : ℝ) ^ (ε / 2) := by dsimp [C₂]; ring
  calc (Real.log N) ^ 2 * Nat.reciprocalDivisorSum h
      ≤ (C₁ * (N : ℝ) ^ (ε / 2)) * (C₂ * (N : ℝ) ^ (ε / 2)) :=
        mul_le_mul (hlog N hN1) hrec (Nat.reciprocalDivisorSum_nonneg h) (by positivity)
    _ = (C₁ * C₂) * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
    _ = (C₁ * C₂) * (N : ℝ) ^ ε := by
        rw [← Real.rpow_add hN_pos, add_halves]

private lemma one_le_re_riemannZeta_two : 1 ≤ (riemannZeta 2).re := by
  rw [re_riemannZeta_two]
  nlinarith [Real.pi_gt_three]

/-! ### Proposition 1.5 Combined Identity -/

/-- Singular series and Archimedean orthant-sum formulas:
for $h \ge 1$ and $\lambda > 0$, $\mathfrak{S}_h = \zeta(2)^{-1} \sum_{d \mid h} d^{-1}$ and
$\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$. -/
theorem singularSeries_and_sigmaInf_eq {h : ℕ} (hh : 1 ≤ h) {lam : ℝ} (hlam : 0 < lam) :
    singularSeries (h : ℤ) = (riemannZeta 2).re⁻¹ * Nat.reciprocalDivisorSum h ∧
      sigmaInf lam = 4 * addRealDensity lam + 8 * diffRealDensity lam :=
  ⟨singularSeries_eq h hh, sigmaInf_eq_four_add_eight hlam.le⟩

/-! ### Section 7: Proof of Theorem 1.1 and Corollary 1.2 -/

/-- Quantitative asymptotic formula for $T(h, N)$: for every $\varepsilon > 0$,
there exists $C > 0$ such that for all $h, N \ge 1$,
$|T(h, N) - \sigma_\infty(h / N^2)\,\mathfrak{S}_h\,N^2| \le C N^{3/2 + \varepsilon}$. -/
theorem abs_solCount_sub_mainTerm_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
        |(solCount h N : ℝ) -
            sigmaInf ((h : ℝ) / (N : ℝ) ^ 2) * singularSeries h * (N : ℝ) ^ 2| ≤
          C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hsign⟩ := abs_solCount_sub_four_add_eight_diff_le ε hε
  obtain ⟨C₂, hC₂, hadd_m⟩ := abs_addSolCount_sub_main_add_error_le ε hε
  obtain ⟨C₃, hC₃, hdiff_m⟩ := abs_diffSolCount_sub_main_add_error_le ε hε
  obtain ⟨C₄, hC₄, hadd_e⟩ := abs_addErrorTerm_le ε hε
  obtain ⟨C₅, hC₅, hdiff_e⟩ := abs_diffErrorTerm_le ε hε
  set C : ℝ := C₁ + 4 * C₂ + 8 * C₃ + 4 * C₄ + 8 * C₅
  refine ⟨C, by positivity, fun h N hh hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hh_hi : 2 * N ^ 2 < h
  · have hsol0 : solCount (h : ℤ) N = 0 :=
      solCount_eq_zero_of_two_mul_sq_lt (by exact_mod_cast hh_hi)
    have hlam2 : 2 ≤ |(h : ℝ) / (N : ℝ) ^ 2| := by
      have hdiv : 2 ≤ (h : ℝ) / (N : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : (2 * (N : ℝ) ^ 2) < (h : ℝ) := by exact_mod_cast hh_hi
        linarith
      exact hdiv.trans (le_abs_self _)
    rw [hsol0, Nat.cast_zero, sigmaInf_eq_zero_of_two_le hlam2, zero_mul, zero_mul, sub_self,
      abs_zero]
    positivity
  · push Not at hh_hi
    have hpow_le : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    set lam : ℝ := (h : ℝ) / (N : ℝ) ^ 2
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
    have hmain_id :
        sigmaInf lam * singularSeries (h : ℤ) * (N : ℝ) ^ 2 =
          4 * (addRealDensity lam / (riemannZeta 2).re * (N : ℝ) ^ 2 *
            Nat.reciprocalDivisorSum h) +
          8 * (diffRealDensity lam / (riemannZeta 2).re * (N : ℝ) ^ 2 *
            Nat.reciprocalDivisorSum h) := by
      rw [sigmaInf_eq_four_add_eight hlam_nn, singularSeries_eq h hh, div_eq_mul_inv,
        div_eq_mul_inv]
      ring
    rw [hmain_id]
    have b1 := (hsign h N hh hN).trans (mul_le_mul_of_nonneg_left hpow_le hC₁.le)
    have b2 := (hadd_m h N hh hN hh_hi).trans (mul_le_mul_of_nonneg_left hpow_le hC₂.le)
    have b3 := (hdiff_m h N hh hN hh_hi).trans (mul_le_mul_of_nonneg_left hpow_le hC₃.le)
    have b4 := hadd_e (h : ℤ) (by exact_mod_cast hh) N hN
    have b5 := hdiff_e (h : ℤ) (by exact_mod_cast hh) N hN
    set M_add := addRealDensity lam / (riemannZeta 2).re * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h
    set M_diff := diffRealDensity lam / (riemannZeta 2).re * (N : ℝ) ^ 2 *
      Nat.reciprocalDivisorSum h
    have hdecomp :
        (solCount h N : ℝ) - (4 * M_add + 8 * M_diff) =
          ((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
            4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)) +
            8 * ((diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)) +
            4 * addErrorTerm h N + 8 * diffErrorTerm h N := by ring
    rw [hdecomp]
    have htri :
        |((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
            4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)) +
            8 * ((diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)) +
            4 * addErrorTerm h N + 8 * diffErrorTerm h N| ≤
          |(solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))| +
            4 * |(addSolCount h N : ℝ) - (M_add + addErrorTerm h N)| +
            8 * |(diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)| +
            4 * |addErrorTerm h N| + 8 * |diffErrorTerm h N| := by
      have t1 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)) +
          8 * ((diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)) + 4 * addErrorTerm h N)
        (8 * diffErrorTerm h N)
      have t2 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)) +
          8 * ((diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)))
        (4 * addErrorTerm h N)
      have t3 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)))
        (8 * ((diffSolCount h N : ℝ) - (M_diff + diffErrorTerm h N)))
      have t4 := abs_add_le
        ((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ)))
        (4 * ((addSolCount h N : ℝ) - (M_add + addErrorTerm h N)))
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)] at t1 t2 t3 t4
      linarith
    calc _ ≤ _ := htri
      _ ≤ C₁ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) + 4 * (C₂ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) +
            8 * (C₃ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) + 4 * (C₄ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) +
            8 * (C₅ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by linarith
      _ = C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by dsimp [C]; ring

/-- Local-to-global density convergence and asymptotic formula for $T(h, N)$: for all
$h, N \ge 1$, the Archimedean density
limit $\sigma_\infty(h / N^2)$, every $p$-adic density limit $\sigma_p(h)$, and the singular series
Euler product $\mathfrak{S}_h = \prod_p \sigma_p(h)$ converge, and
$T(h, N) = \sigma_\infty(h / N^2)\,\mathfrak{S}_h\,N^2 + O_\varepsilon(N^{3/2 + \varepsilon})$. -/
theorem solCount_asymptotic :
    (∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
      Tendsto (sigmaInfApprox ((h : ℝ) / (N : ℝ) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sigmaInf ((h : ℝ) / (N : ℝ) ^ 2))) ∧
      (∀ p : Nat.Primes,
        Tendsto
          (fun k : ℕ ↦ (pAdicQuadDetCount (p : ℕ) k h : ℝ) / ((p : ℕ) : ℝ) ^ (3 * k))
          atTop (nhds (sigmaP (p : ℕ) h))) ∧
      HasProd (fun p : Nat.Primes ↦ sigmaP (p : ℕ) h) (singularSeries h)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
        |(solCount h N : ℝ) -
            sigmaInf ((h : ℝ) / (N : ℝ) ^ 2) * singularSeries h * (N : ℝ) ^ 2| ≤
          C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) :=
  ⟨fun h N hh _ ↦ ⟨tendsto_sigmaInfApprox _,
      fun p ↦ tendsto_pAdicQuadDetCount p.prop (by exact_mod_cast (by omega : h ≠ 0)),
      hasProd_singularSeries_self h hh⟩,
    abs_solCount_sub_mainTerm_le⟩

/-- Uniform shifted-density asymptotic formula: for every $\varepsilon > 0$,
$\lambda \in [0, 2)$, $N \ge 1$, and $1 \le h \le 2 N^2$, writing $\Delta = h - \lambda N^2$,
$|T(h, N) - \sigma_\infty(\lambda)\,\zeta(2)^{-1}\,(\sum_{d \mid h} d^{-1})\,N^2| \ll_\varepsilon
N^{3/2 + \varepsilon} + N^\varepsilon |\Delta|$. -/
theorem abs_solCount_sub_shifted_mainTerm_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
        ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
          |(solCount h N : ℝ) -
              sigmaInf lam * (1 / (riemannZeta 2).re) *
                Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2| ≤
            C * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) +
              (N : ℝ) ^ ε * |(h : ℝ) - lam * (N : ℝ) ^ 2|) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hthm1⟩ := abs_solCount_sub_mainTerm_le ε hε
  obtain ⟨C₂, hC₂, hshift⟩ := abs_sigmaInf_sub_le_of_real
  obtain ⟨C₃, hC₃, hlogrec⟩ := log_sq_mul_reciprocalDivisorSum_le hε
  set C : ℝ := max 200 (C₁ + C₂ * C₃)
  refine ⟨C, by positivity, fun lam hlam h N hh hN hhN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hzeta_ge1 : 1 ≤ (riemannZeta 2).re := one_le_re_riemannZeta_two
  have hzeta_inv_le : 1 / (riemannZeta 2).re ≤ 1 := div_le_one_of_le₀ hzeta_ge1 (by positivity)
  set Δ : ℝ := (h : ℝ) - lam * (N : ℝ) ^ 2
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hh2 : h ≤ 2 := by simpa using hhN
    have hsol_le : (solCount h 1 : ℝ) ≤ 81 := by
      rw [solCount_def]
      have hcard : ((Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1 ×ˢ
          Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).filter
            (fun x ↦ quadDet x = (h : ℤ))).card ≤ 81 :=
        (Finset.card_filter_le _ _).trans_eq (by decide)
      exact_mod_cast hcard
    have hrec_le : Nat.reciprocalDivisorSum h ≤ 2 :=
      (reciprocalDivisorSum_le_self h).trans (by exact_mod_cast hh2)
    have hsig_le : sigmaInf lam ≤ 48 := sigmaInf_le_fortyeight lam
    have hsig_nn : 0 ≤ sigmaInf lam := sigmaInf_nonneg lam
    have hmain_nn : 0 ≤ sigmaInf lam * (1 / (riemannZeta 2).re) *
        Nat.reciprocalDivisorSum h * (1 : ℝ) ^ 2 := by
      have := Nat.reciprocalDivisorSum_nonneg h; positivity
    have hmain_le : sigmaInf lam * (1 / (riemannZeta 2).re) *
        Nat.reciprocalDivisorSum h * (1 : ℝ) ^ 2 ≤ 96 := by
      rw [one_pow, mul_one]
      have h1 : sigmaInf lam * (1 / (riemannZeta 2).re) ≤ 48 * 1 :=
        mul_le_mul hsig_le hzeta_inv_le (by positivity) (by norm_num)
      nlinarith [Nat.reciprocalDivisorSum_nonneg h]
    have hlhs : |(solCount h 1 : ℝ) - sigmaInf lam * (1 / (riemannZeta 2).re) *
        Nat.reciprocalDivisorSum h * (1 : ℝ) ^ 2| ≤ 177 := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (solCount h 1)]
    have hC200 : (200 : ℝ) ≤ C := le_max_left _ _
    simp only [Nat.cast_one, Real.one_rpow]
    nlinarith [abs_nonneg Δ]
  · have hN_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have hlam_add : lam + Δ / (N : ℝ) ^ 2 = (h : ℝ) / (N : ℝ) ^ 2 := by
      dsimp [Δ]; field_simp [hN_ne]; ring
    have hΔ_le : |Δ| ≤ 2 * (N : ℝ) ^ 2 := by
      have hh_real : (0 : ℝ) ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * (N : ℝ) ^ 2 :=
        ⟨Nat.cast_nonneg h, by exact_mod_cast hhN⟩
      have hlam_sq : 0 ≤ lam * (N : ℝ) ^ 2 ∧ lam * (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 :=
        ⟨mul_nonneg hlam.1 (by positivity),
          mul_le_mul_of_nonneg_right hlam.2.le (by positivity)⟩
      dsimp [Δ]; rw [abs_le]; constructor <;> linarith
    have b_thm1 := hthm1 h N hh hN
    rw [singularSeries_eq h hh, ← one_div] at b_thm1
    have hdiff_sig :
        |sigmaInf ((h : ℝ) / (N : ℝ) ^ 2) * ((1 / (riemannZeta 2).re) *
            Nat.reciprocalDivisorSum h) * (N : ℝ) ^ 2 -
          sigmaInf lam * (1 / (riemannZeta 2).re) *
            Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2| ≤
          (C₂ * C₃) * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ|) := by
      have hfactor :
          sigmaInf ((h : ℝ) / (N : ℝ) ^ 2) * ((1 / (riemannZeta 2).re) *
              Nat.reciprocalDivisorSum h) * (N : ℝ) ^ 2 -
            sigmaInf lam * (1 / (riemannZeta 2).re) *
              Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 =
            (sigmaInf (lam + Δ / (N : ℝ) ^ 2) - sigmaInf lam) *
              (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
        rw [hlam_add]; ring
      rw [hfactor, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (riemannZeta 2).re),
        abs_of_nonneg (Nat.reciprocalDivisorSum_nonneg h),
        abs_of_nonneg (sq_nonneg (N : ℝ))]
      have hs := hshift N hN2 lam Δ hΔ_le
      have hlr := hlogrec h N hh hN hhN
      have hstep1 :
          |sigmaInf (lam + Δ / (N : ℝ) ^ 2) - sigmaInf lam| *
              (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 ≤
            C₂ * (|Δ| + 1) * ((Real.log N) ^ 2 * Nat.reciprocalDivisorSum h) := by
        calc |sigmaInf (lam + Δ / (N : ℝ) ^ 2) - sigmaInf lam| *
              (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2
            ≤ (C₂ * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2)) * 1 *
                Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
              have hrec_nn := Nat.reciprocalDivisorSum_nonneg h
              gcongr
          _ = C₂ * (|Δ| + 1) * ((Real.log N) ^ 2 * Nat.reciprocalDivisorSum h) := by
              field_simp [hN_ne]
      have hpow_le : (N : ℝ) ^ ε ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc _ ≤ C₂ * (|Δ| + 1) * ((Real.log N) ^ 2 * Nat.reciprocalDivisorSum h) := hstep1
        _ ≤ C₂ * (|Δ| + 1) * (C₃ * (N : ℝ) ^ ε) := by
            have := abs_nonneg Δ; gcongr
        _ = (C₂ * C₃) * ((N : ℝ) ^ ε + (N : ℝ) ^ ε * |Δ|) := by ring
        _ ≤ (C₂ * C₃) * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ|) := by gcongr
    have htri := abs_sub_le (solCount h N : ℝ)
      (sigmaInf ((h : ℝ) / (N : ℝ) ^ 2) * ((1 / (riemannZeta 2).re) *
        Nat.reciprocalDivisorSum h) * (N : ℝ) ^ 2)
      (sigmaInf lam * (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2)
    have hC_ge : C₁ + C₂ * C₃ ≤ C := le_max_right _ _
    have hrhs_nn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ| := by positivity
    calc |(solCount h N : ℝ) - sigmaInf lam * (1 / (riemannZeta 2).re) *
            Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2|
        ≤ C₁ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) +
            (C₂ * C₃) * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ|) := by
          linarith
      _ ≤ (C₁ + C₂ * C₃) * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ|) := by
          nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε) (abs_nonneg Δ)]
      _ ≤ C * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) + (N : ℝ) ^ ε * |Δ|) :=
          mul_le_mul_of_nonneg_right hC_ge hrhs_nn

/-- Positivity and boundedness of $\sigma_\infty(\lambda)$ on $[0, 2)$ with shifted-density
asymptotic formula: for $\lambda \in [0, 2)$,
$0 < \sigma_\infty(\lambda) \ll 1$, and there exists $C_\lambda > 0$ such that for all
$N \ge C_\lambda$ and $1 \le h \le 2 N^2$, writing $\Delta = h - \lambda N^2$,
$T(h, N) = \sigma_\infty(\lambda)\,\zeta(2)^{-1}\,(\sum_{d \mid h} d^{-1})\,N^2 +
O_\varepsilon(N^{3/2 + \varepsilon} + N^\varepsilon |\Delta|)$. -/
theorem solCount_shift_asymptotic :
    (∃ B : ℝ, 0 < B ∧ ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      0 < sigmaInf lam ∧ sigmaInf lam ≤ B) ∧
    (∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      ∃ C_lam : ℝ, 0 < C_lam ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ h N : ℕ, C_lam ≤ (N : ℝ) → 1 ≤ h → h ≤ 2 * N ^ 2 →
            |(solCount h N : ℝ) -
                sigmaInf lam * (1 / (riemannZeta 2).re) *
                  Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2| ≤
              C * ((N : ℝ) ^ ((3 : ℝ) / 2 + ε) +
                (N : ℝ) ^ ε * |(h : ℝ) - lam * (N : ℝ) ^ 2|)) := by
  refine ⟨⟨48, by norm_num, fun lam hlam ↦ sigmaInf_pos_and_le hlam⟩,
    fun lam hlam ↦ ⟨1, zero_lt_one, ?_⟩⟩
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := abs_solCount_sub_shifted_mainTerm_le ε hε
  exact ⟨C, hC, fun h N hN hh hhN ↦ hbound lam hlam h N hh (by exact_mod_cast hN) hhN⟩

/-! ### Section 8: Proof of Theorem 1.3 and Corollary 1.4 -/

/-- Near-square asymptotic formula with square-root cancellation: for every
$\varepsilon > 0$, there exists $C > 0$ such that for all $h, N \ge 1$ with $h \le 2 N^2$, writing
$\Delta = h - N^2$,
$|T(h, N) - (8 \zeta(2)^{-1} - 4) (\sum_{d \mid h} d^{-1}) N^2| \le
C (N^{1 + \varepsilon} + N^\varepsilon |\Delta|)$. -/
theorem abs_solCount_near_sq_sub_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |(solCount h N : ℝ) -
            (8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2| ≤
          C * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hsign⟩ := abs_solCount_sub_four_add_eight_diff_le ε hε
  obtain ⟨C₂, hC₂, hdiff_cnt⟩ := diffSolCount_near_sq_le ε hε
  obtain ⟨C₃, hC₃, hadd_m⟩ := abs_addSolCount_sub_main_add_error_le ε hε
  obtain ⟨C₄, hC₄, hadd_e⟩ := abs_addErrorTerm_near_sq_le ε hε
  obtain ⟨C₅, hC₅, hshiftJ⟩ := abs_addRealDensity_shift_le
  obtain ⟨C₆, hC₆, hlogrec⟩ := log_sq_mul_reciprocalDivisorSum_le hε
  set C : ℝ := max 100 (C₁ + 8 * C₂ + 4 * C₃ + 4 * C₄ + 4 * C₅ * C₆)
  refine ⟨C, by positivity, fun h N hh hN hhN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hzeta_pos : 0 < (riemannZeta 2).re := re_riemannZeta_two_pos
  have hzeta_ge1 : 1 ≤ (riemannZeta 2).re := one_le_re_riemannZeta_two
  set Δ : ℝ := (h : ℝ) - (N : ℝ) ^ 2
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hh2 : h ≤ 2 := by simpa using hhN
    have hsol_le : (solCount h 1 : ℝ) ≤ 81 := by
      rw [solCount_def]
      have hcard : ((Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1 ×ˢ
          Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).filter
            (fun x ↦ quadDet x = (h : ℤ))).card ≤ 81 :=
        (Finset.card_filter_le _ _).trans_eq (by decide)
      exact_mod_cast hcard
    have hrec_le : Nat.reciprocalDivisorSum h ≤ 2 :=
      (reciprocalDivisorSum_le_self h).trans (by exact_mod_cast hh2)
    have hcoef_le : |8 / (riemannZeta 2).re - 4| ≤ 8 := by
      have h8 : 0 ≤ 8 / (riemannZeta 2).re ∧ 8 / (riemannZeta 2).re ≤ 8 :=
        ⟨by positivity, div_le_self (by norm_num) hzeta_ge1⟩
      rw [abs_le]; constructor <;> linarith
    have hmain_abs : |(8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (1 : ℝ) ^ 2| ≤
        16 := by
      rw [one_pow, mul_one, abs_mul, abs_of_nonneg (Nat.reciprocalDivisorSum_nonneg h)]
      nlinarith [Nat.reciprocalDivisorSum_nonneg h]
    have hlhs : |(solCount h 1 : ℝ) -
        (8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (1 : ℝ) ^ 2| ≤ 97 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    have hC100 : (100 : ℝ) ≤ C := le_max_left _ _
    simp only [Nat.cast_one, Real.one_rpow]
    nlinarith [abs_nonneg Δ]
  · have hN_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have h1_add : 1 + Δ / (N : ℝ) ^ 2 = (h : ℝ) / (N : ℝ) ^ 2 := by
      dsimp [Δ]; field_simp [hN_ne]; ring
    have hΔ_le : |Δ| ≤ 2 * (N : ℝ) ^ 2 := by
      have hh_real : (0 : ℝ) ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * (N : ℝ) ^ 2 :=
        ⟨Nat.cast_nonneg h, by exact_mod_cast hhN⟩
      dsimp [Δ]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (N : ℝ)]
    have hJ1_eq :
        4 * (addRealDensity 1 / (riemannZeta 2).re * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h) =
          (8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
      rw [addRealDensity_one]
      field_simp [hzeta_pos.ne']
      ring
    rw [← hJ1_eq]
    have hpow_le : (N : ℝ) ^ ε ≤ (N : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have b1 := hsign h N hh hN
    have b2_raw := hdiff_cnt h N hh hN hhN
    have b2 : |(diffSolCount h N : ℝ)| ≤
        C₂ * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |Δ|) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      calc (diffSolCount h N : ℝ)
          ≤ C₂ * (N : ℝ) ^ ε * (1 + |Δ|) := b2_raw
        _ = C₂ * ((N : ℝ) ^ ε + (N : ℝ) ^ ε * |Δ|) := by ring
        _ ≤ C₂ * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |Δ|) := by gcongr
    have b3 := hadd_m h N hh hN hhN
    have b4 := hadd_e h N hh hN hhN
    set M_h := addRealDensity ((h : ℝ) / (N : ℝ) ^ 2) / (riemannZeta 2).re *
      (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h
    set M_1 := addRealDensity 1 / (riemannZeta 2).re *
      (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h
    have b5 : |4 * M_h - 4 * M_1| ≤
        (4 * C₅ * C₆) * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |Δ|) := by
      have hfac : 4 * M_h - 4 * M_1 =
          4 * (addRealDensity (1 + Δ / (N : ℝ) ^ 2) - addRealDensity 1) *
            (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
        dsimp [M_h, M_1]; rw [h1_add]; ring
      rw [hfac, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (riemannZeta 2).re),
        abs_of_nonneg (Nat.reciprocalDivisorSum_nonneg h),
        abs_of_nonneg (sq_nonneg (N : ℝ))]
      have hs := hshiftJ N hN2 1 Δ hΔ_le
      have hlr := hlogrec h N hh hN hhN
      have hzeta_inv_le : 1 / (riemannZeta 2).re ≤ 1 := div_le_one_of_le₀ hzeta_ge1 (by positivity)
      calc 4 * |addRealDensity (1 + Δ / (N : ℝ) ^ 2) - addRealDensity 1| *
              (1 / (riemannZeta 2).re) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2
          ≤ 4 * (C₅ * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2)) * 1 *
              Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
            have := Nat.reciprocalDivisorSum_nonneg h; gcongr
        _ = 4 * C₅ * (|Δ| + 1) * ((Real.log N) ^ 2 * Nat.reciprocalDivisorSum h) := by
            field_simp [hN_ne]
        _ ≤ 4 * C₅ * (|Δ| + 1) * (C₆ * (N : ℝ) ^ ε) := by
            have := abs_nonneg Δ; gcongr
        _ = (4 * C₅ * C₆) * ((N : ℝ) ^ ε + (N : ℝ) ^ ε * |Δ|) := by ring
        _ ≤ (4 * C₅ * C₆) * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |Δ|) := by gcongr
    have hdecomp :
        (solCount h N : ℝ) - 4 * M_1 =
          ((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
            8 * (diffSolCount h N : ℝ) +
            4 * ((addSolCount h N : ℝ) - (M_h + addErrorTerm h N)) +
            4 * addErrorTerm h N + (4 * M_h - 4 * M_1) := by ring
    rw [hdecomp]
    have htri :
        |((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
            8 * (diffSolCount h N : ℝ) +
            4 * ((addSolCount h N : ℝ) - (M_h + addErrorTerm h N)) +
            4 * addErrorTerm h N + (4 * M_h - 4 * M_1)| ≤
          |(solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))| +
            8 * |(diffSolCount h N : ℝ)| +
            4 * |(addSolCount h N : ℝ) - (M_h + addErrorTerm h N)| +
            4 * |addErrorTerm h N| + |4 * M_h - 4 * M_1| := by
      have t1 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          8 * (diffSolCount h N : ℝ) +
          4 * ((addSolCount h N : ℝ) - (M_h + addErrorTerm h N)) + 4 * addErrorTerm h N)
        (4 * M_h - 4 * M_1)
      have t2 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          8 * (diffSolCount h N : ℝ) +
          4 * ((addSolCount h N : ℝ) - (M_h + addErrorTerm h N)))
        (4 * addErrorTerm h N)
      have t3 := abs_add_le
        (((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))) +
          8 * (diffSolCount h N : ℝ))
        (4 * ((addSolCount h N : ℝ) - (M_h + addErrorTerm h N)))
      have t4 := abs_add_le
        ((solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ)))
        (8 * (diffSolCount h N : ℝ))
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)] at t1 t2 t3 t4
      linarith
    set R : ℝ := (N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |Δ|
    have hR_ge : (N : ℝ) ^ (1 + ε) ≤ R := by
      dsimp [R]; linarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε) (abs_nonneg Δ)]
    have hC_ge : C₁ + 8 * C₂ + 4 * C₃ + 4 * C₄ + 4 * C₅ * C₆ ≤ C := le_max_right _ _
    have hR_nn : 0 ≤ R := by positivity
    calc _ ≤ _ := htri
      _ ≤ C₁ * R + 8 * (C₂ * R) + 4 * (C₃ * R) + 4 * (C₄ * R) + (4 * C₅ * C₆) * R := by
          nlinarith [b1, b2, b3, b4, b5, hR_ge]
      _ = (C₁ + 8 * C₂ + 4 * C₃ + 4 * C₄ + 4 * C₅ * C₆) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right hC_ge hR_nn

/-- Near-square error bound: for all $A \ge 0$ and $\varepsilon > 0$, there exists
$C > 0$ such that for all $h, N \ge 1$ satisfying $|h - N^2| \le A N$,
$|E(h, N)| \le C N^{1 + \varepsilon}$. -/
theorem abs_quadDetError_le :
    ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → |(h : ℝ) - (N : ℝ) ^ 2| ≤ A * (N : ℝ) →
        |quadDetError h N| ≤ C * (N : ℝ) ^ (1 + ε) := by
  intro A ε hA hε
  obtain ⟨C₀, hC₀, hthm3⟩ := abs_solCount_near_sq_sub_le ε hε
  set C : ℝ := max (C₀ * (1 + A)) (16 * A ^ 4 + 1)
  refine ⟨C, by positivity, fun h N hh hN hΔA ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have herr_eq :
      quadDetError h N =
        (solCount h N : ℝ) -
          (8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 := by
    rw [quadDetError_def, div_eq_mul_inv]; ring
  rw [herr_eq]
  by_cases hh_le : h ≤ 2 * N ^ 2
  · have hb := hthm3 h N hh hN hh_le
    have hmul : (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2| ≤ A * (N : ℝ) ^ (1 + ε) := by
      calc (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|
          ≤ (N : ℝ) ^ ε * (A * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hΔA (Real.rpow_nonneg hN_pos.le ε)
        _ = A * ((N : ℝ) ^ ε * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = A * (N : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hN_pos, add_comm]
    have hC_ge : C₀ * (1 + A) ≤ C := le_max_left _ _
    calc |(solCount h N : ℝ) -
            (8 / (riemannZeta 2).re - 4) * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2|
        ≤ C₀ * ((N : ℝ) ^ (1 + ε) + A * (N : ℝ) ^ (1 + ε)) := by nlinarith
      _ = (C₀ * (1 + A)) * (N : ℝ) ^ (1 + ε) := by ring
      _ ≤ C * (N : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · push Not at hh_le
    have hsol0 : solCount (h : ℤ) N = 0 :=
      solCount_eq_zero_of_two_mul_sq_lt (by exact_mod_cast hh_le)
    have hh_gt : 2 * (N : ℝ) ^ 2 < (h : ℝ) := by exact_mod_cast hh_le
    have hN_sq_lt : (N : ℝ) ^ 2 < A * (N : ℝ) := by
      have h1 : (N : ℝ) ^ 2 < (h : ℝ) - (N : ℝ) ^ 2 := by linarith
      exact h1.trans_le (le_trans (le_abs_self _) hΔA)
    have hN_lt_A : (N : ℝ) < A := by nlinarith
    have hA1 : 1 ≤ A := hN1.trans hN_lt_A.le
    have hh_le_A : (h : ℝ) ≤ 2 * A ^ 2 := by
      have h1 : (h : ℝ) - (N : ℝ) ^ 2 ≤ A * (N : ℝ) := (le_abs_self _).trans hΔA
      nlinarith
    have hrec_le : Nat.reciprocalDivisorSum h ≤ 2 * A ^ 2 :=
      (reciprocalDivisorSum_le_self h).trans hh_le_A
    have hcoef_le : |8 / (riemannZeta 2).re - 4| ≤ 8 := by
      have hzeta_ge1 : 1 ≤ (riemannZeta 2).re := one_le_re_riemannZeta_two
      have h8 : 0 ≤ 8 / (riemannZeta 2).re ∧ 8 / (riemannZeta 2).re ≤ 8 :=
        ⟨by positivity, div_le_self (by norm_num) hzeta_ge1⟩
      rw [abs_le]; constructor <;> linarith
    rw [hsol0, Nat.cast_zero, zero_sub, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (Nat.reciprocalDivisorSum_nonneg h),
      abs_of_nonneg (sq_nonneg (N : ℝ))]
    have hprod_le : |8 / (riemannZeta 2).re - 4| * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2 ≤
        16 * A ^ 4 := by
      have hN2_le : (N : ℝ) ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith) hN_lt_A.le
      have h1 : |8 / (riemannZeta 2).re - 4| * Nat.reciprocalDivisorSum h ≤ 8 * (2 * A ^ 2) :=
        mul_le_mul hcoef_le hrec_le (Nat.reciprocalDivisorSum_nonneg h) (by norm_num)
      calc |8 / (riemannZeta 2).re - 4| * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2
          ≤ (8 * (2 * A ^ 2)) * A ^ 2 :=
            mul_le_mul h1 hN2_le (sq_nonneg _) (by positivity)
        _ = 16 * A ^ 4 := by ring
    have h1_pow : 1 ≤ (N : ℝ) ^ (1 + ε) := Real.one_le_rpow hN1 (by positivity)
    have hC_ge : 16 * A ^ 4 + 1 ≤ C := le_max_right _ _
    calc |8 / (riemannZeta 2).re - 4| * Nat.reciprocalDivisorSum h * (N : ℝ) ^ 2
        ≤ (16 * A ^ 4 + 1) * 1 := by linarith
      _ ≤ C * (N : ℝ) ^ (1 + ε) := mul_le_mul hC_ge h1_pow zero_le_one (by positivity)

/-! ### Intended-Domain Non-Vacuity & Benchmark Checks -/

/-- Exact benchmark count $T(1, 1) = 20$ on $[-1, 1]^4 \cap \mathbb{Z}^4$. -/
theorem solCount_one_one : solCount 1 1 = 20 := by decide

/-- Joint non-vacuity check on prime-power parameters $(h, N) = (p^2 + p, p)$ in the
Dhanda--Haynes--Prasala near-square regime $h = N^2 + O(N)$: for every prime $p$, all near-square
asymptotic hypotheses hold simultaneously with positive leading density
and positive solution count. -/
theorem near_sq_intended_domain_witness {p : ℕ} (hp : p.Prime) :
    let h := p ^ 2 + p
    1 ≤ h ∧ 1 ≤ p ∧ h ≤ 2 * p ^ 2 ∧
      |(h : ℝ) - (p : ℝ) ^ 2| ≤ 1 * (p : ℝ) ∧
      0 < sigmaInf 1 ∧ 0 < singularSeries (h : ℤ) ∧ 0 < solCount (h : ℤ) p := by
  have hp2 : 2 ≤ p := hp.two_le
  dsimp only
  refine ⟨by nlinarith, by omega, by nlinarith, ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg p), one_mul]
  · exact (sigmaInf_pos_and_le ⟨zero_le_one, one_lt_two⟩).1
  · rw [singularSeries_eq (p ^ 2 + p) (by nlinarith)]
    exact mul_pos (inv_pos.mpr re_riemannZeta_two_pos)
      (Nat.reciprocalDivisorSum_pos (by nlinarith))
  · rw [solCount_def, Finset.card_pos]
    refine ⟨((p : ℤ), (-1 : ℤ), (p : ℤ), (p : ℤ)), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by omega, le_rfl⟩, ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩
    · rw [quadDet_def]
      push_cast
      ring

/-- Counterexample showing that the simplified orthant identity
$\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$ holds for $\lambda \ge 0$
rather than all $\lambda \in \mathbb{R}$: at $\lambda = -1$,
$J(-1) = K(-1) = 0$ whereas $\sigma_\infty(-1) = \sigma_\infty(1) = 8 - 4\zeta(2) > 0$ via the
$4 J(-\lambda)$ orthants. -/
theorem not_sigmaInf_neg_one_eq_four_add_eight :
    sigmaInf (-1) ≠ 4 * addRealDensity (-1) + 8 * diffRealDensity (-1) := by
  rw [sigmaInf_neg, addRealDensity_eq_zero_of_le_zero (by norm_num),
    diffRealDensity_eq_zero_of_one_le_abs (by norm_num)]
  have hpos : 0 < sigmaInf 1 := (sigmaInf_pos_and_le ⟨zero_le_one, one_lt_two⟩).1
  linarith

end Papers.arxiv_2605_15434

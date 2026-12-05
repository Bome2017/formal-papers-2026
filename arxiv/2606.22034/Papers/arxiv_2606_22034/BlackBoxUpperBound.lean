module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_22034.BlackBoxLowerBound

import Mathlib.Data.Finset.Prod

/-!
# Theorem 1: Collision-Tester Achievability Upper Bound and Minimax Frontier

This module formalizes the sparse-uniformity testing achievability half of Theorem 1 (via the
pairwise coincidence / collision counter and Chebyshev's inequality using Mathlib's
`ProbabilityTheory.variance`), packages the two-sided minimax frontier of Theorem 1, and exhibits
an explicit intended-domain joint non-vacuity witness for EuroMillions $5/50$, from Section 3 of
Faruk Alpay and Levent Sarioglu, *"Auditing Combinatorial Randomness from Finite Transcripts"*
(`arXiv:2606.22034v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22034.sum_sq_pmf_eq`,
  `Papers.arxiv_2606_22034.four_mul_drawTvDist_sq_div_choose_le_sum_sq_sub`,
  `Papers.arxiv_2606_22034.sum_cube_sub_sq_sum_sq_le`: $\ell^2$ collision excess decomposition,
  Cauchy–Schwarz lower bound $4 \, \mathrm{TV}(P, U)^2 / \binom{m}{k} \le s_2 - \binom{m}{k}^{-1}$,
  and elementary $L^3$–$L^2$ moment excess bound $s_3 - s_2^2 \le \Delta / N + \Delta\sqrt{\Delta}$.
* `Papers.arxiv_2606_22034.coincidenceCount`,
  `Papers.arxiv_2606_22034.integral_coincidenceCount`,
  `Papers.arxiv_2606_22034.integral_coincidenceCount_uniformDrawLaw`,
  `Papers.arxiv_2606_22034.le_integral_coincidenceCount_sub_uniform`: pairwise transcript
  coincidence statistic, exact expectation, and $\binom{n}{2} \cdot 4\varepsilon^2 / N$ mean
  separation over $\mathcal{P}_\varepsilon$.
* `Papers.arxiv_2606_22034.variance_coincidenceCount`,
  `Papers.arxiv_2606_22034.variance_coincidenceCount_uniformDrawLaw`: exact variance of
  `coincidenceCount` under arbitrary product laws `transcriptMeasure P n` and under the uniform
  null `uniformDrawLaw`.
* `Papers.arxiv_2606_22034.coincidenceAuditor`,
  `Papers.arxiv_2606_22034.auditUpperBoundConst`,
  `Papers.arxiv_2606_22034.auditUpperBoundConst_pos`,
  `Papers.arxiv_2606_22034.black_box_audit_upper_bound`: deterministic collision-count auditor
  achieving level $\alpha$ and uniform power $1 - \beta$ over $\mathcal{P}_\varepsilon$ at
  $n \ge C_{\mathrm{audit}}(\alpha, \beta) \sqrt{\binom{m}{k}} / \varepsilon^2$.
* `Papers.arxiv_2606_22034.black_box_audit_frontier`: combined Theorem 1 two-sided minimax
  frontier $\Theta_{\alpha,\beta}(\sqrt{\binom{m}{k}} / \varepsilon^2)$ for
  $\alpha, \beta \in (0, 1/2)$.
* `Papers.arxiv_2606_22034.exists_euromillions_audit_witness`: joint intended-domain
  non-vacuity witness on EuroMillions $5/50$ at $\alpha = \beta = \varepsilon = 1/10$.

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`):
  * Section 3, Theorem 1 (lines 176–196): `coincidenceCount`, `variance_coincidenceCount`,
    `coincidenceAuditor`, `black_box_audit_upper_bound`, `black_box_audit_frontier`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### 1. Collision probability decomposition and $L^2$/$L^3$ moment bounds -/

/-- The single-pair collision probability $\sum_{S \in \Omega_{m,k}} P(S)^2$ of a draw law $P$
decomposes as $\binom{m}{k}^{-1} + \sum_{S \in \Omega_{m,k}} (P(S) - \binom{m}{k}^{-1})^2$. -/
theorem sum_sq_pmf_eq {m k : ℕ} (P : PMF (DrawSpace m k)) :
    ∑ S : DrawSpace m k, (P S).toReal ^ 2 =
      (Nat.choose m k : ℝ)⁻¹ +
        ∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2 := by
  have hkm : k ≤ m := pmf_le_of_exists P
  have hN_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  have hexp : ∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2 =
      (∑ S : DrawSpace m k, (P S).toReal ^ 2) -
        2 * (Nat.choose m k : ℝ)⁻¹ * (∑ S : DrawSpace m k, (P S).toReal) +
        (Nat.choose m k : ℝ) * ((Nat.choose m k : ℝ)⁻¹) ^ 2 := by
    calc ∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2
        = ∑ S : DrawSpace m k, ((P S).toReal ^ 2 - 2 * (Nat.choose m k : ℝ)⁻¹ * (P S).toReal +
            ((Nat.choose m k : ℝ)⁻¹) ^ 2) :=
          Finset.sum_congr rfl fun S _ ↦ by ring
      _ = (∑ S : DrawSpace m k, (P S).toReal ^ 2) -
            2 * (Nat.choose m k : ℝ)⁻¹ * (∑ S : DrawSpace m k, (P S).toReal) +
            (Nat.choose m k : ℝ) * ((Nat.choose m k : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul]
  rw [hexp, sum_pmf_toReal]
  field_simp [hN_ne]
  ring

/-- Cauchy–Schwarz lower bound on the collision probability excess: for any draw law $P$ on
$\Omega_{m,k}$,
$$\sum_{S \in \Omega_{m,k}} P(S)^2 - \binom{m}{k}^{-1} \ge
  \frac{4 \, \mathrm{TV}(P, U)^2}{\binom{m}{k}}.$$ -/
theorem four_mul_drawTvDist_sq_div_choose_le_sum_sq_sub {m k : ℕ} (hkm : k ≤ m)
    (P : PMF (DrawSpace m k)) :
    4 * drawTvDist P (uniformDrawLaw m k hkm) ^ 2 / (Nat.choose m k : ℝ) ≤
      (∑ S : DrawSpace m k, (P S).toReal ^ 2) - (Nat.choose m k : ℝ)⁻¹ := by
  let N := Nat.choose m k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  rw [sum_sq_pmf_eq P, add_sub_cancel_left, div_le_iff₀ hN_pos]
  have htv : 4 * drawTvDist P (uniformDrawLaw m k hkm) ^ 2 =
      (∑ S : DrawSpace m k, |(P S).toReal - (N : ℝ)⁻¹|) ^ 2 := by
    rw [drawTvDist_eq_half_sum_abs]
    simp_rw [uniformDrawLaw_apply_toReal]
    ring
  rw [htv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DrawSpace m k))
    (fun _ ↦ (1 : ℝ)) (fun S ↦ |(P S).toReal - (N : ℝ)⁻¹|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_drawSpace,
    nsmul_eq_mul, sq_abs] at hcs
  linarith

/-- Elementary $L^3$–$L^2$ excess bound: with
$\Delta = \sum_{S \in \Omega_{m,k}} (P(S) - \binom{m}{k}^{-1})^2$,
$$\sum_S P(S)^3 - \left(\sum_S P(S)^2\right)^2 \le
  \frac{\Delta}{\binom{m}{k}} + \Delta \sqrt{\Delta}.$$ -/
theorem sum_cube_sub_sq_sum_sq_le {m k : ℕ} (P : PMF (DrawSpace m k)) :
    (∑ S : DrawSpace m k, (P S).toReal ^ 3) - (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2 ≤
      (∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2) /
          (Nat.choose m k : ℝ) +
        (∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2) *
          Real.sqrt (∑ S : DrawSpace m k, ((P S).toReal - (Nat.choose m k : ℝ)⁻¹) ^ 2) := by
  have hkm : k ≤ m := pmf_le_of_exists P
  let N : ℝ := (Nat.choose m k : ℝ)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  let δ : DrawSpace m k → ℝ := fun S ↦ (P S).toReal - N⁻¹
  let Δ : ℝ := ∑ S : DrawSpace m k, δ S ^ 2
  have hsumδ : ∑ S : DrawSpace m k, δ S = 0 := by
    simp only [δ, Finset.sum_sub_distrib, sum_pmf_toReal, Finset.sum_const, Finset.card_univ,
      card_drawSpace, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hN_ne, sub_self]
  have hs3 : ∑ S : DrawSpace m k, (P S).toReal ^ 3 =
      (N⁻¹) ^ 2 + 3 * N⁻¹ * Δ + ∑ S : DrawSpace m k, δ S ^ 3 := by
    have hterm : ∀ S : DrawSpace m k,
        (P S).toReal ^ 3 =
          (N⁻¹) ^ 3 + 3 * (N⁻¹) ^ 2 * δ S + 3 * N⁻¹ * δ S ^ 2 + δ S ^ 3 := fun S ↦ by
      have hP : (P S).toReal = N⁻¹ + δ S := by dsimp [δ]; ring
      rw [hP]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumδ, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul]
    change N * (N⁻¹) ^ 3 + 3 * N⁻¹ * Δ + ∑ S : DrawSpace m k, δ S ^ 3 = _
    field_simp [hN_ne]
  have hs2 : ∑ S : DrawSpace m k, (P S).toReal ^ 2 = N⁻¹ + Δ := sum_sq_pmf_eq P
  have hcube_le : ∑ S : DrawSpace m k, δ S ^ 3 ≤ Δ * Real.sqrt Δ := by
    have hpt : ∀ S : DrawSpace m k, δ S ^ 3 ≤ Real.sqrt Δ * δ S ^ 2 := fun S ↦ by
      have hsq_le : δ S ^ 2 ≤ Δ :=
        Finset.single_le_sum (fun T _ ↦ sq_nonneg (δ T)) (Finset.mem_univ S)
      have habs : |δ S| ≤ Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      calc δ S ^ 3 = δ S * δ S ^ 2 := by ring
        _ ≤ |δ S| * δ S ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ Real.sqrt Δ * δ S ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    calc ∑ S : DrawSpace m k, δ S ^ 3
        ≤ ∑ S : DrawSpace m k, Real.sqrt Δ * δ S ^ 2 := Finset.sum_le_sum fun S _ ↦ hpt S
      _ = Δ * Real.sqrt Δ := by rw [← Finset.mul_sum, mul_comm]
  rw [hs3, hs2]
  have hdiff :
      ((N⁻¹) ^ 2 + 3 * N⁻¹ * Δ + ∑ S : DrawSpace m k, δ S ^ 3) - (N⁻¹ + Δ) ^ 2 =
        Δ / N + (∑ S : DrawSpace m k, δ S ^ 3) - Δ ^ 2 := by
    field_simp [hN_ne]
    ring
  rw [hdiff]
  linarith [sq_nonneg Δ]

/-! ### 2. Pairwise coincidence count and exact expectation -/

/-- Pairwise coincidence count $\sum_{0 \le i < j < n} \mathbf{1}\{\omega_i = \omega_j\}$ on an
$n$-draw transcript $\omega \in \Omega_{m,k}^n$, counting the number of draw collisions across
the $\binom{n}{2}$ unordered pairs of transcript positions. -/
def coincidenceCount {m k n : ℕ} (ω : Transcript m k n) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
    if ω p.1 = ω p.2 then (1 : ℝ) else 0

/-- Definitional unfolding of `coincidenceCount`. -/
theorem coincidenceCount_def {m k n : ℕ} (ω : Transcript m k n) :
    coincidenceCount ω =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        if ω p.1 = ω p.2 then (1 : ℝ) else 0 := by
  rfl

private theorem card_orderedPairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card =
      Nat.choose n 2 := by
  rw [← Finset.univ_product_univ, Finset.card_product_filter_lt, Finset.card_univ,
    Fintype.card_fin]

theorem coincidenceCount_nonneg {m k n : ℕ} (ω : Transcript m k n) :
    0 ≤ coincidenceCount ω := by
  rw [coincidenceCount_def]
  exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> norm_num

theorem coincidenceCount_le_choose {m k n : ℕ} (ω : Transcript m k n) :
    coincidenceCount ω ≤ (Nat.choose n 2 : ℝ) := by
  rw [coincidenceCount_def]
  calc ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (if ω p.1 = ω p.2 then (1 : ℝ) else 0)
      ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), (1 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ by split_ifs <;> norm_num
    _ = (Nat.choose n 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_orderedPairs]

private theorem integral_indicator_eq_pmf {m k : ℕ} (P : PMF (DrawSpace m k))
    (S : DrawSpace m k) :
    ∫ T, (if T = S then (1 : ℝ) else 0) ∂P.toMeasure = (P S).toReal := by
  rw [integral_pmf_toMeasure, Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [hT]
  · simp

private theorem integral_transcriptMeasure_eq_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, (if ω i = ω j then (1 : ℝ) else 0) ∂(transcriptMeasure P n) =
      ∑ S : DrawSpace m k, (P S).toReal ^ 2 := by
  have hdecomp : ∀ ω : Transcript m k n,
      (if ω i = ω j then (1 : ℝ) else 0) =
        ∑ S : DrawSpace m k,
          (if ω i = S then (1 : ℝ) else 0) * (if ω j = S then (1 : ℝ) else 0) := fun ω ↦ by
    rw [Finset.sum_eq_single (ω i)]
    · simp [eq_comm]
    · intro S _ hS; simp [hS.symm]
    · simp
  simp_rw [hdecomp]
  rw [integral_transcriptMeasure_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmul := integral_transcriptMeasure_mul_eval_of_ne P hij
    (fun T ↦ if T = S then (1 : ℝ) else 0) (fun T ↦ if T = S then (1 : ℝ) else 0)
  rw [hmul, integral_indicator_eq_pmf, sq]

/-- Under `transcriptMeasure P n`, the expected pairwise coincidence count is
$\mathbb{E}_{P^n}[\mathrm{coincidenceCount}] = \binom{n}{2} \sum_{S \in \Omega_{m,k}} P(S)^2$. -/
@[simp, grind =]
theorem integral_coincidenceCount {m k n : ℕ} (P : PMF (DrawSpace m k)) :
    ∫ ω, coincidenceCount ω ∂(transcriptMeasure P n) =
      (Nat.choose n 2 : ℝ) * ∑ S : DrawSpace m k, (P S).toReal ^ 2 := by
  simp_rw [coincidenceCount_def]
  rw [integral_transcriptMeasure_sum]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
      ∫ ω, (if ω p.1 = ω p.2 then (1 : ℝ) else 0) ∂(transcriptMeasure P n) =
        ∑ S : DrawSpace m k, (P S).toReal ^ 2 := fun p hp ↦
    integral_transcriptMeasure_eq_of_ne P (ne_of_lt (Finset.mem_filter.mp hp).2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_orderedPairs]

/-- Under the uniform transcript law $U^n$, the expected pairwise coincidence count is
$\mathbb{E}_{U^n}[\mathrm{coincidenceCount}] = \binom{n}{2} / \binom{m}{k}$. -/
theorem integral_coincidenceCount_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m) :
    ∫ ω, coincidenceCount ω ∂(transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (Nat.choose n 2 : ℝ) / (Nat.choose m k : ℝ) := by
  rw [integral_coincidenceCount]
  have hN_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  simp_rw [uniformDrawLaw_apply_toReal]
  rw [Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul]
  field_simp [hN_ne]

/-- **Sparse-uniformity coincidence mean separation**: for every alternative draw law
$P \in \mathcal{P}_\varepsilon$,
$$\mathbb{E}_{P^n}[\mathrm{coincidenceCount}] - \mathbb{E}_{U^n}[\mathrm{coincidenceCount}] \ge
  \binom{n}{2} \frac{4 \varepsilon^2}{\binom{m}{k}}.$$ -/
theorem le_integral_coincidenceCount_sub_uniform {m k n : ℕ} (hkm : k ≤ m)
    {ε : ℝ} (hε0 : 0 ≤ ε) {P : PMF (DrawSpace m k)} (hP : P ∈ separatedAltClass hkm ε) :
    (Nat.choose n 2 : ℝ) * (4 * ε ^ 2 / (Nat.choose m k : ℝ)) ≤
      (∫ ω, coincidenceCount ω ∂(transcriptMeasure P n)) -
        (∫ ω, coincidenceCount ω ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)) := by
  rw [integral_coincidenceCount, integral_coincidenceCount_uniformDrawLaw]
  have hfactor : (Nat.choose n 2 : ℝ) * (∑ S : DrawSpace m k, (P S).toReal ^ 2) -
      (Nat.choose n 2 : ℝ) / (Nat.choose m k : ℝ) =
      (Nat.choose n 2 : ℝ) *
        ((∑ S : DrawSpace m k, (P S).toReal ^ 2) - (Nat.choose m k : ℝ)⁻¹) := by
    ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have htv : ε ^ 2 ≤ drawTvDist P (uniformDrawLaw m k hkm) ^ 2 :=
    pow_le_pow_left₀ hε0 ((mem_separatedAltClass_iff hkm ε P).mp hP) 2
  have h1 : 4 * ε ^ 2 / (Nat.choose m k : ℝ) ≤
      4 * drawTvDist P (uniformDrawLaw m k hkm) ^ 2 / (Nat.choose m k : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htv (by norm_num)) (Nat.cast_nonneg _)
  exact le_trans h1 (four_mul_drawTvDist_sq_div_choose_le_sum_sq_sub hkm P)

/-! ### 3. Exact variance of `coincidenceCount` under `transcriptMeasure P n` -/

private theorem integral_transcriptMeasure_mul4_eval_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ t₃ t₄ : Fin n}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₁₄ : t₁ ≠ t₄)
    (h₂₃ : t₂ ≠ t₃) (h₂₄ : t₂ ≠ t₄) (h₃₄ : t₃ ≠ t₄)
    (g₁ g₂ g₃ g₄ : DrawSpace m k → ℝ) :
    ∫ ω, g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) * g₄ (ω t₄) ∂(transcriptMeasure P n) =
      (∫ S, g₁ S ∂P.toMeasure) * (∫ S, g₂ S ∂P.toMeasure) *
        (∫ S, g₃ S ∂P.toMeasure) * (∫ S, g₄ S ∂P.toMeasure) := by
  let f : Fin n → DrawSpace m k → ℝ := fun t S ↦
    if t = t₁ then g₁ S else if t = t₂ then g₂ S else
      if t = t₃ then g₃ S else if t = t₄ then g₄ S else 1
  have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ t₂⟩
  have ht₃ : t₃ ∈ (Finset.univ.erase t₁).erase t₂ :=
    Finset.mem_erase.mpr ⟨h₂₃.symm, Finset.mem_erase.mpr ⟨h₁₃.symm, Finset.mem_univ t₃⟩⟩
  have ht₄ : t₄ ∈ ((Finset.univ.erase t₁).erase t₂).erase t₃ :=
    Finset.mem_erase.mpr ⟨h₃₄.symm, Finset.mem_erase.mpr
      ⟨h₂₄.symm, Finset.mem_erase.mpr ⟨h₁₄.symm, Finset.mem_univ t₄⟩⟩⟩
  have hprod_eval : ∀ ω : Transcript m k n,
      g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) * g₄ (ω t₄) = ∏ t : Fin n, f t (ω t) := fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase _ _ ht₂, ← Finset.mul_prod_erase _ _ ht₃,
      ← Finset.mul_prod_erase _ _ ht₄]
    have hrest : ∏ t ∈ (((Finset.univ.erase t₁).erase t₂).erase t₃).erase t₄, f t (ω t) = 1 :=
      Finset.prod_eq_one fun t ht ↦ by
        have h4 : t ≠ t₄ := (Finset.mem_erase.mp ht).1
        have h3 : t ≠ t₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have h2 : t ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp ht).2).2).1
        have h1 : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp ht).2).2).2).1
        simp [f, h1, h2, h3, h4]
    rw [hrest, mul_one]
    simp [f, h₁₂.symm, h₁₃.symm, h₁₄.symm, h₂₃.symm, h₂₄.symm, h₃₄.symm, mul_assoc]
  simp_rw [hprod_eval, integral_transcriptMeasure_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
    ← Finset.mul_prod_erase _ _ ht₂, ← Finset.mul_prod_erase _ _ ht₃,
    ← Finset.mul_prod_erase _ _ ht₄]
  have hrest :
      ∏ t ∈ (((Finset.univ.erase t₁).erase t₂).erase t₃).erase t₄,
        ∫ S, f t S ∂P.toMeasure = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have h4 : t ≠ t₄ := (Finset.mem_erase.mp ht).1
      have h3 : t ≠ t₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have h2 : t ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp ht).2).2).1
      have h1 : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp ht).2).2).2).1
      simp [f, h1, h2, h3, h4]
  rw [hrest, mul_one]
  simp [f, h₁₂.symm, h₁₃.symm, h₁₄.symm, h₂₃.symm, h₂₄.symm, h₃₄.symm, mul_assoc]

private theorem integral_transcriptMeasure_triple_eq_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ t₃ : Fin n} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) :
    ∫ ω, (if ω t₁ = ω t₂ then (1 : ℝ) else 0) * (if ω t₁ = ω t₃ then (1 : ℝ) else 0)
        ∂(transcriptMeasure P n) =
      ∑ S : DrawSpace m k, (P S).toReal ^ 3 := by
  have hdecomp : ∀ ω : Transcript m k n,
      (if ω t₁ = ω t₂ then (1 : ℝ) else 0) * (if ω t₁ = ω t₃ then (1 : ℝ) else 0) =
        ∑ S : DrawSpace m k,
          (if ω t₁ = S then (1 : ℝ) else 0) * (if ω t₂ = S then (1 : ℝ) else 0) *
            (if ω t₃ = S then (1 : ℝ) else 0) := fun ω ↦ by
    rw [Finset.sum_eq_single (ω t₁)]
    · simp [eq_comm]
    · intro S _ hS; simp [hS.symm]
    · simp
  simp_rw [hdecomp]
  rw [integral_transcriptMeasure_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmul := integral_transcriptMeasure_mul_mul_eval_of_ne P h₁₂ h₁₃ h₂₃
    (fun T ↦ if T = S then (1 : ℝ) else 0) (fun T ↦ if T = S then (1 : ℝ) else 0)
    (fun T ↦ if T = S then (1 : ℝ) else 0)
  rw [hmul, integral_indicator_eq_pmf]
  ring

private theorem integral_transcriptMeasure_disjoint_eq_of_ne {m k n : ℕ}
    (P : PMF (DrawSpace m k)) {t₁ t₂ t₃ t₄ : Fin n}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₁₄ : t₁ ≠ t₄)
    (h₂₃ : t₂ ≠ t₃) (h₂₄ : t₂ ≠ t₄) (h₃₄ : t₃ ≠ t₄) :
    ∫ ω, (if ω t₁ = ω t₂ then (1 : ℝ) else 0) * (if ω t₃ = ω t₄ then (1 : ℝ) else 0)
        ∂(transcriptMeasure P n) =
      (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2 := by
  have hdecomp : ∀ ω : Transcript m k n,
      (if ω t₁ = ω t₂ then (1 : ℝ) else 0) * (if ω t₃ = ω t₄ then (1 : ℝ) else 0) =
        ∑ S₁ : DrawSpace m k, ∑ S₂ : DrawSpace m k,
          (if ω t₁ = S₁ then (1 : ℝ) else 0) * (if ω t₂ = S₁ then (1 : ℝ) else 0) *
            (if ω t₃ = S₂ then (1 : ℝ) else 0) * (if ω t₄ = S₂ then (1 : ℝ) else 0) := fun ω ↦ by
    rw [Finset.sum_eq_single (ω t₁)]
    · rw [Finset.sum_eq_single (ω t₃)]
      · simp [eq_comm]
      · intro S₂ _ hS₂; simp [hS₂.symm]
      · simp
    · intro S₁ _ hS₁; simp [hS₁.symm]
    · simp
  simp_rw [hdecomp]
  rw [integral_transcriptMeasure_sum]
  simp_rw [integral_transcriptMeasure_sum]
  have hterm : ∀ S₁ S₂ : DrawSpace m k,
      ∫ ω, (if ω t₁ = S₁ then (1 : ℝ) else 0) * (if ω t₂ = S₁ then (1 : ℝ) else 0) *
            (if ω t₃ = S₂ then (1 : ℝ) else 0) * (if ω t₄ = S₂ then (1 : ℝ) else 0)
          ∂(transcriptMeasure P n) =
        (P S₁).toReal ^ 2 * (P S₂).toReal ^ 2 := fun S₁ S₂ ↦ by
    have hmul := integral_transcriptMeasure_mul4_eval_of_ne P h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
      (fun T ↦ if T = S₁ then (1 : ℝ) else 0) (fun T ↦ if T = S₁ then (1 : ℝ) else 0)
      (fun T ↦ if T = S₂ then (1 : ℝ) else 0) (fun T ↦ if T = S₂ then (1 : ℝ) else 0)
    rw [hmul, integral_indicator_eq_pmf, integral_indicator_eq_pmf]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private def mkOrderedPair {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

private theorem mkOrderedPair_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    mkOrderedPair a b = (a, b) := by
  simp [mkOrderedPair, h]

private theorem mkOrderedPair_of_gt {n : ℕ} {a b : Fin n} (h : b < a) :
    mkOrderedPair a b = (b, a) := by
  simp [mkOrderedPair, not_lt.mpr h.le]

private theorem mkOrderedPair_lt {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (mkOrderedPair a b).1 < (mkOrderedPair a b).2 := by
  dsimp [mkOrderedPair]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) hab.symm

private theorem mkOrderedPair_mem_iff {n : ℕ} {a b x : Fin n} :
    (x = (mkOrderedPair a b).1 ∨ x = (mkOrderedPair a b).2) ↔ (x = a ∨ x = b) := by
  dsimp [mkOrderedPair]
  split_ifs <;> tauto

private theorem card_distinct_triples (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
        (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
      n * (n - 1) * (n - 2) := by
  let S := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hcard : S.card =
      ∑ t₁ : Fin n, ∑ t₂ ∈ Finset.univ.erase t₁, ((Finset.univ.erase t₁).erase t₂).card := by
    let T := ((Finset.univ : Finset (Fin n)).sigma (fun t₁ ↦ Finset.univ.erase t₁)).sigma
      (fun p ↦ (Finset.univ.erase p.1).erase p.2)
    have hT : T.card =
        ∑ t₁ : Fin n, ∑ t₂ ∈ Finset.univ.erase t₁, ((Finset.univ.erase t₁).erase t₂).card := by
      simp [T, Finset.card_sigma, Finset.sum_sigma']
    rw [← hT]
    refine Finset.card_bij
      (fun t _ ↦ (⟨⟨t.1, t.2.1⟩, t.2.2⟩ : Σ (p : Σ _ : Fin n, Fin n), Fin n)) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
      simp [T, h12.symm, h23.symm, h13.symm]
    · intro a _ b _ h
      rcases a with ⟨a1, a2, a3⟩
      rcases b with ⟨b1, b2, b3⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl
    · intro x hx
      rcases x with ⟨⟨t₁, t₂⟩, t₃⟩
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, and_true, true_and] at hx
      rcases hx with ⟨h21, h32, h31⟩
      refine ⟨(t₁, t₂, t₃), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21.symm, h31.symm, h32.symm⟩
  rw [hcard]
  have hinner : ∀ t₁ : Fin n, ∀ t₂ ∈ Finset.univ.erase t₁,
      ((Finset.univ.erase t₁).erase t₂).card = n - 2 := fun t₁ t₂ ht₂ ↦ by
    rw [Finset.card_erase_of_mem ht₂, Finset.card_erase_of_mem (Finset.mem_univ t₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmid : ∀ t₁ : Fin n,
      ∑ t₂ ∈ Finset.univ.erase t₁, ((Finset.univ.erase t₁).erase t₂).card =
        (n - 1) * (n - 2) := fun t₁ ↦ by
    rw [Finset.sum_congr rfl (hinner t₁), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_univ, Fintype.card_fin]
  simp_rw [hmid]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private theorem card_orderedPairs_share_one (n : ℕ) :
    let P₂ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
    ((P₂ ×ˢ P₂).filter (fun pq ↦
      pq.1 ≠ pq.2 ∧
        (pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2))).card =
      n * (n - 1) * (n - 2) := by
  intro P₂
  rw [← card_distinct_triples n]
  symm
  refine Finset.card_bij
    (fun t _ ↦ (mkOrderedPair t.1 t.2.1, mkOrderedPair t.1 t.2.2)) ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkOrderedPair_lt h12⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkOrderedPair_lt h13⟩
    · intro heq
      dsimp at heq
      have hmem : t.2.1 = (mkOrderedPair t.1 t.2.2).1 ∨ t.2.1 = (mkOrderedPair t.1 t.2.2).2 := by
        rw [← heq]; exact mkOrderedPair_mem_iff.mpr (Or.inr rfl)
      rcases mkOrderedPair_mem_iff.mp hmem with h | h
      · exact h12 h.symm
      · exact h23 h
    · have h1 : t.1 = (mkOrderedPair t.1 t.2.1).1 ∨ t.1 = (mkOrderedPair t.1 t.2.1).2 :=
        mkOrderedPair_mem_iff.mpr (Or.inl rfl)
      have h2 : t.1 = (mkOrderedPair t.1 t.2.2).1 ∨ t.1 = (mkOrderedPair t.1 t.2.2).2 :=
        mkOrderedPair_mem_iff.mpr (Or.inl rfl)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inr (Or.inl (h1.symm.trans h2))
      · exact Or.inr (Or.inr (Or.inl (h1.symm.trans h2)))
      · exact Or.inr (Or.inr (Or.inr (h1.symm.trans h2)))
  · intro a ha b hb heq
    rcases Finset.mem_filter.mp ha with ⟨_, ha12, ha13, ha23⟩
    rcases Finset.mem_filter.mp hb with ⟨_, hb12, hb13, hb23⟩
    rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
    have ha1_in_b1 : a.1 = b.1 ∨ a.1 = b.2.1 :=
      mkOrderedPair_mem_iff.mp (by rw [← heq1]; exact mkOrderedPair_mem_iff.mpr (Or.inl rfl))
    have ha1_in_b2 : a.1 = b.1 ∨ a.1 = b.2.2 :=
      mkOrderedPair_mem_iff.mp (by rw [← heq2]; exact mkOrderedPair_mem_iff.mpr (Or.inl rfl))
    have h1 : a.1 = b.1 := by
      rcases ha1_in_b1 with h | h
      · exact h
      · rcases ha1_in_b2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hb23
    have ha2_in_b1 : a.2.1 = b.1 ∨ a.2.1 = b.2.1 :=
      mkOrderedPair_mem_iff.mp (by rw [← heq1]; exact mkOrderedPair_mem_iff.mpr (Or.inr rfl))
    have h2 : a.2.1 = b.2.1 := by
      rcases ha2_in_b1 with h | h
      · exact absurd (h1.trans h.symm) ha12
      · exact h
    have ha3_in_b2 : a.2.2 = b.1 ∨ a.2.2 = b.2.2 :=
      mkOrderedPair_mem_iff.mp (by rw [← heq2]; exact mkOrderedPair_mem_iff.mpr (Or.inr rfl))
    have h3 : a.2.2 = b.2.2 := by
      rcases ha3_in_b2 with h | h
      · exact absurd (h1.trans h.symm) ha13
      · exact h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hprod, hne, hshare⟩
    rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
    have hplt : pq.1.1 < pq.1.2 := (Finset.mem_filter.mp hp).2
    have hqlt : pq.2.1 < pq.2.2 := (Finset.mem_filter.mp hq).2
    rcases hshare with h | h | h | h
    · have h23 : pq.1.2 ≠ pq.2.2 := fun h2 ↦ hne (Prod.ext h h2)
      refine ⟨(pq.1.1, pq.1.2, pq.2.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_of_lt hplt, ne_of_lt (h.symm ▸ hqlt), h23⟩, ?_⟩
      exact Prod.ext (mkOrderedPair_of_lt hplt) (by rw [h, mkOrderedPair_of_lt hqlt])
    · have h23 : pq.1.2 ≠ pq.2.1 := ne_of_gt (lt_trans hqlt (h ▸ hplt))
      refine ⟨(pq.1.1, pq.1.2, pq.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_of_lt hplt, ne_of_gt (h.symm ▸ hqlt), h23⟩, ?_⟩
      exact Prod.ext (mkOrderedPair_of_lt hplt) (by rw [h, mkOrderedPair_of_gt hqlt])
    · have h23 : pq.1.1 ≠ pq.2.2 := ne_of_lt (lt_trans hplt (h.symm ▸ hqlt))
      refine ⟨(pq.1.2, pq.1.1, pq.2.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_of_gt hplt, ne_of_lt (h ▸ hqlt), h23⟩, ?_⟩
      exact Prod.ext (mkOrderedPair_of_gt hplt) (by rw [h, mkOrderedPair_of_lt hqlt])
    · have h23 : pq.1.1 ≠ pq.2.1 := fun h1 ↦ hne (Prod.ext h1 h)
      refine ⟨(pq.1.2, pq.1.1, pq.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_of_gt hplt, ne_of_gt (h ▸ hqlt), h23⟩, ?_⟩
      exact Prod.ext (mkOrderedPair_of_gt hplt) (by rw [h, mkOrderedPair_of_gt hqlt])

/-- Exact variance of `coincidenceCount` under any product transcript law `transcriptMeasure P n`,
stated via Mathlib's canonical `ProbabilityTheory.variance`:
$$\mathrm{Var}_{P^n}(\mathrm{coincidenceCount}) =
  \binom{n}{2} (s_2 - s_2^2) + n(n - 1)(n - 2)(s_3 - s_2^2),$$
where $s_r = \sum_{S \in \Omega_{m,k}} P(S)^r$. -/
theorem variance_coincidenceCount {m k n : ℕ} (P : PMF (DrawSpace m k)) :
    variance (coincidenceCount (m := m) (k := k) (n := n)) (transcriptMeasure P n) =
      (Nat.choose n 2 : ℝ) *
        ((∑ S : DrawSpace m k, (P S).toReal ^ 2) -
          (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2) +
      ((n * (n - 1) * (n - 2) : ℕ) : ℝ) *
        ((∑ S : DrawSpace m k, (P S).toReal ^ 3) -
          (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2) := by
  let μ := transcriptMeasure P n
  let P₂ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  let s2 : ℝ := ∑ S : DrawSpace m k, (P S).toReal ^ 2
  let s3 : ℝ := ∑ S : DrawSpace m k, (P S).toReal ^ 3
  let ind : Fin n × Fin n → Transcript m k n → ℝ :=
    fun p ω ↦ if ω p.1 = ω p.2 then (1 : ℝ) else 0
  rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_coincidenceCount]
  have hcentered : ∀ ω : Transcript m k n,
      (coincidenceCount ω - (Nat.choose n 2 : ℝ) * s2) ^ 2 =
        ∑ pq ∈ P₂ ×ˢ P₂, (ind pq.1 ω - s2) * (ind pq.2 ω - s2) := fun ω ↦ by
    have hdiff : coincidenceCount ω - (Nat.choose n 2 : ℝ) * s2 =
        ∑ p ∈ P₂, (ind p ω - s2) := by
      rw [coincidenceCount_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        card_orderedPairs]
    rw [hdiff, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  change ∫ ω, (coincidenceCount ω - (Nat.choose n 2 : ℝ) * s2) ^ 2 ∂μ = _
  simp_rw [hcentered]
  rw [integral_transcriptMeasure_sum]
  have hcov : ∀ pq ∈ P₂ ×ˢ P₂,
      ∫ ω, (ind pq.1 ω - s2) * (ind pq.2 ω - s2) ∂μ =
        (∫ ω, ind pq.1 ω * ind pq.2 ω ∂μ) - s2 ^ 2 := fun pq hpq ↦ by
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    have h1 : ∫ ω, ind pq.1 ω ∂μ = s2 :=
      integral_transcriptMeasure_eq_of_ne P (ne_of_lt (Finset.mem_filter.mp hp).2)
    have h2 : ∫ ω, ind pq.2 ω ∂μ = s2 :=
      integral_transcriptMeasure_eq_of_ne P (ne_of_lt (Finset.mem_filter.mp hq).2)
    have hexp : (fun ω ↦ (ind pq.1 ω - s2) * (ind pq.2 ω - s2)) =
        fun ω ↦ ind pq.1 ω * ind pq.2 ω - s2 * ind pq.1 ω - s2 * ind pq.2 ω + s2 ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, h1, h2, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  rw [Finset.sum_congr rfl hcov]
  rw [← Finset.sum_filter_add_sum_filter_not (P₂ ×ˢ P₂) (fun pq ↦ pq.1 = pq.2)]
  have hsame : ∑ pq ∈ (P₂ ×ˢ P₂).filter (fun pq ↦ pq.1 = pq.2),
      ((∫ ω, ind pq.1 ω * ind pq.2 ω ∂μ) - s2 ^ 2) =
      (Nat.choose n 2 : ℝ) * (s2 - s2 ^ 2) := by
    have hterm : ∀ pq ∈ (P₂ ×ˢ P₂).filter (fun pq ↦ pq.1 = pq.2),
        (∫ ω, ind pq.1 ω * ind pq.2 ω ∂μ) - s2 ^ 2 = s2 - s2 ^ 2 := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hprod, heq⟩
      have hp : pq.1.1 < pq.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
      have hsq : ∀ ω, ind pq.1 ω * ind pq.2 ω = ind pq.1 ω := fun ω ↦ by
        rw [heq]; dsimp [ind]; split_ifs <;> ring
      simp_rw [hsq]
      rw [integral_transcriptMeasure_eq_of_ne P (ne_of_lt hp)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((P₂ ×ˢ P₂).filter (fun pq ↦ pq.1 = pq.2)).card = Nat.choose n 2 := by
      rw [← card_orderedPairs n]
      refine Finset.card_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_
      · intro pq hpq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
      · intro a ha b hb h
        exact Prod.ext h (((Finset.mem_filter.mp ha).2.symm.trans h).trans
          (Finset.mem_filter.mp hb).2)
      · intro p hp
        exact ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩, rfl⟩
    exact_mod_cast hcard
  rw [hsame]
  congr 1
  let shareCond : (Fin n × Fin n) × (Fin n × Fin n) → Prop :=
    fun pq ↦ pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2
  rw [← Finset.sum_filter_add_sum_filter_not _ shareCond]
  have hdisj_zero :
      ∑ pq ∈ ((P₂ ×ˢ P₂).filter (fun pq ↦ ¬ pq.1 = pq.2)).filter (fun pq ↦ ¬ shareCond pq),
        ((∫ ω, ind pq.1 ω * ind pq.2 ω ∂μ) - s2 ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rcases Finset.mem_filter.mp hpq with ⟨h1, hnot⟩
    rcases Finset.mem_filter.mp h1 with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
    have hplt : pq.1.1 < pq.1.2 := (Finset.mem_filter.mp hp).2
    have hqlt : pq.2.1 < pq.2.2 := (Finset.mem_filter.mp hq).2
    simp only [shareCond, not_or] at hnot
    rcases hnot with ⟨h11, h12, h21, h22⟩
    rw [integral_transcriptMeasure_disjoint_eq_of_ne P
      (ne_of_lt hplt) h11 h12 h21 h22 (ne_of_lt hqlt), sub_self]
  rw [hdisj_zero, add_zero]
  have hterm : ∀ pq ∈ ((P₂ ×ˢ P₂).filter (fun pq ↦ ¬ pq.1 = pq.2)).filter shareCond,
      (∫ ω, ind pq.1 ω * ind pq.2 ω ∂μ) - s2 ^ 2 = s3 - s2 ^ 2 := fun pq hpq ↦ by
    rcases Finset.mem_filter.mp hpq with ⟨h1, hsh⟩
    rcases Finset.mem_filter.mp h1 with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
    have hplt : pq.1.1 < pq.1.2 := (Finset.mem_filter.mp hp).2
    have hqlt : pq.2.1 < pq.2.2 := (Finset.mem_filter.mp hq).2
    congr 1
    rcases hsh with h | h | h | h
    · have h23 : pq.1.2 ≠ pq.2.2 := fun h2 ↦ hne (Prod.ext h h2)
      have hrew : ∀ ω, ind pq.1 ω * ind pq.2 ω =
          (if ω pq.1.1 = ω pq.1.2 then (1 : ℝ) else 0) *
            (if ω pq.1.1 = ω pq.2.2 then (1 : ℝ) else 0) := fun ω ↦ by dsimp [ind]; rw [h]
      simp_rw [hrew]
      exact integral_transcriptMeasure_triple_eq_of_ne P
        (ne_of_lt hplt) (ne_of_lt (h.symm ▸ hqlt)) h23
    · have h23 : pq.1.2 ≠ pq.2.1 := ne_of_gt (lt_trans hqlt (h ▸ hplt))
      have hrew : ∀ ω, ind pq.1 ω * ind pq.2 ω =
          (if ω pq.1.1 = ω pq.1.2 then (1 : ℝ) else 0) *
            (if ω pq.1.1 = ω pq.2.1 then (1 : ℝ) else 0) := fun ω ↦ by
        dsimp [ind]; simp [h, eq_comm]
      simp_rw [hrew]
      exact integral_transcriptMeasure_triple_eq_of_ne P
        (ne_of_lt hplt) (ne_of_gt (h.symm ▸ hqlt)) h23
    · have h23 : pq.1.1 ≠ pq.2.2 := ne_of_lt (lt_trans hplt (h.symm ▸ hqlt))
      have hrew : ∀ ω, ind pq.1 ω * ind pq.2 ω =
          (if ω pq.1.2 = ω pq.1.1 then (1 : ℝ) else 0) *
            (if ω pq.1.2 = ω pq.2.2 then (1 : ℝ) else 0) := fun ω ↦ by
        dsimp [ind]; simp [h, eq_comm]
      simp_rw [hrew]
      exact integral_transcriptMeasure_triple_eq_of_ne P
        (ne_of_gt hplt) (ne_of_lt (h ▸ hqlt)) h23
    · have h23 : pq.1.1 ≠ pq.2.1 := fun h1 ↦ hne (Prod.ext h1 h)
      have hrew : ∀ ω, ind pq.1 ω * ind pq.2 ω =
          (if ω pq.1.2 = ω pq.1.1 then (1 : ℝ) else 0) *
            (if ω pq.1.2 = ω pq.2.1 then (1 : ℝ) else 0) := fun ω ↦ by
        dsimp [ind]; simp [h, eq_comm]
      simp_rw [hrew]
      exact integral_transcriptMeasure_triple_eq_of_ne P
        (ne_of_gt hplt) (ne_of_gt (h ▸ hqlt)) h23
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  congr 1
  exact_mod_cast card_orderedPairs_share_one n

/-- Under the uniform transcript law $U^n$, the three-index covariance term vanishes identically
($s_3 - s_2^2 = N^{-2} - N^{-2} = 0$), yielding the exact null variance
$$\mathrm{Var}_{U^n}(\mathrm{coincidenceCount}) =
  \binom{n}{2} \frac{1}{\binom{m}{k}} \left(1 - \frac{1}{\binom{m}{k}}\right).$$ -/
theorem variance_coincidenceCount_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m) :
    variance (coincidenceCount (m := m) (k := k) (n := n))
        (transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (Nat.choose n 2 : ℝ) * (1 / (Nat.choose m k : ℝ)) *
        (1 - 1 / (Nat.choose m k : ℝ)) := by
  rw [variance_coincidenceCount]
  have hN_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  simp_rw [uniformDrawLaw_apply_toReal]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp [hN_ne]
  ring

/-! ### 4. Deterministic collision-count auditor and Theorem 1 achievability -/

/-- Deterministic collision-count transcript auditor rejecting when the pairwise coincidence count
strictly exceeds the midpoint threshold
$\mathbb{E}_{U^n}[\mathrm{coincidenceCount}] + \binom{n}{2} \frac{2\varepsilon^2}{\binom{m}{k}}
  = \binom{n}{2}\left(\binom{m}{k}^{-1} + \frac{2\varepsilon^2}{\binom{m}{k}}\right)$. -/
noncomputable def coincidenceAuditor {m k : ℕ} (hkm : k ≤ m) (n : ℕ) (ε : ℝ) :
    TranscriptAuditor m k n :=
  TranscriptAuditor.ofRejectionSet
    { ω : Transcript m k n |
      (∫ ω', coincidenceCount ω' ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)) +
        (Nat.choose n 2 : ℝ) * (2 * ε ^ 2 / (Nat.choose m k : ℝ)) <
      coincidenceCount ω }

/-- Explicit closed-form rejection probability of `coincidenceAuditor` under any draw law $P$. -/
theorem coincidenceAuditor_rejectionProb {m k : ℕ} (hkm : k ≤ m) (n : ℕ) (ε : ℝ)
    (P : PMF (DrawSpace m k)) :
    rejectionProb (coincidenceAuditor hkm n ε) P =
      (transcriptMeasure P n).real
        { ω : Transcript m k n |
          (Nat.choose n 2 : ℝ) *
            ((Nat.choose m k : ℝ)⁻¹ + 2 * ε ^ 2 / (Nat.choose m k : ℝ)) <
          coincidenceCount ω } := by
  rw [coincidenceAuditor, rejectionProb_ofRejectionSet]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, integral_coincidenceCount_uniformDrawLaw hkm]
  have hEq : (Nat.choose n 2 : ℝ) / (Nat.choose m k : ℝ) +
      (Nat.choose n 2 : ℝ) * (2 * ε ^ 2 / (Nat.choose m k : ℝ)) =
      (Nat.choose n 2 : ℝ) *
        ((Nat.choose m k : ℝ)⁻¹ + 2 * ε ^ 2 / (Nat.choose m k : ℝ)) := by
    ring
  rw [hEq]

/-- Explicit sample-size constant
$C_{\mathrm{audit}}(\alpha, \beta) = \max(4, \max(1/\sqrt{\alpha}, 32/\beta))$
for the collision-count achievability bound in Theorem 1. -/
noncomputable def auditUpperBoundConst (α β : ℝ) : ℝ :=
  max 4 (max (1 / Real.sqrt α) (32 / β))

/-- Definitional unfolding of `auditUpperBoundConst`. -/
theorem auditUpperBoundConst_def (α β : ℝ) :
    auditUpperBoundConst α β = max 4 (max (1 / Real.sqrt α) (32 / β)) := by rfl

/-- `auditUpperBoundConst α β` is strictly positive for all real parameters $\alpha, \beta$. -/
theorem auditUpperBoundConst_pos (α β : ℝ) :
    0 < auditUpperBoundConst α β := by
  rw [auditUpperBoundConst_def]
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem memLp_coincidenceCount {m k n : ℕ} (P : PMF (DrawSpace m k)) :
    MemLp (coincidenceCount (m := m) (k := k) (n := n)) 2 (transcriptMeasure P n) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (Nat.choose n 2 : ℝ) ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (coincidenceCount_nonneg ω)]
    exact coincidenceCount_le_choose ω

private theorem chebyshev_real_transcriptMeasure {m k n : ℕ} (P : PMF (DrawSpace m k))
    {c : ℝ} (hc : 0 < c) :
    (transcriptMeasure P n).real
        { ω : Transcript m k n |
          c ≤ |coincidenceCount ω -
            ∫ ω', coincidenceCount ω' ∂(transcriptMeasure P n)| } ≤
      variance (coincidenceCount (m := m) (k := k) (n := n)) (transcriptMeasure P n) / c ^ 2 := by
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_coincidenceCount (n := n) P) hc
  have hnonneg :
      0 ≤ variance (coincidenceCount (m := m) (k := k) (n := n)) (transcriptMeasure P n) / c ^ 2 :=
    div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg c)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hnonneg] at htoReal

private theorem sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * (Nat.choose n 2 : ℝ) := by
  have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnat : n * n ≤ 4 * Nat.choose n 2 := by
    have h1 : n ≤ 2 * (n - 1) := by omega
    calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n h1
      _ = 2 * (n * (n - 1)) := by ring
      _ = 2 * (2 * Nat.choose n 2) := by rw [h2]
      _ = 4 * Nat.choose n 2 := by ring
  have hreal : ((n * n : ℕ) : ℝ) ≤ ((4 * Nat.choose n 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith [sq (n : ℝ)]

private theorem triple_le_two_mul_choose_two_mul (n : ℕ) :
    ((n * (n - 1) * (n - 2) : ℕ) : ℝ) ≤ 2 * (Nat.choose n 2 : ℝ) * (n : ℝ) := by
  have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnat : n * (n - 1) * (n - 2) ≤ 2 * Nat.choose n 2 * n := by
    rw [h2]
    exact Nat.mul_le_mul_left (n * (n - 1)) (Nat.sub_le n 2)
  exact_mod_cast hnat

private theorem chebyshev_alt_algebra {N B r ε Δ K : ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hB : 0 < B) (hsq : r ^ 2 ≤ 4 * B)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 4 * ε ^ 2 / N ≤ Δ)
    (hK_def : K = r * ε ^ 2 / Real.sqrt N) (hK1 : 1 ≤ K) :
    (B * (N⁻¹ + Δ) + 2 * B * r * (Δ / N + Δ * Real.sqrt Δ)) / (B * Δ / 2) ^ 2 ≤ 29 / K := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  have hsqrtN_pos : 0 < Real.sqrt N := lt_of_lt_of_le zero_lt_one hsqrtN_ge1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_sq : K ^ 2 = r ^ 2 * ε ^ 4 / N := by
    rw [hK_def, div_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
  have hK_inv : 1 / K ^ 2 ≤ 1 / K := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]; nlinarith
  have hsplit :
      (B * (N⁻¹ + Δ) + 2 * B * r * (Δ / N + Δ * Real.sqrt Δ)) / (B * Δ / 2) ^ 2 =
        4 / (B * N * Δ ^ 2) + 4 / (B * Δ) + 8 * r / (B * N * Δ) +
          8 * r / (B * Real.sqrt Δ) := by
    field_simp [hB.ne', hN_pos.ne', hΔ_pos.ne', hsqrtΔ_pos.ne']
    ring_nf
    rw [Real.sq_sqrt hΔ_pos.le]
    ring
  have ht1 : 4 / (B * N * Δ ^ 2) ≤ 1 / K := by
    have hΔ2 : 16 * ε ^ 4 / N ^ 2 ≤ Δ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hΔ 2
      linarith [show (4 * ε ^ 2 / N) ^ 2 = 16 * ε ^ 4 / N ^ 2 by ring]
    have ha : 4 / (B * N * Δ ^ 2) ≤ 16 / (r ^ 2 * N * Δ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hN_pos (sq_pos_of_pos hΔ_pos)]
    have hb : 16 / (r ^ 2 * N * Δ ^ 2) ≤ 1 / K ^ 2 := by
      rw [hK_sq, one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : 16 * r ^ 2 * ε ^ 4 / N ≤ r ^ 2 * N * Δ ^ 2 := by
        calc 16 * r ^ 2 * ε ^ 4 / N = r ^ 2 * N * (16 * ε ^ 4 / N ^ 2) := by
              field_simp [hN_pos.ne']
          _ ≤ r ^ 2 * N * Δ ^ 2 := mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      linarith [(div_le_iff₀ hN_pos).mp hmul]
    exact le_trans ha (le_trans hb hK_inv)
  have ht2 : 4 / (B * Δ) ≤ 4 / K := by
    have ha : 4 / (B * Δ) ≤ 16 / (r ^ 2 * Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hΔ_pos]
    have hb : 16 / (r ^ 2 * Δ) ≤ 4 * ε ^ 2 / K ^ 2 := by
      rw [hK_sq, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : 4 * ε ^ 2 * (r ^ 2 * ε ^ 2) ≤ r ^ 2 * Δ * (N * ε ^ 2) := by
        have hNΔ : 4 * ε ^ 2 ≤ N * Δ := by linarith [(div_le_iff₀ hN_pos).mp hΔ]
        nlinarith [mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hε0)]
      linarith [show 4 * ε ^ 2 * (r ^ 2 * ε ^ 2) = 4 * (r ^ 2 * ε ^ 4) by ring,
        show r ^ 2 * Δ * (N * ε ^ 2) = r ^ 2 * Δ * (ε ^ 2 * N) by ring]
    have hc : 4 * ε ^ 2 / K ^ 2 ≤ 4 / K := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc 4 * ε ^ 2 / K ^ 2 ≤ 4 * 1 / K ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg K)
        _ = 4 * (1 / K ^ 2) := by ring
        _ ≤ 4 * (1 / K) := mul_le_mul_of_nonneg_left hK_inv (by norm_num)
        _ = 4 / K := by ring
    exact le_trans ha (le_trans hb hc)
  have ht3 : 8 * r / (B * N * Δ) ≤ 8 / K := by
    have ha : 8 * r / (B * N * Δ) ≤ 32 / (r * N * Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hN_pos hΔ_pos]
    have hb : 32 / (r * N * Δ) ≤ 8 / K := by
      rw [hK_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hNΔ : 4 * ε ^ 2 ≤ N * Δ := by linarith [(div_le_iff₀ hN_pos).mp hΔ]
      calc 32 * (r * ε ^ 2) = 8 * 1 * (r * (4 * ε ^ 2)) := by ring
        _ ≤ 8 * Real.sqrt N * (r * (N * Δ)) := by gcongr
        _ = 8 * Real.sqrt N * (r * N * Δ) := by ring
    exact le_trans ha hb
  have ht4 : 8 * r / (B * Real.sqrt Δ) ≤ 16 / K := by
    have hsqrtΔ : 2 * ε / Real.sqrt N ≤ Real.sqrt Δ := by
      have hrew : 2 * ε / Real.sqrt N = Real.sqrt (4 * ε ^ 2 / N) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hε0.le]
      rw [hrew]; exact Real.sqrt_le_sqrt hΔ
    have ha : 8 * r / (B * Real.sqrt Δ) ≤ 32 / (r * Real.sqrt Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hsqrtΔ_pos]
    have hb : 32 / (r * Real.sqrt Δ) ≤ 16 / K := by
      rw [hK_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : 2 * ε ≤ Real.sqrt N * Real.sqrt Δ := by
        linarith [(div_le_iff₀ hsqrtN_pos).mp hsqrtΔ]
      have h1 : 32 * (r * ε ^ 2) ≤ 32 * (r * ε) := by nlinarith [mul_pos hr hε0]
      nlinarith [mul_pos hr hε0]
    exact le_trans ha hb
  rw [hsplit]
  calc 4 / (B * N * Δ ^ 2) + 4 / (B * Δ) + 8 * r / (B * N * Δ) + 8 * r / (B * Real.sqrt Δ)
      ≤ 1 / K + 4 / K + 8 / K + 16 / K := by linarith
    _ = 29 / K := by ring

/-- **Theorem 1 (Achievability / sparse-uniformity collision upper bound)**: For $k \le m$,
$\alpha > 0$, $\beta > 0$, and $\varepsilon > 0$, whenever
$n \ge C_{\mathrm{audit}}(\alpha, \beta) \sqrt{\binom{m}{k}} / \varepsilon^2$, the deterministic
collision-count auditor `coincidenceAuditor hkm n ε` has level at most $\alpha$ under $U^n$ and
achieves rejection probability at least $1 - \beta$ uniformly over every alternative
$P \in \mathcal{P}_\varepsilon$. -/
theorem black_box_audit_upper_bound {m k n : ℕ} (hkm : k ≤ m) {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hn : auditUpperBoundConst α β * (Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2) ≤ (n : ℝ)) :
    IsLevelAuditor hkm (coincidenceAuditor hkm n ε) α ∧
      ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb (coincidenceAuditor hkm n ε) P := by
  let N : ℝ := (Nat.choose m k : ℝ)
  let B : ℝ := (Nat.choose n 2 : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hkm)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge1
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hsqrtN_pos : 0 < Real.sqrt N := lt_of_lt_of_le zero_lt_one hsqrtN_ge1
  have hC4 : 4 ≤ auditUpperBoundConst α β := le_max_left _ _
  have hCα : 1 / Real.sqrt α ≤ auditUpperBoundConst α β :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCβ : 32 / β ≤ auditUpperBoundConst α β :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · -- Level-α control under U^n
    rw [isLevelAuditor_iff, coincidenceAuditor_rejectionProb]
    by_cases hn2 : n < 2
    · have hchoose0 : Nat.choose n 2 = 0 := Nat.choose_eq_zero_of_lt hn2
      have hB0 : B = 0 := by simp [B, hchoose0]
      have hempty :
          { ω : Transcript m k n |
            B * (N⁻¹ + 2 * ε ^ 2 / N) < coincidenceCount ω } = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hB0, zero_mul]
        have hle := coincidenceCount_le_choose ω
        rwa [hchoose0, Nat.cast_zero] at hle
      change (transcriptMeasure (uniformDrawLaw m k hkm) n).real
        { ω : Transcript m k n | B * (N⁻¹ + 2 * ε ^ 2 / N) < coincidenceCount ω } ≤ α
      rw [hempty, measureReal_empty]
      exact hα.le
    · push Not at hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_le : (n : ℝ) ^ 2 ≤ 4 * B := sq_le_four_mul_choose_two hn2
      have hB_pos : 0 < B := by nlinarith [sq_pos_of_pos hn_pos]
      set cU : ℝ := B * (2 * ε ^ 2 / N)
      have hcU_pos : 0 < cU := by positivity
      have hsub :
          { ω : Transcript m k n | B * (N⁻¹ + 2 * ε ^ 2 / N) < coincidenceCount ω } ⊆
            { ω : Transcript m k n |
              cU ≤ |coincidenceCount ω -
                ∫ ω', coincidenceCount ω' ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)| } := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, integral_coincidenceCount_uniformDrawLaw hkm] at hω ⊢
        have hlt : cU < coincidenceCount ω - B / N := by
          dsimp [cU]
          linarith [show B * (N⁻¹ + 2 * ε ^ 2 / N) = B / N + B * (2 * ε ^ 2 / N) by ring]
        exact le_trans hlt.le (le_abs_self _)
      refine le_trans (measureReal_mono hsub)
        (le_trans (chebyshev_real_transcriptMeasure _ hcU_pos) ?_)
      rw [variance_coincidenceCount_uniformDrawLaw hkm]
      have hvar_le : B * (1 / N) * (1 - 1 / N) ≤ B / N := by
        have hnonneg : 0 ≤ B / N ^ 2 := by positivity
        linarith [show B * (1 / N) * (1 - 1 / N) = B / N - B / N ^ 2 by ring]
      have hstep1 : B * (1 / N) * (1 - 1 / N) / cU ^ 2 ≤ N / (4 * B * ε ^ 4) := by
        calc B * (1 / N) * (1 - 1 / N) / cU ^ 2
            ≤ (B / N) / cU ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
          _ = N / (4 * B * ε ^ 4) := by
              dsimp [cU]; field_simp [hB_pos.ne', hN_pos.ne', hε.ne']; ring
      have hstep2 : N / (4 * B * ε ^ 4) ≤ N / ((n : ℝ) ^ 2 * ε ^ 4) :=
        div_le_div_of_nonneg_left hN_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right hsq_le (by positivity))
      have hstep3 : N / ((n : ℝ) ^ 2 * ε ^ 4) ≤ α := by
        have hnα : (1 / Real.sqrt α) * (Real.sqrt N / ε ^ 2) ≤ (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hCα (by positivity)) hn
        have hmul : Real.sqrt N / Real.sqrt α ≤ (n : ℝ) * ε ^ 2 := by
          have h1 : Real.sqrt N / Real.sqrt α =
              (1 / Real.sqrt α) * (Real.sqrt N / ε ^ 2) * ε ^ 2 := by
            field_simp [hε.ne', (Real.sqrt_pos.mpr hα).ne']
          rw [h1]; exact mul_le_mul_of_nonneg_right hnα (sq_nonneg ε)
        have hsq : N / α ≤ (n : ℝ) ^ 2 * ε ^ 4 := by
          have hsq' := pow_le_pow_left₀ (by positivity) hmul 2
          rw [div_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt hα.le] at hsq'
          linarith [show ((n : ℝ) * ε ^ 2) ^ 2 = (n : ℝ) ^ 2 * ε ^ 4 by ring]
        rw [div_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀ hα).mp hsq]
      exact le_trans hstep1 (le_trans hstep2 hstep3)
  · -- Uniform power 1 - β over P ∈ separatedAltClass hkm ε
    intro P hP
    have hε_le1 : ε ≤ 1 :=
      le_trans ((mem_separatedAltClass_iff hkm ε P).mp hP) (drawTvDist_le_one P _)
    have hε_sq_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt N / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε)]; exact le_trans hε_sq_le1 hsqrtN_ge1
      calc (4 : ℝ) = 4 * 1 := by ring
        _ ≤ auditUpperBoundConst α β * (Real.sqrt N / ε ^ 2) :=
            mul_le_mul hC4 h1 zero_le_one (by linarith)
        _ ≤ (n : ℝ) := hn
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsq_le : (n : ℝ) ^ 2 ≤ 4 * B := sq_le_four_mul_choose_two hn2
    have hB_pos : 0 < B := by nlinarith [sq_pos_of_pos hn_pos]
    let Δ : ℝ := ∑ S : DrawSpace m k, ((P S).toReal - N⁻¹) ^ 2
    have hΔ_ge : 4 * ε ^ 2 / N ≤ Δ := by
      have hcs := four_mul_drawTvDist_sq_div_choose_le_sum_sq_sub hkm P
      rw [sum_sq_pmf_eq P, add_sub_cancel_left] at hcs
      have htv : ε ^ 2 ≤ drawTvDist P (uniformDrawLaw m k hkm) ^ 2 :=
        pow_le_pow_left₀ hε.le ((mem_separatedAltClass_iff hkm ε P).mp hP) 2
      exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htv (by norm_num)) hN_pos.le) hcs
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge
    set cP : ℝ := B * Δ / 2
    have hcP_pos : 0 < cP := by positivity
    let E : Set (Transcript m k n) :=
      { ω : Transcript m k n | B * (N⁻¹ + 2 * ε ^ 2 / N) < coincidenceCount ω }
    rw [coincidenceAuditor_rejectionProb]
    change 1 - β ≤ (transcriptMeasure P n).real E
    have hcompl : (transcriptMeasure P n).real E = 1 - (transcriptMeasure P n).real Eᶜ := by
      have hadd := measureReal_add_measureReal_compl
        (μ := transcriptMeasure P n) (s := E) (DiscreteMeasurableSpace.forall_measurableSet E)
      have huniv : (transcriptMeasure P n).real Set.univ = 1 := by simp [Measure.real]
      rw [huniv] at hadd
      linarith
    rw [hcompl]
    suffices hfail : (transcriptMeasure P n).real Eᶜ ≤ β by linarith
    have hsub : Eᶜ ⊆
        { ω : Transcript m k n |
          cP ≤ |coincidenceCount ω -
            ∫ ω', coincidenceCount ω' ∂(transcriptMeasure P n)| } := by
      intro ω hω
      simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_lt, integral_coincidenceCount,
        sum_sq_pmf_eq P] at hω ⊢
      have h2e : 2 * ε ^ 2 / N ≤ Δ / 2 := by
        linarith [hΔ_ge, show 4 * ε ^ 2 / N = 2 * (2 * ε ^ 2 / N) by ring]
      have hgap : cP ≤ B * (N⁻¹ + Δ) - coincidenceCount ω := by dsimp [cP]; nlinarith
      exact le_trans hgap (by rw [abs_sub_comm]; exact le_abs_self _)
    refine le_trans (measureReal_mono hsub)
      (le_trans (chebyshev_real_transcriptMeasure P hcP_pos) ?_)
    let K : ℝ := (n : ℝ) * ε ^ 2 / Real.sqrt N
    have hK_geC : auditUpperBoundConst α β ≤ K := by
      dsimp [K]
      rw [le_div_iff₀ hsqrtN_pos]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp
        (show auditUpperBoundConst α β * Real.sqrt N / ε ^ 2 ≤ (n : ℝ) by
          simpa [mul_div_assoc] using hn)
      linarith
    have hK_ge1 : 1 ≤ K := by linarith
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
    have hvar_le :
        variance (coincidenceCount (m := m) (k := k) (n := n)) (transcriptMeasure P n) ≤
          B * (N⁻¹ + Δ) + 2 * B * (n : ℝ) * (Δ / N + Δ * Real.sqrt Δ) := by
      rw [variance_coincidenceCount]
      have hs2_le :
          (∑ S : DrawSpace m k, (P S).toReal ^ 2) -
            (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2 ≤ N⁻¹ + Δ := by
        rw [sum_sq_pmf_eq P]; linarith [sq_nonneg (N⁻¹ + Δ)]
      have h1 : B * ((∑ S : DrawSpace m k, (P S).toReal ^ 2) -
            (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2) ≤ B * (N⁻¹ + Δ) :=
        mul_le_mul_of_nonneg_left hs2_le hB_pos.le
      have h2a : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) *
            ((∑ S : DrawSpace m k, (P S).toReal ^ 3) -
              (∑ S : DrawSpace m k, (P S).toReal ^ 2) ^ 2) ≤
          ((n * (n - 1) * (n - 2) : ℕ) : ℝ) * (Δ / N + Δ * Real.sqrt Δ) :=
        mul_le_mul_of_nonneg_left (sum_cube_sub_sq_sum_sq_le P) (Nat.cast_nonneg _)
      have h2b : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) * (Δ / N + Δ * Real.sqrt Δ) ≤
          2 * B * (n : ℝ) * (Δ / N + Δ * Real.sqrt Δ) :=
        mul_le_mul_of_nonneg_right (triple_le_two_mul_choose_two_mul n) (by positivity)
      linarith
    have halg := chebyshev_alt_algebra hN_ge1 hn_pos hB_pos hsq_le hε hε_le1 hΔ_ge rfl hK_ge1
    have h29β : 29 / K ≤ β := by
      rw [div_le_iff₀ hK_pos]
      linarith [(div_le_iff₀ hβ).mp (le_trans hCβ hK_geC)]
    exact le_trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg cP)) (le_trans halg h29β)

/-! ### 5. Combined Theorem 1 frontier and EuroMillions intended-domain witness -/

/-- **Theorem 1 (Combined black-box audit minimax frontier)**: Fix error levels
$\alpha, \beta \in (0, 1/2)$. Then $c_{\mathrm{audit}}(\alpha, \beta) > 0$ and
$C_{\mathrm{audit}}(\alpha, \beta) > 0$, and:
1. *(Lower bound)* For all $k \le m$ with $2 \le \binom{m}{k}$, all $0 < \varepsilon \le 1/3$,
   and every level-$\alpha$ auditor $A$ on $\Omega_{m,k}^n$ with uniform power $1 - \beta$ over
   $\mathcal{P}_\varepsilon$, $n \ge c_{\mathrm{audit}}(\alpha, \beta)
   \sqrt{\binom{m}{k}} / \varepsilon^2$.
2. *(Achievability)* For all $k \le m$, all $\varepsilon > 0$, and every
   $n \ge C_{\mathrm{audit}}(\alpha, \beta) \sqrt{\binom{m}{k}} / \varepsilon^2$, there exists
   a deterministic level-$\alpha$ auditor $A$ on $\Omega_{m,k}^n$ with uniform power $1 - \beta$
   over $\mathcal{P}_\varepsilon$. -/
theorem black_box_audit_frontier {α β : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    0 < auditLowerBoundConst α β ∧
    0 < auditUpperBoundConst α β ∧
    (∀ {m k n : ℕ} (hkm : k ≤ m), 2 ≤ Nat.choose m k →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
      ∀ (A : TranscriptAuditor m k n), IsLevelAuditor hkm A α →
        (∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) →
        auditLowerBoundConst α β * (Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2) ≤ (n : ℝ)) ∧
    (∀ {m k n : ℕ} (hkm : k ≤ m) {ε : ℝ}, 0 < ε →
      auditUpperBoundConst α β * (Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2) ≤ (n : ℝ) →
      ∃ A : TranscriptAuditor m k n,
        IsLevelAuditor hkm A α ∧
        ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) := by
  have hαβ : α + β < 1 := by linarith
  refine ⟨auditLowerBoundConst_pos hαβ, auditUpperBoundConst_pos α β, ?_, ?_⟩
  · intro m k n hkm hN ε hε0 hε3 A hlevel hpow
    exact (black_box_audit_lower_bound_of_le_third hkm hN hαβ hε0 hε3 A hlevel hpow).2
  · intro m k n hkm ε hε0 hn
    exact ⟨coincidenceAuditor hkm n ε, black_box_audit_upper_bound hkm hα0 hβ0 hε0 hn⟩

/-- **Intended-domain joint non-vacuity witness**: for the EuroMillions $5/50$ draw space
($|\Omega_{50,5}| = 2{,}118{,}760$) at error levels $\alpha = 1/10$, $\beta = 1/10$, and
total variation separation $\varepsilon = 1/10$, there exist an explicit transcript length $n$
and a deterministic transcript auditor $A$ on $\Omega_{50,5}^n$ jointly satisfying level-$1/10$
control, uniform power at least $9/10$ over $\mathcal{P}_{1/10}$, strictly positive lower-bound
constant $c_{\mathrm{audit}}(1/10, 1/10) > 0$, and the Theorem 1 lower-bound inequality. -/
theorem exists_euromillions_audit_witness :
    ∃ (n : ℕ) (A : TranscriptAuditor 50 5 n),
      IsLevelAuditor (by decide : 5 ≤ 50) A (1 / 10) ∧
      (∀ P ∈ separatedAltClass (by decide : 5 ≤ 50) (1 / 10),
        1 - 1 / 10 ≤ rejectionProb A P) ∧
      0 < auditLowerBoundConst (1 / 10) (1 / 10) ∧
      auditLowerBoundConst (1 / 10) (1 / 10) *
        (Real.sqrt (Nat.choose 50 5 : ℝ) / (1 / 10 : ℝ) ^ 2) ≤ (n : ℝ) := by
  have hkm : 5 ≤ 50 := by decide
  have hN : 2 ≤ Nat.choose 50 5 := by decide
  let n : ℕ :=
    Nat.ceil (auditUpperBoundConst (1 / 10) (1 / 10) *
      (Real.sqrt (Nat.choose 50 5 : ℝ) / (1 / 10 : ℝ) ^ 2))
  have hn : auditUpperBoundConst (1 / 10) (1 / 10) *
      (Real.sqrt (Nat.choose 50 5 : ℝ) / (1 / 10 : ℝ) ^ 2) ≤ (n : ℝ) := Nat.le_ceil _
  have hup := black_box_audit_upper_bound hkm (by norm_num) (by norm_num) (by norm_num) hn
  have hlow := black_box_audit_lower_bound_of_le_third hkm hN (by norm_num) (by norm_num)
    (by norm_num) (coincidenceAuditor hkm n (1 / 10)) hup.1 hup.2
  exact ⟨n, coincidenceAuditor hkm n (1 / 10), hup.1, hup.2, hlow.1, hlow.2⟩

end Papers.arxiv_2606_22034

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Asymptotics
import Papers.arxiv_2609_35548.PrimeTuple
import Papers.arxiv_2609_35548.ProductTransfer
import Papers.arxiv_2609_35548.SonoCriterion
import Papers.arxiv_2609_35548.Variational

/-!
# Main Theorem: Large Clusters of $E_2$-Numbers

This module formalizes Theorem 1.1 (`thm:main`, both conditional and unconditional parts) and
Section 6 (`Proof of the main theorem`) of Genheng Zhao, *A note on large clusters of
$E_2$-numbers* (`arXiv:2609.35548`).

Given a level $0 < \theta \le 1$ satisfying $\mathrm{BV}[\theta, \mathcal{P}]$ and
$\mathrm{BV}[\theta, E_2]$ and a margin $\varepsilon > 0$, the proof follows the dependency order
$\varepsilon \to f \to \rho \to (k, \eta) \to F_{\mathrm{smooth}} \to N \to \infty$:

1. Using the boundary-layer variational approximation (`exists_smooth_scaleOptValue_div_sq_gt`),
   choose a smooth one-dimensional ansatz $f$ with $E < r^2$ realizing the sharp coefficient
   $\frac{2\theta}{\pi^2}$ up to an arbitrarily small loss $\delta_1 / 2$.
2. Applying the smooth product-weight transfer estimate (`exists_smooth_transfer_opt_ge`) with
   cutoff $\eta = \theta / (2 k^2)$ produces a threshold $k_0$ beyond which smooth profiles $F$
   supported on $\mathcal{R}_k$ achieve $\mathcal{E}_{k,\eta}(F) / ((\theta/2) I_k(F)) \ge
   (2\theta/\pi^2 - \delta_1)(\log k)^2$.
3. For all sufficiently large $\rho$, setting
   $k = \lceil \exp((\pi / \sqrt{2\theta} + \varepsilon / 3)\sqrt{\rho}) \rceil_+$ makes
   $\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F) > 0$, so Sono's positivity criterion
   (`clusterGapLimInf_le_tupleDiam_of_sono_pos`) applied to the admissible prime tuple
   `primeShiftTuple k` gives $H_\rho(E_2) \le \mathrm{diam}(\mathcal{H}) \le 4224 k \log k$, and
   the polynomial-logarithmic factor is absorbed by $\exp((2\varepsilon/3)\sqrt{\rho})$.
4. Letting $\theta \uparrow \frac{1}{2}$ and invoking the Bombieri--Vinogradov theorem for primes
   and Motohashi's Bombieri--Vinogradov theorem for $E_2$-numbers at level $\theta < 1/2$ yields
   the unconditional bound $H_\rho(E_2) \le \exp((\pi + \varepsilon)\sqrt{\rho})$ for all
   sufficiently large $\rho$.

## Axiom and pillar dependencies

* `Papers.arxiv_2609_35548.main_theorem_conditional` uses standard Lean axioms together with
  Sono's sieve asymptotic evaluation `PaperLib.SemiprimeSieve.sono_sieve_asymptotic` (via
  `clusterGapLimInf_le_tupleDiam_of_sono_pos`).
* `Papers.arxiv_2609_35548.main_theorem_unconditional` uses standard Lean axioms (including
  `PaperLib.SemiprimeSieve.bombieri_vinogradov_primes_of_le_half` and Motohashi's theorem
  `PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_of_le_half`) together with
  `PaperLib.SemiprimeSieve.sono_sieve_asymptotic`.

## Main declarations

* `Papers.arxiv_2609_35548.main_theorem_conditional`: Theorem 1.1 (`thm:main`, conditional part)
  under $\mathrm{BV}[\theta, \mathcal{P}]$ and $\mathrm{BV}[\theta, E_2]$ for $0 < \theta \le 1$.
* `Papers.arxiv_2609_35548.main_theorem_unconditional`: Theorem 1.1 (`thm:main`, unconditional
  part) with exponent constant $\pi + \varepsilon$.

## Source correspondence

* Theorem 1.1, first inequality, and Section 6 (`Proof of the main theorem`,
  choice $\varepsilon \to f \to \rho \to k, A, \eta \to F_{\mathrm{smooth}}, \delta \to
  N \to \infty$): `main_theorem_conditional`.
* Theorem 1.1, second inequality, and Section 6 ($\theta \uparrow 1/2$
  limit): `main_theorem_unconditional`.
-/

public section

namespace Papers.arxiv_2609_35548

open Filter Set
open scoped Topology

/-! ### Private Section 6 assembly helpers -/

private theorem exists_ansatz_ratio_gt {θ δ₁ : ℝ} (hθ₀ : 0 < θ) (hδ₁ : 0 < δ₁) :
    ∃ f : ℝ → ℝ, IsAnsatzFn f ∧ dirichletEnergy f < (slopeR f) ^ 2 ∧
      2 * θ / Real.pi ^ 2 - δ₁ / 2 <
        (θ / (2 * (slopeR f) ^ 2)) * scaleOptValue (massS f) := by
  obtain ⟨f, hf_cd, hf0, hf1, hf_E, hf_ratio⟩ :=
    exists_smooth_scaleOptValue_div_sq_gt (div_pos hδ₁ hθ₀)
  have hE_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (derivWithin f (Icc 0 1) x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hdw_sq_pos : 0 < (derivWithin f (Icc 0 1) 0) ^ 2 := lt_of_le_of_lt hE_nn hf_E
  have hdw_ne : derivWithin f (Icc 0 1) 0 ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hdw_sq_pos
    exact lt_irrefl 0 hdw_sq_pos
  have hf : IsAnsatzFn f :=
    isAnsatzFn_iff.mpr ⟨(hf_cd.of_le (by simp)).contDiffOn, hf0, hf1, hdw_ne⟩
  refine ⟨f, hf, ?_, ?_⟩
  · rwa [dirichletEnergy_def, slopeR_def]
  · have hmul := mul_lt_mul_of_pos_left hf_ratio (half_pos hθ₀)
    have h_lhs : (θ / 2) * (4 / Real.pi ^ 2 - δ₁ / θ) = 2 * θ / Real.pi ^ 2 - δ₁ / 2 := by
      field_simp [hθ₀.ne', Real.pi_ne_zero]
      ring
    have h_rhs :
        (θ / 2) * (scaleOptValue (∫ x in (0 : ℝ)..1, (f x) ^ 2) /
          (derivWithin f (Icc 0 1) 0) ^ 2) =
          (θ / (2 * (slopeR f) ^ 2)) * scaleOptValue (massS f) := by
      rw [massS_def, slopeR_def]
      ring
    linarith

private theorem exists_transfer_threshold {θ δ₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hδ₁ : 0 < δ₁) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ F : (Fin k → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) F ∧
          (∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) ∧
          0 < SemiprimeSieve.sonoIntegralI k F ∧
          (2 * θ / Real.pi ^ 2 - δ₁) * (Real.log (k : ℝ)) ^ 2 ≤
            SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2)) F /
              ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) := by
  obtain ⟨f, hf, hE, hratio⟩ := exists_ansatz_ratio_gt hθ₀ hδ₁
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (exists_smooth_transfer_opt_ge hf hE hθ₀ hθ₁ (half_pos hδ₁))
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨F, hF_cd, _, _, hF_out, hIF_pos, hF_ratio⟩ := hk₀ k hk
  refine ⟨F, hF_cd, hF_out, hIF_pos, le_trans ?_ hF_ratio⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith

private theorem sq_quarter_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 ≤ Real.exp u := by
  have h1 : 0 ≤ 1 + u / 2 := by linarith
  have h2 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ h1 h2 2
  have hexp : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hquad : u ^ 2 / 4 ≤ (1 + u / 2) ^ 2 := by
    nlinarith
  exact hquad.trans (hsq.trans_eq hexp)

private theorem tupleDiam_primeShiftTuple_ceil_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {ρ : ℕ} (hρ_sqrt1 : 1 ≤ Real.sqrt (ρ : ℝ))
    (hρ_M : 8448 * (Real.log 2 + α) / (ε ^ 2 / 9) ≤ Real.sqrt (ρ : ℝ)) :
    let k : ℕ := ⌈Real.exp (α * Real.sqrt (ρ : ℝ))⌉₊
    2 ≤ k ∧ Real.exp (α * Real.sqrt (ρ : ℝ)) ≤ (k : ℝ) ∧
      (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ) ≤
        Real.exp ((α + 2 * ε / 3) * Real.sqrt (ρ : ℝ)) := by
  intro k
  have hsqrt_pos : 0 < Real.sqrt (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ_sqrt1
  have harg_pos : 0 < α * Real.sqrt (ρ : ℝ) := mul_pos hα hsqrt_pos
  have hexp_gt1 : 1 < Real.exp (α * Real.sqrt (ρ : ℝ)) := Real.one_lt_exp_iff.mpr harg_pos
  have hk_gt1 : 1 < k := Nat.lt_ceil.mpr (by simpa using hexp_gt1)
  have hk2 : 2 ≤ k := hk_gt1
  have hk_ge : Real.exp (α * Real.sqrt (ρ : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < 2 * Real.exp (α * Real.sqrt (ρ : ℝ)) := by
    have hceil_lt : (k : ℝ) < Real.exp (α * Real.sqrt (ρ : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_k_nn : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hlog_k_le : Real.log (k : ℝ) ≤ Real.log 2 + α * Real.sqrt (ρ : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ Real.log (2 * Real.exp (α * Real.sqrt (ρ : ℝ))) :=
      Real.log_le_log hk_pos hk_lt.le
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hdiam_le :
      (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ) ≤
        (8448 * (Real.log 2 + α * Real.sqrt (ρ : ℝ))) * Real.exp (α * Real.sqrt (ρ : ℝ)) := by
    have h1 := tupleDiam_primeShiftTuple_le hk2
    have h2 :
        4224 * (k : ℝ) * Real.log (k : ℝ) ≤
          4224 * (2 * Real.exp (α * Real.sqrt (ρ : ℝ))) *
            (Real.log 2 + α * Real.sqrt (ρ : ℝ)) := by
      have hmul1 : 4224 * (k : ℝ) ≤ 4224 * (2 * Real.exp (α * Real.sqrt (ρ : ℝ))) := by
        linarith
      exact mul_le_mul hmul1 hlog_k_le hlog_k_nn (by positivity)
    linarith [show 4224 * (2 * Real.exp (α * Real.sqrt (ρ : ℝ))) *
        (Real.log 2 + α * Real.sqrt (ρ : ℝ)) =
      (8448 * (Real.log 2 + α * Real.sqrt (ρ : ℝ))) * Real.exp (α * Real.sqrt (ρ : ℝ)) by ring]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlin_le :
      8448 * (Real.log 2 + α * Real.sqrt (ρ : ℝ)) ≤
        8448 * (Real.log 2 + α) * Real.sqrt (ρ : ℝ) := by
    have h_inner : Real.log 2 + α * Real.sqrt (ρ : ℝ) ≤ (Real.log 2 + α) * Real.sqrt (ρ : ℝ) := by
      have hlog2_le : Real.log 2 ≤ Real.log 2 * Real.sqrt (ρ : ℝ) := by
        nlinarith
      linarith
    linarith
  have hquad_le :
      8448 * (Real.log 2 + α) * Real.sqrt (ρ : ℝ) ≤
        ((2 * ε / 3) * Real.sqrt (ρ : ℝ)) ^ 2 / 4 := by
    have hcoeff_pos : 0 < ε ^ 2 / 9 := by positivity
    have hmul_M : 8448 * (Real.log 2 + α) ≤ (ε ^ 2 / 9) * Real.sqrt (ρ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hρ_M hcoeff_pos.le
      rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at this
    have hmul_sqrt := mul_le_mul_of_nonneg_right hmul_M hsqrt_pos.le
    calc
      8448 * (Real.log 2 + α) * Real.sqrt (ρ : ℝ)
        ≤ (ε ^ 2 / 9) * Real.sqrt (ρ : ℝ) * Real.sqrt (ρ : ℝ) := hmul_sqrt
      _ = ((2 * ε / 3) * Real.sqrt (ρ : ℝ)) ^ 2 / 4 := by ring
  have hexp_u :
      ((2 * ε / 3) * Real.sqrt (ρ : ℝ)) ^ 2 / 4 ≤ Real.exp ((2 * ε / 3) * Real.sqrt (ρ : ℝ)) :=
    sq_quarter_le_exp (by positivity)
  have h_abs :
      8448 * (Real.log 2 + α * Real.sqrt (ρ : ℝ)) ≤ Real.exp ((2 * ε / 3) * Real.sqrt (ρ : ℝ)) :=
    hlin_le.trans (hquad_le.trans hexp_u)
  refine ⟨hk2, hk_ge, hdiam_le.trans ?_⟩
  have hprod := mul_le_mul_of_nonneg_right h_abs (Real.exp_pos (α * Real.sqrt (ρ : ℝ))).le
  rwa [← Real.exp_add, show (2 * ε / 3) * Real.sqrt (ρ : ℝ) + α * Real.sqrt (ρ : ℝ) =
    (α + 2 * ε / 3) * Real.sqrt (ρ : ℝ) by ring] at hprod

private theorem tendsto_pi_div_sqrt_two_mul :
    Tendsto (fun θ : ℝ ↦ Real.pi / Real.sqrt (2 * θ)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 Real.pi) := by
  have hcont_sqrt : ContinuousAt (fun θ : ℝ ↦ Real.sqrt (2 * θ)) (1 / 2) :=
    (Continuous.sqrt (continuous_const.mul continuous_id)).continuousAt
  have hne : Real.sqrt (2 * (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have hcont : ContinuousAt (fun θ : ℝ ↦ Real.pi / Real.sqrt (2 * θ)) (1 / 2) :=
    continuousAt_const.div hcont_sqrt hne
  have hval : Real.pi / Real.sqrt (2 * (1 / 2 : ℝ)) = Real.pi := by norm_num
  simpa only [hval] using hcont.continuousWithinAt.tendsto

/-! ### Main Theorem (`thm:main`) -/

/-- **Theorem 1.1** (`thm:main`, conditional part): for every $0 < \theta \le 1$ satisfying the
Bombieri--Vinogradov distribution hypotheses $\mathrm{BV}[\theta, \mathcal{P}]$ and
$\mathrm{BV}[\theta, E_2]$ and every $\varepsilon > 0$, one has
$$H_\rho(E_2) \le \exp\left(\left(\frac{\pi}{\sqrt{2\theta}} + \varepsilon\right)
\sqrt{\rho}\right)$$
for all sufficiently large integers $\rho$. Uses `PaperLib.SemiprimeSieve.sono_sieve_asymptotic`. -/
theorem main_theorem_conditional
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : SemiprimeSieve.BombieriVinogradovPrimes θ)
    (hbvE : SemiprimeSieve.BombieriVinogradovSemiprime θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℕ in Filter.atTop,
      SemiprimeSieve.clusterGapLimInf ρ ≤
        ENNReal.ofReal (Real.exp ((Real.pi / Real.sqrt (2 * θ) + ε) * Real.sqrt (ρ : ℝ))) := by
  let α : ℝ := Real.pi / Real.sqrt (2 * θ) + ε / 3
  have hsqrt_2θ_pos : 0 < Real.sqrt (2 * θ) := Real.sqrt_pos.mpr (by linarith)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let C₀ : ℝ := 2 * θ / Real.pi ^ 2
  have hC₀_pos : 0 < C₀ := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
  have hC₀_alpha : 1 < C₀ * α ^ 2 := by
    have hbase : Real.pi / Real.sqrt (2 * θ) < α := by dsimp [α]; linarith
    have hbase_pos : 0 < Real.pi / Real.sqrt (2 * θ) := div_pos Real.pi_pos hsqrt_2θ_pos
    have hsq_lt : (Real.pi / Real.sqrt (2 * θ)) ^ 2 < α ^ 2 :=
      pow_lt_pow_left₀ hbase hbase_pos.le two_ne_zero
    have h_id : C₀ * (Real.pi / Real.sqrt (2 * θ)) ^ 2 = 1 := by
      dsimp [C₀]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      field_simp [hθ₀.ne', Real.pi_ne_zero]
    nlinarith [mul_lt_mul_of_pos_left hsq_lt hC₀_pos]
  let δ₁ : ℝ := min (θ / Real.pi ^ 2) ((C₀ * α ^ 2 - 1) / (2 * α ^ 2))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min (div_pos hθ₀ (sq_pos_of_pos Real.pi_pos)) ?_
    exact div_pos (sub_pos.mpr hC₀_alpha) (by positivity)
  have hc₁_alpha : 1 < (C₀ - δ₁) * α ^ 2 := by
    have hle : δ₁ ≤ (C₀ * α ^ 2 - 1) / (2 * α ^ 2) := min_le_right _ _
    have hmul : δ₁ * α ^ 2 ≤ (C₀ * α ^ 2 - 1) / 2 := by
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg α)
      have heq : (C₀ * α ^ 2 - 1) / (2 * α ^ 2) * α ^ 2 = (C₀ * α ^ 2 - 1) / 2 := by
        field_simp [hα_pos.ne']
      linarith
    linarith [show (C₀ - δ₁) * α ^ 2 = C₀ * α ^ 2 - δ₁ * α ^ 2 by ring]
  obtain ⟨k₀, hk₀⟩ := exists_transfer_threshold hθ₀ hθ₁ hδ₁_pos
  let M : ℝ := max ((k₀ : ℝ) / α) (max 1 (8448 * (Real.log 2 + α) / (ε ^ 2 / 9)))
  let ρ₀ : ℕ := max 1 ⌈M ^ 2⌉₊
  refine Filter.eventually_atTop.mpr ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hceil_le : M ^ 2 ≤ (ρ : ℝ) := by
    have h1 : ⌈M ^ 2⌉₊ ≤ ρ := le_trans (le_max_right _ _) hρ
    exact (Nat.le_ceil (M ^ 2)).trans (by exact_mod_cast h1)
  have hM_le_sqrt : M ≤ Real.sqrt (ρ : ℝ) := Real.le_sqrt_of_sq_le hceil_le
  have hk₀_div_le : (k₀ : ℝ) / α ≤ Real.sqrt (ρ : ℝ) :=
    le_trans (le_max_left _ _) hM_le_sqrt
  have h1_le_sqrt : 1 ≤ Real.sqrt (ρ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_le_sqrt
  have hM₂_le_sqrt : 8448 * (Real.log 2 + α) / (ε ^ 2 / 9) ≤ Real.sqrt (ρ : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_le_sqrt
  let k : ℕ := ⌈Real.exp (α * Real.sqrt (ρ : ℝ))⌉₊
  obtain ⟨hk2, hk_ge_exp, hdiam_exp⟩ :=
    tupleDiam_primeShiftTuple_ceil_le hα_pos hε h1_le_sqrt hM₂_le_sqrt
  have hk_ge_k₀ : k₀ ≤ k := by
    have hk₀_le_arg : (k₀ : ℝ) ≤ α * Real.sqrt (ρ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk₀_div_le hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
    have hk₀_lt_k : (k₀ : ℝ) < (k : ℝ) := by
      have hexp := Real.add_one_le_exp (α * Real.sqrt (ρ : ℝ))
      linarith
    exact_mod_cast hk₀_lt_k.le
  obtain ⟨F, hF_cd, hF_out, hIF_pos, hF_ratio⟩ := hk₀ k hk_ge_k₀
  let η : ℝ := θ / (2 * (k : ℝ) ^ 2)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < min (1 / 4) (θ / 2) := by
    have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    refine lt_min ?_ ?_
    · dsimp [η]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · dsimp [η]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
  have h_alpha_sqrt_le_logk : α * Real.sqrt (ρ : ℝ) ≤ Real.log (k : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hk_ge_exp
    rwa [Real.log_exp] at hlog
  have h_rho_lt_ratio :
      (ρ : ℝ) <
        SemiprimeSieve.sonoFunctionalE k θ η F /
          ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) := by
    have hsq_le : (α * Real.sqrt (ρ : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_alpha_sqrt_le_logk 2
    have h_sq_eq : (α * Real.sqrt (ρ : ℝ)) ^ 2 = α ^ 2 * (ρ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hρ_pos.le]
    have hc₁_pos : 0 < C₀ - δ₁ := by
      have hδ₁_le : δ₁ ≤ θ / Real.pi ^ 2 := min_le_left _ _
      have hth_pos : 0 < θ / Real.pi ^ 2 := div_pos hθ₀ (sq_pos_of_pos Real.pi_pos)
      have hC₀_eq : C₀ = 2 * (θ / Real.pi ^ 2) := by dsimp [C₀]; ring
      linarith
    have h1 : (ρ : ℝ) < (C₀ - δ₁) * (α ^ 2 * (ρ : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right hc₁_alpha hρ_pos
      linarith
    have h2 : (C₀ - δ₁) * (α ^ 2 * (ρ : ℝ)) ≤ (C₀ - δ₁) * (Real.log (k : ℝ)) ^ 2 := by
      rw [← h_sq_eq]
      exact mul_le_mul_of_nonneg_left hsq_le hc₁_pos.le
    exact (h1.trans_le h2).trans_le hF_ratio
  have hpos :
      0 < SemiprimeSieve.sonoFunctionalE k θ η F -
        ((ρ : ℝ) * θ / 2) * SemiprimeSieve.sonoIntegralI k F := by
    have hden_pos : 0 < (θ / 2) * SemiprimeSieve.sonoIntegralI k F :=
      mul_pos (half_pos hθ₀) hIF_pos
    have hmul := (lt_div_iff₀ hden_pos).mp h_rho_lt_ratio
    linarith [show (ρ : ℝ) * ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) =
      ((ρ : ℝ) * θ / 2) * SemiprimeSieve.sonoIntegralI k F by ring]
  have hcluster :=
    clusterGapLimInf_le_tupleDiam_of_sono_pos hk2 (isAdmissibleTuple_primeShiftTuple k)
      hθ₀ hθ₁ hbvP hbvE hη₀ hη₁ ρ hF_cd hF_out hpos
  refine hcluster.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [α, show Real.pi / Real.sqrt (2 * θ) + ε / 3 + 2 * ε / 3 =
    Real.pi / Real.sqrt (2 * θ) + ε by ring] using hdiam_exp

/-- **Theorem 1.1** (`thm:main`, unconditional part): for every $\varepsilon > 0$, one has
$$H_\rho(E_2) \le \exp((\pi + \varepsilon)\sqrt{\rho})$$
for all sufficiently large integers $\rho$. Obtained by choosing $\theta < \frac{1}{2}$ close to
$\frac{1}{2}$ in `main_theorem_conditional` and invoking the Bombieri--Vinogradov theorem for
primes (`PaperLib.SemiprimeSieve.bombieri_vinogradov_primes_of_le_half`) and Motohashi's theorem
for $E_2$-numbers (`PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_of_le_half`),
together with `PaperLib.SemiprimeSieve.sono_sieve_asymptotic`. -/
theorem main_theorem_unconditional {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℕ in Filter.atTop,
      SemiprimeSieve.clusterGapLimInf ρ ≤
        ENNReal.ofReal (Real.exp ((Real.pi + ε) * Real.sqrt (ρ : ℝ))) := by
  have h_ioo : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)
  have h_lim :
      ∀ᶠ θ : ℝ in 𝓝[<] (1 / 2 : ℝ), Real.pi / Real.sqrt (2 * θ) < Real.pi + ε / 2 :=
    tendsto_pi_div_sqrt_two_mul.eventually (Iio_mem_nhds (by linarith))
  have h_neBot : (𝓝[<] (1 / 2 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨θ, ⟨hθ₀, hθ_lt⟩, hθ_pi⟩ := (Filter.Eventually.and h_ioo h_lim).exists
  have hθ_half : θ ≤ 1 / 2 := hθ_lt.le
  have hθ₁ : θ ≤ 1 := hθ_half.trans (by norm_num)
  have hbvP : SemiprimeSieve.BombieriVinogradovPrimes θ :=
    PaperLib.SemiprimeSieve.bombieri_vinogradov_primes_of_le_half hθ_half
  have hbvE : SemiprimeSieve.BombieriVinogradovSemiprime θ :=
    PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_of_le_half hθ_half
  filter_upwards [main_theorem_conditional hθ₀ hθ₁ hbvP hbvE (half_pos hε)] with ρ hρ
  refine hρ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  linarith

end Papers.arxiv_2609_35548

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02705.DiffusionLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Section 4 Component Weak Convergence

This module proves finite-measure weak convergence $\nu_{i,j}^{(n)} \Rightarrow \nu_{i,j}$ and
continuity-set convergence $\nu_{i,j}^{(n)}(E) \to \nu_{i,j}(E)$ (for $\nu_{i,j}(\partial E) = 0$)
for the four partitioned component measures $\nu_{1,1}^{(n)}, \nu_{2,1}^{(n)}, \nu_{1,2}^{(n)},
\nu_{2,2}^{(n)}$ of `arXiv:2601.02705v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02705.scaledCompFiniteMeasure11`, `scaledCompFiniteMeasure21`,
  `scaledCompFiniteMeasure12`, `scaledCompFiniteMeasure22`: `FiniteMeasure ℝ` packagings of
  $\nu_{i,j}^{(n+1)}$.
- `Papers.arxiv_2601_02705.limitCompFiniteMeasure11`, `limitCompFiniteMeasure21`,
  `limitCompFiniteMeasure12`, `limitCompFiniteMeasure22`: `FiniteMeasure ℝ` packagings of
  $\nu_{i,j}$.
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_scaledCompFiniteMeasure11`,
  `tendsto_scaledCompFiniteMeasure21`, `tendsto_scaledCompFiniteMeasure12`,
  `tendsto_scaledCompFiniteMeasure22`: weak convergence $\nu_{i,j}^{(n+1)} \Rightarrow \nu_{i,j}$
  in `FiniteMeasure ℝ`.
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_scaledCompMeasure11_of_null_frontier`,
  `tendsto_scaledCompMeasure21_of_null_frontier`,
  `tendsto_scaledCompMeasure12_of_null_frontier`,
  `tendsto_scaledCompMeasure22_of_null_frontier`: continuity-set convergence (repaired
  `\eqn{lim nu i,j}`).

## Source correspondence

* `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`):
  - Section 4 (`\eqn{lim nu i,j}`, lines 517–527 and 678–692): component weak convergence.

## Formalization notes

In Section 4 of `arXiv:2601.02705v1`, `\eqn{lim nu i,j}` (lines 520 and 678) claims
$\lim_{n \to \infty} \nu_{i,j}^{(n)}(E) = \nu_{i,j}(E)$ for all Borel sets
$E \in \mathcal{B}(\mathbb{R})$, whereas weak convergence guarantees setwise convergence only
on continuity sets satisfying $\nu_{i,j}(\partial E) = 0$ (see `Errata.lean` for a Borel
counterexample).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_02705

section ComponentWeakConvergence

private lemma integral_f11_pos {ld lu b1 b2 r12 : ℝ} (hld : 0 < ld) (hlu : ld < lu)
    (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x, f11 ld lu b1 b2 r12 x := by
  rw [integral_f11 hld.le]
  have hC0 := limitC0_pos hld hlu hb2 hr12 (b1 := b1)
  by_cases hb1 : b1 = 0
  · rw [ite_eq_right (not_not.mpr hb1)]; exact mul_pos hC0 hld
  · rw [ite_eq_left hb1]
    have hd : 0 < lu - ld := sub_pos.mpr hlu
    rcases lt_or_gt_of_ne hb1 with hneg | hpos
    · have h1 : Real.exp (b1 * (lu - ld)) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hd))
      have h2 : Real.exp (b1 * ld) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hld))
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hC0 h1) h2
    · have h1 : 0 < Real.exp (b1 * (lu - ld)) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hd))
      have h2 : 0 < Real.exp (b1 * ld) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hld))
      exact mul_pos (mul_pos hC0 h1) h2

private lemma integral_f21_pos {ld lu b1 b2 r12 : ℝ} (hld : 0 < ld) (hlu : ld < lu)
    (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x, f21 ld lu b1 b2 r12 x := by
  rw [integral_f21 hlu]
  have hC0 := limitC0_pos hld hlu hb2 hr12 (b1 := b1)
  have hd : 0 < lu - ld := sub_pos.mpr hlu
  by_cases hb1 : b1 = 0
  · rw [ite_eq_right (not_not.mpr hb1)]; exact mul_pos hC0 (half_pos hd)
  · rw [ite_eq_left hb1]
    have hx : -(b1 * (lu - ld)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb1 hd.ne')
    have hexp_gt : 1 - b1 * (lu - ld) < Real.exp (-(b1 * (lu - ld))) := by
      linarith [Real.add_one_lt_exp hx]
    have hmul := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (b1 * lu))
    have hexp_eq : Real.exp (-(b1 * (lu - ld))) * Real.exp (b1 * lu) = Real.exp (b1 * ld) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at hmul
    exact mul_pos hC0 (by linarith)

private lemma integral_f12_pos {ld lu b1 b2 r12 : ℝ} (hld : 0 < ld) (hlu : ld < lu)
    (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x, f12 ld lu b1 b2 r12 x := by
  rw [integral_f12 hlu hb2]
  have hC0 := limitC0_pos hld hlu hb2 hr12 (b1 := b1)
  have hpre : limitC0 ld lu b1 b2 r12 * r12 / b2 < 0 :=
    div_neg_of_pos_of_neg (mul_pos hC0 hr12) hb2
  have hmid : 0 < (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) := by
    by_cases hb1 : b1 = 0
    · rw [ite_eq_right (not_not.mpr hb1)]; exact inv_pos.mpr (sub_pos.mpr hlu)
    · rw [ite_eq_left hb1]; exact mul_pos (sq_pos_of_ne_zero hb1) (Real.exp_pos _)
  have hy : b2 * (lu - ld) ≠ 0 := mul_ne_zero hb2.ne (sub_pos.mpr hlu).ne'
  have hexp_gt := Real.add_one_lt_exp hy
  have htail : (Real.exp (b2 * (lu - ld)) - 1) / b2 - (lu - ld) < 0 := by
    rw [sub_lt_zero, div_lt_iff_of_neg hb2]
    linarith [hexp_gt]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hpre hmid) htail

private lemma integral_f22_pos {ld lu b1 b2 r12 : ℝ} (hld : 0 < ld) (hlu : ld < lu)
    (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x, f22 ld lu b1 b2 r12 x := by
  rw [integral_f22 hb2]
  have hC0 := limitC0_pos hld hlu hb2 hr12 (b1 := b1)
  have hpre : 0 < -(limitC0 ld lu b1 b2 r12 * r12 / b2) :=
    neg_pos.mpr (div_neg_of_pos_of_neg (mul_pos hC0 hr12) hb2)
  have hmid : 0 < (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) := by
    by_cases hb1 : b1 = 0
    · rw [ite_eq_right (not_not.mpr hb1)]; exact inv_pos.mpr (sub_pos.mpr hlu)
    · rw [ite_eq_left hb1]; exact mul_pos (sq_pos_of_ne_zero hb1) (Real.exp_pos _)
  have htail : 0 < (Real.exp (b2 * (lu - ld)) - 1) / b2 :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos hb2 (sub_pos.mpr hlu)))) hb2
  exact mul_pos (mul_pos hpre hmid) htail

private lemma integrable_exp_withDensity_ofReal {g : ℝ → ℝ} (hg : Measurable g)
    (hgnn : ∀ x, 0 ≤ g x) {θ : ℝ} (hint : Integrable (fun x ↦ Real.exp (θ * x) * g x)) :
    Integrable (fun x ↦ Real.exp (θ * x))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hg.aemeasurable (ae_of_all _ hgnn)]
  simpa only [smul_eq_mul, mul_comm (g _)] using hint

private lemma mgf_id_withDensity_ofReal {g : ℝ → ℝ} (hg : Measurable g)
    (hgnn : ∀ x, 0 ≤ g x) (θ : ℝ) :
    mgf id (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) θ =
      ∫ x, Real.exp (θ * x) * g x := by
  rw [mgf, TauCeti.Probability.integral_withDensity_ofReal hg.aemeasurable (ae_of_all _ hgnn)]
  simp only [id_eq, smul_eq_mul, mul_comm]

private lemma finiteMeasure_ne_zero_of_mass_pos {μ : FiniteMeasure ℝ}
    (hm : (0 : ℝ) < (μ : Measure ℝ).real Set.univ) : μ ≠ 0 := by
  intro h0
  rw [h0] at hm
  simp at hm

private lemma tendsto_finiteMeasure_of_tendsto_mgf {μs : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hμ_pos : (0 : ℝ) < (μ : Measure ℝ).real Set.univ) {δ : ℝ} (hδ : 0 < δ)
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (μ : Measure ℝ))
    (hμs_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μs n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μs n : Measure ℝ) t) atTop (𝓝 (mgf id (μ : Measure ℝ) t))) :
    Tendsto μs atTop (𝓝 μ) := by
  have hμ_ne : μ ≠ 0 := finiteMeasure_ne_zero_of_mass_pos hμ_pos
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hmass_real : Tendsto (fun n ↦ (μs n : Measure ℝ).real Set.univ) atTop
      (𝓝 ((μ : Measure ℝ).real Set.univ)) := by
    simpa [mgf_zero'] using hmgf 0 h0_mem
  have hmass_nn : Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) := by
    rw [← NNReal.tendsto_coe]
    refine hmass_real.congr fun n ↦ ?_
    rw [FiniteMeasure.measureReal_eq_coe_coeFn]; rfl
  have hev_ne : ∀ᶠ n in atTop, μs n ≠ 0 :=
    (hmass_real.eventually (lt_mem_nhds hμ_pos)).mono fun n hn ↦
      finiteMeasure_ne_zero_of_mass_pos hn
  have hnorm : Tendsto (fun n ↦ (μs n).normalize) atTop (𝓝 μ.normalize) := by
    refine tendsto_probabilityMeasure_of_tendsto_mgf hδ ?_ ?_ ?_
    · intro t ht
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero μ hμ_ne]
      exact (hμ_int t ht).smul_measure ENNReal.coe_ne_top
    · intro t ht
      filter_upwards [hμs_int t ht, hev_ne] with n hn_int hn_ne
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (μs n) hn_ne]
      exact hn_int.smul_measure ENNReal.coe_ne_top
    · intro t ht
      have hdiv : Tendsto (fun n ↦ ((μs n : Measure ℝ).real Set.univ)⁻¹ *
            mgf id (μs n : Measure ℝ) t) atTop
          (𝓝 (((μ : Measure ℝ).real Set.univ)⁻¹ * mgf id (μ : Measure ℝ) t)) :=
        (hmass_real.inv₀ hμ_pos.ne').mul (hmgf t ht)
      have hL : ((μ : Measure ℝ).real Set.univ)⁻¹ * mgf id (μ : Measure ℝ) t =
          mgf id (μ.normalize : Measure ℝ) t := by
        rw [mgf, mgf, FiniteMeasure.toMeasure_normalize_eq_of_ne_zero μ hμ_ne,
          integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
          FiniteMeasure.measureReal_eq_coe_coeFn]
        rfl
      rw [hL] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hev_ne] with n hn_ne
      rw [mgf, mgf, FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (μs n) hn_ne,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
        FiniteMeasure.measureReal_eq_coe_coeFn]
      rfl
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm hmass_nn

section CompMeasures

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Finite-measure packaging of `scaledCompMeasure11 (n + 1)` under `IsHeavyTraffic`. -/
def scaledCompFiniteMeasure11
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (n : ℕ) : FiniteMeasure ℝ :=
  ⟨scaledCompMeasure11 (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
    (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1)),
    isFiniteMeasure_scaledCompMeasure11 (n + 1)
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))⟩

/-- Finite-measure packaging of `scaledCompMeasure21 (n + 1)` under `IsHeavyTraffic`. -/
def scaledCompFiniteMeasure21
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (n : ℕ) : FiniteMeasure ℝ :=
  ⟨scaledCompMeasure21 (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
    (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1)),
    isFiniteMeasure_scaledCompMeasure21 (n + 1)
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))⟩

/-- Finite-measure packaging of `scaledCompMeasure12 (n + 1)` under `IsHeavyTraffic`. -/
def scaledCompFiniteMeasure12
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (n : ℕ) : FiniteMeasure ℝ :=
  ⟨scaledCompMeasure12 (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
    (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1)),
    isFiniteMeasure_scaledCompMeasure12 (n + 1)
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))⟩

/-- Finite-measure packaging of `scaledCompMeasure22 (n + 1)` under `IsHeavyTraffic`. -/
def scaledCompFiniteMeasure22
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (n : ℕ) : FiniteMeasure ℝ :=
  ⟨scaledCompMeasure22 (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
    (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1)),
    isFiniteMeasure_scaledCompMeasure22 (n + 1)
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))⟩

/-- Finite-measure packaging of `limitCompMeasure11`. -/
def limitCompFiniteMeasure11
    (_h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    FiniteMeasure ℝ :=
  ⟨limitCompMeasure11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til),
    MeasureTheory.isFiniteMeasure_withDensity_ofReal
      (integrable_f11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til)).hasFiniteIntegral⟩

/-- Finite-measure packaging of `limitCompMeasure21`. -/
def limitCompFiniteMeasure21
    (_h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    FiniteMeasure ℝ :=
  ⟨limitCompMeasure21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til),
    MeasureTheory.isFiniteMeasure_withDensity_ofReal
      (integrable_f21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til)).hasFiniteIntegral⟩

/-- Finite-measure packaging of `limitCompMeasure12`. -/
def limitCompFiniteMeasure12
    (_h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    FiniteMeasure ℝ :=
  ⟨limitCompMeasure12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til),
    MeasureTheory.isFiniteMeasure_withDensity_ofReal
      (integrable_f12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til)).hasFiniteIntegral⟩

/-- Finite-measure packaging of `limitCompMeasure22`. -/
def limitCompFiniteMeasure22
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    FiniteMeasure ℝ :=
  ⟨limitCompMeasure22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til),
    MeasureTheory.isFiniteMeasure_withDensity_ofReal
      (integrable_f22 (ld := ldTil) (lu := luTil) (b1 := b1)
        (r12 := rho12 lam1Til mu2Til) h.b2_neg).hasFiniteIntegral⟩

private lemma tendsto_scaledCompFiniteMeasure_of_density
    {μs : ℕ → FiniteMeasure ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g) (hg_pos : 0 < ∫ x, g x) {δ : ℝ} (hδ : 0 < δ)
    (hg_exp_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x) * g x))
    (hμs_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μs n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μs n : Measure ℝ) t) atTop
        (𝓝 (∫ x, Real.exp (t * x) * g x))) :
    Tendsto μs atTop
      (𝓝 ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (g x)),
        MeasureTheory.isFiniteMeasure_withDensity_ofReal hg_int.hasFiniteIntegral⟩) := by
  have hpos : (0 : ℝ) < (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).real Set.univ := by
    rw [TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hg_nn) MeasurableSet.univ
      hg_meas.aemeasurable, setIntegral_univ]
    exact hg_pos
  refine tendsto_finiteMeasure_of_tendsto_mgf hpos hδ
    (fun t ht ↦ integrable_exp_withDensity_ofReal hg_meas hg_nn (hg_exp_int t ht))
    hμs_int (fun t ht ↦ ?_)
  simpa only [FiniteMeasure.toMeasure_mk, mgf_id_withDensity_ofReal hg_meas hg_nn t] using
    hmgf t ht

/-- Weak convergence $\nu_{1,1}^{(n + 1)} \Rightarrow \nu_{1,1}$ in `FiniteMeasure ℝ`. -/
theorem IsHeavyTraffic.tendsto_scaledCompFiniteMeasure11
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (scaledCompFiniteMeasure11 h) atTop (𝓝 (limitCompFiniteMeasure11 h)) := by
  refine tendsto_scaledCompFiniteMeasure_of_density
    (measurable_f11 _ _ _ _ _) (f11_nonneg h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (integrable_f11 _ _ _ _ _)
    (integral_f11_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (mgfIntervalRadius_pos (b1 := b1) h.b2_neg)
    (fun t _ ↦ integrable_exp_mul_f11 _ _ _ _ _ t)
    (fun t _ ↦ Eventually.of_forall fun n ↦
      have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      integrable_exp_scaledCompMeasure11 (n + 1) (h.ld_pos hn) (h.ld_lt_lu hn)
        (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) t)
    (fun t ht ↦ ?_)
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr
    (h.tendsto_varphiComp11 (mem_Ioo_mgfIntervalRadius ht).2)
  change Tendsto _ atTop (𝓝 (∫ x, Real.exp (t * x) *
    f11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x)) at hlim
  simpa only [scaledCompFiniteMeasure11, FiniteMeasure.toMeasure_mk, varphiComp11_def] using hlim

/-- Weak convergence $\nu_{2,1}^{(n + 1)} \Rightarrow \nu_{2,1}$ in `FiniteMeasure ℝ`. -/
theorem IsHeavyTraffic.tendsto_scaledCompFiniteMeasure21
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (scaledCompFiniteMeasure21 h) atTop (𝓝 (limitCompFiniteMeasure21 h)) := by
  refine tendsto_scaledCompFiniteMeasure_of_density
    (measurable_f21 _ _ _ _ _) (f21_nonneg h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (integrable_f21 _ _ _ _ _)
    (integral_f21_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (mgfIntervalRadius_pos (b1 := b1) h.b2_neg)
    (fun t _ ↦ integrable_exp_mul_f21 _ _ _ _ _ t)
    (fun t _ ↦ Eventually.of_forall fun n ↦
      have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      integrable_exp_scaledCompMeasure21 (n + 1) (h.ld_pos hn) (h.ld_lt_lu hn)
        (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) t)
    (fun t ht ↦ ?_)
  have hmem := mem_Ioo_mgfIntervalRadius ht
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr (h.tendsto_varphiComp21 hmem.2)
  change Tendsto _ atTop (𝓝 (∫ x, Real.exp (t * x) *
    f21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x)) at hlim
  simpa only [scaledCompFiniteMeasure21, FiniteMeasure.toMeasure_mk, varphiComp21_def] using hlim

/-- Weak convergence $\nu_{1,2}^{(n + 1)} \Rightarrow \nu_{1,2}$ in `FiniteMeasure ℝ`. -/
theorem IsHeavyTraffic.tendsto_scaledCompFiniteMeasure12
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (scaledCompFiniteMeasure12 h) atTop (𝓝 (limitCompFiniteMeasure12 h)) := by
  refine tendsto_scaledCompFiniteMeasure_of_density
    (measurable_f12 _ _ _ _ _) (f12_nonneg h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (integrable_f12 _ _ _ _ _)
    (integral_f12_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (mgfIntervalRadius_pos (b1 := b1) h.b2_neg)
    (fun t _ ↦ integrable_exp_mul_f12 _ _ _ _ _ t)
    (fun t _ ↦ Eventually.of_forall fun n ↦
      have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      integrable_exp_scaledCompMeasure12 (n + 1) (h.ld_pos hn) (h.ld_lt_lu hn)
        (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) t)
    (fun t ht ↦ ?_)
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr
    (h.tendsto_varphiComp12 (by linarith [(mem_Ioo_mgfIntervalRadius ht).1] : t + b2 ≠ 0))
  change Tendsto _ atTop (𝓝 (∫ x, Real.exp (t * x) *
    f12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x)) at hlim
  simpa only [scaledCompFiniteMeasure12, FiniteMeasure.toMeasure_mk, varphiComp12_def] using hlim

/-- Weak convergence $\nu_{2,2}^{(n + 1)} \Rightarrow \nu_{2,2}$ in `FiniteMeasure ℝ`. -/
theorem IsHeavyTraffic.tendsto_scaledCompFiniteMeasure22
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (scaledCompFiniteMeasure22 h) atTop (𝓝 (limitCompFiniteMeasure22 h)) := by
  refine tendsto_scaledCompFiniteMeasure_of_density
    (measurable_f22 _ _ _ _ _) (f22_nonneg h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (integrable_f22 (ld := ldTil) (lu := luTil) (b1 := b1)
      (r12 := rho12 lam1Til mu2Til) h.b2_neg)
    (integral_f22_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)
    (mgfIntervalRadius_pos (b1 := b1) h.b2_neg)
    (fun t ht ↦ integrable_exp_mul_f22 (mem_Ioo_mgfIntervalRadius ht).1)
    (fun t ht ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (h.eventually_rho2_mul_exp_div_sqrt_lt_one (mem_Ioo_mgfIntervalRadius ht).1)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      exact (integrable_exp_scaledCompMeasure22_iff (n + 1) (h.ld_pos hn1) (h.ld_lt_lu hn1)
        (h.lam1_pos hn1) (h.lam2_pos hn1) (h.mu1_pos hn1) (h.mu2_pos hn1)
        (h.rho2_lt_one hn1) t).mpr (hN (n + 1) (by omega)))
    (fun t ht ↦ ?_)
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr
    (h.tendsto_varphiComp22 (mem_Ioo_mgfIntervalRadius ht).1)
  change Tendsto _ atTop (𝓝 (∫ x, Real.exp (t * x) *
    f22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x)) at hlim
  simpa only [scaledCompFiniteMeasure22, FiniteMeasure.toMeasure_mk, varphiComp22_def] using hlim

/-- Continuity-set convergence for the lower-region level-1 measure $\nu_{1,1}^{(n)}$ on any
Borel set $E \subseteq \mathbb{R}$ with $\nu_{1,1}(\partial E) = 0$. -/
theorem IsHeavyTraffic.tendsto_scaledCompMeasure11_of_null_frontier
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {E : Set ℝ}
    (hE : limitCompMeasure11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ scaledCompMeasure11 n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
      atTop (𝓝 (limitCompMeasure11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) E)) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      h.tendsto_scaledCompFiniteMeasure11 hE)

/-- Continuity-set convergence for the middle-region level-1 measure $\nu_{2,1}^{(n)}$ on any
Borel set $E \subseteq \mathbb{R}$ with $\nu_{2,1}(\partial E) = 0$. -/
theorem IsHeavyTraffic.tendsto_scaledCompMeasure21_of_null_frontier
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {E : Set ℝ}
    (hE : limitCompMeasure21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ scaledCompMeasure21 n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
      atTop (𝓝 (limitCompMeasure21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) E)) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      h.tendsto_scaledCompFiniteMeasure21 hE)

/-- Continuity-set convergence for the middle-region level-2 measure $\nu_{1,2}^{(n)}$ on any
Borel set $E \subseteq \mathbb{R}$ with $\nu_{1,2}(\partial E) = 0$. -/
theorem IsHeavyTraffic.tendsto_scaledCompMeasure12_of_null_frontier
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {E : Set ℝ}
    (hE : limitCompMeasure12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ scaledCompMeasure12 n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
      atTop (𝓝 (limitCompMeasure12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) E)) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      h.tendsto_scaledCompFiniteMeasure12 hE)

/-- Continuity-set convergence for the upper-region level-2 measure $\nu_{2,2}^{(n)}$ on any
Borel set $E \subseteq \mathbb{R}$ with $\nu_{2,2}(\partial E) = 0$. -/
theorem IsHeavyTraffic.tendsto_scaledCompMeasure22_of_null_frontier
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {E : Set ℝ}
    (hE : limitCompMeasure22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ scaledCompMeasure22 n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
      atTop (𝓝 (limitCompMeasure22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) E)) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      h.tendsto_scaledCompFiniteMeasure22 hE)

end CompMeasures

end ComponentWeakConvergence

end Papers.arxiv_2601_02705

end

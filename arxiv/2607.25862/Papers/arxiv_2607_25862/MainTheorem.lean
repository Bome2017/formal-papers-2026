module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CircleDegreeHolder
public import Papers.arxiv_2607_25862.Autocorrelation

import Papers.arxiv_2607_25862.CriticalBarycenter
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Failure of Universal Fourier Summation at Hölder Exponent $1/3$

This module formalizes Section 4 ("Proof of the main theorem") and Theorem 1.1
(`no_universal_fourier_summation_holder_third`) of Frank–Ivanisvili, proving that no universal
linear Fourier summation process satisfying Brezis's Open Problem 5.6 assumptions recovers the
topological winding number $\deg f$ for all $f \in C^{0,1/3}(\mathbb{T}; \mathbb{S}^1)$.

## Main declarations

* `Papers.arxiv_2607_25862.oddRealMultiplier`: symmetrized real odd multiplier
  $\widetilde{q}(n) = \frac{1}{2}\mathrm{Re}(q(n) - q(-n))$.
* `Papers.arxiv_2607_25862.baire_localization`: Lemma 4.1 (Baire category uniform bound on a
  ball $B(\varphi_0, r) \subset C^{0,1/3}(\mathbb{T}; \mathbb{R})$).
* `Papers.arxiv_2607_25862.transAvgSeq`,
  `Papers.arxiv_2607_25862.translation_averaging_identity`,
  `Papers.arxiv_2607_25862.translation_averaged_properties`: Lemma 4.2 and Proposition 4.3
  (translation-averaged multipliers $s_j$ centered at $g = e^{i\varphi_0}$).
* `Papers.arxiv_2607_25862.summable_fourier_degree_summation`,
  `Papers.arxiv_2607_25862.fourier_degree_summation_char`,
  `Papers.arxiv_2607_25862.tendsto_process_of_universal_char`: Remark 1.2(a) (absolute
  convergence under boundedness and forced pointwise convergence $\sigma_{n,\varepsilon} \to 1$
  on Fourier characters).
* `Papers.arxiv_2607_25862.no_universal_fourier_summation_holder_third`: Theorem 1.1.

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 1 (`\label{thm:main}`, Remark 1.2(a)): Theorem 1.1 and Fourier character checks.
  * Section 4.1: reduction to real odd multipliers.
  * Section 4.2: Lemma 4.1 (Baire localization).
  * Section 4.3: Lemma 4.2 and
    Proposition 4.3 (translation averaging).
  * Section 4.4: Proof of Theorem 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Reduction to Real Odd Multipliers (Section 4.1) -/

/-- Equation (`eq:odd-part`): symmetrized real odd part
$\widetilde{q}(n) := \frac{1}{2}\mathrm{Re}(q(n) - q(-n))$ of a sequence $q : \mathbb{Z} \to
\mathbb{C}$. -/
@[expose] def oddRealMultiplier (q : ℤ → ℂ) (n : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (q n - q (-n)).re

theorem oddRealMultiplier_def (q : ℤ → ℂ) (n : ℤ) :
    oddRealMultiplier q n = (1 / 2 : ℝ) * (q n - q (-n)).re := rfl

/-- $\widetilde{q}$ is an odd sequence on $\mathbb{Z}$. -/
theorem oddRealMultiplier_odd (q : ℤ → ℂ) (n : ℤ) :
    oddRealMultiplier q (-n) = -oddRealMultiplier q n := by
  simp only [oddRealMultiplier, neg_neg, Complex.sub_re]
  ring

/-- Uniform bound preservation: if $\|q(n)\| \le M$ for all $n \in \mathbb{Z}$, then
$|\widetilde{q}(n)| \le M$ for all $n \in \mathbb{Z}$. -/
theorem abs_oddRealMultiplier_le {q : ℤ → ℂ} {M : ℝ} (hq : ∀ n : ℤ, ‖q n‖ ≤ M) (n : ℤ) :
    |oddRealMultiplier q n| ≤ M := by
  rw [oddRealMultiplier, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hre : |(q n - q (-n)).re| ≤ 2 * M := by
    calc |(q n - q (-n)).re| ≤ ‖q n - q (-n)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖q n‖ + ‖q (-n)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hq n) (hq (-n))
      _ = 2 * M := by ring
  linarith

/-- Pointwise convergence preservation: if $q_j(n) \to n$ in $\mathbb{C}$ for every
$n \in \mathbb{Z}$, then $\widetilde{q}_j(n) \to n$ in $\mathbb{R}$ for every $n \in \mathbb{Z}$. -/
theorem tendsto_oddRealMultiplier {q : ℕ → ℤ → ℂ}
    (hq : ∀ n : ℤ, Tendsto (fun j : ℕ ↦ q j n) atTop (𝓝 (n : ℂ))) (n : ℤ) :
    Tendsto (fun j : ℕ ↦ oddRealMultiplier (q j) n) atTop (𝓝 (n : ℝ)) := by
  have hsub : Tendsto (fun j : ℕ ↦ (q j n - q j (-n)).re) atTop
      (𝓝 (((n : ℂ) - ((-n : ℤ) : ℂ)).re)) :=
    (Complex.continuous_re.tendsto _).comp ((hq n).sub (hq (-n)))
  have hlim : (((n : ℂ) - ((-n : ℤ) : ℂ)).re) = 2 * (n : ℝ) := by
    push_cast
    simp
    ring
  rw [hlim] at hsub
  simpa [oddRealMultiplier] using hsub.const_mul (1 / 2 : ℝ)

/-- Quadratic form identity for $\widetilde{q}$:
$Q_{\widetilde{q}}(f) = \frac{1}{2}\mathrm{Re}(Q_q(f) - Q_q(\overline{f}))$. -/
theorem quadMultiplier_oddRealMultiplier {q : ℤ → ℂ} {M : ℝ} (hq : ∀ n : ℤ, ‖q n‖ ≤ M)
    (f : C(Torus, Circle)) :
    quadMultiplier (fun n ↦ (oddRealMultiplier q n : ℂ)) (fun x ↦ (f x : ℂ)) =
      (((1 / 2 : ℝ) * (quadMultiplier q (fun x ↦ (f x : ℂ)) -
        quadMultiplier q (fun x ↦ starRingEnd ℂ (f x))).re : ℝ) : ℂ) := by
  let fC : C(Torus, ℂ) := ⟨fun x ↦ (f x : ℂ), by fun_prop⟩
  let fConj : C(Torus, ℂ) := ⟨fun x ↦ starRingEnd ℂ (f x), by fun_prop⟩
  have hs1 : Summable (fun n : ℤ ↦ q n * (‖fourierCoeff fC n‖ ^ 2 : ℂ)) :=
    summable_quadMultiplier hq fC
  have hs2 : Summable (fun n : ℤ ↦ q n * (‖fourierCoeff fConj n‖ ^ 2 : ℂ)) :=
    summable_quadMultiplier hq fConj
  have hterm_conj (n : ℤ) :
      q (-n) * (‖fourierCoeff fConj (-n)‖ ^ 2 : ℂ) = q (-n) * (‖fourierCoeff fC n‖ ^ 2 : ℂ) := by
    dsimp [fC, fConj]
    rw [norm_fourierCoeff_conj, neg_neg]
  have hs2' : Summable (fun n : ℤ ↦ q (-n) * (‖fourierCoeff fC n‖ ^ 2 : ℂ)) :=
    ((Equiv.neg ℤ).summable_iff.mpr hs2).congr hterm_conj
  have hconj_eq :
      (∑' n : ℤ, q n * (‖fourierCoeff fConj n‖ ^ 2 : ℂ)) =
        ∑' n : ℤ, q (-n) * (‖fourierCoeff fC n‖ ^ 2 : ℂ) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ q n * (‖fourierCoeff fConj n‖ ^ 2 : ℂ))]
    exact tsum_congr hterm_conj
  have hdiff :
      quadMultiplier q (fun x ↦ (f x : ℂ)) - quadMultiplier q (fun x ↦ starRingEnd ℂ (f x)) =
        ∑' n : ℤ, (q n - q (-n)) * (‖fourierCoeff fC n‖ ^ 2 : ℂ) := by
    change (∑' n : ℤ, q n * (‖fourierCoeff fC n‖ ^ 2 : ℂ)) -
        (∑' n : ℤ, q n * (‖fourierCoeff fConj n‖ ^ 2 : ℂ)) = _
    rw [hconj_eq, ← hs1.tsum_sub hs2']
    refine tsum_congr fun n ↦ ?_
    ring
  have hs_diff : Summable (fun n : ℤ ↦ (q n - q (-n)) * (‖fourierCoeff fC n‖ ^ 2 : ℂ)) :=
    (hs1.sub hs2').congr fun n ↦ (sub_mul _ _ _).symm
  have hre :
      (quadMultiplier q (fun x ↦ (f x : ℂ)) -
        quadMultiplier q (fun x ↦ starRingEnd ℂ (f x))).re =
        ∑' n : ℤ, (q n - q (-n)).re * ‖fourierCoeff fC n‖ ^ 2 := by
    rw [hdiff, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs_diff]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre, ← tsum_mul_left, Complex.ofReal_tsum, quadMultiplier_def]
  refine tsum_congr fun n ↦ ?_
  dsimp [oddRealMultiplier, fC]
  push_cast
  ring

/-! ### 2. Baire-Category Localization (Section 4.2, Lemma 4.1) -/

private lemma norm_circleExp_sub_le (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  have hdiff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ by
      rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  rw [Circle.coe_exp, Circle.coe_exp, ← dist_eq_norm]
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma continuous_re_quadMultiplier_circleExp {q : ℤ → ℝ} {M : ℝ}
    (hq : ∀ n : ℤ, |q n| ≤ M) :
    Continuous (fun φ : HolderSpace (1 / 3 : ℝ≥0) ↦
      (quadMultiplier (fun n : ℤ ↦ (q n : ℂ))
        (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re) := by
  let C : ℝ := 2 * (|M| + 1)
  have hC : 0 < C := by positivity
  have hq' (n : ℤ) : ‖(q n : ℂ)‖ ≤ |M| + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hq n, le_abs_self M]
  let Φ (u : HolderSpace (1 / 3 : ℝ≥0)) : C(Torus, ℂ) :=
    ⟨fun x ↦ (Circle.exp (u x) : ℂ), by fun_prop⟩
  have hlip : ∀ φ ψ : HolderSpace (1 / 3 : ℝ≥0),
      dist ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ φ)).re)
        ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ ψ)).re) ≤ C * dist φ ψ := by
    intro φ ψ
    have hpt (x : Torus) : ‖Φ φ x - Φ ψ x‖ ≤ dist φ ψ := by
      calc ‖Φ φ x - Φ ψ x‖
          ≤ |φ x - ψ x| := norm_circleExp_sub_le (φ x) (ψ x)
        _ = ‖(φ - ψ) x‖ := by
            rw [TauCeti.HolderSpace.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖φ - ψ‖ := TauCeti.HolderSpace.norm_apply_le (φ - ψ) x
        _ = dist φ ψ := (dist_eq_norm φ ψ).symm
    have hL2 :
        (∫ x : Torus, ‖Φ φ x - Φ ψ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) ≤
          dist φ ψ := by
      have hint1 : Integrable (fun x : Torus ↦ ‖Φ φ x - Φ ψ x‖ ^ 2) AddCircle.haarAddCircle :=
        ((Φ φ - Φ ψ).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono : (∫ x : Torus, ‖Φ φ x - Φ ψ x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
          dist φ ψ ^ 2 := by
        calc (∫ x : Torus, ‖Φ φ x - Φ ψ x‖ ^ 2 ∂AddCircle.haarAddCircle)
            ≤ ∫ _ : Torus, dist φ ψ ^ 2 ∂AddCircle.haarAddCircle :=
              integral_mono hint1 (integrable_const _) fun x ↦
                pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
          _ = dist φ ψ ^ 2 := by simp
      calc (∫ x : Torus, ‖Φ φ x - Φ ψ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ)
          ≤ (dist φ ψ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hmono (by positivity)
        _ = dist φ ψ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
            norm_num
    have hqm := norm_quadMultiplier_sub_le_of_unit hq' (Φ φ) (Φ ψ)
      (fun x ↦ Circle.norm_coe _) (fun x ↦ Circle.norm_coe _)
    rw [Real.dist_eq, ← Complex.sub_re]
    calc |(quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ φ) -
            quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ ψ)).re|
        ≤ ‖quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ φ) -
            quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * (|M| + 1) *
            (∫ x : Torus, ‖Φ φ x - Φ ψ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := hqm
      _ ≤ C * dist φ ψ := by
            dsimp [C]
            gcongr
  rw [Metric.continuous_iff]
  intro φ ε hε
  refine ⟨ε / C, div_pos hε hC, fun ψ hψ ↦ ?_⟩
  calc dist ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ ψ)).re)
        ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (Φ φ)).re)
      ≤ C * dist ψ φ := hlip ψ φ
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hψ hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Lemma 4.1 (`lem:baire-ball`, Baire localization): if real sequences $q_j$ satisfy
$\sup_n |q_j(n)| < \infty$ for each $j$ and $\mathrm{Re} Q_{q_j}(e^{i\varphi}) \to 0$
for every $\varphi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$, then there exist $\varphi_0 \in
C^{0,1/3}(\mathbb{T}; \mathbb{R})$, $r > 0$, and $M > 0$ such that
$|\mathrm{Re} Q_{q_j}(e^{i(\varphi_0 + \eta)})| \le M$ for all $j$ and all
$\|\eta\|_{C^{0,1/3}} < r$. -/
theorem baire_localization {q : ℕ → ℤ → ℝ}
    (hq_bdd : ∀ j : ℕ, ∃ Mj : ℝ, ∀ n : ℤ, |q j n| ≤ Mj)
    (hq_zero : ∀ φ : HolderSpace (1 / 3 : ℝ≥0),
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re)
        atTop (𝓝 0)) :
    ∃ (φ₀ : HolderSpace (1 / 3 : ℝ≥0)) (r M : ℝ),
      0 < r ∧ 0 < M ∧
      ∀ (j : ℕ) (η : HolderSpace (1 / 3 : ℝ≥0)),
        ‖η‖ < r →
        |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
          (fun x : Torus ↦ (Circle.exp ((φ₀ + η) x) : ℂ))).re| ≤ M := by
  let E (N : ℕ) : Set (HolderSpace (1 / 3 : ℝ≥0)) :=
    {φ | ∀ j : ℕ,
      |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
        (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re| ≤ (N : ℝ)}
  have hclosed (N : ℕ) : IsClosed (E N) := by
    have heq : E N = ⋂ j : ℕ,
        {φ : HolderSpace (1 / 3 : ℝ≥0) |
          |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
            (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re| ≤ (N : ℝ)} := by
      ext φ
      simp [E]
    rw [heq]
    refine isClosed_iInter fun j ↦ ?_
    obtain ⟨Mj, hMj⟩ := hq_bdd j
    exact isClosed_Iic.preimage (continuous_re_quadMultiplier_circleExp hMj).norm
  have huniv : (⋃ N : ℕ, E N) = Set.univ := by
    ext φ
    simp only [mem_univ, iff_true, mem_iUnion]
    let a (j : ℕ) : ℝ :=
      (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
        (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (hq_zero φ)) 1 zero_lt_one
    let S := Finset.range (J + 1)
    have h0mem : 0 ∈ S := Finset.mem_range.mpr (Nat.zero_lt_succ J)
    have hSne : S.Nonempty := ⟨0, h0mem⟩
    let B : ℝ := S.sup' hSne (fun j ↦ |a j|) + 1
    have hB (j : ℕ) : |a j| ≤ B := by
      rcases le_or_gt j J with hj | hj
      · have hle : |a j| ≤ S.sup' hSne (fun k ↦ |a k|) :=
          Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        linarith
      · have hlt := hJ j hj.le
        rw [Real.dist_eq, sub_zero] at hlt
        have hnonneg : 0 ≤ S.sup' hSne (fun k ↦ |a k|) :=
          (abs_nonneg (a 0)).trans (Finset.le_sup' (fun k ↦ |a k|) h0mem)
        linarith
    refine ⟨⌈B⌉₊, fun j ↦ ?_⟩
    exact (hB j).trans (Nat.le_ceil B)
  obtain ⟨N, φ₀, hφ₀N⟩ := nonempty_interior_of_iUnion_of_closed hclosed huniv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior φ₀ hφ₀N
  refine ⟨φ₀, r, (N : ℝ) + 1, hr, by positivity, fun j η hη ↦ ?_⟩
  have hmem : φ₀ + η ∈ Metric.ball φ₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hη
  have hEN : φ₀ + η ∈ E N := interior_subset (hball hmem)
  exact (hEN j).trans (by linarith)

/-! ### 3. Translation Averaging (Section 4.3, Lemma 4.2 and Proposition 4.3) -/

/-- Equation (`eq:sj-definition`): translation-averaged multiplier sequence
$s(n) := \frac{1}{2}\sum_{m \in \mathbb{Z}} |\widehat{g}(m)|^2 (q(m + n) - q(m - n))$. -/
@[expose] def transAvgSeq (g : C(Torus, Circle)) (q : ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑' m : ℤ, ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 *
    (q (m + n) - q (m - n))

theorem transAvgSeq_def (g : C(Torus, Circle)) (q : ℤ → ℝ) (n : ℤ) :
    transAvgSeq g q n =
      (1 / 2 : ℝ) * ∑' m : ℤ, ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 *
        (q (m + n) - q (m - n)) := rfl

private lemma parseval_torus_memLp {f : Torus → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ∫ x : Torus, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let fLp : Lp ℂ 2 AddCircle.haarAddCircle := hf.toLp f
  have h := tsum_sq_fourierCoeff fLp
  have heq : (fun i : ℤ ↦ ‖fourierCoeff fLp i‖ ^ 2) = fun i : ℤ ↦ ‖fourierCoeff f i‖ ^ 2 := by
    ext i
    rw [fourierCoeff_congr_ae hf.coeFn_toLp]
  rw [heq] at h
  refine h.trans (integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_))
  dsimp only
  rw [hx]

private lemma parseval_torus (f : C(Torus, ℂ)) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ∫ x : Torus, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle :=
  parseval_torus_memLp (MemLp.of_bound
    (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm))

private lemma summable_norm_sq_fourierCoeff_memLp {f : Torus → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ 2) := by
  let fLp : Lp ℂ 2 AddCircle.haarAddCircle := hf.toLp f
  exact (hasSum_sq_fourierCoeff fLp).summable.congr fun i ↦ by
    rw [fourierCoeff_congr_ae hf.coeFn_toLp]

private lemma summable_quadMultiplier_memLp {q : ℤ → ℂ} {M : ℝ} (hq : ∀ n : ℤ, ‖q n‖ ≤ M)
    {f : Torus → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    Summable (fun n : ℤ ↦ q n * (‖fourierCoeff f n‖ ^ 2 : ℂ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (q 0)).trans (hq 0)
  refine Summable.of_norm_bounded ((summable_norm_sq_fourierCoeff_memLp hf).mul_left M) fun n ↦ ?_
  rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hq n) (sq_nonneg _)

private lemma tsum_norm_sq_fourierCoeff_circle (g : C(Torus, Circle)) :
    ∑' m : ℤ, ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 = 1 := by
  let gC : C(Torus, ℂ) := ⟨fun x ↦ (g x : ℂ), by fun_prop⟩
  change ∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 = 1
  rw [parseval_torus gC]
  simp [gC]

/-- The translation-averaged sequence $s$ is odd on $\mathbb{Z}$. -/
theorem transAvgSeq_odd (g : C(Torus, Circle)) (q : ℤ → ℝ) (n : ℤ) :
    transAvgSeq g q (-n) = -transAvgSeq g q n := by
  rw [transAvgSeq_def, transAvgSeq_def]
  have heq : (fun m : ℤ ↦ ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 *
      (q (m + -n) - q (m - -n))) =
      fun m : ℤ ↦ (-1 : ℝ) * (‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 *
        (q (m + n) - q (m - n))) := by
    ext m
    rw [← sub_eq_add_neg, sub_neg_eq_add]
    ring
  rw [heq, tsum_mul_left]
  ring

/-- Uniform bound preservation for $s$: if $|q(n)| \le M_q$ for all $n \in \mathbb{Z}$, then
$|s(n)| \le M_q$ for all $n \in \mathbb{Z}$. -/
theorem abs_transAvgSeq_le (g : C(Torus, Circle)) {q : ℤ → ℝ} {Mq : ℝ}
    (hq : ∀ n : ℤ, |q n| ≤ Mq) (n : ℤ) :
    |transAvgSeq g q n| ≤ Mq := by
  let gC : C(Torus, ℂ) := ⟨fun x ↦ (g x : ℂ), by fun_prop⟩
  have hMq0 : 0 ≤ Mq := (abs_nonneg (q 0)).trans (hq 0)
  have hsum_maj : Summable (fun m : ℤ ↦ ‖fourierCoeff gC m‖ ^ 2 * (2 * Mq)) :=
    (summable_norm_sq_fourierCoeff gC).mul_right (2 * Mq)
  have hbound (m : ℤ) :
      ‖‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))‖ ≤
        ‖fourierCoeff gC m‖ ^ 2 * (2 * Mq) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hdiff : |q (m + n) - q (m - n)| ≤ 2 * Mq := by
      calc |q (m + n) - q (m - n)| ≤ |q (m + n)| + |q (m - n)| := abs_sub _ _
        _ ≤ Mq + Mq := add_le_add (hq _) (hq _)
        _ = 2 * Mq := by ring
    exact mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
  have hsum : Summable (fun m : ℤ ↦ ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))) :=
    hsum_maj.of_norm_bounded hbound
  have hle : |∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))| ≤ 2 * Mq := by
    calc |∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))|
        ≤ ∑' m : ℤ, ‖‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 * (2 * Mq) :=
          hsum.norm.tsum_le_tsum hbound hsum_maj
      _ = (∑' m : ℤ, ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2) * (2 * Mq) :=
          tsum_mul_right
      _ = 1 * (2 * Mq) := by rw [tsum_norm_sq_fourierCoeff_circle g]
      _ = 2 * Mq := one_mul _
  rw [transAvgSeq_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  change (1 / 2 : ℝ) * |∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n))| ≤ Mq
  linarith

private def prodShiftFun (u : C(Torus, ℂ)) (v : Torus → ℂ) (ω x : Torus) : ℂ :=
  u x * v (x + ω)

private lemma memLp_prodShiftFun (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) (ω : Torus) :
    MemLp (prodShiftFun u v ω) 2 AddCircle.haarAddCircle := by
  have hm : AEStronglyMeasurable (prodShiftFun u v ω) AddCircle.haarAddCircle :=
    u.continuous.aestronglyMeasurable.mul
      (hv_meas.comp_measurePreserving
        (measurePreserving_add_right AddCircle.haarAddCircle ω))
  refine MemLp.of_bound hm ‖u‖ (ae_of_all _ fun x ↦ ?_)
  rw [prodShiftFun, norm_mul, hv_unit (x + ω), mul_one]
  exact u.norm_coe_le_norm x

private lemma measurePreserving_snd_add_fst :
    MeasurePreserving (fun p : Torus × Torus ↦ p.2 + p.1)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) AddCircle.haarAddCircle where
  measurable := by fun_prop
  map_eq := by
    ext s hs
    have hm : Measurable (fun p : Torus × Torus ↦ p.2 + p.1) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
    have hrow (ω : Torus) :
        AddCircle.haarAddCircle
          (Prod.mk ω ⁻¹' ((fun p : Torus × Torus ↦ p.2 + p.1) ⁻¹' s)) =
          AddCircle.haarAddCircle s :=
      (measurePreserving_add_right (AddCircle.haarAddCircle : Measure Torus) ω).measure_preimage
        hs.nullMeasurableSet
    simp_rw [hrow]
    simp

private lemma fourierCoeff_prodShiftFun_eq (u : C(Torus, ℂ)) (v : Torus → ℂ) (ω : Torus)
    (k : ℤ) :
    fourierCoeff (prodShiftFun u v ω) k =
      ∫ y : Torus, (fourier (-k) (y - ω) * u (y - ω)) * v y ∂AddCircle.haarAddCircle := by
  rw [fourierCoeff]
  have hshift := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun y : Torus ↦ (fourier (-k) (y - ω) * u (y - ω)) * v y) ω
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hshift
  simp [prodShiftFun, smul_eq_mul, add_sub_cancel_right, mul_assoc]

private lemma continuous_fourierCoeff_prodShiftFun (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) (k : ℤ) :
    Continuous (fun ω : Torus ↦ fourierCoeff (prodShiftFun u v ω) k) := by
  simp_rw [fourierCoeff_prodShiftFun_eq]
  refine continuous_iff_continuousAt.mpr fun ω₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ ‖u‖) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun ω ↦ ?_
    have hcont : Continuous (fun y : Torus ↦ fourier (-k) (y - ω) * u (y - ω)) :=
      ((map_continuous (fourier (-k))).comp (continuous_id.sub continuous_const)).mul
        (u.continuous.comp (continuous_id.sub continuous_const))
    exact hcont.aestronglyMeasurable.mul hv_meas
  · refine Eventually.of_forall fun ω ↦ ae_of_all _ fun y ↦ ?_
    rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, hv_unit y, mul_one]
    exact u.norm_coe_le_norm (y - ω)
  · refine ae_of_all _ fun y ↦ ?_
    have hc1 : ContinuousAt (fun ω : Torus ↦ fourier (-k) (y - ω)) ω₀ :=
      (map_continuous (fourier (-k))).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    have hc2 : ContinuousAt (fun ω : Torus ↦ u (y - ω)) ω₀ :=
      u.continuous.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    exact (hc1.mul hc2).mul continuousAt_const

private lemma fourierCoeff_fourierCoeff_prodShiftFun (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) (k n : ℤ) :
    fourierCoeff
      (⟨fun ω : Torus ↦ fourierCoeff (prodShiftFun u v ω) k,
        continuous_fourierCoeff_prodShiftFun u hv_meas hv_unit k⟩ : C(Torus, ℂ)) n =
      fourierCoeff u (k - n) * fourierCoeff v n := by
  have hf_inner (ω : Torus) :
      (⟨fun ω' : Torus ↦ fourierCoeff (prodShiftFun u v ω') k,
        continuous_fourierCoeff_prodShiftFun u hv_meas hv_unit k⟩ : C(Torus, ℂ)) ω =
        ∫ x : Torus, fourier (-k) x * (u x * v (x + ω)) ∂AddCircle.haarAddCircle := by
    dsimp only [ContinuousMap.coe_mk]
    rw [fourierCoeff]
    simp_rw [prodShiftFun, smul_eq_mul]
  rw [fourierCoeff]
  simp_rw [hf_inner, smul_eq_mul]
  have hprod : Integrable (fun p : Torus × Torus ↦
      fourier (-n) p.1 * (fourier (-k) p.2 * (u p.2 * v (p.2 + p.1))))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    refine Integrable.of_bound ?_ ‖u‖ (ae_of_all _ fun p ↦ ?_)
    · exact ((map_continuous (fourier (-n))).comp continuous_fst).aestronglyMeasurable.mul
        (((map_continuous (fourier (-k))).comp continuous_snd).aestronglyMeasurable.mul
          ((u.continuous.comp continuous_snd).aestronglyMeasurable.mul
            (hv_meas.comp_measurePreserving measurePreserving_snd_add_fst)))
    · rw [norm_mul, norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe,
        Circle.norm_coe, one_mul, one_mul, hv_unit (p.2 + p.1), mul_one]
      exact u.norm_coe_le_norm p.2
  have hpull : (∫ ω : Torus, fourier (-n) ω *
      (∫ x : Torus, fourier (-k) x * (u x * v (x + ω)) ∂AddCircle.haarAddCircle)
      ∂AddCircle.haarAddCircle) =
      ∫ ω : Torus, ∫ x : Torus,
        fourier (-n) ω * (fourier (-k) x * (u x * v (x + ω))) ∂AddCircle.haarAddCircle
      ∂AddCircle.haarAddCircle :=
    integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul _ _).symm)
  rw [hpull, integral_integral_swap hprod]
  have hinner (x : Torus) :
      (∫ ω : Torus, fourier (-n) ω * (fourier (-k) x * (u x * v (x + ω)))
        ∂AddCircle.haarAddCircle) =
        (fourier (-(k - n)) x * u x) * fourierCoeff v n := by
    have hshift :
        (∫ ω : Torus, fourier (-n) ω * (fourier (-k) x * (u x * v (x + ω)))
          ∂AddCircle.haarAddCircle) =
        ∫ y : Torus, (fourier (-(k - n)) x * u x) * (fourier (-n) y * v y)
          ∂AddCircle.haarAddCircle := by
      have htrans := integral_add_left_eq_self (μ := AddCircle.haarAddCircle)
        (fun y : Torus ↦ (fourier (-(k - n)) x * u x) * (fourier (-n) y * v y)) x
      refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans htrans
      have hchar : fourier (-(k - n)) x * fourier (-n) (x + ω) =
          fourier (-n) ω * fourier (-k) x := by
        induction x using QuotientAddGroup.induction_on' with
        | H x =>
          induction ω using QuotientAddGroup.induction_on' with
          | H ω =>
            rw [← AddCircle.coe_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
              fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
      calc fourier (-n) ω * (fourier (-k) x * (u x * v (x + ω)))
          = (fourier (-n) ω * fourier (-k) x) * (u x * v (x + ω)) := by ring
        _ = (fourier (-(k - n)) x * fourier (-n) (x + ω)) * (u x * v (x + ω)) := by rw [hchar]
        _ = (fourier (-(k - n)) x * u x) * (fourier (-n) (x + ω) * v (x + ω)) := by ring
    rw [hshift, integral_const_mul, fourierCoeff]
    congr 1
  simp_rw [hinner]
  rw [integral_mul_const, fourierCoeff]
  congr 1

private lemma integral_norm_sq_fourierCoeff_prodShiftFun (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) (k : ℤ) :
    ∫ ω : Torus, ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∑' n : ℤ, ‖fourierCoeff u (k - n)‖ ^ 2 * ‖fourierCoeff v n‖ ^ 2 := by
  let ck : C(Torus, ℂ) :=
    ⟨fun ω : Torus ↦ fourierCoeff (prodShiftFun u v ω) k,
      continuous_fourierCoeff_prodShiftFun u hv_meas hv_unit k⟩
  have hp := parseval_torus ck
  change ∑' n : ℤ, ‖fourierCoeff ck n‖ ^ 2 =
    ∫ ω : Torus, ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 ∂AddCircle.haarAddCircle at hp
  rw [← hp]
  refine tsum_congr fun n ↦ ?_
  rw [fourierCoeff_fourierCoeff_prodShiftFun u hv_meas hv_unit, norm_mul, mul_pow]

private lemma summable_prod_fourierCoeff_sq (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv : MemLp v 2 AddCircle.haarAddCircle) :
    Summable (fun p : ℤ × ℤ ↦ ‖fourierCoeff u p.1‖ ^ 2 * ‖fourierCoeff v p.2‖ ^ 2) :=
  (summable_norm_sq_fourierCoeff u).mul_of_nonneg (summable_norm_sq_fourierCoeff_memLp hv)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)

private lemma continuous_re_quadMultiplier_of_continuous {q : ℤ → ℂ} {Mq : ℝ}
    (hq : ∀ n : ℤ, ‖q n‖ ≤ Mq) (ψ : Torus → C(Torus, ℂ))
    (hψ_unit : ∀ τ x : Torus, ‖ψ τ x‖ = 1)
    (hψ_cont : ∀ x : Torus, Continuous (fun τ : Torus ↦ ψ τ x)) :
    Continuous (fun τ : Torus ↦ (quadMultiplier q (ψ τ)).re) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  have hdom :
      ContinuousAt (fun τ : Torus ↦
        (∫ x : Torus, ‖ψ τ x - ψ τ₀ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ)) τ₀ := by
    refine ContinuousAt.rpow ?_ continuousAt_const (Or.inr (by positivity))
    refine continuousAt_of_dominated (bound := fun _ ↦ 4)
      (Eventually.of_forall fun τ ↦ ((ψ τ - ψ τ₀).continuous.norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _)
      (ae_of_all _ fun x ↦ ((hψ_cont x).continuousAt.sub continuousAt_const).norm.pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub : ‖ψ τ x - ψ τ₀ x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hψ_unit τ x, hψ_unit τ₀ x]; norm_num)
    nlinarith [norm_nonneg (ψ τ x - ψ τ₀ x)]
  have hdom0 : (∫ x : Torus, ‖ψ τ₀ x - ψ τ₀ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) = 0 :=
    by simp
  have hlim0 : Tendsto (fun τ : Torus ↦
      2 * Mq * (∫ x : Torus, ‖ψ τ x - ψ τ₀ x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ))
      (𝓝 τ₀) (𝓝 0) := by
    simpa [hdom0] using (hdom.tendsto.const_mul (2 * Mq))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hlim0
  rw [Real.norm_eq_abs, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_quadMultiplier_sub_le_of_unit hq (ψ τ) (ψ τ₀) (hψ_unit τ) (hψ_unit τ₀))

private lemma re_quadMultiplier_prodShiftFun_eq (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) {q : ℤ → ℝ} {Mq : ℝ} (hq : ∀ n : ℤ, |q n| ≤ Mq)
    (ω : Torus) :
    (quadMultiplier (fun k ↦ (q k : ℂ)) (prodShiftFun u v ω)).re =
      ∑' k : ℤ, q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 := by
  have hqc (k : ℤ) : ‖(q k : ℂ)‖ ≤ Mq := by simpa [Complex.norm_real] using hq k
  have hs := summable_quadMultiplier_memLp hqc (memLp_prodShiftFun u hv_meas hv_unit ω)
  rw [quadMultiplier_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

private lemma integrable_re_quadMultiplier_prodShiftFun (u : C(Torus, ℂ))
    (hu : ∀ x : Torus, ‖u x‖ = 1) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) {q : ℤ → ℝ} {Mq : ℝ} (hq : ∀ n : ℤ, |q n| ≤ Mq) :
    Integrable (fun ω : Torus ↦
      (quadMultiplier (fun k ↦ (q k : ℂ)) (prodShiftFun u v ω)).re)
      AddCircle.haarAddCircle := by
  simp_rw [re_quadMultiplier_prodShiftFun_eq u hv_meas hv_unit hq]
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let S : ℕ → Torus → ℝ := fun N ω ↦
    ∑ i ∈ Finset.range N, q (e i) * ‖fourierCoeff (prodShiftFun u v ω) (e i)‖ ^ 2
  have hS_meas (N : ℕ) : AEStronglyMeasurable (S N) AddCircle.haarAddCircle := by
    have hcont : Continuous (S N) := by
      induction N with
      | zero => simp only [S, Finset.range_zero, Finset.sum_empty]; exact continuous_const
      | succ N ih =>
        have heq : S (N + 1) = fun ω ↦ S N ω +
            q (e N) * ‖fourierCoeff (prodShiftFun u v ω) (e N)‖ ^ 2 := by
          ext ω; simp [S, Finset.sum_range_succ]
        rw [heq]
        exact ih.add (continuous_const.mul
          ((continuous_fourierCoeff_prodShiftFun u hv_meas hv_unit (e N)).norm.pow 2))
    exact hcont.aestronglyMeasurable
  have hS_lim : ∀ᵐ ω ∂AddCircle.haarAddCircle, Tendsto (fun N ↦ S N ω) atTop
      (𝓝 (∑' k : ℤ, q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2)) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hs_z : Summable (fun k : ℤ ↦ q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2) := by
      refine ((summable_norm_sq_fourierCoeff_memLp
        (memLp_prodShiftFun u hv_meas hv_unit ω)).mul_left Mq).of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg (‖fourierCoeff (prodShiftFun u v ω) k‖))]
      exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _)
    have hs_n : Summable (fun i : ℕ ↦ q (e i) * ‖fourierCoeff (prodShiftFun u v ω) (e i)‖ ^ 2) :=
      e.summable_iff.mpr hs_z
    rw [← e.tsum_eq (fun k : ℤ ↦ q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2)]
    exact hs_n.hasSum.tendsto_sum_nat
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hS_meas hS_lim) Mq
    (ae_of_all _ fun ω ↦ ?_)
  have hm := memLp_prodShiftFun u hv_meas hv_unit ω
  have hs_n := summable_norm_sq_fourierCoeff_memLp hm
  have hparse : ∑' k : ℤ, ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 = 1 := by
    rw [parseval_torus_memLp hm]
    have h1 : ∀ x : Torus, ‖prodShiftFun u v ω x‖ ^ 2 = 1 := fun x ↦ by
      rw [prodShiftFun, norm_mul, hu x, hv_unit (x + ω), mul_one, one_pow]
    simp [h1]
  have hs_z : Summable (fun k : ℤ ↦ q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2) :=
    (hs_n.mul_left Mq).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg (‖fourierCoeff (prodShiftFun u v ω) k‖))]
      exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _)
  calc ‖∑' k : ℤ, q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2‖
      ≤ ∑' k : ℤ, ‖q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2‖ :=
        norm_tsum_le_tsum_norm hs_z.norm
    _ ≤ ∑' k : ℤ, Mq * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 :=
        hs_z.norm.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (sq_nonneg (‖fourierCoeff (prodShiftFun u v ω) k‖))]
          exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _)) (hs_n.mul_left Mq)
    _ = Mq * ∑' k : ℤ, ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2 := tsum_mul_left
    _ = Mq := by rw [hparse, mul_one]

private lemma integral_re_quadMultiplier_prodShiftFun (u : C(Torus, ℂ)) {v : Torus → ℂ}
    (hv_meas : AEStronglyMeasurable v AddCircle.haarAddCircle)
    (hv_unit : ∀ x : Torus, ‖v x‖ = 1) {q : ℤ → ℝ} {Mq : ℝ} (hq : ∀ n : ℤ, |q n| ≤ Mq) :
    ∫ ω : Torus, (quadMultiplier (fun k ↦ (q k : ℂ)) (prodShiftFun u v ω)).re
      ∂AddCircle.haarAddCircle =
      ∑' p : ℤ × ℤ, q (p.1 + p.2) * ‖fourierCoeff u p.1‖ ^ 2 * ‖fourierCoeff v p.2‖ ^ 2 := by
  have hv_lp : MemLp v 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hv_meas 1 (ae_of_all _ fun x ↦ (hv_unit x).le)
  simp_rw [re_quadMultiplier_prodShiftFun_eq u hv_meas hv_unit hq]
  let F : ℤ → Torus → ℝ := fun k ω ↦ q k * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2
  have hF_cont (k : ℤ) : Continuous (F k) :=
    continuous_const.mul ((continuous_fourierCoeff_prodShiftFun u hv_meas hv_unit k).norm.pow 2)
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun ⟨m, n⟩ ↦ by simp
      right_inv := fun ⟨k, n⟩ ↦ by simp }
  have hsum_shear :
      Summable (fun p : ℤ × ℤ ↦ ‖fourierCoeff u (p.1 - p.2)‖ ^ 2 * ‖fourierCoeff v p.2‖ ^ 2) := by
    rw [← shear.summable_iff]
    simpa [shear, Function.comp_def] using summable_prod_fourierCoeff_sq u hv_lp
  have hbound_int (ω : Torus) :
      Summable (fun k : ℤ ↦ Mq * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2) :=
    (summable_norm_sq_fourierCoeff_memLp (memLp_prodShiftFun u hv_meas hv_unit ω)).mul_left Mq
  have hbound_tsum_cont :
      Continuous (fun ω : Torus ↦ ∑' k : ℤ, Mq * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2) := by
    have hconst (ω : Torus) :
        (∑' k : ℤ, Mq * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2) =
        Mq * ∫ x : Torus, ‖prodShiftFun u v ω x‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [tsum_mul_left, parseval_torus_memLp (memLp_prodShiftFun u hv_meas hv_unit ω)]
    have hshift (ω : Torus) :
        (∫ x : Torus, ‖prodShiftFun u v ω x‖ ^ 2 ∂AddCircle.haarAddCircle) =
          ∫ y : Torus, ‖u (y - ω)‖ ^ 2 * ‖v y‖ ^ 2 ∂AddCircle.haarAddCircle := by
      have hid := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
        (fun y : Torus ↦ ‖u (y - ω)‖ ^ 2 * ‖v y‖ ^ 2) ω
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hid
      rw [prodShiftFun, norm_mul, mul_pow, add_sub_cancel_right]
    simp_rw [hconst, hshift]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun ω₀ ↦ ?_)
    refine continuousAt_of_dominated (bound := fun _ ↦ ‖u‖ ^ 2)
      (Eventually.of_forall fun ω ↦ by
        have hc : Continuous (fun y : Torus ↦ ‖u (y - ω)‖ ^ 2) :=
          (u.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
        exact hc.aestronglyMeasurable.mul (hv_meas.norm.pow 2))
      (Eventually.of_forall fun ω ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          hv_unit y, one_pow, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm _) 2)
      (integrable_const _)
      (ae_of_all _ fun y ↦
        ((u.continuous.continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt).norm.pow 2).mul continuousAt_const)
  have hhs := hasSum_integral_of_dominated_convergence (μ := AddCircle.haarAddCircle)
    (bound := fun k ω ↦ Mq * ‖fourierCoeff (prodShiftFun u v ω) k‖ ^ 2)
    (fun k ↦ (hF_cont k).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun ω ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg (‖fourierCoeff (prodShiftFun u v ω) k‖))]
      exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _))
    (ae_of_all _ hbound_int)
    (hbound_tsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun ω ↦ Summable.hasSum <| (hbound_int ω).of_norm_bounded fun k ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg (‖fourierCoeff (prodShiftFun u v ω) k‖))]
      exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _))
  change (∫ ω : Torus, ∑' k : ℤ, F k ω ∂AddCircle.haarAddCircle) = _
  rw [← hhs.tsum_eq]
  have hterm (k : ℤ) :
      (∫ ω : Torus, F k ω ∂AddCircle.haarAddCircle) =
        ∑' n : ℤ, q k * (‖fourierCoeff u (k - n)‖ ^ 2 * ‖fourierCoeff v n‖ ^ 2) := by
    dsimp only [F]
    rw [integral_const_mul, integral_norm_sq_fourierCoeff_prodShiftFun u hv_meas hv_unit,
      ← tsum_mul_left]
  simp_rw [hterm]
  have hsum_kn :
      Summable (fun p : ℤ × ℤ ↦
        q p.1 * (‖fourierCoeff u (p.1 - p.2)‖ ^ 2 * ‖fourierCoeff v p.2‖ ^ 2)) := by
    refine (hsum_shear.mul_left Mq).of_norm_bounded fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
      (sq_nonneg (‖fourierCoeff u (p.1 - p.2)‖)) (sq_nonneg (‖fourierCoeff v p.2‖)))]
    exact mul_le_mul_of_nonneg_right (hq p.1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← hsum_kn.tsum_prod, ← shear.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp [shear]
  simp only [add_sub_cancel_right]
  ring

/-- Lemma 4.2 (`lem:translation-averaging`, translation-averaging identity):
for every $h \in L^2(\mathbb{T}; \mathbb{S}^1)$ and bounded $q : \mathbb{Z} \to \mathbb{R}$,
$\mathrm{Re} Q_s(h) = \frac{1}{2} \int_{\mathbb{T}}
(\mathrm{Re} Q_q(g h_\omega) - \mathrm{Re} Q_q(g \overline{h_\omega}))\,\frac{d\omega}{2\pi}$,
where $h_\omega(x) = h(x + \omega)$. -/
theorem translation_averaging_identity (g : C(Torus, Circle)) (h : Torus → Circle)
    (hh : AEStronglyMeasurable (fun x : Torus ↦ (h x : ℂ)) AddCircle.haarAddCircle)
    {q : ℤ → ℝ} {Mq : ℝ} (hq : ∀ n : ℤ, |q n| ≤ Mq) :
    (quadMultiplier (fun n : ℤ ↦ (transAvgSeq g q n : ℂ))
      (fun x : Torus ↦ (h x : ℂ))).re =
    (1 / 2 : ℝ) * ∫ ω : Torus,
      ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * (h (x + ω) : ℂ))).re -
       (quadMultiplier (fun n : ℤ ↦ (q n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (h (x + ω) : ℂ))).re)
      ∂AddCircle.haarAddCircle := by
  let gC : C(Torus, ℂ) := ⟨fun x ↦ (g x : ℂ), by fun_prop⟩
  let hFun : Torus → ℂ := fun x ↦ (h x : ℂ)
  let hConjFun : Torus → ℂ := fun x ↦ starRingEnd ℂ (h x)
  have hh_unit (x : Torus) : ‖hFun x‖ = 1 := Circle.norm_coe _
  have hhc_meas : AEStronglyMeasurable hConjFun AddCircle.haarAddCircle :=
    continuous_star.comp_aestronglyMeasurable hh
  have hhc_unit (x : Torus) : ‖hConjFun x‖ = 1 := by simp [hConjFun]
  have hh_lp : MemLp hFun 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hh 1 (ae_of_all _ fun x ↦ (hh_unit x).le)
  have hsc (n : ℤ) : ‖(transAvgSeq g q n : ℂ)‖ ≤ Mq := by
    simpa [Complex.norm_real] using abs_transAvgSeq_le g hq n
  have hsum_pair :
      Summable (fun p : ℤ × ℤ ↦
        ‖fourierCoeff gC p.1‖ ^ 2 * (q (p.1 + p.2) - q (p.1 - p.2)) *
          ‖fourierCoeff hFun p.2‖ ^ 2) := by
    refine ((summable_prod_fourierCoeff_sq gC hh_lp).mul_right (2 * Mq)).of_norm_bounded fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖fourierCoeff gC p.1‖)),
      abs_of_nonneg (sq_nonneg (‖fourierCoeff hFun p.2‖))]
    have hdiff : |q (p.1 + p.2) - q (p.1 - p.2)| ≤ 2 * Mq := by
      calc |q (p.1 + p.2) - q (p.1 - p.2)| ≤ |q (p.1 + p.2)| + |q (p.1 - p.2)| := abs_sub _ _
        _ ≤ Mq + Mq := add_le_add (hq _) (hq _)
        _ = 2 * Mq := by ring
    calc ‖fourierCoeff gC p.1‖ ^ 2 * |q (p.1 + p.2) - q (p.1 - p.2)| * ‖fourierCoeff hFun p.2‖ ^ 2
        ≤ ‖fourierCoeff gC p.1‖ ^ 2 * (2 * Mq) * ‖fourierCoeff hFun p.2‖ ^ 2 := by gcongr
      _ = ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 * (2 * Mq) := by ring
  have hlhs :
      (quadMultiplier (fun n : ℤ ↦ (transAvgSeq g q n : ℂ)) hFun).re =
        (1 / 2 : ℝ) * ∑' p : ℤ × ℤ,
          ‖fourierCoeff gC p.1‖ ^ 2 * (q (p.1 + p.2) - q (p.1 - p.2)) *
            ‖fourierCoeff hFun p.2‖ ^ 2 := by
    have hs := summable_quadMultiplier_memLp hsc hh_lp
    rw [quadMultiplier_def, ← Complex.reCLM_apply]
    change Complex.reCLM (∑' n : ℤ, (transAvgSeq g q n : ℂ) * (‖fourierCoeff hFun n‖ ^ 2 : ℂ)) = _
    rw [Complex.reCLM.map_tsum hs]
    have hterm (n : ℤ) :
        Complex.reCLM ((transAvgSeq g q n : ℂ) * (‖fourierCoeff hFun n‖ ^ 2 : ℂ)) =
          (1 / 2 : ℝ) * ∑' m : ℤ,
            ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n)) * ‖fourierCoeff hFun n‖ ^ 2 := by
      rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re,
        transAvgSeq_def, mul_assoc, ← tsum_mul_right]
      rfl
    simp_rw [hterm, tsum_mul_left]
    congr 1
    let Fpair : ℤ → ℤ → ℝ := fun m n ↦
      ‖fourierCoeff gC m‖ ^ 2 * (q (m + n) - q (m - n)) * ‖fourierCoeff hFun n‖ ^ 2
    have hcomm : Summable (Function.uncurry Fpair) := hsum_pair
    change (∑' n : ℤ, ∑' m : ℤ, Fpair m n) = ∑' p : ℤ × ℤ, Fpair p.1 p.2
    rw [hcomm.tsum_comm, ← hsum_pair.tsum_prod]
  have hint1 : Integrable
      (fun ω : Torus ↦ (quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (prodShiftFun gC hFun ω)).re)
      AddCircle.haarAddCircle :=
    integrable_re_quadMultiplier_prodShiftFun gC (fun _ ↦ Circle.norm_coe _) hh hh_unit hq
  have hint2 : Integrable
      (fun ω : Torus ↦ (quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (prodShiftFun gC hConjFun ω)).re)
      AddCircle.haarAddCircle :=
    integrable_re_quadMultiplier_prodShiftFun gC (fun _ ↦ Circle.norm_coe _) hhc_meas hhc_unit hq
  have h_int_sub :
      (∫ ω : Torus,
        ((quadMultiplier (fun n : ℤ ↦ (q n : ℂ))
           (fun x : Torus ↦ (g x : ℂ) * (h (x + ω) : ℂ))).re -
         (quadMultiplier (fun n : ℤ ↦ (q n : ℂ))
           (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (h (x + ω) : ℂ))).re)
        ∂AddCircle.haarAddCircle) =
      (∫ ω : Torus, (quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (prodShiftFun gC hFun ω)).re
        ∂AddCircle.haarAddCircle) -
      (∫ ω : Torus, (quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (prodShiftFun gC hConjFun ω)).re
        ∂AddCircle.haarAddCircle) :=
    integral_sub hint1 hint2
  have hsum1 :
      Summable (fun p : ℤ × ℤ ↦
        q (p.1 + p.2) * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2) := by
    refine ((summable_prod_fourierCoeff_sq gC hh_lp).mul_right Mq).of_norm_bounded fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖fourierCoeff gC p.1‖)),
      abs_of_nonneg (sq_nonneg (‖fourierCoeff hFun p.2‖))]
    calc |q (p.1 + p.2)| * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2
        ≤ Mq * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 := by gcongr; exact hq _
      _ = ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 * Mq := by ring
  have hsum2 :
      Summable (fun p : ℤ × ℤ ↦
        q (p.1 - p.2) * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2) := by
    refine ((summable_prod_fourierCoeff_sq gC hh_lp).mul_right Mq).of_norm_bounded fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖fourierCoeff gC p.1‖)),
      abs_of_nonneg (sq_nonneg (‖fourierCoeff hFun p.2‖))]
    calc |q (p.1 - p.2)| * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2
        ≤ Mq * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 := by gcongr; exact hq _
      _ = ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 * Mq := by ring
  have h_second :
      (∫ ω : Torus, (quadMultiplier (fun n : ℤ ↦ (q n : ℂ)) (prodShiftFun gC hConjFun ω)).re
        ∂AddCircle.haarAddCircle) =
      ∑' p : ℤ × ℤ, q (p.1 - p.2) * ‖fourierCoeff gC p.1‖ ^ 2 * ‖fourierCoeff hFun p.2‖ ^ 2 := by
    rw [integral_re_quadMultiplier_prodShiftFun gC hhc_meas hhc_unit hq]
    let flip2 : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.1, -p.2)
        invFun := fun p ↦ (p.1, -p.2)
        left_inv := fun ⟨m, n⟩ ↦ by simp
        right_inv := fun ⟨m, n⟩ ↦ by simp }
    rw [← flip2.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    dsimp [flip2, hFun, hConjFun]
    rw [norm_fourierCoeff_conj, neg_neg, ← sub_eq_add_neg]
  rw [hlhs, h_int_sub, integral_re_quadMultiplier_prodShiftFun gC hh hh_unit hq, h_second,
    ← hsum1.tsum_sub hsum2]
  congr 1
  refine tsum_congr fun p ↦ ?_
  ring

private lemma memHolder_toCircle_zsmul (k : ℤ) :
    MemHolder (1 / 3 : ℝ≥0) (fun x : Torus ↦ AddCircle.toCircle (k • x)) := by
  have h1 : HolderWith (Int.natAbs k : ℝ≥0) 1 (fun x : Torus ↦ AddCircle.toCircle (k • x)) := by
    intro x y
    rw [NNReal.coe_one, ENNReal.rpow_one, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (AddCircle.toCircle (k • x) : ℂ) (AddCircle.toCircle (k • y) : ℂ) ≤
      (Int.natAbs k : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    obtain ⟨z₀, hz₀⟩ := QuotientAddGroup.mk'_surjective _ (x - y)
    let m₀ : ℤ := round ((2 * Real.pi)⁻¹ * z₀)
    let z : ℝ := z₀ - (m₀ : ℝ) * (2 * Real.pi)
    have hz : (z : Torus) = x - y := by
      have hm : (((m₀ : ℝ) * (2 * Real.pi) : ℝ) : Torus) = 0 := by
        rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      dsimp only [z]
      rw [AddCircle.coe_sub, hm, sub_zero]
      exact hz₀
    have hznorm : |z| = ‖x - y‖ := by
      have hz₀' : (z₀ : Torus) = x - y := hz₀
      rw [← hz₀', AddCircle.norm_eq' (2 * Real.pi) Real.two_pi_pos]
      dsimp only [z, m₀]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      calc |z₀ - (m₀ : ℝ) * (2 * Real.pi)|
          = |(2 * Real.pi) * ((2 * Real.pi)⁻¹ * z₀ - (m₀ : ℝ))| := by
              congr 1
              field_simp [hpi]
        _ = 2 * Real.pi * |(2 * Real.pi)⁻¹ * z₀ - (m₀ : ℝ)| := by
              rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have hxy : x = y + (z : Torus) := eq_add_of_sub_eq' hz.symm
    have hto (w : Torus) :
        (AddCircle.toCircle (k • (w + (z : Torus))) : ℂ) =
          (AddCircle.toCircle (k • w) : ℂ) * (Circle.exp ((k : ℝ) * z) : ℂ) := by
      rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]
      congr 1
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 2
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp
    nth_rw 1 [hxy]
    rw [hto y]
    have hdiff :
        (AddCircle.toCircle (k • y) : ℂ) * (Circle.exp ((k : ℝ) * z) : ℂ) -
          (AddCircle.toCircle (k • y) : ℂ) =
          (AddCircle.toCircle (k • y) : ℂ) *
            ((Circle.exp ((k : ℝ) * z) : ℂ) - (Circle.exp 0 : ℂ)) := by
      rw [Circle.exp_zero, Circle.coe_one]
      ring
    rw [hdiff, norm_mul, Circle.norm_coe, one_mul]
    calc ‖(Circle.exp ((k : ℝ) * z) : ℂ) - (Circle.exp 0 : ℂ)‖
        ≤ |(k : ℝ) * z - 0| := norm_circleExp_sub_le _ _
      _ = |(k : ℝ)| * |z| := by rw [sub_zero, abs_mul]
      _ = (Int.natAbs k : ℝ) * ‖x - y‖ := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hznorm]
  have hdiam : ∀ x y : Torus, dist (AddCircle.toCircle (k • x)) (AddCircle.toCircle (k • y)) ≤ 2 :=
    fun x y ↦ by
      change dist (AddCircle.toCircle (k • x) : ℂ) (AddCircle.toCircle (k • y) : ℂ) ≤ 2
      rw [dist_eq_norm]
      calc ‖(AddCircle.toCircle (k • x) : ℂ) - (AddCircle.toCircle (k • y) : ℂ)‖
          ≤ ‖(AddCircle.toCircle (k • x) : ℂ)‖ + ‖(AddCircle.toCircle (k • y) : ℂ)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
  have hle := HolderOnWith.of_le_of_dist_le (s := Set.univ) (K := (Int.natAbs k : ℝ≥0))
    (D := 2) (δ := 1) (β := 1) (γ := 1 / 3)
    (fun x _ y _ _ ↦ by
      have h := h1 x y
      rw [edist_dist, edist_dist, NNReal.coe_one, ENNReal.rpow_one,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)] at h
      simpa [holderSeminorm_def] using h)
    (fun x _ y _ ↦ hdiam x y) (NNReal.coe_le_coe.mp (by push_cast; norm_num)) zero_lt_one
  exact (holderOnWith_univ.mp hle).memHolder

private lemma memHolder_circle_mul {α : ℝ≥0} {u v : Torus → Circle}
    (hu : MemHolder α u) (hv : MemHolder α v) :
    MemHolder α (fun x : Torus ↦ u x * v x) := by
  refine ⟨nnHolderNorm α u + nnHolderNorm α v,
    holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  change dist (u x * v x : ℂ) (u y * v y : ℂ) ≤
    ((nnHolderNorm α u + nnHolderNorm α v : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)
  rw [dist_eq_norm, NNReal.coe_add]
  have hid : (u x : ℂ) * (v x : ℂ) - (u y : ℂ) * (v y : ℂ) =
      ((u x : ℂ) - (u y : ℂ)) * (v x : ℂ) + (u y : ℂ) * ((v x : ℂ) - (v y : ℂ)) := by ring
  calc ‖(u x : ℂ) * (v x : ℂ) - (u y : ℂ) * (v y : ℂ)‖
      ≤ ‖((u x : ℂ) - (u y : ℂ)) * (v x : ℂ)‖ +
          ‖(u y : ℂ) * ((v x : ℂ) - (v y : ℂ))‖ := by rw [hid]; exact norm_add_le _ _
    _ = dist (u x) (u y) + dist (v x) (v y) := by
          rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, one_mul,
            ← dist_eq_norm, ← dist_eq_norm]
          rfl
    _ ≤ holderSeminorm α u * dist x y ^ (α : ℝ) + holderSeminorm α v * dist x y ^ (α : ℝ) :=
          add_le_add (dist_le_holderSeminorm_mul hu x y) (dist_le_holderSeminorm_mul hv x y)
    _ = ((nnHolderNorm α u : ℝ) + (nnHolderNorm α v : ℝ)) * dist x y ^ (α : ℝ) := by
          rw [holderSeminorm_def, holderSeminorm_def]; ring

/-- Proposition 4.3 (`prop:s-properties`): let $\varphi_0 \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$,
$r > 0$, $M > 0$ be the Baire-ball parameters from Lemma 4.1 for multipliers $q_j$ recovering the
degree on $C^{0,1/3}(\mathbb{T}; \mathbb{S}^1)$, and set $g := e^{i\varphi_0}$ and
$s_j := \mathrm{transAvgSeq}\ g\ q_j$. Then:
(i) $|\mathrm{Re} Q_{s_j}(e^{i\eta})| \le M$ for all $j$ and $\|\eta\|_{C^{0,1/3}} < r$;
(ii) $\mathrm{Re} Q_{s_j}(e^{i\eta}) \to 0$ as $j \to \infty$ for every fixed
$\|\eta\|_{C^{0,1/3}} < r$;
(iii) $s_j(n) \to n$ as $j \to \infty$ for every fixed $n \in \mathbb{Z}$. -/
theorem translation_averaged_properties
    {q : ℕ → ℤ → ℝ}
    (hq_bdd : ∀ j : ℕ, ∃ Mj : ℝ, ∀ n : ℤ, |q j n| ≤ Mj)
    (hq_deg : ∀ f : C(Torus, Circle), MemHolder (1 / 3 : ℝ≥0) f →
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ)) (fun x : Torus ↦ (f x : ℂ))).re)
        atTop (𝓝 (circleDeg f : ℝ)))
    {φ₀ : HolderSpace (1 / 3 : ℝ≥0)} {r M : ℝ}
    (hbaire : ∀ (j : ℕ) (η : HolderSpace (1 / 3 : ℝ≥0)),
      ‖η‖ < r →
      |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
        (fun x : Torus ↦ (Circle.exp ((φ₀ + η) x) : ℂ))).re| ≤ M) :
    let g : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (φ₀ x), by fun_prop⟩
    let s : ℕ → ℤ → ℝ := fun j ↦ transAvgSeq g (q j)
    (∀ (η : HolderSpace (1 / 3 : ℝ≥0)), ‖η‖ < r → ∀ j : ℕ,
      |(quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
        (fun x : Torus ↦ (Circle.exp (η x) : ℂ))).re| ≤ M) ∧
    (∀ (η : HolderSpace (1 / 3 : ℝ≥0)), ‖η‖ < r →
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η x) : ℂ))).re)
        atTop (𝓝 0)) ∧
    (∀ n : ℤ, Tendsto (fun j : ℕ ↦ s j n) atTop (𝓝 (n : ℝ))) := by
  let g : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (φ₀ x), by fun_prop⟩
  let s : ℕ → ℤ → ℝ := fun j ↦ transAvgSeq g (q j)
  have hphase_pos (η : HolderSpace (1 / 3 : ℝ≥0)) (ω x : Torus) :
      (g x : ℂ) * (Circle.exp (η (x + ω)) : ℂ) =
        (Circle.exp ((φ₀ + holderTranslate η ω) x) : ℂ) := by
    dsimp only [g, ContinuousMap.coe_mk]
    rw [TauCeti.HolderSpace.add_apply, holderTranslate_apply, Circle.exp_add, Circle.coe_mul]
  have hphase_neg (η : HolderSpace (1 / 3 : ℝ≥0)) (ω x : Torus) :
      (g x : ℂ) * starRingEnd ℂ (Circle.exp (η (x + ω)) : ℂ) =
        (Circle.exp ((φ₀ + holderTranslate (-η) ω) x) : ℂ) := by
    dsimp only [g, ContinuousMap.coe_mk]
    rw [TauCeti.HolderSpace.add_apply, holderTranslate_apply, TauCeti.HolderSpace.neg_apply,
      ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.exp_add, Circle.coe_mul]
  have hdom_pointwise (η : HolderSpace (1 / 3 : ℝ≥0)) (hη : ‖η‖ < r) (j : ℕ) (ω : Torus) :
      |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * (Circle.exp (η (x + ω)) : ℂ))).re -
       (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (Circle.exp (η (x + ω)) : ℂ))).re| ≤
        2 * M := by
    simp_rw [hphase_pos η ω, hphase_neg η ω]
    have h1 : ‖holderTranslate η ω‖ < r := by rwa [norm_holderTranslate]
    have h2 : ‖holderTranslate (-η) ω‖ < r := by rwa [norm_holderTranslate, norm_neg]
    calc |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
            (fun x : Torus ↦ (Circle.exp ((φ₀ + holderTranslate η ω) x) : ℂ))).re -
          (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
            (fun x : Torus ↦ (Circle.exp ((φ₀ + holderTranslate (-η) ω) x) : ℂ))).re|
        ≤ |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
              (fun x : Torus ↦ (Circle.exp ((φ₀ + holderTranslate η ω) x) : ℂ))).re| +
            |(quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
              (fun x : Torus ↦ (Circle.exp ((φ₀ + holderTranslate (-η) ω) x) : ℂ))).re| :=
          abs_sub _ _
      _ ≤ M + M :=
          add_le_add (hbaire j (holderTranslate η ω) h1) (hbaire j (holderTranslate (-η) ω) h2)
      _ = 2 * M := by ring
  have hpart1 : ∀ (η : HolderSpace (1 / 3 : ℝ≥0)), ‖η‖ < r → ∀ j : ℕ,
      |(quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
        (fun x : Torus ↦ (Circle.exp (η x) : ℂ))).re| ≤ M := by
    intro η hη j
    obtain ⟨Mj, hMj⟩ := hq_bdd j
    let h : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (η x), by fun_prop⟩
    have hh : AEStronglyMeasurable (fun x : Torus ↦ (h x : ℂ)) AddCircle.haarAddCircle :=
      (continuous_subtype_val.comp h.continuous).aestronglyMeasurable
    change |(quadMultiplier (fun n : ℤ ↦ (transAvgSeq g (q j) n : ℂ))
      (fun x : Torus ↦ (h x : ℂ))).re| ≤ M
    rw [translation_averaging_identity g h hh hMj, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    let φint : Torus → ℝ := fun ω ↦
      (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * (h (x + ω) : ℂ))).re -
       (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
         (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (h (x + ω) : ℂ))).re
    have hint_bound : |∫ ω : Torus, φint ω ∂AddCircle.haarAddCircle| ≤ 2 * M := by
      calc |∫ ω : Torus, φint ω ∂AddCircle.haarAddCircle|
          ≤ ∫ ω : Torus, ‖φint ω‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm φint
        _ ≤ ∫ _ : Torus, (2 * M) ∂AddCircle.haarAddCircle := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
              dsimp only [φint]
              rw [Real.norm_eq_abs]
              exact hdom_pointwise η hη j ω
        _ = 2 * M := by simp
    linarith
  have hpart2 : ∀ (η : HolderSpace (1 / 3 : ℝ≥0)), ‖η‖ < r →
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η x) : ℂ))).re)
        atTop (𝓝 0) := by
    intro η hη
    let h : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (η x), by fun_prop⟩
    have hh : AEStronglyMeasurable (fun x : Torus ↦ (h x : ℂ)) AddCircle.haarAddCircle :=
      (continuous_subtype_val.comp h.continuous).aestronglyMeasurable
    let gC : C(Torus, ℂ) := ⟨fun x ↦ (g x : ℂ), by fun_prop⟩
    let hC : C(Torus, ℂ) := ⟨fun x ↦ (h x : ℂ), by fun_prop⟩
    let hConjC : C(Torus, ℂ) := ⟨fun x ↦ starRingEnd ℂ (h x), by fun_prop⟩
    have hid (j : ℕ) :
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η x) : ℂ))).re =
        (1 / 2 : ℝ) * ∫ ω : Torus,
          ((quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
             (fun x : Torus ↦ (g x : ℂ) * (h (x + ω) : ℂ))).re -
           (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
             (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (h (x + ω) : ℂ))).re)
          ∂AddCircle.haarAddCircle := by
      obtain ⟨Mj, hMj⟩ := hq_bdd j
      exact translation_averaging_identity g h hh hMj
    simp_rw [hid]
    have h_int_lim :
        Tendsto (fun j : ℕ ↦ ∫ ω : Torus,
          ((quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
             (fun x : Torus ↦ (g x : ℂ) * (h (x + ω) : ℂ))).re -
           (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
             (fun x : Torus ↦ (g x : ℂ) * starRingEnd ℂ (h (x + ω) : ℂ))).re)
          ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = ∫ _ : Torus, (0 : ℝ) ∂AddCircle.haarAddCircle := by simp
      rw [h0_eq]
      refine tendsto_integral_filter_of_dominated_convergence (μ := AddCircle.haarAddCircle)
        (fun _ : Torus ↦ 2 * M)
        (Eventually.of_forall fun j ↦ by
          obtain ⟨Mj, hMj⟩ := hq_bdd j
          have hqc (n : ℤ) : ‖(q j n : ℂ)‖ ≤ Mj := by simpa [Complex.norm_real] using hMj n
          let ψ₁ : Torus → C(Torus, ℂ) := fun ω ↦
            ⟨fun x ↦ gC x * hC (x + ω), by fun_prop⟩
          let ψ₂ : Torus → C(Torus, ℂ) := fun ω ↦
            ⟨fun x ↦ gC x * hConjC (x + ω), by fun_prop⟩
          have hc1 := continuous_re_quadMultiplier_of_continuous hqc ψ₁
            (fun ω x ↦ by simp [ψ₁, gC, hC])
            fun x ↦ continuous_const.mul (hC.continuous.comp (continuous_const.add continuous_id))
          have hc2 := continuous_re_quadMultiplier_of_continuous hqc ψ₂
            (fun ω x ↦ by simp [ψ₂, gC, hConjC])
            fun x ↦ continuous_const.mul
              (hConjC.continuous.comp (continuous_const.add continuous_id))
          exact (hc1.sub hc2).aestronglyMeasurable)
        (Eventually.of_forall fun j ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact hdom_pointwise η hη j ω)
        (integrable_const _)
        (ae_of_all _ fun ω ↦ ?_)
      have hp1 := hphase_pos η ω
      have hp2 := hphase_neg η ω
      dsimp only [h, ContinuousMap.coe_mk]
      simp_rw [hp1, hp2]
      let f₁ : C(Torus, Circle) :=
        ⟨fun x : Torus ↦ Circle.exp ((φ₀ + holderTranslate η ω) x), by fun_prop⟩
      let f₂ : C(Torus, Circle) :=
        ⟨fun x : Torus ↦ Circle.exp ((φ₀ + holderTranslate (-η) ω) x), by fun_prop⟩
      have hdeg1 : (circleDeg f₁ : ℝ) = 0 := by
        have h1 : circleDeg f₁ = 0 :=
          circleDeg_exp_real (holderToCMap (φ₀ + holderTranslate η ω))
        simp [h1]
      have hdeg2 : (circleDeg f₂ : ℝ) = 0 := by
        have h2 : circleDeg f₂ = 0 :=
          circleDeg_exp_real (holderToCMap (φ₀ + holderTranslate (-η) ω))
        simp [h2]
      have hlim1 := hq_deg f₁ (memHolder_circleExp (φ₀ + holderTranslate η ω))
      have hlim2 := hq_deg f₂ (memHolder_circleExp (φ₀ + holderTranslate (-η) ω))
      rw [hdeg1] at hlim1
      rw [hdeg2] at hlim2
      convert hlim1.sub hlim2 using 1
      rw [sub_zero]
    simpa using h_int_lim.const_mul (1 / 2 : ℝ)
  have hpart3 : ∀ n : ℤ, Tendsto (fun j : ℕ ↦ s j n) atTop (𝓝 (n : ℝ)) := by
    intro n
    let eMul (k : ℤ) : C(Torus, Circle) :=
      ⟨fun x : Torus ↦ AddCircle.toCircle (k • x) * g x,
        (AddCircle.continuous_toCircle.comp (continuous_zsmul k)).mul g.continuous⟩
    have hfc_shift (k m : ℤ) :
        fourierCoeff (fun x : Torus ↦ (eMul k x : ℂ)) m =
          fourierCoeff (fun x : Torus ↦ (g x : ℂ)) (m - k) := by
      rw [fourierCoeff, fourierCoeff]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [eMul, ContinuousMap.coe_mk]
      rw [smul_eq_mul, smul_eq_mul, Circle.coe_mul, ← mul_assoc]
      congr 1
      induction x using QuotientAddGroup.induction_on' with
      | H x =>
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.toCircle_apply_mk,
          fourier_coe_apply, fourier_coe_apply, Circle.coe_exp, ← Complex.exp_add]
        congr 1
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          norm_cast
          exact Real.two_pi_pos.ne'
        push_cast
        field_simp
        ring
    have hqm_shift (k : ℤ) (j : ℕ) :
        (quadMultiplier (fun m : ℤ ↦ (q j m : ℂ)) (fun x : Torus ↦ (eMul k x : ℂ))).re =
          ∑' m : ℤ, q j (m + k) * ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2 := by
      obtain ⟨Mj, hMj⟩ := hq_bdd j
      have hqc (m : ℤ) : ‖(q j m : ℂ)‖ ≤ Mj := by simpa [Complex.norm_real] using hMj m
      let eC : C(Torus, ℂ) := ⟨fun x : Torus ↦ (eMul k x : ℂ), by fun_prop⟩
      have hs := summable_quadMultiplier hqc eC
      rw [quadMultiplier_def, ← Complex.reCLM_apply]
      change Complex.reCLM (∑' m : ℤ, (q j m : ℂ) * (‖fourierCoeff eC m‖ ^ 2 : ℂ)) = _
      rw [Complex.reCLM.map_tsum hs]
      have hterm (m : ℤ) :
          Complex.reCLM ((q j m : ℂ) * (‖fourierCoeff eC m‖ ^ 2 : ℂ)) =
            q j m * ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) (m - k)‖ ^ 2 := by
        rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
        congr 2
        exact congrArg norm (hfc_shift k m)
      simp_rw [hterm]
      rw [← (Equiv.addRight k).tsum_eq
        (fun m : ℤ ↦ q j m * ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) (m - k)‖ ^ 2)]
      refine tsum_congr fun m ↦ ?_
      simp
    have hs_eq (j : ℕ) :
        s j n =
          (1 / 2 : ℝ) *
            ((quadMultiplier (fun m : ℤ ↦ (q j m : ℂ)) (fun x : Torus ↦ (eMul n x : ℂ))).re -
             (quadMultiplier (fun m : ℤ ↦ (q j m : ℂ))
               (fun x : Torus ↦ (eMul (-n) x : ℂ))).re) := by
      obtain ⟨Mj, hMj⟩ := hq_bdd j
      let gC : C(Torus, ℂ) := ⟨fun x : Torus ↦ (g x : ℂ), by fun_prop⟩
      have hs_pos : Summable (fun m : ℤ ↦ q j (m + n) * ‖fourierCoeff gC m‖ ^ 2) := by
        refine (summable_norm_sq_fourierCoeff gC |>.mul_left Mj).of_norm_bounded fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖fourierCoeff gC m‖))]
        exact mul_le_mul_of_nonneg_right (hMj (m + n)) (sq_nonneg _)
      have hs_neg : Summable (fun m : ℤ ↦ q j (m - n) * ‖fourierCoeff gC m‖ ^ 2) := by
        refine (summable_norm_sq_fourierCoeff gC |>.mul_left Mj).of_norm_bounded fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖fourierCoeff gC m‖))]
        exact mul_le_mul_of_nonneg_right (hMj (m - n)) (sq_nonneg _)
      rw [hqm_shift n j, hqm_shift (-n) j]
      change transAvgSeq g (q j) n = _
      rw [transAvgSeq_def]
      congr 1
      have hrew : (fun m : ℤ ↦ q j (m + -n) * ‖fourierCoeff (fun x : Torus ↦ (g x : ℂ)) m‖ ^ 2) =
          fun m : ℤ ↦ q j (m - n) * ‖fourierCoeff gC m‖ ^ 2 := by
        ext m; rw [← sub_eq_add_neg]; rfl
      rw [hrew]
      change ∑' m : ℤ, ‖fourierCoeff gC m‖ ^ 2 * (q j (m + n) - q j (m - n)) =
        ∑' m : ℤ, q j (m + n) * ‖fourierCoeff gC m‖ ^ 2 -
          ∑' m : ℤ, q j (m - n) * ‖fourierCoeff gC m‖ ^ 2
      rw [← hs_pos.tsum_sub hs_neg]
      refine tsum_congr fun m ↦ ?_
      ring
    have he_holder (k : ℤ) : MemHolder (1 / 3 : ℝ≥0) (eMul k) :=
      memHolder_circle_mul (memHolder_toCircle_zsmul k) (memHolder_circleExp φ₀)
    have he_deg (k : ℤ) : (circleDeg (eMul k) : ℝ) = (k : ℝ) := by
      have hd : circleDeg (eMul k) = k + circleDeg g := circleDeg_fourier_mul k g
      have hg0 : circleDeg g = 0 := circleDeg_exp_real (holderToCMap φ₀)
      rw [hd, hg0, add_zero]
    simp_rw [hs_eq]
    have hlim_pos := hq_deg (eMul n) (he_holder n)
    have hlim_neg := hq_deg (eMul (-n)) (he_holder (-n))
    rw [he_deg n] at hlim_pos
    rw [he_deg (-n), Int.cast_neg] at hlim_neg
    have hcomb := (hlim_pos.sub hlim_neg).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * ((n : ℝ) - -(n : ℝ)) = (n : ℝ) := by ring
    rwa [hval] at hcomb
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 4. Remark 1.2(a) and Main Theorem (Theorem 1.1) -/

/-- Remark 1.2(a), first part (`eq:process-bounded`): under the boundedness condition
$\sup_{n \in \mathbb{Z}} |n|\,|\sigma_{n,\varepsilon}| < \infty$, the series
$\sum_{n \in \mathbb{Z}} n |\widehat{f}(n)|^2 \sigma_{n,\varepsilon}$ converges absolutely
for every $f \in C(\mathbb{T}; \mathbb{S}^1)$. -/
theorem summable_fourier_degree_summation
    {σ : ℤ → ℝ → ℂ} {ε C : ℝ}
    (hσ : ∀ n : ℤ, |(n : ℝ)| * ‖σ n ε‖ ≤ C) (f : C(Torus, Circle)) :
    Summable (fun n : ℤ ↦
      ‖(n : ℂ) * (‖fourierCoeff (fun x : Torus ↦ (f x : ℂ)) n‖ ^ 2 : ℂ) * σ n ε‖) := by
  let fC : C(Torus, ℂ) := ⟨fun x : Torus ↦ (f x : ℂ), by fun_prop⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_sq_fourierCoeff fC).mul_left C)
  change ‖(n : ℂ) * (‖fourierCoeff fC n‖ ^ 2 : ℂ) * σ n ε‖ ≤ C * ‖fourierCoeff fC n‖ ^ 2
  rw [norm_mul, norm_mul, Complex.norm_intCast, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc |(n : ℝ)| * ‖fourierCoeff fC n‖ ^ 2 * ‖σ n ε‖
      = (|(n : ℝ)| * ‖σ n ε‖) * ‖fourierCoeff fC n‖ ^ 2 := by ring
    _ ≤ C * ‖fourierCoeff fC n‖ ^ 2 := mul_le_mul_of_nonneg_right (hσ n) (sq_nonneg _)

/-- Remark 1.2(a), evaluation on Fourier characters $x \mapsto e^{inx}$:
$\sum_{k \in \mathbb{Z}} k |\widehat{e^{inx}}(k)|^2 \sigma_{k,\varepsilon} =
n \sigma_{n,\varepsilon}$. -/
theorem fourier_degree_summation_char (σ : ℤ → ℝ → ℂ) (n : ℤ) (ε : ℝ) :
    (∑' k : ℤ, (k : ℂ) *
      (‖fourierCoeff (fun x : Torus ↦ (AddCircle.toCircle (n • x) : ℂ)) k‖ ^ 2 : ℂ) *
      σ k ε) = (n : ℂ) * σ n ε := by
  have hfun : (fun x : Torus ↦ (AddCircle.toCircle (n • x) : ℂ)) = fourier n := by
    ext x
    exact (fourier_apply (n := n) (x := x)).symm
  simp_rw [hfun, fourierCoeff_fourier]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk]

/-- Remark 1.2(a), second part: if a summation process recovers the degree on every Fourier
character $x \mapsto e^{inx}$ ($n \neq 0$), then $\sigma_{n,\varepsilon} \to 1$ as
$\varepsilon \downarrow 0$ (`eq:process-pointwise`). -/
theorem tendsto_process_of_universal_char
    (σ : ℤ → ℝ → ℂ) {n : ℤ} (hn : n ≠ 0)
    (hconv : Tendsto
      (fun ε : ℝ ↦ ∑' k : ℤ, (k : ℂ) *
        (‖fourierCoeff (fun x : Torus ↦ (AddCircle.toCircle (n • x) : ℂ)) k‖ ^ 2 : ℂ) *
        σ k ε)
      (𝓝[>] 0)
      (𝓝 (circleDeg ⟨fun x : Torus ↦ AddCircle.toCircle (n • x),
        AddCircle.continuous_toCircle.comp (continuous_zsmul n)⟩ : ℂ))) :
    Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [fourier_degree_summation_char] at hconv
  rw [circleDeg_toCircle_zsmul n] at hconv
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h1 := hconv.const_mul (n : ℂ)⁻¹
  simpa [hnC] using h1

/-- Theorem 1.1 (`thm:main`, Main theorem):
Let $(\sigma_{n,\varepsilon})_{n \in \mathbb{Z},\ 0 < \varepsilon < 1} \subset \mathbb{C}$
satisfy $\sup_{n \in \mathbb{Z}} |n|\,|\sigma_{n,\varepsilon}| < \infty$ for every fixed
$\varepsilon \in (0, 1)$ (`eq:process-bounded`) and $\sigma_{n,\varepsilon} \to 1$ as
$\varepsilon \downarrow 0$ for every fixed $n \in \mathbb{Z}$ (`eq:process-pointwise`).
Then there exists $f \in C^{0,1/3}(\mathbb{T}; \mathbb{S}^1)$ such that
$\sum_{n \in \mathbb{Z}} n |\widehat{f}(n)|^2 \sigma_{n,\varepsilon} \not\to \deg f$ as
$\varepsilon \downarrow 0$ (`eq:main`). -/
theorem no_universal_fourier_summation_holder_third
    (σ : ℤ → ℝ → ℂ)
    (hσ_bdd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ n : ℤ, |(n : ℝ)| * ‖σ n ε‖ ≤ C)
    (hσ_lim : ∀ n : ℤ, Tendsto (fun ε : ℝ ↦ σ n ε) (𝓝[>] 0) (𝓝 1)) :
    ∃ f : C(Torus, Circle),
      MemHolder (1 / 3 : ℝ≥0) f ∧
      ¬ Tendsto
        (fun ε : ℝ ↦
          ∑' n : ℤ, (n : ℂ) * (‖fourierCoeff (fun x : Torus ↦ (f x : ℂ)) n‖ ^ 2 : ℂ) *
            σ n ε)
        (𝓝[>] 0) (𝓝 (circleDeg f : ℂ)) := by
  by_contra hcontra
  push Not at hcontra
  let ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
  have hε_mem (j : ℕ) : ε j ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun j ↦ (hε_mem j).1)
    have hlin : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin
  let q₀ : ℕ → ℤ → ℂ := fun j n ↦ (n : ℂ) * σ n (ε j)
  let q : ℕ → ℤ → ℝ := fun j n ↦ oddRealMultiplier (q₀ j) n
  have hq₀_bdd (j : ℕ) : ∃ Mj : ℝ, ∀ n : ℤ, ‖q₀ j n‖ ≤ Mj := by
    obtain ⟨C, hC⟩ := hσ_bdd (ε j) (hε_mem j)
    refine ⟨C, fun n ↦ ?_⟩
    dsimp only [q₀]
    rw [norm_mul, Complex.norm_intCast]
    exact hC n
  have hq_bdd (j : ℕ) : ∃ Mj : ℝ, ∀ n : ℤ, |q j n| ≤ Mj := by
    obtain ⟨Mj, hMj⟩ := hq₀_bdd j
    exact ⟨Mj, fun n ↦ abs_oddRealMultiplier_le hMj n⟩
  have hq₀_lim (n : ℤ) : Tendsto (fun j : ℕ ↦ q₀ j n) atTop (𝓝 (n : ℂ)) := by
    have h1 := (hσ_lim n).comp hε_lim
    simpa [q₀] using tendsto_const_nhds.mul h1
  have hq_lim (n : ℤ) : Tendsto (fun j : ℕ ↦ q j n) atTop (𝓝 (n : ℝ)) :=
    tendsto_oddRealMultiplier hq₀_lim n
  have hq_deg (f : C(Torus, Circle)) (hf : MemHolder (1 / 3 : ℝ≥0) f) :
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ)) (fun x : Torus ↦ (f x : ℂ))).re)
        atTop (𝓝 (circleDeg f : ℝ)) := by
    let fConj : C(Torus, Circle) := ⟨fun x ↦ (f x)⁻¹, by fun_prop⟩
    have hfConj_holder : MemHolder (1 / 3 : ℝ≥0) fConj := by
      refine ⟨nnHolderNorm (1 / 3) f,
        holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
      have hdist_inv : dist ((f x)⁻¹ : Circle) ((f y)⁻¹ : Circle) = dist (f x) (f y) := by
        change dist (((f x)⁻¹ : Circle) : ℂ) (((f y)⁻¹ : Circle) : ℂ) = dist (f x : ℂ) (f y : ℂ)
        rw [dist_eq_norm, dist_eq_norm, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj,
          ← RingHom.map_sub, Complex.norm_conj]
      change dist ((f x)⁻¹ : Circle) ((f y)⁻¹ : Circle) ≤
        (nnHolderNorm (1 / 3) f : ℝ) * dist x y ^ ((1 / 3 : ℝ≥0) : ℝ)
      rw [hdist_inv]
      exact dist_le_holderSeminorm_mul hf x y
    have hlim_pos : Tendsto (fun j : ℕ ↦
        quadMultiplier (q₀ j) (fun x : Torus ↦ (f x : ℂ))) atTop (𝓝 (circleDeg f : ℂ)) := by
      have h1 := (hcontra f hf).comp hε_lim
      refine h1.congr fun j ↦ ?_
      rw [quadMultiplier_def]
      refine tsum_congr fun n ↦ ?_
      dsimp only [q₀]
      ring
    have hlim_neg : Tendsto (fun j : ℕ ↦
        quadMultiplier (q₀ j) (fun x : Torus ↦ starRingEnd ℂ (f x)))
        atTop (𝓝 (-(circleDeg f : ℂ))) := by
      have h1 := (hcontra fConj hfConj_holder).comp hε_lim
      rw [circleDeg_inv f, Int.cast_neg] at h1
      have hcoe (x : Torus) : ((fConj x : Circle) : ℂ) = starRingEnd ℂ (f x : ℂ) :=
        Circle.coe_inv_eq_conj (f x)
      refine h1.congr fun j ↦ ?_
      rw [quadMultiplier_def]
      refine tsum_congr fun n ↦ ?_
      dsimp only [q₀]
      simp_rw [hcoe]
      ring
    have hrew (j : ℕ) :
        (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ)) (fun x : Torus ↦ (f x : ℂ))).re =
        (1 / 2 : ℝ) * (quadMultiplier (q₀ j) (fun x : Torus ↦ (f x : ℂ)) -
          quadMultiplier (q₀ j) (fun x : Torus ↦ starRingEnd ℂ (f x))).re := by
      obtain ⟨Mj, hMj⟩ := hq₀_bdd j
      have hqm := quadMultiplier_oddRealMultiplier hMj f
      change (quadMultiplier (fun n : ℤ ↦ (oddRealMultiplier (q₀ j) n : ℂ))
        (fun x : Torus ↦ (f x : ℂ))).re = _
      rw [hqm, Complex.ofReal_re]
    simp_rw [hrew]
    have hre_lim : Tendsto (fun j : ℕ ↦
        (1 / 2 : ℝ) * (quadMultiplier (q₀ j) (fun x : Torus ↦ (f x : ℂ)) -
          quadMultiplier (q₀ j) (fun x : Torus ↦ starRingEnd ℂ (f x))).re)
        atTop (𝓝 ((1 / 2 : ℝ) * ((circleDeg f : ℂ) - -(circleDeg f : ℂ)).re)) :=
      ((Complex.continuous_re.tendsto _).comp (hlim_pos.sub hlim_neg)).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * ((circleDeg f : ℂ) - -(circleDeg f : ℂ)).re =
        (circleDeg f : ℝ) := by
      simp
      ring
    rwa [hval] at hre_lim
  have hq_zero (φ : HolderSpace (1 / 3 : ℝ≥0)) :
      Tendsto (fun j : ℕ ↦
        (quadMultiplier (fun n : ℤ ↦ (q j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (φ x) : ℂ))).re)
        atTop (𝓝 0) := by
    let f : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (φ x), by fun_prop⟩
    have hlim := hq_deg f (memHolder_circleExp φ)
    have hdeg0 : (circleDeg f : ℝ) = 0 := by
      have h0 : circleDeg f = 0 := circleDeg_exp_real (holderToCMap φ)
      simp [h0]
    rwa [hdeg0] at hlim
  obtain ⟨φ₀, r, M, hr, -, hbaire⟩ := baire_localization hq_bdd hq_zero
  obtain ⟨hpart1, hpart2, hpart3⟩ :=
    translation_averaged_properties hq_bdd hq_deg hbaire
  let g : C(Torus, Circle) := ⟨fun x : Torus ↦ Circle.exp (φ₀ x), by fun_prop⟩
  let s : ℕ → ℤ → ℝ := fun j ↦ transAvgSeq g (q j)
  obtain ⟨Λ, η, κ, hΛ_sum, hη_cont, hη_small, hκ_ne, _, hbary⟩ := critical_barycenter hr
  have hid (j : ℕ) :
      (∑' ℓ : ℕ, Λ ℓ * ∫ τ : Torus,
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re
        ∂AddCircle.haarAddCircle) = κ * s j 1 := by
    obtain ⟨Mj, hMj⟩ := hq_bdd j
    have hs_odd (n : ℤ) : s j (-n) = -s j n := transAvgSeq_odd g (q j) n
    have hs_bdd (n : ℤ) : |s j n| ≤ Mj := abs_transAvgSeq_le g hMj n
    exact (barycenter_multiplier hΛ_sum hη_cont hbary hs_odd hs_bdd).tsum_eq
  have hlhs_lim :
      Tendsto (fun j : ℕ ↦ ∑' ℓ : ℕ, Λ ℓ * ∫ τ : Torus,
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re
        ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
    rw [h0_eq]
    refine tendsto_tsum_of_dominated_convergence (h_sum := hΛ_sum.mul_right M) ?_ ?_
    · intro ℓ
      have hτ_lim : Tendsto (fun j : ℕ ↦ ∫ τ : Torus,
          (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
            (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re
          ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
        have h0_int : (0 : ℝ) = ∫ _ : Torus, (0 : ℝ) ∂AddCircle.haarAddCircle := by simp
        rw [h0_int]
        refine tendsto_integral_filter_of_dominated_convergence (μ := AddCircle.haarAddCircle)
          (fun _ : Torus ↦ M)
          (Eventually.of_forall fun j ↦ by
            obtain ⟨Mj, hMj⟩ := hq_bdd j
            have hsc (n : ℤ) : ‖(s j n : ℂ)‖ ≤ Mj := by
              simpa [Complex.norm_real] using abs_transAvgSeq_le g hMj n
            let ψ : Torus → C(Torus, ℂ) := fun τ ↦
              ⟨fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ),
                continuous_subtype_val.comp (Circle.exp.continuous.comp (η ℓ τ).continuous)⟩
            have hcont := continuous_re_quadMultiplier_of_continuous hsc ψ
              (fun _ _ ↦ Circle.norm_coe _) fun x ↦ continuous_subtype_val.comp
                (Circle.exp.continuous.comp ((hη_cont ℓ).comp
                  (continuous_id.prodMk continuous_const)))
            exact hcont.aestronglyMeasurable)
          ?_ (integrable_const _) ?_
        · refine Eventually.of_forall fun j ↦ ae_of_all _ fun τ ↦ ?_
          rw [Real.norm_eq_abs]
          exact hpart1 (η ℓ τ) (hη_small ℓ τ) j
        · refine ae_of_all _ fun τ ↦ ?_
          exact hpart2 (η ℓ τ) (hη_small ℓ τ)
      simpa using hτ_lim.const_mul (Λ ℓ)
    · refine Eventually.of_forall fun j ℓ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      let Fint : Torus → ℝ := fun τ ↦
        (quadMultiplier (fun n : ℤ ↦ (s j n : ℂ))
          (fun x : Torus ↦ (Circle.exp (η ℓ τ x) : ℂ))).re
      have hint_le : |∫ τ : Torus, Fint τ ∂AddCircle.haarAddCircle| ≤ M := by
        calc |∫ τ : Torus, Fint τ ∂AddCircle.haarAddCircle|
            = ‖∫ τ : Torus, Fint τ ∂AddCircle.haarAddCircle‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ τ : Torus, ‖Fint τ‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Torus, M ∂AddCircle.haarAddCircle := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (integrable_const _) (ae_of_all _ fun τ ↦ ?_)
                dsimp only [Fint]
                rw [Real.norm_eq_abs]
                exact hpart1 (η ℓ τ) (hη_small ℓ τ) j
          _ = M := by simp
      exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
  have hrhs_lim : Tendsto (fun j : ℕ ↦ κ * s j 1) atTop (𝓝 κ) := by
    simpa using (hpart3 1).const_mul κ
  have hlhs_lim' : Tendsto (fun j : ℕ ↦ κ * s j 1) atTop (𝓝 0) :=
    hlhs_lim.congr hid
  exact hκ_ne (tendsto_nhds_unique hrhs_lim hlhs_lim')

end Papers.arxiv_2607_25862

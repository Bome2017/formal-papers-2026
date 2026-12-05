module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Argasinski, Manjyot Singh Bedi,
   Mark Broom, "Nullclines, Subnullclines and the Asymptotic and Transient Attractors in
   Eco-Evolutionary Dynamics", arXiv:2606.07372 (v1), https://arxiv.org/abs/2606.07372v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Papers.arxiv_2606_07372.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Demographic Replicator Equations and Planar Stability Conditions

Formalization of Section 1.1 and Section 2 of `arXiv:2606.07372v1` on standard Lean axioms,
connecting the two-strategy Malthusian population growth equations to the coupled
frequency-density replicator system, verifying the Jacobian characteristic polynomial, and
analyzing the local stability conditions along nullclines.

## Main results

- **Simplex & payoff structure**: `strategyVec_sum_eq_one`, `strategyVec_mem_simplexSet`,
  `tradeoffMatrix_eq_entrywise`, `freqReplicatorRHS_eq_replicatorVecField`.
- **Malthus-to-replicator derivation**: `densReplicatorRHS_eq_sum_malthusRHSRate`,
  `densReplicatorRHS_eq_sum_malthus`, `hasDerivAt_freq_and_dens_of_malthusRHSRate`,
  `hasDerivAt_freq_and_dens_of_malthus`.
- **Jacobian & characteristic polynomial**: `hasFDerivAt_prod_jacobianMat`, `jacobianMat_trace`,
  `jacobianMat_det`, `jacobianMat_charpoly_eval`, `jacobianMat_charpoly_eval_eq_zero_iff`,
  `jacobianMat_complex_charpoly_eval`, `jacobianMat_complex_charpoly_eval_iff`.
- **Erratum 1 & repaired Conditions (a)-(b)**: `condition_ab_without_fn_neg_counterexample`,
  `isHurwitzStable_jacobianMat_iff_condition_ab`, `isLocallyAsymptoticallyStable_of_condition_ab`.
- **Implicit density-nullcline derivative & slope comparisons**: `deriv_densNullcline_and_comp`,
  `condition_b_iff_slope_gt_of_gn_neg`, `condition_b_iff_slope_lt_of_gn_pos`.

## Source correspondence

- `Subnullclines.tex` (`arXiv:2606.07372v1`):
  - Section 1.1 (`\label{StateOfTheArt}`, `\eqref{Eq:Malthus}`, `\eqref{Eq:FrequencyRep}`,
    `\eqref{Eq:PopulationRep}`, Table `\ref{tab:ImportantSymbols}`).
  - Section 2 (`\eqref{eq:Jacobian}`, `\eqref{Eq:CharacteristicPolynomial}`, Conditions (a)-(b),
    implicit density-nullcline derivative and nullcline slope comparisons).

## Formalization Notes

- **Erratum 1 (omitted sign hypothesis `f_n < 0` in Conditions (a)-(b), Section 2)**:
  `Subnullclines.tex` states `g_q < |f_n|` and `g_q - g_n * f_q / f_n < 0` as sufficient for local
  stability without assuming `f_n < 0`. When `f_n > 0`, both inequalities can hold while the
  Jacobian determinant is negative (`condition_ab_without_fn_neg_counterexample`), yielding a
  saddle rather than a stable equilibrium. Assuming `f_n < 0` restores exact equivalence with
  Hurwitz stability (`isHurwitzStable_jacobianMat_iff_condition_ab`) and local asymptotic
  stability (`isLocallyAsymptoticallyStable_of_condition_ab`).
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2606_07372

/-! ### 1. Simplex Frequencies, Demographic Payoffs, and Malthus-to-Replicator Derivation -/

section DemographicReplicatorEquations

/-- The two-strategy frequency vector `strategyVec q₁` sums to `1`. -/
theorem strategyVec_sum_eq_one (q₁ : ℝ) : ∑ i : Fin 2, strategyVec q₁ i = 1 := by
  rw [Fin.sum_univ_two, strategyVec_zero, strategyVec_one]
  ring

/-- For `q₁ ∈ [0, 1]`, `strategyVec q₁` lies in the standard 2-simplex `GameTheory.simplexSet`. -/
theorem strategyVec_mem_simplexSet {q₁ : ℝ} (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    strategyVec q₁ ∈ GameTheory.simplexSet (Fin 2) := by
  rw [GameTheory.mem_simplexSet_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, strategyVec_sum_eq_one q₁⟩
  · simpa only [strategyVec_zero] using hq₀
  · simpa only [strategyVec_one] using sub_nonneg.mpr hq₁

/-- Entrywise expansion `V_{i,j} = (1 - d_{i,j}) * W_{i,j}` of the survival-fertility trade-off
matrix `V = S ⊙ W` with `s_{i,j} = 1 - d_{i,j}`. -/
theorem tradeoffMatrix_eq_entrywise (D W : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    tradeoffMatrix (survivalMatrix D) W i j = (1 - D i j) * W i j := by
  rw [tradeoffMatrix_apply, survivalMatrix_apply]

/-- The frequency replicator right-hand side `freqReplicatorRHS V D K q₁ n` equals the first
coordinate of `GameTheory.replicatorVecField` with density-modulated payoff matrix
`(1 - n / K) • V - D`. -/
theorem freqReplicatorRHS_eq_replicatorVecField (V D : Matrix (Fin 2) (Fin 2) ℝ) (K q₁ n : ℝ) :
    freqReplicatorRHS V D K q₁ n =
      GameTheory.replicatorVecField ((1 - n / K) • V - D) (strategyVec q₁) 0 := by
  rw [freqReplicatorRHS_apply, GameTheory.replicatorVecField_apply, strategyVec_zero,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Total population growth rate with explicit interaction rate `τ` equals `τ` times the
density replicator right-hand side (`\eqref{Eq:Malthus}` → `\eqref{Eq:PopulationRep}`) whenever
`n₁ + n₂ ≠ 0`. -/
theorem densReplicatorRHS_eq_sum_malthusRHSRate
    {τ : ℝ} {V D : Matrix (Fin 2) (Fin 2) ℝ} {Φ Ψ K n₁ n₂ : ℝ} (hn : n₁ + n₂ ≠ 0) :
    malthusRHSRate τ V D Φ Ψ K n₁ n₂ 0 + malthusRHSRate τ V D Φ Ψ K n₁ n₂ 1 =
      τ * densReplicatorRHS V D Φ Ψ K (n₁ / (n₁ + n₂)) (n₁ + n₂) := by
  rw [malthusRHSRate_apply, malthusRHSRate_apply, densReplicatorRHS_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two, strategyVec_zero,
    strategyVec_one]
  field_simp [hn]
  ring

/-- Total population growth rate under normalized `τ = 1` equals `densReplicatorRHS` whenever
`n₁ + n₂ ≠ 0`. -/
theorem densReplicatorRHS_eq_sum_malthus
    {V D : Matrix (Fin 2) (Fin 2) ℝ} {Φ Ψ K n₁ n₂ : ℝ} (hn : n₁ + n₂ ≠ 0) :
    malthusRHS V D Φ Ψ K n₁ n₂ 0 + malthusRHS V D Φ Ψ K n₁ n₂ 1 =
      densReplicatorRHS V D Φ Ψ K (n₁ / (n₁ + n₂)) (n₁ + n₂) := by
  rw [malthusRHS_def, malthusRHS_def, densReplicatorRHS_eq_sum_malthusRHSRate hn, one_mul]

private lemma freqReplicatorRHS_eq_malthusRHSRate_quot
    {τ : ℝ} {V D : Matrix (Fin 2) (Fin 2) ℝ} {Φ Ψ K n₁ n₂ : ℝ} (hn : n₁ + n₂ ≠ 0) :
    (malthusRHSRate τ V D Φ Ψ K n₁ n₂ 0 * (n₁ + n₂) -
        n₁ * (malthusRHSRate τ V D Φ Ψ K n₁ n₂ 0 + malthusRHSRate τ V D Φ Ψ K n₁ n₂ 1)) /
        (n₁ + n₂) ^ 2 =
      τ * freqReplicatorRHS V D K (n₁ / (n₁ + n₂)) (n₁ + n₂) := by
  rw [malthusRHSRate_apply, malthusRHSRate_apply, freqReplicatorRHS_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two, strategyVec_zero,
    strategyVec_one]
  field_simp [hn]
  ring

/-- Change-of-variables derivation from the Malthusian system with explicit interaction rate `τ`
(`\eqref{Eq:Malthus}`) to the coupled density and frequency replicator ODEs
(`\eqref{Eq:PopulationRep}`, `\eqref{Eq:FrequencyRep}`). -/
theorem hasDerivAt_freq_and_dens_of_malthusRHSRate
    {τ : ℝ} {V D : Matrix (Fin 2) (Fin 2) ℝ} {Φ Ψ K : ℝ} {n₁ n₂ : ℝ → ℝ} {t : ℝ}
    (hn_ne : n₁ t + n₂ t ≠ 0)
    (hn₁ : HasDerivAt n₁ (malthusRHSRate τ V D Φ Ψ K (n₁ t) (n₂ t) 0) t)
    (hn₂ : HasDerivAt n₂ (malthusRHSRate τ V D Φ Ψ K (n₁ t) (n₂ t) 1) t) :
    HasDerivAt (fun s ↦ n₁ s + n₂ s)
      (τ * densReplicatorRHS V D Φ Ψ K (n₁ t / (n₁ t + n₂ t)) (n₁ t + n₂ t)) t ∧
    HasDerivAt (fun s ↦ n₁ s / (n₁ s + n₂ s))
      (τ * freqReplicatorRHS V D K (n₁ t / (n₁ t + n₂ t)) (n₁ t + n₂ t)) t := by
  refine ⟨(hn₁.fun_add hn₂).congr_deriv (densReplicatorRHS_eq_sum_malthusRHSRate hn_ne), ?_⟩
  exact (hn₁.fun_div (hn₁.fun_add hn₂) hn_ne).congr_deriv
    (freqReplicatorRHS_eq_malthusRHSRate_quot hn_ne)

/-- Change-of-variables derivation from the normalized Malthusian system (`τ = 1`) to the coupled
density and frequency replicator ODEs (`\eqref{Eq:PopulationRep}`, `\eqref{Eq:FrequencyRep}`). -/
theorem hasDerivAt_freq_and_dens_of_malthus
    {V D : Matrix (Fin 2) (Fin 2) ℝ} {Φ Ψ K : ℝ} {n₁ n₂ : ℝ → ℝ} {t : ℝ}
    (hn_ne : n₁ t + n₂ t ≠ 0)
    (hn₁ : HasDerivAt n₁ (malthusRHS V D Φ Ψ K (n₁ t) (n₂ t) 0) t)
    (hn₂ : HasDerivAt n₂ (malthusRHS V D Φ Ψ K (n₁ t) (n₂ t) 1) t) :
    HasDerivAt (fun s ↦ n₁ s + n₂ s)
      (densReplicatorRHS V D Φ Ψ K (n₁ t / (n₁ t + n₂ t)) (n₁ t + n₂ t)) t ∧
    HasDerivAt (fun s ↦ n₁ s / (n₁ s + n₂ s))
      (freqReplicatorRHS V D K (n₁ t / (n₁ t + n₂ t)) (n₁ t + n₂ t)) t := by
  rw [malthusRHS_def] at hn₁ hn₂
  simpa only [one_mul] using hasDerivAt_freq_and_dens_of_malthusRHSRate hn_ne hn₁ hn₂

end DemographicReplicatorEquations

/-! ### 2. Planar Jacobian, Characteristic Polynomial, and Local Stability Conditions -/

section PlanarJacobianAndStability

/-- Pairing partial Fréchet derivatives of `g` and `f` yields the Fréchet derivative
`ODE.prodMatrixCLM (jacobianMat gq gn fq fn)` for the planar system `(g, f)`
(`\eqref{eq:Jacobian}`). -/
theorem hasFDerivAt_prod_jacobianMat {g f : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ} {gq gn fq fn : ℝ}
    (hg : HasFDerivAt g
      (gq • ContinuousLinearMap.fst ℝ ℝ ℝ + gn • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hf : HasFDerivAt f
      (fq • ContinuousLinearMap.fst ℝ ℝ ℝ + fn • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀) :
    HasFDerivAt (fun p ↦ (g p, f p)) (ODE.prodMatrixCLM (jacobianMat gq gn fq fn)) x₀ := by
  rw [ODE.prodMatrixCLM_def, jacobianMat_apply_zero_zero, jacobianMat_apply_zero_one,
    jacobianMat_apply_one_zero, jacobianMat_apply_one_one]
  exact hg.prodMk hf

/-- Trace of the Jacobian matrix `jacobianMat gq gn fq fn`. -/
@[simp] theorem jacobianMat_trace (gq gn fq fn : ℝ) :
    (jacobianMat gq gn fq fn).trace = gq + fn := by
  rw [Matrix.trace_fin_two, jacobianMat_apply_zero_zero, jacobianMat_apply_one_one]

/-- Determinant of the Jacobian matrix `jacobianMat gq gn fq fn`. -/
@[simp] theorem jacobianMat_det (gq gn fq fn : ℝ) :
    (jacobianMat gq gn fq fn).det = gq * fn - gn * fq := by
  rw [Matrix.det_fin_two, jacobianMat_apply_zero_zero, jacobianMat_apply_one_one,
    jacobianMat_apply_zero_one, jacobianMat_apply_one_zero]

/-- Explicit real evaluation of the characteristic polynomial of `jacobianMat gq gn fq fn`
(`\eqref{Eq:CharacteristicPolynomial}`). -/
theorem jacobianMat_charpoly_eval (gq gn fq fn μ : ℝ) :
    (jacobianMat gq gn fq fn).charpoly.eval μ =
      μ ^ 2 - (gq + fn) * μ + (gq * fn - gn * fq) := by
  rw [Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, jacobianMat_trace, jacobianMat_det]

/-- Real characteristic roots of `jacobianMat gq gn fq fn` are the solutions of
`μ ^ 2 - (gq + fn) * μ + (gq * fn - gn * fq) = 0`. -/
theorem jacobianMat_charpoly_eval_eq_zero_iff (gq gn fq fn μ : ℝ) :
    (jacobianMat gq gn fq fn).charpoly.eval μ = 0 ↔
      μ ^ 2 - (gq + fn) * μ + (gq * fn - gn * fq) = 0 := by
  rw [jacobianMat_charpoly_eval]

/-- Explicit complex evaluation of the characteristic polynomial of `jacobianMat gq gn fq fn`. -/
theorem jacobianMat_complex_charpoly_eval (gq gn fq fn : ℝ) (μ : ℂ) :
    ((jacobianMat gq gn fq fn).map Complex.ofReal).charpoly.eval μ =
      μ ^ 2 - ((gq + fn : ℝ) : ℂ) * μ + ((gq * fn - gn * fq : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply, jacobianMat_apply_zero_zero, jacobianMat_apply_zero_one,
    jacobianMat_apply_one_zero, jacobianMat_apply_one_one, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul]

/-- A complex number `μ` is a root of the characteristic polynomial of `jacobianMat gq gn fq fn`
if and only if `ODE.IsPlanarCharRoot gq gn fq fn μ`. -/
theorem jacobianMat_complex_charpoly_eval_iff (gq gn fq fn : ℝ) (μ : ℂ) :
    ((jacobianMat gq gn fq fn).map Complex.ofReal).charpoly.eval μ = 0 ↔
      ODE.IsPlanarCharRoot gq gn fq fn μ := by
  simpa only [jacobianMat_apply_zero_zero, jacobianMat_apply_zero_one,
    jacobianMat_apply_one_zero, jacobianMat_apply_one_one] using
    ODE.isPlanarCharRoot_iff_charpoly (jacobianMat gq gn fq fn) μ

private lemma isHurwitzStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitzStable ↔ M.trace < 0 ∧ 0 < M.det := by
  rw [Matrix.isHurwitzStable_iff, Matrix.charpoly_fin_two]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap]
  set t := M.trace
  set d := M.det
  constructor
  · intro h
    by_cases hdisc : 0 ≤ t ^ 2 - 4 * d
    · set s := Real.sqrt (t ^ 2 - 4 * d)
      have hs : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc
      have hr1 : (((t + s) / 2 : ℝ) : ℂ) ^ 2 - (t : ℂ) * ((t + s) / 2 : ℝ) + (d : ℂ) = 0 := by
        norm_cast
        linarith [show ((t + s) / 2) ^ 2 - t * ((t + s) / 2) + d =
          (s ^ 2 - (t ^ 2 - 4 * d)) / 4 by ring]
      have hr2 : (((t - s) / 2 : ℝ) : ℂ) ^ 2 - (t : ℂ) * ((t - s) / 2 : ℝ) + (d : ℂ) = 0 := by
        norm_cast
        linarith [show ((t - s) / 2) ^ 2 - t * ((t - s) / 2) + d =
          (s ^ 2 - (t ^ 2 - 4 * d)) / 4 by ring]
      have h1 : (t + s) / 2 < 0 := by simpa using h _ hr1
      have h2 : (t - s) / 2 < 0 := by simpa using h _ hr2
      refine ⟨by linarith, ?_⟩
      have hprod : ((t + s) / 2) * ((t - s) / 2) = d := by
        linarith [show ((t + s) / 2) * ((t - s) / 2) = (t ^ 2 - s ^ 2) / 4 by ring]
      nlinarith
    · have hdisc' : 0 ≤ 4 * d - t ^ 2 := by linarith
      set ω := Real.sqrt (4 * d - t ^ 2) / 2
      have hω : ω * ω = (4 * d - t ^ 2) / 4 := by
        dsimp [ω]
        rw [← sq, div_pow, Real.sq_sqrt hdisc']
        norm_num
      let z : ℂ := ⟨t / 2, ω⟩
      have hz : z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0 := by
        apply Complex.ext
        · simp [z, sq]; linarith
        · simp [z, sq]; ring
      have hzre : z.re < 0 := h z hz
      have ht : t < 0 := by
        dsimp [z] at hzre
        linarith
      refine ⟨ht, by nlinarith [sq_nonneg t]⟩
  · rintro ⟨ht, hd⟩ z hz
    have hre : z.re * z.re - z.im * z.im - t * z.re + d = 0 := by
      simpa [sq] using congrArg Complex.re hz
    have him' : z.re * z.im + z.im * z.re - t * z.im = 0 := by
      simpa [sq] using congrArg Complex.im hz
    have him : (2 * z.re - t) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp him with h2 | him0
    · linarith
    · rw [him0, mul_zero, sub_zero] at hre
      by_contra hge
      have hle : 0 ≤ z.re := not_lt.mp hge
      nlinarith

/-- **Erratum 1 counterexample**: without the hypothesis `f_n < 0`, Conditions (a) and (b)
(`M 0 0 < |M 1 1|` and `M 0 0 - M 0 1 * M 1 0 / M 1 1 < 0`, even with `M 1 1 ≠ 0`) do not imply
Hurwitz stability or Lyapunov stability; here `M = [[-3, 1], [1, 2]]` has `M.det = -7 < 0` and
fails Lyapunov stability at the origin. -/
theorem condition_ab_without_fn_neg_counterexample :
    let M := jacobianMat (-3) 1 1 2
    M 0 0 < |M 1 1| ∧ M 1 1 ≠ 0 ∧ M 0 0 - M 0 1 * M 1 0 / M 1 1 < 0 ∧
      ¬ M.IsHurwitzStable ∧ ¬ ODE.IsLyapunovStable (ODE.prodMatrixCLM M) 0 := by
  intro M
  have h00 : M 0 0 = -3 := jacobianMat_apply_zero_zero (-3) 1 1 2
  have h01 : M 0 1 = 1 := jacobianMat_apply_zero_one (-3) 1 1 2
  have h10 : M 1 0 = 1 := jacobianMat_apply_one_zero (-3) 1 1 2
  have h11 : M 1 1 = 2 := jacobianMat_apply_one_one (-3) 1 1 2
  have hdet : M.det < 0 := by
    dsimp [M]
    rw [jacobianMat_det]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h00, h11]; norm_num
  · rw [h11]; norm_num
  · rw [h00, h01, h10, h11]; norm_num
  · rw [isHurwitzStable_fin_two_iff]
    intro ⟨_, hpos⟩
    linarith
  · exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg (map_zero _)
      (ODE.prodMatrixCLM M).contDiff.contDiffAt (ODE.prodMatrixCLM M).hasFDerivAt hdet

/-- **Repaired Conditions (a)-(b) (Hurwitz equivalence)**: under `fn < 0`, the Jacobian matrix
`jacobianMat gq gn fq fn` is Hurwitz stable if and only if `gq < |fn|` and
`gq - gn * fq / fn < 0`. -/
theorem isHurwitzStable_jacobianMat_iff_condition_ab {gq gn fq fn : ℝ} (hfn : fn < 0) :
    (jacobianMat gq gn fq fn).IsHurwitzStable ↔ gq < |fn| ∧ gq - gn * fq / fn < 0 := by
  rw [isHurwitzStable_fin_two_iff, jacobianMat_trace, jacobianMat_det, abs_of_neg hfn]
  refine and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ ?_
  have hfac : gq * fn - gn * fq = fn * (gq - gn * fq / fn) := by
    field_simp [hfn.ne]
  rw [hfac]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hfn h⟩

/-- **Repaired Conditions (a)-(b) (local asymptotic stability)**: an equilibrium `x₀` of
`F : ℝ × ℝ → ℝ × ℝ` with Jacobian `jacobianMat gq gn fq fn` satisfying `fn < 0`, `gq < |fn|`, and
`gq - gn * fq / fn < 0` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_condition_ab
    {F : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {gq gn fq fn : ℝ}
    (hF0 : F x₀ = 0)
    (hF' : HasFDerivAt F (ODE.prodMatrixCLM (jacobianMat gq gn fq fn)) x₀)
    (hfn : fn < 0) (ha : gq < |fn|) (hb : gq - gn * fq / fn < 0) :
    ODE.IsLocallyAsymptoticallyStable F x₀ := by
  have hH : (jacobianMat gq gn fq fn).IsHurwitzStable :=
    (isHurwitzStable_jacobianMat_iff_condition_ab hfn).mpr ⟨ha, hb⟩
  obtain ⟨htr, hdet⟩ := (isHurwitzStable_fin_two_iff _).mp hH
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF0 hF' htr hdet

/-- Along any differentiable density nullcline `f (q, nTilde q) = 0` near `q₀` with `fn ≠ 0`,
the nullcline slope is `n' = -fq / fn` and the derivative of `q ↦ g (q, nTilde q)` at `q₀` equals
`gq - gn * fq / fn`. -/
theorem deriv_densNullcline_and_comp
    {f g : ℝ × ℝ → ℝ} {nTilde : ℝ → ℝ} {q₀ fq fn gq gn n' : ℝ}
    (hf : HasFDerivAt f
      (fq • ContinuousLinearMap.fst ℝ ℝ ℝ + fn • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q₀, nTilde q₀))
    (hg : HasFDerivAt g
      (gq • ContinuousLinearMap.fst ℝ ℝ ℝ + gn • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q₀, nTilde q₀))
    (hfn : fn ≠ 0) (hnT : HasDerivAt nTilde n' q₀)
    (hnull : ∀ᶠ q in 𝓝 q₀, f (q, nTilde q) = 0) :
    n' = -fq / fn ∧ HasDerivAt (fun q ↦ g (q, nTilde q)) (gq - gn * fq / fn) q₀ := by
  have hγ : HasDerivAt (fun q ↦ (q, nTilde q)) (1, n') q₀ := (hasDerivAt_id q₀).prodMk hnT
  have hf_comp : HasDerivAt (fun q ↦ f (q, nTilde q)) (fq + fn * n') q₀ := by
    simpa [Function.comp_def, smul_eq_mul] using hf.comp_hasDerivAt q₀ hγ
  have hf_zero : HasDerivAt (fun q ↦ f (q, nTilde q)) 0 q₀ :=
    (hasDerivAt_const q₀ (0 : ℝ)).congr_of_eventuallyEq hnull
  have hlin : fq + fn * n' = 0 := hf_comp.unique hf_zero
  have hn' : n' = -fq / fn := by
    field_simp [hfn]
    linarith
  refine ⟨hn', ?_⟩
  have hg_comp : HasDerivAt (fun q ↦ g (q, nTilde q)) (gq + gn * n') q₀ := by
    simpa [Function.comp_def, smul_eq_mul] using hg.comp_hasDerivAt q₀ hγ
  refine hg_comp.congr_deriv ?_
  rw [hn']
  ring

/-- Slope comparison for Condition (b) when `gn < 0`: `gq - gn * fq / fn < 0` holds if and only
if the density-nullcline slope `-(fq / fn)` is strictly greater than the frequency-nullcline slope
`-(gq / gn)`. -/
theorem condition_b_iff_slope_gt_of_gn_neg {gq gn fq fn : ℝ}
    (hgn : gn < 0) (hfn : fn ≠ 0) :
    gq - gn * fq / fn < 0 ↔ -(gq / gn) < -(fq / fn) := by
  have heq : gq - gn * fq / fn = (-gn) * (-(gq / gn) - -(fq / fn)) := by
    field_simp [hgn.ne, hfn]
    ring
  rw [heq]
  have hpos : 0 < -gn := neg_pos.mpr hgn
  constructor
  · intro h
    have hsub : -(gq / gn) - -(fq / fn) < 0 := by nlinarith
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)

/-- Slope comparison for Condition (b) when `0 < gn`: `gq - gn * fq / fn < 0` holds if and only
if the density-nullcline slope `-(fq / fn)` is strictly smaller than the frequency-nullcline slope
`-(gq / gn)`. -/
theorem condition_b_iff_slope_lt_of_gn_pos {gq gn fq fn : ℝ}
    (hgn : 0 < gn) (hfn : fn ≠ 0) :
    gq - gn * fq / fn < 0 ↔ -(fq / fn) < -(gq / gn) := by
  have heq : gq - gn * fq / fn = gn * (-(fq / fn) - -(gq / gn)) := by
    field_simp [hgn.ne', hfn]
    ring
  rw [heq]
  constructor
  · intro h
    have hsub : -(fq / fn) - -(gq / gn) < 0 := by nlinarith
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hgn (sub_neg.mpr h)

end PlanarJacobianAndStability

end Papers.arxiv_2606_07372
end

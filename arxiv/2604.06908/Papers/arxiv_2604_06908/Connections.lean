module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06908.Defs
public import Papers.arxiv_2604_06908.Basic
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Limiting Behavior and Connections with Other Quantum Information Measures

This module formalizes Section IV of
`arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`),
verified under standard Lean axioms:

1. Convergence of `S_α(ρ ‖ σ)` to Umegaki's relative entropy `D(ρ ‖ σ)` as `α → 1`
   (`tendsto_quantumRelAlphaEntropyReal_nhdsNE_one`, `tendsto_quantumRelAlphaEntropy_nhdsNE_one`).
2. Injectivity of the quantum `α`-escort map (`escortState_injOn`) and bridge to Petz–Rényi
   divergence (`quantumRelAlphaEntropyReal_eq_petzRenyiDivReal_escortState`,
   `quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState`).
3. Cross-entropy / Rényi-entropy decomposition, self-evaluation, maximally mixed evaluation,
   `log (card n)` Rényi bound, and `α → 1` Rényi limit.
4. Loewner-order rigidity (`loewner_le_eq`), second-argument Loewner non-monotonicity
   (`exists_quantumRelAlphaEntropyReal_loewner_violation`), and qubit/qutrit DPI examples.
5. Limit as `α → 0⁺` (`tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero`), characterization of
   equality with `D_min(ρ ‖ σ)` via maximally mixed reference states, and fixed-pair
   counterexample.
6. The `α = 2` trace-ratio and squared-fidelity identity for commuting states plus commuting
   counterexample to the un-squared fidelity formula.

## Main declarations

- `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsNE_one`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsNE_one`.
- `Papers.arxiv_2604_06908.IsDensityMatrix.escortState_injOn`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropyReal_eq_petzRenyiDivReal_escortState`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState`.
- `Papers.arxiv_2604_06908.quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy`,
  `Papers.arxiv_2604_06908.PosSemidef.genCrossEntropy_self`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_inv_card_smul_one`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRenyiEntropy_le_log_card`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one`.
- `Papers.arxiv_2604_06908.IsDensityMatrix.loewner_le_eq`,
  `Papers.arxiv_2604_06908.exists_quantumRelAlphaEntropyReal_loewner_violation`,
  `example1Kraus`, `isKrausChannel_example1Kraus`, `example1_channel_decreases_relAlphaEntropy`,
  `example2Kraus`, `isKrausChannel_example2Kraus`, `example2_channel_violates_dpi`.
- `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero`,
  `Papers.arxiv_2604_06908.tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le`,
  `Papers.arxiv_2604_06908.exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample`,
  `quantumRelAlphaEntropy_zero_limit_eq_minRelativeEntropy_of_maximallyMixed`,
  `Papers.arxiv_2604_06908.eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy`,
  `Papers.arxiv_2604_06908.tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff`,
  `Papers.arxiv_2604_06908.exists_lemma14_fixed_pair_counterexample`.
- `Papers.arxiv_2604_06908.quantumRelAlphaEntropyReal_two_eq_log_sq_trace`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`,
  `Papers.arxiv_2604_06908.exists_alpha_two_fidelity_counterexample`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`:
- Lemma 11:
  `IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsNE_one`,
  `IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsNE_one`.
- Equation `(modidensity)` and Lemma 12:
  `IsDensityMatrix.escortState_injOn`,
  `PosSemidef.quantumRelAlphaEntropyReal_eq_petzRenyiDivReal_escortState`,
  `PosSemidef.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState`,
  `IsDensityMatrix.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState`.
- Lemma 13 and Remark 8:
  `quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy`,
  `PosSemidef.genCrossEntropy_self`, `PosSemidef.quantumRelAlphaEntropyReal_self`,
  `IsDensityMatrix.quantumRelAlphaEntropy_self`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_inv_card_smul_one`,
  `IsDensityMatrix.quantumRelAlphaEntropy_inv_card_smul_one`,
  `IsDensityMatrix.quantumRenyiEntropy_le_log_card`,
  `IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one`.
- Loewner non-monotonicity and Examples 1–2:
  `IsDensityMatrix.loewner_le_eq`, `exists_quantumRelAlphaEntropyReal_loewner_violation`,
  `example1Kraus`, `isKrausChannel_example1Kraus`, `example1_channel_decreases_relAlphaEntropy`,
  `example2Kraus`, `isKrausChannel_example2Kraus`, `example2_channel_violates_dpi`.
- Equation `(limitatzero)` and Lemma 14:
  `IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero`,
  `IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero`,
  `tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le`,
  `exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample`,
  `quantumRelAlphaEntropy_zero_limit_eq_minRelativeEntropy_of_maximallyMixed`,
  `eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy`,
  `tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff`,
  `exists_lemma14_fixed_pair_counterexample`.
- Fidelity identity at `α = 2`: `quantumRelAlphaEntropyReal_two_eq_log_sq_trace`,
  `PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`,
  `exists_alpha_two_fidelity_counterexample`.

## Formalization Notes

1. In Section IV (`(limitatzero)`), the stated limit `lim_{α → 0} S_α(ρ ‖ σ) = log (Tr(Π_σ) /
   Tr(Π_ρ))` requires the support inclusion `ker σ ≤ ker ρ`; otherwise `S_α(ρ ‖ σ) = ⊤` for all
   `α` (`tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le`, witnessed on
   `ρ = I₂ / 2, σ = diag(1, 0)` by
   `exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample`).
2. In Section IV, the claim that
   `lim_{α → 0} S_α(ρ ‖ σ) = D_min(ρ ‖ σ)` holds if and only if `σ` is maximally mixed omits the
   universal quantification over pure (or arbitrary) density matrices `ρ`: for a fixed maximally
   mixed `ρ = I₂ / 2` and non-maximally-mixed `σ = diag(1/3, 2/3)`, both limits equal `0`
   (`exists_lemma14_fixed_pair_counterexample`). Quantifying universally over pure states repairs
   the equivalence (`eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy`,
   `tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff`).
3. In Section IV, the final displayed identity for `S_2(ρ ‖ σ)` between commuting states writes
   `F(ρ, σ)²` in the denominator in place of `(Tr(ρ σ))²`, whereas for commuting positive
   semidefinite states `F(ρ, σ) = Tr(ρ^{1/2} σ^{1/2})` and `Tr(ρ σ) = F(ρ², σ²)`. An explicit
   commuting qubit pair `ρ = diag(3/4, 1/4)`, `σ = diag(1/4, 3/4)` refutes the `F(ρ, σ)²`
   formula (`exists_alpha_two_fidelity_counterexample`), while the repaired formula holds with
   `F(ρ², σ²)²` (`PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`).
4. In Section IV Examples 1–2, the paper prints base-2 logarithms for the final scalar estimates
   (`0.5782`, `0.20664`, `0.1649`, `0.21412`), whereas the defining equation uses the natural
   logarithm; the channel inequalities themselves are strictly preserved in both bases.
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix Filter Topology
open scoped InnerProductSpace MatrixOrder ComplexOrder

/-! ### Helper Lemmas on Matrix Powers and Density Matrices -/

private lemma isDensityMatrix_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) : ρ ≠ 0 := by
  rintro rfl
  have htr := hρ.trace
  simp at htr

private lemma rpow_rpow_one_sub_inv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    (σ ^ α) ^ (1 - α⁻¹) = σ ^ (α - 1) := by
  let hy := PosSemidef.isSpectralDecomp hσ
  let y := hσ.1.eigenvectorBasis
  have hL := (hy.rpow α).rpow (1 - α⁻¹)
  have hR := hy.rpow (α - 1)
  apply Matrix.toEuclideanLin.injective
  refine y.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, hL.toEuclideanLin_apply j, hR.toEuclideanLin_apply j]
  congr 2
  rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hq0 | hq_pos
  · have h1 : 1 - α⁻¹ ≠ 0 := fun h ↦ hα1 (inv_eq_one.mp (by linarith))
    have h2 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    rw [← hq0, Real.zero_rpow hα.ne', Real.zero_rpow h1, Real.zero_rpow h2]
  · rw [← Real.rpow_mul hq_pos.le]
    congr 1
    field_simp [hα.ne']

private lemma rpow_one_sub_inv_rpow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (ρ ^ α) ^ α⁻¹ = ρ := by
  rw [CFC.rpow_rpow_of_exponent_nonneg ρ α α⁻¹ hα.le (inv_nonneg.mpr hα.le) hρ.nonneg,
    mul_inv_cancel₀ hα.ne', CFC.rpow_one ρ hρ.nonneg]

/-! ### Limit as `α → 1` -/

section LimitAtOne

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Under kernel inclusion `ker σ ≤ ker ρ`, the real quantum relative `α`-entropy
`quantumRelAlphaEntropyReal α ρ σ` converges to `re Tr(ρ (log ρ - log σ))` as `α → 1`. -/
theorem IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsNE_one
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropyReal α ρ σ) (𝓝[≠] 1)
      (𝓝 (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace)) := by
  set p := hρ.isHermitian.eigenvalues
  set q := hσ.isHermitian.eigenvalues
  set x := hρ.isHermitian.eigenvectorBasis
  set y := hσ.isHermitian.eigenvectorBasis
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  let h : ℝ → ℝ := fun α ↦
    ∑ i : n, ∑ j : n,
      if q j = 0 then 0 else p i * Real.exp ((α - 1) * Real.log (q j)) * ‖⟪x i, y j⟫_𝕜‖ ^ 2
  have h_eq : ∀ α : ℝ, RCLike.re (ρ * σ ^ (α - 1)).trace = h α := fun α ↦ by
    rw [re_trace_mul_rpow_sub_one hρ.posSemidef hσ.posSemidef α]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 =
      if q j = 0 then 0 else p i * Real.exp ((α - 1) * Real.log (q j)) * ‖⟪x i, y j⟫_𝕜‖ ^ 2
    by_cases hqj : q j = 0
    · simp only [hqj, ↓reduceIte]
      by_cases hij : ⟪x i, y j⟫_𝕜 = 0
      · simp [hij]
      · have hpi : p i = 0 := eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj
        simp [hpi]
    · have hqj_pos : 0 < q j := (hσ.posSemidef.eigenvalues_nonneg j).lt_of_ne' hqj
      simp only [hqj, ↓reduceIte, Real.rpow_def_of_pos hqj_pos, mul_comm (Real.log (q j)) (α - 1)]
  have h1 : h 1 = 1 := by
    calc
      h 1 = ∑ i : n, ∑ j : n, p i * 1 * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hqj : q j = 0
        · simp only [hqj, ↓reduceIte]
          by_cases hij : ⟪x i, y j⟫_𝕜 = 0
          · simp [hij]
          · have hpi : p i = 0 := eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj
            simp [hpi]
        · simp [hqj]
      _ = ∑ i : n, p i * ∑ j : n, ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mul_one, ← Finset.mul_sum]
      _ = ∑ i : n, p i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrow := sum_overlapMatrix_right x y i
        simp only [overlapMatrix_apply] at hrow
        rw [hrow, mul_one]
      _ = 1 := by
        simpa [p, hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  have h_deriv_val :
      RCLike.re (ρ * cfc Real.log σ).trace =
        ∑ i : n, ∑ j : n,
          (if q j = 0 then (0 : ℝ) else p i * Real.log (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2) := by
    have hρ_id : ρ * cfc Real.log σ = cfc (id : ℝ → ℝ) ρ * cfc Real.log σ := by
      rw [cfc_id ℝ ρ hρ.isHermitian.isSelfAdjoint]
    rw [hρ_id, IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change p i * Real.log (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 = _
    by_cases hqj : q j = 0
    · simp only [hqj, ↓reduceIte, Real.log_zero, mul_zero, zero_mul]
    · simp [hqj]
  have hderiv : HasDerivAt h (RCLike.re (ρ * cfc Real.log σ).trace) 1 := by
    rw [h_deriv_val]
    have hsum_eq :
        h = ∑ i : n, ∑ j : n, fun α : ℝ ↦
          if q j = 0 then (0 : ℝ)
          else p i * Real.exp ((α - 1) * Real.log (q j)) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
      ext α; simp [h, Finset.sum_apply]
    rw [hsum_eq]
    refine HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.sum (u := Finset.univ) fun j _ ↦ ?_
    by_cases hqj : q j = 0
    · simp only [hqj, ↓reduceIte]; exact hasDerivAt_const 1 (0 : ℝ)
    · simp only [hqj, ↓reduceIte]
      have hlin : HasDerivAt (fun α : ℝ ↦ (α - 1) * Real.log (q j)) (Real.log (q j)) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_const 1 (1 : ℝ))).mul_const
          (Real.log (q j))
      have hconst := (hlin.exp.const_mul (p i)).mul_const (‖⟪x i, y j⟫_𝕜‖ ^ 2)
      simpa [sub_self, zero_mul, Real.exp_zero, mul_one, mul_comm, mul_left_comm, mul_assoc] using
        hconst
  have hlog_deriv : HasDerivAt (fun α : ℝ ↦ Real.log (h α))
      (RCLike.re (ρ * cfc Real.log σ).trace) 1 := by
    simpa [h1] using hderiv.log (by linarith : h 1 ≠ 0)
  have hterm1 : Tendsto (fun α : ℝ ↦ α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace))
      (𝓝[≠] 1) (𝓝 (-RCLike.re (ρ * cfc Real.log σ).trace)) := by
    have hprod := ((continuous_neg.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).mul
      hlog_deriv.tendsto_slope
    rw [show (-1 : ℝ) * RCLike.re (ρ * cfc Real.log σ).trace =
      -RCLike.re (ρ * cfc Real.log σ).trace by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα1 : α ≠ 1)
    rw [slope_def_field, h1, Real.log_one, sub_zero, h_eq α]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    field_simp [h1α, hα1']; ring
  have hterm2 : Tendsto (fun α : ℝ ↦ -(1 / (1 - α) * Real.log (RCLike.re (ρ ^ α).trace)))
      (𝓝[≠] 1) (𝓝 (RCLike.re (ρ * cfc Real.log ρ).trace)) := by
    have hrenyi := hρ.tendsto_quantumRenyiEntropy_nhdsNE_one.neg
    rw [hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg] at hrenyi
    simpa only [quantumRenyiEntropy_def] using hrenyi
  have hterm3 : Tendsto (fun α : ℝ ↦ Real.log (RCLike.re (σ ^ α).trace)) (𝓝[≠] 1) (𝓝 0) := by
    let g : ℝ → ℝ := fun α ↦
      ∑ j : n, (if q j = 0 then (0 : ℝ) else 1) * Real.exp (Real.log (q j) * α)
    have hg1 : g 1 = 1 := by
      have hsum : g 1 = ∑ j : n, q j := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hqj : q j = 0
        · simp [hqj]
        · have hqj_pos : 0 < q j := (hσ.posSemidef.eigenvalues_nonneg j).lt_of_ne' hqj
          simp [hqj, Real.exp_log hqj_pos]
      rw [hsum]; simpa [q, hσ.isHermitian.trace_eq_sum_eigenvalues] using hσ.re_trace
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hlog_g : Tendsto (fun α : ℝ ↦ Real.log (g α)) (𝓝[≠] 1) (𝓝 0) := by
      rw [← Real.log_one]
      refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
      conv_rhs => rw [← hg1]
      exact (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hlog_g.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with α (hα : 0 < α)
    rw [hy.re_trace_rpow_eq_sum α]
    refine congrArg Real.log (Finset.sum_congr rfl fun j _ ↦ ?_)
    change (if q j = 0 then (0 : ℝ) else 1) * Real.exp (Real.log (q j) * α) = q j ^ α
    by_cases hqj : q j = 0
    · simp only [hqj, ↓reduceIte, zero_mul, Real.zero_rpow hα.ne']
    · have hqj_pos : 0 < q j := (hσ.posSemidef.eigenvalues_nonneg j).lt_of_ne' hqj
      simp only [hqj, ↓reduceIte, one_mul, Real.rpow_def_of_pos hqj_pos]
  have hsum := (hterm1.add hterm2).add hterm3
  have hlim_eq : -RCLike.re (ρ * cfc Real.log σ).trace + RCLike.re (ρ * cfc Real.log ρ).trace + 0 =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    rw [mul_sub, trace_sub, map_sub]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr fun α ↦ ?_
  rw [quantumRelAlphaEntropyReal_def]; ring

/-- Unconditionally for all density matrices `ρ` and `σ`, the extended-real quantum relative
`α`-entropy `S_α(ρ ‖ σ)` converges to Umegaki's relative entropy `D(ρ ‖ σ)` as `α → 1`. -/
theorem IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsNE_one
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[≠] 1)
      (𝓝 (Matrix.relativeEntropy ρ σ)) := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [Matrix.relativeEntropy_of_ker_le hker]
    exact ((continuous_coe_real_ereal.tendsto _).comp
      (Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsNE_one
        hρ hσ hker)).congr fun _ ↦ (quantumRelAlphaEntropy_of_ker_le hker).symm
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact tendsto_const_nhds.congr fun _ ↦ (quantumRelAlphaEntropy_of_not_ker_le hker).symm

end LimitAtOne

/-! ### Relation to Petz–Rényi Divergence via Escort States -/

section EscortRelation

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For `0 < α`, the quantum `α`-escort map `ρ ↦ ρ^{(α)}` is injective on the set of density
matrices. -/
theorem IsDensityMatrix.escortState_injOn {α : ℝ} (hα : 0 < α) :
    Set.InjOn (escortState α : Matrix n n 𝕜 → Matrix n n 𝕜) {ρ | ρ.IsDensityMatrix} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ heq
  have h1 : ρ₁.IsDensityMatrix := hρ₁
  have h2 : ρ₂.IsDensityMatrix := hρ₂
  have hA1 : 0 < RCLike.re (ρ₁ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero h1.posSemidef (isDensityMatrix_ne_zero h1) α
  have hA2 : 0 < RCLike.re (ρ₂ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero h2.posSemidef (isDensityMatrix_ne_zero h2) α
  have hrpow := congrArg (fun M : Matrix n n 𝕜 ↦ M ^ α⁻¹) heq
  have hs1 : (escortState α ρ₁) ^ α⁻¹ = (RCLike.re (ρ₁ ^ α).trace)⁻¹ ^ α⁻¹ • ρ₁ := by
    rw [escortState_def, (Matrix.posSemidef_rpow ρ₁ α).smul_rpow (inv_nonneg.mpr hA1.le) α⁻¹,
      rpow_one_sub_inv_rpow h1.posSemidef hα]
  have hs2 : (escortState α ρ₂) ^ α⁻¹ = (RCLike.re (ρ₂ ^ α).trace)⁻¹ ^ α⁻¹ • ρ₂ := by
    rw [escortState_def, (Matrix.posSemidef_rpow ρ₂ α).smul_rpow (inv_nonneg.mpr hA2.le) α⁻¹,
      rpow_one_sub_inv_rpow h2.posSemidef hα]
  rw [hs1, hs2] at hrpow
  have htr := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) hrpow
  simp only [trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, h1.re_trace,
    h2.re_trace, mul_one] at htr
  rw [htr] at hrpow
  have hc : (RCLike.re (ρ₂ ^ α).trace)⁻¹ ^ α⁻¹ ≠ 0 :=
    (Real.rpow_pos_of_pos (inv_pos.mpr hA2) α⁻¹).ne'
  exact smul_right_injective (Matrix n n 𝕜) hc hrpow

/-- On the support-dominated branch for nonzero positive semidefinite matrices and `0 < α`,
`α ≠ 1`, the real quantum relative `α`-entropy equals the Petz–Rényi divergence of order `1 / α`
between the `α`-escort states. -/
theorem PosSemidef.quantumRelAlphaEntropyReal_eq_petzRenyiDivReal_escortState
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ =
      petzRenyiDivReal α⁻¹ (escortState α ρ) (escortState α σ) := by
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hA : 0 < RCLike.re (ρ ^ α).trace := re_trace_rpow_pos_of_posSemidef_ne_zero hρ hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace := re_trace_rpow_pos_of_posSemidef_ne_zero hσ hσ0 α
  have hρ_esc : (escortState α ρ) ^ α⁻¹ = (RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) • ρ := by
    rw [escortState_def, (Matrix.posSemidef_rpow ρ α).smul_rpow (inv_nonneg.mpr hA.le) α⁻¹,
      rpow_one_sub_inv_rpow hρ hα, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, one_div]
  have hσ_esc : (escortState α σ) ^ (1 - α⁻¹) =
      (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α)) • σ ^ (α - 1) := by
    rw [escortState_def,
      (Matrix.posSemidef_rpow σ α).smul_rpow (inv_nonneg.mpr hB.le) (1 - α⁻¹),
      rpow_rpow_one_sub_inv hσ hα hα1, Real.inv_rpow hB.le, ← Real.rpow_neg hB.le]
    congr 2
    field_simp [hα.ne']
  rw [quantumRelAlphaEntropyReal_eq_trace_rpow hα hα1 hρ hρ0 hσ hker, petzRenyiDivReal_def,
    hρ_esc, hσ_esc, smul_mul_smul_comm, trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul]
  have hcoef : 1 / (α⁻¹ - 1) = α / (1 - α) := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    field_simp [hα.ne', h1α]
  rw [hcoef]
  congr 2
  ring

/-- For nonzero positive semidefinite matrices `ρ` and `σ` and `0 < α`, `α ≠ 1`, the extended-real
quantum relative `α`-entropy `S_α(ρ ‖ σ)` equals `D_{1/α}(ρ^{(α)} ‖ σ^{(α)})`. -/
theorem PosSemidef.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef) (hσ0 : σ ≠ 0) :
    quantumRelAlphaEntropy α ρ σ =
      petzRenyiDiv α⁻¹ (escortState α ρ) (escortState α σ) := by
  have hker_eq :
      LinearMap.ker (escortState α σ).mulVecLin ≤ LinearMap.ker (escortState α ρ).mulVecLin ↔
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [Papers.arxiv_2604_06908.PosSemidef.ker_mulVecLin_escortState hσ hσ0 hα,
      Papers.arxiv_2604_06908.PosSemidef.ker_mulVecLin_escortState hρ hρ0 hα]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · have hker' :
        ¬LinearMap.ker (escortState α σ).mulVecLin ≤
          LinearMap.ker (escortState α ρ).mulVecLin := by
      rwa [hker_eq]
    rw [quantumRelAlphaEntropy_of_not_ker_le hker, petzRenyiDiv_of_not_ker_le hker']
  have hker' := hker_eq.mpr hker
  have hreal :=
   Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropyReal_eq_petzRenyiDivReal_escortState
      hα hα1 hρ hρ0 hσ hker
  rw [quantumRelAlphaEntropy_of_ker_le hker, petzRenyiDiv_of_ker_le hker', hreal]

/-- For any two density matrices `ρ` and `σ` and `0 < α`, `α ≠ 1`, the extended-real quantum
relative `α`-entropy equals the Petz–Rényi divergence of order `1 / α` between their `α`-escort
states. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumRelAlphaEntropy α ρ σ =
      petzRenyiDiv α⁻¹ (escortState α ρ) (escortState α σ) :=
  Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState hα hα1
    hρ.posSemidef (isDensityMatrix_ne_zero hρ) hσ.posSemidef (isDensityMatrix_ne_zero hσ)

end EscortRelation

/-! ### Generalized Cross-Entropy and Quantum Rényi Entropy -/

section RenyiEntropyRelation

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Decomposition of the real quantum relative `α`-entropy as the difference between the generalized
cross-entropy `genCrossEntropy α ρ σ` and the quantum Rényi entropy `ρ.quantumRenyiEntropy α`. -/
theorem quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy
    (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumRelAlphaEntropyReal α ρ σ = genCrossEntropy α ρ σ - ρ.quantumRenyiEntropy α := by
  rw [quantumRelAlphaEntropyReal_def, genCrossEntropy_def, quantumRenyiEntropy_def]
  ring

/-- On identical positive semidefinite inputs `ρ` with `0 < α` and `α ≠ 1`, the generalized
cross-entropy equals the quantum Rényi entropy `ρ.quantumRenyiEntropy α`. -/
theorem PosSemidef.genCrossEntropy_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    genCrossEntropy α ρ ρ = ρ.quantumRenyiEntropy α := by
  have hmul : ρ * ρ ^ (α - 1) = ρ ^ α := by
    have hx := PosSemidef.isSpectralDecomp hρ
    set x := hρ.1.eigenvectorBasis
    set p := hρ.1.eigenvalues
    have hrhs := hx.rpow α
    have hsub := hx.rpow (α - 1)
    apply Matrix.toEuclideanLin.injective
    refine x.toBasis.ext fun i ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, hrhs.toEuclideanLin_apply i]
    have hlhs : (ρ * ρ ^ (α - 1)).toEuclideanLin (x i) =
        ((p i * p i ^ (α - 1) : ℝ) : 𝕜) • x i := by
      have hmul_lin : (ρ * ρ ^ (α - 1)).toEuclideanLin (x i) =
          ρ.toEuclideanLin ((ρ ^ (α - 1)).toEuclideanLin (x i)) := by
        apply WithLp.ofLp_injective 2
        simp [toLpLin_apply, mulVec_mulVec]
      rw [hmul_lin, hsub.toEuclideanLin_apply i, LinearMap.map_smul, hx.toEuclideanLin_apply i,
        smul_smul, ← RCLike.ofReal_mul]
      congr 2
      ring
    rw [hlhs]
    congr 2
    rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hp0 | hp_pos
    · have hp0' : p i = 0 := hp0.symm
      rw [hp0', zero_mul, Real.zero_rpow hα.ne']
    · nth_rw 1 [← Real.rpow_one (p i)]
      rw [← Real.rpow_add hp_pos, add_sub_cancel]
  rw [genCrossEntropy_def, quantumRenyiEntropy_def, hmul]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  field_simp [h1α]
  ring

/-- The real quantum relative `α`-entropy of a positive semidefinite matrix with respect to itself
vanishes for `0 < α` and `α ≠ 1`. -/
theorem PosSemidef.quantumRelAlphaEntropyReal_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumRelAlphaEntropyReal α ρ ρ = 0 := by
  rw [quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy,
    Papers.arxiv_2604_06908.PosSemidef.genCrossEntropy_self hρ hα hα1, sub_self]

/-- The extended-real quantum relative `α`-entropy of a density matrix with respect to itself
vanishes for `0 < α` and `α ≠ 1`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumRelAlphaEntropy α ρ ρ = 0 := by
  rw [quantumRelAlphaEntropy_of_ker_le le_rfl,
    Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropyReal_self hρ.posSemidef hα hα1,
    EReal.coe_zero]

/-- For any density matrix `ρ` on a nonempty finite index type `n` and any `α ≠ 1`, the real
quantum relative `α`-entropy with respect to the maximally mixed state `(card n)⁻¹ • 1` equals
`log (card n) - ρ.quantumRenyiEntropy α`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_inv_card_smul_one [Nonempty n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) {α : ℝ} (hα1 : α ≠ 1) :
    quantumRelAlphaEntropyReal α ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) =
      Real.log (Fintype.card n) - ρ.quantumRenyiEntropy α := by
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hrpow1 : ((d⁻¹ • (1 : Matrix n n 𝕜)) ^ (α - 1)) = (d⁻¹ ^ (α - 1)) • 1 := by
    rw [PosSemidef.one.smul_rpow (inv_nonneg.mpr hd.le) (α - 1), CFC.one_rpow]
  have hrpow2 : ((d⁻¹ • (1 : Matrix n n 𝕜)) ^ α) = (d⁻¹ ^ α) • 1 := by
    rw [PosSemidef.one.smul_rpow (inv_nonneg.mpr hd.le) α, CFC.one_rpow]
  have htr1 : RCLike.re (ρ * (d⁻¹ • (1 : Matrix n n 𝕜)) ^ (α - 1)).trace = d ^ (1 - α) := by
    rw [hrpow1, mul_smul_comm, mul_one, trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, hρ.re_trace, mul_one, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
    congr 1; ring
  have htr2 : RCLike.re ((d⁻¹ • (1 : Matrix n n 𝕜)) ^ α).trace = d ^ (1 - α) := by
    rw [hrpow2, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.natCast_re, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
    conv_lhs => rw [show (Fintype.card n : ℝ) = d ^ (1 : ℝ) by simp [d], ← Real.rpow_add hd]
    congr 1; ring
  rw [quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy, genCrossEntropy_def,
    htr1, htr2, Real.log_rpow hd]
  congr 1; field_simp [h1α]; ring

/-- Extended-real version of `IsDensityMatrix.quantumRelAlphaEntropyReal_inv_card_smul_one`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_inv_card_smul_one [Nonempty n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) {α : ℝ} (hα1 : α ≠ 1) :
    quantumRelAlphaEntropy α ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) =
      ((Real.log (Fintype.card n) - ρ.quantumRenyiEntropy α : ℝ) : EReal) := by
  have hpd : ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).PosDef := posDef_inv_card_smul_one
  have hker : LinearMap.ker ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hpd.mulVec_injective]; exact bot_le
  rw [quantumRelAlphaEntropy_of_ker_le hker,
    Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_inv_card_smul_one hρ hα1]

/-- For every density matrix `ρ` on a nonempty finite index type `n` and `0 < α`, `α ≠ 1`, the
quantum Rényi entropy is bounded above by `log (card n)`. -/
theorem IsDensityMatrix.quantumRenyiEntropy_le_log_card [Nonempty n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    ρ.quantumRenyiEntropy α ≤ Real.log (Fintype.card n) := by
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let p := hρ.isHermitian.eigenvalues
  have hp_nn : ∀ i : n, 0 ≤ p i := hρ.posSemidef.eigenvalues_nonneg
  have hp_sum : ∑ i : n, p i = 1 := by
    simpa [p, hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  have htr_eq : RCLike.re (ρ ^ α).trace = ∑ i : n, p i ^ α :=
    (PosSemidef.isSpectralDecomp hρ.posSemidef).re_trace_rpow_eq_sum α
  have htr_pos : 0 < ∑ i : n, p i ^ α := by
    rw [← htr_eq]
    exact re_trace_rpow_pos_of_posSemidef_ne_zero hρ.posSemidef (isDensityMatrix_ne_zero hρ) α
  rw [quantumRenyiEntropy_def, htr_eq]
  rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
  · have hjensen := (Real.concaveOn_rpow hα.le hα_lt.le).le_map_sum (t := Finset.univ)
      (w := fun _ ↦ d⁻¹) (p := p) (fun _ _ ↦ inv_nonneg.mpr hd.le) (by simp [d, hd.ne'])
      (fun i _ ↦ hp_nn i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hp_sum, mul_one] at hjensen
    have hsum_le : ∑ i : n, p i ^ α ≤ d ^ (1 - α) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hd.le
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
      nth_rw 1 [← Real.rpow_one d]
      rw [← Real.rpow_add hd]
      congr 1
    have hlog : Real.log (∑ i : n, p i ^ α) ≤ (1 - α) * Real.log d := by
      rw [← Real.log_rpow hd]; exact Real.log_le_log htr_pos hsum_le
    rw [one_div, inv_mul_le_iff₀ (sub_pos.mpr hα_lt)]; linarith
  · have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := p)
      hα_gt.le (fun i _ ↦ hp_nn i)
    simp only [hp_sum, Real.one_rpow, Finset.card_univ] at hpow
    have hsum_ge : d ^ (1 - α) ≤ ∑ i : n, p i ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd.le (1 - α))
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hd, show (1 - α) + (α - 1) = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
    have hlog : (1 - α) * Real.log d ≤ Real.log (∑ i : n, p i ^ α) := by
      rw [← Real.log_rpow hd]
      exact Real.log_le_log (Real.rpow_pos_of_pos hd (1 - α)) hsum_ge
    have h1α : 0 < α - 1 := sub_pos.mpr hα_gt
    rw [show 1 / (1 - α) * Real.log (∑ i : n, p i ^ α) =
      -(Real.log (∑ i : n, p i ^ α) / (α - 1)) by
        have hne : α - 1 ≠ 0 := h1α.ne'
        have hne' : 1 - α ≠ 0 := by linarith
        field_simp [hne, hne']; ring,
      neg_le, le_div_iff₀ h1α]
    linarith

/-- As `α → 1`, the quantum Rényi entropy of a density matrix converges to its von Neumann
entropy. -/
theorem IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun α : ℝ ↦ ρ.quantumRenyiEntropy α) (𝓝[≠] 1) (𝓝 ρ.vonNeumannEntropy) :=
  Matrix.IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one hρ

end RenyiEntropyRelation

/-! ### Loewner Non-Monotonicity and Quantum Channel Examples -/

section NonMonotonicityAndChannels

/-- Two density matrices related by the Loewner order `ρ ≤ σ` must be equal. -/
theorem IsDensityMatrix.loewner_le_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hle : ρ ≤ σ) :
    ρ = σ := by
  have hpsd : (σ - ρ).PosSemidef := Matrix.le_iff.mp hle
  have htr : RCLike.re (σ - ρ).trace = 0 := by
    rw [trace_sub, map_sub, hσ.re_trace, hρ.re_trace, sub_self]
  exact (sub_eq_zero.mp (hpsd.re_trace_eq_zero_iff.mp htr)).symm

private lemma isDensityMatrix_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 1) :
    (diagonal (fun i ↦ (d i : 𝕜))).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd i, by simp⟩, ?_⟩
  rw [trace_diagonal, ← RCLike.ofReal_sum, hsum, RCLike.ofReal_one]

private lemma posDef_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal (fun i ↦ (d i : 𝕜))).PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ RCLike.pos_iff.mpr ⟨by simpa using hd i, by simp⟩

private lemma quantumRelAlphaEntropyReal_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (α : ℝ) {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    quantumRelAlphaEntropyReal α (diagonal (fun i ↦ (p i : 𝕜)))
      (diagonal (fun i ↦ (q i : 𝕜))) =
      α / (1 - α) * Real.log (∑ i, p i * q i ^ (α - 1)) -
        1 / (1 - α) * Real.log (∑ i, p i ^ α) +
        Real.log (∑ i, q i ^ α) := by
  rw [quantumRelAlphaEntropyReal_def, rpow_diagonal_ofReal hp α, rpow_diagonal_ofReal hq α,
    rpow_diagonal_ofReal hq (α - 1), diagonal_mul_diagonal, trace_diagonal, trace_diagonal,
    trace_diagonal]
  simp only [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re]

/-- For every `α > 0` with `α ≠ 1`, the quantum relative `α`-entropy fails Loewner monotonicity in
its second argument: there exist density matrices `ρ, σ` and a positive definite matrix `σ₀` with
`σ ≤ σ₀` such that `S_α(ρ ‖ σ) < S_α(ρ ‖ σ₀)`. -/
theorem exists_quantumRelAlphaEntropyReal_loewner_violation {𝕜 : Type*} [RCLike 𝕜]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    ∃ ρ σ σ₀ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ₀.PosDef ∧ σ ≤ σ₀ ∧
      quantumRelAlphaEntropyReal α ρ σ < quantumRelAlphaEntropyReal α ρ σ₀ ∧
      quantumRelAlphaEntropy α ρ σ < quantumRelAlphaEntropy α ρ σ₀ := by
  let p : Fin 2 → ℝ := ![1, 0]
  let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let q₀ : Fin 2 → ℝ := ![3 / 4, 5 / 4]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (p i : 𝕜)
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (q i : 𝕜)
  let σ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (q₀ i : 𝕜)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> simp [p]
  have hq : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq₀ : ∀ i, 0 < q₀ i := fun i ↦ by fin_cases i <;> norm_num [q₀]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hp (by simp [p, Fin.sum_univ_two])
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal (fun i ↦ (hq i).le) (by norm_num [q, Fin.sum_univ_two])
  have hσ_pd : σ.PosDef := posDef_diagonal_ofReal hq
  have hσ₀ : σ₀.PosDef := posDef_diagonal_ofReal hq₀
  have hle : σ ≤ σ₀ := by
    rw [Matrix.le_iff]
    have hdiff : σ₀ - σ = diagonal fun i : Fin 2 ↦ (if i = 0 then (0 : 𝕜) else 1) := by
      rw [show (σ₀ - σ) = diagonal fun i : Fin 2 ↦ ((q₀ i - q i : ℝ) : 𝕜) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ, σ₀]]
      congr 1; ext i; fin_cases i
      · simp [q, q₀]
      · simp [show q₀ 1 - q 1 = 1 by norm_num [q, q₀]]
    rw [hdiff]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hval : ∀ {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i), d 0 = 3 / 4 →
      LinearMap.ker (diagonal fun i ↦ (d i : 𝕜)).mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      quantumRelAlphaEntropyReal α ρ (diagonal fun i ↦ (d i : 𝕜)) =
        α / (1 - α) * Real.log ((3 / 4 : ℝ) ^ (α - 1)) +
          Real.log ((3 / 4 : ℝ) ^ α + d 1 ^ α) := by
    intro d hd hd0
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
    have hM_pd : M.PosDef := posDef_diagonal_ofReal hd
    have hkerM : LinearMap.ker M.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hM_pd.mulVec_injective]; exact bot_le
    refine ⟨hkerM, ?_⟩
    rw [quantumRelAlphaEntropyReal_eq_trace_rpow hα hα1 hρ.posSemidef (isDensityMatrix_ne_zero hρ)
      hM_pd.posSemidef hkerM]
    have hT : RCLike.re (ρ * M ^ (α - 1)).trace = (3 / 4 : ℝ) ^ (α - 1) := by
      simp [ρ, M, rpow_diagonal_ofReal (fun i ↦ (hd i).le), diagonal_mul_diagonal,
        trace_diagonal, Fin.sum_univ_two, p, hd0]
    have hA : RCLike.re (ρ ^ α).trace = 1 := by
      simp [ρ, rpow_diagonal_ofReal hp α, trace_diagonal, Fin.sum_univ_two, p,
        Real.zero_rpow hα.ne']
    have hB : RCLike.re (M ^ α).trace = (3 / 4 : ℝ) ^ α + d 1 ^ α := by
      simp [M, rpow_diagonal_ofReal (fun i ↦ (hd i).le) α, trace_diagonal, Fin.sum_univ_two, hd0]
    have hTpos : 0 < (3 / 4 : ℝ) ^ (α - 1) := by positivity
    have hd1 : 0 < d 1 := hd 1
    have hBpos : 0 < (3 / 4 : ℝ) ^ α + d 1 ^ α := by positivity
    rw [hT, hA, hB, Real.one_rpow, mul_one,
      Real.log_mul hTpos.ne' (Real.rpow_pos_of_pos hBpos _).ne', Real.log_rpow hBpos]
    field_simp [sub_ne_zero.mpr hα1.symm, hα.ne']; ring
  obtain ⟨hker_σ, hS_σ⟩ := hval hq rfl
  obtain ⟨hker_σ₀, hS_σ₀⟩ := hval hq₀ rfl
  have hlt_pow : (1 / 4 : ℝ) ^ α < (5 / 4 : ℝ) ^ α :=
    Real.rpow_lt_rpow (by positivity) (by norm_num) hα
  have hq1 : 0 < q 1 := hq 1
  have hsum_pos : 0 < (3 / 4 : ℝ) ^ α + q 1 ^ α := by positivity
  have hlt_real : quantumRelAlphaEntropyReal α ρ σ < quantumRelAlphaEntropyReal α ρ σ₀ := by
    rw [hS_σ, hS_σ₀]
    have hq_lt : (3 / 4 : ℝ) ^ α + q 1 ^ α < (3 / 4 : ℝ) ^ α + q₀ 1 ^ α := by
      simpa [q, q₀] using hlt_pow
    have hlog_lt := Real.log_lt_log hsum_pos hq_lt
    linarith
  refine ⟨ρ, σ, σ₀, hρ, hσ, hσ₀, hle, hlt_real, ?_⟩
  rw [quantumRelAlphaEntropy_of_ker_le hker_σ, quantumRelAlphaEntropy_of_ker_le hker_σ₀,
    EReal.coe_lt_coe_iff]
  exact hlt_real

private lemma conjTranspose_single_mul_single {m n : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] (i : m) (j : n) (c : ℂ) :
    (Matrix.single i j c)ᴴ * Matrix.single i j c = Matrix.single j j (star c * c) := by
  ext a b
  rw [Matrix.conjTranspose_single, Matrix.mul_apply, Fintype.sum_eq_single i]
  · by_cases ha : j = a
    · subst ha
      by_cases hb : j = b
      · subst hb; simp
      · simp [hb]
    · simp [single_apply, ha]
  · intro k hk; simp [hk.symm]

private lemma single_mul_diagonal_mul_conjTranspose_single {m n : Type*} [Fintype n] [DecidableEq m]
    [DecidableEq n] (i : m) (j : n) (c : ℂ) (d : n → ℂ) :
    Matrix.single i j c * diagonal d * (Matrix.single i j c)ᴴ =
      Matrix.single i i ((c * star c) * d j) := by
  ext a b
  rw [Matrix.conjTranspose_single, Matrix.mul_apply, Fintype.sum_eq_single j]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single j]
    · by_cases ha : i = a
      · subst ha
        by_cases hb : i = b
        · subst hb; simp; ring
        · simp [hb]
      · simp [single_apply, ha]
    · intro k hk; simp [hk.symm]
  · intro k hk; simp [hk.symm]

/-- Kraus operator family of the two-level channel showing strict decrease of `S_{1/2}`. -/
noncomputable def example1Kraus : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.single 0 0 ((Real.sqrt (3 / 5) : ℝ) : ℂ)
  | 1 => Matrix.single 0 1 ((Real.sqrt (1 / 20) : ℝ) : ℂ)
  | 2 => Matrix.single 1 0 ((Real.sqrt (2 / 5) : ℝ) : ℂ)
  | 3 => Matrix.single 1 1 ((Real.sqrt (19 / 20) : ℝ) : ℂ)

/-- The operator family `example1Kraus` satisfies the trace-preserving completeness condition. -/
theorem isKrausChannel_example1Kraus : IsKrausChannel example1Kraus := by
  rw [isKrausChannel_iff, Fin.sum_univ_four]
  simp only [example1Kraus, conjTranspose_single_mul_single, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num),
    Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact output matrices of `krausApply example1Kraus` on `diag(17/20, 3/20)` and
`diag(1/4, 3/4)`. -/
theorem krausApply_example1_states :
    krausApply example1Kraus (diagonal ![(17 / 20 : ℂ), 3 / 20]) =
      diagonal ![(207 / 400 : ℂ), 193 / 400] ∧
    krausApply example1Kraus (diagonal ![(1 / 4 : ℂ), 3 / 4]) =
      diagonal ![(3 / 16 : ℂ), 13 / 16] := by
  have hsq : ∀ {r : ℝ}, 0 ≤ r → ((r.sqrt : ℝ) : ℂ) * ((r.sqrt : ℝ) : ℂ) = (r : ℂ) := fun hr ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  constructor <;>
  · rw [krausApply_def, Fin.sum_univ_four]
    simp only [example1Kraus, single_mul_diagonal_mul_conjTranspose_single, Complex.star_def,
      Complex.conj_ofReal]
    rw [hsq (by norm_num), hsq (by norm_num), hsq (by norm_num), hsq (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma log_half_diagonal_two {𝕜 : Type*} [RCLike 𝕜] (p q : Fin 2 → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) :
    quantumRelAlphaEntropyReal (2⁻¹) (diagonal fun i ↦ (p i : 𝕜))
      (diagonal fun i ↦ (q i : 𝕜)) =
      Real.log (((p 0 / Real.sqrt (q 0) + p 1 / Real.sqrt (q 1)) *
        (Real.sqrt (q 0) + Real.sqrt (q 1))) /
        (Real.sqrt (p 0) + Real.sqrt (p 1)) ^ 2) := by
  have h1 : ∀ i : Fin 2, q i ^ ((2 : ℝ)⁻¹ - 1) = (Real.sqrt (q i))⁻¹ := fun i ↦ by
    rw [show (2 : ℝ)⁻¹ - 1 = -(2⁻¹ : ℝ) by norm_num, Real.rpow_neg (hq i).le,
      ← one_div 2, Real.sqrt_eq_rpow]
  have h2 : ∀ i : Fin 2, p i ^ (2⁻¹ : ℝ) = Real.sqrt (p i) := fun i ↦ by
    rw [← one_div 2, Real.sqrt_eq_rpow]
  have h3 : ∀ i : Fin 2, q i ^ (2⁻¹ : ℝ) = Real.sqrt (q i) := fun i ↦ by
    rw [← one_div 2, Real.sqrt_eq_rpow]
  rw [quantumRelAlphaEntropyReal_diagonal_ofReal (2⁻¹) (fun i ↦ (hp i).le) (fun i ↦ (hq i).le)]
  simp only [Fin.sum_univ_two, h1, h2, h3, ← div_eq_mul_inv]
  rw [show (2 : ℝ)⁻¹ / (1 - 2⁻¹) = 1 by norm_num, show (1 : ℝ) / (1 - 2⁻¹) = 2 by norm_num, one_mul]
  have hq0 := Real.sqrt_pos.mpr (hq 0); have hq1 := Real.sqrt_pos.mpr (hq 1)
  have hp0 := Real.sqrt_pos.mpr (hp 0); have hp1 := Real.sqrt_pos.mpr (hp 1)
  have hp0' := hp 0; have hp1' := hp 1
  have ha : 0 < p 0 / Real.sqrt (q 0) + p 1 / Real.sqrt (q 1) := by positivity
  have hb : 0 < Real.sqrt (p 0) + Real.sqrt (p 1) := by positivity
  have hc : 0 < Real.sqrt (q 0) + Real.sqrt (q 1) := by positivity
  rw [Real.log_div (mul_pos ha hc).ne' (pow_ne_zero 2 hb.ne'), Real.log_mul ha.ne' hc.ne',
    Real.log_pow]
  norm_num; ring

private lemma example1_ratio_lt :
    ((207 / 400 / Real.sqrt (3 / 16) + 193 / 400 / Real.sqrt (13 / 16)) *
      (Real.sqrt (3 / 16) + Real.sqrt (13 / 16))) /
      (Real.sqrt (207 / 400) + Real.sqrt (193 / 400)) ^ 2 <
    ((17 / 20 / Real.sqrt (1 / 4) + 3 / 20 / Real.sqrt (3 / 4)) *
      (Real.sqrt (1 / 4) + Real.sqrt (3 / 4))) /
      (Real.sqrt (17 / 20) + Real.sqrt (3 / 20)) ^ 2 := by
  have hs3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (174 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs13_lo : (36 / 10 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs13_hi : Real.sqrt 13 < (37 / 10 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs207_lo : (143 / 10 : ℝ) < Real.sqrt 207 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs193_lo : (138 / 10 : ℝ) < Real.sqrt 193 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs17_hi : Real.sqrt 17 < (413 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs20_lo : (447 / 100 : ℝ) < Real.sqrt 20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_div : ∀ a b c : ℝ, c = b ^ 2 → 0 ≤ a → 0 < b →
      Real.sqrt (a / c) = Real.sqrt a / b :=
    fun a b c hc ha hb ↦ by rw [hc, Real.sqrt_div ha, Real.sqrt_sq hb.le]
  rw [hsq_div 3 4 16 (by norm_num) (by norm_num) (by norm_num),
    hsq_div 13 4 16 (by norm_num) (by norm_num) (by norm_num),
    hsq_div 207 20 400 (by norm_num) (by norm_num) (by norm_num),
    hsq_div 193 20 400 (by norm_num) (by norm_num) (by norm_num),
    hsq_div 1 2 4 (by norm_num) (by norm_num) (by norm_num),
    hsq_div 3 2 4 (by norm_num) (by norm_num) (by norm_num),
    Real.sqrt_one, Real.sqrt_div (by norm_num) 20, Real.sqrt_div (by norm_num) 20]
  have h_a1 : (207 / 400 : ℝ) / (Real.sqrt 3 / 4) + 193 / 400 / (Real.sqrt 13 / 4) < 175 / 100 := by
    have h1 : (207 / 400 : ℝ) / (Real.sqrt 3 / 4) < 207 / 400 / (173 / 100 / 4) := by gcongr
    have h2 : (193 / 400 : ℝ) / (Real.sqrt 13 / 4) < 193 / 400 / (36 / 10 / 4) := by gcongr
    linarith
  have h_a2 : Real.sqrt 3 / 4 + Real.sqrt 13 / 4 < (137 / 100 : ℝ) := by linarith
  have h_a3 : (14 / 10 : ℝ) < Real.sqrt 207 / 20 + Real.sqrt 193 / 20 := by linarith
  have h_after_ub :
      ((207 / 400 / (Real.sqrt 3 / 4) + 193 / 400 / (Real.sqrt 13 / 4)) *
        (Real.sqrt 3 / 4 + Real.sqrt 13 / 4)) /
        (Real.sqrt 207 / 20 + Real.sqrt 193 / 20) ^ 2 < 13 / 10 := by
    have hn := mul_lt_mul'' h_a1 h_a2 (by positivity) (by positivity)
    have hden_pos : 0 < Real.sqrt 207 / 20 + Real.sqrt 193 / 20 := by linarith
    have hd : (14 / 10 : ℝ) ^ 2 < (Real.sqrt 207 / 20 + Real.sqrt 193 / 20) ^ 2 :=
      pow_lt_pow_left₀ h_a3 (by norm_num) two_ne_zero
    exact (div_lt_div₀ hn hd.le (by positivity) (by positivity)).trans (by norm_num)
  have h_b1 : (187 / 100 : ℝ) < 17 / 20 / (1 / 2) + 3 / 20 / (Real.sqrt 3 / 2) := by
    have h2 : (3 / 20 : ℝ) / (174 / 100 / 2) < 3 / 20 / (Real.sqrt 3 / 2) := by gcongr
    linarith
  have h_b2 : (136 / 100 : ℝ) < 1 / 2 + Real.sqrt 3 / 2 := by linarith
  have h_b3 : Real.sqrt 17 / Real.sqrt 20 + Real.sqrt 3 / Real.sqrt 20 < 132 / 100 := by
    rw [← add_div]
    exact (div_lt_div₀ (add_lt_add hs17_hi hs3_hi) hs20_lo.le (by positivity) (by norm_num)).trans
      (by norm_num)
  have h_before_lb :
      (14 / 10 : ℝ) <
        ((17 / 20 / (1 / 2) + 3 / 20 / (Real.sqrt 3 / 2)) * (1 / 2 + Real.sqrt 3 / 2)) /
          (Real.sqrt 17 / Real.sqrt 20 + Real.sqrt 3 / Real.sqrt 20) ^ 2 := by
    have hn := mul_lt_mul'' h_b1 h_b2 (by norm_num) (by norm_num)
    have hs20_pos : 0 < Real.sqrt 20 := by linarith
    have hs3_pos : 0 < Real.sqrt 3 := by linarith
    have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
    have hd := pow_lt_pow_left₀ h_b3 (by positivity) two_ne_zero
    exact (by norm_num : (14 / 10 : ℝ) < (187 / 100 * (136 / 100)) / (132 / 100) ^ 2).trans
      (div_lt_div₀ hn hd.le (by positivity) (by positivity))
  linarith

private lemma diag2_eq_ofReal {a b : ℂ} (p : Fin 2 → ℝ) (ha : a = RCLike.ofReal (p 0))
    (hb : b = RCLike.ofReal (p 1)) :
    diagonal ![a, b] = diagonal fun i ↦ RCLike.ofReal (p i) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma diag3_eq_ofReal {a b c : ℂ} (p : Fin 3 → ℝ) (ha : a = RCLike.ofReal (p 0))
    (hb : b = RCLike.ofReal (p 1)) (hc : c = RCLike.ofReal (p 2)) :
    diagonal ![a, b, c] = diagonal fun i ↦ RCLike.ofReal (p i) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]

private lemma quantumRelAlphaEntropyReal_two_diagonal_ofReal {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {p q : m → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : 0 < ∑ i, p i * q i) (hp2 : 0 < ∑ i, p i ^ 2) (hq2 : 0 < ∑ i, q i ^ 2) :
    quantumRelAlphaEntropyReal 2 (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      Real.log ((∑ i, p i ^ 2) * (∑ i, q i ^ 2) / (∑ i, p i * q i) ^ 2) := by
  rw [quantumRelAlphaEntropyReal_diagonal_ofReal 2 hp hq]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  rw [Real.log_div (mul_pos hp2 hq2).ne' (pow_ne_zero 2 hpq.ne'), Real.log_mul hp2.ne' hq2.ne',
    Real.log_pow]
  norm_num; ring

/-- The two-qubit channel `example1Kraus` strictly decreases `S_{1/2}(ρ ‖ σ)` for
`ρ = diag(17/20, 3/20)` and `σ = diag(1/4, 3/4)`. -/
theorem example1_channel_decreases_relAlphaEntropy :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![17 / 20, 3 / 20]
    let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1 / 4, 3 / 4]
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ IsKrausChannel example1Kraus ∧
      (krausApply example1Kraus ρ).IsDensityMatrix ∧
      (krausApply example1Kraus σ).IsDensityMatrix ∧
      quantumRelAlphaEntropyReal (2⁻¹) (krausApply example1Kraus ρ)
        (krausApply example1Kraus σ) < quantumRelAlphaEntropyReal (2⁻¹) ρ σ := by
  let p : Fin 2 → ℝ := ![17 / 20, 3 / 20]; let q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let p' : Fin 2 → ℝ := ![207 / 400, 193 / 400]; let q' : Fin 2 → ℝ := ![3 / 16, 13 / 16]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hp'_pos : ∀ i, 0 < p' i := fun i ↦ by fin_cases i <;> norm_num [p']
  have hq'_pos : ∀ i, 0 < q' i := fun i ↦ by fin_cases i <;> norm_num [q']
  have hρ_dm : (diagonal ![17 / 20, 3 / 20] : Matrix (Fin 2) (Fin 2) ℂ).IsDensityMatrix := by
    rw [diag2_eq_ofReal p (by simp [p]) (by simp [p])]
    exact isDensityMatrix_diagonal_ofReal (fun i ↦ (hp_pos i).le)
      (by rw [Fin.sum_univ_two]; simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hσ_dm : (diagonal ![1 / 4, 3 / 4] : Matrix (Fin 2) (Fin 2) ℂ).IsDensityMatrix := by
    rw [diag2_eq_ofReal q (by simp [q]) (by simp [q])]
    exact isDensityMatrix_diagonal_ofReal (fun i ↦ (hq_pos i).le)
      (by rw [Fin.sum_univ_two]; simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hK := isKrausChannel_example1Kraus; have hst := krausApply_example1_states
  refine ⟨hρ_dm, hσ_dm, hK, hK.isDensityMatrix_krausApply hρ_dm,
    hK.isDensityMatrix_krausApply hσ_dm, ?_⟩
  rw [hst.1, hst.2, diag2_eq_ofReal p' (by simp [p']) (by simp [p']),
    diag2_eq_ofReal q' (by simp [q']) (by simp [q']),
    diag2_eq_ofReal p (by simp [p]) (by simp [p]),
    diag2_eq_ofReal q (by simp [q]) (by simp [q]),
    log_half_diagonal_two p' q' hp'_pos hq'_pos, log_half_diagonal_two p q hp_pos hq_pos]
  have hq'0 := Real.sqrt_pos.mpr (hq'_pos 0); have hq'1 := Real.sqrt_pos.mpr (hq'_pos 1)
  have hp'0 := Real.sqrt_pos.mpr (hp'_pos 0); have hp'1 := Real.sqrt_pos.mpr (hp'_pos 1)
  have hp'0' := hp'_pos 0; have hp'1' := hp'_pos 1
  refine Real.log_lt_log (by positivity) ?_
  simpa only [p, q, p', q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    using example1_ratio_lt

/-- Kraus operator family of the qutrit-to-qubit channel violating the data-processing inequality
for `S_2`. -/
def example2Kraus : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 1 1
  | 2 => Matrix.single 1 2 1

/-- The operator family `example2Kraus` satisfies the trace-preserving completeness condition. -/
theorem isKrausChannel_example2Kraus : IsKrausChannel example2Kraus := by
  rw [isKrausChannel_iff, Fin.sum_univ_three]
  simp only [example2Kraus, conjTranspose_single_mul_single, star_one, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact output matrices of `krausApply example2Kraus` on `diag(1/2, 1/4, 1/4)` and
`diag(7/10, 1/5, 1/10)`. -/
theorem krausApply_example2_states :
    krausApply example2Kraus (diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 4]) =
      diagonal ![(1 / 2 : ℂ), 1 / 2] ∧
    krausApply example2Kraus (diagonal ![(7 / 10 : ℂ), 1 / 5, 1 / 10]) =
      diagonal ![(7 / 10 : ℂ), 3 / 10] := by
  constructor <;>
  · rw [krausApply_def, Fin.sum_univ_three]
    simp only [example2Kraus, single_mul_diagonal_mul_conjTranspose_single, star_one, mul_one,
      one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- The qutrit-to-qubit quantum channel `example2Kraus` strictly increases `S_2(ρ ‖ σ)`,
demonstrating failure of the data-processing inequality. -/
theorem example2_channel_violates_dpi :
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1 / 2, 1 / 4, 1 / 4]
    let σ : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![7 / 10, 1 / 5, 1 / 10]
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ IsKrausChannel example2Kraus ∧
      (krausApply example2Kraus ρ).IsDensityMatrix ∧
      (krausApply example2Kraus σ).IsDensityMatrix ∧
      quantumRelAlphaEntropyReal 2 ρ σ = Real.log (324 / 289) ∧
      quantumRelAlphaEntropyReal 2 (krausApply example2Kraus ρ) (krausApply example2Kraus σ) =
        Real.log (29 / 25) ∧
      quantumRelAlphaEntropyReal 2 ρ σ <
        quantumRelAlphaEntropyReal 2 (krausApply example2Kraus ρ) (krausApply example2Kraus σ) := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]; let q : Fin 3 → ℝ := ![7 / 10, 1 / 5, 1 / 10]
  let p' : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let q' : Fin 2 → ℝ := ![7 / 10, 3 / 10]
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hp'_nn : ∀ i, 0 ≤ p' i := fun i ↦ by fin_cases i <;> norm_num [p']
  have hq'_nn : ∀ i, 0 ≤ q' i := fun i ↦ by fin_cases i <;> norm_num [q']
  have hρ_dm : (diagonal ![1 / 2, 1 / 4, 1 / 4] : Matrix (Fin 3) (Fin 3) ℂ).IsDensityMatrix := by
    rw [diag3_eq_ofReal p (by simp [p]) (by simp [p]) (by simp [p])]
    exact isDensityMatrix_diagonal_ofReal hp_nn (by simp [p, Fin.sum_univ_three]; norm_num)
  have hσ_dm : (diagonal ![7 / 10, 1 / 5, 1 / 10] : Matrix (Fin 3) (Fin 3) ℂ).IsDensityMatrix := by
    rw [diag3_eq_ofReal q (by simp [q]) (by simp [q]) (by simp [q])]
    exact isDensityMatrix_diagonal_ofReal hq_nn (by simp [q, Fin.sum_univ_three]; norm_num)
  have hK := isKrausChannel_example2Kraus; have hst := krausApply_example2_states
  have hval_before :
      quantumRelAlphaEntropyReal 2 (diagonal fun i : Fin 3 ↦ RCLike.ofReal (K := ℂ) (p i))
        (diagonal fun i : Fin 3 ↦ RCLike.ofReal (K := ℂ) (q i)) = Real.log (324 / 289) := by
    rw [quantumRelAlphaEntropyReal_two_diagonal_ofReal (𝕜 := ℂ) hp_nn hq_nn
      (by simp [p, q, Fin.sum_univ_three]; norm_num)
      (by simp [p, Fin.sum_univ_three]; norm_num) (by simp [q, Fin.sum_univ_three]; norm_num)]
    simp [p, q, Fin.sum_univ_three]; norm_num
  have hval_after :
      quantumRelAlphaEntropyReal 2 (diagonal fun i : Fin 2 ↦ RCLike.ofReal (K := ℂ) (p' i))
        (diagonal fun i : Fin 2 ↦ RCLike.ofReal (K := ℂ) (q' i)) = Real.log (29 / 25) := by
    rw [quantumRelAlphaEntropyReal_two_diagonal_ofReal (𝕜 := ℂ) hp'_nn hq'_nn
      (by simp [p', q', Fin.sum_univ_two]; norm_num)
      (by simp [p', Fin.sum_univ_two]) (by simp [q', Fin.sum_univ_two]; norm_num)]
    simp [p', q', Fin.sum_univ_two]; norm_num
  refine ⟨hρ_dm, hσ_dm, hK, hK.isDensityMatrix_krausApply hρ_dm,
    hK.isDensityMatrix_krausApply hσ_dm, ?_, ?_, ?_⟩
  · rw [diag3_eq_ofReal p (by simp [p]) (by simp [p]) (by simp [p]),
      diag3_eq_ofReal q (by simp [q]) (by simp [q]) (by simp [q])]; exact hval_before
  · rw [hst.1, hst.2, diag2_eq_ofReal p' (by simp [p']) (by simp [p']),
      diag2_eq_ofReal q' (by simp [q']) (by simp [q'])]; exact hval_after
  · rw [hst.1, hst.2, diag3_eq_ofReal p (by simp [p]) (by simp [p]) (by simp [p]),
      diag3_eq_ofReal q (by simp [q]) (by simp [q]) (by simp [q]),
      diag2_eq_ofReal p' (by simp [p']) (by simp [p']),
      diag2_eq_ofReal q' (by simp [q']) (by simp [q']), hval_before, hval_after]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end NonMonotonicityAndChannels

/-! ### Zero-Order Limit and Min-Relative Entropy Characterization -/

section ZeroLimitAndMinRelativeEntropy

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- As `α → 0⁺`, the real quantum relative `α`-entropy `S_α(ρ ‖ σ)` of density matrices satisfying
`ker σ ≤ ker ρ` converges to `log (Tr(Π_σ) / Tr(Π_ρ))`. -/
theorem IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropyReal α ρ σ) (𝓝[>] 0)
      (𝓝 (Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace))) := by
  have hρ0 : ρ ≠ 0 := isDensityMatrix_ne_zero hρ
  have hσ0 : σ ≠ 0 := isDensityMatrix_ne_zero hσ
  have hsup_ρ : 0 < RCLike.re ρ.supportProj.trace :=
    hρ.posSemidef.re_trace_supportProj_pos_of_ne_zero hρ0
  have hsup_σ : 0 < RCLike.re σ.supportProj.trace :=
    hσ.posSemidef.re_trace_supportProj_pos_of_ne_zero hσ0
  have hre_cont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) := by
    simp only [Matrix.trace, diag_apply]; fun_prop
  have hσ_rpow : Tendsto (fun α : ℝ ↦ σ ^ (α - 1)) (𝓝[>] 0) (𝓝 (σ ^ (-1 : ℝ))) := by
    simp_rw [CFC.rpow_eq_cfc_real hσ.posSemidef.nonneg]
    refine TauCeti.tendsto_matrix_cfc_fun (fun t ↦ ?_) σ
    by_cases ht : t = 0
    · subst ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with α (hα : α < 1)
      rw [Real.zero_rpow (sub_ne_zero.mpr hα.ne), Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    · have hsub : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
        have hc : ContinuousAt (fun α : ℝ ↦ α - 1) 0 := continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def] using (Real.continuousAt_const_rpow ht).tendsto.comp hsub
  have hmul_lim : Tendsto (fun α : ℝ ↦ RCLike.re (ρ * σ ^ (α - 1)).trace) (𝓝[>] 0)
      (𝓝 (RCLike.re (ρ * σ ^ (-1 : ℝ)).trace)) :=
    (hre_cont.tendsto _).comp (tendsto_const_nhds.mul hσ_rpow)
  have hpos_mul : 0 < RCLike.re (ρ * σ ^ (-1 : ℝ)).trace := by
    simpa using re_trace_mul_rpow_pos_of_ker_le hρ.posSemidef hρ0 hσ.posSemidef hker 0
  have hlog_mul : Tendsto (fun α : ℝ ↦ Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace)) (𝓝[>] 0)
      (𝓝 (Real.log (RCLike.re (ρ * σ ^ (-1 : ℝ)).trace))) :=
    (Real.continuousAt_log hpos_mul.ne').tendsto.comp hmul_lim
  have hcoef1 : Tendsto (fun α : ℝ ↦ α / (1 - α)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt (fun α : ℝ ↦ α / (1 - α)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun α : ℝ ↦ α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace))
      (𝓝[>] 0) (𝓝 0) := by simpa using hcoef1.mul hlog_mul
  have hlog_ρ : Tendsto (fun α : ℝ ↦ Real.log (RCLike.re (ρ ^ α).trace)) (𝓝[>] 0)
      (𝓝 (Real.log (RCLike.re ρ.supportProj.trace))) :=
    (Real.continuousAt_log hsup_ρ.ne').tendsto.comp
      ((hre_cont.tendsto _).comp hρ.posSemidef.tendsto_rpow_nhdsGT_zero)
  have hlog_σ : Tendsto (fun α : ℝ ↦ Real.log (RCLike.re (σ ^ α).trace)) (𝓝[>] 0)
      (𝓝 (Real.log (RCLike.re σ.supportProj.trace))) :=
    (Real.continuousAt_log hsup_σ.ne').tendsto.comp
      ((hre_cont.tendsto _).comp hσ.posSemidef.tendsto_rpow_nhdsGT_zero)
  have hcoef2 : Tendsto (fun α : ℝ ↦ 1 / (1 - α)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 1 / (1 - α)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htot := (hterm1.sub (hcoef2.mul hlog_ρ)).add hlog_σ
  have hlim_eq : 0 - 1 * Real.log (RCLike.re ρ.supportProj.trace) +
      Real.log (RCLike.re σ.supportProj.trace) =
      Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) := by
    rw [Real.log_div hsup_σ.ne' hsup_ρ.ne']; ring
  rw [hlim_eq] at htot
  exact htot.congr fun α ↦ (quantumRelAlphaEntropyReal_def α ρ σ).symm

/-- Extended-real version of `IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero`. -/
theorem IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0)
      (𝓝 ((Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) : ℝ) :
        EReal)) :=
  ((continuous_coe_real_ereal.tendsto _).comp
    (Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero
      hρ hσ hker)).congr fun _ ↦ (quantumRelAlphaEntropy_of_ker_le hker).symm

/-- When `¬(ker σ ≤ ker ρ)`, `quantumRelAlphaEntropy α ρ σ` is identically `⊤` and hence
converges to `⊤` (rather than the finite real limit formula) as `α → 0⁺`. -/
theorem tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le
    {ρ σ : Matrix n n 𝕜} (hnot : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0) (𝓝 ⊤) :=
  tendsto_const_nhds.congr fun _ ↦ (quantumRelAlphaEntropy_of_not_ker_le hnot).symm

/-- Counterexample showing that Eq. `(limitatzero)` fails without the support condition
`ker σ ≤ ker ρ`: for `ρ = (1/2) • I₂` and `σ = diag(1, 0)`, `S_α(ρ ‖ σ)` converges to `⊤`
rather than `log (Tr(Π_σ) / Tr(Π_ρ))` as `α → 0⁺`. -/
theorem exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0) (𝓝 ⊤) ∧
      ¬Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0)
        (𝓝 ((Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) : ℝ) :
          EReal)) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ RCLike.ofReal (![1, 0] i)
  have hρ_dm : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_diagonal_ofReal
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
  have hnot : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    intro hle
    have hv : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [σ, mulVec_diagonal]
    have hρv := congrFun (LinearMap.mem_ker.mp (hle hv)) 1
    simp [ρ, Complex.real_smul] at hρv
  have hlim := tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le hnot
  refine ⟨ρ, σ, hρ_dm, hσ_dm, hnot, hlim, fun hbad ↦ ?_⟩
  exact EReal.top_ne_coe _ (tendsto_nhds_unique hlim hbad)

/-- When the reference state is maximally mixed, the `α → 0⁺` limit of `S_α(ρ ‖ σ)` agrees with
Datta's min-relative entropy `D_min(ρ ‖ σ)` for every density matrix `ρ`. -/
theorem quantumRelAlphaEntropy_zero_limit_eq_minRelativeEntropy_of_maximallyMixed [Nonempty n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    Real.log (RCLike.re ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).supportProj.trace /
        RCLike.re ρ.supportProj.trace) =
      minRelativeEntropyReal ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) ∧
    Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)))
      (𝓝[>] 0) (𝓝 (minRelativeEntropy ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)))) := by
  set u : Matrix n n 𝕜 := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)
  have hu_pd : u.PosDef := posDef_inv_card_smul_one
  have hρ0 : ρ ≠ 0 := isDensityMatrix_ne_zero hρ
  have hsup_ρ : 0 < RCLike.re ρ.supportProj.trace :=
    hρ.posSemidef.re_trace_supportProj_pos_of_ne_zero hρ0
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have heq_real : Real.log (RCLike.re u.supportProj.trace / RCLike.re ρ.supportProj.trace) =
      minRelativeEntropyReal ρ u := by
    rw [minRelativeEntropyReal_def, hu_pd.supportProj_eq_one, trace_one, RCLike.natCast_re,
      show ρ.supportProj * u = (Fintype.card n : ℝ)⁻¹ • ρ.supportProj by simp [u],
      trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      Real.log_div hcard_pos.ne' hsup_ρ.ne',
      Real.log_mul (inv_ne_zero hcard_pos.ne') hsup_ρ.ne', Real.log_inv]
    ring
  have hker : LinearMap.ker u.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hu_pd.mulVec_injective]; exact bot_le
  refine ⟨heq_real, ?_⟩
  rw [hρ.posSemidef.minRelativeEntropy_of_ker_le hρ0 hu_pd.posSemidef hker, ← heq_real]
  exact Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero
    hρ isDensityMatrix_inv_card_smul_one hker

private noncomputable def rankOneProj (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (j : n) : Matrix n n 𝕜 :=
  Matrix.of fun a c ↦ (b j).ofLp a * star ((b j).ofLp c)

private lemma rankOneProj_toEuclideanLin_apply
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j i : n) :
    (rankOneProj b j).toEuclideanLin (b i) =
      (((if i = j then (1 : ℝ) else 0 : ℝ) : 𝕜)) • b i := by
  have hvec : (rankOneProj b j).toEuclideanLin (b i) = ⟪b j, b i⟫_𝕜 • b j := by
    apply WithLp.ofLp_injective 2; ext a
    rw [toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ c, (b j).ofLp a * star ((b j).ofLp c) * (b i).ofLp c) =
      ((b i).ofLp ⬝ᵥ star (b j).ofLp) * (b j).ofLp a
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hvec]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, b.inner_eq_zero (Ne.symm hij)]

private lemma isSpectralDecomp_rankOneProj
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    IsSpectralDecomp (rankOneProj b j) (fun i ↦ if i = j then 1 else 0) b :=
  ⟨fun i ↦ by split_ifs <;> norm_num, rankOneProj_toEuclideanLin_apply b j⟩

omit [DecidableEq n] in
private lemma isDensityMatrix_rankOneProj
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    (rankOneProj b j).IsDensityMatrix := by
  classical
  have hsp := isSpectralDecomp_rankOneProj b j
  refine isDensityMatrix_iff.mpr ⟨hsp.posSemidef, ?_⟩
  rw [hsp.trace_eq_sum]; simp

omit [DecidableEq n] in
private lemma rankOneProj_mul_self
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    rankOneProj b j * rankOneProj b j = rankOneProj b j := by
  classical
  have hsp := isSpectralDecomp_rankOneProj b j
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  have hmul : (rankOneProj b j * rankOneProj b j).toEuclideanLin (b i) =
      (rankOneProj b j).toEuclideanLin ((rankOneProj b j).toEuclideanLin (b i)) := by
    apply WithLp.ofLp_injective 2; simp [toLpLin_apply, mulVec_mulVec]
  rw [hmul, hsp.toEuclideanLin_apply i, LinearMap.map_smul, hsp.toEuclideanLin_apply i, smul_smul]
  by_cases hij : i = j <;> simp [hij]

private lemma supportProj_rankOneProj
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    (rankOneProj b j).supportProj = rankOneProj b j := by
  have hsp := isSpectralDecomp_rankOneProj b j
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, supportProj_def]
  dsimp only
  rw [hsp.toEuclideanLin_cfc_apply _ i, hsp.toEuclideanLin_apply i]
  by_cases hij : i = j <;> simp [hij]

private lemma re_trace_rankOneProj_mul_of_posSemidef
    {σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) (j : n) :
    RCLike.re ((rankOneProj hσ.1.eigenvectorBasis j).supportProj * σ).trace =
      hσ.1.eigenvalues j := by
  let b := hσ.1.eigenvectorBasis
  have hsp := isSpectralDecomp_rankOneProj b j
  have hσ_id : (rankOneProj b j).supportProj * σ =
      cfc (id : ℝ → ℝ) (rankOneProj b j) * cfc (id : ℝ → ℝ) σ := by
    rw [supportProj_rankOneProj b j, cfc_id ℝ (rankOneProj b j) hsp.isHermitian.isSelfAdjoint,
      cfc_id ℝ σ hσ.1.isSelfAdjoint]
  rw [hσ_id, re_trace_cfc_mul_cfc_of_isSpectralDecomp hsp (PosSemidef.isSpectralDecomp hσ) id id]
  simp only [id_eq]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp [b]
    · intro x _ hx; simp [b, b.inner_eq_zero hx.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i _ hi; simp [hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- If `σ` is a density matrix such that for every pure state `ρ` the zero-order limit of
`S_α(ρ ‖ σ)` agrees with `D_min(ρ ‖ σ)` in `EReal`, then `σ` must be maximally mixed. -/
theorem eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy
    {σ : Matrix n n 𝕜} (hσ : σ.IsDensityMatrix)
    (h : ∀ ρ : Matrix n n 𝕜, ρ.IsDensityMatrix → ρ * ρ = ρ →
      (Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) : EReal) =
        minRelativeEntropy ρ σ) :
    σ = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜) := by
  have : Nonempty n := hσ.nonempty
  set b := hσ.isHermitian.eigenvectorBasis
  set q := hσ.isHermitian.eigenvalues
  set k : ℝ := RCLike.re σ.supportProj.trace
  have hσ0 : σ ≠ 0 := isDensityMatrix_ne_zero hσ
  have hk_pos : 0 < k := hσ.posSemidef.re_trace_supportProj_pos_of_ne_zero hσ0
  have hq_eq : ∀ j : n, q j = k⁻¹ := by
    intro j
    let ρj : Matrix n n 𝕜 := rankOneProj b j
    have hρj_dm : ρj.IsDensityMatrix := isDensityMatrix_rankOneProj b j
    have hρj_idem : ρj * ρj = ρj := rankOneProj_mul_self b j
    have hρj_sup : RCLike.re ρj.supportProj.trace = 1 := by
      rw [supportProj_rankOneProj b j, hρj_dm.re_trace]
    have hρj_mul : RCLike.re (ρj.supportProj * σ).trace = q j :=
      re_trace_rankOneProj_mul_of_posSemidef hσ.posSemidef j
    have heq := h ρj hρj_dm hρj_idem
    rw [hρj_sup, div_one] at heq
    have hpos_mul : 0 < RCLike.re (ρj.supportProj * σ).trace := by
      by_contra hnot
      rw [minRelativeEntropy_of_not_pos hnot] at heq
      exact EReal.coe_ne_top _ heq
    rw [minRelativeEntropy_of_pos hpos_mul, EReal.coe_eq_coe_iff, minRelativeEntropyReal_def,
      hρj_mul] at heq
    have hq_pos : 0 < q j := by rwa [← hρj_mul]
    have hlog_eq : Real.log k = Real.log (q j)⁻¹ := by rw [Real.log_inv]; exact heq
    have hk_eq := Real.log_injOn_pos (Set.mem_Ioi.mpr hk_pos)
      (Set.mem_Ioi.mpr (inv_pos.mpr hq_pos)) hlog_eq
    rw [hk_eq, inv_inv]
  have hsum_q : ∑ j : n, q j = 1 := by
    simpa [q, hσ.isHermitian.trace_eq_sum_eigenvalues] using hσ.re_trace
  have hk_card : k = (Fintype.card n : ℝ) := by
    have h1 : (Fintype.card n : ℝ) * k⁻¹ = 1 := by simpa [hq_eq] using hsum_q
    calc k = 1 * k := (one_mul k).symm
      _ = (Fintype.card n : ℝ) * k⁻¹ * k := by rw [h1]
      _ = (Fintype.card n : ℝ) := by rw [mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one]
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, hσ.isHermitian.toEuclideanLin_eigenvectorBasis j]
  change (q j : 𝕜) • b j = (((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).toEuclideanLin (b j))
  rw [hq_eq j, ← hk_card]
  apply WithLp.ofLp_injective 2; ext a
  simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]

/-- Corrected universal equivalence for the zero-order limit: for a density matrix `σ`,
`lim_{α → 0⁺} S_α(ρ ‖ σ) = D_min(ρ ‖ σ)` holds for every density matrix `ρ` if and only if
`σ` is the maximally mixed state `(card n)⁻¹ • 1`. -/
theorem tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff
    {σ : Matrix n n 𝕜} (hσ : σ.IsDensityMatrix) :
    (∀ ρ : Matrix n n 𝕜, ρ.IsDensityMatrix →
      Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0)
        (𝓝 (minRelativeEntropy ρ σ))) ↔
      σ = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜) := by
  have : Nonempty n := hσ.nonempty
  constructor
  · intro hall
    set u : Matrix n n 𝕜 := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)
    have hu_dm : u.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
    have hu_pd : u.PosDef := posDef_inv_card_smul_one
    have hu_mul : RCLike.re (u.supportProj * σ).trace = 1 := by
      rw [hu_pd.supportProj_eq_one, one_mul, hσ.re_trace]
    have hmin_u : minRelativeEntropy u σ = 0 := by
      rw [minRelativeEntropy_of_pos (by rw [hu_mul]; norm_num), minRelativeEntropyReal_def,
        hu_mul, Real.log_one, neg_zero, EReal.coe_zero]
    have hker_σ : LinearMap.ker σ.mulVecLin = ⊥ := by
      by_contra hne
      have hnot : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker u.mulVecLin := by
        have hker_u : LinearMap.ker u.mulVecLin = ⊥ :=
          LinearMap.ker_eq_bot.mpr hu_pd.mulVec_injective
        rwa [hker_u, le_bot_iff]
      have hlim_u := hall u hu_dm
      rw [hmin_u] at hlim_u
      have hconst : Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α u σ) (𝓝[>] 0) (𝓝 ⊤) :=
        tendsto_const_nhds.congr fun _ ↦ (quantumRelAlphaEntropy_of_not_ker_le hnot).symm
      have hbot_eq := tendsto_nhds_unique hlim_u hconst
      simp at hbot_eq
    refine eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy hσ fun ρ hρ _ ↦ ?_
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [hker_σ]; exact bot_le
    exact tendsto_nhds_unique
      (Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero
        hρ hσ hker)
      (hall ρ hρ)
  · rintro rfl ρ hρ
    exact (quantumRelAlphaEntropy_zero_limit_eq_minRelativeEntropy_of_maximallyMixed hρ).2

/-- Pointwise fixed-pair counterexample refuting the unquantified zero-limit equivalence: for
`ρ = (1/2) • 1` and the non-maximally-mixed state `σ = diag(1/3, 2/3)`, we have `ker σ ≤ ker ρ`,
the zero-order limit of `S_α(ρ ‖ σ)` equals `D_min(ρ ‖ σ) = 0`, yet `σ ≠ (1/2) • 1`. -/
theorem exists_lemma14_fixed_pair_counterexample :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) =
        minRelativeEntropyReal ρ σ ∧
      Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0)
        (𝓝 (minRelativeEntropy ρ σ)) ∧
      σ ≠ (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let q : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ RCLike.ofReal (q i)
  have hρ_dm : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hρ_pd : ρ.PosDef := by
    simpa [ρ] using (posDef_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hσ_dm : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal (fun i ↦ (hq_pos i).le)
      (by rw [Fin.sum_univ_two]; simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hσ_pd : σ.PosDef := posDef_diagonal_ofReal hq_pos
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
  have hρ_sup : ρ.supportProj = 1 := hρ_pd.supportProj_eq_one
  have hσ_sup : σ.supportProj = 1 := hσ_pd.supportProj_eq_one
  have heq_real :
      Real.log (RCLike.re σ.supportProj.trace / RCLike.re ρ.supportProj.trace) =
        minRelativeEntropyReal ρ σ := by
    rw [hρ_sup, hσ_sup, minRelativeEntropyReal_def, hρ_sup, one_mul, hσ_dm.re_trace,
      div_self (by norm_num [trace_one]), Real.log_one, neg_zero]
  have hlim :
      Tendsto (fun α : ℝ ↦ quantumRelAlphaEntropy α ρ σ) (𝓝[>] 0)
        (𝓝 (minRelativeEntropy ρ σ)) := by
    have hρ0 : ρ ≠ 0 := isDensityMatrix_ne_zero hρ_dm
    rw [hρ_dm.posSemidef.minRelativeEntropy_of_ker_le hρ0 hσ_dm.posSemidef hker, ← heq_real]
    exact Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero
      hρ_dm hσ_dm hker
  have hne : σ ≠ (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [σ, q, Complex.real_smul] at h00
  exact ⟨ρ, σ, hρ_dm, hσ_dm, hker, heq_real, hlim, hne⟩

end ZeroLimitAndMinRelativeEntropy

/-! ### Fidelity Relation at `α = 2` and Commuting Counterexample -/

section AlphaTwoFidelity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- At `α = 2`, on the support-dominated branch for nonzero positive semidefinite matrices,
`S_2(ρ ‖ σ) = log (Tr(ρ²) Tr(σ²) / (Tr(ρ σ))²)`. -/
theorem quantumRelAlphaEntropyReal_two_eq_log_sq_trace
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal 2 ρ σ =
      Real.log (RCLike.re (ρ ^ (2 : ℝ)).trace * RCLike.re (σ ^ (2 : ℝ)).trace /
        RCLike.re (ρ * σ).trace ^ 2) := by
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hT : 0 < RCLike.re (ρ * σ).trace := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, CFC.rpow_one σ hσ.nonneg] using
      re_trace_mul_rpow_pos_of_ker_le hρ hρ0 hσ hker 2
  have hA : 0 < RCLike.re (ρ ^ (2 : ℝ)).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hρ hρ0 2
  have hB : 0 < RCLike.re (σ ^ (2 : ℝ)).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hσ hσ0 2
  rw [quantumRelAlphaEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num,
    CFC.rpow_one σ hσ.nonneg, Real.log_div (mul_pos hA hB).ne' (pow_ne_zero 2 hT.ne'),
    Real.log_mul hA.ne' hB.ne', Real.log_pow]
  norm_num
  ring

/-- Repaired fidelity identity at `α = 2` for commuting positive semidefinite matrices:
`S_2(ρ ‖ σ) = log (Tr(ρ²) Tr(σ²) / F(ρ², σ²)²)`. -/
theorem PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) (hcomm : Commute ρ σ) :
    quantumRelAlphaEntropyReal 2 ρ σ =
      Real.log (RCLike.re (ρ ^ (2 : ℝ)).trace * RCLike.re (σ ^ (2 : ℝ)).trace /
        fidelity (ρ ^ (2 : ℝ)) (σ ^ (2 : ℝ)) ^ 2) := by
  rw [quantumRelAlphaEntropyReal_two_eq_log_sq_trace hρ hρ0 hσ hker,
    hρ.fidelity_rpow_two_of_commute hσ hcomm]

/-- Density-matrix specialization of
`PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) (hcomm : Commute ρ σ) :
    quantumRelAlphaEntropyReal 2 ρ σ =
      Real.log (RCLike.re (ρ ^ (2 : ℝ)).trace * RCLike.re (σ ^ (2 : ℝ)).trace /
        fidelity (ρ ^ (2 : ℝ)) (σ ^ (2 : ℝ)) ^ 2) :=
  Papers.arxiv_2604_06908.PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute
    hρ.posSemidef (isDensityMatrix_ne_zero hρ) hσ.posSemidef hker hcomm

/-- Counterexample refuting the un-squared fidelity formula `S_2(ρ ‖ σ) = log(Tr(ρ²) Tr(σ²) /
F(ρ, σ)²)` even for commuting positive-definite density matrices: `ρ = diag(3/4, 1/4)` and
`σ = diag(1/4, 3/4)` yield `log (25 / 9) ≠ log (25 / 48)`. -/
theorem exists_alpha_two_fidelity_counterexample :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ.PosDef ∧ σ.PosDef ∧ Commute ρ σ ∧
      quantumRelAlphaEntropyReal 2 ρ σ ≠
        Real.log (RCLike.re (ρ ^ (2 : ℝ)).trace * RCLike.re (σ ^ (2 : ℝ)).trace /
          fidelity ρ σ ^ 2) := by
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]; let q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ RCLike.ofReal (p i)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ RCLike.ofReal (q i)
  have hp : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hρ_dm : ρ.IsDensityMatrix := isDensityMatrix_diagonal_ofReal (fun i ↦ (hp i).le)
    (by rw [Fin.sum_univ_two]; simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_diagonal_ofReal (fun i ↦ (hq i).le)
    (by rw [Fin.sum_univ_two]; simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hcomm : Commute ρ σ := by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ, mul_comm]
  have hS2 : quantumRelAlphaEntropyReal 2 ρ σ = Real.log (25 / 9) := by
    rw [show ρ = diagonal fun i ↦ RCLike.ofReal (p i) from rfl,
      show σ = diagonal fun i ↦ RCLike.ofReal (q i) from rfl,
      quantumRelAlphaEntropyReal_two_diagonal_ofReal (𝕜 := ℂ) (fun i ↦ (hp i).le)
        (fun i ↦ (hq i).le) (by simp [p, q, Fin.sum_univ_two]; norm_num)
        (by simp [p, Fin.sum_univ_two]; norm_num) (by simp [q, Fin.sum_univ_two]; norm_num)]
    simp [p, q, Fin.sum_univ_two]; norm_num
  have htr_sq : ∀ {d : Fin 2 → ℝ}, (∀ i, 0 ≤ d i) → d 0 ^ 2 + d 1 ^ 2 = 5 / 8 →
      RCLike.re ((diagonal fun i ↦ RCLike.ofReal (K := ℂ) (d i)) ^ (2 : ℝ)).trace = 5 / 8 :=
    fun {d} hd hsum ↦ by
      rw [rpow_diagonal_ofReal hd 2, trace_diagonal, ← RCLike.ofReal_sum, RCLike.ofReal_re,
        Fin.sum_univ_two]
      simpa [Real.rpow_two] using hsum
  have htr_ρ2 : RCLike.re (ρ ^ (2 : ℝ)).trace = 5 / 8 := htr_sq (fun i ↦ (hp i).le)
    (by simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have htr_σ2 : RCLike.re (σ ^ (2 : ℝ)).trace = 5 / 8 := htr_sq (fun i ↦ (hq i).le)
    (by simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hfid_sq : fidelity ρ σ ^ 2 = 3 / 4 := by
    rw [hρ_dm.posSemidef.fidelity_eq_re_trace_rpow_half_of_commute hσ_dm.posSemidef hcomm]
    dsimp only [ρ, σ]
    rw [rpow_diagonal_ofReal (fun i ↦ (hp i).le) (1 / 2),
      rpow_diagonal_ofReal (fun i ↦ (hq i).le) (1 / 2), diagonal_mul_diagonal, trace_diagonal]
    simp only [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re, Fin.sum_univ_two, p, q,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.sqrt_eq_rpow]
    have hsq1 : Real.sqrt (3 / 4 : ℝ) * Real.sqrt (1 / 4 : ℝ) = Real.sqrt 3 / 4 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; ring
    rw [hsq1, mul_comm (Real.sqrt (1 / 4 : ℝ)), hsq1]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨ρ, σ, hρ_dm, hσ_dm, posDef_diagonal_ofReal hp, posDef_diagonal_ofReal hq, hcomm, ?_⟩
  rw [hS2, htr_ρ2, htr_σ2, hfid_sq, show (5 / 8 * (5 / 8) / (3 / 4) : ℝ) = 25 / 48 by norm_num]
  exact ne_of_gt (Real.log_lt_log (by norm_num) (by norm_num))

end AlphaTwoFidelity

end Papers.arxiv_2604_06908

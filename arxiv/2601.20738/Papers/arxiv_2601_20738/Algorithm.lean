module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# SA-PEF Algorithm, Problem Formulation, Residual Contraction, and Compressors

Formalization of the federated optimization problem, contractive compression operators, smoothness,
stochastic gradient noise, and gradient dissimilarity assumptions, the Step-Ahead Partial Error
Feedback (SA-PEF) algorithm and its virtual-iterate identity, the residual contraction analysis
comparing SA-PEF against classical Error Feedback (EF), and the Top-$k$ and scaled-sign compression
operators on `EuclideanSpace ℝ (Fin d)` from `arXiv:2601.20738v1`.

## Main declarations

* `Papers.arxiv_2601_20738.globalObj`, `Papers.arxiv_2601_20738.globalGrad`,
  `Papers.arxiv_2601_20738.globalObjInf`, `Papers.arxiv_2601_20738.hasFDerivAt_globalObj`,
  `Papers.arxiv_2601_20738.hasLipschitzGrad_globalObj`,
  `Papers.arxiv_2601_20738.norm_globalGrad_sub_le`: federated objective, gradient, infimum, and
  $L$-smoothness (`TauCeti.HasLipschitzGrad`).
* `Papers.arxiv_2601_20738.IsContractiveCompressor`,
  `Papers.arxiv_2601_20738.IsDetContractiveCompressor`,
  `Papers.arxiv_2601_20738.IsRandomContractiveCompressor`,
  `Papers.arxiv_2601_20738.IsLocalStochasticNoise`,
  `Papers.arxiv_2601_20738.IsGradientDissimilar`: contractive compressors, martingale-difference
  stochastic gradient noise, and $(\beta^2, \nu^2)$ gradient dissimilarity.
* `Papers.arxiv_2601_20738.localDisplacementError`,
  `Papers.arxiv_2601_20738.localDisplacementError_le`,
  `Papers.arxiv_2601_20738.previewPoint`, `Papers.arxiv_2601_20738.clientGradMismatchSq`,
  `Papers.arxiv_2601_20738.avgGradMismatchSq`, `Papers.arxiv_2601_20738.avgGradMismatchSq_le`:
  motivating local displacement bound and gradient-mismatch probe.
* `Papers.arxiv_2601_20738.localIter`, `Papers.arxiv_2601_20738.localAccUpdate`,
  `Papers.arxiv_2601_20738.preCompUpdate`, `Papers.arxiv_2601_20738.nextResidual`,
  `Papers.arxiv_2601_20738.serverAggUpdate`, `Papers.arxiv_2601_20738.nextGlobalModel`,
  `Papers.arxiv_2601_20738.avgResidual`, `Papers.arxiv_2601_20738.avgLocalUpdate`,
  `Papers.arxiv_2601_20738.avgPreComp`, `Papers.arxiv_2601_20738.avgResidualEnergy`,
  `Papers.arxiv_2601_20738.virtualIterate`,
  `Papers.arxiv_2601_20738.virtualIterate_nextGlobalModel_eq`,
  `Papers.arxiv_2601_20738.virtualIterate_nextGlobalModel_sub_eq`,
  `Papers.arxiv_2601_20738.sapefState`, `Papers.arxiv_2601_20738.sapefModel`,
  `Papers.arxiv_2601_20738.sapefResidual`, `Papers.arxiv_2601_20738.sapefVirtualIterate`:
  SA-PEF update dynamics and virtual-iterate identity.
* `Papers.arxiv_2601_20738.rhoEF`, `Papers.arxiv_2601_20738.rhoFactor`,
  `Papers.arxiv_2601_20738.optAlpha`, `Papers.arxiv_2601_20738.rhoMin`,
  `Papers.arxiv_2601_20738.rhoFactor_sub_rhoEF_lt_zero_of_lt_optAlpha`,
  `Papers.arxiv_2601_20738.optAlpha_gt_84_of_le_one_eighth`,
  `Papers.arxiv_2601_20738.rhoMin_le_rhoFactor`, `Papers.arxiv_2601_20738.tendsto_rhoMin_zero`,
  `Papers.arxiv_2601_20738.tendsto_rhoMin_div_rhoEF_zero`: residual contraction analysis.
* `Papers.arxiv_2601_20738.IsTopKMask`, `Papers.arxiv_2601_20738.isTopKMask_topKSupport`,
  `Papers.arxiv_2601_20738.isDetContractiveCompressor_topKApply`,
  `Papers.arxiv_2601_20738.scaledSignCompressor`,
  `Papers.arxiv_2601_20738.isDetContractiveCompressor_scaledSignCompressor`:
  Top-$k$ ($\delta = d/k$, via `Optimization.topKApply`) and scaled-sign ($\delta = d$) compressors
  on `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{eq:global-obj}`, `\label{A1}`: `globalObj`, `globalGrad`, `globalObjInf`,
  `hasFDerivAt_globalObj`, `hasLipschitzGrad_globalObj`, `norm_globalGrad_sub_le`.
* `\label{def:compression-operator}`, `\label{A3}`:
  `IsContractiveCompressor`, `IsDetContractiveCompressor`, `IsRandomContractiveCompressor`,
  `IsLocalStochasticNoise`, `IsGradientDissimilar`.
* Section 3 (lines 183–188) and Section 5.4 (lines 517–530): `localDisplacementError_le`,
  `previewPoint`, `clientGradMismatchSq_le`, `avgGradMismatchSq_le`.
* `\label{alg:sa_pef}` (Section 3 and Appendix A.1): `localIter`, `localAccUpdate`,
  `preCompUpdate`, `nextResidual`, `serverAggUpdate`, `nextGlobalModel`, `virtualIterate`,
  `virtualIterate_nextGlobalModel_sub_eq`, `sapefState`, `sapefVirtualIterate`.
* `\label{prop:sapef-rho}` (Section 4 and Appendix A.2): `rhoEF`, `rhoFactor`, `optAlpha`,
  `rhoMin`, `rhoFactor_sub_rhoEF_lt_zero_of_lt_optAlpha`, `optAlpha_gt_84_of_le_one_eighth`,
  `rhoMin_le_rhoFactor`, `tendsto_rhoMin_zero`, `tendsto_rhoMin_div_rhoEF_zero`.
* `\label{lem:topk}` (Appendix B.1) and Appendix B.2 (line 1924): `IsTopKMask`,
  `isTopKMask_topKSupport`, `isDetContractiveCompressor_topKApply`, `scaledSignCompressor`,
  `isDetContractiveCompressor_scaledSignCompressor`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide errata notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

/-! ### Section 1: Federated Global Objective and Smoothness -/

section GlobalObjective
/-- Federated global objective $f(w) := \frac{1}{K}\sum_{k=1}^K f_k(w)$ over $K$ clients. -/
noncomputable def globalObj {E : Type*} {K : ℕ} (f : Fin K → E → ℝ) (w : E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, f k w
/-- Function-level defining equation for `globalObj`. -/
theorem globalObj_def {E : Type*} {K : ℕ} (f : Fin K → E → ℝ) :
    globalObj f = fun w ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k w := by rfl
/-- Pointwise evaluation of `globalObj`. -/
@[simp, grind =] theorem globalObj_apply {E : Type*} {K : ℕ} (f : Fin K → E → ℝ) (w : E) :
    globalObj f w = (K : ℝ)⁻¹ * ∑ k : Fin K, f k w := by rfl
/-- Federated global gradient $\nabla f(w) := \frac{1}{K}\sum_{k=1}^K \nabla f_k(w)$. -/
noncomputable def globalGrad {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (gradF : Fin K → E → E) (w : E) : E := (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k w
/-- Function-level defining equation for `globalGrad`. -/
theorem globalGrad_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ} (gradF : Fin K → E → E) :
    globalGrad gradF = fun w ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k w := by rfl
/-- Pointwise evaluation of `globalGrad`. -/
@[simp, grind =] theorem globalGrad_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (gradF : Fin K → E → E) (w : E) :
    globalGrad gradF w = (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k w := by rfl
/-- The global objective infimum $f^\star := \inf_{w \in E} f(w)$. -/
noncomputable def globalObjInf {E : Type*} {K : ℕ} (f : Fin K → E → ℝ) : ℝ :=
  sInf (Set.range (globalObj f))
/-- Defining equation for `globalObjInf`. -/
theorem globalObjInf_def {E : Type*} {K : ℕ} (f : Fin K → E → ℝ) :
    globalObjInf f = sInf (Set.range (globalObj f)) := by rfl
/-- If `globalObj f` is bounded below on `E`, then `globalObjInf f ≤ globalObj f w` for every $w
\in E$. -/
theorem globalObjInf_le {E : Type*} {K : ℕ} {f : Fin K → E → ℝ}
    (hbdd : BddBelow (Set.range (globalObj f))) (w : E) :
    globalObjInf f ≤ globalObj f w := csInf_le hbdd ⟨w, rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- If every local objective $f_k$ has Fréchet derivative represented by `gradF k w` at $w$, then
the federated objective `globalObj f` has Fréchet derivative represented by `globalGrad gradF w` at
$w$. -/
theorem hasFDerivAt_globalObj {K : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {w : E}
    (hf : ∀ k : Fin K, HasFDerivAt (f k) (innerSL ℝ (gradF k w)) w) :
    HasFDerivAt (globalObj f) (innerSL ℝ (globalGrad gradF w)) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ k : Fin K, f k x)
      (∑ k : Fin K, innerSL ℝ (gradF k w)) w :=
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hf k
  refine (hsum.const_mul (K : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp only [globalGrad_apply, map_smul, map_sum, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
/-- Under $L$-smoothness of each local client objective $f_k$ with gradient `gradF k` and $K > 0$,
the global gradient `globalGrad gradF` is globally $L$-Lipschitz. -/
theorem norm_globalGrad_sub_le {K : ℕ} {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hK : 0 < K) (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k)) (x y : E) :
    ‖globalGrad gradF x - globalGrad gradF y‖ ≤ L * ‖x - y‖ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [globalGrad_apply, globalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
  calc
    (K : ℝ)⁻¹ * ‖∑ k : Fin K, (gradF k x - gradF k y)‖
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k x - gradF k y‖ := by
        gcongr; exact norm_sum_le Finset.univ fun k ↦ gradF k x - gradF k y
    _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (L * ‖x - y‖) := by
        gcongr with k; exact (hf k).lipschitz x y
    _ = L * ‖x - y‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hKpos.ne']
/-- If $K > 0$ and each local objective $f_k$ is $L$-smooth with gradient `gradF k`, then the
global objective `globalObj f` is $L$-smooth with gradient `globalGrad gradF`. -/
theorem hasLipschitzGrad_globalObj {K : ℕ} {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hK : 0 < K) (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k)) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) :=
  ⟨(hf ⟨0, hK⟩).nonneg, fun w ↦ hasFDerivAt_globalObj fun k ↦ (hf k).hasFDerivAt w,
    norm_globalGrad_sub_le hK hf⟩

end GlobalObjective

/-! ### Section 2: Contractive Compressors, Stochastic Noise, and Gradient Dissimilarity -/

section Assumptions
/-- A (possibly randomized) compression operator $C : \Omega \to E \to E$ is $\delta$-contractive
with respect to a measure $\mu$ if $\delta > 0$ and `Optimization.IsContractiveCompressor C μ (1 /
\delta)`, i.e. $C(\cdot, w) \in L^2(\mu)$ and $\int \|C(\omega, w) - w\|^2 \, d\mu(\omega) \le (1
- 1/\delta) \|w\|^2$ for every $w \in E$. -/
def IsContractiveCompressor {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (δ : ℝ) (μ : Measure Ω) (C : Ω → E → E) : Prop :=
  0 < δ ∧ Optimization.IsContractiveCompressor C μ (1 / δ)
/-- Defining equation for `IsContractiveCompressor`. -/
theorem isContractiveCompressor_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (δ : ℝ) (μ : Measure Ω) (C : Ω → E → E) : IsContractiveCompressor δ μ C =
    (0 < δ ∧ Optimization.IsContractiveCompressor C μ (1 / δ)) := by rfl
/-- Characterization of `IsContractiveCompressor`. -/
@[simp, grind =]
theorem isContractiveCompressor_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {δ : ℝ} {μ : Measure Ω} {C : Ω → E → E} : IsContractiveCompressor δ μ C ↔
    0 < δ ∧ Optimization.IsContractiveCompressor C μ (1 / δ) := Iff.rfl
/-- Deterministic $\delta$-contractive compressor: $\delta > 0$ and
`Optimization.IsDetContractiveCompressor C (1 / δ)`, i.e. $\|C(w) - w\|^2 \le (1 - 1/\delta)\|w\|^2$
for all $w \in E$. -/
def IsDetContractiveCompressor {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (C : E → E) : Prop := 0 < δ ∧ Optimization.IsDetContractiveCompressor C (1 / δ)
/-- Defining equation for `IsDetContractiveCompressor`. -/
theorem isDetContractiveCompressor_def {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (C : E → E) :
    IsDetContractiveCompressor δ C =
    (0 < δ ∧ Optimization.IsDetContractiveCompressor C (1 / δ)) := by rfl
/-- Characterization of `IsDetContractiveCompressor`. -/
@[simp, grind =] theorem isDetContractiveCompressor_iff {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} {C : E → E} : IsDetContractiveCompressor δ C ↔
    0 < δ ∧ Optimization.IsDetContractiveCompressor C (1 / δ) := Iff.rfl
/-- Pointwise contraction bound $\|C(w) - w\|^2 \le (1 - 1/\delta)\|w\|^2$ of a deterministic
$\delta$-contractive compressor. -/
theorem IsDetContractiveCompressor.apply {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) (w : E) :
    ‖C w - w‖ ^ 2 ≤ (1 - 1 / δ) * ‖w‖ ^ 2 := hC.2.apply w
/-- Every deterministic $\delta$-contractive compressor maps $0$ to $0$. -/
theorem IsDetContractiveCompressor.map_zero {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) : C 0 = 0 := by
  have h0 := hC.apply 0
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h0
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (C 0)]) (norm_nonneg _))
/-- Every deterministic $\delta$-contractive compressor satisfies $\|C(w)\| \le 2 \|w\|$ for all $w
\in E$. -/
theorem IsDetContractiveCompressor.norm_le_two_mul {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) (w : E) : ‖C w‖ ≤ 2 * ‖w‖ := by
  have h1 : 1 - 1 / δ ≤ 1 := sub_le_self 1 (one_div_pos.mpr hC.1).le
  have hsq : ‖C w - w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    (hC.apply w).trans (mul_le_of_le_one_left (sq_nonneg ‖w‖) h1)
  have hsub : ‖C w - w‖ ≤ ‖w‖ := by
    by_contra! hlt
    nlinarith [norm_nonneg (C w - w), norm_nonneg w]
  calc
    ‖C w‖ = ‖(C w - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖C w - w‖ + ‖w‖ := norm_add_le (C w - w) w
    _ ≤ 2 * ‖w‖ := by linarith
/-- On a nontrivial normed group, any deterministic $\delta$-compressor satisfies $\delta \ge 1$. -/
theorem IsDetContractiveCompressor.one_le {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) : 1 ≤ δ :=
  (div_le_one hC.1).mp hC.2.le_one
/-- Constant-in-$\omega$ operator is $\delta$-contractive iff `IsDetContractiveCompressor`. -/
theorem isContractiveCompressor_const_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ} {C : E → E} :
    IsContractiveCompressor δ μ (fun _ w ↦ C w) ↔ IsDetContractiveCompressor δ C := by
  constructor
  · intro hC
    refine ⟨hC.1, Optimization.isDetContractiveCompressor_iff.mpr fun w ↦ ?_⟩
    simpa [integral_const, probReal_univ, one_smul] using hC.2.integral_norm_sub_sq_le w
  · intro hC
    exact ⟨hC.1, hC.2.isContractiveCompressor μ⟩
/-- The identity operator $\mathrm{id} : E \to E$ is $\delta$-contractive for all $\delta \ge 1$. -/
theorem isDetContractiveCompressor_id {E : Type*} [NormedAddCommGroup E] {δ : ℝ} (hδ : 1 ≤ δ) :
    IsDetContractiveCompressor δ (id : E → E) := by
  have hpos : 0 < δ := zero_lt_one.trans_le hδ
  exact ⟨hpos, Optimization.isDetContractiveCompressor_id.mono ((div_le_one hpos).mpr hδ)⟩
/-- Filtration-adapted $\delta$-contractive compression on $L^2(\mu; E)$ random vectors: $\delta >
0$, for every `m₀`-strongly measurable $u \in L^2(\mu; E)$ the compressed vector $\omega \mapsto
C(\omega, u(\omega))$ is `m₁`-strongly measurable, and $C$ is conditionally $(1/\delta)$-contractive
with respect to `m₀` (`Optimization.IsCondContractiveCompressor`). -/
def IsRandomContractiveCompressor {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E]
    (δ : ℝ) (m₀ m₁ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (C : Ω → E → E) : Prop :=
  0 < δ ∧
    (∀ u : Ω → E, StronglyMeasurable[m₀] u → MemLp u 2 μ →
      StronglyMeasurable[m₁] (fun ω ↦ C ω (u ω))) ∧
    Optimization.IsCondContractiveCompressor m₀ μ C (1 / δ)
/-- Defining equation for `IsRandomContractiveCompressor`. -/
theorem isRandomContractiveCompressor_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E]
    (δ : ℝ) (m₀ m₁ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (C : Ω → E → E) :
    IsRandomContractiveCompressor δ m₀ m₁ μ C =
    (0 < δ ∧
      (∀ u : Ω → E, StronglyMeasurable[m₀] u → MemLp u 2 μ →
        StronglyMeasurable[m₁] (fun ω ↦ C ω (u ω))) ∧
      Optimization.IsCondContractiveCompressor m₀ μ C (1 / δ)) := by rfl
/-- Characterization of `IsRandomContractiveCompressor`. -/
@[simp, grind =] theorem isRandomContractiveCompressor_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E]
    {δ : ℝ} {m₀ m₁ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {C : Ω → E → E} :
    IsRandomContractiveCompressor δ m₀ m₁ μ C ↔
    0 < δ ∧
      (∀ u : Ω → E, StronglyMeasurable[m₀] u → MemLp u 2 μ →
        StronglyMeasurable[m₁] (fun ω ↦ C ω (u ω))) ∧
      Optimization.IsCondContractiveCompressor m₀ μ C (1 / δ) := Iff.rfl
/-- Applying a filtration-adapted $\delta$-contractive compressor preserves `m₁`-measurability. -/
theorem IsRandomContractiveCompressor.stronglyMeasurable_comp {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {δ : ℝ} {m₀ m₁ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {C : Ω → E → E}
    (hC : IsRandomContractiveCompressor δ m₀ m₁ μ C)
    {u : Ω → E} (hu_meas : StronglyMeasurable[m₀] u) (hu_L2 : MemLp u 2 μ) :
    StronglyMeasurable[m₁] (fun ω ↦ C ω (u ω)) := hC.2.1 u hu_meas hu_L2
/-- Applying a filtration-adapted $\delta$-contractive compressor preserves $L^2(\mu; E)$. -/
theorem IsRandomContractiveCompressor.memLp_comp {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {δ : ℝ} {m₀ m₁ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {C : Ω → E → E}
    (hC : IsRandomContractiveCompressor δ m₀ m₁ μ C)
    {u : Ω → E} (hu_meas : StronglyMeasurable[m₀] u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ C ω (u ω)) 2 μ := hC.2.2.memLp_comp hu_meas hu_L2
/-- Expected squared-error contraction bound implied by `IsRandomContractiveCompressor`. -/
theorem IsRandomContractiveCompressor.integral_norm_sub_sq_le {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {δ : ℝ} {m₀ m₁ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {C : Ω → E → E} (hC : IsRandomContractiveCompressor δ m₀ m₁ μ C) (hm₀ : m₀ ≤ mΩ)
    {u : Ω → E} (hu_meas : StronglyMeasurable[m₀] u) (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ‖C ω (u ω) - u ω‖ ^ 2 ∂μ ≤ (1 - 1 / δ) * ∫ ω, ‖u ω‖ ^ 2 ∂μ :=
  hC.2.2.integral_norm_sub_sq_le hm₀ hu_meas hu_L2
/-- Any continuous deterministic $\delta$-contractive compressor $C : E \to E$ induces a
filtration-adapted $\delta$-contractive compressor on $L^2(\mu; E)$ whenever $m_0 \le m_1 \le
m_\Omega$. -/
theorem IsDetContractiveCompressor.isRandomContractiveCompressor_of_continuous
    {Ω E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) (hcont : Continuous C)
    {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm₀₁ : m₀ ≤ m₁) (hm₁ : m₁ ≤ mΩ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsRandomContractiveCompressor δ m₀ m₁ μ (fun _ w ↦ C w) := by
  refine ⟨hC.1, fun u hu_meas _ ↦ hcont.comp_stronglyMeasurable (hu_meas.mono hm₀₁),
    fun u hu_meas hu_L2 ↦ ?_⟩
  have hm₀ : m₀ ≤ mΩ := hm₀₁.trans hm₁
  have hCu_meas₀ : StronglyMeasurable[m₀] (fun ω ↦ C (u ω)) := hcont.comp_stronglyMeasurable hu_meas
  have hCu_L2 : MemLp (fun ω ↦ C (u ω)) 2 μ :=
    MemLp.of_le_mul hu_L2 (hCu_meas₀.mono hm₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hC.norm_le_two_mul (u ω))
  refine ⟨hCu_L2, ?_⟩
  have hint_sub : Integrable (fun ω ↦ ‖C (u ω) - u ω‖ ^ 2) μ :=
    (hCu_L2.sub hu_L2).integrable_norm_pow (by norm_num)
  have hu_sq_meas : StronglyMeasurable[m₀] (fun ω ↦ (1 - 1 / δ) * ‖u ω‖ ^ 2) :=
    (hu_meas.norm.pow 2).const_mul (1 - 1 / δ)
  have hint_rhs : Integrable (fun ω ↦ (1 - 1 / δ) * ‖u ω‖ ^ 2) μ :=
    (hu_L2.integrable_norm_pow (by norm_num)).const_mul (1 - 1 / δ)
  calc
    μ[fun ω ↦ ‖C (u ω) - u ω‖ ^ 2 | m₀]
      ≤ᵐ[μ] μ[fun ω ↦ (1 - 1 / δ) * ‖u ω‖ ^ 2 | m₀] :=
        condExp_mono hint_sub hint_rhs (Filter.Eventually.of_forall fun ω ↦ hC.apply (u ω))
    _ = fun ω ↦ (1 - 1 / δ) * ‖u ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable hm₀ hu_sq_meas hint_rhs
/-- On a second-countable Borel normed space $E$, any Borel-measurable deterministic
$\delta$-contractive compressor $C : E \to E$ induces a filtration-adapted $\delta$-contractive
compressor on $L^2(\mu; E)$ whenever $m_0 \le m_1 \le m_\Omega$. -/
theorem IsDetContractiveCompressor.isRandomContractiveCompressor_of_measurable
    {Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {δ : ℝ} {C : E → E} (hC : IsDetContractiveCompressor δ C) (hmeas : Measurable C)
    {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm₀₁ : m₀ ≤ m₁) (hm₁ : m₁ ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsRandomContractiveCompressor δ m₀ m₁ μ (fun _ w ↦ C w) := by
  refine ⟨hC.1, fun u hu_meas _ ↦ ?_, ?_⟩
  · exact (@Measurable.comp Ω E E m₁ _ _ C u hmeas
      (hu_meas.mono hm₀₁).measurable).stronglyMeasurable
  · have hm₀ : m₀ ≤ mΩ := hm₀₁.trans hm₁
    have hC_meas : StronglyMeasurable[m₀.prod inferInstance]
        (Function.uncurry fun (_ : Ω) (w : E) ↦ C w) :=
      (hmeas.comp (@measurable_snd Ω E m₀ _)).stronglyMeasurable
    exact Optimization.isCondContractiveCompressor_of_det hm₀ hC_meas fun _ u ↦ hC.apply u
/-- Local stochastic gradient noise conditions across $K$ clients over an inner-loop filtration
$\mathcal{F}$: $\sigma \ge 0$, each client noise process $\xi_k$ is a square-integrable
martingale-difference sequence with respect to $(\mathcal{F}, \mu)$, its conditional variance given
$\mathcal{F}_t$ is bounded almost everywhere by $\sigma^2$, and distinct clients' noises at the
same local step $t$ are orthogonal in $L^2(\mu; E)$. -/
def IsLocalStochasticNoise {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (σ : ℝ) (ξ : Fin K → ℕ → Ω → E) : Prop :=
  0 ≤ σ ∧
  (∀ k : Fin K, MeasureTheory.IsMartingaleDifference (ξ k) ℱ μ) ∧
  (∀ k : Fin K, ∀ t : ℕ, MemLp (ξ k t) 2 μ) ∧
  (∀ k : Fin K, ∀ t : ℕ, μ[fun ω ↦ ‖ξ k t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
  (∀ t : ℕ, ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∫ ω, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ ∂μ = 0)
/-- Defining equation for `IsLocalStochasticNoise`. -/
theorem isLocalStochasticNoise_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (σ : ℝ) (ξ : Fin K → ℕ → Ω → E) :
    IsLocalStochasticNoise ℱ μ σ ξ = (0 ≤ σ ∧
    (∀ k : Fin K, MeasureTheory.IsMartingaleDifference (ξ k) ℱ μ) ∧
    (∀ k : Fin K, ∀ t : ℕ, MemLp (ξ k t) 2 μ) ∧
    (∀ k : Fin K, ∀ t : ℕ, μ[fun ω ↦ ‖ξ k t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
    (∀ t : ℕ, ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∫ ω, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ ∂μ = 0)) := by rfl
/-- Characterization of `IsLocalStochasticNoise`. -/
@[simp, grind =] theorem isLocalStochasticNoise_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {σ : ℝ} {ξ : Fin K → ℕ → Ω → E} :
    IsLocalStochasticNoise ℱ μ σ ξ ↔ 0 ≤ σ ∧
    (∀ k : Fin K, MeasureTheory.IsMartingaleDifference (ξ k) ℱ μ) ∧
    (∀ k : Fin K, ∀ t : ℕ, MemLp (ξ k t) 2 μ) ∧
    (∀ k : Fin K, ∀ t : ℕ, μ[fun ω ↦ ‖ξ k t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
    (∀ t : ℕ, ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∫ ω, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ ∂μ = 0) := Iff.rfl
/-- The identically zero noise family satisfies `IsLocalStochasticNoise` for any $\sigma \ge 0$. -/
theorem isLocalStochasticNoise_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsLocalStochasticNoise ℱ μ σ (0 : Fin K → ℕ → Ω → E) := by
  refine ⟨hσ, fun _ ↦ MeasureTheory.isMartingaleDifference_zero ℱ μ,
    fun _ _ ↦ MemLp.zero, fun k t ↦ ?_, fun _ _ _ _ ↦ by simp⟩
  have hzero : (fun ω : Ω ↦ ‖(0 : Fin K → ℕ → Ω → E) k t ω‖ ^ 2) = (0 : Ω → ℝ) := by
    ext ω; simp
  rw [hzero, condExp_zero]
  exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg σ

namespace IsLocalStochasticNoise
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {σ : ℝ} {ξ : Fin K → ℕ → Ω → E}
/-- Nonnegativity of the noise variance parameter $\sigma$. -/
theorem nonneg (h : IsLocalStochasticNoise ℱ μ σ ξ) : 0 ≤ σ := h.1
/-- Each client noise process $\xi_k$ is a martingale-difference sequence. -/
theorem isMartingaleDifference (h : IsLocalStochasticNoise ℱ μ σ ξ) (k : Fin K) :
    MeasureTheory.IsMartingaleDifference (ξ k) ℱ μ := h.2.1 k
/-- Each noise vector $\xi_{k,t}$ belongs to $L^2(\mu; E)$. -/
theorem memLp (h : IsLocalStochasticNoise ℱ μ σ ξ) (k : Fin K) (t : ℕ) :
    MemLp (ξ k t) 2 μ := h.2.2.1 k t
/-- Conditional second moment of $\xi_{k,t}$ given $\mathcal{F}_t$ is bounded a.e. by $\sigma^2$. -/
theorem condExp_norm_sq_le (h : IsLocalStochasticNoise ℱ μ σ ξ) (k : Fin K) (t : ℕ) :
    μ[fun ω ↦ ‖ξ k t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := h.2.2.2.1 k t
/-- Cross-client unconditional orthogonality $\int \langle \xi_{k_1, t}, \xi_{k_2, t} \rangle \,
d\mu = 0$ for $k_1 \ne k_2$. -/
theorem integral_inner_eq_zero_of_ne (h : IsLocalStochasticNoise ℱ μ σ ξ) (t : ℕ)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) : ∫ ω, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ ∂μ = 0 := h.2.2.2.2 t k₁ k₂ hne
/-- Unconditional second-moment bound $\int \|\xi_{k,t}(\omega)\|^2 \, d\mu(\omega) \le \sigma^2$
on a probability space. -/
theorem integral_norm_sq_le [IsProbabilityMeasure μ] (h : IsLocalStochasticNoise ℱ μ σ ξ)
    (k : Fin K) (t : ℕ) : ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  rw [← integral_condExp (ℱ.le t)]
  calc
    ∫ ω, μ[fun ω' ↦ ‖ξ k t ω'‖ ^ 2 | ℱ t] ω ∂μ
      ≤ ∫ _ω, σ ^ 2 ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (h.condExp_norm_sq_le k t)
    _ = σ ^ 2 := by simp
/-- Cumulative client noise variance bound $\int \|\sum_{t=0}^{T-1} \xi_{k,t}(\omega)\|^2 \,
d\mu(\omega) \le T \sigma^2$ on a probability space in a complete real inner product space. -/
theorem integral_norm_sum_sq_le [IsProbabilityMeasure μ] [CompleteSpace E]
    (h : IsLocalStochasticNoise ℱ μ σ ξ) (k : Fin K) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, ξ k t ω‖ ^ 2 ∂μ ≤ (T : ℝ) * σ ^ 2 := by
  have hpyth := (h.isMartingaleDifference k).integral_norm_martingaleSum_sq_eq (h.memLp k) T
  simp only [MeasureTheory.martingaleSum_def] at hpyth
  rw [hpyth]
  calc
    ∑ t ∈ Finset.range T, ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ
      ≤ ∑ _t ∈ Finset.range T, σ ^ 2 := Finset.sum_le_sum fun t _ ↦ h.integral_norm_sq_le k t
    _ = (T : ℝ) * σ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
private lemma isMartingaleDifference_finset_sum [CompleteSpace E] {ι : Type*}
    (s : Finset ι) {d : ι → ℕ → Ω → E}
    (hd : ∀ i ∈ s, MeasureTheory.IsMartingaleDifference (d i) ℱ μ) :
    MeasureTheory.IsMartingaleDifference (fun n ω ↦ ∑ i ∈ s, d i n ω) ℱ μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.isMartingaleDifference_zero ℱ μ
  | @insert a s ha ih =>
    have hda := hd a (Finset.mem_insert_self a s)
    have hds := ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    convert hda.add hds using 1
    ext n ω
    exact Finset.sum_insert ha
/-- The client-averaged noise $\bar{\xi}_t := \frac{1}{K}\sum_{k=1}^K \xi_{k,t}$ forms a
martingale-difference sequence with respect to $(\mathcal{F}, \mu)$. -/
theorem isMartingaleDifference_avg [CompleteSpace E] (h : IsLocalStochasticNoise ℱ μ σ ξ) :
    MeasureTheory.IsMartingaleDifference (fun t ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω) ℱ μ :=
  (isMartingaleDifference_finset_sum Finset.univ fun k _ ↦ h.isMartingaleDifference k).const_smul
    (K : ℝ)⁻¹
/-- Client-averaged noise $\bar{\xi}_t$ belongs to $L^2(\mu; E)$ at every step $t$. -/
theorem memLp_avg (h : IsLocalStochasticNoise ℱ μ σ ξ) (t : ℕ) :
    MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, ξ k t ω) 2 μ := by
    simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ h.memLp k t
  exact hsum.const_smul (K : ℝ)⁻¹
private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω; exact Finset.sum_insert ha
private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real s h2), ih h2]
/-- Cross-client variance reduction at step $t$: for $K > 0$, $\int \|\frac{1}{K}\sum_{k=1}^K
\xi_{k,t}(\omega)\|^2 \, d\mu(\omega) \le \sigma^2 / K$. -/
theorem integral_norm_avg_sq_le [IsProbabilityMeasure μ] (h : IsLocalStochasticNoise ℱ μ σ ξ)
    (hK : 0 < K) (t : ℕ) : ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpt : ∀ ω : Ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω‖ ^ 2 =
      ((K : ℝ)⁻¹) ^ 2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner,
      Finset.sum_congr rfl fun k₁ _ ↦ inner_sum Finset.univ (fun k₂ ↦ ξ k₂ t ω) (ξ k₁ t ω)]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_pair : ∀ k₁ k₂ : Fin K, Integrable (fun ω ↦ ⟪ξ k₁ t ω, ξ k₂ t ω⟫) μ :=
    fun k₁ k₂ ↦ (h.isMartingaleDifference k₂).integrable_inner_left (h.memLp k₁ t) (h.memLp k₂ t)
  have hint_inner_sum : ∀ k₁ : Fin K,
      Integrable (fun ω ↦ ∑ k₂ : Fin K, ⟪ξ k₁ t ω, ξ k₂ t ω⟫) μ :=
    fun k₁ ↦ integrable_finset_sum_real Finset.univ fun k₂ _ ↦ hint_pair k₁ k₂
  rw [integral_finset_sum_real Finset.univ fun k₁ _ ↦ hint_inner_sum k₁]
  have hdiag : ∀ k₁ : Fin K,
      ∫ ω, (∑ k₂ : Fin K, ⟪ξ k₁ t ω, ξ k₂ t ω⟫) ∂μ = ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ := fun k₁ ↦ by
    rw [integral_finset_sum_real Finset.univ fun k₂ _ ↦ hint_pair k₁ k₂,
      Finset.sum_eq_single k₁]
    · simp only [real_inner_self_eq_norm_sq]
    · intro k₂ _ hne; exact h.integral_inner_eq_zero_of_ne t hne.symm
    · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
  simp_rw [hdiag]
  have hsum_le : (∑ k₁ : Fin K, ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ) ≤ (K : ℝ) * σ ^ 2 := by
    calc
      ∑ k₁ : Fin K, ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ
        ≤ ∑ _k₁ : Fin K, σ ^ 2 := Finset.sum_le_sum fun k₁ _ ↦ h.integral_norm_sq_le k₁ t
      _ = (K : ℝ) * σ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ((K : ℝ)⁻¹) ^ 2 * ∑ k₁ : Fin K, ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ
      ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / (K : ℝ) := by rw [sq, mul_assoc, inv_mul_cancel_left₀ hKpos.ne', div_eq_inv_mul]
/-- Cumulative client-averaged noise variance bound across $T$ local steps: for $K > 0$, $\int
\|\sum_{t=0}^{T-1} \frac{1}{K}\sum_{k=1}^K \xi_{k,t}(\omega)\|^2 \, d\mu(\omega) \le \frac{T
\sigma^2}{K}$. -/
theorem integral_norm_avg_sum_sq_le [IsProbabilityMeasure μ] [CompleteSpace E]
    (h : IsLocalStochasticNoise ℱ μ σ ξ) (hK : 0 < K) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω‖ ^ 2 ∂μ ≤
    (T : ℝ) * σ ^ 2 / (K : ℝ) := by
  have hpyth := h.isMartingaleDifference_avg.integral_norm_martingaleSum_sq_eq h.memLp_avg T
  simp only [MeasureTheory.martingaleSum_def] at hpyth
  rw [hpyth]
  calc
    ∑ t ∈ Finset.range T, ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω‖ ^ 2 ∂μ
      ≤ ∑ _t ∈ Finset.range T, (σ ^ 2 / (K : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ h.integral_norm_avg_sq_le hK t
    _ = (T : ℝ) * σ ^ 2 / (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end IsLocalStochasticNoise
/-- The $(\beta^2, \nu^2)$ gradient dissimilarity condition on a family of client gradient fields
`gradF : Fin K → E → E`: $\beta^2 \ge 1$, $\nu^2 \ge 0$, and for all $x \in E$,
$\frac{1}{K}\sum_{k=1}^K \|\nabla f_k(x)\|^2 \le \beta^2 \|\nabla f(x)\|^2 + \nu^2$. -/
def IsGradientDissimilar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (gradF : Fin K → E → E) (β ν : ℝ) : Prop :=
  1 ≤ β ^ 2 ∧ 0 ≤ ν ^ 2 ∧
    ∀ x : E, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k x‖ ^ 2 ≤
      β ^ 2 * ‖globalGrad gradF x‖ ^ 2 + ν ^ 2
/-- Defining equation for `IsGradientDissimilar`. -/
theorem isGradientDissimilar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (gradF : Fin K → E → E) (β ν : ℝ) : IsGradientDissimilar gradF β ν = (1 ≤ β ^ 2 ∧ 0 ≤ ν ^ 2 ∧
    ∀ x : E, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k x‖ ^ 2 ≤
    β ^ 2 * ‖globalGrad gradF x‖ ^ 2 + ν ^ 2) := by rfl
/-- Characterization of `IsGradientDissimilar`. -/
@[simp, grind =]
theorem isGradientDissimilar_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {gradF : Fin K → E → E} {β ν : ℝ} : IsGradientDissimilar gradF β ν ↔ 1 ≤ β ^ 2 ∧ 0 ≤ ν ^ 2 ∧
    ∀ x : E, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k x‖ ^ 2 ≤
    β ^ 2 * ‖globalGrad gradF x‖ ^ 2 + ν ^ 2 := Iff.rfl
/-- In the homogeneous (IID) setting where all $K > 0$ clients share the same gradient field $g$,
`IsGradientDissimilar` holds with $\beta = 1$ and $\nu = 0$. -/
theorem isGradientDissimilar_homogeneous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (hK : 0 < K) (g : E → E) : IsGradientDissimilar (fun _ : Fin K ↦ g) 1 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hglob : globalGrad (fun _ : Fin K ↦ g) x = g x := by
    rw [globalGrad_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hKpos.ne', one_smul]
  have hsum : (K : ℝ)⁻¹ * ∑ _k : Fin K, ‖g x‖ ^ 2 = ‖g x‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hKpos.ne']
  rw [hglob, hsum]
  linarith

end Assumptions

/-! ### Section 3: Motivating Local Displacement Error and Gradient-Mismatch Probe -/

section DisplacementAndMismatch
/-- Expected local displacement error $\varepsilon_r^{\mathrm{loc}}(0) := \frac{1}{K}\sum_{k=1}^K
\mathbb{E}\|(\nabla f_k(w_r - \delta_r) + \xi_{1,k}) - (\nabla f_k(w_r) + \xi_{2,k})\|^2$ measuring
the one-step staleness between evaluating stochastic gradients at $w_r - \delta_r$ versus $w_r$. -/
noncomputable def localDisplacementError {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {K : ℕ} (μ : Measure Ω) (gradF : Fin K → E → E) (ξ₁ ξ₂ : Fin K → Ω → E) (w_r δ_r : E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ
/-- Defining equation for `localDisplacementError`. -/
theorem localDisplacementError_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {K : ℕ} (μ : Measure Ω) (gradF : Fin K → E → E) (ξ₁ ξ₂ : Fin K → Ω → E) (w_r δ_r : E) :
    localDisplacementError μ gradF ξ₁ ξ₂ w_r δ_r = (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ := by rfl
/-- Pointwise evaluation of `localDisplacementError`. -/
@[simp, grind =]
theorem localDisplacementError_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {K : ℕ} (μ : Measure Ω) (gradF : Fin K → E → E) (ξ₁ ξ₂ : Fin K → Ω → E) (w_r δ_r : E) :
    localDisplacementError μ gradF ξ₁ ξ₂ w_r δ_r = (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ := by rfl
/-- Under $L$-smoothness of each $f_k$ and zero-mean $L^2(\mu; E)$ stochastic noises $\xi_{1,k}$,
$\xi_{2,k}$ with second moments at most $\sigma^2$, the local displacement error satisfies
$\varepsilon_r^{\mathrm{loc}}(0) \le L^2 \|\delta_r\|^2 + 4\sigma^2$. -/
theorem localDisplacementError_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ₁ ξ₂ : Fin K → Ω → E}
    (hK : 0 < K) (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ₁_L2 : ∀ k : Fin K, MemLp (ξ₁ k) 2 μ) (hξ₂_L2 : ∀ k : Fin K, MemLp (ξ₂ k) 2 μ)
    (hξ₁_mean : ∀ k : Fin K, ∀ v : E, ∫ ω, ⟪v, ξ₁ k ω⟫ ∂μ = 0)
    (hξ₂_mean : ∀ k : Fin K, ∀ v : E, ∫ ω, ⟪v, ξ₂ k ω⟫ ∂μ = 0)
    (hξ₁_var : ∀ k : Fin K, ∫ ω, ‖ξ₁ k ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hξ₂_var : ∀ k : Fin K, ∫ ω, ‖ξ₂ k ω‖ ^ 2 ∂μ ≤ σ ^ 2) (w_r δ_r : E) :
    localDisplacementError μ gradF ξ₁ ξ₂ w_r δ_r ≤ L ^ 2 * ‖δ_r‖ ^ 2 + 4 * σ ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hclient : ∀ k : Fin K,
      ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ ≤
        L ^ 2 * ‖δ_r‖ ^ 2 + 4 * σ ^ 2 := fun k ↦ by
    set Δ : E := gradF k (w_r - δ_r) - gradF k w_r
    have hΔ : ‖Δ‖ ^ 2 ≤ L ^ 2 * ‖δ_r‖ ^ 2 := by
      have hlip := (hf k).lipschitz (w_r - δ_r) w_r
      rw [sub_sub_cancel_left, norm_neg] at hlip
      have hL0 : 0 ≤ L * ‖δ_r‖ := mul_nonneg (hf k).nonneg (norm_nonneg δ_r)
      nlinarith [norm_nonneg Δ]
    let f₀ : Ω → ℝ := fun _ ↦ ‖Δ‖ ^ 2
    let f₁ : Ω → ℝ := fun ω ↦ 2 * ⟪Δ, ξ₁ k ω⟫
    let f₂ : Ω → ℝ := fun ω ↦ 2 * ⟪Δ, ξ₂ k ω⟫
    let g₁ : Ω → ℝ := fun ω ↦ 2 * ‖ξ₁ k ω‖ ^ 2
    let g₂ : Ω → ℝ := fun ω ↦ 2 * ‖ξ₂ k ω‖ ^ 2
    have hpt : ∀ ω : Ω,
        ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ≤
          (((f₀ + f₁) - f₂) + (g₁ + g₂)) ω := fun ω ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, f₀, f₁, f₂, g₁, g₂]
      have hrew : (gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω) =
          Δ + (ξ₁ k ω - ξ₂ k ω) := by dsimp only [Δ]; abel
      rw [hrew, norm_add_sq_real, inner_sub_right]
      have htri : ‖ξ₁ k ω - ξ₂ k ω‖ ≤ ‖ξ₁ k ω‖ + ‖ξ₂ k ω‖ := norm_sub_le (ξ₁ k ω) (ξ₂ k ω)
      have hsq : ‖ξ₁ k ω - ξ₂ k ω‖ ^ 2 ≤ 2 * ‖ξ₁ k ω‖ ^ 2 + 2 * ‖ξ₂ k ω‖ ^ 2 := by
        nlinarith [norm_nonneg (ξ₁ k ω - ξ₂ k ω), sq_nonneg (‖ξ₁ k ω‖ - ‖ξ₂ k ω‖)]
      linarith
    have hint_lhs :
        Integrable (fun ω ↦ ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2) μ := by
      have hL2 : MemLp (fun ω ↦ (gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)) 2 μ :=
        ((memLp_const (gradF k (w_r - δ_r))).add (hξ₁_L2 k)).sub
          ((memLp_const (gradF k w_r)).add (hξ₂_L2 k))
      exact hL2.integrable_norm_pow (by norm_num)
    have hint_in1 : Integrable (fun ω ↦ ⟪Δ, ξ₁ k ω⟫) μ :=
      (innerSL ℝ Δ).integrable_comp ((hξ₁_L2 k).integrable one_le_two)
    have hint_in2 : Integrable (fun ω ↦ ⟪Δ, ξ₂ k ω⟫) μ :=
      (innerSL ℝ Δ).integrable_comp ((hξ₂_L2 k).integrable one_le_two)
    have hint_n1 := (hξ₁_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hint_n2 := (hξ₂_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hint_a : Integrable (f₀ + f₁) μ := (integrable_const (‖Δ‖ ^ 2)).add (hint_in1.const_mul 2)
    have hint_b : Integrable ((f₀ + f₁) - f₂) μ := hint_a.sub (hint_in2.const_mul 2)
    have hint_c : Integrable (g₁ + g₂) μ := (hint_n1.const_mul 2).add (hint_n2.const_mul 2)
    calc
      ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ
        ≤ ∫ ω, (((f₀ + f₁) - f₂) + (g₁ + g₂)) ω ∂μ :=
          integral_mono hint_lhs (hint_b.add hint_c) hpt
      _ = ((∫ ω, f₀ ω ∂μ + ∫ ω, f₁ ω ∂μ) - ∫ ω, f₂ ω ∂μ) +
            (∫ ω, g₁ ω ∂μ + ∫ ω, g₂ ω ∂μ) := by
          rw [show (∫ ω, (((f₀ + f₁) - f₂) + (g₁ + g₂)) ω ∂μ) =
                ∫ ω, ((f₀ + f₁) - f₂) ω + (g₁ + g₂) ω ∂μ from rfl,
            integral_add hint_b hint_c,
            show (∫ ω, ((f₀ + f₁) - f₂) ω ∂μ) = ∫ ω, (f₀ + f₁) ω - f₂ ω ∂μ from rfl,
            integral_sub hint_a (hint_in2.const_mul 2),
            show (∫ ω, (f₀ + f₁) ω ∂μ) = ∫ ω, f₀ ω + f₁ ω ∂μ from rfl,
            integral_add (integrable_const _) (hint_in1.const_mul 2),
            show (∫ ω, (g₁ + g₂) ω ∂μ) = ∫ ω, g₁ ω + g₂ ω ∂μ from rfl,
            integral_add (hint_n1.const_mul 2) (hint_n2.const_mul 2)]
      _ ≤ L ^ 2 * ‖δ_r‖ ^ 2 + 4 * σ ^ 2 := by
          dsimp only [f₀, f₁, f₂, g₁, g₂]
          rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul, hξ₁_mean k Δ, hξ₂_mean k Δ]
          linarith [hξ₁_var k, hξ₂_var k]
  rw [localDisplacementError_apply]
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, ‖(gradF k (w_r - δ_r) + ξ₁ k ω) - (gradF k w_r + ξ₂ k ω)‖ ^ 2 ∂μ
      ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (L ^ 2 * ‖δ_r‖ ^ 2 + 4 * σ ^ 2) := by
        gcongr with k; exact hclient k
    _ = L ^ 2 * ‖δ_r‖ ^ 2 + 4 * σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hKpos.ne']
/-- Step-ahead preview evaluation point $w_r^{(\alpha, k)} := w_r - \alpha e_r^{(k)}$. -/
def previewPoint {E : Type*} [AddCommGroup E] [Module ℝ E] (w_r e_k : E) (α : ℝ) : E :=
  w_r - α • e_k
/-- Defining equation for `previewPoint`. -/
theorem previewPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E] (w_r e_k : E) (α : ℝ) :
    previewPoint w_r e_k α = w_r - α • e_k := by rfl
/-- At $\alpha = 0$, the preview point coincides with the unshifted global model $w_r$. -/
@[simp, grind =] theorem previewPoint_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (w_r e_k : E) :
    previewPoint w_r e_k 0 = w_r := by simp [previewPoint]
/-- At $\alpha = 1$, the preview point shifts by the full residual $w_r - e_k$. -/
@[simp, grind =] theorem previewPoint_one {E : Type*} [AddCommGroup E] [Module ℝ E] (w_r e_k : E) :
    previewPoint w_r e_k 1 = w_r - e_k := by simp [previewPoint]
/-- Squared gradient mismatch $\hat{\varepsilon}_r^{(k)}(\alpha) := \|\nabla \mathcal{L}_S(w_r) -
\nabla \mathcal{L}_S(w_r - \alpha e_r^{(k)})\|^2$ for client $k$ at step-ahead coefficient
$\alpha$. -/
def clientGradMismatchSq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (gradL : E → E) (w_r e_k : E) (α : ℝ) : ℝ := ‖gradL w_r - gradL (previewPoint w_r e_k α)‖ ^ 2
/-- Defining equation for `clientGradMismatchSq`. -/
theorem clientGradMismatchSq_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (gradL : E → E) (w_r e_k : E) (α : ℝ) : clientGradMismatchSq gradL w_r e_k α =
    ‖gradL w_r - gradL (previewPoint w_r e_k α)‖ ^ 2 := by rfl
/-- At $\alpha = 0$, the single-client gradient mismatch probe vanishes. -/
@[simp, grind =] theorem clientGradMismatchSq_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (gradL : E → E) (w_r e_k : E) :
    clientGradMismatchSq gradL w_r e_k 0 = 0 := by simp [clientGradMismatchSq]
/-- Client-averaged gradient mismatch probe $\hat{\varepsilon}_r(\alpha)$. -/
noncomputable def avgGradMismatchSq {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (gradL : E → E) (w_r : E) (e_r : Fin K → E) (α : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, clientGradMismatchSq gradL w_r (e_r k) α
/-- Defining equation for `avgGradMismatchSq`. -/
theorem avgGradMismatchSq_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (gradL : E → E) (w_r : E) (e_r : Fin K → E) (α : ℝ) : avgGradMismatchSq gradL w_r e_r α =
    (K : ℝ)⁻¹ * ∑ k : Fin K, clientGradMismatchSq gradL w_r (e_r k) α := by rfl
/-- At $\alpha = 0$, the client-averaged gradient mismatch probe vanishes. -/
@[simp, grind =]
theorem avgGradMismatchSq_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (gradL : E → E) (w_r : E) (e_r : Fin K → E) :
    avgGradMismatchSq gradL w_r e_r 0 = 0 := by simp [avgGradMismatchSq]
/-- Under $L$-smoothness of the held-out batch loss $\mathcal{L}_S$, the client gradient mismatch
grows at most quadratically with $\alpha$: $\hat{\varepsilon}_r^{(k)}(\alpha) \le L^2 \alpha^2
\|e_r^{(k)}\|^2$. -/
theorem clientGradMismatchSq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {fL : E → ℝ} {gradL : E → E}
    (hL : TauCeti.HasLipschitzGrad L fL gradL) (w_r e_k : E) (α : ℝ) :
    clientGradMismatchSq gradL w_r e_k α ≤ L ^ 2 * α ^ 2 * ‖e_k‖ ^ 2 := by
  rw [clientGradMismatchSq_def]
  have hlip := hL.lipschitz w_r (previewPoint w_r e_k α)
  have hdiff : w_r - previewPoint w_r e_k α = α • e_k := by simp [previewPoint]
  rw [hdiff, norm_smul, Real.norm_eq_abs] at hlip
  have hnonneg : 0 ≤ L * (|α| * ‖e_k‖) :=
    mul_nonneg hL.nonneg (mul_nonneg (abs_nonneg α) (norm_nonneg e_k))
  calc
    ‖gradL w_r - gradL (previewPoint w_r e_k α)‖ ^ 2
      ≤ (L * (|α| * ‖e_k‖)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg]; exact hlip)
    _ = L ^ 2 * α ^ 2 * ‖e_k‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs, mul_assoc]
/-- Under $L$-smoothness of $\mathcal{L}_S$, the client-averaged gradient mismatch satisfies
$\hat{\varepsilon}_r(\alpha) \le L^2 \alpha^2 \left(\frac{1}{K}\sum_{k=1}^K
\|e_r^{(k)}\|^2\right)$. -/
theorem avgGradMismatchSq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {L : ℝ} {fL : E → ℝ} {gradL : E → E}
    (hL : TauCeti.HasLipschitzGrad L fL gradL) (w_r : E) (e_r : Fin K → E) (α : ℝ) :
    avgGradMismatchSq gradL w_r e_r α ≤
    L ^ 2 * α ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) := by
  rw [avgGradMismatchSq_def]
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, clientGradMismatchSq gradL w_r (e_r k) α
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (L ^ 2 * α ^ 2 * ‖e_r k‖ ^ 2) := by
        gcongr with k; exact clientGradMismatchSq_le hL w_r (e_r k) α
    _ = L ^ 2 * α ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (K : ℝ)⁻¹, mul_assoc]

end DisplacementAndMismatch

/-! ### Section 4: SA-PEF Algorithm Dynamics and Virtual-Iterate Identity -/

section Algorithm1
/-- Client average $\frac{1}{K}\sum_{k=1}^K v_k$ of $v : \mathrm{Fin}\,K \to E$. -/
noncomputable def avgVec {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (v : Fin K → E) : E := (K : ℝ)⁻¹ • ∑ k : Fin K, v k
/-- Defining equation for `avgVec`. -/
theorem avgVec_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ} (v : Fin K → E) :
    avgVec v = (K : ℝ)⁻¹ • ∑ k : Fin K, v k := by rfl
/-- Jensen / Cauchy–Schwarz inequality for client averages in any real seminormed space:
$\|\frac{1}{K}\sum_{k=1}^K v_k\|^2 \le \frac{1}{K}\sum_{k=1}^K \|v_k\|^2$. -/
theorem norm_avgVec_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (v : Fin K → E) : ‖avgVec v‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖v k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [avgVec]
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [avgVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
    have htri : ‖∑ k : Fin K, v k‖ ≤ ∑ k : Fin K, ‖v k‖ := norm_sum_le Finset.univ v
    have htri_sq : ‖∑ k : Fin K, v k‖ ^ 2 ≤ (∑ k : Fin K, ‖v k‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k))]
        exact htri)
    have hcs : (∑ k : Fin K, (1 : ℝ) * ‖v k‖) ^ 2 ≤
        (∑ _k : Fin K, (1 : ℝ) ^ 2) * ∑ k : Fin K, ‖v k‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖v k‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc
      ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K, v k‖ ^ 2
        ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K, ‖v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htri_sq.trans hcs) (sq_nonneg _)
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖v k‖ ^ 2 := by
          rw [sq, mul_assoc, inv_mul_cancel_left₀ hKpos.ne']
/-- Client-averaged residual $\bar{e}_r(\omega) := \frac{1}{K}\sum_{k=1}^K e_r^{(k)}(\omega)$. -/
noncomputable def avgResidual {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (e : Fin K → Ω → E) (ω : Ω) : E := (K : ℝ)⁻¹ • ∑ k : Fin K, e k ω
/-- Defining equation for `avgResidual`. -/
@[simp, grind =] theorem avgResidual_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (e : Fin K → Ω → E) (ω : Ω) : avgResidual e ω = (K : ℝ)⁻¹ • ∑ k : Fin K, e k ω := by rfl
/-- Average residual energy $\bar{E}_r(\omega) := \frac{1}{K}\sum_{k=1}^K \|e_r^{(k)}(\omega)\|^2$.
-/
noncomputable def avgResidualEnergy {Ω E : Type*} [SeminormedAddCommGroup E] {K : ℕ}
    (e : Fin K → Ω → E) (ω : Ω) : ℝ := (K : ℝ)⁻¹ * ∑ k : Fin K, ‖e k ω‖ ^ 2
/-- Defining equation for `avgResidualEnergy`. -/
@[simp, grind =] theorem avgResidualEnergy_def {Ω E : Type*} [SeminormedAddCommGroup E] {K : ℕ}
    (e : Fin K → Ω → E) (ω : Ω) :
    avgResidualEnergy e ω = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖e k ω‖ ^ 2 := by rfl
/-- The average residual energy $\bar{E}_r(\omega)$ is always nonnegative. -/
theorem avgResidualEnergy_nonneg {Ω E : Type*} [SeminormedAddCommGroup E] {K : ℕ}
    (e : Fin K → Ω → E) (ω : Ω) : 0 ≤ avgResidualEnergy e ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖e k ω‖)
/-- Jensen bound $\|\bar{e}_r(\omega)\|^2 \le \bar{E}_r(\omega)$ for average residual energy. -/
theorem norm_avgResidual_sq_le_avgResidualEnergy {Ω E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} (e : Fin K → Ω → E) (ω : Ω) :
    ‖avgResidual e ω‖ ^ 2 ≤ avgResidualEnergy e ω := norm_avgVec_sq_le fun k ↦ e k ω
variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
/-- Local SGD trajectory $w_{r+1/2, t}^{(k)}(\omega)$ of client $k$ within a communication round,
starting from the step-ahead preview point $w_{r+1/2, 0}^{(k)} = w_r - \alpha_r e_r^{(k)}$ and
performing $t$ local stochastic gradient steps with inner-loop stepsize $\eta_r$. -/
def localIter (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (k : Fin K) : ℕ → Ω → E
  | 0, ω => w ω - α_r • e k ω
  | t + 1, ω =>
      let wt := localIter gradF ξ w e α_r η_r k t ω
      wt - η_r • (gradF k wt + ξ k t ω)
/-- At local step $t = 0$, `localIter` evaluates to the step-ahead preview start $w(\omega) -
\alpha_r e_k(\omega)$. -/
@[simp, grind =] theorem localIter_zero (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (k : Fin K) (ω : Ω) :
    localIter gradF ξ w e α_r η_r k 0 ω = w ω - α_r • e k ω := by rfl
/-- One-step local SGD recursion for `localIter`. -/
@[simp, grind =] theorem localIter_succ (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (k : Fin K) (t : ℕ) (ω : Ω) :
    localIter gradF ξ w e α_r η_r k (t + 1) ω = localIter gradF ξ w e α_r η_r k t ω -
    η_r • (gradF k (localIter gradF ξ w e α_r η_r k t ω) + ξ k t ω) := by rfl
/-- Accumulated local update $g_r^{(k)} := w_{r+1/2, 0}^{(k)} - w_{r+1/2, T}^{(k)}$ after $T$ local
SGD steps on client $k$. -/
def localAccUpdate (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) : E :=
  localIter gradF ξ w e α_r η_r k 0 ω - localIter gradF ξ w e α_r η_r k T ω
/-- Defining equation for `localAccUpdate`. -/
theorem localAccUpdate_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) :
    localAccUpdate gradF ξ w e α_r η_r T k ω =
    localIter gradF ξ w e α_r η_r k 0 ω - localIter gradF ξ w e α_r η_r k T ω := by rfl
/-- With $T = 0$ local steps, the accumulated local update vanishes. -/
@[simp, grind =] theorem localAccUpdate_zero (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (k : Fin K) (ω : Ω) :
    localAccUpdate gradF ξ w e α_r η_r 0 k ω = 0 := sub_self _
/-- Telescoping representation of the accumulated local update: $g_r^{(k)} = \eta_r
\sum_{t=0}^{T-1} (\nabla f_k(w_{r+1/2, t}^{(k)}) + \xi_{r, t}^{(k)})$. -/
theorem localAccUpdate_eq_sum (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) :
    localAccUpdate gradF ξ w e α_r η_r T k ω = η_r • ∑ t ∈ Finset.range T,
    (gradF k (localIter gradF ξ w e α_r η_r k t ω) + ξ k t ω) := by
  induction T with
  | zero => simp [localAccUpdate_def]
  | succ t ih =>
    have hstep :
        localAccUpdate gradF ξ w e α_r η_r (t + 1) k ω =
          localAccUpdate gradF ξ w e α_r η_r t k ω +
            η_r • (gradF k (localIter gradF ξ w e α_r η_r k t ω) + ξ k t ω) := by
      simp only [localAccUpdate_def, localIter_succ]; abel
    rw [hstep, ih, Finset.sum_range_succ, ← smul_add]
/-- Pre-compression partial error-feedback update $u_{r+1}^{(k)} := (1 - \alpha_r) e_r^{(k)} +
g_r^{(k)}$. -/
def preCompUpdate (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) : E :=
  (1 - α_r) • e k ω + localAccUpdate gradF ξ w e α_r η_r T k ω
/-- Defining equation for `preCompUpdate`. -/
@[simp, grind =] theorem preCompUpdate_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) :
    preCompUpdate gradF ξ w e α_r η_r T k ω =
    (1 - α_r) • e k ω + localAccUpdate gradF ξ w e α_r η_r T k ω := by rfl
/-- Updated local compression residual $e_{r+1}^{(k)} := u_{r+1}^{(k)} -
\mathcal{C}_k(u_{r+1}^{(k)})$. -/
def nextResidual (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ)
    (C : Fin K → Ω → E → E) (k : Fin K) (ω : Ω) : E :=
  preCompUpdate gradF ξ w e α_r η_r T k ω -
    C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)
/-- Defining equation for `nextResidual`. -/
@[simp, grind =] theorem nextResidual_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ)
    (C : Fin K → Ω → E → E) (k : Fin K) (ω : Ω) : nextResidual gradF ξ w e α_r η_r T C k ω =
    preCompUpdate gradF ξ w e α_r η_r T k ω -
    C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω) := by rfl
/-- Server-aggregated compressed update $u_{r+1} := \frac{1}{K}\sum_{k=1}^K
\mathcal{C}_k(u_{r+1}^{(k)})$. -/
noncomputable def serverAggUpdate (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (ω : Ω) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)
/-- Defining equation for `serverAggUpdate`. -/
@[simp, grind =] theorem serverAggUpdate_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (ω : Ω) :
    serverAggUpdate gradF ξ w e α_r η_r T C ω =
    (K : ℝ)⁻¹ • ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω) := by rfl
/-- Next global model $w_{r+1} := w_r - \eta u_{r+1}$ with outer stepsize $\eta$. -/
noncomputable def nextGlobalModel (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ)
    (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) : E :=
  w ω - η • serverAggUpdate gradF ξ w e α_r η_r T C ω
/-- Defining equation for `nextGlobalModel`. -/
@[simp, grind =] theorem nextGlobalModel_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) :
    nextGlobalModel gradF ξ w e α_r η_r T C η ω =
    w ω - η • serverAggUpdate gradF ξ w e α_r η_r T C ω := by rfl
/-- Client-averaged accumulated local update $\bar{g}_r(\omega) := \frac{1}{K}\sum_{k=1}^K
g_r^{(k)}(\omega)$. -/
noncomputable def avgLocalUpdate (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω
/-- Defining equation for `avgLocalUpdate`. -/
@[simp, grind =] theorem avgLocalUpdate_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    avgLocalUpdate gradF ξ w e α_r η_r T ω =
    (K : ℝ)⁻¹ • ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω := by rfl
/-- Client-averaged pre-compression update $\bar{u}_{r+1}(\omega) := \frac{1}{K}\sum_{k=1}^K
u_{r+1}^{(k)}(\omega)$. -/
noncomputable def avgPreComp (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, preCompUpdate gradF ξ w e α_r η_r T k ω
/-- Defining equation for `avgPreComp`. -/
@[simp, grind =] theorem avgPreComp_def (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    avgPreComp gradF ξ w e α_r η_r T ω =
    (K : ℝ)⁻¹ • ∑ k : Fin K, preCompUpdate gradF ξ w e α_r η_r T k ω := by rfl
/-- Virtual iterate $x_r(\omega) := w_r(\omega) - \eta \bar{e}_r(\omega)$. -/
noncomputable def virtualIterate (w : Ω → E) (e : Fin K → Ω → E) (η : ℝ) (ω : Ω) : E :=
  w ω - η • avgResidual e ω
/-- Defining equation for `virtualIterate`. -/
@[simp, grind =] theorem virtualIterate_def (w : Ω → E) (e : Fin K → Ω → E) (η : ℝ) (ω : Ω) :
    virtualIterate w e η ω = w ω - η • avgResidual e ω := by rfl
/-- Decomposition $\bar{u}_{r+1} = (1 - \alpha_r)\bar{e}_r + \bar{g}_r$. -/
theorem avgPreComp_eq (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    avgPreComp gradF ξ w e α_r η_r T ω =
    (1 - α_r) • avgResidual e ω + avgLocalUpdate gradF ξ w e α_r η_r T ω := by
  simp only [avgPreComp_def, preCompUpdate_def, avgResidual_def, avgLocalUpdate_def,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm (K : ℝ)⁻¹ (1 - α_r)]
/-- Decomposition $\bar{e}_{r+1} = \bar{u}_{r+1} - u_{r+1}$. -/
theorem avgResidual_nextResidual_eq (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (ω : Ω) :
    avgResidual (nextResidual gradF ξ w e α_r η_r T C) ω =
    avgPreComp gradF ξ w e α_r η_r T ω - serverAggUpdate gradF ξ w e α_r η_r T C ω := by
  simp only [avgResidual_def, nextResidual_def, avgPreComp_def, serverAggUpdate_def,
    Finset.sum_sub_distrib, smul_sub]
/-- **Fundamental SA-PEF virtual-iterate update identity:** $x_{r+1} = x_r + \eta (\alpha_r
\bar{e}_r - \bar{g}_r)$. -/
theorem virtualIterate_nextGlobalModel_eq (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) :
    virtualIterate (nextGlobalModel gradF ξ w e α_r η_r T C η)
    (nextResidual gradF ξ w e α_r η_r T C) η ω = virtualIterate w e η ω +
    η • (α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω) := by
  rw [virtualIterate_def, nextGlobalModel_def, avgResidual_nextResidual_eq, avgPreComp_eq,
    virtualIterate_def, sub_smul, one_smul, smul_sub, smul_add, smul_sub, smul_sub]
  abel
/-- **One-round virtual-iterate difference identity:** $x_{r+1} - x_r = \eta (\alpha_r \bar{e}_r -
\bar{g}_r)$. -/
theorem virtualIterate_nextGlobalModel_sub_eq (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) :
    virtualIterate (nextGlobalModel gradF ξ w e α_r η_r T C η)
    (nextResidual gradF ξ w e α_r η_r T C) η ω - virtualIterate w e η ω =
    η • (α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω) := by
  rw [virtualIterate_nextGlobalModel_eq, add_sub_cancel_left]
/-- At $\alpha_r = 0$ (Fed-EF), local SGD starts at the unshifted global model $w_r$. -/
theorem localIter_zero_alpha_zero (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (k : Fin K) (ω : Ω) :
    localIter gradF ξ w e 0 η_r k 0 ω = w ω := by simp [localIter_zero]
/-- At $\alpha_r = 0$ (Fed-EF), the pre-compression update is $e_r^{(k)} + g_r^{(k)}$. -/
theorem preCompUpdate_alpha_zero (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) :
    preCompUpdate gradF ξ w e 0 η_r T k ω =
    e k ω + localAccUpdate gradF ξ w e 0 η_r T k ω := by simp [preCompUpdate_def]
/-- At $\alpha_r = 0$ (Fed-EF), the virtual iterate advances by $-\eta\bar{g}_r$. -/
theorem virtualIterate_nextGlobalModel_sub_alpha_zero
    (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) :
    virtualIterate (nextGlobalModel gradF ξ w e 0 η_r T C η)
    (nextResidual gradF ξ w e 0 η_r T C) η ω - virtualIterate w e η ω =
    -(η • avgLocalUpdate gradF ξ w e 0 η_r T ω) := by
  rw [virtualIterate_nextGlobalModel_sub_eq, zero_smul, zero_sub, smul_neg]
/-- At $\alpha_r = 1$ (SAEF), local SGD starts at $w_r - e_r^{(k)}$. -/
theorem localIter_zero_alpha_one (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (k : Fin K) (ω : Ω) :
    localIter gradF ξ w e 1 η_r k 0 ω = w ω - e k ω := by simp [localIter_zero]
/-- At $\alpha_r = 1$ (SAEF), the pre-compression update is $u_{r+1}^{(k)} = g_r^{(k)}$. -/
theorem preCompUpdate_alpha_one (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (T : ℕ) (k : Fin K) (ω : Ω) :
    preCompUpdate gradF ξ w e 1 η_r T k ω =
    localAccUpdate gradF ξ w e 1 η_r T k ω := by simp [preCompUpdate_def]
/-- At $\alpha_r = 1$ (SAEF), the virtual iterate increment is $\eta(\bar{e}_r - \bar{g}_r)$. -/
theorem virtualIterate_nextGlobalModel_sub_alpha_one
    (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (η_r : ℝ) (T : ℕ) (C : Fin K → Ω → E → E) (η : ℝ) (ω : Ω) :
    virtualIterate (nextGlobalModel gradF ξ w e 1 η_r T C η)
    (nextResidual gradF ξ w e 1 η_r T C) η ω - virtualIterate w e η ω =
    η • (avgResidual e ω - avgLocalUpdate gradF ξ w e 1 η_r T ω) := by
  rw [virtualIterate_nextGlobalModel_sub_eq, one_smul]
/-- Multi-round SA-PEF rollout state $(w_r, e_r)$ initialized at $w_0(\omega) = w_0$ and
$e_0^{(k)}(\omega) = 0$. -/
noncomputable def sapefState (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) :
    ℕ → (Ω → E) × (Fin K → Ω → E)
  | 0 => (fun _ ↦ w₀, fun _ _ ↦ 0)
  | r + 1 =>
      let st := sapefState gradF ξ C α ηLoc η T w₀ r
      (nextGlobalModel gradF (ξ r) st.1 st.2 (α r) (ηLoc r) T (C r) η,
       nextResidual gradF (ξ r) st.1 st.2 (α r) (ηLoc r) T (C r))
/-- Global model $w_r(\omega)$ at communication round $r$ of the SA-PEF rollout. -/
noncomputable def sapefModel (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E)
    (r : ℕ) : Ω → E := (sapefState gradF ξ C α ηLoc η T w₀ r).1
/-- Client residual family $e_r^{(k)}(\omega)$ at communication round $r$ of the SA-PEF rollout. -/
noncomputable def sapefResidual (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E)
    (r : ℕ) : Fin K → Ω → E := (sapefState gradF ξ C α ηLoc η T w₀ r).2
/-- Virtual iterate $x_r(\omega) = w_r(\omega) - \eta \bar{e}_r(\omega)$ at round $r$. -/
noncomputable def sapefVirtualIterate (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) : E :=
  virtualIterate (sapefModel gradF ξ C α ηLoc η T w₀ r)
    (sapefResidual gradF ξ C α ηLoc η T w₀ r) η ω
/-- Defining equation for `sapefVirtualIterate`. -/
theorem sapefVirtualIterate_def (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (r : ℕ) :
    sapefVirtualIterate gradF ξ C α ηLoc η T w₀ r =
    virtualIterate (sapefModel gradF ξ C α ηLoc η T w₀ r)
      (sapefResidual gradF ξ C α ηLoc η T w₀ r) η := by rfl
/-- At round $r = 0$, the SA-PEF global model is the deterministic initialization $w_0$. -/
@[simp, grind =] theorem sapefModel_zero (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (ω : Ω) :
    sapefModel gradF ξ C α ηLoc η T w₀ 0 ω = w₀ := by rfl
/-- At round $r = 0$, all client residuals are initialized to $0$. -/
@[simp, grind =] theorem sapefResidual_zero (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (k : Fin K) (ω : Ω) :
    sapefResidual gradF ξ C α ηLoc η T w₀ 0 k ω = 0 := by rfl
/-- One-round recursion for `sapefModel`. -/
@[simp, grind =] theorem sapefModel_succ (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (r : ℕ) :
    sapefModel gradF ξ C α ηLoc η T w₀ (r + 1) =
    nextGlobalModel gradF (ξ r) (sapefModel gradF ξ C α ηLoc η T w₀ r)
    (sapefResidual gradF ξ C α ηLoc η T w₀ r) (α r) (ηLoc r) T (C r) η := by rfl
/-- One-round recursion for `sapefResidual`. -/
@[simp, grind =] theorem sapefResidual_succ (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (r : ℕ) :
    sapefResidual gradF ξ C α ηLoc η T w₀ (r + 1) =
    nextResidual gradF (ξ r) (sapefModel gradF ξ C α ηLoc η T w₀ r)
    (sapefResidual gradF ξ C α ηLoc η T w₀ r) (α r) (ηLoc r) T (C r) := by rfl
/-- Initial virtual iterate identity $x_0(\omega) = w_0$. -/
@[simp, grind =]
theorem sapefVirtualIterate_zero (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (ω : Ω) :
    sapefVirtualIterate gradF ξ C α ηLoc η T w₀ 0 ω = w₀ := by
  simp [sapefVirtualIterate, virtualIterate, avgResidual]
/-- One-round difference identity for `sapefVirtualIterate`. -/
theorem sapefVirtualIterate_succ_sub_eq (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) :
    sapefVirtualIterate gradF ξ C α ηLoc η T w₀ (r + 1) ω -
    sapefVirtualIterate gradF ξ C α ηLoc η T w₀ r ω =
    η • (α r • avgResidual (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω -
    avgLocalUpdate gradF (ξ r) (sapefModel gradF ξ C α ηLoc η T w₀ r)
    (sapefResidual gradF ξ C α ηLoc η T w₀ r) (α r) (ηLoc r) T ω) :=
  virtualIterate_nextGlobalModel_sub_eq gradF (ξ r)
    (sapefModel gradF ξ C α ηLoc η T w₀ r)
    (sapefResidual gradF ξ C α ηLoc η T w₀ r) (α r) (ηLoc r) T (C r) η ω
end Algorithm1

/-- Initial average residual energy identity $\bar{E}_0(\omega) = 0$. -/
theorem avgResidualEnergy_sapefResidual_zero {Ω E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (gradF : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
    (C : ℕ → Fin K → Ω → E → E) (α ηLoc : ℕ → ℝ) (η : ℝ) (T : ℕ) (w₀ : E) (ω : Ω) :
    avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ 0) ω = 0 := by simp [avgResidualEnergy]

/-! ### Section 5: Residual Contraction vs. Error Feedback -/

section ResidualContraction
/-- Classical Error Feedback ($\alpha_r = 0$) contraction factor $\rho_{\mathrm{EF}}(\delta)$. -/
noncomputable def rhoEF (δ : ℝ) : ℝ := 2 * (1 - 1 / δ)
/-- Defining equation for `rhoEF`. -/
theorem rhoEF_def (δ : ℝ) : rhoEF δ = 2 * (1 - 1 / δ) := by rfl
/-- SA-PEF per-round residual contraction factor $\rho_r(\delta, \alpha_r, s_r) := (1 -
1/\delta)(2(1 - \alpha_r)^2 + 24 \alpha_r^2 s_r^2)$, where $s_r = \eta_r L T$. -/
noncomputable def rhoFactor (δ α_r s_r : ℝ) : ℝ :=
  (1 - 1 / δ) * (2 * (1 - α_r) ^ 2 + 24 * α_r ^ 2 * s_r ^ 2)
/-- Defining equation for `rhoFactor`. -/
theorem rhoFactor_def (δ α_r s_r : ℝ) :
    rhoFactor δ α_r s_r = (1 - 1 / δ) * (2 * (1 - α_r) ^ 2 + 24 * α_r ^ 2 * s_r ^ 2) := by rfl
/-- Optimal step-ahead coefficient $\alpha_r^\star(s_r) := (1 + 12 s_r^2)^{-1}$. -/
noncomputable def optAlpha (s_r : ℝ) : ℝ := 1 / (1 + 12 * s_r ^ 2)
/-- Defining equation for `optAlpha`. -/
theorem optAlpha_def (s_r : ℝ) : optAlpha s_r = 1 / (1 + 12 * s_r ^ 2) := by rfl
/-- Minimum SA-PEF residual contraction factor achieved at $\alpha_r = \alpha_r^\star(s_r)$:
$\rho_{\min}(\delta, s_r) := (1 - 1/\delta)\left(2 - \frac{2}{1 + 12 s_r^2}\right)$. -/
noncomputable def rhoMin (δ s_r : ℝ) : ℝ := (1 - 1 / δ) * (2 - 2 / (1 + 12 * s_r ^ 2))
/-- Defining equation for `rhoMin`. -/
theorem rhoMin_def (δ s_r : ℝ) : rhoMin δ s_r = (1 - 1 / δ) * (2 - 2 / (1 + 12 * s_r ^ 2)) := by rfl
/-- Expanded quadratic form of the SA-PEF residual contraction factor: $\rho_r = (1 - 1/\delta)(2 -
4\alpha_r + (2 + 24 s_r^2)\alpha_r^2)$. -/
theorem rhoFactor_eq_quadratic (δ α_r s_r : ℝ) :
    rhoFactor δ α_r s_r = (1 - 1 / δ) * (2 - 4 * α_r + (2 + 24 * s_r ^ 2) * α_r ^ 2) := by
  unfold rhoFactor; ring
/-- At $\alpha_r = 0$, SA-PEF recovers the classical EF residual contraction factor
$\rho_{\mathrm{EF}}(\delta)$. -/
@[simp, grind =] theorem rhoFactor_zero (δ s_r : ℝ) : rhoFactor δ 0 s_r = rhoEF δ := by
  unfold rhoFactor rhoEF; ring
/-- Exact algebraic expression for the contraction gain relative to EF: $\rho_r -
\rho_{\mathrm{EF}} = (1 - 1/\delta)(-4\alpha_r + (2 + 24 s_r^2)\alpha_r^2)$. -/
theorem rhoFactor_sub_rhoEF_eq (δ α_r s_r : ℝ) : rhoFactor δ α_r s_r - rhoEF δ =
    (1 - 1 / δ) * (-4 * α_r + (2 + 24 * s_r ^ 2) * α_r ^ 2) := by unfold rhoFactor rhoEF; ring
/-- For $\delta > 1$ and $\alpha_r \in (0, \frac{2}{1 + 12 s_r^2})$, SA-PEF achieves strictly
stronger residual contraction than EF: $\rho_r - \rho_{\mathrm{EF}} < 0$. -/
theorem rhoFactor_sub_rhoEF_lt_zero_of_lt_two_mul_optAlpha {δ α_r s_r : ℝ}
    (hδ : 1 < δ) (hα0 : 0 < α_r) (hα2 : α_r < 2 / (1 + 12 * s_r ^ 2)) :
    rhoFactor δ α_r s_r - rhoEF δ < 0 := by
  rw [rhoFactor_sub_rhoEF_eq]
  have hδpos : 0 < δ := zero_lt_one.trans hδ
  have h1δ : 0 < 1 - 1 / δ := sub_pos.mpr ((div_lt_one hδpos).mpr hδ)
  have hden : 0 < 1 + 12 * s_r ^ 2 := by positivity
  have hquad : (2 + 24 * s_r ^ 2) * α_r - 4 < 0 := by
    have hlt : α_r * (1 + 12 * s_r ^ 2) < 2 := (lt_div_iff₀ hden).mp hα2
    linarith
  have hprod : -4 * α_r + (2 + 24 * s_r ^ 2) * α_r ^ 2 < 0 := by
    have hfac : -4 * α_r + (2 + 24 * s_r ^ 2) * α_r ^ 2 =
        α_r * ((2 + 24 * s_r ^ 2) * α_r - 4) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hα0 hquad
  exact mul_neg_of_pos_of_neg h1δ hprod
/-- For $\delta > 1$ and $\alpha_r \in (0, \alpha_r^\star(s_r))$, SA-PEF achieves strictly stronger
residual contraction than EF: $\rho_r - \rho_{\mathrm{EF}} < 0$. -/
theorem rhoFactor_sub_rhoEF_lt_zero_of_lt_optAlpha {δ α_r s_r : ℝ}
    (hδ : 1 < δ) (hα0 : 0 < α_r) (hα1 : α_r < optAlpha s_r) :
    rhoFactor δ α_r s_r - rhoEF δ < 0 := by
  refine rhoFactor_sub_rhoEF_lt_zero_of_lt_two_mul_optAlpha hδ hα0 (hα1.trans ?_)
  rw [optAlpha_def]
  exact div_lt_div_of_pos_right one_lt_two (by positivity)
/-- At the upper boundary $\alpha_r = \frac{2}{1 + 12 s_r^2}$, the contraction difference $\rho_r -
\rho_{\mathrm{EF}}$ equals $0$. -/
theorem rhoFactor_sub_rhoEF_at_two_div (δ s_r : ℝ) :
    rhoFactor δ (2 / (1 + 12 * s_r ^ 2)) s_r - rhoEF δ = 0 := by
  rw [rhoFactor_sub_rhoEF_eq]
  have hden : 1 + 12 * s_r ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring
/-- The optimal step-ahead coefficient $\alpha_r^\star(s_r)$ is strictly positive. -/
theorem optAlpha_pos (s_r : ℝ) : 0 < optAlpha s_r := by rw [optAlpha_def]; positivity
/-- The optimal step-ahead coefficient $\alpha_r^\star(s_r)$ never exceeds $1$. -/
theorem optAlpha_le_one (s_r : ℝ) : optAlpha s_r ≤ 1 := by
  rw [optAlpha_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
/-- The optimal step-ahead coefficient $\alpha_r^\star(s_r)$ always lies in $[0, 1]$. -/
theorem optAlpha_mem_Icc (s_r : ℝ) : optAlpha s_r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(optAlpha_pos s_r).le, optAlpha_le_one s_r⟩
/-- Under the inner-stepsize bound $|s_r| \le 1/8$, the optimal step-ahead coefficient satisfies
$\alpha_r^\star(s_r) \in (0.84, 1]$ (in fact $\alpha_r^\star(s_r) \ge 16/19 > 0.84$). -/
theorem optAlpha_gt_84_of_le_one_eighth {s_r : ℝ} (hs : |s_r| ≤ 1 / 8) :
    (84 : ℝ) / 100 < optAlpha s_r ∧ optAlpha s_r ≤ 1 := by
  refine ⟨?_, optAlpha_le_one s_r⟩
  rw [optAlpha_def]
  have hsq : s_r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg s_r]
  have hden_pos : 0 < 1 + 12 * s_r ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
  linarith
/-- Evaluating `rhoFactor` at $\alpha_r = \alpha_r^\star(s_r)$ yields `rhoMin`. -/
theorem rhoFactor_optAlpha_eq_rhoMin (δ s_r : ℝ) :
    rhoFactor δ (optAlpha s_r) s_r = rhoMin δ s_r := by
  rw [rhoFactor_def, optAlpha_def, rhoMin_def]
  have hden : 1 + 12 * s_r ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring
/-- Representation of the minimum contraction factor in terms of $\rho_{\mathrm{EF}}$:
$\rho_{\min}(\delta, s_r) = \rho_{\mathrm{EF}}(\delta)\left(1 - \frac{1}{1 + 12 s_r^2}\right)$. -/
theorem rhoMin_eq_rhoEF_mul (δ s_r : ℝ) :
    rhoMin δ s_r = rhoEF δ * (1 - 1 / (1 + 12 * s_r ^ 2)) := by unfold rhoMin rhoEF; ring
/-- Completing-the-square identity for `rhoFactor`: $\rho_r(\delta, \alpha_r, s_r) -
\rho_{\min}(\delta, s_r) = (1 - 1/\delta)(2 + 24 s_r^2)(\alpha_r - \alpha_r^\star(s_r))^2$. -/
theorem rhoFactor_sub_rhoMin_eq (δ α_r s_r : ℝ) : rhoFactor δ α_r s_r - rhoMin δ s_r =
    (1 - 1 / δ) * (2 + 24 * s_r ^ 2) * (α_r - optAlpha s_r) ^ 2 := by
  rw [rhoFactor_def, rhoMin_def, optAlpha_def]
  have hden : 1 + 12 * s_r ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring
/-- Global optimality of $\alpha_r^\star(s_r)$: for $\delta \ge 1$ and $\alpha_r \in \mathbb{R}$,
$\rho_{\min}(\delta, s_r) \le \rho_r(\delta, \alpha_r, s_r)$. -/
theorem rhoMin_le_rhoFactor {δ : ℝ} (hδ : 1 ≤ δ) (α_r s_r : ℝ) :
    rhoMin δ s_r ≤ rhoFactor δ α_r s_r := by
  have hδpos : 0 < δ := zero_lt_one.trans_le hδ
  have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one hδpos).mpr hδ)
  have hdiff : 0 ≤ rhoFactor δ α_r s_r - rhoMin δ s_r := by
    rw [rhoFactor_sub_rhoMin_eq]; positivity
  linarith
/-- For $\delta > 1$, $\rho_r(\delta, \alpha_r, s_r)$ is strictly increasing on
$[\alpha_r^\star(s_r), \infty)$. -/
theorem rhoFactor_lt_rhoFactor_of_optAlpha_lt {δ α₁ α₂ s_r : ℝ}
    (hδ : 1 < δ) (hα₁ : optAlpha s_r ≤ α₁) (h12 : α₁ < α₂) :
    rhoFactor δ α₁ s_r < rhoFactor δ α₂ s_r := by
  have hδpos : 0 < δ := zero_lt_one.trans hδ
  have h1δ : 0 < 1 - 1 / δ := sub_pos.mpr ((div_lt_one hδpos).mpr hδ)
  have hdiff : rhoFactor δ α₂ s_r - rhoFactor δ α₁ s_r =
      (1 - 1 / δ) * (2 + 24 * s_r ^ 2) *
        ((α₂ - optAlpha s_r) ^ 2 - (α₁ - optAlpha s_r) ^ 2) := by
    linarith [rhoFactor_sub_rhoMin_eq δ α₂ s_r, rhoFactor_sub_rhoMin_eq δ α₁ s_r]
  have hsq : 0 < (α₂ - optAlpha s_r) ^ 2 - (α₁ - optAlpha s_r) ^ 2 := by nlinarith
  have hpos : 0 < rhoFactor δ α₂ s_r - rhoFactor δ α₁ s_r := by
    rw [hdiff]; positivity
  linarith
/-- At $s_r = 0$, the minimum residual contraction factor vanishes. -/
@[simp, grind =] theorem rhoMin_zero (δ : ℝ) : rhoMin δ 0 = 0 := by simp [rhoMin]
/-- As $s_r \to 0$, the minimum residual contraction factor satisfies $\rho_{\min}(\delta, s_r) \to
0$. -/
theorem tendsto_rhoMin_zero (δ : ℝ) : Filter.Tendsto (fun s_r : ℝ ↦ rhoMin δ s_r) (𝓝 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun s_r : ℝ ↦ rhoMin δ s_r) 0 := by
    unfold rhoMin; fun_prop (disch := norm_num)
  simpa [rhoMin_zero] using hcont.tendsto
/-- As $s_r \to 0$, for $\delta > 1$ the relative contraction ratio satisfies
$\rho_{\min}(\delta, s_r) / \rho_{\mathrm{EF}}(\delta) \to 0$. -/
theorem tendsto_rhoMin_div_rhoEF_zero {δ : ℝ} (hδ : 1 < δ) :
    Filter.Tendsto (fun s_r : ℝ ↦ rhoMin δ s_r / rhoEF δ) (𝓝 0) (𝓝 0) := by
  have hδpos : 0 < δ := zero_lt_one.trans hδ
  have h1δ : 0 < 1 - 1 / δ := sub_pos.mpr ((div_lt_one hδpos).mpr hδ)
  have hρ : rhoEF δ ≠ 0 := by rw [rhoEF_def]; linarith
  convert (tendsto_rhoMin_zero δ).div tendsto_const_nhds hρ; simp

end ResidualContraction

/-! ### Section 6: Top-$k$ and Scaled-Sign Compressors on `EuclideanSpace ℝ (Fin d)` -/

section ConcreteCompressors
/-- A subset $S \subseteq \mathrm{Fin}\,d$ is a Top-$k$ coordinate mask for $x \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ if $|S| = k$ and every retained coordinate
$i \in S$ has absolute value at least that of every discarded coordinate $j \notin S$. -/
def IsTopKMask {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d)) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|
/-- Defining equation for `IsTopKMask`. -/
theorem isTopKMask_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d)) :
    IsTopKMask k x S = (S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) := by rfl
/-- Characterization of `IsTopKMask`. -/
@[simp, grind =]
theorem isTopKMask_iff {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} {S : Finset (Fin d)} :
    IsTopKMask k x S ↔ S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i| := Iff.rfl
/-- For $k \le d$, the canonical support `Optimization.topKSupport (Fin d) k x` satisfies
`IsTopKMask k x`. -/
theorem isTopKMask_topKSupport {d k : ℕ} (hkd : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    IsTopKMask k x (Optimization.topKSupport (Fin d) k x) :=
  ⟨Optimization.card_topKSupport_of_le (by simpa using hkd) x,
    fun i hi j hj ↦ Optimization.abs_le_abs_of_mem_topKSupport hi hj⟩
/-- For any arbitrary tie-breaking Top-$k$ mask $S$ ($d \ge 1$), $\frac{k}{d}\|x\|_2^2 \le \sum_{i
\in S} x_i^2$. -/
theorem IsTopKMask.div_mul_norm_sq_le {d k : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin d)} (hS : IsTopKMask k x S) :
    ((k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 ≤ ∑ i ∈ S, (x i) ^ 2 := by
  have hkd : k ≤ d := by rw [← hS.1]; simpa using S.card_le_univ
  have hcard_compl : (Sᶜ.card : ℝ) = (d : ℝ) - (k : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, hS.1, Nat.cast_sub hkd]
  have hpair : ∀ j ∈ Sᶜ, (k : ℝ) * (x j) ^ 2 ≤ ∑ i ∈ S, (x i) ^ 2 := fun j hj ↦ by
    rw [Finset.mem_compl] at hj
    rw [← hS.1, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← sq_abs (x j), ← sq_abs (x i)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hS.2 i hi j hj)
  have hcross : (k : ℝ) * ∑ j ∈ Sᶜ, (x j) ^ 2 ≤ ((d : ℝ) - (k : ℝ)) * ∑ i ∈ S, (x i) ^ 2 := by
    rw [Finset.mul_sum, ← hcard_compl, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpair
  have hsum : ∑ i ∈ S, (x i) ^ 2 + ∑ j ∈ Sᶜ, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [Finset.sum_add_sum_compl, EuclideanSpace.real_norm_sq_eq]
  have hmul : (k : ℝ) * ‖x‖ ^ 2 ≤ (d : ℝ) * ∑ i ∈ S, (x i) ^ 2 := by
    have hadd := congrArg ((k : ℝ) * ·) hsum
    linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
  linarith
/-- For any arbitrary tie-breaking Top-$k$ mask $S$ ($d \ge 1$), masking $x$ to $S$ satisfies
$\|x - M_S(x)\|_2^2 \le \left(1 - \frac{k}{d}\right)\|x\|_2^2$. -/
theorem IsTopKMask.norm_sub_sq_le {d k : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin d)} (hS : IsTopKMask k x S) :
    ‖x - WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ S then x i else 0)‖ ^ 2 ≤
      (1 - (k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  have hsub : ‖x - WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ S then x i else 0)‖ ^ 2 =
      ∑ i ∈ Sᶜ, (x i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hite : ∀ i : Fin d,
        ((x - WithLp.toLp 2 (fun j : Fin d ↦ if j ∈ S then x j else 0)) i) ^ 2 =
          if i ∈ Sᶜ then (x i) ^ 2 else 0 := fun i ↦ by
      change (x i - (if i ∈ S then x i else 0)) ^ 2 = _
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum : ∑ i ∈ S, (x i) ^ 2 + ∑ i ∈ Sᶜ, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [Finset.sum_add_sum_compl, EuclideanSpace.real_norm_sq_eq]
  linarith [hS.div_mul_norm_sq_le hd]
/-- Projection identity for `Optimization.topKApply`:
$\|\mathrm{Top}_k(x)\|_2^2 = \langle \mathrm{Top}_k(x), x \rangle$. -/
theorem norm_topKApply_sq_eq_inner {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.topKApply (Fin d) k x‖ ^ 2 = ⟪Optimization.topKApply (Fin d) k x, x⟫ := by
  have h := Optimization.inner_topKApply_sub_self (Fin d) k x
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h
  exact h.symm
/-- Upper norm bound $\|\mathrm{Top}_k(x)\|_2^2 \le \|x\|_2^2$ for `Optimization.topKApply`. -/
theorem norm_topKApply_sq_le {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.topKApply (Fin d) k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact Optimization.norm_topKApply_le (Fin d) k x
/-- Energy retention lower bound $\frac{k}{d}\|x\|_2^2 \le \|\mathrm{Top}_k(x)\|_2^2$ for $d \ge
1$ and $k \le d$. -/
theorem div_mul_norm_sq_le_norm_topKApply_sq {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 ≤ ‖Optimization.topKApply (Fin d) k x‖ ^ 2 := by
  have hsub := Optimization.norm_topKApply_sub_sq_le_div (ι := Fin d) (K := k)
    (by simpa using hd) (by simpa using hkd) x
  have hpyth := Optimization.norm_topKApply_sq_add_norm_sub_sq (Fin d) k x
  simp only [Fintype.card_fin] at hsub
  linarith
/-- Residual error bound $\|x - \mathrm{Top}_k(x)\|_2^2 \le \left(1 - \frac{k}{d}\right)\|x\|_2^2$
for $d \ge 1$ and $k \le d$. -/
theorem norm_sub_topKApply_sq_le {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - Optimization.topKApply (Fin d) k x‖ ^ 2 ≤ (1 - (k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  rw [norm_sub_rev]
  simpa using Optimization.norm_topKApply_sub_sq_le_div (ι := Fin d) (K := k)
    (by simpa using hd) (by simpa using hkd) x
/-- Symmetric residual error bound $\|\mathrm{Top}_k(x) - x\|_2^2 \le \left(1 -
\frac{k}{d}\right)\|x\|_2^2$ for $d \ge 1$ and $k \le d$. -/
theorem norm_topKApply_sub_sq_le {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.topKApply (Fin d) k x - x‖ ^ 2 ≤ (1 - (k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  simpa using Optimization.norm_topKApply_sub_sq_le_div (ι := Fin d) (K := k)
    (by simpa using hd) (by simpa using hkd) x
/-- For $1 \le k \le d$, `Optimization.topKApply (Fin d) k` is a deterministic $\delta$-contractive
compressor with $\delta = d / k$. -/
theorem isDetContractiveCompressor_topKApply {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    IsDetContractiveCompressor ((d : ℝ) / (k : ℝ)) (Optimization.topKApply (Fin d) k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hk.trans hkd)
  refine ⟨div_pos hdpos hkpos, Optimization.isDetContractiveCompressor_iff.mpr fun x ↦ ?_⟩
  rw [one_div_div]
  exact norm_topKApply_sub_sq_le (hk.trans hkd) hkd x
/-- Tightness of the Top-$k$ energy bound: whenever all coordinates of $x$ have equal magnitude
$|x_i| = |x_j|$ and $1 \le d$, $k \le d$, $\|\mathrm{Top}_k(x)\|_2^2 = \frac{k}{d}\|x\|_2^2$. -/
theorem norm_topKApply_sq_eq_of_abs_eq {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (heq : ∀ i j : Fin d, |x i| = |x j|) :
    ‖Optimization.topKApply (Fin d) k x‖ ^ 2 = ((k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hsq_eq : ∀ i : Fin d, (x i) ^ 2 = (x i₀) ^ 2 := fun i ↦ by
    rw [← sq_abs (x i), ← sq_abs (x i₀), heq i i₀]
  have hcard : (Optimization.topKSupport (Fin d) k x).card = k :=
    Optimization.card_topKSupport_of_le (by simpa using hkd) x
  have hmask : ‖Optimization.topKApply (Fin d) k x‖ ^ 2 = (k : ℝ) * (x i₀) ^ 2 := by
    rw [Optimization.norm_topKApply_sq_eq]
    simp [hsq_eq, Finset.sum_const, hcard, nsmul_eq_mul]
  have hnorm : ‖x‖ ^ 2 = (d : ℝ) * (x i₀) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hsq_eq, Finset.sum_const, nsmul_eq_mul]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [hmask, hnorm]
  field_simp [hdne]
/-- Tightness of the Top-$k$ contraction inequality: whenever all coordinates of $x$ have equal
magnitude $|x_i| = |x_j|$ and $1 \le d$, $k \le d$, $\|x - \mathrm{Top}_k(x)\|_2^2 = \left(1 -
\frac{k}{d}\right)\|x\|_2^2$. -/
theorem norm_sub_topKApply_sq_eq_of_abs_eq {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (heq : ∀ i j : Fin d, |x i| = |x j|) :
    ‖x - Optimization.topKApply (Fin d) k x‖ ^ 2 = (1 - (k : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  have hadd := Optimization.norm_topKApply_sq_add_norm_sub_sq (Fin d) k x
  rw [norm_sub_rev, norm_topKApply_sq_eq_of_abs_eq hd hkd heq] at hadd
  linarith
/-- Nonvanishing real sign convention $\mathrm{sign}(u) \in \{-1, +1\}$ taking $+1$ on $[0,
\infty)$ and $-1$ on $(-\infty, 0)$. -/
def realSign (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1
/-- Defining equation for `realSign`. -/
theorem realSign_def (u : ℝ) : realSign u = if 0 ≤ u then 1 else -1 := by rfl
/-- The square of `realSign u` is always $1$. -/
@[simp, grind =] theorem realSign_sq (u : ℝ) : realSign u ^ 2 = 1 := by
  unfold realSign; split_ifs <;> norm_num
/-- Product of `realSign u` with itself is $1$. -/
@[simp, grind =] theorem realSign_mul_self (u : ℝ) : realSign u * realSign u = 1 := by
  unfold realSign; split_ifs <;> norm_num
/-- Multiplying $u$ by `realSign u` recovers $|u|$. -/
@[simp, grind =] theorem realSign_mul_eq_abs (u : ℝ) : realSign u * u = |u| := by
  unfold realSign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
/-- The scaled-sign compression operator $C(x) := \frac{\|x\|_1}{d} \mathrm{sign}(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledSignCompressor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ((∑ j : Fin d, |x j|) / (d : ℝ)) * realSign (x i))
/-- Defining equation for `scaledSignCompressor`. -/
theorem scaledSignCompressor_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : scaledSignCompressor x =
    WithLp.toLp 2 (fun i : Fin d ↦ ((∑ j : Fin d, |x j|) / (d : ℝ)) * realSign (x i)) := by rfl
/-- Coordinate evaluation of `scaledSignCompressor`. -/
@[simp, grind =]
theorem scaledSignCompressor_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    scaledSignCompressor x i = ((∑ j : Fin d, |x j|) / (d : ℝ)) * realSign (x i) := by rfl
/-- For $d \ge 1$, the inner product of `scaledSignCompressor x` with $x$ equals
$\frac{\|x\|_1^2}{d}$. -/
theorem inner_scaledSignCompressor_eq {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪scaledSignCompressor x, x⟫ = (∑ j : Fin d, |x j|) ^ 2 / (d : ℝ) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d, ⟪scaledSignCompressor x i, x i⟫ =
      ((∑ j : Fin d, |x j|) / (d : ℝ)) * |x i| := fun i ↦ by
    simp only [RCLike.inner_apply, conj_trivial, scaledSignCompressor_apply]
    calc
      x i * (((∑ j : Fin d, |x j|) / (d : ℝ)) * realSign (x i))
        = ((∑ j : Fin d, |x j|) / (d : ℝ)) * (realSign (x i) * x i) := by ring
      _ = ((∑ j : Fin d, |x j|) / (d : ℝ)) * |x i| := by rw [realSign_mul_eq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hdne]
/-- For $d \ge 1$, the squared Euclidean norm of `scaledSignCompressor x` equals
$\frac{\|x\|_1^2}{d}$. -/
theorem norm_scaledSignCompressor_sq_eq {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖scaledSignCompressor x‖ ^ 2 = (∑ j : Fin d, |x j|) ^ 2 / (d : ℝ) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ i : Fin d, (scaledSignCompressor x i) ^ 2 =
      ((∑ j : Fin d, |x j|) / (d : ℝ)) ^ 2 := fun i ↦ by
    rw [scaledSignCompressor_apply, mul_pow, realSign_sq, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdne]
/-- Exact residual identity for the scaled-sign compressor ($d \ge 1$): $\|x - C(x)\|_2^2 =
\|x\|_2^2 - \frac{\|x\|_1^2}{d}$. -/
theorem norm_sub_scaledSignCompressor_sq_eq {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - scaledSignCompressor x‖ ^ 2 = ‖x‖ ^ 2 - (∑ j : Fin d, |x j|) ^ 2 / (d : ℝ) := by
  rw [norm_sub_sq_real, real_inner_comm, inner_scaledSignCompressor_eq hd,
    norm_scaledSignCompressor_sq_eq hd]
  ring
private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith
/-- For $d \ge 1$, the scaled-sign compressor satisfies the contraction bound $\|x - C(x)\|_2^2 \le
\left(1 - \frac{1}{d}\right)\|x\|_2^2$. -/
theorem norm_sub_scaledSignCompressor_sq_le {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - scaledSignCompressor x‖ ^ 2 ≤ (1 - 1 / (d : ℝ)) * ‖x‖ ^ 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [norm_sub_scaledSignCompressor_sq_eq hd]
  have h12 : ‖x‖ ^ 2 ≤ (∑ j : Fin d, |x j|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : (∑ j : Fin d, (x j) ^ 2) = ∑ j : Fin d, |x j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ (sq_abs (x j)).symm
    rw [hsq]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ abs_nonneg (x j)
  have hdiv : ‖x‖ ^ 2 / (d : ℝ) ≤ (∑ j : Fin d, |x j|) ^ 2 / (d : ℝ) :=
    div_le_div_of_nonneg_right h12 hdpos.le
  linarith [show (1 - 1 / (d : ℝ)) * ‖x‖ ^ 2 = ‖x‖ ^ 2 - ‖x‖ ^ 2 / (d : ℝ) by ring]
/-- For $d \ge 1$, the scaled-sign compressor is a deterministic $\delta$-contractive compressor
with $\delta = d$. -/
theorem isDetContractiveCompressor_scaledSignCompressor {d : ℕ} (hd : 1 ≤ d) :
    IsDetContractiveCompressor (d : ℝ) (scaledSignCompressor (d := d)) := by
  refine ⟨Nat.cast_pos.mpr hd, Optimization.isDetContractiveCompressor_iff.mpr fun x ↦ ?_⟩
  rw [norm_sub_rev]
  exact norm_sub_scaledSignCompressor_sq_le hd x

end ConcreteCompressors

end Papers.arxiv_2601_20738
end

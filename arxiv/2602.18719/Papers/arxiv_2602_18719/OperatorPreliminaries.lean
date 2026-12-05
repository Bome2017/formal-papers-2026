module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Hilbert-Space Operator and Gram Preliminaries for Spectral Sparsification

This module develops the infinite-dimensional $\ell_2(\mathbb{I})$ operator calculus and
feature-evaluation Gram operator infrastructure underlying dual-set spectral sparsification and
sampling recovery in reproducing kernel Hilbert spaces, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.18719».Ell2`, `Papers.«arxiv-2602.18719».ell2Basis`: sequence Hilbert
  space $\ell_2(\mathbb{I})$ and its canonical orthonormal basis.
- `Papers.«arxiv-2602.18719».IsCoercivePos`, `Papers.«arxiv-2602.18719».opInv`,
  `Papers.«arxiv-2602.18719».IsTraceClassPosDef`, `Papers.«arxiv-2602.18719».realTrace`,
  `Papers.«arxiv-2602.18719».opMaxEigenvalue`: coercive positive self-adjoint operators
  $\mathcal{P}$, Lax–Milgram operator inverses, positive-definite trace-class operators, real
  operator trace, and operator norm / largest eigenvalue of compact positive operators, with
  positivity preservation, trace positivity, Hilbert-space Sherman–Morrison, rank-one trace
  cyclicity, and trace Cauchy–Schwarz.
- `Papers.«arxiv-2602.18719».evalEll2`, `Papers.«arxiv-2602.18719».gramOperator`,
  `Papers.«arxiv-2602.18719».discreteGramOperator`: $\ell_2(\mathbb{I})$ feature evaluation,
  Gram operators $J = \int_D b(x) b(x)^* \, d\mu(x)$, and discrete rank-one sum operators
  $\sum_{i=1}^n w_i \, b(x_i) b(x_i)^*$, with Tonelli norm integration, trace-class positivity,
  compactness, matrix-entry formulas, and quadratic trace-integral identities.

## Source correspondence

- Section 1 (`CDKU.tex`, lines 140–172): `Ell2`, `gramOperator`, `discreteGramOperator`,
  `realTrace`, `opMaxEigenvalue`.
- Section 4.1 (`CDKU.tex`, lines 751–784): `IsCoercivePos`, `opInv`, `IsTraceClassPosDef`,
  `isPositive_conj_selfAdjoint`, `realTrace_comp_nonneg`, `realTrace_comp_pos`,
  `hilbert_sherman_morrison`, `realTrace_rankOne`, `sq_abs_realTrace_comp_le`.
- Section 4.2 (`CDKU.tex`, lines 791–828, 933–1000):
  `isPositive_sub_inv_realTrace_comp_opInv`, `integral_re_inner_gramOperator_eq_realTrace`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function MeasureTheory Metric Topology InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal InnerProductSpace lp

/-! ### Infinite-dimensional `Ell2 𝕀` and Hilbert-space operators -/

/-- The complex sequence space $\ell_2(\mathbb{I}) = \ell^2(\mathbb{I}, \mathbb{C})$. -/
noncomputable abbrev Ell2 (𝕀 : Type*) := lp (fun _ : 𝕀 ↦ ℂ) 2

/-- Canonical Hilbert basis of `Ell2 𝕀` given by the standard unit vectors. -/
noncomputable def ell2Basis (𝕀 : Type*) : HilbertBasis 𝕀 ℂ (Ell2 𝕀) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (Ell2 𝕀))

@[simp]
theorem ell2Basis_apply {𝕀 : Type*} [DecidableEq 𝕀] (k : 𝕀) :
    ell2Basis 𝕀 k = lp.single 2 k (1 : ℂ) :=
  (ell2Basis 𝕀).repr_self k

section HilbertSpaceOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Coercive positive self-adjoint operator ($B \in \mathcal{P}$). -/
def IsCoercivePos (B : E →L[ℂ] E) : Prop :=
  IsSelfAdjoint B ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re

theorem isCoercivePos_def (B : E →L[ℂ] E) :
    IsCoercivePos B =
      (IsSelfAdjoint B ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re) := by rfl

@[grind =]
theorem isCoercivePos_iff (B : E →L[ℂ] E) :
    IsCoercivePos B ↔
      IsSelfAdjoint B ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re := Iff.rfl

theorem IsCoercivePos.isSelfAdjoint {B : E →L[ℂ] E} (hB : IsCoercivePos B) : IsSelfAdjoint B :=
  hB.1

theorem IsCoercivePos.isPositive {B : E →L[ℂ] E} (hB : IsCoercivePos B) : B.IsPositive := by
  obtain ⟨hSA, c, hc, hbound⟩ := hB
  refine B.isPositive_def'.mpr ⟨hSA, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hsym : RCLike.re ⟪B x, x⟫_ℂ = (⟪x, B x⟫_ℂ).re := by rw [inner_re_symm]; rfl
  exact hsym ▸ (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hbound x)

theorem IsCoercivePos.add_isPositive {B P : E →L[ℂ] E} (hB : IsCoercivePos B)
    (hP : P.IsPositive) : IsCoercivePos (B + P) := by
  obtain ⟨hSA, c, hc, hbound⟩ := hB
  refine ⟨hSA.add hP.isSelfAdjoint, c, hc, fun x ↦ ?_⟩
  rw [add_apply, inner_add_right, Complex.add_re]
  have hPx : 0 ≤ (⟪x, P x⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using hP.re_inner_nonneg_right x
  linarith [hbound x]

omit [CompleteSpace E] in
private lemma unit_sphere_nonempty [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

omit [CompleteSpace E] in
private lemma re_inner_unit_smul (T : E →L[ℂ] E) {x : E} (hx : x ≠ 0) :
    ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : E) 1 ∧
      (⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, T (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ).re * ‖x‖ ^ 2 = (⟪x, T x⟫_ℂ).re := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨by simp [norm_smul, inv_mul_cancel₀ hx0], ?_⟩
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_comm _ (‖x‖ ^ 2), ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hx0, one_pow, one_mul]

theorem isCoercivePos_iff_sInf_sphere_pos [Nontrivial E] (B : E →L[ℂ] E) :
    IsCoercivePos B ↔
      IsSelfAdjoint B ∧ 0 < sInf ((fun x : E ↦ (⟪x, B x⟫_ℂ).re) '' Metric.sphere 0 1) := by
  set S : Set ℝ := (fun x : E ↦ (⟪x, B x⟫_ℂ).re) '' Metric.sphere 0 1
  have hS_ne : S.Nonempty := unit_sphere_nonempty.image _
  have hS_bdd : BddBelow S := by
    refine ⟨-‖B‖, ?_⟩; rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ = 1 := by simpa using hx
    refine neg_le_of_abs_le
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x (B x)).trans ?_))
    simpa [hx1] using B.le_opNorm x
  refine ⟨fun ⟨hSA, c, hc, hbound⟩ ↦ ⟨hSA, lt_of_lt_of_le hc (le_csInf hS_ne ?_)⟩,
    fun ⟨hSA, hpos⟩ ↦ ⟨hSA, sInf S, hpos, fun x ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ = 1 := by simpa using hx
    dsimp only; simpa [hx1] using hbound x
  · by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨hu_mem, hu_eq⟩ := re_inner_unit_smul B hx0
      exact (mul_le_mul_of_nonneg_right (csInf_le hS_bdd ⟨_, hu_mem, rfl⟩)
        (sq_nonneg ‖x‖)).trans_eq hu_eq

theorem IsCoercivePos.isUnit {B : E →L[ℂ] E} (hB : IsCoercivePos B) : IsUnit B := by
  obtain ⟨_, c, hc, hbound⟩ := hB
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map B (c := ⟨c, hc.le⟩) hc fun x ↦ ?_
  have hsym : (⟪x, B x⟫_ℂ).re = (⟪B x, x⟫_ℂ).re := by
    change RCLike.re ⟪x, B x⟫_ℂ = RCLike.re ⟪B x, x⟫_ℂ; exact inner_re_symm x (B x)
  calc ‖x‖ ^ 2 * (⟨c, hc.le⟩ : ℝ≥0) = c * ‖x‖ ^ 2 := mul_comm _ _
    _ ≤ (⟪B x, x⟫_ℂ).re := hsym ▸ hbound x
    _ ≤ ‖⟪B x, x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- Bounded inverse `opInv B : E →L[ℂ] E` of a coercive positive operator `B`. -/
noncomputable def opInv (B : E →L[ℂ] E) : E →L[ℂ] E :=
  have := Classical.propDecidable
  if hB : IsCoercivePos B then ↑(hB.isUnit.unit⁻¹) else 0

theorem opInv_def (B : E →L[ℂ] E) :
    opInv B =
      let _ := Classical.propDecidable
      if hB : IsCoercivePos B then ↑(hB.isUnit.unit⁻¹) else 0 := by rfl

@[simp]
theorem comp_opInv {B : E →L[ℂ] E} (hB : IsCoercivePos B) :
    B ∘L opInv B = ContinuousLinearMap.id ℂ E := by
  unfold opInv; rw [dite_eq_left hB]; exact hB.isUnit.mul_val_inv

@[simp]
theorem opInv_comp {B : E →L[ℂ] E} (hB : IsCoercivePos B) :
    opInv B ∘L B = ContinuousLinearMap.id ℂ E := by
  unfold opInv; rw [dite_eq_left hB]; exact hB.isUnit.val_inv_mul

@[simp]
theorem apply_opInv_apply {B : E →L[ℂ] E} (hB : IsCoercivePos B) (x : E) : B (opInv B x) = x := by
  simpa using DFunLike.congr_fun (comp_opInv hB) x

@[simp]
theorem opInv_apply_apply {B : E →L[ℂ] E} (hB : IsCoercivePos B) (x : E) : opInv B (B x) = x := by
  simpa using DFunLike.congr_fun (opInv_comp hB) x

theorem IsCoercivePos.opInv {B : E →L[ℂ] E} (hB : IsCoercivePos B) :
    IsCoercivePos (Papers.arxiv_2602_18719.opInv B) := by
  obtain ⟨hSA, c, hc, hbound⟩ := hB
  have hB' : IsCoercivePos B := ⟨hSA, c, hc, hbound⟩
  let W := Papers.arxiv_2602_18719.opInv B
  have hSA_inv : IsSelfAdjoint W := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext x; refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ⟪x, W y⟫_ℂ = ⟪B (W x), W y⟫_ℂ := by rw [apply_opInv_apply hB']
      _ = ⟪W x, B (W y)⟫_ℂ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA) (W x) (W y)
      _ = ⟪W x, y⟫_ℂ := by rw [apply_opInv_apply hB']
  have hden : 0 < (‖B‖ + 1) ^ 2 := by positivity
  refine ⟨hSA_inv, c / (‖B‖ + 1) ^ 2, div_pos hc hden, fun x ↦ ?_⟩
  have hBy : B (W x) = x := apply_opInv_apply hB' x
  have h1 : ‖x‖ ≤ (‖B‖ + 1) * ‖W x‖ := by
    calc ‖x‖ = ‖B (W x)‖ := by rw [hBy]
      _ ≤ ‖B‖ * ‖W x‖ := B.le_opNorm (W x)
      _ ≤ (‖B‖ + 1) * ‖W x‖ := by gcongr; linarith
  have hnorm : ‖x‖ ^ 2 ≤ (‖B‖ + 1) ^ 2 * ‖W x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg x) h1 2).trans_eq (mul_pow _ _ 2)
  have hsym : (⟪W x, B (W x)⟫_ℂ).re = (⟪x, W x⟫_ℂ).re := by
    rw [hBy]; change RCLike.re ⟪W x, x⟫_ℂ = RCLike.re ⟪x, W x⟫_ℂ; exact inner_re_symm (W x) x
  calc c / (‖B‖ + 1) ^ 2 * ‖x‖ ^ 2
      ≤ c / (‖B‖ + 1) ^ 2 * ((‖B‖ + 1) ^ 2 * ‖W x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (div_pos hc hden).le
    _ = c * ‖W x‖ ^ 2 := by field_simp [hden.ne']
    _ ≤ (⟪x, W x⟫_ℂ).re := hsym ▸ hbound (W x)

theorem opInv_sub_opInv {B P : E →L[ℂ] E} (hB : IsCoercivePos B)
    (hBP : IsCoercivePos (B + P)) :
    opInv B - opInv (B + P) = opInv B ∘L P ∘L opInv (B + P) := by
  calc opInv B - opInv (B + P)
      = opInv B ∘L (B + P) ∘L opInv (B + P) - (opInv B ∘L B) ∘L opInv (B + P) := by
          rw [comp_opInv hBP, opInv_comp hB, ContinuousLinearMap.comp_id,
            ContinuousLinearMap.id_comp]
    _ = opInv B ∘L P ∘L opInv (B + P) := by ext x; simp

/-- Positive-definite trace-class operator (`IsPositive`, `nuclearENorm < ⊤`, strictly positive). -/
def IsTraceClassPosDef (J : E →L[ℂ] E) : Prop :=
  J.IsPositive ∧ J.nuclearENorm < ⊤ ∧ ∀ x : E, x ≠ 0 → 0 < (⟪x, J x⟫_ℂ).re

omit [CompleteSpace E] in
theorem isTraceClassPosDef_def (J : E →L[ℂ] E) :
    IsTraceClassPosDef J =
      (J.IsPositive ∧ J.nuclearENorm < ⊤ ∧ ∀ x : E, x ≠ 0 → 0 < (⟪x, J x⟫_ℂ).re) := by rfl

omit [CompleteSpace E] in
@[simp, grind =]
theorem isTraceClassPosDef_iff (J : E →L[ℂ] E) :
    IsTraceClassPosDef J ↔
      J.IsPositive ∧ J.nuclearENorm < ⊤ ∧ ∀ x : E, x ≠ 0 → 0 < (⟪x, J x⟫_ℂ).re := Iff.rfl

omit [CompleteSpace E] in
theorem IsTraceClassPosDef.isPositive {J : E →L[ℂ] E} (hJ : IsTraceClassPosDef J) :
    J.IsPositive := hJ.1

omit [CompleteSpace E] in
theorem IsTraceClassPosDef.nuclearENorm_lt_top {J : E →L[ℂ] E} (hJ : IsTraceClassPosDef J) :
    J.nuclearENorm < ⊤ := hJ.2.1

omit [CompleteSpace E] in
theorem IsTraceClassPosDef.re_inner_pos {J : E →L[ℂ] E} (hJ : IsTraceClassPosDef J)
    {x : E} (hx : x ≠ 0) : 0 < (⟪x, J x⟫_ℂ).re := hJ.2.2 x hx

theorem IsTraceClassPosDef.isCompactOperator {J : E →L[ℂ] E} (hJ : IsTraceClassPosDef J) :
    IsCompactOperator J :=
  J.isCompactOperator_of_nuclearENorm_ne_top hJ.nuclearENorm_lt_top.ne

/-- Real operator trace $\mathrm{Re}\,\mathrm{Tr}(T)$ of $T : E \to_L E$. -/
noncomputable def realTrace (T : E →L[ℂ] E) : ℝ := T.operatorTrace.re

theorem realTrace_def (T : E →L[ℂ] E) : realTrace T = T.operatorTrace.re := by rfl
@[simp] theorem realTrace_zero : realTrace (0 : E →L[ℂ] E) = 0 := by simp [realTrace]
@[simp] theorem realTrace_neg (T : E →L[ℂ] E) : realTrace (-T) = -realTrace T := by simp [realTrace]

theorem realTrace_real_smul (c : ℝ) (T : E →L[ℂ] E) :
    realTrace ((c : ℂ) • T) = c * realTrace T := by
  have h : ((c : ℂ) • T).operatorTrace = (c : ℂ) * T.operatorTrace := by
    simp_rw [ContinuousLinearMap.operatorTrace_def, smul_apply, inner_smul_right, tsum_mul_left]
  rw [realTrace, realTrace, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

@[simp]
theorem realTrace_smul_real (c : ℝ) (T : E →L[ℂ] E) :
    realTrace (c • T) = c * realTrace T := by
  simpa [Complex.coe_smul] using realTrace_real_smul c T

private lemma mem_traceClass_of_lt_top {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : T.nuclearENorm < ⊤) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hT

theorem realTrace_add {S T : E →L[ℂ] E} (hS : S.nuclearENorm < ⊤) (hT : T.nuclearENorm < ⊤) :
    realTrace (S + T) = realTrace S + realTrace T := by
  rw [realTrace, S.operatorTrace_add
    (S.hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_lt_top hS) _)
    (T.hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_lt_top hT) _),
    Complex.add_re]; rfl

theorem realTrace_sub {S T : E →L[ℂ] E} (hS : S.nuclearENorm < ⊤) (hT : T.nuclearENorm < ⊤) :
    realTrace (S - T) = realTrace S - realTrace T := by
  rw [sub_eq_add_neg, realTrace_add hS (by simpa using hT), realTrace_neg, sub_eq_add_neg]

theorem realTrace_comp_comm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : T.nuclearENorm < ⊤) (A : F →L[ℂ] E) :
    realTrace (A ∘L T) = realTrace (T ∘L A) :=
  congrArg Complex.re (ContinuousLinearMap.operatorTrace_comp_comm hT A)

theorem realTrace_eq_tsum_hilbertBasis {ι : Type*} {T : E →L[ℂ] E} (hT : T.nuclearENorm < ⊤)
    (b : HilbertBasis ι ℂ E) : realTrace T = ∑' k : ι, (⟪b k, T (b k)⟫_ℂ).re := by
  have hm := mem_traceClass_of_lt_top hT
  rw [realTrace, ← T.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hm b]
  exact Complex.reCLM.map_tsum (T.hasSummableDiagonalTrace_of_mem_traceClass hm b)

theorem realTrace_ell2_eq_tsum {𝕀 : Type*} [DecidableEq 𝕀] {T : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hT : T.nuclearENorm < ⊤) :
    realTrace T = ∑' k : 𝕀, (⟪lp.single 2 k (1 : ℂ), T (lp.single 2 k (1 : ℂ))⟫_ℂ).re := by
  simpa only [ell2Basis_apply] using realTrace_eq_tsum_hilbertBasis hT (ell2Basis 𝕀)

/-- Operator norm / largest eigenvalue $\lambda_{\max}(T) := \|T\|$ of $T : F \to_L F$. -/
noncomputable def opMaxEigenvalue {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : F →L[ℂ] F) : ℝ := ‖T‖

theorem opMaxEigenvalue_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : F →L[ℂ] F) : opMaxEigenvalue T = ‖T‖ := by rfl

@[simp]
theorem opMaxEigenvalue_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : F →L[ℂ] F) : 0 ≤ opMaxEigenvalue T := norm_nonneg T

private lemma isSelfAdjoint_real_smul_id (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • ContinuousLinearMap.id ℂ E) :=
  IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one (E →L[ℂ] E))

omit [CompleteSpace E] in
private lemma re_sub_smul_id_inner (c : ℝ) (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪(((c : ℂ) • ContinuousLinearMap.id ℂ E) - T) x, x⟫_ℂ =
      c * ‖x‖ ^ 2 - (⟪x, T x⟫_ℂ).re := by
  rw [inner_re_symm, RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, sq]

theorem opMaxEigenvalue_le_iff_isPositive [Nontrivial E] {T : E →L[ℂ] E} (hT : T.IsPositive)
    (c : ℝ) :
    opMaxEigenvalue T ≤ c ↔ ((c : ℂ) • ContinuousLinearMap.id ℂ E - T).IsPositive := by
  have h0T : (0 : E →L[ℂ] E) ≤ T := T.nonneg_iff_isPositive.mpr hT
  have halg : algebraMap ℝ (E →L[ℂ] E) c = (c : ℂ) • ContinuousLinearMap.id ℂ E := by
    rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ c (1 : E →L[ℂ] E)]; rfl
  by_cases hc : 0 ≤ c
  · rw [opMaxEigenvalue, CStarAlgebra.norm_le_iff_le_algebraMap T hc h0T, halg]
    exact (sub_nonneg (a := (c : ℂ) • ContinuousLinearMap.id ℂ E) (b := T)).symm.trans
      ContinuousLinearMap.nonneg_iff_isPositive
  · push Not at hc
    refine ⟨fun hle ↦ absurd (hle.trans_lt hc) (not_lt_of_ge (norm_nonneg T)), fun hpos ↦ ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hnn := hpos.re_inner_nonneg_left x; rw [re_sub_smul_id_inner] at hnn
    have hTx : 0 ≤ (⟪x, T x⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using hT.re_inner_nonneg_right x
    linarith [mul_neg_of_neg_of_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))]

omit [CompleteSpace E] in
theorem re_inner_le_opMaxEigenvalue_mul_norm_sq {T : E →L[ℂ] E} (x : E) :
    (⟪x, T x⟫_ℂ).re ≤ opMaxEigenvalue T * ‖x‖ ^ 2 := by
  calc (⟪x, T x⟫_ℂ).re
      ≤ ‖⟪x, T x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = opMaxEigenvalue T * ‖x‖ ^ 2 := by rw [opMaxEigenvalue]; ring

theorem opMaxEigenvalue_eq_sSup_sphere [Nontrivial E] {T : E →L[ℂ] E} (hT : T.IsPositive) :
    opMaxEigenvalue T = sSup ((fun x : E ↦ (⟪x, T x⟫_ℂ).re) '' Metric.sphere 0 1) := by
  set S : Set ℝ := (fun x : E ↦ (⟪x, T x⟫_ℂ).re) '' Metric.sphere 0 1
  have hS_ne : S.Nonempty := unit_sphere_nonempty.image _
  have hS_bdd : BddAbove S := by
    refine ⟨opMaxEigenvalue T, ?_⟩; rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa [hx1] using re_inner_le_opMaxEigenvalue_mul_norm_sq (T := T) x
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨x, hx, hxeq⟩ ↦ ?_)
  · rw [opMaxEigenvalue_le_iff_isPositive hT]
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨(isSelfAdjoint_real_smul_id (sSup S)).sub hT.isSelfAdjoint, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, re_sub_smul_id_inner, sub_nonneg]
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨hu_mem, hu_eq⟩ := re_inner_unit_smul T hx0
      exact hu_eq ▸ mul_le_mul_of_nonneg_right (le_csSup hS_bdd ⟨_, hu_mem, rfl⟩) (sq_nonneg ‖x‖)
  · rw [← hxeq]; have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa [hx1] using re_inner_le_opMaxEigenvalue_mul_norm_sq (T := T) x

omit [CompleteSpace E] in
theorem eigenvalue_le_opMaxEigenvalue {T : E →L[ℂ] E} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue T.toLinearMap (μ : ℂ)) : μ ≤ opMaxEigenvalue T := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hnorm : |μ| * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
    calc |μ| * ‖v‖ = ‖(μ : ℂ) • v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖T v‖ := by rw [← hv_mem]; rfl
      _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  exact (le_abs_self μ).trans (le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hv_ne))

/-- When $T : E \to_L E$ is compact and positive on a nontrivial Hilbert space,
`opMaxEigenvalue T` is an eigenvalue of `T`. -/
theorem hasEigenvalue_opMaxEigenvalue_of_compact_isPositive [Nontrivial E]
    {T : E →L[ℂ] E} (hT_pos : T.IsPositive) (hT_comp : IsCompactOperator T) :
    Module.End.HasEigenvalue T.toLinearMap (opMaxEigenvalue T : ℂ) := by
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hT_comp hT_pos.isSymmetric
  let μ : s → ℝ := fun i ↦ (nu i).re
  have hnu_eq (i : s) : nu i = (μ i : ℂ) :=
    (RCLike.conj_eq_iff_re.mp (hT_pos.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))).symm
  have hTe (i : s) : T (e i) = (μ i : ℂ) • e i := by
    rw [he_coe, ← hnu_eq i]; exact (hev i).apply_eq_smul
  have hμ_nonneg (i : s) : 0 ≤ μ i := by
    have hnn := hT_pos.re_inner_nonneg_right (e i)
    have h1 : ⟪e i, e i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
    rw [RCLike.re_to_complex, hTe i, inner_smul_right, h1, mul_one, Complex.ofReal_re] at hnn
    exact hnn
  by_cases hall : ∀ i : s, μ i = 0
  · have hT0 : T = 0 := HilbertBasis.ext_inner_apply e e fun _ j ↦ by
      rw [hTe j, hall j, Complex.ofReal_zero, zero_smul, inner_zero_right, zero_apply,
        inner_zero_right]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    rw [hT0, opMaxEigenvalue, norm_zero, Complex.ofReal_zero]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by simp, hv⟩
  · push Not at hall; obtain ⟨i₀, hi₀_ne⟩ := hall
    have hi₀_pos : 0 < μ i₀ := lt_of_le_of_ne (hμ_nonneg i₀) (Ne.symm hi₀_ne)
    have htend : Tendsto (fun i : s ↦ ‖T (e i)‖) Filter.cofinite (𝓝 0) :=
      e.orthonormal.tendsto_norm_apply_cofinite hT_comp
    have hnorm_e (i : s) : ‖T (e i)‖ = μ i := by
      rw [hTe i, norm_smul, e.orthonormal.1 i, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hμ_nonneg i)]
    simp_rw [hnorm_e] at htend
    have hfin : {i : s | μ i₀ ≤ μ i}.Finite := by
      have hev_lt := htend.eventually (gt_mem_nhds hi₀_pos)
      rw [Filter.eventually_cofinite] at hev_lt
      exact hev_lt.subset fun _ hi ↦ not_lt.mpr hi
    obtain ⟨m, hm_mem, hm_max⟩ := hfin.exists_maximalFor μ _ ⟨i₀, by simp⟩
    have hμ_le (i : s) : μ i ≤ μ m := by
      by_cases hi : μ i₀ ≤ μ i
      · exact le_of_not_gt fun hgt ↦ not_le_of_gt hgt (hm_max hi hgt.le)
      · exact (le_of_not_ge hi).trans hm_mem
    have hm_eig : Module.End.HasEigenvalue T.toLinearMap (μ m : ℂ) :=
      hnu_eq m ▸ Module.End.hasEigenvalue_of_hasEigenvector (hev m)
    have hle2 : opMaxEigenvalue T ≤ μ m := by
      rw [opMaxEigenvalue_le_iff_isPositive hT_pos]
      refine ContinuousLinearMap.isPositive_def'.mpr
        ⟨(isSelfAdjoint_real_smul_id (μ m)).sub hT_pos.isSelfAdjoint, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, re_sub_smul_id_inner, sub_nonneg]
      have hx_sum : HasSum (fun i : s ↦ ‖⟪e i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
        simpa [e.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (e.repr x)
      have hTx_sum : HasSum (fun i : s ↦ μ i * ‖⟪e i, x⟫_ℂ‖ ^ 2) (⟪x, T x⟫_ℂ).re := by
        have h1 := ((e.hasSum_repr x).mapL T).mapL ((innerSL ℂ x).restrictScalars ℝ)
        refine (h1.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun i ↦ ?_
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          innerSL_apply_apply, e.repr_apply_apply, map_smul, hTe i, inner_smul_right,
          Complex.reCLM_apply, smul_eq_mul]
        have hself : ⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ = ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm x (e i), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        symm
        calc (⟪e i, x⟫_ℂ * ((μ i : ℂ) * ⟪x, e i⟫_ℂ)).re
            = ((μ i : ℂ) * (⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ)).re := by ring_nf
          _ = μ i * ‖⟪e i, x⟫_ℂ‖ ^ 2 := by rw [hself, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← hTx_sum.tsum_eq, ← (hx_sum.mul_left (μ m)).tsum_eq]
      exact hTx_sum.summable.tsum_le_tsum
        (fun i ↦ mul_le_mul_of_nonneg_right (hμ_le i) (sq_nonneg _))
        (hx_sum.mul_left (μ m)).summable
    rwa [le_antisymm hle2 (eigenvalue_le_opMaxEigenvalue hm_eig)]

theorem opMaxEigenvalue_le_realTrace_of_isPositive {T : E →L[ℂ] E}
    (hT_pos : T.IsPositive) (hT_fin : T.nuclearENorm < ⊤) :
    opMaxEigenvalue T ≤ realTrace T := by
  by_cases hE : Nontrivial E
  · have hT_comp : IsCompactOperator T :=
      T.isCompactOperator_of_nuclearENorm_ne_top hT_fin.ne
    have hμ := hasEigenvalue_opMaxEigenvalue_of_compact_isPositive hT_pos hT_comp
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    let u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_norm]
    have hTu : T u = (opMaxEigenvalue T : ℂ) • u := by
      dsimp only [u]
      rw [map_smul, show T v = (opMaxEigenvalue T : ℂ) • v from hv_mem, smul_comm]
    have hu_inner : (⟪u, T u⟫_ℂ).re = opMaxEigenvalue T := by
      rw [hTu, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [hu_norm]
    have h0T : (0 : E →L[ℂ] E) ≤ T := T.nonneg_iff_isPositive.mpr hT_pos
    let S : E →L[ℂ] E := CFC.sqrt T
    have hS_sa : IsSelfAdjoint S :=
      (S.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
    have hSS : S ∘L S = T := CFC.sqrt_mul_sqrt_self T h0T
    have hTx_eq (x : E) : (⟪x, T x⟫_ℂ).re = ‖S x‖ ^ 2 := by
      rw [← hSS, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_sa,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    let b := (exists_hilbertBasis ℂ E).choose_spec.choose
    have hSu_sum : HasSum (fun i ↦ ‖⟪b i, S u⟫_ℂ‖ ^ 2) (‖S u‖ ^ 2) := by
      simpa [b.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr (S u))
    have hT_diag := T.hasSummableDiagonalTrace_of_mem_traceClass (mem_traceClass_of_lt_top hT_fin) b
    have hT_re_sum : Summable (fun i ↦ (⟪b i, T (b i)⟫_ℂ).re) := Complex.reCLM.summable hT_diag
    have hS_sq_sum : Summable (fun i ↦ ‖S (b i)‖ ^ 2) := hT_re_sum.congr fun i ↦ hTx_eq (b i)
    have hterm_le (i : (exists_hilbertBasis ℂ E).choose) :
        ‖⟪b i, S u⟫_ℂ‖ ^ 2 ≤ ‖S (b i)‖ ^ 2 := by
      have h1 : ⟪b i, S u⟫_ℂ = ⟪S (b i), u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_sa]
      rw [h1]
      calc ‖⟪S (b i), u⟫_ℂ‖ ^ 2
          ≤ (‖S (b i)‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (S (b i)) u) 2
        _ = ‖S (b i)‖ ^ 2 := by rw [hu_norm, mul_one]
    calc opMaxEigenvalue T
        = (⟪u, T u⟫_ℂ).re := hu_inner.symm
      _ = ‖S u‖ ^ 2 := hTx_eq u
      _ = ∑' i, ‖⟪b i, S u⟫_ℂ‖ ^ 2 := hSu_sum.tsum_eq.symm
      _ ≤ ∑' i, ‖S (b i)‖ ^ 2 := hSu_sum.summable.tsum_le_tsum hterm_le hS_sq_sum
      _ = ∑' i, (⟪b i, T (b i)⟫_ℂ).re := tsum_congr fun i ↦ (hTx_eq (b i)).symm
      _ = realTrace T := (realTrace_eq_tsum_hilbertBasis hT_fin b).symm
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hT0 : T = 0 := Subsingleton.elim T 0
    simp [hT0, opMaxEigenvalue]

/-! #### Section 4.1 properties (i)–(v) -/

theorem isPositive_conj_selfAdjoint {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : B.IsPositive) : (A ∘L B ∘L A).IsPositive := by
  have h := hB.adjoint_conj A; rwa [ContinuousLinearMap.isSelfAdjoint_iff'.mp hA] at h

theorem realTrace_comp_nonneg {A B : E →L[ℂ] E} (hA_pos : A.IsPositive)
    (hB_pos : B.IsPositive) (hA_fin : A.nuclearENorm < ⊤) :
    (A ∘L B).nuclearENorm < ⊤ ∧ (B ∘L A).nuclearENorm < ⊤ ∧ 0 ≤ realTrace (A ∘L B) := by
  have hAB_fin : (A ∘L B).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ E) A B
    rw [ContinuousLinearMap.id_comp] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hA_fin) eNorm_lt_top)
  have hBA_fin : (B ∘L A).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ E)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA_fin) (by simp))
  refine ⟨hAB_fin, hBA_fin, ?_⟩
  have h0B : (0 : E →L[ℂ] E) ≤ B := B.nonneg_iff_isPositive.mpr hB_pos
  let S : E →L[ℂ] E := CFC.sqrt B
  have hS_sa : IsSelfAdjoint S :=
    (S.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint
  have hSS : S ∘L S = B := CFC.sqrt_mul_sqrt_self B h0B
  have hAS_fin : (A ∘L S).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ E) A S
    rw [ContinuousLinearMap.id_comp] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hA_fin) eNorm_lt_top)
  have hSAS_fin : (S ∘L (A ∘L S)).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le S (A ∘L S) (ContinuousLinearMap.id ℂ E)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hAS_fin) (by simp))
  have hcyc : realTrace (A ∘L B) = realTrace (S ∘L (A ∘L S)) := by
    rw [← hSS, ← ContinuousLinearMap.comp_assoc, realTrace_comp_comm hAS_fin S]
  let b := (exists_hilbertBasis ℂ E).choose_spec.choose
  rw [hcyc, realTrace_eq_tsum_hilbertBasis hSAS_fin b]
  refine tsum_nonneg fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_sa]
  simpa [RCLike.re_to_complex] using hA_pos.re_inner_nonneg_right (S (b i))

theorem realTrace_comp_pos_of_ne_zero {J B : E →L[ℂ] E} (hJ : IsTraceClassPosDef J)
    (hB_pos : B.IsPositive) (hB_ne : B ≠ 0) : 0 < realTrace (J ∘L B) := by
  have h0B : (0 : E →L[ℂ] E) ≤ B := B.nonneg_iff_isPositive.mpr hB_pos
  let S : E →L[ℂ] E := CFC.sqrt B
  have hS_pos : S.IsPositive := S.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)
  have hSS : S ∘L S = B := CFC.sqrt_mul_sqrt_self B h0B
  have hS_ne : S ≠ 0 := fun h0 ↦ hB_ne (by rw [← hSS, h0, ContinuousLinearMap.zero_comp])
  let b := (exists_hilbertBasis ℂ E).choose_spec.choose
  have hex_i : ∃ i, S (b i) ≠ 0 := by
    by_contra! hall
    exact hS_ne (HilbertBasis.ext_inner_apply b b fun _ j ↦ by simp [hall j])
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hJS_fin : (J ∘L S).nuclearENorm < ⊤ :=
    (realTrace_comp_nonneg hJ.isPositive hS_pos hJ.nuclearENorm_lt_top).1
  have hSJS_fin : (S ∘L (J ∘L S)).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le S (J ∘L S) (ContinuousLinearMap.id ℂ E)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hJS_fin) (by simp))
  have hcyc : realTrace (J ∘L B) = realTrace (S ∘L (J ∘L S)) := by
    rw [← hSS, ← ContinuousLinearMap.comp_assoc, realTrace_comp_comm hJS_fin S]
  rw [hcyc, realTrace_eq_tsum_hilbertBasis hSJS_fin b]
  have hsum : Summable fun i ↦ (⟪b i, (S ∘L (J ∘L S)) (b i)⟫_ℂ).re :=
    Complex.reCLM.summable ((S ∘L (J ∘L S)).hasSummableDiagonalTrace_of_mem_traceClass
      (mem_traceClass_of_lt_top hSJS_fin) b)
  have hterm_eq (i : (exists_hilbertBasis ℂ E).choose) :
      (⟪b i, (S ∘L (J ∘L S)) (b i)⟫_ℂ).re = (⟪S (b i), J (S (b i))⟫_ℂ).re := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_pos.isSelfAdjoint]
  have hterm_nn (i : (exists_hilbertBasis ℂ E).choose) :
      0 ≤ (⟪b i, (S ∘L (J ∘L S)) (b i)⟫_ℂ).re := by
    rw [hterm_eq i]; simpa [RCLike.re_to_complex] using hJ.isPositive.re_inner_nonneg_right _
  exact lt_of_lt_of_le (hterm_eq i₀ ▸ hJ.re_inner_pos hi₀) (hsum.le_tsum i₀ fun i _ ↦ hterm_nn i)

theorem realTrace_comp_pos [Nontrivial E] {J B : E →L[ℂ] E} (hJ : IsTraceClassPosDef J)
    (hB : IsCoercivePos B) : 0 < realTrace (J ∘L B) := by
  refine realTrace_comp_pos_of_ne_zero hJ hB.isPositive fun hB0 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E); obtain ⟨_, c, hc, hbound⟩ := hB
  have hpos : 0 < c * ‖x‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hle := hbound x; simp [hB0] at hle; linarith

/-- Upper-potential Loewner bound $B - \mathrm{Tr}(J B^{-1})^{-1} J \succcurlyeq 0$. -/
theorem isPositive_sub_inv_realTrace_comp_opInv {J B : E →L[ℂ] E}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B) :
    (B - (((realTrace (J ∘L opInv B))⁻¹ : ℝ) : ℂ) • J).IsPositive := by
  set ψ : ℝ := realTrace (J ∘L opInv B)
  have hψ_nn : 0 ≤ ψ := (realTrace_comp_nonneg hJ_pos hB.opInv.isPositive hJ_fin).2.2
  rcases eq_or_lt_of_le hψ_nn with hψ0 | hψ_pos
  · rw [← hψ0, _root_.inv_zero, Complex.ofReal_zero, zero_smul, sub_zero]; exact hB.isPositive
  · let uB : (E →L[ℂ] E)ˣ := hB.isUnit.unit
    have huB_inv : (↑(uB⁻¹) : E →L[ℂ] E) = opInv B := by unfold opInv; rw [dite_eq_left hB]
    have h0a : (0 : E →L[ℂ] E) ≤ ((ψ⁻¹ : ℝ) : ℂ) • J :=
      (((ψ⁻¹ : ℝ) : ℂ) • J).nonneg_iff_isPositive.mpr
        (hJ_pos.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_pos.mpr hψ_pos).le))
    have h0B : (0 : E →L[ℂ] E) ≤ (uB : E →L[ℂ] E) := B.nonneg_iff_isPositive.mpr hB.isPositive
    rw [← ContinuousLinearMap.nonneg_iff_isPositive, sub_nonneg]
    change ((ψ⁻¹ : ℝ) : ℂ) • J ≤ (uB : E →L[ℂ] E)
    rw [le_iff_norm_sqrt_mul_sqrt_inv (((ψ⁻¹ : ℝ) : ℂ) • J) uB h0a h0B, huB_inv]
    set X : E →L[ℂ] E := CFC.sqrt (((ψ⁻¹ : ℝ) : ℂ) • J) * CFC.sqrt (opInv B)
    rw [← sq_le_one_iff₀ (norm_nonneg X), sq, ← CStarRing.norm_star_mul_self]
    have hstarX : star X * X =
        ((ψ⁻¹ : ℝ) : ℂ) • (CFC.sqrt (opInv B) ∘L J ∘L CFC.sqrt (opInv B)) := by
      dsimp only [X]
      rw [star_mul, (CFC.sqrt_nonneg _).star_eq, (CFC.sqrt_nonneg _).star_eq, ← mul_assoc,
        mul_assoc (CFC.sqrt (opInv B)) (CFC.sqrt (((ψ⁻¹ : ℝ) : ℂ) • J)),
        CFC.sqrt_mul_sqrt_self _ h0a, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; rfl
    rw [hstarX, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hψ_pos).le]
    set Whalf : E →L[ℂ] E := CFC.sqrt (opInv B)
    have h0W : (0 : E →L[ℂ] E) ≤ opInv B := (opInv B).nonneg_iff_isPositive.mpr hB.opInv.isPositive
    have hW_pos : Whalf.IsPositive := Whalf.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
    have hM_pos : (Whalf ∘L J ∘L Whalf).IsPositive :=
      isPositive_conj_selfAdjoint hW_pos.isSelfAdjoint hJ_pos
    have hM_fin : (Whalf ∘L J ∘L Whalf).nuclearENorm < ⊤ :=
      (ContinuousLinearMap.nuclearENorm_comp_comp_le Whalf J Whalf).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hJ_fin) eNorm_lt_top)
    have hJW_fin : (J ∘L Whalf).nuclearENorm < ⊤ :=
      (realTrace_comp_nonneg hJ_pos hW_pos hJ_fin).1
    have hM_tr : realTrace (Whalf ∘L J ∘L Whalf) = ψ := by
      have hassoc : Whalf ∘L J ∘L Whalf = Whalf ∘L (J ∘L Whalf) := rfl
      rw [hassoc, realTrace_comp_comm hJW_fin Whalf, ContinuousLinearMap.comp_assoc]
      have hWW : Whalf ∘L Whalf = opInv B := CFC.sqrt_mul_sqrt_self (opInv B) h0W
      rw [hWW]
    have hnorm_le : ‖Whalf ∘L J ∘L Whalf‖ ≤ ψ :=
      hM_tr ▸ opMaxEigenvalue_le_realTrace_of_isPositive hM_pos hM_fin
    exact (mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hψ_pos).le).trans_eq
      (inv_mul_cancel₀ hψ_pos.ne')

/-- Hilbert-space Sherman–Morrison formula for coercive positive operators. -/
theorem hilbert_sherman_morrison {A : E →L[ℂ] E} (hA : IsCoercivePos A) (u : E) {w : ℝ}
    (hw : 0 < 1 + w * (⟪u, opInv A u⟫_ℂ).re) :
    IsCoercivePos (A + (w : ℂ) • InnerProductSpace.rankOne ℂ u u) ∧
      opInv (A + (w : ℂ) • InnerProductSpace.rankOne ℂ u u) =
        opInv A - ((w / (1 + w * (⟪u, opInv A u⟫_ℂ).re) : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (opInv A u) (opInv A u) := by
  set α : ℝ := (⟪u, opInv A u⟫_ℂ).re; set γ : ℝ := 1 + w * α
  set A' : E →L[ℂ] E := A + (w : ℂ) • InnerProductSpace.rankOne ℂ u u
  have hAinv : IsCoercivePos (opInv A) := hA.opInv
  have hr1_sa (v : E) : IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext x; refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
      mul_comm]
  have hA'_coercive : IsCoercivePos A' := by
    obtain ⟨hSA, c, hc, hbound⟩ := hA
    have hA_cp : IsCoercivePos A := ⟨hSA, c, hc, hbound⟩
    have hSA' : IsSelfAdjoint A' :=
      hSA.add (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hr1_sa u))
    have h0A : (0 : E →L[ℂ] E) ≤ A := A.nonneg_iff_isPositive.mpr hA_cp.isPositive
    let S : E →L[ℂ] E := CFC.sqrt A
    have hS_sa : IsSelfAdjoint S := (S.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
    have hSS : S ∘L S = A := CFC.sqrt_mul_sqrt_self A h0A
    have hS_sq (z : E) : ‖S z‖ ^ 2 = (⟪z, A z⟫_ℂ).re := by
      have hns : (‖S z‖ ^ 2 : ℝ) = (⟪S z, S z⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hns, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_sa, ← ContinuousLinearMap.comp_apply, hSS]
    have hcs_u (x : E) : ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ α * (⟪x, A x⟫_ℂ).re := by
      let y : E := opInv A u; have hAy : A y = u := apply_opInv_apply hA_cp u
      have hux : ⟪u, x⟫_ℂ = ⟪S y, S x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_sa, ← ContinuousLinearMap.comp_apply,
          hSS, hAy]
      have hα_eq : α = ‖S y‖ ^ 2 := by
        dsimp only [α]; rw [hS_sq y, hAy]
        change RCLike.re ⟪u, y⟫_ℂ = RCLike.re ⟪y, u⟫_ℂ; exact inner_re_symm u y
      rw [hux, hα_eq, ← hS_sq x, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (S y) (S x)) 2
    refine ⟨hSA', c * min 1 γ, mul_pos hc (lt_min zero_lt_one hw), fun x ↦ ?_⟩
    have hquad : (⟪x, A' x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re + w * ‖⟪u, x⟫_ℂ‖ ^ 2 := by
      dsimp only [A']
      rw [add_apply, inner_add_right, Complex.add_re, smul_apply,
        InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
        ← inner_conj_symm x u, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hquad]
    rcases le_or_gt 0 w with hw0 | hw_neg
    · calc c * min 1 γ * ‖x‖ ^ 2
          ≤ c * 1 * ‖x‖ ^ 2 := by gcongr; exact min_le_left 1 γ
        _ ≤ (⟪x, A x⟫_ℂ).re := by simpa using hbound x
        _ ≤ (⟪x, A x⟫_ℂ).re + w * ‖⟪u, x⟫_ℂ‖ ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg hw0 (sq_nonneg _))
    · have hw_cs : w * (α * (⟪x, A x⟫_ℂ).re) ≤ w * ‖⟪u, x⟫_ℂ‖ ^ 2 :=
        mul_le_mul_of_nonpos_left (hcs_u x) hw_neg.le
      calc c * min 1 γ * ‖x‖ ^ 2
          ≤ c * γ * ‖x‖ ^ 2 := by gcongr; exact min_le_right 1 γ
        _ = γ * (c * ‖x‖ ^ 2) := by ring
        _ ≤ γ * (⟪x, A x⟫_ℂ).re := mul_le_mul_of_nonneg_left (hbound x) hw.le
        _ = (⟪x, A x⟫_ℂ).re + w * (α * (⟪x, A x⟫_ℂ).re) := by dsimp only [γ]; ring
        _ ≤ (⟪x, A x⟫_ℂ).re + w * ‖⟪u, x⟫_ℂ‖ ^ 2 := add_le_add_right hw_cs _
  refine ⟨hA'_coercive, ?_⟩
  set N : E →L[ℂ] E :=
    opInv A - ((w / γ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (opInv A u) (opInv A u)
  have hα_c : ⟪u, opInv A u⟫_ℂ = (α : ℂ) := by
    have hsym : ⟪opInv A u, u⟫_ℂ = ⟪u, opInv A u⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAinv.isSelfAdjoint) u u
    exact (RCLike.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans hsym)).symm
  have hcomp_id : A' ∘L N = ContinuousLinearMap.id ℂ E := by
    ext x
    simp only [A', N, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul, InnerProductSpace.rankOne_apply,
      apply_opInv_apply hA]
    have hsym_x : ⟪u, opInv A x⟫_ℂ = ⟪opInv A u, x⟫_ℂ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAinv.isSelfAdjoint) u x).symm
    rw [hsym_x, hα_c, smul_add, smul_add]; simp only [smul_smul]
    have hscalar :
        (w : ℂ) * ⟪opInv A u, x⟫_ℂ -
          (((w / γ : ℝ) : ℂ) * ⟪opInv A u, x⟫_ℂ +
            ((w / γ : ℝ) : ℂ) * (⟪opInv A u, x⟫_ℂ * ((w : ℂ) * (α : ℂ)))) = 0 := by
      have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      have hγ_def : (γ : ℂ) = 1 + (w : ℂ) * (α : ℂ) := by push_cast [γ]; rfl
      push_cast; field_simp [hγ0]; rw [hγ_def]; ring
    rw [← add_smul, add_sub_assoc, ← sub_smul, hscalar, zero_smul, add_zero]
  calc opInv A'
      = opInv A' ∘L (A' ∘L N) := by rw [hcomp_id, ContinuousLinearMap.comp_id]
    _ = (opInv A' ∘L A') ∘L N := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = N := by rw [opInv_comp hA'_coercive, ContinuousLinearMap.id_comp]

@[simp]
theorem realTrace_rankOne (u v : E) :
    realTrace (InnerProductSpace.rankOne ℂ u v) = (⟪v, u⟫_ℂ).re := by
  rw [realTrace, ContinuousLinearMap.operatorTrace_rankOne]

theorem realTrace_comp_rankOne (M : E →L[ℂ] E) (u v : E) :
    realTrace (M ∘L InnerProductSpace.rankOne ℂ u v) = (⟪v, M u⟫_ℂ).re := by
  rw [InnerProductSpace.comp_rankOne, realTrace_rankOne]

theorem sq_abs_realTrace_comp_le_of_isHilbertSchmidt {A B : E →L[ℂ] E}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hA_hs : A.IsHilbertSchmidt) (hB_hs : B.IsHilbertSchmidt) :
    |realTrace (A ∘L B)| ^ 2 ≤ realTrace (A ∘L A) * realTrace (B ∘L B) := by
  have hadjA : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.isSelfAdjoint_iff'.mp hA_sa
  have hadjB : ContinuousLinearMap.adjoint B = B := ContinuousLinearMap.isSelfAdjoint_iff'.mp hB_sa
  have htrAB : (A ∘L B).operatorTrace = A.hilbertSchmidtInner B := by
    nth_rw 1 [← hadjA]; exact ContinuousLinearMap.operatorTrace_adjoint_comp A B
  have htr_self (X : E →L[ℂ] E) (hX : ContinuousLinearMap.adjoint X = X) :
      realTrace (X ∘L X) = X.hilbertSchmidtNorm ^ 2 := by
    rw [realTrace]
    have hx : (X ∘L X).operatorTrace = X.hilbertSchmidtInner X := by
      nth_rw 1 [← hX]; exact ContinuousLinearMap.operatorTrace_adjoint_comp X X
    rw [hx, ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]; norm_cast
  have hcs : |realTrace (A ∘L B)| ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
    rw [realTrace, htrAB]
    exact (Complex.abs_re_le_norm _).trans
      (ContinuousLinearMap.norm_hilbertSchmidtInner_le hA_hs hB_hs)
  calc |realTrace (A ∘L B)| ^ 2
      ≤ (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = realTrace (A ∘L A) * realTrace (B ∘L B) := by
        rw [mul_pow, htr_self A hadjA, htr_self B hadjB]

theorem isHilbertSchmidt_of_nuclearENorm_lt_top {T : E →L[ℂ] E} (hT : T.nuclearENorm < ⊤) :
    T.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, _, hT_eq, -⟩ :=
    T.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_traceClass_of_lt_top hT)
  exact hT_eq ▸ hS₁.comp_left (ContinuousLinearMap.adjoint S₂)

theorem sq_abs_realTrace_comp_le {A B : E →L[ℂ] E}
    (hA_pos : A.IsPositive) (hB_pos : B.IsPositive)
    (hA_fin : A.nuclearENorm < ⊤) (hB_fin : B.nuclearENorm < ⊤) :
    |realTrace (A ∘L B)| ^ 2 ≤ realTrace (A ∘L A) * realTrace (B ∘L B) :=
  sq_abs_realTrace_comp_le_of_isHilbertSchmidt hA_pos.isSelfAdjoint hB_pos.isSelfAdjoint
    (isHilbertSchmidt_of_nuclearENorm_lt_top hA_fin)
    (isHilbertSchmidt_of_nuclearENorm_lt_top hB_fin)

end HilbertSpaceOperators

/-! ### Part 3: Feature evaluation `evalEll2`, `gramOperator`, and `discreteGramOperator` -/

section GramAndDiscreteGramOperators

/-- Evaluation vector $b(x) = (b_k(x))_{k \in \mathbb{I}} \in \ell_2(\mathbb{I})$. -/
noncomputable def evalEll2 {D 𝕀 : Type*} (b : 𝕀 → D → ℂ) (x : D) : Ell2 𝕀 :=
  have := Classical.propDecidable
  if h : Memℓp (fun k : 𝕀 ↦ b k x) 2 then ⟨fun k : 𝕀 ↦ b k x, h⟩ else 0

theorem evalEll2_def {D 𝕀 : Type*} (b : 𝕀 → D → ℂ) (x : D) :
    evalEll2 b x =
      let _ := Classical.propDecidable
      if h : Memℓp (fun k : 𝕀 ↦ b k x) 2 then ⟨fun k : 𝕀 ↦ b k x, h⟩ else 0 := by rfl

@[simp, grind =]
theorem evalEll2_of_memℓp {D 𝕀 : Type*} {b : 𝕀 → D → ℂ} {x : D}
    (h : Memℓp (fun k : 𝕀 ↦ b k x) 2) : evalEll2 b x = ⟨fun k : 𝕀 ↦ b k x, h⟩ := by
  unfold evalEll2; rw [dite_eq_left h]

theorem evalEll2_apply_of_memℓp {D 𝕀 : Type*} {b : 𝕀 → D → ℂ} {x : D}
    (h : Memℓp (fun k : 𝕀 ↦ b k x) 2) (k : 𝕀) : (evalEll2 b x : 𝕀 → ℂ) k = b k x := by
  simp [evalEll2_of_memℓp h]

theorem norm_sq_evalEll2_of_memℓp {D 𝕀 : Type*} {b : 𝕀 → D → ℂ} {x : D}
    (h : Memℓp (fun k : 𝕀 ↦ b k x) 2) : ‖evalEll2 b x‖ ^ 2 = ∑' k : 𝕀, ‖b k x‖ ^ 2 := by
  simpa [evalEll2_of_memℓp h] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (⟨fun k ↦ b k x, h⟩ : Ell2 𝕀)

/-- Tonelli/Fubini square-summability and norm-integral identity for `evalEll2`. -/
theorem ae_memℓp_and_integral_norm_sq_evalEll2 {D 𝕀 : Type*} [MeasurableSpace D] [Countable 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    (∀ᵐ x ∂μ, Memℓp (fun k : 𝕀 ↦ b k x) 2) ∧
      Integrable (fun x ↦ ‖evalEll2 b x‖ ^ 2) μ ∧
      (∫ x, ‖evalEll2 b x‖ ^ 2 ∂μ) = ∑' k : 𝕀, ∫ x, ‖b k x‖ ^ 2 ∂μ := by
  have hint (k : 𝕀) : Integrable (fun x ↦ ‖b k x‖ ^ 2) μ :=
    (hb k).integrable_norm_pow (by norm_num)
  have hmeas_e (k : 𝕀) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖b k x‖ ^ 2)) μ :=
    (hint k).1.aemeasurable.ennreal_ofReal
  have hlint : (∫⁻ x, ∑' k : 𝕀, ENNReal.ofReal (‖b k x‖ ^ 2) ∂μ) < ⊤ := by
    rw [lintegral_tsum hmeas_e]
    have heq (k : 𝕀) :
        (∫⁻ x, ENNReal.ofReal (‖b k x‖ ^ 2) ∂μ) = ENNReal.ofReal (∫ x, ‖b k x‖ ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hint k) (.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂μ, (∑' k : 𝕀, ENNReal.ofReal (‖b k x‖ ^ 2)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_e) hlint.ne
  have hae_mem : ∀ᵐ x ∂μ, Memℓp (fun k : 𝕀 ↦ b k x) 2 := by
    filter_upwards [hae_lt] with x hx; rw [memℓp_gen_iff (by norm_num)]
    have hnn : Summable fun k : 𝕀 ↦ (‖b k x‖ ^ 2).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    refine (NNReal.summable_coe.mpr hnn).congr fun k ↦ ?_
    rw [Real.coe_toNNReal _ (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two]
  have hae_eq : (fun x ↦ ∑' k : 𝕀, ‖b k x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖evalEll2 b x‖ ^ 2 := by
    filter_upwards [hae_mem] with x hx using (norm_sq_evalEll2_of_memℓp hx).symm
  have hsum_norm : Summable fun k : 𝕀 ↦ ∫ x, ‖‖b k x‖ ^ 2‖ ∂μ :=
    hsum.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦
      (Real.norm_of_nonneg (sq_nonneg ‖b k x‖)).symm)
  have htsum_int : Integrable (fun x ↦ ∑' k : 𝕀, ‖b k x‖ ^ 2) μ := by
    have hae_toReal : (fun x ↦ (∑' k : 𝕀, ENNReal.ofReal (‖b k x‖ ^ 2)).toReal) =ᵐ[μ]
        fun x ↦ ∑' k : 𝕀, ‖b k x‖ ^ 2 := by
      filter_upwards [hae_mem] with x hx
      have hsx : Summable fun k : 𝕀 ↦ ‖b k x‖ ^ 2 := by
        simpa using (memℓp_gen_iff (by norm_num)).mp hx
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsx,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
    have hmeas_sum : AEStronglyMeasurable (fun x ↦ ∑' k : 𝕀, ‖b k x‖ ^ 2) μ :=
      ((AEMeasurable.tsum hmeas_e).ennreal_toReal.aestronglyMeasurable).congr hae_toReal
    refine ⟨hmeas_sum, lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlint⟩
    rw [Real.eNorm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    by_cases hs : Summable fun k : 𝕀 ↦ ‖b k x‖ ^ 2
    · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]
    · simp [tsum_eq_zero_of_not_summable hs]
  exact ⟨hae_mem, htsum_int.congr hae_eq,
    (integral_congr_ae hae_eq.symm).trans
      (integral_tsum_of_summable_integral_norm hint hsum_norm).symm⟩

private lemma memLp_star_comp {D : Type*} [MeasurableSpace D] {μ : Measure D} {f : D → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x ↦ star (f x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ star (f x)) μ :=
    RCLike.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [MemLp, eLpNorm_congr_norm_ae hm hf.aestronglyMeasurable (.of_forall fun x ↦ norm_star (f x))]
  exact hf

private lemma norm_sq_toLp_C {D : Type*} [MeasurableSpace D] {μ : Measure D} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h1 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def]
  have heq : (∫ x, ⟪u x, u x⟫_ℂ ∂μ) = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq])
  have hre : (∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [heq, hre, Complex.ofReal_re]

private lemma norm_sq_toLp_star {D : Type*} [MeasurableSpace D] {μ : Measure D} {f : D → ℂ}
    (hf : MemLp f 2 μ) :
    ‖(memLp_star_comp hf).toLp (fun x ↦ star (f x))‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_toLp_C]; refine integral_congr_ae ?_
  filter_upwards [(memLp_star_comp hf).coeFn_toLp] with x hx; rw [hx, norm_star]

private lemma memℓp_toLp_star {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    Memℓp (fun k ↦ (memLp_star_comp (hb k)).toLp (fun x ↦ star (b k x))) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact hsum.congr fun k ↦ by rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_toLp_star (hb k)]

private noncomputable def gramSynthesisCLM {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) : Ell2 𝕀 →L[ℂ] Lp ℂ 2 μ :=
  (ell2Basis 𝕀).columnOperator
    ⟨fun k ↦ (memLp_star_comp (hb k)).toLp (fun x ↦ star (b k x)), memℓp_toLp_star hb hsum⟩

private lemma gramSynthesisCLM_isHilbertSchmidt {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    (gramSynthesisCLM hb hsum).IsHilbertSchmidt := by
  rw [(gramSynthesisCLM hb hsum).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (ell2Basis 𝕀)]
  simp [gramSynthesisCLM]

/-- The $L_2(\mu)$ Gram operator $J = \int_D b(x) b(x)^* \, d\mu(x)$ on $\ell_2(\mathbb{I})$. -/
noncomputable def gramOperator {D 𝕀 : Type*} [MeasurableSpace D] (μ : Measure D)
    (b : 𝕀 → D → ℂ) : Ell2 𝕀 →L[ℂ] Ell2 𝕀 :=
  have := Classical.propDecidable
  if h : (∃ _ : ∀ k : 𝕀, MemLp (b k) 2 μ, Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) then
    ContinuousLinearMap.adjoint (gramSynthesisCLM h.choose h.choose_spec) ∘L
      gramSynthesisCLM h.choose h.choose_spec
  else 0

private lemma gramOperator_eq_adjoint_comp {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    gramOperator μ b =
      ContinuousLinearMap.adjoint (gramSynthesisCLM hb hsum) ∘L gramSynthesisCLM hb hsum := by
  unfold gramOperator; rw [dite_eq_left ⟨hb, hsum⟩]

theorem isPositive_gramOperator {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    (gramOperator μ b).IsPositive := by
  rw [gramOperator_eq_adjoint_comp hb hsum]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem nuclearENorm_gramOperator_lt_top {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    (gramOperator μ b).nuclearENorm < ⊤ := by
  rw [gramOperator_eq_adjoint_comp hb hsum]
  exact (gramSynthesisCLM_isHilbertSchmidt hb hsum).nuclearENorm_adjoint_comp_lt_top
    (gramSynthesisCLM_isHilbertSchmidt hb hsum)

theorem isCompactOperator_gramOperator {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    IsCompactOperator (gramOperator μ b) :=
  (gramOperator μ b).isCompactOperator_of_nuclearENorm_ne_top
    (nuclearENorm_gramOperator_lt_top hb hsum).ne

theorem realTrace_gramOperator {D 𝕀 : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    realTrace (gramOperator μ b) = ∑' k : 𝕀, ∫ x, ‖b k x‖ ^ 2 ∂μ := by
  rw [realTrace_eq_tsum_hilbertBasis (nuclearENorm_gramOperator_lt_top hb hsum) (ell2Basis 𝕀)]
  refine tsum_congr fun k ↦ ?_
  rw [gramOperator_eq_adjoint_comp hb hsum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change (⟪(ell2Basis 𝕀).columnOperator _ (ell2Basis 𝕀 k),
    (ell2Basis 𝕀).columnOperator _ (ell2Basis 𝕀 k)⟫_ℂ).re = _
  rw [(ell2Basis 𝕀).columnOperator_apply_self, inner_self_eq_norm_sq_to_K]
  dsimp only; rw [← norm_sq_toLp_star (hb k)]
  simp [Complex.mul_re, sq]

theorem inner_single_gramOperator_single {D 𝕀 : Type*} [MeasurableSpace D] [DecidableEq 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) (j k : 𝕀) :
    ⟪lp.single 2 j (1 : ℂ), gramOperator μ b (lp.single 2 k (1 : ℂ))⟫_ℂ =
      ∫ x, b j x * star (b k x) ∂μ := by
  rw [← ell2Basis_apply j, ← ell2Basis_apply k, gramOperator_eq_adjoint_comp hb hsum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪(ell2Basis 𝕀).columnOperator _ (ell2Basis 𝕀 j),
    (ell2Basis 𝕀).columnOperator _ (ell2Basis 𝕀 k)⟫_ℂ = _
  rw [(ell2Basis 𝕀).columnOperator_apply_self, (ell2Basis 𝕀).columnOperator_apply_self,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_star_comp (hb j)).coeFn_toLp,
    (memLp_star_comp (hb k)).coeFn_toLp] with x hxj hxk
  rw [hxj, hxk, RCLike.inner_apply]; simp [mul_comm]

private lemma inner_ell2Basis {𝕀 : Type*} (k : 𝕀) (w : Ell2 𝕀) :
    ⟪ell2Basis 𝕀 k, w⟫_ℂ = (w : 𝕀 → ℂ) k :=
  ((ell2Basis 𝕀).repr_apply_apply w k).symm

private lemma gramSynthesisCLM_coeFn_ae {D 𝕀 : Type*} [MeasurableSpace D] [Countable 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) (v : Ell2 𝕀) :
    (gramSynthesisCLM hb hsum v : D → ℂ) =ᵐ[μ] fun x ↦ ⟪evalEll2 b x, v⟫_ℂ := by
  let f : ℓ²(𝕀, Lp ℂ 2 μ) :=
    ⟨fun k ↦ (memLp_star_comp (hb k)).toLp (fun x ↦ star (b k x)), memℓp_toLp_star hb hsum⟩
  have hSv : gramSynthesisCLM hb hsum v = ∑' k : 𝕀, ⟪ell2Basis 𝕀 k, v⟫_ℂ • f k :=
    (ell2Basis 𝕀).columnOperator_apply f v
  have hsv : Summable fun k : 𝕀 ↦ ‖⟪ell2Basis 𝕀 k, v⟫_ℂ‖ ^ 2 := by
    have hv2 : Summable fun k : 𝕀 ↦ ‖(v : 𝕀 → ℂ) k‖ ^ 2 := by
      simpa using (memℓp_gen_iff (by norm_num)).mp v.2
    exact hv2.congr fun k ↦ by rw [inner_ell2Basis]
  have hsf : Summable fun k : 𝕀 ↦ ‖f k‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num)).mp f.2
  have hprod : Summable fun k : 𝕀 ↦ ‖⟪ell2Basis 𝕀 k, v⟫_ℂ • f k‖ := by
    refine (hsv.add hsf).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_smul]; nlinarith [sq_nonneg (‖⟪ell2Basis 𝕀 k, v⟫_ℂ‖ - ‖f k‖)]
  have henorm : (∑' k : 𝕀, ‖⟪ell2Basis 𝕀 k, v⟫_ℂ • f k‖ₑ) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp (hprod.congr fun _ ↦ rfl))
  have hae_smul : ∀ᵐ x ∂μ, ∀ k : 𝕀,
      ((⟪ell2Basis 𝕀 k, v⟫_ℂ • f k : Lp ℂ 2 μ) : D → ℂ) x = (v : 𝕀 → ℂ) k * star (b k x) := by
    rw [ae_all_iff]; intro k
    filter_upwards [Lp.coeFn_smul ⟪ell2Basis 𝕀 k, v⟫_ℂ (f k),
      (memLp_star_comp (hb k)).coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, inner_ell2Basis, hx2]
  obtain ⟨hae_mem, -, -⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
  rw [hSv]
  filter_upwards [Lp.coeFn_tsum henorm, hae_smul, hae_mem] with x hx_tsum hx_smul hx_mem
  rw [hx_tsum, ← ((ell2Basis 𝕀).hasSum_inner_mul_inner (evalEll2 b x) v).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [hx_smul k, inner_ell2Basis, ← inner_conj_symm (evalEll2 b x) (ell2Basis 𝕀 k),
    inner_ell2Basis, evalEll2_apply_of_memℓp hx_mem k, RCLike.star_def, mul_comm]

theorem re_inner_gramOperator_eq_integral {D 𝕀 : Type*} [MeasurableSpace D] [Countable 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) (v : Ell2 𝕀) :
    (⟪v, gramOperator μ b v⟫_ℂ).re = ∫ x, ‖⟪evalEll2 b x, v⟫_ℂ‖ ^ 2 ∂μ := by
  let S := gramSynthesisCLM hb hsum
  rw [gramOperator_eq_adjoint_comp hb hsum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have heq : (∫ x, ⟪S v x, S v x⟫_ℂ ∂μ) = ∫ x, ((‖⟪evalEll2 b x, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [gramSynthesisCLM_coeFn_ae hb hsum v] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : (∫ x, ((‖⟪evalEll2 b x, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ x, ‖⟪evalEll2 b x, v⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [heq, hre, Complex.ofReal_re]

theorem isTraceClassPosDef_gramOperator_iff {D 𝕀 : Type*} [MeasurableSpace D] [Countable 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    IsTraceClassPosDef (gramOperator μ b) ↔
      ∀ v : Ell2 𝕀, v ≠ 0 → 0 < ∫ x, ‖⟪evalEll2 b x, v⟫_ℂ‖ ^ 2 ∂μ := by
  rw [isTraceClassPosDef_iff]
  refine ⟨fun ⟨_, _, hpos⟩ v hv ↦ re_inner_gramOperator_eq_integral hb hsum v ▸ hpos v hv,
    fun h ↦ ⟨isPositive_gramOperator hb hsum, nuclearENorm_gramOperator_lt_top hb hsum,
      fun v hv ↦ (re_inner_gramOperator_eq_integral hb hsum v).symm ▸ h v hv⟩⟩

/-- Integral-of-quadratic-form trace identity on `Ell2 𝕀`:
$\int_D \mathrm{Re}\langle b(x), M b(x) \rangle \, d\mu(x) = \mathrm{Re}\,\mathrm{Tr}(J M)$. -/
theorem integral_re_inner_gramOperator_eq_realTrace {D 𝕀 : Type*} [MeasurableSpace D]
    [Countable 𝕀] {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) (M : Ell2 𝕀 →L[ℂ] Ell2 𝕀) :
    Integrable (fun x ↦ (⟪evalEll2 b x, M (evalEll2 b x)⟫_ℂ).re) μ ∧
      (∫ x, (⟪evalEll2 b x, M (evalEll2 b x)⟫_ℂ).re ∂μ) =
        realTrace (gramOperator μ b ∘L M) := by
  let S := gramSynthesisCLM hb hsum; let e := ell2Basis 𝕀
  have hS_hs : S.IsHilbertSchmidt := gramSynthesisCLM_isHilbertSchmidt hb hsum
  have hSM_hs : (S ∘L M).IsHilbertSchmidt := hS_hs.comp_right M
  let F : 𝕀 → D → ℝ := fun j x ↦ (⟪S (e j) x, (S ∘L M) (e j) x⟫_ℂ).re
  have hF_int (j : 𝕀) : Integrable (F j) μ :=
    Complex.reCLM.integrable_comp (L2.integrable_inner (S (e j)) ((S ∘L M) (e j)))
  have hF_bound (j : 𝕀) : (∫ x, ‖F j x‖ ∂μ) ≤ ‖S (e j)‖ ^ 2 + ‖(S ∘L M) (e j)‖ ^ 2 := by
    have h1 : Integrable (fun x ↦ ‖S (e j) x‖ ^ 2) μ :=
      (Lp.memLp (S (e j))).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun x ↦ ‖(S ∘L M) (e j) x‖ ^ 2) μ :=
      (Lp.memLp ((S ∘L M) (e j))).integrable_norm_pow (by norm_num)
    calc (∫ x, ‖F j x‖ ∂μ)
        ≤ ∫ x, (‖S (e j) x‖ ^ 2 + ‖(S ∘L M) (e j) x‖ ^ 2) ∂μ := by
            refine integral_mono (hF_int j).norm (h1.add h2) fun x ↦ ?_
            have hcs : ‖F j x‖ ≤ ‖S (e j) x‖ * ‖(S ∘L M) (e j) x‖ := by
              rw [Real.norm_eq_abs]
              exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
            nlinarith [sq_nonneg (‖S (e j) x‖ - ‖(S ∘L M) (e j) x‖), norm_nonneg (S (e j) x),
              norm_nonneg ((S ∘L M) (e j) x)]
      _ = ‖S (e j)‖ ^ 2 + ‖(S ∘L M) (e j)‖ ^ 2 := by
            rw [integral_add h1 h2, ← norm_sq_toLp_C, ← norm_sq_toLp_C]
  have hS_sq_sum : Summable fun j : 𝕀 ↦ ‖S (e j)‖ ^ 2 :=
    (S.hilbertSchmidtEnergy_ne_top_iff_summable e).mp
      ((S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e).mp hS_hs)
  have hSM_sq_sum : Summable fun j : 𝕀 ↦ ‖(S ∘L M) (e j)‖ ^ 2 :=
    ((S ∘L M).hilbertSchmidtEnergy_ne_top_iff_summable e).mp
      (((S ∘L M).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e).mp hSM_hs)
  have hF_sum : Summable fun j : 𝕀 ↦ ∫ x, ‖F j x‖ ∂μ :=
    (hS_sq_sum.add hSM_sq_sum).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound
  have hae_F : (fun x ↦ ∑' j : 𝕀, F j x) =ᵐ[μ]
      fun x ↦ (⟪evalEll2 b x, M (evalEll2 b x)⟫_ℂ).re := by
    have hae_all : ∀ᵐ x ∂μ, ∀ j : 𝕀,
        S (e j) x = ⟪evalEll2 b x, e j⟫_ℂ ∧ (S ∘L M) (e j) x = ⟪evalEll2 b x, M (e j)⟫_ℂ :=
      ae_all_iff.mpr fun j ↦ (gramSynthesisCLM_coeFn_ae hb hsum (e j)).and
        (gramSynthesisCLM_coeFn_ae hb hsum (M (e j)))
    filter_upwards [hae_all] with x hx
    have hhas := (e.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint M (evalEll2 b x))
      (evalEll2 b x)).map Complex.reCLM Complex.reCLM.continuous
    rw [ContinuousLinearMap.adjoint_inner_left] at hhas
    change HasSum _ (⟪evalEll2 b x, M (evalEll2 b x)⟫_ℂ).re at hhas
    rw [← hhas.tsum_eq]; refine tsum_congr fun j ↦ ?_
    dsimp only [F, Function.comp_apply, Complex.reCLM_apply]
    rw [(hx j).1, (hx j).2, RCLike.inner_apply, inner_conj_symm (e j) (evalEll2 b x),
      ContinuousLinearMap.adjoint_inner_left]
  let u : 𝕀 → Lp ℝ 1 μ := fun j ↦ (memLp_one_iff_integrable.mpr (hF_int j)).toLp (F j)
  have hu_enorm : (∑' j : 𝕀, ‖u j‖ₑ) ≠ ⊤ := by
    have heq (j : 𝕀) : ‖u j‖ₑ = ENNReal.ofReal (∫ x, ‖F j x‖ ∂μ) := by
      rw [Lp.eNorm_toLp, eLpNorm_one_eq_lintegral_eNorm (hF_int j).1,
        ofReal_integral_eq_lintegral_ofReal (hF_int j).norm (.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm (F j x)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hu_ae : (⇑(∑' j : 𝕀, u j) : D → ℝ) =ᵐ[μ] fun x ↦ ∑' j : 𝕀, F j x := by
    have hae_u : ∀ᵐ x ∂μ, ∀ j : 𝕀, u j x = F j x :=
      ae_all_iff.mpr fun j ↦ (memLp_one_iff_integrable.mpr (hF_int j)).coeFn_toLp
    filter_upwards [Lp.coeFn_tsum hu_enorm, hae_u] with x hx1 hx2
    rw [hx1]; exact tsum_congr fun j ↦ hx2 j
  have hJM_fin : (gramOperator μ b ∘L M).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ (Ell2 𝕀))
      (gramOperator μ b) M
    rw [ContinuousLinearMap.id_comp] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) (nuclearENorm_gramOperator_lt_top hb hsum)) eNorm_lt_top)
  refine ⟨(L1.integrable_coeFn (∑' j : 𝕀, u j)).congr (hu_ae.trans hae_F), ?_⟩
  rw [← integral_congr_ae hae_F, ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    realTrace_eq_tsum_hilbertBasis hJM_fin e]
  refine tsum_congr fun j ↦ ?_
  have hj : Complex.reCLM ⟪S (e j), (S ∘L M) (e j)⟫_ℂ =
      (⟪e j, (gramOperator μ b ∘L M) (e j)⟫_ℂ).re := by
    rw [gramOperator_eq_adjoint_comp hb hsum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [← hj, L2.inner_def]
  exact Complex.reCLM.integral_comp_comm (L2.integrable_inner (S (e j)) ((S ∘L M) (e j)))

/-- Discrete empirical Gram operator $\sum_{i=1}^n w_i \, \mathrm{rankOne}(b(x_i), b(x_i))$. -/
noncomputable def discreteGramOperator {D 𝕀 : Type*} {n : ℕ} (b : 𝕀 → D → ℂ)
    (x : Fin n → D) (w : Fin n → ℝ) : Ell2 𝕀 →L[ℂ] Ell2 𝕀 :=
  ∑ i : Fin n, (w i : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b (x i)) (evalEll2 b (x i))

theorem discreteGramOperator_def {D 𝕀 : Type*} {n : ℕ} (b : 𝕀 → D → ℂ)
    (x : Fin n → D) (w : Fin n → ℝ) :
    discreteGramOperator b x w =
      ∑ i : Fin n, (w i : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b (x i)) (evalEll2 b (x i)) :=
  by rfl

@[simp, grind =]
theorem discreteGramOperator_apply {D 𝕀 : Type*} {n : ℕ} (b : 𝕀 → D → ℂ)
    (x : Fin n → D) (w : Fin n → ℝ) (v : Ell2 𝕀) :
    discreteGramOperator b x w v =
      ∑ i : Fin n, ((w i : ℂ) * ⟪evalEll2 b (x i), v⟫_ℂ) • evalEll2 b (x i) := by
  rw [discreteGramOperator, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

theorem isPositive_discreteGramOperator {D 𝕀 : Type*} {n : ℕ} (b : 𝕀 → D → ℂ)
    (x : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (discreteGramOperator b x w).IsPositive := by
  rw [discreteGramOperator]
  refine Finset.sum_induction _ ContinuousLinearMap.IsPositive (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    ContinuousLinearMap.isPositive_zero fun i _ ↦ ?_
  have hr1 : (InnerProductSpace.rankOne ℂ (evalEll2 b (x i)) (evalEll2 b (x i))).IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun v ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff']
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun z ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
        mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, InnerProductSpace.rankOne_apply,
        inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast; exact sq_nonneg _
  exact hr1.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (hw i))

theorem re_inner_discreteGramOperator {D 𝕀 : Type*} {n : ℕ} (b : 𝕀 → D → ℂ)
    (x : Fin n → D) (w : Fin n → ℝ) (v : Ell2 𝕀) :
    (⟪v, discreteGramOperator b x w v⟫_ℂ).re =
      ∑ i : Fin n, w i * ‖⟪evalEll2 b (x i), v⟫_ℂ‖ ^ 2 := by
  rw [discreteGramOperator_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, mul_assoc, ← inner_conj_symm v (evalEll2 b (x i)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re,
    norm_inner_symm]

end GramAndDiscreteGramOperators

end Papers.arxiv_2602_18719

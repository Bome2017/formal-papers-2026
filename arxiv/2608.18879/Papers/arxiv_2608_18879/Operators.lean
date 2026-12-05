module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Papers.arxiv_2608_18879.Defs

/-!
# Weighted Analysis, Synthesis, Frame, and Canonical Dual Operators

Weighted analysis, synthesis, frame, frame-inverse, dual-frame, and canonical reconstruction
operators for adaptive resolution frames (`AR`-frames) over `𝕜` (`[RCLike 𝕜]`), inside
`namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Coercive operator equivalence**: `Papers.«arxiv-2608.18879».coerciveSelfAdjointEquiv`,
  `Papers.«arxiv-2608.18879».norm_symm_le_of_coercive`,
  `Papers.«arxiv-2608.18879».isSelfAdjoint_symm_of_isSelfAdjoint`,
  `Papers.«arxiv-2608.18879».isPositive_symm_of_isPositive`.
- **Real-scalar Loewner helpers**:
  `Papers.«arxiv-2608.18879».ofReal_smul_one_le_iff_lowerFormBoundOn`,
  `Papers.«arxiv-2608.18879».le_ofReal_smul_one_iff_upperFormBoundOn`,
  `Papers.«arxiv-2608.18879».isSelfAdjoint_opNorm_le_iff_ofReal_smul_one_bounds`.
- **Weighted analysis, synthesis, and frame operators**:
  `Papers.«arxiv-2608.18879».arAnalysisCLM`, `Papers.«arxiv-2608.18879».arSynthesisCLM`,
  `Papers.«arxiv-2608.18879».arFrameCLM`, `Papers.«arxiv-2608.18879».smul_one_le_arFrameCLM`,
  `Papers.«arxiv-2608.18879».arFrameCLM_le_smul_one`.
- **Frame isomorphism, canonical dual family, and reconstruction**:
  `Papers.«arxiv-2608.18879».arFrameEquiv`, `Papers.«arxiv-2608.18879».arDualFamily`,
  `Papers.«arxiv-2608.18879».hasSum_arDualFamily_right`,
  `Papers.«arxiv-2608.18879».hasSum_arDualFamily_left`,
  `Papers.«arxiv-2608.18879».arCanonicalReconstruct`.

## Source correspondence

Corresponds to Section 1 (`\label{Sec1}`, lines 242--252 and 266--268) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- Weighted analysis/synthesis/frame operators `T_f`, `T_f^*`, `S_f` (lines 242--252):
  `arAnalysisCLM`, `arSynthesisCLM`, `arFrameCLM`, `arFrameEquiv`.
- Canonical dual `AR`-frame `f̃_i = S_f⁻¹ (λ_i f_i)` and reconstruction `R_f = S_f⁻¹ T_f^*`
  (lines 266--268): `arDualFamily`, `arCanonicalReconstruct`, `hasSum_arDualFamily_right`,
  `hasSum_arDualFamily_left`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### 1. Weighted Analysis Operator -/

section WeightedAnalysisOperator

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

private lemma norm_sqrt_mul_inner_sq {r : ℝ} (hr : 0 ≤ r) (v x : H) :
    ‖(Real.sqrt r : 𝕜) * ⟪v, x⟫_𝕜‖ ^ 2 = r * ‖⟪v, x⟫_𝕜‖ ^ 2 := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr]

private def arAnalysisLinearMap (hf : IsWeightedBessel 𝕜 f w) :
    H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun x := ⟨fun i ↦ (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜, hf.memℓp x⟩
  map_add' x y := by
    ext i
    change (Real.sqrt (w i) : 𝕜) * ⟪f i, x + y⟫_𝕜 =
      (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜 + (Real.sqrt (w i) : 𝕜) * ⟪f i, y⟫_𝕜
    rw [inner_add_right, mul_add]
  map_smul' c x := by ext i; simp [inner_smul_right, mul_left_comm]

/-- Weighted analysis operator `T_f : H →L[𝕜] ℓ²(ι, 𝕜)` sending `x` to
`i ↦ (√(w i) : 𝕜) * ⟪f i, x⟫_𝕜`. -/
def arAnalysisCLM (hf : IsWeightedBessel 𝕜 f w) : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  let B := (isWeightedBessel_iff.mp hf).choose
  (arAnalysisLinearMap hf).mkContinuous (Real.sqrt B) fun x ↦ by
    have hB := (isWeightedBessel_iff.mp hf).choose_spec
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    change (∑' i, ‖(Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜‖ ^ 2) ≤ (Real.sqrt B * ‖x‖) ^ 2
    simp_rw [norm_sqrt_mul_inner_sq (hB.pos_weight _).le]
    exact (hB.tsum_le x).trans_eq (by rw [mul_pow, Real.sq_sqrt hB.nonneg])

/-- Definitional equation for `arAnalysisCLM` on coordinates. -/
theorem arAnalysisCLM_def (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    (arAnalysisCLM hf x : ι → 𝕜) = fun i ↦ (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜 := by
  rfl

@[simp, grind =] theorem arAnalysisCLM_apply (hf : IsWeightedBessel 𝕜 f w) (x : H) (i : ι) :
    (arAnalysisCLM hf x : ι → 𝕜) i = (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜 := by
  rfl

private lemma arAnalysisCLM_eq_bessel_analysisCLM (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    arAnalysisCLM hB.isWeightedBessel = hB.isBesselFamily_sqrt_smul.analysisCLM := by
  ext x i; simp [inner_smul_left, RCLike.conj_ofReal]

/-- Squared `ℓ²` norm identity `‖arAnalysisCLM hf x‖ ^ 2 = ∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2`. -/
theorem norm_arAnalysisCLM_apply_sq (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    ‖arAnalysisCLM hf x‖ ^ 2 = ∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 := by
  obtain ⟨B, hB⟩ := isWeightedBessel_iff.mp hf; change ‖arAnalysisCLM hB.isWeightedBessel x‖ ^ 2 = _
  rw [arAnalysisCLM_eq_bessel_analysisCLM hB, hB.isBesselFamily_sqrt_smul.norm_analysisCLM_apply_sq]
  congr 1; ext i
  rw [inner_smul_left, RCLike.conj_ofReal, norm_sqrt_mul_inner_sq (hB.pos_weight i).le]

/-- Iterated multi-level form of `‖arAnalysisCLM hf x‖ ^ 2` across an index partition `I_part`. -/
theorem norm_arAnalysisCLM_apply_sq_eq_iterated (hf : IsWeightedBessel 𝕜 f w)
    (hI : IsIndexPartition I_part) (x : H) :
    ‖arAnalysisCLM hf x‖ ^ 2 = ∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 := by
  rw [norm_arAnalysisCLM_apply_sq, (hI.tsum_eq_iterated (hf.summable x)).symm]

/-- Operator norm bound `‖arAnalysisCLM hB.isWeightedBessel‖ ≤ √B`. -/
theorem norm_arAnalysisCLM_le (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    ‖arAnalysisCLM hB.isWeightedBessel‖ ≤ Real.sqrt B := by
  rw [arAnalysisCLM_eq_bessel_analysisCLM hB]; exact hB.isBesselFamily_sqrt_smul.norm_analysisCLM_le

/-- Lower `ℓ²` norm bound `√A * ‖x‖ ≤ ‖arAnalysisCLM hf.isWeightedBessel x‖` for an `AR`-frame. -/
theorem sqrt_mul_norm_le_norm_arAnalysisCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    Real.sqrt A * ‖x‖ ≤ ‖arAnalysisCLM hf.isWeightedBessel x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hf.lower_pos.le, norm_arAnalysisCLM_apply_sq]
  exact hf.lower_le_tsum x

end WeightedAnalysisOperator

/-! ### 2. Synthesis, Frame, Frame-Inverse, and Dual Operators -/

section LoewnerHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma isSelfAdjoint_ofReal_smul_one (c : ℝ) :
    IsSelfAdjoint ((c : 𝕜) • (1 : E →L[𝕜] E)) := by
  rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]

omit [CompleteSpace E] in
private lemma re_inner_ofReal_smul_one (c : ℝ) (x : E) :
    RCLike.re ⟪((c : 𝕜) • (1 : E →L[𝕜] E)) x, x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  rw [smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq]

/-- For self-adjoint `S : E →L[𝕜] E`, `(a : 𝕜) • 1 ≤ S` iff `S.LowerFormBoundOn ⊤ a`. -/
theorem ofReal_smul_one_le_iff_lowerFormBoundOn {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {a : ℝ} :
    (a : 𝕜) • (1 : E →L[𝕜] E) ≤ S ↔ S.LowerFormBoundOn ⊤ a := by
  have hsa : IsSelfAdjoint (S - (a : 𝕜) • (1 : E →L[𝕜] E)) :=
    hS.sub (isSelfAdjoint_ofReal_smul_one a)
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', and_iff_right hsa,
    ContinuousLinearMap.lowerFormBoundOn_iff]
  simp only [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left, map_sub,
    re_inner_ofReal_smul_one, sub_nonneg, Submodule.mem_top, forall_true_left]

/-- For self-adjoint `S : E →L[𝕜] E`, `S ≤ (b : 𝕜) • 1` iff `S.UpperFormBoundOn ⊤ b`. -/
theorem le_ofReal_smul_one_iff_upperFormBoundOn {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {b : ℝ} :
    S ≤ (b : 𝕜) • (1 : E →L[𝕜] E) ↔ S.UpperFormBoundOn ⊤ b := by
  have hsa : IsSelfAdjoint ((b : 𝕜) • (1 : E →L[𝕜] E) - S) :=
    (isSelfAdjoint_ofReal_smul_one b).sub hS
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', and_iff_right hsa,
    ContinuousLinearMap.upperFormBoundOn_iff]
  simp only [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left, map_sub,
    re_inner_ofReal_smul_one, sub_nonneg, Submodule.mem_top, forall_true_left]

/-- For self-adjoint `S : E →L[𝕜] E` and `0 ≤ b`, `‖S‖ ≤ b` holds iff
`((-b : ℝ) : 𝕜) • 1 ≤ S ∧ S ≤ (b : 𝕜) • 1`. -/
theorem isSelfAdjoint_opNorm_le_iff_ofReal_smul_one_bounds {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {b : ℝ} (hb : 0 ≤ b) :
    ‖S‖ ≤ b ↔ ((-b : ℝ) : 𝕜) • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ (b : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [ofReal_smul_one_le_iff_lowerFormBoundOn hS, le_ofReal_smul_one_iff_upperFormBoundOn hS,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff,
    S.norm_eq_iSup_rayleighQuotient hS.isSymmetric]
  have hle_abs : ∀ h : ⨆ x, |S.rayleighQuotient x| ≤ b, ∀ x : E,
      -b * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ∧ RCLike.re ⟪S x, x⟫_𝕜 ≤ b * ‖x‖ ^ 2 := by
    intro h x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hrx := abs_le.mp ((le_ciSup S.bddAbove_rayleighQuotient x).trans h)
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply] at hrx
      exact ⟨by linarith [(le_div_iff₀ hpos).mp hrx.1], by linarith [(div_le_iff₀ hpos).mp hrx.2]⟩
  refine ⟨fun h ↦ ⟨fun x _ ↦ (hle_abs h x).1, fun x _ ↦ (hle_abs h x).2⟩,
    fun ⟨hlo, hhi⟩ ↦ ciSup_le fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx, hb]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, abs_div,
      abs_sq, div_le_iff₀ hpos, abs_le]
    exact ⟨by linarith [hlo x Submodule.mem_top], hhi x Submodule.mem_top⟩

end LoewnerHelpers

section WeightedOperatorsComplete

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- Weighted synthesis operator `T_f^* : ℓ²(ι, 𝕜) →L[𝕜] H` of a weighted Bessel family. -/
def arSynthesisCLM (hf : IsWeightedBessel 𝕜 f w) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  (arAnalysisCLM hf).adjoint

/-- Definitional equation for `arSynthesisCLM`. -/
theorem arSynthesisCLM_def (hf : IsWeightedBessel 𝕜 f w) :
    arSynthesisCLM hf = (arAnalysisCLM hf).adjoint := by
  rfl

@[simp] theorem adjoint_arAnalysisCLM (hf : IsWeightedBessel 𝕜 f w) :
    (arAnalysisCLM hf).adjoint = arSynthesisCLM hf := by
  rfl

@[simp] theorem adjoint_arSynthesisCLM (hf : IsWeightedBessel 𝕜 f w) :
    (arSynthesisCLM hf).adjoint = arAnalysisCLM hf :=
  (arAnalysisCLM hf).adjoint_adjoint

private lemma arSynthesisCLM_eq_bessel_synthesisCLM (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    arSynthesisCLM hB.isWeightedBessel = hB.isBesselFamily_sqrt_smul.synthesisCLM := by
  rw [arSynthesisCLM_def, hB.isBesselFamily_sqrt_smul.synthesisCLM_def,
    arAnalysisCLM_eq_bessel_analysisCLM hB]

@[simp, grind =] theorem arSynthesisCLM_single [DecidableEq ι] (hf : IsWeightedBessel 𝕜 f w)
    (i : ι) (c : 𝕜) :
    arSynthesisCLM hf (lp.single 2 i c) = c • (Real.sqrt (w i) : 𝕜) • f i := by
  obtain ⟨B, hB⟩ := isWeightedBessel_iff.mp hf
  change arSynthesisCLM hB.isWeightedBessel (lp.single 2 i c) = _
  rw [arSynthesisCLM_eq_bessel_synthesisCLM hB, hB.isBesselFamily_sqrt_smul.synthesisCLM_single]

/-- Unconditional `HasSum` representation of `arSynthesisCLM hf c` in `H`. -/
theorem hasSum_arSynthesisCLM (hf : IsWeightedBessel 𝕜 f w) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    HasSum (fun i ↦ c i • (Real.sqrt (w i) : 𝕜) • f i) (arSynthesisCLM hf c) := by
  obtain ⟨B, hB⟩ := isWeightedBessel_iff.mp hf
  change HasSum _ (arSynthesisCLM hB.isWeightedBessel c)
  rw [arSynthesisCLM_eq_bessel_synthesisCLM hB]
  exact hB.isBesselFamily_sqrt_smul.hasSum_synthesisCLM c

/-- Operator norm bound `‖arSynthesisCLM hB.isWeightedBessel‖ ≤ √B`. -/
theorem norm_arSynthesisCLM_le (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    ‖arSynthesisCLM hB.isWeightedBessel‖ ≤ Real.sqrt B := by
  rw [arSynthesisCLM_eq_bessel_synthesisCLM hB]
  exact hB.isBesselFamily_sqrt_smul.norm_synthesisCLM_le

/-- Weighted frame operator `S_f := T_f^* ∘ T_f : H →L[𝕜] H` of a weighted Bessel family. -/
def arFrameCLM (hf : IsWeightedBessel 𝕜 f w) : H →L[𝕜] H :=
  (arAnalysisCLM hf).adjoint.comp (arAnalysisCLM hf)

/-- Definitional equation for `arFrameCLM`. -/
theorem arFrameCLM_def (hf : IsWeightedBessel 𝕜 f w) :
    arFrameCLM hf = (arAnalysisCLM hf).adjoint.comp (arAnalysisCLM hf) := by
  rfl

private lemma arFrameCLM_eq_bessel_frameCLM (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    arFrameCLM hB.isWeightedBessel = hB.isBesselFamily_sqrt_smul.frameCLM := by
  rw [arFrameCLM_def, hB.isBesselFamily_sqrt_smul.frameCLM_def,
    hB.isBesselFamily_sqrt_smul.synthesisCLM_def, arAnalysisCLM_eq_bessel_analysisCLM hB]

/-- Sesquilinear identity `⟪arFrameCLM hf x, y⟫_𝕜 = ⟪arAnalysisCLM hf x, arAnalysisCLM hf y⟫_𝕜`.
-/
theorem inner_arFrameCLM_left (hf : IsWeightedBessel 𝕜 f w) (x y : H) :
    ⟪arFrameCLM hf x, y⟫_𝕜 = ⟪arAnalysisCLM hf x, arAnalysisCLM hf y⟫_𝕜 :=
  (arAnalysisCLM hf).adjoint_inner_left y (arAnalysisCLM hf x)

/-- Real quadratic form identity `RCLike.re ⟪arFrameCLM hf x, x⟫_𝕜 = ‖arAnalysisCLM hf x‖ ^ 2`.
-/
theorem re_inner_arFrameCLM_self (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    RCLike.re ⟪arFrameCLM hf x, x⟫_𝕜 = ‖arAnalysisCLM hf x‖ ^ 2 :=
  ((arAnalysisCLM hf).apply_norm_sq_eq_inner_adjoint_left x).symm

/-- Unconditional `HasSum` series `∑' i, w i • ⟪f i, x⟫_𝕜 • f i = arFrameCLM hf x` in `H`. -/
theorem hasSum_arFrameCLM (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    HasSum (fun i ↦ (w i : 𝕜) • ⟪f i, x⟫_𝕜 • f i) (arFrameCLM hf x) := by
  refine (hasSum_arSynthesisCLM hf (arAnalysisCLM hf x)).congr_fun fun i ↦ ?_
  rw [arAnalysisCLM_apply, smul_smul ((Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜), mul_right_comm,
    ← RCLike.ofReal_mul, Real.mul_self_sqrt (hf.pos_weight i).le, mul_smul]

/-- Self-adjointness of `arFrameCLM hf`. -/
theorem isSelfAdjoint_arFrameCLM (hf : IsWeightedBessel 𝕜 f w) : IsSelfAdjoint (arFrameCLM hf) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (arAnalysisCLM hf)).isSelfAdjoint

/-- Positivity of `arFrameCLM hf`. -/
theorem isPositive_arFrameCLM (hf : IsWeightedBessel 𝕜 f w) :
    ContinuousLinearMap.IsPositive (arFrameCLM hf) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (arAnalysisCLM hf)

/-- Operator norm bound `‖arFrameCLM hB.isWeightedBessel‖ ≤ B`. -/
theorem norm_arFrameCLM_le (hB : IsWeightedBesselWithBound 𝕜 f w B) :
    ‖arFrameCLM hB.isWeightedBessel‖ ≤ B := by
  rw [arFrameCLM_eq_bessel_frameCLM hB]; exact hB.isBesselFamily_sqrt_smul.norm_frameCLM_le

/-- Lower Loewner bound `(A : 𝕜) • 1 ≤ arFrameCLM hf.isWeightedBessel` for an `(A, B)`-`AR`-frame.
-/
theorem smul_one_le_arFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (A : 𝕜) • (1 : H →L[𝕜] H) ≤ arFrameCLM hf.isWeightedBessel := by
  rw [ofReal_smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_arFrameCLM hf.isWeightedBessel),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro x _; rw [re_inner_arFrameCLM_self, norm_arAnalysisCLM_apply_sq]; exact hf.lower_le_tsum x

/-- Upper Loewner bound `arFrameCLM hf.isWeightedBessel ≤ (B : 𝕜) • 1` for an `(A, B)`-`AR`-frame.
-/
theorem arFrameCLM_le_smul_one (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    arFrameCLM hf.isWeightedBessel ≤ (B : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [le_ofReal_smul_one_iff_upperFormBoundOn (isSelfAdjoint_arFrameCLM hf.isWeightedBessel),
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro x _; rw [re_inner_arFrameCLM_self, norm_arAnalysisCLM_apply_sq]; exact hf.tsum_le_upper x

/-- Topological linear isomorphism `E ≃L[𝕜] E` induced by a coercive operator `S : E →L[𝕜] E`. -/
def coerciveSelfAdjointEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (S : E →L[𝕜] E) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) : E ≃L[𝕜] E := by
  have hu : IsUnit S :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map S (c := ⟨c, hc.le⟩)
      (by exact_mod_cast hc) fun x ↦ by
      calc ‖x‖ ^ 2 * (⟨c, hc.le⟩ : ℝ≥0) = c * ‖x‖ ^ 2 := by simp [mul_comm]
        _ ≤ RCLike.re ⟪S x, x⟫_𝕜 := hlow x
        _ ≤ ‖⟪S x, x⟫_𝕜‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Underlying continuous linear map of `coerciveSelfAdjointEquiv`. -/
theorem coe_coerciveSelfAdjointEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (S : E →L[𝕜] E) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) :
    (coerciveSelfAdjointEquiv S hc hlow : E →L[𝕜] E) = S := by
  ext x; rfl

@[simp, grind =] theorem coerciveSelfAdjointEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (S : E →L[𝕜] E) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) (x : E) :
    coerciveSelfAdjointEquiv S hc hlow x = S x := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_coerciveSelfAdjointEquiv]

/-- Inverse operator norm bound `‖e.symm‖ ≤ c⁻¹` for a coercive operator equivalence. -/
theorem norm_symm_le_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (e : E ≃L[𝕜] E) {c : ℝ} (hc : 0 < c) (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪e x, x⟫_𝕜) :
    ‖(e.symm : E →L[𝕜] E)‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  change ‖e.symm x‖ ≤ c⁻¹ * ‖x‖; set y := e.symm x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg x)
  have h1 : c * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    calc c * ‖y‖ * ‖y‖ = c * ‖y‖ ^ 2 := by ring
      _ ≤ RCLike.re ⟪e y, y⟫_𝕜 := hlow y
      _ = RCLike.re ⟪x, y⟫_𝕜 := by rw [e.apply_symm_apply]
      _ ≤ ‖x‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  exact (le_inv_mul_iff₀ hc).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))

/-- Self-adjointness of the inverse of a self-adjoint equivalence. -/
theorem isSelfAdjoint_symm_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (e : E ≃L[𝕜] E)
    (hS : IsSelfAdjoint (e : E →L[𝕜] E)) : IsSelfAdjoint (e.symm : E →L[𝕜] E) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  calc ⟪e.symm x, y⟫_𝕜 = ⟪e.symm x, (e : E →L[𝕜] E) (e.symm y)⟫_𝕜 := by
        rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
    _ = ⟪(e : E →L[𝕜] E) (e.symm x), e.symm y⟫_𝕜 := (hS.isSymmetric _ _).symm
    _ = ⟪x, e.symm y⟫_𝕜 := by rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

/-- Positivity of the inverse of a positive equivalence. -/
theorem isPositive_symm_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (e : E ≃L[𝕜] E)
    (hpos : ContinuousLinearMap.IsPositive (e : E →L[𝕜] E)) :
    ContinuousLinearMap.IsPositive (e.symm : E →L[𝕜] E) := by
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_symm_of_isSelfAdjoint e hpos.isSelfAdjoint, fun x ↦ ?_⟩
  have hsym : ⟪e.symm x, x⟫_𝕜 = ⟪(e : E →L[𝕜] E) (e.symm x), e.symm x⟫_𝕜 := by
    calc ⟪e.symm x, x⟫_𝕜 = ⟪e.symm x, (e : E →L[𝕜] E) (e.symm x)⟫_𝕜 := by
          rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
      _ = ⟪(e : E →L[𝕜] E) (e.symm x), e.symm x⟫_𝕜 := (hpos.isSelfAdjoint.isSymmetric _ _).symm
  change 0 ≤ RCLike.re ⟪e.symm x, x⟫_𝕜
  rw [hsym]; exact (ContinuousLinearMap.isPositive_def'.mp hpos).2 (e.symm x)

/-- Topological linear isomorphism `S_f : H ≃L[𝕜] H` induced by an `(A, B)`-`AR`-frame. -/
def arFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B) : H ≃L[𝕜] H :=
  coerciveSelfAdjointEquiv (arFrameCLM hf.isWeightedBessel) hf.lower_pos fun x ↦ by
    rw [re_inner_arFrameCLM_self, norm_arAnalysisCLM_apply_sq]; exact hf.lower_le_tsum x

/-- Definitional equation for the underlying continuous linear map of `arFrameEquiv`. -/
theorem arFrameEquiv_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (arFrameEquiv hf : H →L[𝕜] H) = arFrameCLM hf.isWeightedBessel :=
  coe_coerciveSelfAdjointEquiv _ _ _

@[simp] theorem coe_arFrameEquiv (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (arFrameEquiv hf : H →L[𝕜] H) = arFrameCLM hf.isWeightedBessel :=
  arFrameEquiv_def hf

@[simp, grind =] theorem arFrameEquiv_apply (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    arFrameEquiv hf x = arFrameCLM hf.isWeightedBessel x :=
  DFunLike.congr_fun (coe_arFrameEquiv hf) x

@[simp] theorem arFrameCLM_comp_arFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (arFrameCLM hf.isWeightedBessel).comp ((arFrameEquiv hf).symm : H →L[𝕜] H) =
      ContinuousLinearMap.id 𝕜 H := by
  ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← arFrameEquiv_apply hf, (arFrameEquiv hf).apply_symm_apply, ContinuousLinearMap.id_apply]

@[simp] theorem arFrameEquiv_symm_comp_arFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    ((arFrameEquiv hf).symm : H →L[𝕜] H).comp (arFrameCLM hf.isWeightedBessel) =
      ContinuousLinearMap.id 𝕜 H := by
  ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← arFrameEquiv_apply hf, (arFrameEquiv hf).symm_apply_apply, ContinuousLinearMap.id_apply]

/-- Operator norm bound `‖(arFrameEquiv hf).symm‖ ≤ A⁻¹`. -/
theorem norm_arFrameEquiv_symm_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    ‖((arFrameEquiv hf).symm : H →L[𝕜] H)‖ ≤ A⁻¹ :=
  norm_symm_le_of_coercive (arFrameEquiv hf) hf.lower_pos fun x ↦ by
    rw [arFrameEquiv_apply, re_inner_arFrameCLM_self, norm_arAnalysisCLM_apply_sq]
    exact hf.lower_le_tsum x

/-- Self-adjointness of `S_f⁻¹ = (arFrameEquiv hf).symm`. -/
theorem isSelfAdjoint_arFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    IsSelfAdjoint ((arFrameEquiv hf).symm : H →L[𝕜] H) :=
  isSelfAdjoint_symm_of_isSelfAdjoint (arFrameEquiv hf)
    (by rw [coe_arFrameEquiv]; exact isSelfAdjoint_arFrameCLM hf.isWeightedBessel)

/-- Positivity of `S_f⁻¹ = (arFrameEquiv hf).symm`. -/
theorem isPositive_arFrameEquiv_symm (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    ContinuousLinearMap.IsPositive ((arFrameEquiv hf).symm : H →L[𝕜] H) :=
  isPositive_symm_of_isPositive (arFrameEquiv hf)
    (by rw [coe_arFrameEquiv]; exact isPositive_arFrameCLM hf.isWeightedBessel)

/-- Canonical dual `AR`-frame family `i ↦ S_f⁻¹ ((w i : 𝕜) • f i)`. -/
def arDualFamily (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (i : ι) : H :=
  (arFrameEquiv hf).symm ((w i : 𝕜) • f i)

/-- Definitional equation for `arDualFamily`. -/
theorem arDualFamily_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (i : ι) :
    arDualFamily hf i = (arFrameEquiv hf).symm ((w i : 𝕜) • f i) := by
  rfl

@[simp, grind =] theorem arFrameCLM_arDualFamily (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (i : ι) : arFrameCLM hf.isWeightedBessel (arDualFamily hf i) = (w i : 𝕜) • f i := by
  rw [← arFrameEquiv_apply hf, arDualFamily_def, (arFrameEquiv hf).apply_symm_apply]

/-- Canonical dual reconstruction `∑' i, ⟪f i, x⟫_𝕜 • arDualFamily hf i = x` in `H`. -/
theorem hasSum_arDualFamily_right (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • arDualFamily hf i) x := by
  have h := (hasSum_arFrameCLM hf.isWeightedBessel x).map
    ((arFrameEquiv hf).symm : H →L[𝕜] H).toLinearMap (arFrameEquiv hf).symm.continuous
  have htarget : ((arFrameEquiv hf).symm : H →L[𝕜] H) (arFrameCLM hf.isWeightedBessel x) = x := by
    rw [← arFrameEquiv_apply hf, ContinuousLinearEquiv.coe_coe, (arFrameEquiv hf).symm_apply_apply]
  rw [ContinuousLinearMap.coe_coe, htarget] at h; refine h.congr_fun fun i ↦ ?_
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe]
  rw [smul_comm (w i : 𝕜) ⟪f i, x⟫_𝕜 (f i), map_smul, arDualFamily_def]

/-- Dual analysis reconstruction `∑' i, ⟪arDualFamily hf i, x⟫_𝕜 • f i = x` in `H`. -/
theorem hasSum_arDualFamily_left (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    HasSum (fun i ↦ ⟪arDualFamily hf i, x⟫_𝕜 • f i) x := by
  have h := hasSum_arFrameCLM hf.isWeightedBessel ((arFrameEquiv hf).symm x)
  have htarget : arFrameCLM hf.isWeightedBessel ((arFrameEquiv hf).symm x) = x := by
    rw [← arFrameEquiv_apply hf, (arFrameEquiv hf).apply_symm_apply]
  rw [htarget] at h; refine h.congr_fun fun i ↦ ?_
  have hsym := (isSelfAdjoint_arFrameEquiv_symm hf).isSymmetric ((w i : 𝕜) • f i) x
  change ⟪arDualFamily hf i, x⟫_𝕜 = ⟪(w i : 𝕜) • f i, (arFrameEquiv hf).symm x⟫_𝕜 at hsym
  rw [hsym, inner_smul_left, RCLike.conj_ofReal, mul_smul]

/-- Canonical reconstruction operator `R_f := S_f⁻¹ ∘ T_f^* : ℓ²(ι, 𝕜) →L[𝕜] H`. -/
def arCanonicalReconstruct (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  ((arFrameEquiv hf).symm : H →L[𝕜] H).comp (arAnalysisCLM hf.isWeightedBessel).adjoint

/-- Definitional equation for `arCanonicalReconstruct`. -/
theorem arCanonicalReconstruct_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    arCanonicalReconstruct hf =
      ((arFrameEquiv hf).symm : H →L[𝕜] H).comp (arAnalysisCLM hf.isWeightedBessel).adjoint := by
  rfl

@[simp] theorem arCanonicalReconstruct_comp_arAnalysisCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    (arCanonicalReconstruct hf).comp (arAnalysisCLM hf.isWeightedBessel) =
      ContinuousLinearMap.id 𝕜 H := by
  rw [arCanonicalReconstruct_def, ContinuousLinearMap.comp_assoc, ← arFrameCLM_def,
    arFrameEquiv_symm_comp_arFrameCLM]

@[simp, grind =] theorem arCanonicalReconstruct_apply_arAnalysisCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    arCanonicalReconstruct hf (arAnalysisCLM hf.isWeightedBessel x) = x :=
  DFunLike.congr_fun (arCanonicalReconstruct_comp_arAnalysisCLM hf) x

end WeightedOperatorsComplete

end Papers.arxiv_2608_18879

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

public import Papers.arxiv_2608_18879.Preconditioning

/-!
# Scalar Block Preconditioning, Minimax Scaling, and Spectral Exactness

Scalar-per-level block preconditioner `D_α = ⊕_k α_k I_{H_k}`, single-level and multilevel
minimax Richardson contraction estimates `(B_k - A_k) / (B_k + A_k)`, tight-spectral exactness
and optimality, and genuine `AR`-frame counterexamples (see `README.md#formalization-notes`,
Note 2), inside `namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Minimax Richardson scaling**:
  `Papers.«arxiv-2608.18879».arOptimalAlpha`,
  `Papers.«arxiv-2608.18879».norm_one_sub_smul_le_max`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arOptimalAlpha_smul_le`,
  `Papers.«arxiv-2608.18879».abs_le_opNorm_of_mem_spectrum`,
  `Papers.«arxiv-2608.18879».abs_one_sub_mul_le_norm_one_sub_smul`,
  `Papers.«arxiv-2608.18879».norm_one_sub_smul_eq_max_of_mem_spectrum`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arOptimalAlpha_smul_eq_of_mem_spectrum`,
  `Papers.«arxiv-2608.18879».minimax_one_sub_smul_le`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arOptimalAlpha_smul_le_norm_of_mem_spectrum`.
- **Scalar-per-level preconditioner `D_α`**:
  `Papers.«arxiv-2608.18879».arScalarPrecond`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arScalarPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».bddAbove_arOptimalAlpha_norm`,
  `Papers.«arxiv-2608.18879».norm_arScalarPrecondError_optimal_le`,
  `Papers.«arxiv-2608.18879».norm_arScalarPrecondError_optimal_eq`,
  `Papers.«arxiv-2608.18879».norm_arScalarPrecondError_optimal_le_norm`.
- **Genuine `AR`-frame counterexamples (Note 2)**:
  `Papers.«arxiv-2608.18879».ce2Space`, `Papers.«arxiv-2608.18879».ce2Frame`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_ce2Frame`,
  `Papers.«arxiv-2608.18879».isOrthogonalLevelDecomp_ce2Frame`,
  `Papers.«arxiv-2608.18879».norm_one_sub_ce2_arBlockPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».norm_one_sub_ce2_arBlockPrecond_strictly_suboptimal`,
  `Papers.«arxiv-2608.18879».norm_ce2_scalarError_loose_bounds_ne_and_suboptimal`.

## Source correspondence

Corresponds to the minimax Richardson estimate and optimality argument of Proposition 2.3(ii)
(`\label{Prop.22}`, lines 521--536 and 587--668) of `AR-Frames.tex` (`arXiv:2608.18879v1`):
- Minimax Richardson estimate `(B_k - A_k) / (B_k + A_k)` and tight-spectral optimality:
  `arOptimalAlpha`, `norm_one_sub_arOptimalAlpha_smul_le`,
  `norm_one_sub_arOptimalAlpha_smul_eq_of_mem_spectrum`,
  `norm_arScalarPrecondError_optimal_le`, `norm_arScalarPrecondError_optimal_eq`,
  `norm_arScalarPrecondError_optimal_le_norm`.
- Note on Proposition 2.3(ii) and Remark 2.4 (`README.md#formalization-notes`, Note 2;
  `arXiv:2608.18879v1`, lines 521--536, 587--655, and 659--668): `I_{H_k} - α_k S_k` is the
  level block of `I - D_α S` (`D_α = ⊕ α_k I_{H_k}`) rather than `I - P_α S`
  (`P_α = ⊕ α_k S_k⁻¹`), and equality `‖I - α_k^* S_k‖ = (B_k - A_k) / (B_k + A_k)` requires
  tight spectral endpoints `A_k = λ_min(S_k)` and `B_k = λ_max(S_k)` (`ce2Frame` witnesses both
  discrepancies).
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

private lemma lp_norm_sq_eq_tsum_scalar {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-! ### 1. Minimax Richardson Scaling on a Single Self-Adjoint Operator -/

section SingleLevelMinimax

/-- Optimal Richardson scalar weight `α^* = 2 / (a + b)` for spectral interval `[a, b]`. -/
def arOptimalAlpha (a b : ℝ) : ℝ :=
  2 / (a + b)

/-- Definitional equation for `arOptimalAlpha`. -/
theorem arOptimalAlpha_def (a b : ℝ) : arOptimalAlpha a b = 2 / (a + b) := by
  rfl

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Every real spectral value `(μ : 𝕜) ∈ spectrum 𝕜 T` satisfies `|μ| ≤ ‖T‖`. -/
theorem abs_le_opNorm_of_mem_spectrum (T : E →L[𝕜] E) {μ : ℝ} (hμ : (μ : 𝕜) ∈ spectrum 𝕜 T) :
    |μ| ≤ ‖T‖ := by
  by_contra hlt
  push Not at hlt
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hlt; linarith [norm_nonneg T]
  have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ0
  have hnorm : ‖(μ : 𝕜)⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal]
    exact (inv_mul_lt_one₀ (abs_pos.mpr hμ0)).mpr hlt
  have hu : IsUnit (1 - (μ : 𝕜)⁻¹ • T) := isUnit_one_sub_of_norm_lt_one hnorm
  have huμ : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜)) := (hμK.isUnit).map _
  have hu_eq : algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T =
      algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) * (1 - (μ : 𝕜)⁻¹ • T) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext x
    simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, one_apply_eq_self]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμK, one_smul]
  have hu' : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) := by
    rw [hu_eq]
    exact huμ.mul hu
  exact hμ hu'

/-- For any `(μ : 𝕜) ∈ spectrum 𝕜 T` and `α : ℝ`, `|1 - α * μ| ≤ ‖1 - (α : 𝕜) • T‖`. -/
theorem abs_one_sub_mul_le_norm_one_sub_smul (T : E →L[𝕜] E) {μ : ℝ}
    (hμ : (μ : 𝕜) ∈ spectrum 𝕜 T) (α : ℝ) : |1 - α * μ| ≤ ‖1 - (α : 𝕜) • T‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · have hnt : Nontrivial E := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hμ (isUnit_of_subsingleton _)
    simp
  · have hspec : ((1 - α * μ : ℝ) : 𝕜) ∈ spectrum 𝕜 (1 - (α : 𝕜) • T) := by
      intro hu
      have hne : (-(α : 𝕜)) ≠ 0 := neg_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr hα)
      have huα_inv : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) (-(α : 𝕜))⁻¹) :=
        ((inv_ne_zero hne).isUnit).map _
      have heq : algebraMap 𝕜 (E →L[𝕜] E) ((1 - α * μ : ℝ) : 𝕜) - (1 - (α : 𝕜) • T) =
          algebraMap 𝕜 (E →L[𝕜] E) (-(α : 𝕜)) * (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one,
          RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_mul]
        ext x
        simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          smul_apply, one_apply_eq_self]
        rw [sub_smul, one_smul, mul_smul, smul_sub, neg_smul, neg_smul]
        abel
      change IsUnit (algebraMap 𝕜 (E →L[𝕜] E) ((1 - α * μ : ℝ) : 𝕜) - (1 - (α : 𝕜) • T)) at hu
      rw [heq] at hu
      have hu' : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) := by
        have hinv := huα_inv.mul hu
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hinv
      exact hμ hu'
    exact abs_le_opNorm_of_mem_spectrum _ hspec

section CompleteMinimax

/-- On any complete Hilbert space, if `T` is self-adjoint with `(a : 𝕜) • 1 ≤ T ≤ (b : 𝕜) • 1`,
then for every `α : ℝ`, `‖1 - (α : 𝕜) • T‖ ≤ max |1 - α * a| |1 - α * b|`. -/
theorem norm_one_sub_smul_le_max {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) {a b : ℝ}
    (hlo : (a : 𝕜) • (1 : E →L[𝕜] E) ≤ T) (hhi : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E)) (α : ℝ) :
    ‖1 - (α : 𝕜) • T‖ ≤ max |1 - α * a| |1 - α * b| := by
  let M : ℝ := max |1 - α * a| |1 - α * b|
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hsa : IsSelfAdjoint (1 - (α : 𝕜) • T) := by
    rw [IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      hT.star_eq]
  rw [isSelfAdjoint_opNorm_le_iff_ofReal_smul_one_bounds hsa hM0]
  have hquad_lo : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := fun x ↦
    (lowerFormBoundOn_iff _ ⊤ a).mp ((ofReal_smul_one_le_iff_lowerFormBoundOn hT).mp hlo) x
      Submodule.mem_top
  have hquad_hi : ∀ x : E, RCLike.re ⟪T x, x⟫_𝕜 ≤ b * ‖x‖ ^ 2 := fun x ↦
    (upperFormBoundOn_iff _ ⊤ b).mp ((le_ofReal_smul_one_iff_upperFormBoundOn hT).mp hhi) x
      Submodule.mem_top
  have hre : ∀ x : E, RCLike.re ⟪(1 - (α : 𝕜) • T) x, x⟫_𝕜 =
      ‖x‖ ^ 2 - α * RCLike.re ⟪T x, x⟫_𝕜 := fun x ↦ by
    rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  have ha_abs := abs_le.mp (le_max_left |1 - α * a| |1 - α * b|)
  have hb_abs := abs_le.mp (le_max_right |1 - α * a| |1 - α * b|)
  refine ⟨?_, ?_⟩
  · rw [ofReal_smul_one_le_iff_lowerFormBoundOn hsa, lowerFormBoundOn_iff]
    intro x _
    rw [hre]
    rcases le_total 0 α with hα0 | hα0
    · calc -M * ‖x‖ ^ 2 ≤ (1 - α * b) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hb_abs.1 (sq_nonneg _)
        _ = ‖x‖ ^ 2 - α * (b * ‖x‖ ^ 2) := by ring
        _ ≤ ‖x‖ ^ 2 - α * RCLike.re ⟪T x, x⟫_𝕜 :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left (hquad_hi x) hα0) _
    · calc -M * ‖x‖ ^ 2 ≤ (1 - α * a) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ha_abs.1 (sq_nonneg _)
        _ = ‖x‖ ^ 2 - α * (a * ‖x‖ ^ 2) := by ring
        _ ≤ ‖x‖ ^ 2 - α * RCLike.re ⟪T x, x⟫_𝕜 :=
            sub_le_sub_left (mul_le_mul_of_nonpos_left (hquad_lo x) hα0) _
  · rw [le_ofReal_smul_one_iff_upperFormBoundOn hsa, upperFormBoundOn_iff]
    intro x _
    rw [hre]
    rcases le_total 0 α with hα0 | hα0
    · calc ‖x‖ ^ 2 - α * RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖x‖ ^ 2 - α * (a * ‖x‖ ^ 2) :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left (hquad_lo x) hα0) _
        _ = (1 - α * a) * ‖x‖ ^ 2 := by ring
        _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ha_abs.2 (sq_nonneg _)
    · calc ‖x‖ ^ 2 - α * RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖x‖ ^ 2 - α * (b * ‖x‖ ^ 2) :=
            sub_le_sub_left (mul_le_mul_of_nonpos_left (hquad_hi x) hα0) _
        _ = (1 - α * b) * ‖x‖ ^ 2 := by ring
        _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hb_abs.2 (sq_nonneg _)

/-- Levelwise Richardson contraction estimate `‖1 - α^* • T‖ ≤ (b - a) / (b + a)`. -/
theorem norm_one_sub_arOptimalAlpha_smul_le {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hlo : (a : 𝕜) • (1 : E →L[𝕜] E) ≤ T)
    (hhi : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E)) :
    ‖1 - (arOptimalAlpha a b : 𝕜) • T‖ ≤ (b - a) / (b + a) := by
  have hle := norm_one_sub_smul_le_max hT hlo hhi (arOptimalAlpha a b)
  have hpos : 0 < a + b := by linarith
  have ha_eq : 1 - arOptimalAlpha a b * a = (b - a) / (b + a) := by
    rw [arOptimalAlpha_def]; field_simp [hpos.ne', show b + a ≠ 0 by linarith]; ring
  have hb_eq : 1 - arOptimalAlpha a b * b = -((b - a) / (b + a)) := by
    rw [arOptimalAlpha_def]; field_simp [hpos.ne', show b + a ≠ 0 by linarith]; ring
  have hnonneg : 0 ≤ (b - a) / (b + a) := div_nonneg (sub_nonneg.mpr hab) (by linarith)
  rw [ha_eq, hb_eq, abs_neg, abs_of_nonneg hnonneg, max_self] at hle
  exact hle

/-- Under tight spectral bounds `(a : 𝕜), (b : 𝕜) ∈ spectrum 𝕜 T`,
`‖1 - (α : 𝕜) • T‖ = max |1 - α * a| |1 - α * b|`. -/
theorem norm_one_sub_smul_eq_max_of_mem_spectrum {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {a b : ℝ} (hlo : (a : 𝕜) • (1 : E →L[𝕜] E) ≤ T) (hhi : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E))
    (ha_spec : (a : 𝕜) ∈ spectrum 𝕜 T) (hb_spec : (b : 𝕜) ∈ spectrum 𝕜 T) (α : ℝ) :
    ‖1 - (α : 𝕜) • T‖ = max |1 - α * a| |1 - α * b| :=
  le_antisymm (norm_one_sub_smul_le_max hT hlo hhi α)
    (max_le (abs_one_sub_mul_le_norm_one_sub_smul T ha_spec α)
      (abs_one_sub_mul_le_norm_one_sub_smul T hb_spec α))

/-- Under tight lower spectral bound `(a : 𝕜) ∈ spectrum 𝕜 T` and upper bound `T ≤ (b : 𝕜) • 1`,
`‖1 - α^* • T‖ = (b - a) / (b + a)`. -/
theorem norm_one_sub_arOptimalAlpha_smul_eq_of_mem_spectrum {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlo : (a : 𝕜) • (1 : E →L[𝕜] E) ≤ T)
    (hhi : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E)) (ha_spec : (a : 𝕜) ∈ spectrum 𝕜 T) :
    ‖1 - (arOptimalAlpha a b : 𝕜) • T‖ = (b - a) / (b + a) := by
  have hle := norm_one_sub_arOptimalAlpha_smul_le hT ha hab hlo hhi
  have hge := abs_one_sub_mul_le_norm_one_sub_smul T ha_spec (arOptimalAlpha a b)
  have hpos : 0 < a + b := by linarith
  have ha_eq : 1 - arOptimalAlpha a b * a = (b - a) / (b + a) := by
    rw [arOptimalAlpha_def]; field_simp [hpos.ne', show b + a ≠ 0 by linarith]; ring
  rw [ha_eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by linarith))] at hge
  exact le_antisymm hle hge

/-- Minimax inequality on `[a, b]`: `(b - a) / (b + a) ≤ max |1 - α * a| |1 - α * b|` for all
`α : ℝ`. -/
theorem minimax_one_sub_smul_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (α : ℝ) :
    (b - a) / (b + a) ≤ max |1 - α * a| |1 - α * b| := by
  let m := max |1 - α * a| |1 - α * b|
  have hm1 : -(m) ≤ 1 - α * a ∧ 1 - α * a ≤ m := abs_le.mp (le_max_left _ _)
  have hm2 : -(m) ≤ 1 - α * b ∧ 1 - α * b ≤ m := abs_le.mp (le_max_right _ _)
  have hb : 0 < b := ha.trans_le hab
  have hba : 0 < b + a := by linarith
  have h1 : (1 - α * a) * b - (1 - α * b) * a = b - a := by ring
  have h2 : (1 - α * a) * b - (1 - α * b) * a ≤ m * b + m * a := by nlinarith [hm1.2, hm2.1]
  exact (div_le_iff₀ hba).mpr (by linarith)

/-- Under tight spectral bounds `(a : 𝕜), (b : 𝕜) ∈ spectrum 𝕜 T`, `α^*` minimizes
`‖1 - (α : 𝕜) • T‖` over all `α : ℝ`. -/
theorem norm_one_sub_arOptimalAlpha_smul_le_norm_of_mem_spectrum {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlo : (a : 𝕜) • (1 : E →L[𝕜] E) ≤ T) (hhi : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E))
    (ha_spec : (a : 𝕜) ∈ spectrum 𝕜 T) (hb_spec : (b : 𝕜) ∈ spectrum 𝕜 T) (α : ℝ) :
    ‖1 - (arOptimalAlpha a b : 𝕜) • T‖ ≤ ‖1 - (α : 𝕜) • T‖ := by
  rw [norm_one_sub_arOptimalAlpha_smul_eq_of_mem_spectrum hT ha hab hlo hhi ha_spec]
  exact (minimax_one_sub_smul_le ha hab α).trans
    (max_le (abs_one_sub_mul_le_norm_one_sub_smul T ha_spec α)
      (abs_one_sub_mul_le_norm_one_sub_smul T hb_spec α))

end CompleteMinimax

end SingleLevelMinimax

/-! ### 2. Scalar-Per-Level Preconditioner `D_α = ⊕_k α_k I_{H_k}` -/

section MultiLevelScalarPrecond

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- Scalar-per-level block preconditioner `D_α = U⁻¹ ∘L (⊕_k α_k I_{H_k}) ∘L U`. -/
def arScalarPrecond (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (α : ℕ → ℝ)
    (hα_bdd : BddAbove (Set.range fun k ↦
      ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖)) : H →L[𝕜] H :=
  ((arHilbertSumEquiv hf hO).symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
    lp.mapCLM 2
      (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ le_ciSup hα_bdd k) ∘L
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2)

/-- Definitional equation for `arScalarPrecond`. -/
theorem arScalarPrecond_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part) (α : ℕ → ℝ)
    (hα_bdd : BddAbove (Set.range fun k ↦
      ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖)) :
    arScalarPrecond hf hO α hα_bdd =
      ((arHilbertSumEquiv hf hO).symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
        lp.mapCLM 2
          (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ le_ciSup hα_bdd k) ∘L
        (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) := by
  rfl

/-- Error operator norm formula for `D_α`: `‖1 - D_α ∘L S‖ = ⨆ k, ‖1 - α_k • S_k‖`. -/
theorem norm_one_sub_arScalarPrecond_comp_arFrameCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    (α : ℕ → ℝ)
    (hα_bdd : BddAbove (Set.range fun k ↦
      ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖)) :
    ‖1 - arScalarPrecond hf hO α hα_bdd ∘L arFrameCLM hf.isWeightedBessel‖ =
      ⨆ k : ℕ, ‖1 - (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k‖ := by
  let U := arHilbertSumEquiv hf hO
  have ⟨M, hM⟩ := hα_bdd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  have hK :
      ∀ k : ℕ, ‖1 - (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k‖ ≤ 1 + M * B := by
    intro k
    have hSk : ‖arLevelFrameCLM hf.isWeightedBessel I_part k‖ ≤ B :=
      norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k
    have hαk : ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ ≤ M :=
      hM ⟨k, rfl⟩
    have hprod : ‖(α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k‖ ≤ M * B := by
      have hid : (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k =
          ((α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)) ∘L
            arLevelFrameCLM hf.isWeightedBessel I_part k := by
        ext u; simp
      rw [hid]
      exact (opNorm_comp_le _ _).trans (mul_le_mul hαk hSk (norm_nonneg _) hM0)
    exact (norm_sub_le _ _).trans (add_le_add norm_id_le hprod)
  have hS : arFrameCLM hf.isWeightedBessel =
      ((U.symm : lp _ 2 →L[𝕜] H) ∘L
        lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel I_part k) hf.upper_pos.le
          (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k) ∘L
        (U : H →L[𝕜] lp _ 2)) := by
    ext x
    have hconj := congrArg (fun T ↦ ((U.symm : lp _ 2 →L[𝕜] H) ∘L T ∘L (U : H →L[𝕜] lp _ 2)) x)
      (conj_arHilbertSumEquiv_arFrameCLM hf hO)
    simpa [U] using hconj
  have hconj : 1 - arScalarPrecond hf hO α hα_bdd ∘L arFrameCLM hf.isWeightedBessel =
      ((U.symm : lp _ 2 →L[𝕜] H) ∘L
        lp.mapCLM 2 (fun k ↦ 1 - (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k)
          (add_nonneg zero_le_one (mul_nonneg hM0 hf.upper_pos.le)) hK ∘L
        (U : H →L[𝕜] lp _ 2)) := by
    rw [arScalarPrecond_def, hS]
    ext x
    let IdBlk := lp.mapCLM 2
      (fun k ↦ ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
      zero_le_one fun _ ↦ norm_id_le
    let DαBlk := lp.mapCLM 2
      (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ le_ciSup hα_bdd k)
    let SBlk := lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel I_part k)
      hf.upper_pos.le (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k)
    let ErrBlk := lp.mapCLM 2
      (fun k ↦ 1 - (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k)
      (add_nonneg zero_le_one (mul_nonneg hM0 hf.upper_pos.le)) hK
    have hid : x = U.symm (IdBlk (U x)) := by
      have h1 : IdBlk (U x) = U x := by ext k; simp [IdBlk]
      rw [h1, U.symm_apply_apply]
    rw [sub_apply, one_apply_eq_self]
    nth_rw 1 [hid]
    change U.symm (IdBlk (U x)) - U.symm (DαBlk (U (U.symm (SBlk (U x))))) =
      U.symm (ErrBlk (U x))
    rw [U.apply_symm_apply, ← map_sub]
    congr 1
  rw [hconj, conj_hilbertEquiv_norm U, lp.norm_mapCLM]

/-- Automatic uniform boundedness of `α_k^* • id_{H_k}` across all levels `k : ℕ`. -/
theorem bddAbove_arOptimalAlpha_norm (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k B_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k) (hAB_k : ∀ k, A_k k ≤ B_k k)
    (hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel I_part k ≤
      (B_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
        ↥(arLevelSubspace 𝕜 f I_part k))) :
    BddAbove (Set.range fun k ↦
      ‖(arOptimalAlpha (A_k k) (B_k k) : 𝕜) •
        ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖) := by
  refine ⟨2 / A, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases subsingleton_or_nontrivial ↥(arLevelSubspace 𝕜 f I_part k) with hsub | hnt
  · rw [Subsingleton.elim ((arOptimalAlpha (A_k k) (B_k k) : 𝕜) •
        ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)) 0, norm_zero]
    exact div_nonneg (by norm_num) hf.lower_pos.le
  · obtain ⟨u, hu⟩ := exists_ne (0 : ↥(arLevelSubspace 𝕜 f I_part k))
    have hlo_u := (lowerFormBoundOn_iff _ ⊤ A).mp ((ofReal_smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)).mp
      (smul_one_le_arLevelFrameCLM hf hO k)) u Submodule.mem_top
    have hhi_u := (upperFormBoundOn_iff _ ⊤ (B_k k)).mp ((le_ofReal_smul_one_iff_upperFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)).mp (hhi k)) u Submodule.mem_top
    have hAB : A ≤ B_k k := le_of_mul_le_mul_right (hlo_u.trans hhi_u)
      (sq_pos_of_pos (norm_pos_iff.mpr hu))
    have hα_pos : 0 < arOptimalAlpha (A_k k) (B_k k) := by
      have : 0 < A_k k + B_k k := by linarith [hAk k, hAB_k k]
      rw [arOptimalAlpha_def]; positivity
    refine (opNorm_smul_le _ _).trans ?_
    rw [RCLike.norm_ofReal, abs_of_pos hα_pos]
    refine (mul_le_of_le_one_right hα_pos.le norm_id_le).trans ?_
    rw [arOptimalAlpha_def]
    exact div_le_div_of_nonneg_left (by norm_num) hf.lower_pos (by linarith [hAk k])

/-- Global upper bound `‖1 - D_{α^*} ∘L S‖ ≤ ⨆ k, (B_k k - A_k k) / (B_k k + A_k k)`. -/
theorem norm_arScalarPrecondError_optimal_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k B_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k) (hAB_k : ∀ k, A_k k ≤ B_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel I_part k ≤
      (B_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
        ↥(arLevelSubspace 𝕜 f I_part k))) :
    ‖1 - arScalarPrecond hf hO (fun k ↦ arOptimalAlpha (A_k k) (B_k k))
        (bddAbove_arOptimalAlpha_norm hf hO hAk hAB_k hhi) ∘L arFrameCLM hf.isWeightedBessel‖ ≤
      ⨆ k : ℕ, (B_k k - A_k k) / (B_k k + A_k k) := by
  rw [norm_one_sub_arScalarPrecond_comp_arFrameCLM]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ (B_k k - A_k k) / (B_k k + A_k k)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (div_le_one (by linarith [hAk k, hAB_k k])).mpr (by linarith [hAk k])
  refine Real.iSup_le (fun k ↦ ?_) (Real.iSup_nonneg fun k ↦
    div_nonneg (sub_nonneg.mpr (hAB_k k)) (by linarith [hAk k, hAB_k k]))
  exact (norm_one_sub_arOptimalAlpha_smul_le (isSelfAdjoint_arLevelFrameCLM _ _ k)
    (hAk k) (hAB_k k) (hlow k) (hhi k)).trans (le_ciSup hbdd k)

/-- Global tight-spectral equality
`‖1 - D_{α^*} ∘L S‖ = ⨆ k, (B_k k - A_k k) / (B_k k + A_k k)`. -/
theorem norm_arScalarPrecondError_optimal_eq
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k B_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k) (hAB_k : ∀ k, A_k k ≤ B_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel I_part k ≤
      (B_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
        ↥(arLevelSubspace 𝕜 f I_part k)))
    (hAk_spec : ∀ k, (A_k k : 𝕜) ∈ spectrum 𝕜 (arLevelFrameCLM hf.isWeightedBessel I_part k)) :
    ‖1 - arScalarPrecond hf hO (fun k ↦ arOptimalAlpha (A_k k) (B_k k))
        (bddAbove_arOptimalAlpha_norm hf hO hAk hAB_k hhi) ∘L arFrameCLM hf.isWeightedBessel‖ =
      ⨆ k : ℕ, (B_k k - A_k k) / (B_k k + A_k k) := by
  rw [norm_one_sub_arScalarPrecond_comp_arFrameCLM]
  refine congrArg iSup (funext fun k ↦ ?_)
  exact norm_one_sub_arOptimalAlpha_smul_eq_of_mem_spectrum
    (isSelfAdjoint_arLevelFrameCLM _ _ k) (hAk k) (hAB_k k) (hlow k) (hhi k) (hAk_spec k)

/-- Global minimax optimality of `D_{α^*}` over all bounded scalar-per-level preconditioners `D_α`
under tight spectral endpoint bounds. -/
theorem norm_arScalarPrecondError_optimal_le_norm
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k B_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k) (hAB_k : ∀ k, A_k k ≤ B_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel I_part k ≤
      (B_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
        ↥(arLevelSubspace 𝕜 f I_part k)))
    (hAk_spec : ∀ k, (A_k k : 𝕜) ∈ spectrum 𝕜 (arLevelFrameCLM hf.isWeightedBessel I_part k))
    (hBk_spec : ∀ k, (B_k k : 𝕜) ∈ spectrum 𝕜 (arLevelFrameCLM hf.isWeightedBessel I_part k))
    (α : ℕ → ℝ) (hα_bdd : BddAbove (Set.range fun k ↦
      ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖)) :
    ‖1 - arScalarPrecond hf hO (fun k ↦ arOptimalAlpha (A_k k) (B_k k))
        (bddAbove_arOptimalAlpha_norm hf hO hAk hAB_k hhi) ∘L arFrameCLM hf.isWeightedBessel‖ ≤
      ‖1 - arScalarPrecond hf hO α hα_bdd ∘L arFrameCLM hf.isWeightedBessel‖ := by
  rw [norm_one_sub_arScalarPrecond_comp_arFrameCLM, norm_one_sub_arScalarPrecond_comp_arFrameCLM]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦
      ‖1 - (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k‖) := by
    obtain ⟨M, hM⟩ := hα_bdd
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
    refine ⟨1 + M * B, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hid : (α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k =
        ((α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)) ∘L
          arLevelFrameCLM hf.isWeightedBessel I_part k := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    have h1 := norm_sub_le (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] _)
      ((α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k)
    have h2 : ‖(α k : 𝕜) • arLevelFrameCLM hf.isWeightedBessel I_part k‖ ≤ M * B := by
      rw [hid]
      exact (opNorm_comp_le _ _).trans
        (mul_le_mul (hM ⟨k, rfl⟩) (norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k)
          (norm_nonneg _) hM0)
    exact h1.trans (add_le_add norm_id_le h2)
  refine Real.iSup_le (fun k ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  exact (norm_one_sub_arOptimalAlpha_smul_le_norm_of_mem_spectrum
    (isSelfAdjoint_arLevelFrameCLM _ _ k) (hAk k) (hAB_k k) (hlow k) (hhi k)
    (hAk_spec k) (hBk_spec k) (α k)).trans (le_ciSup hbdd k)

end MultiLevelScalarPrecond

/-! ### 3. Counterexamples to Proposition 2.3(ii) (Note 2) -/

section Erratum2Counterexamples

/-- Real sequence Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev ce2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Orthonormal coordinate basis `e_k = lp.single 2 k 1` viewed as a multi-level `AR`-frame. -/
def ce2Frame (k : ℕ) : ce2Space := lp.single 2 k 1

/-- Uniform positive weights `w _ = 2`. -/
def ce2Weights (_ : ℕ) : ℝ := 2

/-- Singleton level partition `ce2Partition k = {k}`. -/
def ce2Partition (k : ℕ) : Set ℕ := {k}

private lemma isIndexPartition_ce2Partition : IsIndexPartition ce2Partition := by
  rw [isIndexPartition_iff]
  refine ⟨fun j k hjk ↦ ?_, Set.eq_univ_iff_forall.mpr fun k ↦ Set.mem_iUnion.mpr ⟨k, rfl⟩⟩
  rw [Function.onFun, Set.disjoint_left]
  intro i hij hik
  exact hjk (hij.symm.trans hik)

/-- `(ce2Frame, ce2Weights, ce2Partition)` is a `2`-tight `AR`-frame on `ℓ²(ℕ, ℝ)` with
`A = B = 2`. -/
theorem isARFrameWithBounds_ce2Frame :
    IsARFrameWithBounds ℝ ce2Frame ce2Weights ce2Partition 2 2 := by
  refine isARFrameWithBounds_iff.mpr
    ⟨fun _ ↦ by norm_num [ce2Weights], isIndexPartition_ce2Partition, by norm_num, by norm_num,
      fun x ↦ ?_⟩
  have hsum_lvl : ∀ k : ℕ, Summable (fun i : ↥(ce2Partition k) ↦
      ce2Weights i * ‖⟪ce2Frame i, x⟫_ℝ‖ ^ 2) := fun k ↦
    have : Finite ↥(ce2Partition k) := Finite.of_equiv Unit
      ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun p ↦ Subtype.ext (p.2 : p.1 = k).symm⟩
    Summable.of_finite
  have htsum_lvl : ∀ k : ℕ, (∑' i : ↥(ce2Partition k),
      ce2Weights i * ‖⟪ce2Frame i, x⟫_ℝ‖ ^ 2) = 2 * ‖x k‖ ^ 2 := fun k ↦ by
    let heqv : Unit ≃ ↥(ce2Partition k) :=
      ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun p ↦ Subtype.ext (p.2 : p.1 = k).symm⟩
    rw [← heqv.tsum_eq, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    dsimp [heqv]
    simp [ce2Weights, ce2Frame, lp.inner_single_left]
  have hx_sum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
  have hx_tsum : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := (lp_norm_sq_eq_tsum_scalar x).symm
  refine ⟨hsum_lvl, by simp_rw [htsum_lvl]; exact hx_sum.mul_left 2, ?_, ?_⟩ <;>
    · simp_rw [htsum_lvl, tsum_mul_left, hx_tsum]; exact le_rfl

/-- Orthogonal decomposition holds for `ce2Frame` and `ce2Partition`. -/
theorem isOrthogonalLevelDecomp_ce2Frame : IsOrthogonalLevelDecomp ℝ ce2Frame ce2Partition := by
  rw [isOrthogonalLevelDecomp_iff_inner_eq_zero]
  intro k j hkj i hi i' hi'
  have hik : i = k := hi
  have hjk : i' = j := hi'
  subst hik; subst hjk
  rw [ce2Frame, ce2Frame, lp.inner_single_left, lp.single_apply_ne 2 i' 1 hkj, inner_zero_right]

private lemma nontrivial_ce2LevelSubspace (k : ℕ) :
    Nontrivial ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) := by
  refine ⟨⟨⟨ce2Frame k, mem_arLevelSubspace_of_mem (rfl : k ∈ ce2Partition k)⟩, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun z : ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) ↦ (z : ce2Space) k) h
  simp [ce2Frame] at h0

private lemma ce2_levelFrameCLM_eq (k : ℕ) :
    arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) := by
  refine ContinuousLinearMap.ext fun u ↦ Subtype.ext ?_
  have hsum := hasSum_coe_arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel
    ce2Partition k u
  let heqv : Unit ≃ ↥(ce2Partition k) :=
    ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun p ↦ Subtype.ext (p.2 : p.1 = k).symm⟩
  have hu_span : (u : ce2Space) = (u : ce2Space) k • ce2Frame k := by
    have hsub : arLevelSubspace ℝ ce2Frame ce2Partition k ≤ Submodule.span ℝ {ce2Frame k} := by
      rw [arLevelSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        (Submodule.span ℝ {ce2Frame k}).isClosed_of_finiteDimensional
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hjk : j = k := hj
      subst hjk
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub u.2)
    have hck : (u : ce2Space) k = c := by
      have h := congrArg (fun z : ce2Space ↦ z k) hc.symm
      simpa [ce2Frame] using h
    rw [hck, hc]
  have hS : (arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k u :
      ce2Space) = (2 : ℝ) • ((u : ce2Space) k • ce2Frame k) := by
    rw [← hsum.tsum_eq, ← heqv.tsum_eq, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    dsimp [heqv]
    simp [ce2Weights, ce2Frame, lp.inner_single_left, smul_smul]
  rw [hS, ← hu_span]
  rfl

/-- For `P_α = ⊕_k α_k S_k⁻¹` on `ce2Frame` with tight bounds `A_k = B_k = 2`, `α_k^* = 1 / 2`
gives `‖1 - P_{α^*} ∘L S‖ = 1 / 2 ≠ 0 = ⨆ k, (B_k - A_k) / (B_k + A_k)`. -/
theorem norm_one_sub_ce2_arBlockPrecond_comp_arFrameCLM :
    let hlow : ∀ k, (fun _ : ℕ ↦ (2 : ℝ)) k •
        (1 : ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) →L[ℝ] _) ≤
        arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k :=
      fun k ↦ smul_one_le_arLevelFrameCLM isARFrameWithBounds_ce2Frame
        isOrthogonalLevelDecomp_ce2Frame k
    let hb : BddAbove (Set.range fun _ : ℕ ↦ arOptimalAlpha 2 2 / (2 : ℝ)) :=
      ⟨1 / 4, by rintro _ ⟨_, rfl⟩; norm_num [arOptimalAlpha]⟩
    ‖1 - arBlockPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
        (A_k := fun _ ↦ 2) (fun _ ↦ by norm_num) hlow
        (α := fun _ ↦ arOptimalAlpha 2 2) (fun _ ↦ by dsimp [arOptimalAlpha]; norm_num)
        hb ∘L
        arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ = 1 / 2 ∧
      (⨆ _k : ℕ, ((2 : ℝ) - 2) / (2 + 2)) = 0 := by
  intro hlow hb
  refine ⟨?_, by norm_num [ciSup_const]⟩
  rw [norm_one_sub_arBlockPrecond_comp_arFrameCLM]
  have heq : ∀ k : ℕ, ‖((1 - arOptimalAlpha 2 2 : ℝ) : ℝ) •
      ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)‖ = 1 / 2 := fun k ↦ by
    have : Nontrivial ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) := nontrivial_ce2LevelSubspace k
    have h1 : ‖ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)‖ = 1 :=
      ContinuousLinearMap.norm_id
    rw [norm_smul, Real.norm_eq_abs, h1, mul_one, arOptimalAlpha_def]
    norm_num
  exact (congrArg iSup (funext heq)).trans ciSup_const

/-- On `ce2Frame`, `α_k^* = 1 / 2` is strictly suboptimal for `P_α = ⊕_k α_k S_k⁻¹`, since
`α_k = 1` achieves exact zero error. -/
theorem norm_one_sub_ce2_arBlockPrecond_strictly_suboptimal :
    let hlow : ∀ k, (fun _ : ℕ ↦ (2 : ℝ)) k •
        (1 : ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) →L[ℝ] _) ≤
        arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k :=
      fun k ↦ smul_one_le_arLevelFrameCLM isARFrameWithBounds_ce2Frame
        isOrthogonalLevelDecomp_ce2Frame k
    let hb1 : BddAbove (Set.range fun _ : ℕ ↦ (1 : ℝ) / (2 : ℝ)) :=
      ⟨1 / 2, by rintro _ ⟨_, rfl⟩; norm_num⟩
    let hbOpt : BddAbove (Set.range fun _ : ℕ ↦ arOptimalAlpha 2 2 / (2 : ℝ)) :=
      ⟨1 / 4, by rintro _ ⟨_, rfl⟩; norm_num [arOptimalAlpha]⟩
    ‖1 - arBlockPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
        (A_k := fun _ ↦ 2) (fun _ ↦ by norm_num) hlow
        (α := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hb1 ∘L
        arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ <
      ‖1 - arBlockPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
        (A_k := fun _ ↦ 2) (fun _ ↦ by norm_num) hlow
        (α := fun _ ↦ arOptimalAlpha 2 2) (fun _ ↦ by dsimp [arOptimalAlpha]; norm_num)
        hbOpt ∘L
        arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ := by
  intro hlow hb1 hbOpt
  rw [norm_one_sub_arBlockPrecond_comp_arFrameCLM_one,
    norm_one_sub_ce2_arBlockPrecond_comp_arFrameCLM.1]
  norm_num

/-- With loose bounds `A_k = 1, B_k = 5` on `S_k = 2 I` for `ce2Frame`, the scalar
preconditioner `D_{α^*}` yields `‖1 - D_{α^*} ∘L S‖ = 1 / 3 ≠ 2 / 3 = (5 - 1) / (5 + 1)` and
is strictly beaten by `α = 1 / 2`. -/
theorem norm_ce2_scalarError_loose_bounds_ne_and_suboptimal :
    let hb1 : BddAbove (Set.range fun k : ℕ ↦
        ‖(arOptimalAlpha 1 5 : ℝ) •
          ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)‖) :=
      ⟨1 / 3, by
        rintro _ ⟨_, rfl⟩
        refine (opNorm_smul_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ?_
        rw [Real.norm_eq_abs, arOptimalAlpha_def]
        norm_num⟩
    let hb2 : BddAbove (Set.range fun k : ℕ ↦
        ‖(1 / 2 : ℝ) •
          ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)‖) :=
      ⟨1 / 2, by
        rintro _ ⟨_, rfl⟩
        refine (opNorm_smul_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ?_
        rw [Real.norm_eq_abs]
        norm_num⟩
    ‖1 - arScalarPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
        (fun _ ↦ arOptimalAlpha 1 5) hb1 ∘L
        arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ = 1 / 3 ∧
      (⨆ _k : ℕ, ((5 : ℝ) - 1) / (5 + 1)) = 2 / 3 ∧
      ‖1 - arScalarPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
          (fun _ ↦ 1 / 2) hb2 ∘L arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ <
        ‖1 - arScalarPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
          (fun _ ↦ arOptimalAlpha 1 5) hb1 ∘L
          arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ := by
  intro hb1 hb2
  have hnorm1 : ∀ k : ℕ, ‖1 - (arOptimalAlpha 1 5 : ℝ) •
      arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k‖ = 1 / 3 := by
    intro k
    rw [ce2_levelFrameCLM_eq k]
    have heq : (1 : ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) →L[ℝ] _) -
        (arOptimalAlpha 1 5 : ℝ) • ((2 : ℝ) •
          ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)) =
        (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      have hc : (1 : ℝ) - arOptimalAlpha 1 5 * 2 = 1 / 3 := by norm_num [arOptimalAlpha_def]
      calc u - (arOptimalAlpha 1 5 * 2) • u
          = (1 : ℝ) • u - (arOptimalAlpha 1 5 * 2) • u := by rw [one_smul]
        _ = ((1 : ℝ) - arOptimalAlpha 1 5 * 2) • u := (sub_smul _ _ _).symm
        _ = (1 / 3 : ℝ) • u := by rw [hc]
    have : Nontrivial ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) := nontrivial_ce2LevelSubspace k
    have h1 : ‖ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)‖ = 1 :=
      ContinuousLinearMap.norm_id
    rw [heq, norm_smul, Real.norm_eq_abs, h1]
    norm_num
  have hnorm2 : ∀ k : ℕ, ‖1 - (1 / 2 : ℝ) •
      arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k‖ = 0 := by
    intro k
    rw [ce2_levelFrameCLM_eq k]
    have heq : (1 : ↥(arLevelSubspace ℝ ce2Frame ce2Partition k) →L[ℝ] _) -
        (1 / 2 : ℝ) • ((2 : ℝ) •
          ContinuousLinearMap.id ℝ ↥(arLevelSubspace ℝ ce2Frame ce2Partition k)) = 0 := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply,
        zero_apply, smul_smul]
      norm_num
    rw [heq, norm_zero]
  have h1 : ‖1 - arScalarPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
      (fun _ ↦ arOptimalAlpha 1 5) hb1 ∘L
      arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ = 1 / 3 := by
    rw [norm_one_sub_arScalarPrecond_comp_arFrameCLM]
    calc (⨆ k : ℕ, ‖1 - (arOptimalAlpha 1 5 : ℝ) •
            arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k‖)
        = ⨆ _k : ℕ, (1 / 3 : ℝ) := congrArg iSup (funext hnorm1)
      _ = 1 / 3 := ciSup_const
  have h2 : ‖1 - arScalarPrecond isARFrameWithBounds_ce2Frame isOrthogonalLevelDecomp_ce2Frame
      (fun _ ↦ 1 / 2) hb2 ∘L arFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel‖ = 0 := by
    rw [norm_one_sub_arScalarPrecond_comp_arFrameCLM]
    calc (⨆ k : ℕ, ‖1 - (1 / 2 : ℝ) •
            arLevelFrameCLM isARFrameWithBounds_ce2Frame.isWeightedBessel ce2Partition k‖)
        = ⨆ _k : ℕ, (0 : ℝ) := congrArg iSup (funext hnorm2)
      _ = 0 := ciSup_const
  refine ⟨h1, by norm_num [ciSup_const], ?_⟩
  rw [h1, h2]
  norm_num

end Erratum2Counterexamples

end Papers.arxiv_2608_18879

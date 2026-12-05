module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.Moments
public import Papers.arxiv_2602_10949.SphericalStationary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2602_10949.SphericalDoeblin
import Papers.arxiv_2602_10949.SphericalDoeblinHelpers

/-!
# Strict CLT Variance Positivity Support Witnesses

Support-point non-coboundary witnesses guaranteeing strict CLT variance positivity for generalized
Leaky ReLU random walks on `RaySpace d` under entrywise (`EntryDensityAssumptions`) and
scaled-orthogonal (`OrthogonalDensityAssumptions`, `1 ≤ d`, `|α| ≠ 1`) density assumptions for
Constantin Kogler, Tassilo Schwarz, and Samuel Kittle,
*Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU
Networks* (`arXiv:2602.10949v2`), formalized under standard Lean axioms.

- **Main declarations**: `exists_ne_support_of_entryDensity`,
  `exists_ne_support_of_orthogonalDensity`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{ExplicitLeakyReLUCLT}`
  (`main.tex:315-320`), `\label{LemmaGeneralCLT}` (`LLNandCLTProof.tex:624-629`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixGroups Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private def eZero (d : ℕ) [NeZero d] : USphere[d] :=
  ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private lemma uSphere_one_eq_or_neg (u : USphere[1]) : u = eZero 1 ∨ u = -eZero 1 := by
  have hsq : u.1.ofLp 0 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u.1
    rw [norm_eq_of_mem_sphere u, one_pow, Fin.sum_univ_one] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  rcases sq_eq_one_iff.mp hsq with hu | hu
  · left; ext i; rw [Subsingleton.elim i 0, hu]; simp [eZero]
  · right; ext i; rw [Subsingleton.elim i 0]
    change u.1.ofLp 0 = -(eZero 1).1.ofLp 0
    rw [hu]; simp [eZero]

private lemma genLeakyReLU_of_nonneg (α₁ α₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    genLeakyReLU α₁ α₂ t = max α₁ α₂ * t := by
  rw [genLeakyReLU_apply, max_mul_of_nonneg _ _ ht]

private lemma genLeakyReLU_of_nonpos (α₁ α₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    genLeakyReLU α₁ α₂ t = min α₁ α₂ * t := by
  rw [genLeakyReLU_apply]
  rcases le_total α₁ α₂ with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_right h ht)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_right h ht)]

private lemma phiSphere_eq_self_of_nonneg {d : ℕ} {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hM : 0 < max α₁ α₂) {u : USphere[d]} (hu : ∀ i : Fin d, 0 ≤ u.1.ofLp i) :
    phiSphere α₁ α₂ h₁ h₂ u = u := by
  have hact : applyActivation (genLeakyReLU α₁ α₂) u.1 = max α₁ α₂ • u.1 := by
    ext i
    rw [applyActivation_ofLp, genLeakyReLU_of_nonneg α₁ α₂ (hu i), PiLp.smul_apply, smul_eq_mul]
  have hu0 : (u : Euc[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
  rw [phiSphere_def]
  simp_rw [hact]
  rw [normalizeSphere_smul_of_pos hM u.1 hu0, normalizeSphere_coe_sphere u]

private lemma exists_mem_support_of_isProbabilityMeasure {d : ℕ} (ν : Measure (RaySpace d))
    [IsProbabilityMeasure ν] : ∃ r₀ : RaySpace d, r₀ ∈ ν.support := by
  by_contra h
  push Not at h
  have hcov : ∀ r : RaySpace d, ∃ U : Set (RaySpace d), IsOpen U ∧ r ∈ U ∧ ν U = 0 := by
    intro r
    have hnot := h r
    rw [Measure.mem_support_iff_forall] at hnot
    push Not at hnot
    obtain ⟨s, hs, h0⟩ := hnot
    obtain ⟨U, hUs, hUopen, hrU⟩ := mem_nhds_iff.mp hs
    exact ⟨U, hUopen, hrU, le_antisymm ((measure_mono hUs).trans h0) bot_le⟩
  choose U hUopen hrU hU0 using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun r _ ↦ mem_iUnion.mpr ⟨r, hrU r⟩)
  have hle : (1 : ℝ≥0∞) ≤ 0 := calc
    (1 : ℝ≥0∞) = ν univ := measure_univ.symm
    _ ≤ ν (⋃ r ∈ t, U r) := measure_mono ht
    _ ≤ ∑ r ∈ t, ν (U r) := measure_biUnion_finset_le _ _
    _ = 0 := by simp [hU0]
  exact one_ne_zero (le_antisymm hle bot_le)

/-- Non-coboundary support witness under `EntryDensityAssumptions d μ`: `(ε / 2) • 1` and
`(ε / 4) • 1` both lie in `(matrixToGLMeasure μ).support`, induce the same ray action, and differ
in `homCocycle` by `Real.log 2 > 0`. -/
theorem exists_ne_support_of_entryDensity {d : ℕ} {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν] (ψ : C(RaySpace d, ℝ)) (lam : ℝ) :
    ∃ r₀ ∈ ν.support, ∃ W₀ ∈ (matrixToGLMeasure μ).support,
      homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀) r₀ - ψ r₀ +
        ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀ • r₀) ≠ lam := by
  obtain ⟨r₀, hr₀⟩ := exists_mem_support_of_isProbabilityMeasure ν
  obtain ⟨_, q, _, _, _, hμ_eq, ε, hε, δ₀, hδ₀, hq_loc⟩ :=
    hμ.exists_jointDensity_and_absolutelyContinuous
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε4_pos : 0 < ε / 4 := by positivity
  let W₁ : GLMat[d] := ⟨(ε / 2) • (1 : Mat[d]), (ε / 2)⁻¹ • (1 : Mat[d]),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hε2_pos.ne', one_smul, mul_one],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hε2_pos.ne', one_smul, mul_one]⟩
  let W₂ : GLMat[d] := ⟨(ε / 4) • (1 : Mat[d]), (ε / 4)⁻¹ • (1 : Mat[d]),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hε4_pos.ne', one_smul, mul_one],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hε4_pos.ne', one_smul, mul_one]⟩
  have hmem_supp : ∀ W : GLMat[d], (∀ i j : Fin d, |(W : Mat[d]) i j| < ε) →
      W ∈ (matrixToGLMeasure μ).support := by
    intro W hW
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, hWU₀⟩ := mem_nhds_iff.mp hU
    let C : Set Mat[d] := ⋂ i : Fin d, ⋂ j : Fin d, {M : Mat[d] | |M i j| < ε}
    have hC_open : IsOpen C := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (continuous_id.matrix_elem i j).abs continuous_const
    have hV_open : IsOpen ((Units.val '' U₀) ∩ C) :=
      ((IsOpenUnits.isOpenEmbedding_unitsVal (M := Mat[d])).isOpen_iff_image_isOpen.mp
        hU₀_open).inter hC_open
    have hW_mem_V : (W : Mat[d]) ∈ (Units.val '' U₀) ∩ C := by
      refine ⟨⟨W, hWU₀, rfl⟩, ?_⟩
      simp only [C, mem_iInter, mem_ofPred_eq]
      exact hW
    have hvol_pos : 0 < (volume : Measure Mat[d]) ((Units.val '' U₀) ∩ C) := by
      have hmp := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
      have hof_cont : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat[d]) :=
        continuous_matrixOf.mpr continuous_id
      rw [← hmp.map_eq,
        Measure.map_apply (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ).measurable
          hV_open.measurableSet, Matrix.coe_ofMeasurableEquiv]
      exact (hV_open.preimage hof_cont).measure_pos _ ⟨fun i j ↦ (W : Mat[d]) i j, hW_mem_V⟩
    have hge : ENNReal.ofReal δ₀ * (volume : Measure Mat[d]) ((Units.val '' U₀) ∩ C) ≤
        matrixToGLMeasure μ U := by
      calc ENNReal.ofReal δ₀ * (volume : Measure Mat[d]) ((Units.val '' U₀) ∩ C)
          = ∫⁻ _ in (Units.val '' U₀) ∩ C, ENNReal.ofReal δ₀ ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ M in (Units.val '' U₀) ∩ C, ENNReal.ofReal (q M) ∂volume := by
            refine setLIntegral_mono' hV_open.measurableSet fun M hM ↦
              ENNReal.ofReal_le_ofReal (hq_loc M fun i j ↦ ?_)
            have hMC := hM.2
            simp only [C, mem_iInter, mem_ofPred_eq] at hMC
            exact (hMC i j).le
        _ = μ ((Units.val '' U₀) ∩ C) := by
            rw [hμ_eq, withDensity_apply _ hV_open.measurableSet]
        _ ≤ μ (Units.val '' U) :=
            measure_mono (inter_subset_left.trans (image_mono hU₀_sub))
        _ = matrixToGLMeasure μ U := (matrixToGLMeasure_apply μ U).symm
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ₀).ne' hvol_pos.ne') hge
  have hW₁_supp : W₁ ∈ (matrixToGLMeasure μ).support := hmem_supp W₁ fun i j ↦ by
    change |((ε / 2) • (1 : Mat[d])) i j| < ε
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, abs_of_pos hε2_pos]
      linarith
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, abs_zero]
      exact hε
  have hW₂_supp : W₂ ∈ (matrixToGLMeasure μ).support := hmem_supp W₂ fun i j ↦ by
    change |((ε / 4) • (1 : Mat[d])) i j| < ε
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, abs_of_pos hε4_pos]
      linarith
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, abs_zero]
      exact hε
  have hf₁_eq : ∀ x : Euc[d],
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₁ x = (2 : ℝ) • genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂ x := by
    intro x
    have hmat_smul (c : ℝ) : matAct (c • (1 : Mat[d])) x = c • x := by
      have h1 : matAct (c • (1 : Mat[d])) x = c • matAct (1 : Mat[d]) x := by
        rw [matAct_apply, map_smul, LinearMap.smul_apply, matAct_apply]
      rw [h1, matAct_one]
    have hmat : matAct (W₁ : Mat[d]) x = (2 : ℝ) • matAct (W₂ : Mat[d]) x := by
      change matAct ((ε / 2) • (1 : Mat[d])) x = (2 : ℝ) • matAct ((ε / 4) • (1 : Mat[d])) x
      rw [hmat_smul (ε / 2), hmat_smul (ε / 4), smul_smul]
      congr 1; ring
    simp only [genLeakyReLUPosHom_apply]
    rw [hmat, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ zero_lt_two]
  let u₀ : USphere[d] := (sphereHomeomorphRaySpace d).symm r₀
  have hu₀ : sphereHomeomorphRaySpace d u₀ = r₀ := (sphereHomeomorphRaySpace d).apply_symm_apply _
  have hsmul_eq : genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₁ • r₀ =
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂ • r₀ := by
    rw [← hu₀]
    change rayMk (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₁ u₀.1) _ =
      rayMk (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂ u₀.1) _
    simp_rw [hf₁_eq u₀.1]
    exact rayMk_smul_of_pos zero_lt_two _
  have hcoc_eq : homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₁) r₀ =
      Real.log 2 + homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂) r₀ := by
    have hW₂_ne : genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂ u₀.1 ≠ 0 :=
      (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂).map_ne_zero
        (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u₀]; exact one_ne_zero))
    rw [← hu₀, homCocycle_sphereHomeomorphRaySpace, homCocycle_sphereHomeomorphRaySpace,
      hf₁_eq u₀.1, norm_smul, Real.norm_of_nonneg zero_le_two,
      Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hW₂_ne)]
  by_cases h2 : homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂) r₀ - ψ r₀ +
      ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₂ • r₀) = lam
  · refine ⟨r₀, hr₀, W₁, hW₁_supp, ?_⟩
    rw [hcoc_eq, hsmul_eq]
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · exact ⟨r₀, hr₀, W₂, hW₂_supp, h2⟩

private def glOfOrth {d : ℕ} (η : ℝ) (hη : 0 < η) (Q : Orth[d]) : GLMat[d] :=
  ⟨η • (Q : Mat[d]), η⁻¹ • ((Q⁻¹ : Orth[d]) : Mat[d]),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hη.ne', one_smul, ← Submonoid.coe_mul,
      mul_inv_cancel, Submonoid.coe_one],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hη.ne', one_smul, ← Submonoid.coe_mul,
      inv_mul_cancel, Submonoid.coe_one]⟩

private lemma continuous_glOfOrth {d : ℕ} (η : ℝ) (hη : 0 < η) :
    Continuous (glOfOrth (d := d) η hη) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := Mat[d])).continuous_iff.mpr
    (continuous_subtype_val.const_smul η)

private lemma glOfOrth_mem_support_of_orthogonalDensity {d : ℕ} {η : ℝ} {μ : Measure Mat[d]}
    {p : Orth[d] → ℝ} {δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hμ_eq : μ = ((orthogonalHaarProbMeasure d).withDensity (fun Q ↦ ENNReal.ofReal (p Q))).map
      (fun Q : Orth[d] ↦ η • (Q : Mat[d])))
    (hp_glob : ∀ Q' : Orth[d], δ ≤ p Q') (Q : Orth[d]) :
    glOfOrth η hη Q ∈ (matrixToGLMeasure μ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hQU₀⟩ := mem_nhds_iff.mp hU
  let V : Set Orth[d] := glOfOrth η hη ⁻¹' U₀
  have hV_open : IsOpen V := hU₀_open.preimage (continuous_glOfOrth η hη)
  have hQV : Q ∈ V := hQU₀
  have hmO_pos : 0 < orthogonalHaarProbMeasure d V := hV_open.measure_pos _ ⟨Q, hQV⟩
  have hmap_meas : Measurable fun Q' : Orth[d] ↦ η • (Q' : Mat[d]) :=
    (continuous_subtype_val.const_smul η).measurable
  have hV_sub : V ⊆ (fun Q' : Orth[d] ↦ η • (Q' : Mat[d])) ⁻¹' (Units.val '' U₀) :=
    fun Q' hQ' ↦ ⟨glOfOrth η hη Q', hQ', rfl⟩
  have hU₀_img : MeasurableSet (Units.val '' U₀) :=
    ((IsOpenUnits.isOpenEmbedding_unitsVal (M := Mat[d])).isOpen_iff_image_isOpen.mp
      hU₀_open).measurableSet
  have hge : ENNReal.ofReal δ * orthogonalHaarProbMeasure d V ≤ matrixToGLMeasure μ U := by
    calc ENNReal.ofReal δ * orthogonalHaarProbMeasure d V
        = ∫⁻ _ in V, ENNReal.ofReal δ ∂(orthogonalHaarProbMeasure d) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ Q' in V, ENNReal.ofReal (p Q') ∂(orthogonalHaarProbMeasure d) :=
          setLIntegral_mono' hV_open.measurableSet fun Q' _ ↦
            ENNReal.ofReal_le_ofReal (hp_glob Q')
      _ = ((orthogonalHaarProbMeasure d).withDensity (fun Q' ↦ ENNReal.ofReal (p Q'))) V :=
          (withDensity_apply _ hV_open.measurableSet).symm
      _ ≤ ((orthogonalHaarProbMeasure d).withDensity (fun Q' ↦ ENNReal.ofReal (p Q')))
            ((fun Q' : Orth[d] ↦ η • (Q' : Mat[d])) ⁻¹' (Units.val '' U₀)) :=
          measure_mono hV_sub
      _ = μ (Units.val '' U₀) := by rw [hμ_eq, Measure.map_apply hmap_meas hU₀_img]
      _ ≤ μ (Units.val '' U) := measure_mono (image_mono hU₀_sub)
      _ = matrixToGLMeasure μ U := (matrixToGLMeasure_apply μ U).symm
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hmO_pos.ne') hge

private lemma smul_mem_support_of_isActionStationary {d : ℕ} {μ : Measure Mat[d]}
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hν : IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν)
    {r : RaySpace d} (hr : r ∈ ν.support) {W : GLMat[d]} (hW : W ∈ (matrixToGLMeasure μ).support) :
    genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r ∈ ν.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hmem⟩ := mem_nhds_iff.mp hU
  have hact_cont : Continuous fun p : GLMat[d] × RaySpace d ↦
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2 :=
    continuous_smul.comp
      (((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).comp continuous_fst).prodMk continuous_snd)
  have hpre_nhds : (fun p : GLMat[d] × RaySpace d ↦
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2) ⁻¹' U₀ ∈ 𝓝 (W, r) :=
    (hU₀_open.preimage hact_cont).mem_nhds hmem
  rw [nhds_prod_eq] at hpre_nhds
  obtain ⟨UW, hUW_nhds, Ur, hUr_nhds, hprod_sub⟩ := Filter.mem_prod_iff.mp hpre_nhds
  obtain ⟨VW, hVW_sub, hVW_open, hWVW⟩ := mem_nhds_iff.mp hUW_nhds
  obtain ⟨Vr, hVr_sub, hVr_open, hrVr⟩ := mem_nhds_iff.mp hUr_nhds
  have hVW_pos : 0 < matrixToGLMeasure μ VW :=
    (Measure.mem_support_iff_forall W).mp hW VW (hVW_open.mem_nhds hWVW)
  have hVr_pos : 0 < ν Vr :=
    (Measure.mem_support_iff_forall r).mp hr Vr (hVr_open.mem_nhds hrVr)
  have hν_eq : ν = ((matrixToGLMeasure μ).prod ν).map
      (fun p : GLMat[d] × RaySpace d ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2) := by
    have hst := (isActionStationary_iff.mp hν).symm
    rw [actionConv_def, leakyActionMeasure_def] at hst
    have hprod : ((matrixToGLMeasure μ).map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)).prod ν =
        ((matrixToGLMeasure μ).prod ν).map (Prod.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂) id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μa := matrixToGLMeasure μ)
        (μc := ν) (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable measurable_id
    rw [hprod, Measure.map_map measurable_action_uncurry
      ((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.prodMap measurable_id)] at hst
    exact hst
  have hU₀_eq : ν U₀ = ((matrixToGLMeasure μ).prod ν)
      ((fun p : GLMat[d] × RaySpace d ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2) ⁻¹' U₀) := by
    conv_lhs => rw [hν_eq]
    exact Measure.map_apply hact_cont.measurable hU₀_open.measurableSet
  have hge : matrixToGLMeasure μ VW * ν Vr ≤ ν U := by
    calc matrixToGLMeasure μ VW * ν Vr
        = ((matrixToGLMeasure μ).prod ν) (VW ×ˢ Vr) := (Measure.prod_prod VW Vr).symm
      _ ≤ ((matrixToGLMeasure μ).prod ν)
            ((fun p : GLMat[d] × RaySpace d ↦
              genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2) ⁻¹' U₀) :=
          measure_mono ((Set.prod_mono hVW_sub hVr_sub).trans hprod_sub)
      _ = ν U₀ := hU₀_eq.symm
      _ ≤ ν U := measure_mono hU₀_sub
  exact lt_of_lt_of_le (ENNReal.mul_pos hVW_pos.ne' hVr_pos.ne') hge

private def rotPlaneMat {d : ℕ} (a b : Fin d) (θ : ℝ) : Mat[d] :=
  Matrix.of fun i j ↦
    if i = a ∧ j = a then Real.cos θ
    else if i = a ∧ j = b then -Real.sin θ
    else if i = b ∧ j = a then Real.sin θ
    else if i = b ∧ j = b then Real.cos θ
    else if i = j then 1
    else 0

private lemma matAct_rotPlaneMat {d : ℕ} {a b : Fin d} (hab : a ≠ b) (θ : ℝ) (x : Euc[d])
    (i : Fin d) :
    (matAct (rotPlaneMat a b θ) x).ofLp i =
      if i = a then Real.cos θ * x.ofLp a - Real.sin θ * x.ofLp b
      else if i = b then Real.sin θ * x.ofLp a + Real.cos θ * x.ofLp b
      else x.ofLp i := by
  change ∑ j : Fin d, rotPlaneMat a b θ i j * x.ofLp j = _
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase b, rotPlaneMat i b θ i j * x.ofLp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [rotPlaneMat, hjb, hji, hji.symm]
    rw [hrest, add_zero]
    simp [rotPlaneMat, hab.symm]; ring
  · by_cases hib : i = b
    · subst hib
      simp only [hab.symm, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ i⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase a).erase i, rotPlaneMat a i θ i j * x.ofLp j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [rotPlaneMat, hab.symm, hji, hja, hji.symm]
      rw [hrest, add_zero]
      simp [rotPlaneMat, hab.symm]
    · simp only [hia, hib, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [rotPlaneMat, hia, hib]
      · intro j _ hji; simp [rotPlaneMat, hia, hib, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h

private lemma rotPlaneMat_mem_orth {d : ℕ} {a b : Fin d} (hab : a ≠ b) (θ : ℝ) :
    rotPlaneMat a b θ ∈ Orth[d] := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have htr : (rotPlaneMat a b θ)ᵀ = rotPlaneMat a b (-θ) := by
    ext i j
    simp only [Matrix.transpose_apply, rotPlaneMat, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
      neg_neg]
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;>
      by_cases hjb : j = b <;> simp_all [eq_comm]
  rw [htr]
  ext i j
  have heq : (rotPlaneMat a b θ * rotPlaneMat a b (-θ)) i j =
      (matAct (rotPlaneMat a b θ) (matAct (rotPlaneMat a b (-θ))
        (EuclideanSpace.single j (1 : ℝ)))).ofLp i := by
    rw [← matAct_mul]
    simp [Matrix.mul_apply, matAct_apply, Matrix.mulVec, dotProduct]
  rw [heq, matAct_rotPlaneMat hab θ]
  simp_rw [matAct_rotPlaneMat hab (-θ)]
  simp only [Real.cos_neg, Real.sin_neg, Matrix.one_apply]
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i
    · subst hja
      simp only [↓reduceIte, hab.symm, PiLp.ofLp_single, Pi.single_apply, mul_one]
      have := Real.sin_sq_add_cos_sq θ; linarith
    · by_cases hjb : j = b
      · subst hjb
        simp [hab, hab.symm]; ring
      · simp [Ne.symm hja, Ne.symm hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja
        simp only [hab.symm, ↓reduceIte, PiLp.ofLp_single, Pi.single_apply, mul_one, mul_zero]
        ring
      · by_cases hjb : j = i
        · subst hjb
          simp only [hab.symm, ↓reduceIte, PiLp.ofLp_single, Pi.single_apply, mul_one]
          have := Real.sin_sq_add_cos_sq θ; linarith
        · simp [hab.symm, Ne.symm hja, Ne.symm hjb]
    · simp only [hia, hib, ↓reduceIte, PiLp.ofLp_single, Pi.single_apply]

private def rotPlane {d : ℕ} (a b : Fin d) (hab : a ≠ b) (θ : ℝ) : Orth[d] :=
  ⟨rotPlaneMat a b θ, rotPlaneMat_mem_orth hab θ⟩

private lemma mem_support_zero_coord_of_nonneg {d : ℕ} {η : ℝ} {μ : Measure Mat[d]}
    {p : Orth[d] → ℝ} {δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hμ_eq : μ = ((orthogonalHaarProbMeasure d).withDensity (fun Q ↦ ENNReal.ofReal (p Q))).map
      (fun Q : Orth[d] ↦ η • (Q : Mat[d])))
    (hp_glob : ∀ Q' : Orth[d], δ ≤ p Q')
    {α : ℝ} (hα : α ≠ 0)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hν : IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν)
    {a b : Fin d} (hab : a ≠ b) {u : USphere[d]}
    (hu_nn : ∀ i : Fin d, 0 ≤ u.1.ofLp i) (hua : 0 < u.1.ofLp a)
    (hu_supp : sphereHomeomorphRaySpace d u ∈ ν.support) :
    ∃ u' : USphere[d], (∀ i : Fin d, 0 ≤ u'.1.ofLp i) ∧ 0 < u'.1.ofLp a ∧ u'.1.ofLp b = 0 ∧
      (∀ i : Fin d, i ≠ a → i ≠ b → u'.1.ofLp i = u.1.ofLp i) ∧
      sphereHomeomorphRaySpace d u' ∈ ν.support := by
  by_cases hub : u.1.ofLp b = 0
  · exact ⟨u, hu_nn, hua, hub, fun _ _ _ ↦ rfl, hu_supp⟩
  · have hub_pos : 0 < u.1.ofLp b := lt_of_le_of_ne (hu_nn b) (Ne.symm hub)
    let ψ : ℝ := Real.arctan (u.1.ofLp b / u.1.ofLp a)
    have hψ_pos : 0 < ψ := Real.arctan_pos.mpr (div_pos hub_pos hua)
    have hψ_lt : ψ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    let N : ℕ := 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; norm_num
    let stepAng : ℝ := ψ / (N : ℝ)
    let Qstep : Orth[d] := rotPlane a b hab (-stepAng)
    have hQstep_supp : glOfOrth η hη Qstep ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob Qstep
    let fstep : USphere[d] → USphere[d] := fun v ↦ orthToLinearIsometryEquiv Qstep • v
    have hiter : ∀ j : ℕ, j ≤ N →
        (∀ i : Fin d, 0 ≤ (fstep^[j] u).1.ofLp i) ∧
        0 < (fstep^[j] u).1.ofLp a ∧
        (fstep^[j] u).1.ofLp a =
          Real.cos ((j : ℝ) * stepAng) * u.1.ofLp a + Real.sin ((j : ℝ) * stepAng) * u.1.ofLp b ∧
        (fstep^[j] u).1.ofLp b =
          -Real.sin ((j : ℝ) * stepAng) * u.1.ofLp a + Real.cos ((j : ℝ) * stepAng) * u.1.ofLp b ∧
        (∀ i : Fin d, i ≠ a → i ≠ b → (fstep^[j] u).1.ofLp i = u.1.ofLp i) ∧
        sphereHomeomorphRaySpace d (fstep^[j] u) ∈ ν.support := by
      intro j
      induction j with
      | zero =>
        intro _; refine ⟨hu_nn, hua, by simp, by simp, fun _ _ _ ↦ rfl, hu_supp⟩
      | succ j ih =>
        intro hj
        obtain ⟨_, _, hja, hjb, hjrest, hjsupp⟩ := ih (Nat.le_of_succ_le hj)
        have hstep_val : ∀ i : Fin d, (fstep^[j + 1] u).1.ofLp i =
            if i = a then
              Real.cos (((j + 1 : ℕ) : ℝ) * stepAng) * u.1.ofLp a +
                Real.sin (((j + 1 : ℕ) : ℝ) * stepAng) * u.1.ofLp b
            else if i = b then
              -Real.sin (((j + 1 : ℕ) : ℝ) * stepAng) * u.1.ofLp a +
                Real.cos (((j + 1 : ℕ) : ℝ) * stepAng) * u.1.ofLp b
            else u.1.ofLp i := by
          intro i
          rw [Function.iterate_succ_apply']
          change (orthToLinearIsometryEquiv Qstep • (fstep^[j] u)).1.ofLp i = _
          rw [LinearIsometryEquiv.coe_smul_unitSphere, orthToLinearIsometryEquiv_apply]
          change (matAct (rotPlaneMat a b (-stepAng)) (fstep^[j] u).1).ofLp i = _
          rw [matAct_rotPlaneMat hab (-stepAng), Real.cos_neg, Real.sin_neg]
          have hang : ((j + 1 : ℕ) : ℝ) * stepAng = (j : ℝ) * stepAng + stepAng := by
            push_cast; ring
          split_ifs with hia hib
          · rw [hja, hjb, hang, Real.cos_add, Real.sin_add]; ring
          · rw [hja, hjb, hang, Real.cos_add, Real.sin_add]; ring
          · exact hjrest i hia hib
        have hαj_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * stepAng := by positivity
        have hαj_le : ((j + 1 : ℕ) : ℝ) * stepAng ≤ ψ := by
          dsimp only [stepAng]
          rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hψ_pos.le
        have hcos_pos : 0 < Real.cos (((j + 1 : ℕ) : ℝ) * stepAng) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hαj_le.trans_lt hψ_lt⟩
        have hsin_nn : 0 ≤ Real.sin (((j + 1 : ℕ) : ℝ) * stepAng) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hαj_nn (by linarith)
        have ha_pos : 0 < (fstep^[j + 1] u).1.ofLp a := by
          rw [hstep_val a]
          simp only [↓reduceIte]
          linarith [mul_pos hcos_pos hua, mul_nonneg hsin_nn hub_pos.le]
        have hb_nn : 0 ≤ (fstep^[j + 1] u).1.ofLp b := by
          rw [hstep_val b]
          simp only [hab.symm, ↓reduceIte]
          have htan_le : Real.tan (((j + 1 : ℕ) : ℝ) * stepAng) ≤ u.1.ofLp b / u.1.ofLp a := by
            calc Real.tan (((j + 1 : ℕ) : ℝ) * stepAng)
                ≤ Real.tan ψ := Real.strictMonoOn_tan.monotoneOn
                  ⟨by linarith, hαj_le.trans_lt hψ_lt⟩ ⟨by linarith, hψ_lt⟩ hαj_le
              _ = u.1.ofLp b / u.1.ofLp a := Real.tan_arctan _
          rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos hua] at htan_le
          linarith
        have hnn_all : ∀ i : Fin d, 0 ≤ (fstep^[j + 1] u).1.ofLp i := fun i ↦ by
          by_cases hia : i = a
          · subst hia; exact ha_pos.le
          · by_cases hib : i = b
            · subst hib; exact hb_nn
            · rw [hstep_val i]
              simp only [hia, hib, ↓reduceIte]
              exact hu_nn i
        have hsupp_next : sphereHomeomorphRaySpace d (fstep^[j + 1] u) ∈ ν.support := by
          have hsm := smul_mem_support_of_isActionStationary one_ne_zero hα hν hjsupp hQstep_supp
          have hact_eq : genLeakyReLUPosHom 1 α one_ne_zero hα (glOfOrth η hη Qstep) •
              sphereHomeomorphRaySpace d (fstep^[j] u) =
              sphereHomeomorphRaySpace d (fstep^[j + 1] u) := by
            have h1 := smul_sphereHomeomorphRaySpace 1 α one_ne_zero hα (glOfOrth η hη Qstep)
              (fstep^[j] u)
            change genLeakyReLUPosHom 1 α one_ne_zero hα (glOfOrth η hη Qstep) •
                sphereHomeomorphRaySpace d (fstep^[j] u) =
              sphereHomeomorphRaySpace d (phiSphere 1 α one_ne_zero hα
                (glActSphere (glOfOrth η hη Qstep) (fstep^[j] u))) at h1
            have hgl : glActSphere (glOfOrth η hη Qstep) (fstep^[j] u) = fstep^[j + 1] u := by
              rw [Function.iterate_succ_apply']
              apply Subtype.ext
              rw [glActSphere_def, coe_normalizeSphere]
              have hW_eq : matAct (glOfOrth η hη Qstep : Mat[d]) (fstep^[j] u).1 =
                  η • (orthToLinearIsometryEquiv Qstep (fstep^[j] u).1) := by
                ext k; simp [glOfOrth, matAct_apply, orthToLinearIsometryEquiv_apply]
              have hnorm : ‖matAct (glOfOrth η hη Qstep : Mat[d]) (fstep^[j] u).1‖ = η := by
                rw [hW_eq, norm_smul, Real.norm_of_nonneg hη.le,
                  (orthToLinearIsometryEquiv Qstep).norm_map, norm_eq_of_mem_sphere _, mul_one]
              rw [hnorm, hW_eq, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
              exact (LinearIsometryEquiv.coe_smul_unitSphere
                (orthToLinearIsometryEquiv Qstep) _).symm
            rw [h1, hgl, phiSphere_eq_self_of_nonneg one_ne_zero hα
              (lt_max_of_lt_left zero_lt_one) hnn_all]
          rwa [hact_eq] at hsm
        exact ⟨hnn_all, ha_pos, by rw [hstep_val a]; simp only [↓reduceIte],
          by rw [hstep_val b]; simp only [hab.symm, ↓reduceIte],
          fun i hia hib ↦ by rw [hstep_val i]; simp only [hia, hib, ↓reduceIte], hsupp_next⟩
    obtain ⟨hnn, ha, _, hb, hrest, hsupp⟩ := hiter N le_rfl
    have hNb : (fstep^[N] u).1.ofLp b = 0 := by
      have hNψ : (N : ℝ) * stepAng = ψ := mul_div_cancel₀ ψ hN_pos.ne'
      rw [hb, hNψ]
      have htan : Real.sin ψ / Real.cos ψ = u.1.ofLp b / u.1.ofLp a := by
        rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan _
      have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ_lt⟩
      have hcross : Real.sin ψ * u.1.ofLp a = u.1.ofLp b * Real.cos ψ :=
        (div_eq_div_iff hcos.ne' hua.ne').mp htan
      linarith
    exact ⟨fstep^[N] u, hnn, ha, hNb, hrest, hsupp⟩

private lemma eZero_mem_support_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α : ℝ} (hα : α ≠ 0)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hν : IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν) :
    sphereHomeomorphRaySpace d (eZero d) ∈ ν.support := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨u₀, hu₀_pos, hv_supp⟩ := exists_pos_sphere_mem_support_of_orthogonalDensity hμ hα hν
  rcases hμ with ⟨hη, p, _, _, _, hμ_eq, δ, hδ, hp_glob⟩
  have hstep : ∀ k : ℕ, k ≤ d →
      ∃ u : USphere[d], (∀ i : Fin d, 0 ≤ u.1.ofLp i) ∧ 0 < u.1.ofLp 0 ∧
        (∀ i : Fin d, i ≠ 0 → i.1 < k → u.1.ofLp i = 0) ∧
        sphereHomeomorphRaySpace d u ∈ ν.support := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨u₀, fun i ↦ (hu₀_pos i).le, hu₀_pos 0,
        fun i _ hi ↦ absurd hi (Nat.not_lt_zero _), hv_supp⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hunn, hu0, huzero, husupp⟩ := ih (Nat.le_of_succ_le hk)
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨u, hunn, hu0, fun i hi0 hi1 ↦ absurd (Fin.ext (by omega : i.1 = 0)) hi0, husupp⟩
      · let b : Fin d := ⟨k, hk⟩
        have hab : (0 : Fin d) ≠ b := fun h ↦ hk0 (congrArg Fin.val h).symm
        obtain ⟨u', hu'nn, hu'0, hu'b, hu'rest, hu'supp⟩ :=
          mem_support_zero_coord_of_nonneg hη hδ hμ_eq hp_glob hα hν hab hunn hu0 husupp
        refine ⟨u', hu'nn, hu'0, fun i hi0 hik ↦ ?_, hu'supp⟩
        by_cases hib : i = b
        · subst hib; exact hu'b
        · rw [hu'rest i hi0 hib]
          exact huzero i hi0 (by have : i.1 ≠ k := fun h ↦ hib (Fin.ext h); omega)
  obtain ⟨u, _, hu0, huzero, husupp⟩ := hstep d le_rfl
  have hu_eq : u = eZero d := by
    have hnorm : u.1.ofLp 0 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq u.1
      rw [norm_eq_of_mem_sphere u, one_pow] at h1
      rw [Finset.sum_eq_single (0 : Fin d)] at h1
      · simpa [Real.norm_eq_abs, sq_abs] using h1.symm
      · intro i _ hi0; simp [huzero i hi0 i.2]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hu0_eq : u.1.ofLp 0 = 1 := by nlinarith
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [eZero, hu0_eq]
    · simp [eZero, huzero i hi0 i.2, hi0]
  rwa [← hu_eq]

/-- Non-coboundary support witness under `OrthogonalDensityAssumptions d η μ` (`1 ≤ d`, `α ≠ 0`,
`|α| ≠ 1`): for `2 ≤ d`, a planar 2-step rotation loop based at `eZero d ∈ ν.support` yields a
strict cocycle mismatch; for `d = 1`, sign-flip orthogonal elements `±1` yield a strict cocycle
mismatch. -/
theorem exists_ne_support_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ} {μ : Measure Mat[d]}
    (hμ : OrthogonalDensityAssumptions d η μ) {α : ℝ} (hα : α ≠ 0) (habs : |α| ≠ 1)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hν : IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν)
    (ψ : C(RaySpace d, ℝ)) (lam : ℝ) :
    ∃ r₀ ∈ ν.support, ∃ W₀ ∈ (matrixToGLMeasure μ).support,
      homCocycle (genLeakyReLUPosHom 1 α one_ne_zero hα W₀) r₀ - ψ r₀ +
        ψ (genLeakyReLUPosHom 1 α one_ne_zero hα W₀ • r₀) ≠ lam := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := hμ.isProbabilityMeasure_matrixToGLMeasure
  by_cases hd : 2 ≤ d
  · have he0_supp := eZero_mem_support_of_orthogonalDensity hμ hα hν
    rcases hμ with ⟨hη, p, _, _, _, hμ_eq, δ, hδ, hp_glob⟩
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let M : ℝ := max 1 α
    let m : ℝ := min 1 α
    have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
    have hm_ne : m ≠ 0 := by
      dsimp only [m]
      rcases min_choice 1 α with h | h <;> rw [h]
      · exact one_ne_zero
      · exact hα
    have hmM_sq : m ^ 2 ≠ M ^ 2 := by
      have hα2 : α ^ 2 ≠ 1 := fun h ↦ by
        rcases sq_eq_one_iff.mp h with rfl | rfl <;> norm_num at habs
      rcases le_total 1 α with h | h
      · rw [show m = 1 from min_eq_left h, show M = α from max_eq_right h]
        simpa [eq_comm] using hα2
      · rw [show m = α from min_eq_right h, show M = 1 from max_eq_left h]
        simpa using hα2
    let θ : ℝ := 1 / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; norm_num
    have hθ_le_half : θ ≤ 1 / 2 := le_rfl
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hsinθ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by dsimp only [θ] at hθ_le_half ⊢; linarith)
    have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp only [θ] at hθ_le_half ⊢; linarith,
        by dsimp only [θ] at hθ_le_half ⊢; linarith⟩
    let φ : ℝ := Real.arctan ((|m| / M) * Real.tan θ)
    have hφ_pos : 0 < φ :=
      Real.arctan_pos.mpr (mul_pos (div_pos (abs_pos.mpr hm_ne) hM_pos)
        (by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsinθ hcosθ))
    have hφ_lt_pi2 : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    let s : ℝ := if 0 < m then φ else -φ
    let W0 : GLMat[d] := glOfOrth η hη (rotPlane i₀ i₁ h01 0)
    let W1 : GLMat[d] := glOfOrth η hη (rotPlane i₀ i₁ h01 (-θ))
    let W2 : GLMat[d] := glOfOrth η hη (rotPlane i₀ i₁ h01 s)
    have hW0_supp : W0 ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob (rotPlane i₀ i₁ h01 0)
    have hW1_supp : W1 ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob (rotPlane i₀ i₁ h01 (-θ))
    have hW2_supp : W2 ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob (rotPlane i₀ i₁ h01 s)
    let f : GLMat[d] → PosHomMap d := genLeakyReLUPosHom 1 α one_ne_zero hα
    let r0 : RaySpace d := sphereHomeomorphRaySpace d (eZero d)
    let r1 : RaySpace d := f W1 • r0
    have hr1_supp : r1 ∈ ν.support :=
      smul_mem_support_of_isActionStationary one_ne_zero hα hν he0_supp hW1_supp
    -- Evaluate at `(W0, r0)`: fixed point with cocycle `Real.log (M * η)`.
    have hfW0_e0 : f W0 (eZero d).1 = (M * η) • (eZero d).1 := by
      ext i
      simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply, smul_eq_mul]
      have hmat : matAct (W0 : Mat[d]) (eZero d).1 = η • (eZero d).1 := by
        ext k
        have hk : matAct (W0 : Mat[d]) (eZero d).1 =
          η • matAct (rotPlaneMat i₀ i₁ 0) (eZero d).1 := by
          ext j; simp [W0, glOfOrth, rotPlane, matAct_apply]
        rw [hk, PiLp.smul_apply, matAct_rotPlaneMat h01 0]
        simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
        split_ifs with hka hkb
        · subst hka; rfl
        · subst hkb; rfl
        · rfl
      rw [hmat, PiLp.smul_apply, smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [eZero, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, mul_one]
        rw [genLeakyReLU_of_nonneg 1 α hη.le]
      · simp [eZero, hi0]
    have hsmul0 : f W0 • r0 = r0 := by
      change rayMk (f W0 (eZero d).1) _ = rayMk (eZero d).1 _
      rw [rayMk_eq_iff]
      exact ⟨M * η, mul_pos hM_pos hη, hfW0_e0⟩
    have hcoc0 : homCocycle (f W0) r0 = Real.log (M * η) := by
      rw [show r0 = sphereHomeomorphRaySpace d (eZero d) from rfl,
        homCocycle_sphereHomeomorphRaySpace, hfW0_e0, norm_smul,
        Real.norm_of_nonneg (mul_pos hM_pos hη).le, norm_eq_of_mem_sphere (eZero d), mul_one]
    -- Evaluate at `(W1, r0)`: explicit coordinates and cocycle ≠ `Real.log (M * η)`.
    have hfW1_comp : ∀ i : Fin d, (f W1 (eZero d).1).ofLp i =
        if i = i₀ then M * η * Real.cos θ
        else if i = i₁ then -m * η * Real.sin θ
        else 0 := by
      intro i
      simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp]
      have hmat : (matAct (W1 : Mat[d]) (eZero d).1).ofLp i =
          if i = i₀ then η * Real.cos θ
          else if i = i₁ then -(η * Real.sin θ)
          else 0 := by
        have hk : matAct (W1 : Mat[d]) (eZero d).1 =
            η • matAct (rotPlaneMat i₀ i₁ (-θ)) (eZero d).1 := by
          ext j; simp [W1, glOfOrth, rotPlane, matAct_apply]
        rw [hk, PiLp.smul_apply, smul_eq_mul, matAct_rotPlaneMat h01 (-θ),
          Real.cos_neg, Real.sin_neg]
        have he0_0 : (eZero d).1.ofLp i₀ = 1 := by simp [eZero, i₀]
        have he0_1 : (eZero d).1.ofLp i₁ = 0 := by simp [eZero, i₁]
        split_ifs with hia hib
        · rw [he0_0, he0_1]; ring
        · rw [he0_0, he0_1]; ring
        · have hi0 : i ≠ 0 := hia
          simp [eZero, hi0]
      rw [hmat]
      split_ifs with hia hib
      · rw [genLeakyReLU_of_nonneg 1 α (mul_pos hη hcosθ).le]; ring
      · rw [genLeakyReLU_of_nonpos 1 α (by linarith [mul_pos hη hsinθ])]; ring
      · exact genLeakyReLU_zero 1 α
    have hcoc1_ne : homCocycle (f W1) r0 ≠ Real.log (M * η) := by
      rw [show r0 = sphereHomeomorphRaySpace d (eZero d) from rfl,
        homCocycle_sphereHomeomorphRaySpace]
      have hnorm_pos : 0 < ‖f W1 (eZero d).1‖ :=
        norm_pos_iff.mpr ((f W1).map_ne_zero (norm_ne_zero_iff.mp
          (by rw [norm_eq_of_mem_sphere (eZero d)]; exact one_ne_zero)))
      intro heq
      have hnorm_eq : ‖f W1 (eZero d).1‖ = M * η :=
        Real.log_injOn_pos hnorm_pos (mul_pos hM_pos hη) heq
      have hsq : ‖f W1 (eZero d).1‖ ^ 2 =
          η ^ 2 * (M ^ 2 * Real.cos θ ^ 2 + m ^ 2 * Real.sin θ ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
        have hrest :
            ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖(f W1 (eZero d).1).ofLp i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            rw [hfW1_comp i]
            simp only [hi0, hi1, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow]
        rw [hrest, add_zero, hfW1_comp i₀, hfW1_comp i₁]
        simp only [h01.symm, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
      rw [hnorm_eq] at hsq
      have hsc := Real.sin_sq_add_cos_sq θ
      have hdiff : η ^ 2 * (m ^ 2 - M ^ 2) * Real.sin θ ^ 2 = 0 := by
        calc η ^ 2 * (m ^ 2 - M ^ 2) * Real.sin θ ^ 2
            = η ^ 2 * (M ^ 2 * Real.cos θ ^ 2 + m ^ 2 * Real.sin θ ^ 2) -
                (M * η) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = (M * η) ^ 2 - (M * η) ^ 2 * 1 := by rw [← hsq, hsc]
          _ = 0 := by ring
      have hne : η ^ 2 * (m ^ 2 - M ^ 2) * Real.sin θ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hη.ne') (sub_ne_zero.mpr hmM_sq))
          (pow_ne_zero 2 hsinθ.ne')
      exact hne hdiff
    -- Evaluate at `(W2, r1)`: returns to `r0` with cocycle `Real.log (M * η)`.
    let v1 : Euc[d] := f W1 (eZero d).1
    have hv1_ne : v1 ≠ 0 := (f W1).map_ne_zero (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere (eZero d)]; exact one_ne_zero))
    have hr1_eq : r1 = rayMk v1 hv1_ne := rfl
    have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt_pi2⟩
    have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith)
    have htanφ : Real.sin φ * (M * Real.cos θ) = Real.cos φ * (|m| * Real.sin θ) := by
      have ht : Real.sin φ / Real.cos φ = (|m| * Real.sin θ) / (M * Real.cos θ) := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan, Real.tan_eq_sin_div_cos]; ring
      exact ((div_eq_div_iff hcosφ.ne' (mul_pos hM_pos hcosθ).ne').mp ht).trans (mul_comm _ _)
    have hrot_v1 : matAct (rotPlaneMat i₀ i₁ s) v1 =
        (η * (Real.cos φ * (M * Real.cos θ) + Real.sin φ * (|m| * Real.sin θ))) •
          (eZero d).1 := by
      ext i
      rw [matAct_rotPlaneMat h01 s v1 i, PiLp.smul_apply, smul_eq_mul]
      simp only [v1, hfW1_comp i₀, hfW1_comp i₁, ↓reduceIte, h01.symm]
      by_cases hia : i = i₀
      · subst hia
        simp only [↓reduceIte]
        have he0 : (eZero d).1.ofLp i₀ = 1 := by simp [eZero, i₀]
        rw [he0, mul_one]
        dsimp only [s]
        split_ifs with hm_pos
        · rw [abs_of_pos hm_pos]; ring
        · rw [Real.cos_neg, Real.sin_neg,
            abs_of_neg (lt_of_le_of_ne (not_lt.mp hm_pos) hm_ne)]
          ring
      · by_cases hib : i = i₁
        · subst hib
          simp only [h01.symm, ↓reduceIte]
          have he1 : (eZero d).1.ofLp i₁ = 0 := by simp [eZero, i₁]
          rw [he1, mul_zero]
          dsimp only [s]
          split_ifs with hm_pos
          · rw [abs_of_pos hm_pos] at htanφ; linear_combination η * htanφ
          · rw [Real.cos_neg, Real.sin_neg]
            rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hm_pos) hm_ne)] at htanφ
            linear_combination -η * htanφ
        · simp only [hia, hib, ↓reduceIte, hfW1_comp i]
          have he : (eZero d).1.ofLp i = 0 := by simp [eZero, show i ≠ 0 from hia]
          rw [he, mul_zero]
    let cpos : ℝ := η * (Real.cos φ * (M * Real.cos θ) + Real.sin φ * (|m| * Real.sin θ))
    have hcpos_pos : 0 < cpos :=
      mul_pos hη (add_pos (mul_pos hcosφ (mul_pos hM_pos hcosθ))
        (mul_pos hsinφ (mul_pos (abs_pos.mpr hm_ne) hsinθ)))
    have hfW2_v1 : f W2 v1 = (M * η * cpos) • (eZero d).1 := by
      have hmat : matAct (W2 : Mat[d]) v1 = (η * cpos) • (eZero d).1 := by
        have hk : matAct (W2 : Mat[d]) v1 = η • matAct (rotPlaneMat i₀ i₁ s) v1 := by
          ext j; simp [W2, glOfOrth, rotPlane, matAct_apply]
        rw [hk, hrot_v1, smul_smul]
      ext i
      simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, hmat, PiLp.smul_apply,
        smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [eZero, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, mul_one]
        rw [genLeakyReLU_of_nonneg 1 α (mul_pos hη hcpos_pos).le]; ring
      · simp [eZero, hi0]
    have hsmul2 : f W2 • r1 = r0 := by
      rw [hr1_eq, posHomMap_smul_rayMk]
      change rayMk (f W2 v1) _ = rayMk (eZero d).1 _
      rw [rayMk_eq_iff]
      exact ⟨M * η * cpos, mul_pos (mul_pos hM_pos hη) hcpos_pos, hfW2_v1⟩
    have hcoc2 : homCocycle (f W2) r1 = Real.log (M * η) := by
      rw [hr1_eq, homCocycle_rayMk, hfW2_v1, norm_smul,
        Real.norm_of_nonneg (mul_pos (mul_pos hM_pos hη) hcpos_pos).le,
        norm_eq_of_mem_sphere (eZero d), mul_one]
      have hnorm_v1 : ‖v1‖ = cpos := by
        have h1 : matAct (rotPlaneMat i₀ i₁ s) v1 =
          orthToLinearIsometryEquiv (rotPlane i₀ i₁ h01 s) v1 := by
          ext i; simp [orthToLinearIsometryEquiv_apply, rotPlane, matAct_apply]
        rw [← (orthToLinearIsometryEquiv (rotPlane i₀ i₁ h01 s)).norm_map, ← h1, hrot_v1,
          norm_smul, Real.norm_of_nonneg hcpos_pos.le, norm_eq_of_mem_sphere (eZero d), mul_one]
      rw [hnorm_v1, mul_div_cancel_right₀ _ hcpos_pos.ne']
    -- Combine the 3 evaluations by contradiction.
    by_contra hall
    push Not at hall
    have h0_eq := hall r0 he0_supp W0 hW0_supp
    rw [hsmul0, hcoc0] at h0_eq
    have hlam : lam = Real.log (M * η) := by linarith
    have h1_eq := hall r0 he0_supp W1 hW1_supp
    have h2_eq := hall r1 hr1_supp W2 hW2_supp
    rw [hsmul2, hcoc2] at h2_eq
    have : homCocycle (f W1) r0 = Real.log (M * η) := by linarith
    exact hcoc1_ne this
  · have hd1 : d = 1 := by have := NeZero.pos d; omega
    subst hd1
    rcases hμ with ⟨hη, p, _, _, _, hμ_eq, δ, hδ, hp_glob⟩
    let Qpos : Orth[1] := 1
    let Qneg : Orth[1] := ⟨-(1 : Mat[1]), by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
        neg_mul_neg, mul_one]⟩
    let Wpos : GLMat[1] := glOfOrth η hη Qpos
    let Wneg : GLMat[1] := glOfOrth η hη Qneg
    have hWpos_supp : Wpos ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob Qpos
    have hWneg_supp : Wneg ∈ (matrixToGLMeasure μ).support :=
      glOfOrth_mem_support_of_orthogonalDensity hη hδ hμ_eq hp_glob Qneg
    let f : GLMat[1] → PosHomMap 1 := genLeakyReLUPosHom 1 α one_ne_zero hα
    let u₀ : USphere[1] := eZero 1
    let rpos : RaySpace 1 := sphereHomeomorphRaySpace 1 u₀
    let rneg : RaySpace 1 := sphereHomeomorphRaySpace 1 (-u₀)
    have hu₀_0 : u₀.1.ofLp 0 = 1 := by simp [u₀, eZero]
    have hnu₀_0 : (-u₀).1.ofLp 0 = -1 := by
      change -(u₀.1.ofLp 0) = -1; rw [hu₀_0]
    have hmat_pos (x : Euc[1]) : (matAct (Wpos : Mat[1]) x).ofLp 0 = η * x.ofLp 0 := by
      change ∑ j : Fin 1, (η • (1 : Mat[1])) 0 j * x.ofLp j = η * x.ofLp 0
      simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hmat_neg (x : Euc[1]) : (matAct (Wneg : Mat[1]) x).ofLp 0 = -(η * x.ofLp 0) := by
      change ∑ j : Fin 1, (η • (-(1 : Mat[1]))) 0 j * x.ofLp j = -(η * x.ofLp 0)
      simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        smul_eq_mul]
      ring
    obtain ⟨r₀, hr₀_supp⟩ := exists_mem_support_of_isProbabilityMeasure ν
    have hr₀_cases : r₀ = rpos ∨ r₀ = rneg := by
      let u : USphere[1] := (sphereHomeomorphRaySpace 1).symm r₀
      have hu : sphereHomeomorphRaySpace 1 u = r₀ :=
        (sphereHomeomorphRaySpace 1).apply_symm_apply _
      rcases uSphere_one_eq_or_neg u with hu_eq | hu_eq
      · left; rw [← hu, hu_eq]
      · right; rw [← hu, hu_eq]
    rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · have hM_eq : max 1 α = 1 := max_eq_left (by linarith)
      have hm_eq : min 1 α = α := min_eq_right (by linarith)
      have haη_pos : 0 < |α| * η := mul_pos (abs_pos.mpr hα) hη
      have hfWpos_pos : f Wpos u₀.1 = η • u₀.1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_pos, hu₀_0, mul_one]
        rw [genLeakyReLU_of_nonneg 1 α hη.le, hM_eq, one_mul]
      have hfWpos_neg : f Wpos (-u₀).1 = (|α| * η) • u₀.1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_pos, hnu₀_0, hu₀_0]
        rw [show η * (-1 : ℝ) = -η by ring,
          genLeakyReLU_of_nonpos 1 α (neg_nonpos.mpr hη.le), hm_eq, abs_of_neg hα_neg]
        ring
      have hfWneg_pos : f Wneg u₀.1 = (|α| * η) • u₀.1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_neg, hu₀_0]
        rw [show -(η * (1 : ℝ)) = -η by ring,
          genLeakyReLU_of_nonpos 1 α (neg_nonpos.mpr hη.le), hm_eq, abs_of_neg hα_neg]
        ring
      have hsmul_Wpos_pos : f Wpos • rpos = rpos := by
        change rayMk (f Wpos u₀.1) _ = rayMk u₀.1 _
        rw [rayMk_eq_iff]
        exact ⟨η, hη, hfWpos_pos⟩
      have hsmul_Wpos_neg : f Wpos • rneg = rpos := by
        change rayMk (f Wpos (-u₀).1) _ = rayMk u₀.1 _
        rw [rayMk_eq_iff]
        exact ⟨|α| * η, haη_pos, hfWpos_neg⟩
      have hsmul_Wneg_pos : f Wneg • rpos = rpos := by
        change rayMk (f Wneg u₀.1) _ = rayMk u₀.1 _
        rw [rayMk_eq_iff]
        exact ⟨|α| * η, haη_pos, hfWneg_pos⟩
      have hrpos_supp : rpos ∈ ν.support := by
        rcases hr₀_cases with hr₀ | hr₀
        · rwa [← hr₀]
        · rw [hr₀] at hr₀_supp
          rw [← hsmul_Wpos_neg]
          exact smul_mem_support_of_isActionStationary one_ne_zero hα hν hr₀_supp hWpos_supp
      have hcoc_pos : homCocycle (f Wpos) rpos = Real.log η := by
        rw [show rpos = sphereHomeomorphRaySpace 1 u₀ from rfl,
          homCocycle_sphereHomeomorphRaySpace, hfWpos_pos, norm_smul,
          Real.norm_of_nonneg hη.le, norm_eq_of_mem_sphere u₀, mul_one]
      have hcoc_neg : homCocycle (f Wneg) rpos = Real.log (|α| * η) := by
        rw [show rpos = sphereHomeomorphRaySpace 1 u₀ from rfl,
          homCocycle_sphereHomeomorphRaySpace, hfWneg_pos, norm_smul,
          Real.norm_of_nonneg haη_pos.le, norm_eq_of_mem_sphere u₀, mul_one]
      by_contra hall
      push Not at hall
      have h1 := hall rpos hrpos_supp Wpos hWpos_supp
      have h2 := hall rpos hrpos_supp Wneg hWneg_supp
      rw [hsmul_Wpos_pos, hcoc_pos] at h1
      rw [hsmul_Wneg_pos, hcoc_neg] at h2
      have hlog : Real.log η = Real.log (|α| * η) := by linarith
      have heq := Real.log_injOn_pos hη haη_pos hlog
      have h1_eq : 1 * η = |α| * η := by linarith
      exact habs (mul_right_cancel₀ hη.ne' h1_eq).symm
    · let M : ℝ := max 1 α
      let m : ℝ := min 1 α
      have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
      have hm_pos : 0 < m := lt_min zero_lt_one hα_pos
      have hmM_ne : m ≠ M := by
        intro h
        have hα1 : α = 1 := by
          rcases le_total 1 α with hle | hle
          · have h1 : (1 : ℝ) = α := by
              simpa only [m, M, min_eq_left hle, max_eq_right hle] using h
            exact h1.symm
          · simpa only [m, M, min_eq_right hle, max_eq_left hle] using h
        rw [hα1, abs_one] at habs
        exact habs rfl
      have hfWpos_pos : f Wpos u₀.1 = (M * η) • u₀.1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_pos, hu₀_0, mul_one]
        exact genLeakyReLU_of_nonneg 1 α hη.le
      have hfWpos_neg : f Wpos (-u₀).1 = (m * η) • (-u₀).1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_pos, hnu₀_0]
        rw [show η * (-1 : ℝ) = -η by ring,
          genLeakyReLU_of_nonpos 1 α (neg_nonpos.mpr hη.le)]
        dsimp only [m]; ring
      have hfWneg_pos : f Wneg u₀.1 = (m * η) • (-u₀).1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_neg, hu₀_0, hnu₀_0]
        rw [show -(η * (1 : ℝ)) = -η by ring,
          genLeakyReLU_of_nonpos 1 α (neg_nonpos.mpr hη.le)]
        dsimp only [m]; ring
      have hfWneg_neg : f Wneg (-u₀).1 = (M * η) • u₀.1 := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [f, genLeakyReLUPosHom_apply, applyActivation_ofLp, PiLp.smul_apply,
          smul_eq_mul, hmat_neg, hu₀_0, hnu₀_0]
        rw [show -(η * (-1 : ℝ)) = η by ring, genLeakyReLU_of_nonneg 1 α hη.le]
        dsimp only [M]; ring
      have hsmul_Wpos_pos : f Wpos • rpos = rpos := by
        change rayMk (f Wpos u₀.1) _ = rayMk u₀.1 _
        rw [rayMk_eq_iff]
        exact ⟨M * η, mul_pos hM_pos hη, hfWpos_pos⟩
      have hsmul_Wpos_neg : f Wpos • rneg = rneg := by
        change rayMk (f Wpos (-u₀).1) _ = rayMk (-u₀).1 _
        rw [rayMk_eq_iff]
        exact ⟨m * η, mul_pos hm_pos hη, hfWpos_neg⟩
      have hsmul_Wneg_pos : f Wneg • rpos = rneg := by
        change rayMk (f Wneg u₀.1) _ = rayMk (-u₀).1 _
        rw [rayMk_eq_iff]
        exact ⟨m * η, mul_pos hm_pos hη, hfWneg_pos⟩
      have hsmul_Wneg_neg : f Wneg • rneg = rpos := by
        change rayMk (f Wneg (-u₀).1) _ = rayMk u₀.1 _
        rw [rayMk_eq_iff]
        exact ⟨M * η, mul_pos hM_pos hη, hfWneg_neg⟩
      have hrpos_supp : rpos ∈ ν.support := by
        rcases hr₀_cases with hr₀ | hr₀
        · rwa [← hr₀]
        · rw [hr₀] at hr₀_supp
          rw [← hsmul_Wneg_neg]
          exact smul_mem_support_of_isActionStationary one_ne_zero hα hν hr₀_supp hWneg_supp
      have hrneg_supp : rneg ∈ ν.support := by
        rcases hr₀_cases with hr₀ | hr₀
        · rw [hr₀] at hr₀_supp
          rw [← hsmul_Wneg_pos]
          exact smul_mem_support_of_isActionStationary one_ne_zero hα hν hr₀_supp hWneg_supp
        · rwa [← hr₀]
      have hcoc_pos : homCocycle (f Wpos) rpos = Real.log (M * η) := by
        rw [show rpos = sphereHomeomorphRaySpace 1 u₀ from rfl,
          homCocycle_sphereHomeomorphRaySpace, hfWpos_pos, norm_smul,
          Real.norm_of_nonneg (mul_pos hM_pos hη).le, norm_eq_of_mem_sphere u₀, mul_one]
      have hcoc_neg : homCocycle (f Wpos) rneg = Real.log (m * η) := by
        rw [show rneg = sphereHomeomorphRaySpace 1 (-u₀) from rfl,
          homCocycle_sphereHomeomorphRaySpace, hfWpos_neg, norm_smul,
          Real.norm_of_nonneg (mul_pos hm_pos hη).le, norm_eq_of_mem_sphere (-u₀), mul_one]
      by_contra hall
      push Not at hall
      have h1 := hall rpos hrpos_supp Wpos hWpos_supp
      have h2 := hall rneg hrneg_supp Wpos hWpos_supp
      rw [hsmul_Wpos_pos, hcoc_pos] at h1
      rw [hsmul_Wpos_neg, hcoc_neg] at h2
      have hlog : Real.log (M * η) = Real.log (m * η) := by linarith
      have heq := Real.log_injOn_pos (mul_pos hM_pos hη) (mul_pos hm_pos hη) hlog
      exact hmM_ne (mul_right_cancel₀ hη.ne' heq.symm)

end Papers.arxiv_2602_10949
end

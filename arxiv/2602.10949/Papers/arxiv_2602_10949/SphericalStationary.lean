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

/-!
# Doeblin Ergodicity and Spherical Action Setup

Continuous action of `GL_d(ℝ)` on ray space `RaySpace d = (ℝ^d \ {0}) / ℝ_{>0}` induced by
generalized Leaky ReLU activations `φ(x) = max(α₁ x, α₂ x)` (`α₁ ≠ 0`, `α₂ ≠ 0`), recall of
Doeblin's uniform ergodicity theorem, and unconditional `d = 1` and
`d = 2` non-vacuity witnesses for Assumptions 3.1–3.2 in Constantin Kogler, Tassilo Schwarz, and
Samuel Kittle, *Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for
Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`), formalized under standard Lean axioms.

- **Main declarations**: `genLeakyReLUSMul`, `continuousSMul_genLeakyReLUSMul`,
  `hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure`, `doeblin_uniform_ergodicity_iff`,
  `witness_entryDensityAssumptions_one_uniform_half`, `witness_orthogonalDensityAssumptions_one`,
  `witness_entryDensityAssumptions_two`, `witness_orthogonalDensityAssumptions_two`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{DoeblinTheorem}`
  (`LLNandCLTProof.tex:315-317`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix MatrixGroups Papers.arxiv_2602_10949

local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ

/-! ### 1. Continuous `GL_d(ℝ)` Action on Ray Space and Doeblin's Theorem -/

/-- One-step nonlinear action `W • r = φ(W • r)` of `GL_d(ℝ)` on `RaySpace d` induced by the
generalized Leaky ReLU activation `φ(x) = max(α₁ x, α₂ x)` (`α₁ ≠ 0`, `α₂ ≠ 0`). -/
@[expose, instance_reducible]
def genLeakyReLUSMul {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    SMul GLMat[d] (RaySpace d) where
  smul W r := genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r

theorem genLeakyReLUSMul_def {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    genLeakyReLUSMul (d := d) α₁ α₂ h₁ h₂ =
      ⟨fun W r ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r⟩ := rfl

theorem genLeakyReLUSMul_smul {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (W : GLMat[d]) (r : RaySpace d) :
    (genLeakyReLUSMul α₁ α₂ h₁ h₂).smul W r = genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r := rfl

/-- Joint continuity of the `GL_d(ℝ)` action `genLeakyReLUSMul α₁ α₂ h₁ h₂` on `RaySpace d`. -/
theorem continuousSMul_genLeakyReLUSMul {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    @ContinuousSMul GLMat[d] (RaySpace d) (genLeakyReLUSMul α₁ α₂ h₁ h₂) _ _ := by
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  refine ⟨?_⟩
  change Continuous fun p : GLMat[d] × RaySpace d ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ p.1 • p.2
  exact continuous_smul.comp
    (((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).comp continuous_fst).prodMk continuous_snd)

/-- Equivalence between `HasUniqueActionStationaryProb` for `μ.comap Units.val` on `GL_d(ℝ)`
(under `genLeakyReLUSMul`) and for `(μ.comap Units.val).map (genLeakyReLUPosHom ...)` on
`PosHomMap d`. -/
theorem hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (μ : Measure Mat[d]) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    HasUniqueActionStationaryProb (μ.comap (Units.val : GLMat[d] → Mat[d])) (RaySpace d) ↔
      HasUniqueActionStationaryProb
        ((μ.comap (Units.val : GLMat[d] → Mat[d])).map (genLeakyReLUPosHom α₁ α₂ h₁ h₂))
        (RaySpace d) := by
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  let _ : ContinuousSMul GLMat[d] (RaySpace d) := continuousSMul_genLeakyReLUSMul α₁ α₂ h₁ h₂
  let μGL := μ.comap (Units.val : GLMat[d] → Mat[d])
  have hconv_eq (ν : Measure (RaySpace d)) [IsProbabilityMeasure ν] :
      actionConv μGL ν =
        actionConv (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ν := by
    rw [actionConv_def, actionConv_def]
    have hprod : (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)).prod ν =
        (μGL.prod ν).map (Prod.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂) id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μa := μGL) (μc := ν)
        (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable measurable_id
    rw [hprod, Measure.map_map measurable_action_uncurry
      ((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.prodMap measurable_id)]
    rfl
  simp_rw [hasUniqueActionStationaryProb_iff, isActionStationary_iff]
  constructor
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    refine ⟨ν, hν_prob, (hconv_eq ν).symm.trans hν_stat, fun ν' hν'_prob hν'_stat ↦ ?_⟩
    have : IsProbabilityMeasure ν' := hν'_prob
    exact hunique ν' hν'_prob ((hconv_eq ν').trans hν'_stat)
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    refine ⟨ν, hν_prob, (hconv_eq ν).trans hν_stat, fun ν' hν'_prob hν'_stat ↦ ?_⟩
    have : IsProbabilityMeasure ν' := hν'_prob
    exact hunique ν' hν'_prob ((hconv_eq ν').symm.trans hν'_stat)

/-- **Doeblin's uniform ergodicity theorem**: a Markov kernel `κ` on a
countably generated measurable space `E` satisfies multi-step global Doeblin minorization if and
only if it admits a unique stationary probability measure `π` toward which `(κ ^ n) x` converges
in total variation at a uniform exponential rate. -/
theorem doeblin_uniform_ergodicity_iff {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] (κ : Kernel E E) [IsMarkovKernel κ] :
    (∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure E, IsDoeblinMinorized (κ ^ n₀) δ ϕ) ↔
      ∃ π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π' : Measure E, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        ∃ C > 0, ∃ α > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : E,
          tvDist ((κ ^ n) x) π ≤ C * Real.exp (-α * n) := by
  refine ⟨fun ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ ↦ ?_, fun ⟨π, hπ_prob, hπ_inv, _, hexp⟩ ↦
    (exists_isDoeblinMinorized_pow_iff κ).mpr ⟨π, hπ_prob, hπ_inv, hexp⟩⟩
  have hϕ_prob : IsProbabilityMeasure ϕ := hD.isProbabilityMeasure
  have : Nonempty E := nonempty_of_isProbabilityMeasure ϕ
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hunique⟩ := hD.existsUnique_invariant_pow hn₀ hδ
  have : IsProbabilityMeasure π := hπ_prob
  obtain ⟨C, hC, α, hα, htv⟩ := hD.exists_exp_tvDist_pow_apply_invariant_le hn₀ hδ hπ_inv
  exact ⟨π, hπ_prob, hπ_inv, fun π' hπ'_prob hπ'_inv ↦ hunique π' ⟨hπ'_prob, hπ'_inv⟩,
    C, hC, α, hα, fun n _ x ↦ htv n x⟩

/-! ### 2. Unconditional Non-Vacuity Witnesses at `d = 1` and `d = 2` -/

/-- **Unconditional non-vacuity witness at `d = 1` for Assumption 3.1**:
`uniformMatrixMeasure 1 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)` satisfies
`EntryDensityAssumptions 1`. -/
theorem witness_entryDensityAssumptions_one_uniform_half :
    EntryDensityAssumptions 1
      (uniformMatrixMeasure 1 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)) :=
  uniformMatrixMeasure_entryDensityAssumptions 1 _ _
    (fun _ _ ↦ div_pos zero_lt_one zero_lt_two) (fun _ _ ↦ div_pos zero_lt_one zero_lt_two)

/-- **Unconditional non-vacuity witness at `d = 1` for Assumption 3.2**:
`scaledOrthogonalHaar 1 1` satisfies `OrthogonalDensityAssumptions 1 1`. -/
theorem witness_orthogonalDensityAssumptions_one :
    OrthogonalDensityAssumptions 1 1 (scaledOrthogonalHaar 1 1) :=
  scaledOrthogonalHaar_orthogonalDensityAssumptions 1 zero_lt_one

/-- **Unconditional non-vacuity witness at `d = 2` for Assumption 3.1**:
`iidGaussianMatrixMeasure 2 1` satisfies `EntryDensityAssumptions 2`. -/
theorem witness_entryDensityAssumptions_two :
    EntryDensityAssumptions 2 (iidGaussianMatrixMeasure 2 1) :=
  iidGaussianMatrixMeasure_entryDensityAssumptions 2 zero_lt_one

/-- **Unconditional non-vacuity witness at `d = 2` for Assumption 3.2**:
`scaledOrthogonalHaar 2 1` satisfies `OrthogonalDensityAssumptions 2 1`. -/
theorem witness_orthogonalDensityAssumptions_two :
    OrthogonalDensityAssumptions 2 1 (scaledOrthogonalHaar 2 1) :=
  scaledOrthogonalHaar_orthogonalDensityAssumptions 2 zero_lt_one

end Papers.arxiv_2602_10949
end

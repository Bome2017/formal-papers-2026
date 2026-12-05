module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.CartesianMesh
public import Papers.arxiv_2609_38871.LocalElimination
public import Papers.arxiv_2609_38871.MixedCriterion
public import Papers.arxiv_2609_38871.ReferencePatches
public import Papers.arxiv_2609_38871.VertexPatches
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Global Mixed Assembly, Schur Complement Structure, and Reduced Energy Equivalences

Global interaction-region assembly, vertex-local condensation, spherical-divergence equivalence,
coupling continuity, mixed stability criterion, unconditional positive definiteness, and reduced
energy equivalences from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for
Cell-Centered Nearly Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Source correspondence
`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
* Section 2.2–2.3 (`\label{eq:Uh}`--`\label{eq:reduced}`): `vertexBox`,
  `vertexBox_def`, `mem_vertexBox_toFinset`, `vertexSubcellCell`, `vertexSubcellCell_apply_val`,
  `sideSign_vertexSubcellCell`, `boxVol_vertexBox`, `GlobalDispDof`, `GlobalStressDof`,
  `GlobalRotDof`, `dispVec`, `dispVec_apply`, `curry_dispVec`, `dispVec_curry`,
  `dispVec_injective`, `vertexDispRestrict`, `vertexDispRestrict_def`, `vertexDispRestrict_apply`,
  `vertexDispRestrict_mulVec_apply`, `vertexMσ`, `vertexMσ_def`, `posDef_vertexMσ`,
  `vertexReducedMat`, `vertexReducedMat_def`, `dotProduct_vertexReducedMat_mulVec`,
  `isSymm_vertexReducedMat`, `posSemidef_vertexReducedMat`, `globalML2`, `globalML2_def`,
  `dotProduct_globalML2_mulVec`, `posDef_globalML2`, `globalMσ`, `globalMσ_def`, `posDef_globalMσ`,
  `globalMσ_zero_lam`, `globalMΓ`, `globalMΓ_def`, `dotProduct_globalMΓ_mulVec`, `posDef_globalMΓ`,
  `globalB`, `globalB_def`, `dotProduct_globalB_mulVec`, `globalC`, `globalC_def`,
  `globalC_transpose_mulVec_apply`, `globalC_transpose_mulVec_injective`, `globalReducedMat`,
  `globalReducedMat_def`, `globalReducedMat_eq_reducedMat`, `global_mixedSystem_iff_reduced`.
* Section 3.3: `vertexReducedMat_mul_patchRestrictMat_transpose_eq_zero`.
* Section 4.1 (`\label{ass:discrete-stability}`,
  `\label{eq:localsphericalenergy}`--`\label{eq:localremainderbound}`,
  `\label{eq:da-half-face}`--`\label{eq:slambdaequivalence}`): `discreteDiv_eq_sqrt_mul_dVal`,
  `globalReduced_quad_eq_sum_sSup`, `vertexRemDualSup`, `vertexRemDualSup_def`, `vertexRemMat`,
  `vertexRemMat_def`, `dotProduct_vertexRemMat_mulVec`, `vertex_spherical_splitting`,
  `globalB_continuity`, `global_mixed_stability_criterion`, `posDef_globalReducedMat`,
  `IsDiscreteShearStable`, `IsDiscreteShearStable_def`, `exists_discreteShearStable_grid`,
  `volumetricMat`, `volumetricMat_def`, `dotProduct_volumetricMat_mulVec_dispVec`, `shearMat`,
  `shearMat_def`, `shearParamMat`, `shearParamMat_def`, `dotProduct_shearParamMat_mulVec`,
  `exact_nearly_singular_form`, `shearParamMat_equiv`, `posDef_shearParamMat`,
  `reduced_operator_equivalence`.
-/

@[expose] public section
namespace Papers.arxiv_2609_38871
open Matrix

section VertexGeometry
private lemma fin2_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 :=
  Fin.ext (by have := b.isLt; have := Fin.val_ne_of_ne h; simp only [Fin.val_zero] at *; omega)

/-- Reference subcell box `Fin d → SubcellSide` of the interaction region around vertex `a`. -/
def vertexBox {d n : ℕ} (_hn : 0 < n) (a : Vertex d n) : Fin d → SubcellSide :=
  fun j ↦ if (a j).val = 0 then .pos else if (a j).val < n then .both else .neg
/-- Definitional expansion of `vertexBox`. -/
theorem vertexBox_def {d n : ℕ} (hn : 0 < n) (a : Vertex d n) (j : Fin d) :
    vertexBox hn a j = if (a j).val = 0 then .pos else if (a j).val < n then .both else .neg := rfl
private lemma mem_toFinset_pos_zero : ¬ ((0 : Fin 2) ∈ SubcellSide.pos.toFinset) := by decide
private lemma mem_toFinset_pos_one : (1 : Fin 2) ∈ SubcellSide.pos.toFinset := by decide
private lemma mem_toFinset_neg_zero : (0 : Fin 2) ∈ SubcellSide.neg.toFinset := by decide
private lemma mem_toFinset_neg_one : ¬ ((1 : Fin 2) ∈ SubcellSide.neg.toFinset) := by decide
private lemma mem_toFinset_both (b : Fin 2) : b ∈ SubcellSide.both.toFinset := by
  fin_cases b <;> decide

/-- Active 1D subcell coordinate membership in `vertexBox hn a j`. -/
@[simp] theorem mem_vertexBox_toFinset {d n : ℕ} (hn : 0 < n) (a : Vertex d n) (j : Fin d)
    (b : Fin 2) :
    b ∈ (vertexBox hn a j).toFinset ↔ if b = 0 then 0 < (a j).val else (a j).val < n := by
  rw [vertexBox_def]; by_cases h0 : (a j).val = 0
  · simp only [h0, ↓reduceIte]; fin_cases b
    · simp [mem_toFinset_pos_zero]
    · simp [mem_toFinset_pos_one, hn]
  · by_cases hlt : (a j).val < n <;> simp only [h0, hlt, ↓reduceIte] <;> fin_cases b
    · simp [mem_toFinset_both, Nat.pos_of_ne_zero h0]
    · simp [mem_toFinset_both]
    · simp [mem_toFinset_neg_zero, Nat.pos_of_ne_zero h0]
    · simp [mem_toFinset_neg_one]

/-- Explicit bijection between active subcells of `vertexBox hn a` and incident macro-cells. -/
def vertexSubcellCell {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    Subcell (vertexBox hn a) ≃ { c : Cell d n // c ∈ incidentCells a } where
  toFun q := ⟨fun j ↦ if h0 : q.1 j = 0 then ⟨(a j).val - 1, by
      have hp := (mem_vertexBox_toFinset hn a j 0).mp (h0 ▸ q.2 j)
      simp only [↓reduceIte] at hp; have := (a j).isLt; omega⟩
    else ⟨(a j).val, by
      simpa using (mem_vertexBox_toFinset hn a j 1).mp (fin2_eq_one_of_ne_zero h0 ▸ q.2 j)⟩,
    mem_incidentCells.mpr fun j ↦ by
      by_cases h0 : q.1 j = 0
      · right; have hp := (mem_vertexBox_toFinset hn a j 0).mp (h0 ▸ q.2 j)
        simp only [↓reduceIte] at hp; simp only [h0, ↓reduceDIte]; omega
      · left; simp [h0]⟩
  invFun c := ⟨fun j ↦ if (c.1 j).val + 1 = (a j).val then 0 else 1, fun j ↦ by
    rw [mem_vertexBox_toFinset]; have := (mem_incidentCells.mp c.2) j; have := (c.1 j).isLt
    by_cases h1 : (c.1 j).val + 1 = (a j).val <;> simp only [h1, ↓reduceIte, one_ne_zero] <;> omega⟩
  left_inv q := Subtype.ext <| funext fun j ↦ Fin.ext <| by
    by_cases h0 : q.1 j = 0
    · have hp := (mem_vertexBox_toFinset hn a j 0).mp (h0 ▸ q.2 j)
      simp only [↓reduceIte] at hp; simp [h0]; omega
    · simp [fin2_eq_one_of_ne_zero h0]
  right_inv c := Subtype.ext <| funext fun j ↦ Fin.ext <| by
    have := (mem_incidentCells.mp c.2) j
    by_cases h1 : (c.1 j).val + 1 = (a j).val <;> simp [h1] <;> omega

/-- Coordinate value of the macro-cell corresponding to subcell `q`. -/
theorem vertexSubcellCell_apply_val {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (q : Subcell (vertexBox hn a)) (j : Fin d) :
    ((vertexSubcellCell hn a q).1 j).val = if q.1 j = 0 then (a j).val - 1 else (a j).val := by
  by_cases h0 : q.1 j = 0 <;> simp [vertexSubcellCell, h0]
/-- Incidence sign `sideSign` evaluated on the macro-cell corresponding to subcell `q`. -/
theorem sideSign_vertexSubcellCell {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (q : Subcell (vertexBox hn a)) (j : Fin d) :
    sideSign a (vertexSubcellCell hn a q).1 j = if q.1 j = 0 then 1 else -1 := by
  rw [sideSign_def, vertexSubcellCell_apply_val]; by_cases h0 : q.1 j = 0
  · have hp := (mem_vertexBox_toFinset hn a j 0).mp (h0 ▸ q.2 j)
    simp only [↓reduceIte] at hp; simp [h0]; omega
  · simp [h0]
/-- Volume equality `boxVol d h (vertexBox hn a) = interactionRegionVol h a`. -/
theorem boxVol_vertexBox {d n : ℕ} (hn : 0 < n) (h : ℝ) (a : Vertex d n) :
    boxVol d h (vertexBox hn a) = interactionRegionVol h a := by
  rw [boxVol_def, interactionRegionVol_def, Fintype.card_congr (vertexSubcellCell hn a),
    Fintype.card_coe]

/-- Global cell-centered displacement degree-of-freedom index type `Cell d n × Fin d`. -/
abbrev GlobalDispDof (d n : ℕ) : Type := Cell d n × Fin d
/-- Global stress degree-of-freedom index type as a direct sum over interaction regions. -/
abbrev GlobalStressDof (d n : ℕ) (hn : 0 < n) : Type := Σ a : Vertex d n, StressDof (vertexBox hn a)
/-- Global rotation degree-of-freedom index type `Vertex d n × SkewPair d`. -/
abbrev GlobalRotDof (d n : ℕ) : Type := Vertex d n × SkewPair d
/-- Flatten a discrete displacement field `v : DispSpace d n` into a vector on `GlobalDispDof`. -/
def dispVec {d n : ℕ} (v : DispSpace d n) : GlobalDispDof d n → ℝ := Function.uncurry v
/-- Componentwise evaluation of `dispVec`. -/
@[simp] theorem dispVec_apply {d n : ℕ} (v : DispSpace d n) (p : GlobalDispDof d n) :
    dispVec v p = v p.1 p.2 := rfl
/-- Left inverse of `dispVec` via `Function.curry`. -/
@[simp] theorem curry_dispVec {d n : ℕ} (v : DispSpace d n) : Function.curry (dispVec v) = v := rfl
/-- Right inverse of `dispVec` via `Function.curry`. -/
@[simp] theorem dispVec_curry {d n : ℕ} (x : GlobalDispDof d n → ℝ) :
    dispVec (Function.curry x) = x := rfl
/-- Injectivity of `dispVec`. -/
theorem dispVec_injective {d n : ℕ} : Function.Injective (@dispVec d n) :=
  fun _ _ h ↦ by simpa using congrArg Function.curry h

/-- Restriction matrix mapping global displacements to local subcell displacements at `a`. -/
def vertexDispRestrict {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    Matrix (Subcell (vertexBox hn a) × Fin d) (GlobalDispDof d n) ℝ :=
  Matrix.of fun qi p ↦ if (vertexSubcellCell hn a qi.1).1 = p.1 ∧ qi.2 = p.2 then 1 else 0
/-- Definitional expansion of `vertexDispRestrict`. -/
theorem vertexDispRestrict_def {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    vertexDispRestrict hn a = Matrix.of fun qi p ↦
      if (vertexSubcellCell hn a qi.1).1 = p.1 ∧ qi.2 = p.2 then 1 else 0 := rfl
/-- Entrywise evaluation of `vertexDispRestrict`. -/
@[simp] theorem vertexDispRestrict_apply {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (qi : Subcell (vertexBox hn a) × Fin d) (p : GlobalDispDof d n) :
    vertexDispRestrict hn a qi p =
      if (vertexSubcellCell hn a qi.1).1 = p.1 ∧ qi.2 = p.2 then 1 else 0 := rfl
/-- Matrix-vector action of `vertexDispRestrict`. -/
@[simp] theorem vertexDispRestrict_mulVec_apply {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (u : GlobalDispDof d n → ℝ) (qi : Subcell (vertexBox hn a) × Fin d) :
    (vertexDispRestrict hn a *ᵥ u) qi = u ((vertexSubcellCell hn a qi.1).1, qi.2) := by
  simp only [mulVec, dotProduct, vertexDispRestrict_apply]
  rw [Finset.sum_eq_single ((vertexSubcellCell hn a qi.1).1, qi.2)]
  · simp
  · intro p _ hp; simp [show ¬((vertexSubcellCell hn a qi.1).1 = p.1 ∧ qi.2 = p.2) from
      fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)]
  · intro hm; exact absurd (Finset.mem_univ _) hm
end VertexGeometry

section GlobalMixedSystem
private lemma indicator_dotProduct {α : Type*} [Fintype α] [DecidableEq α] (p : α) (x : α → ℝ) :
    (fun q ↦ if q = p then (1 : ℝ) else 0) ⬝ᵥ x = x p := by
  simp only [dotProduct]; rw [Finset.sum_eq_single p] <;> simp_all
private lemma mulVec_indicator_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    (A *ᵥ fun k ↦ if k = j then (1 : ℝ) else 0) i = A i j := by
  simp only [mulVec, dotProduct]; rw [Finset.sum_eq_single j] <;> simp_all
private lemma sigmaBlock_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (M : ∀ i, Matrix (α i) (α i) ℝ) (x : (Σ i, α i) → ℝ) :
    x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ i, (fun a ↦ x ⟨i, a⟩) ⬝ᵥ (M i *ᵥ fun a ↦ x ⟨i, a⟩) := by
  simp only [dotProduct, mulVec, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm
private lemma posDef_sigmaBlock {ι : Type*} [Finite ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] {M : ∀ i, Matrix (α i) (α i) ℝ}
    (hM : ∀ i, (M i).PosDef) : (Matrix.blockDiagonal' M).PosDef := by
  have := Fintype.ofFinite ι; have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  have hsymm : (Matrix.blockDiagonal' M).IsSymm := by
    ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩; simp only [Matrix.transpose_apply, Matrix.blockDiagonal'_apply]
    by_cases h : i₁ = i₂
    · subst h; simp [(hM i₁).isHermitian.isSymm.apply x₁ x₂]
    · simp [h, Ne.symm h]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, (fun a ↦ x ⟨i, a⟩) ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext fun ⟨i, a⟩ ↦ congrFun (hall i) a)
  rw [star_trivial, sigmaBlock_quad]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · simpa only [star_trivial] using (hM i).posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using (hM i₀).dotProduct_mulVec_pos hi₀
private lemma sigmaBlock_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : ∀ i, Matrix (α i) (α i) ℝ} (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' fun i ↦ (M i)⁻¹ := by
  apply Matrix.inv_eq_left_inv; rw [← Matrix.blockDiagonal'_mul,
    show (fun i ↦ (M i)⁻¹ * M i) = (1 : ∀ i, Matrix (α i) (α i) ℝ) from funext fun i ↦
      Matrix.nonsing_inv_mul (M i) ((M i).isUnit_iff_isUnit_det.mp (hM i).isUnit),
    Matrix.blockDiagonal'_one]
private lemma inv_smul_matrix_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_left_inv; rw [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit),
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Local vertex compliance matrix `M_{σ,a}` on `vertexBox hn a`. -/
noncomputable def vertexMσ {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    Matrix (StressDof (vertexBox hn a)) (StressDof (vertexBox hn a)) ℝ :=
  complianceMat d (boxMDev d h (vertexBox hn a)) (boxMSph d h (vertexBox hn a)) μ lam
/-- Definitional expansion of `vertexMσ`. -/
theorem vertexMσ_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    vertexMσ hn h μ lam a =
      complianceMat d (boxMDev d h (vertexBox hn a)) (boxMSph d h (vertexBox hn a)) μ lam := rfl
/-- Positive definiteness of `vertexMσ` for `d ≠ 0`, `0 < h`, `0 < μ`, and `0 ≤ lam`. -/
theorem posDef_vertexMσ {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0) {h μ lam : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (a : Vertex d n) :
    (vertexMσ hn h μ lam a).PosDef :=
  posDef_complianceMat hd (boxML2_posDef hh _) (boxMDev_posSemidef hh.le _)
    (boxMSph_posSemidef hh.le _) (boxML2_eq_boxMDev_add_boxMSph hd h _) hμ hlam

/-- Local reduced displacement stiffness contribution `R_aᵀ A_{λ,a} R_a` at vertex `a`. -/
noncomputable def vertexReducedMat {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  (vertexDispRestrict hn a)ᵀ *
    reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a)) (boxC d h (vertexBox hn a)) *
    vertexDispRestrict hn a
/-- Definitional expansion of `vertexReducedMat`. -/
theorem vertexReducedMat_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    vertexReducedMat hn h μ lam a = (vertexDispRestrict hn a)ᵀ *
      reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a)) (boxC d h (vertexBox hn a)) *
      vertexDispRestrict hn a := rfl
/-- Quadratic/bilinear evaluation of `vertexReducedMat` via `vertexDispRestrict`. -/
theorem dotProduct_vertexReducedMat_mulVec {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ)
    (a : Vertex d n) (u w : GlobalDispDof d n → ℝ) :
    u ⬝ᵥ (vertexReducedMat hn h μ lam a *ᵥ w) = (vertexDispRestrict hn a *ᵥ u) ⬝ᵥ
      (reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a))
        (boxC d h (vertexBox hn a)) *ᵥ (vertexDispRestrict hn a *ᵥ w)) := by
  dsimp [vertexReducedMat]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
/-- Symmetry of `vertexReducedMat`. -/
theorem isSymm_vertexReducedMat {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0) {h μ lam : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (a : Vertex d n) :
    (vertexReducedMat hn h μ lam a).IsSymm := by
  have hK := isSymm_reducedMat (posDef_vertexMσ hn hd hh hμ hlam a)
    (boxB d h (vertexBox hn a)) (boxC_transpose_mulVec_injective hh _)
  dsimp [vertexReducedMat]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK.eq, Matrix.mul_assoc]
/-- Positive semidefiniteness of `vertexReducedMat`. -/
theorem posSemidef_vertexReducedMat {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0) {h μ lam : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (a : Vertex d n) :
    (vertexReducedMat hn h μ lam a).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_vertexReducedMat hn hd hh hμ hlam a)) fun u ↦ ?_
  rw [star_trivial, dotProduct_vertexReducedMat_mulVec]
  simpa only [star_trivial] using (posSemidef_reducedMat (posDef_vertexMσ hn hd hh hμ hlam a)
    (boxB d h (vertexBox hn a)) (boxC_transpose_mulVec_injective hh _)).dotProduct_mulVec_nonneg _
/-- Patch-support orthogonality when `incidentCells a` is disjoint from `cells`. -/
theorem vertexReducedMat_mul_patchRestrictMat_transpose_eq_zero {d n : ℕ} (hn : 0 < n)
    (h μ lam : ℝ) (a : Vertex d n) (cells : Finset (Cell d n))
    (hdisj : Disjoint (incidentCells a) cells) :
    vertexReducedMat hn h μ lam a * (patchRestrictMat cells)ᵀ = 0 := by
  refine localMat_mul_patchRestrictMat_transpose_eq_zero _ (incidentCells a) cells ?_ hdisj
  intro p q hpq; by_contra hnot; apply hpq
  dsimp [vertexReducedMat]; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun qj _ ↦ ?_
  rw [Matrix.mul_apply]; by_cases hq : q.1 ∈ incidentCells a
  · have hp : p.1 ∉ incidentCells a := fun hp' ↦ hnot ⟨hp', hq⟩
    rw [Finset.sum_eq_zero fun qi _ ↦ by
      simp [Matrix.transpose_apply, vertexDispRestrict_apply,
        show (vertexSubcellCell hn a qi.1).1 ≠ p.1 from
          fun heq ↦ hp (heq ▸ (vertexSubcellCell hn a qi.1).2)], zero_mul]
  · simp [vertexDispRestrict_apply, show (vertexSubcellCell hn a qj.1).1 ≠ q.1 from
      fun heq ↦ hq (heq ▸ (vertexSubcellCell hn a qj.1).2)]

/-- Global block-diagonal stress `L²` mass matrix `M_{L²,h}` on `GlobalStressDof d n hn`. -/
noncomputable def globalML2 {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    Matrix (GlobalStressDof d n hn) (GlobalStressDof d n hn) ℝ :=
  Matrix.blockDiagonal' fun a ↦ boxML2 d h (vertexBox hn a)
/-- Definitional expansion of `globalML2`. -/
theorem globalML2_def {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    globalML2 (d := d) hn h = Matrix.blockDiagonal' fun a ↦ boxML2 d h (vertexBox hn a) := rfl
/-- Quadratic form expansion of `globalML2` as a vertex sum. -/
theorem dotProduct_globalML2_mulVec {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (τ : GlobalStressDof d n hn → ℝ) :
    τ ⬝ᵥ (globalML2 hn h *ᵥ τ) = ∑ a : Vertex d n,
      (fun l ↦ τ ⟨a, l⟩) ⬝ᵥ (boxML2 d h (vertexBox hn a) *ᵥ fun l ↦ τ ⟨a, l⟩) :=
  sigmaBlock_quad _ τ
/-- Positive definiteness of `globalML2` whenever `0 < h`. -/
theorem posDef_globalML2 (d n : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    (globalML2 (d := d) hn h).PosDef :=
  posDef_sigmaBlock (α := fun a ↦ StressDof (vertexBox hn a)) fun a ↦
    boxML2_posDef (d := d) hh (vertexBox hn a)

/-- Global block-diagonal stress compliance matrix `M_{σ,h}` on `GlobalStressDof d n hn`. -/
noncomputable def globalMσ {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) :
    Matrix (GlobalStressDof d n hn) (GlobalStressDof d n hn) ℝ :=
  Matrix.blockDiagonal' fun a ↦ vertexMσ hn h μ lam a
/-- Definitional expansion of `globalMσ`. -/
theorem globalMσ_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) :
    globalMσ (d := d) hn h μ lam = Matrix.blockDiagonal' fun a ↦ vertexMσ hn h μ lam a := rfl
/-- Positive definiteness of `globalMσ` for `d ≠ 0`, `0 < h`, `0 < μ`, and `0 ≤ lam`. -/
theorem posDef_globalMσ (d n : ℕ) (hn : 0 < n) (hd : d ≠ 0) {h μ lam : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) : (globalMσ (d := d) hn h μ lam).PosDef :=
  posDef_sigmaBlock (α := fun a ↦ StressDof (vertexBox hn a)) fun a ↦
    posDef_vertexMσ hn hd hh hμ hlam a
/-- At `λ = 0`, `globalMσ hn h μ 0` equals `(1 / (2 * μ)) • globalML2 hn h`. -/
theorem globalMσ_zero_lam {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0) (h μ : ℝ) :
    globalMσ (d := d) hn h μ 0 = (1 / (2 * μ)) • globalML2 (d := d) hn h := by
  ext ⟨a₁, l₁⟩ ⟨a₂, l₂⟩
  simp only [globalMσ, globalML2, Matrix.blockDiagonal'_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a₁ = a₂
  · subst ha; simp only [↓reduceDIte]
    rw [vertexMσ, complianceMat_zero_eq d (boxML2_eq_boxMDev_add_boxMSph hd h _) μ]; rfl
  · simp [ha]

/-- Global block-diagonal rotation `L²` mass matrix `M_{Γ,h}` on `GlobalRotDof d n`. -/
noncomputable def globalMΓ {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    Matrix (GlobalRotDof d n) (GlobalRotDof d n) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd (Vertex d n) (SkewPair d))
    (Equiv.sigmaEquivProd (Vertex d n) (SkewPair d))
    (Matrix.blockDiagonal' fun a : Vertex d n ↦ boxMΓ d h (vertexBox hn a))
/-- Definitional expansion of `globalMΓ`. -/
theorem globalMΓ_def {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    globalMΓ (d := d) hn h = Matrix.reindex (Equiv.sigmaEquivProd (Vertex d n) (SkewPair d))
      (Equiv.sigmaEquivProd (Vertex d n) (SkewPair d))
      (Matrix.blockDiagonal' fun a : Vertex d n ↦ boxMΓ d h (vertexBox hn a)) := rfl
/-- Quadratic form expansion of `globalMΓ` as a vertex sum. -/
theorem dotProduct_globalMΓ_mulVec {d n : ℕ} (hn : 0 < n) (h : ℝ) (η : GlobalRotDof d n → ℝ) :
    η ⬝ᵥ (globalMΓ hn h *ᵥ η) = ∑ a : Vertex d n,
      (fun p ↦ η (a, p)) ⬝ᵥ (boxMΓ d h (vertexBox hn a) *ᵥ fun p ↦ η (a, p)) := by
  let e := Equiv.sigmaEquivProd (Vertex d n) (SkewPair d)
  simpa [globalMΓ, e, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Fintype.sum_equiv e (fun x ↦ η (e x) * _) (fun y ↦ η y * _) (fun _ ↦ rfl)] using
    sigmaBlock_quad (fun a : Vertex d n ↦ boxMΓ d h (vertexBox hn a)) (η ∘ e)
/-- Positive definiteness of `globalMΓ` whenever `0 < h`. -/
theorem posDef_globalMΓ (d n : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    (globalMΓ (d := d) hn h).PosDef := by
  rw [globalMΓ, Matrix.reindex_apply]; exact PosDef.submatrix
    (posDef_sigmaBlock (α := fun _ ↦ SkewPair d) fun a ↦ boxMΓ_posDef hh (vertexBox hn a))
    (Equiv.sigmaEquivProd _ _).symm.injective

/-- Global stress-displacement coupling matrix `B_h`. -/
noncomputable def globalB {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    Matrix (GlobalDispDof d n) (GlobalStressDof d n hn) ℝ :=
  Matrix.of fun p al ↦ ((vertexDispRestrict hn al.1)ᵀ * boxB d h (vertexBox hn al.1)) p al.2
/-- Definitional expansion of `globalB`. -/
theorem globalB_def {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    globalB (d := d) hn h = Matrix.of fun p al ↦
      ((vertexDispRestrict hn al.1)ᵀ * boxB d h (vertexBox hn al.1)) p al.2 := rfl
/-- Pairing identity for `globalB hn h *ᵥ τ` as a vertex sum. -/
theorem dotProduct_globalB_mulVec {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (u : GlobalDispDof d n → ℝ) (τ : GlobalStressDof d n hn → ℝ) :
    u ⬝ᵥ (globalB hn h *ᵥ τ) = ∑ a : Vertex d n,
      (vertexDispRestrict hn a *ᵥ u) ⬝ᵥ (boxB d h (vertexBox hn a) *ᵥ fun l ↦ τ ⟨a, l⟩) := by
  have hexpand : ∀ a : Vertex d n,
      (vertexDispRestrict hn a *ᵥ u) ⬝ᵥ (boxB d h (vertexBox hn a) *ᵥ fun l ↦ τ ⟨a, l⟩) =
        ∑ p : GlobalDispDof d n, ∑ l : StressDof (vertexBox hn a),
          u p * (((vertexDispRestrict hn a)ᵀ * boxB d h (vertexBox hn a)) p l * τ ⟨a, l⟩) := by
    intro a; rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      mulVec_mulVec]; simp only [dotProduct, mulVec, Finset.mul_sum]
  simp_rw [hexpand]; rw [Finset.sum_comm]; simp only [dotProduct, mulVec, globalB,
    Matrix.of_apply, Fintype.sum_sigma, Finset.mul_sum]

/-- Global stress-rotation coupling matrix `C_h`. -/
noncomputable def globalC {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    Matrix (GlobalRotDof d n) (GlobalStressDof d n hn) ℝ :=
  Matrix.of fun ap bl ↦
    if hEq : ap.1 = bl.1 then boxC d h (vertexBox hn ap.1) ap.2 (hEq ▸ bl.2) else 0
/-- Definitional expansion of `globalC`. -/
theorem globalC_def {d n : ℕ} (hn : 0 < n) (h : ℝ) :
    globalC (d := d) hn h = Matrix.of fun ap bl ↦
      if hEq : ap.1 = bl.1 then boxC d h (vertexBox hn ap.1) ap.2 (hEq ▸ bl.2) else 0 := rfl
/-- Vertex-block action of `(globalC hn h)ᵀ *ᵥ η`. -/
theorem globalC_transpose_mulVec_apply {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (η : GlobalRotDof d n → ℝ) (al : GlobalStressDof d n hn) :
    ((globalC hn h)ᵀ *ᵥ η) al =
      ((boxC d h (vertexBox hn al.1))ᵀ *ᵥ fun p ↦ η (al.1, p)) al.2 := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, globalC, Matrix.of_apply,
    Fintype.sum_prod_type]; rw [Finset.sum_eq_single al.1]
  · simp
  · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hba]
  · intro hm; exact absurd (Finset.mem_univ al.1) hm
/-- Injectivity of `(globalC hn h)ᵀ *ᵥ ·` whenever `0 < h`. -/
theorem globalC_transpose_mulVec_injective (d n : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    Function.Injective (globalC (d := d) hn h)ᵀ.mulVec := by
  intro η₁ η₂ hη; ext ⟨a, p⟩
  refine congrFun (boxC_transpose_mulVec_injective hh (vertexBox hn a)
    (a₁ := fun q ↦ η₁ (a, q)) (a₂ := fun q ↦ η₂ (a, q)) (funext fun l ↦ ?_)) p
  simpa [globalC_transpose_mulVec_apply] using congrFun hη ⟨a, l⟩

/-- Global assembled reduced displacement stiffness matrix `A_{λ,h} = ∑_a R_aᵀ A_{λ,a} R_a`. -/
noncomputable def globalReducedMat {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  ∑ a : Vertex d n, vertexReducedMat hn h μ lam a
/-- Definitional expansion of `globalReducedMat`. -/
theorem globalReducedMat_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) :
    globalReducedMat (d := d) hn h μ lam = ∑ a : Vertex d n, vertexReducedMat hn h μ lam a := rfl

private lemma globalB_mulVec_eq_sum {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (τ : GlobalStressDof d n hn → ℝ) :
    globalB hn h *ᵥ τ = ∑ a : Vertex d n,
      (vertexDispRestrict hn a)ᵀ *ᵥ (boxB d h (vertexBox hn a) *ᵥ fun l ↦ τ ⟨a, l⟩) := by
  ext p; rw [← indicator_dotProduct p (globalB hn h *ᵥ τ), dotProduct_globalB_mulVec,
    Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      indicator_dotProduct]
private lemma globalC_mulVec_apply {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (τ : GlobalStressDof d n hn → ℝ) (a : Vertex d n) (p : SkewPair d) :
    (globalC hn h *ᵥ τ) (a, p) = (boxC d h (vertexBox hn a) *ᵥ fun l ↦ τ ⟨a, l⟩) p := by
  simp only [mulVec, dotProduct, globalC, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hba]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- Exact block-elimination identity `globalReducedMat = reducedMat globalMσ globalB globalC`. -/
theorem globalReducedMat_eq_reducedMat {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    globalReducedMat (d := d) hn h μ lam =
      reducedMat (globalMσ (d := d) hn h μ lam)
        (globalB (d := d) hn h) (globalC (d := d) hn h) := by
  have hvec : ∀ u : GlobalDispDof d n → ℝ, globalReducedMat hn h μ lam *ᵥ u =
      reducedMat (globalMσ hn h μ lam) (globalB hn h) (globalC hn h) *ᵥ u := fun u ↦ by
    let ua (a : Vertex d n) := vertexDispRestrict hn a *ᵥ u
    let fa (a : Vertex d n) := reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a))
      (boxC d h (vertexBox hn a)) *ᵥ ua a
    let γa (a : Vertex d n) := -(Matrix.schurComplement1 (vertexMσ hn h μ lam a)
      (boxC d h (vertexBox hn a)))⁻¹ *ᵥ ((boxC d h (vertexBox hn a) *
      (vertexMσ hn h μ lam a)⁻¹ * (boxB d h (vertexBox hn a))ᵀ) *ᵥ ua a)
    let σa (a : Vertex d n) := -(vertexMσ hn h μ lam a)⁻¹ *ᵥ
      ((boxB d h (vertexBox hn a))ᵀ *ᵥ ua a + (boxC d h (vertexBox hn a))ᵀ *ᵥ γa a)
    have hloc := fun a ↦ (mixedSystem_iff_reduced (posDef_vertexMσ hn hd hh hμ hlam a) _
      (boxC_transpose_mulVec_injective hh _) (σa a) (ua a) (fa a) (γa a)).mpr ⟨rfl, rfl, rfl⟩
    let σ : GlobalStressDof d n hn → ℝ := fun al ↦ σa al.1 al.2
    let γ : GlobalRotDof d n → ℝ := fun ap ↦ γa ap.1 ap.2
    have hM : ∀ a l, (globalMσ hn h μ lam *ᵥ σ) ⟨a, l⟩ = (vertexMσ hn h μ lam a *ᵥ σa a) l := by
      intro a l; simp only [mulVec, dotProduct, globalMσ, Matrix.blockDiagonal'_apply,
        Fintype.sum_sigma, σ]; rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hba]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hBt : ∀ a l, ((globalB hn h)ᵀ *ᵥ u) ⟨a, l⟩ =
        ((boxB d h (vertexBox hn a))ᵀ *ᵥ ua a) l := fun a l ↦ by
      simp only [mulVec, dotProduct, Matrix.transpose_apply, globalB, Matrix.of_apply,
        Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ua]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : globalMσ hn h μ lam *ᵥ σ + (globalB hn h)ᵀ *ᵥ u + (globalC hn h)ᵀ *ᵥ γ = 0 := by
      ext ⟨a, l⟩; simp only [Pi.add_apply, Pi.zero_apply, hM, hBt,
        globalC_transpose_mulVec_apply, γ]; exact congrFun (hloc a).1 l
    have h2 : globalB hn h *ᵥ σ = -(globalReducedMat hn h μ lam *ᵥ u) := by
      dsimp [globalReducedMat]; rw [globalB_mulVec_eq_sum, sum_mulVec, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        change (vertexDispRestrict hn a)ᵀ *ᵥ (boxB d h (vertexBox hn a) *ᵥ σa a) = _
        dsimp [vertexReducedMat]
        rw [(hloc a).2.1, mulVec_neg, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ((mixedSystem_iff_reduced (posDef_globalMσ d n hn hd hh hμ hlam) (globalB hn h)
      (globalC_transpose_mulVec_injective d n hn hh) σ u
      (globalReducedMat hn h μ lam *ᵥ u) γ).mp ⟨h1, h2, funext fun ⟨a, p⟩ ↦ by
        rw [Pi.zero_apply, globalC_mulVec_apply]; exact congrFun (hloc a).2.2 p⟩).1.symm
  ext p q; rw [← mulVec_indicator_apply (globalReducedMat hn h μ lam) p q,
    ← mulVec_indicator_apply (reducedMat (globalMσ hn h μ lam) (globalB hn h) (globalC hn h)) p q,
    hvec]

/-- Global block-elimination equivalence between the three-field saddle-point system and the
reduced displacement system `globalReducedMat hn h μ lam *ᵥ u = f`. -/
theorem global_mixedSystem_iff_reduced {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (σ : GlobalStressDof d n hn → ℝ) (u f : GlobalDispDof d n → ℝ) (γ : GlobalRotDof d n → ℝ) :
    (globalMσ hn h μ lam *ᵥ σ + (globalB hn h)ᵀ *ᵥ u + (globalC hn h)ᵀ *ᵥ γ = 0 ∧
      globalB hn h *ᵥ σ = -f ∧ globalC hn h *ᵥ σ = 0) ↔
      (globalReducedMat hn h μ lam *ᵥ u = f ∧
        γ = -(Matrix.schurComplement1 (globalMσ hn h μ lam) (globalC hn h))⁻¹ *ᵥ
          ((globalC hn h * (globalMσ hn h μ lam)⁻¹ * (globalB hn h)ᵀ) *ᵥ u) ∧
        σ = -(globalMσ hn h μ lam)⁻¹ *ᵥ
          ((globalB hn h)ᵀ *ᵥ u + (globalC hn h)ᵀ *ᵥ γ)) := by
  rw [globalReducedMat_eq_reducedMat hn hd hh hμ hlam]
  exact mixedSystem_iff_reduced (posDef_globalMσ d n hn hd hh hμ hlam) (globalB hn h)
    (globalC_transpose_mulVec_injective d n hn hh) σ u f γ
end GlobalMixedSystem

section SphericalAndStability
private def dofSubface {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (l : StressDof (vertexBox hn a)) : PrimarySubface d n :=
  ⟨l.1.1, a l.1.1, fun j ↦
    if h0 : l.1.2.1 j.1 = 0 then ⟨2 * (a j.1).val - 1, by
      have hp := (mem_vertexBox_toFinset hn a j.1 _).mp (l.2.2 j.1 j.2)
      simp only [h0, ↓reduceIte] at hp; have := (a j.1).isLt; omega⟩
    else ⟨2 * (a j.1).val, by
      have hp := (mem_vertexBox_toFinset hn a j.1 _).mp (l.2.2 j.1 j.2)
      simp only [h0, ↓reduceIte] at hp; omega⟩⟩

private lemma subfaceVertex_dofSubface {d n : ℕ} (hn : 0 < n) (a : Vertex d n)
    (l : StressDof (vertexBox hn a)) : subfaceVertex (dofSubface hn a l) = a := funext fun j ↦ by
  by_cases hj : j = l.1.1
  · subst hj; simp [subfaceVertex_def, dofSubface]
  · simp only [subfaceVertex_def, dofSubface, hj, ↓reduceDIte]
    by_cases h0 : l.1.2.1 j = 0 <;> simp only [h0, ↓reduceDIte]
    · have hp := (mem_vertexBox_toFinset hn a j _).mp (l.2.2 j hj)
      simp only [h0, ↓reduceIte] at hp; exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)

private lemma dofSubface_injective {d n : ℕ} (hn : 0 < n) :
    Function.Injective (fun al : GlobalStressDof d n hn ↦
      (dofSubface hn al.1 al.2, al.2.1.2.2)) := by
  rintro ⟨a₁, ⟨⟨k₁, t₁, i₁⟩, ht₁0, ht₁⟩⟩ ⟨a₂, ⟨⟨k₂, t₂, i₂⟩, ht₂0, ht₂⟩⟩ heq
  have he : dofSubface hn a₁ ⟨⟨k₁, t₁, i₁⟩, ht₁0, ht₁⟩ =
      dofSubface hn a₂ ⟨⟨k₂, t₂, i₂⟩, ht₂0, ht₂⟩ := congrArg Prod.fst heq
  have hi : i₁ = i₂ := congrArg Prod.snd heq
  have hk : k₁ = k₂ := congrArg PrimarySubface.dir he
  have ha : a₁ = a₂ := by
    rw [← subfaceVertex_dofSubface hn a₁ ⟨⟨k₁, t₁, i₁⟩, ht₁0, ht₁⟩, he, subfaceVertex_dofSubface]
  subst ha hk hi
  refine Sigma.ext rfl (heq_of_eq <| Subtype.ext <| Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl))
  by_cases hj : j = k₁
  · subst hj; exact ht₁0.trans ht₂0.symm
  · have ht : ((dofSubface hn a₁ ⟨⟨k₁, t₁, i₁⟩, ht₁0, ht₁⟩).trans ⟨j, hj⟩).val =
        ((dofSubface hn a₁ ⟨⟨k₁, t₂, i₁⟩, ht₂0, ht₂⟩).trans ⟨j, hj⟩).val :=
      by simpa [dofSubface] using congrArg (fun s : PrimarySubface d n ↦
        if hd : s.dir = k₁ then (s.trans ⟨j, hd.symm ▸ hj⟩).val else 0) he
    have hv1 : ((dofSubface hn a₁ ⟨⟨k₁, t₁, i₁⟩, ht₁0, ht₁⟩).trans ⟨j, hj⟩).val =
        if t₁ j = 0 then 2 * (a₁ j).val - 1 else 2 * (a₁ j).val := by
      dsimp only [dofSubface]; split_ifs <;> rfl
    have hv2 : ((dofSubface hn a₁ ⟨⟨k₁, t₂, i₁⟩, ht₂0, ht₂⟩).trans ⟨j, hj⟩).val =
        if t₂ j = 0 then 2 * (a₁ j).val - 1 else 2 * (a₁ j).val := by
      dsimp only [dofSubface]; split_ifs <;> rfl
    rw [hv1, hv2] at ht
    by_cases h1 : t₁ j = 0 <;> by_cases h2 : t₂ j = 0
    · exact h1.trans h2.symm
    · have hp := (mem_vertexBox_toFinset hn a₁ j _).mp (ht₁ j hj)
      simp only [h1, h2, ↓reduceIte] at hp ht; omega
    · have hp := (mem_vertexBox_toFinset hn a₁ j _).mp (ht₂ j hj)
      simp only [h1, h2, ↓reduceIte] at hp ht; omega
    · exact (fin2_eq_one_of_ne_zero h1).trans (fin2_eq_one_of_ne_zero h2).symm

private lemma boxB_transpose_mulVec_vertexDispRestrict {d n : ℕ} (hn : 0 < n) (h : ℝ)
    (a : Vertex d n) (v : DispSpace d n) (l : StressDof (vertexBox hn a)) :
    ((boxB d h (vertexBox hn a))ᵀ *ᵥ (vertexDispRestrict hn a *ᵥ dispVec v)) l =
      -(h / 2) ^ (d - 1) * subfaceJump v (dofSubface hn a l) l.1.2.2 := by
  set e := dofSubface hn a l
  have he_dir : e.dir = l.1.1 := rfl; have he_slab : e.slab = a l.1.1 := rfl
  have htrans : ∀ j (hj : j ≠ e.dir), (e.trans ⟨j, hj⟩).val / 2 =
      if l.1.2.1 j = 0 then (a j).val - 1 else (a j).val := fun j hj ↦ by
    have hv : (e.trans ⟨j, hj⟩).val =
        if l.1.2.1 j = 0 then 2 * (a j).val - 1 else 2 * (a j).val := by
      dsimp only [e, dofSubface]; split_ifs <;> rfl
    rw [hv]; split_ifs with hl0
    · have hp := (mem_vertexBox_toFinset hn a j _).mp (l.2.2 j (he_dir ▸ hj))
      simp only [hl0, ↓reduceIte] at hp; omega
    · omega
  have hminus : ∀ (h0 : (0 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset) (hm : 0 < e.slab.val),
      (vertexSubcellCell hn a (l.adjSubcell 0 h0)).1 = e.minusCell hm := fun h0 hm ↦ by
    funext j; apply Fin.ext; rw [vertexSubcellCell_apply_val, StressDof.adjSubcell_def,
      show (e.minusCell hm j).val =
        if hj : j = e.dir then e.slab.val - 1 else (e.trans ⟨j, hj⟩).val / 2 by
        change (if hj : j = e.dir then (⟨_, _⟩ : Fin n) else ⟨_, _⟩).val = _; split_ifs <;> rfl]
    by_cases hj : j = l.1.1
    · subst hj; simp [he_dir, he_slab]
    · simp [hj, he_dir ▸ hj, htrans j (he_dir ▸ hj)]
  have hplus : ∀ (h1 : (1 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset) (hp : e.slab.val < n),
      (vertexSubcellCell hn a (l.adjSubcell 1 h1)).1 = e.plusCell hp := fun h1 hp ↦ by
    funext j; apply Fin.ext; rw [vertexSubcellCell_apply_val, StressDof.adjSubcell_def,
      show (e.plusCell hp j).val =
        if hj : j = e.dir then e.slab.val else (e.trans ⟨j, hj⟩).val / 2 by
        change (if hj : j = e.dir then (⟨_, _⟩ : Fin n) else ⟨_, _⟩).val = _; split_ifs <;> rfl]
    by_cases hj : j = l.1.1
    · subst hj; simp [he_dir, he_slab]
    · simp [hj, he_dir ▸ hj, htrans j (he_dir ▸ hj)]
  rw [boxB_transpose_mulVec_apply, subfaceJump_def, Pi.sub_apply]
  simp only [vertexDispRestrict_mulVec_apply, dispVec_apply]
  have hiff0 : (0 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset ↔ 0 < e.slab.val := by
    rw [mem_vertexBox_toFinset, he_slab]; simp
  have hiff1 : (1 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset ↔ e.slab.val < n := by
    rw [mem_vertexBox_toFinset, he_slab]; simp
  by_cases h0 : (0 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset <;>
    by_cases h1 : (1 : Fin 2) ∈ (vertexBox hn a l.1.1).toFinset
  · simp only [h0, h1, hiff0.mp h0, hiff1.mp h1, ↓reduceDIte, hminus, hplus]; ring
  · simp only [h0, h1, hiff0.mp h0, mt hiff1.mpr h1, ↓reduceDIte, hminus, Pi.zero_apply]; ring
  · simp only [h0, h1, mt hiff0.mpr h0, hiff1.mp h1, ↓reduceDIte, hplus, Pi.zero_apply]; ring
  · simp [h0, h1, mt hiff0.mpr h0, mt hiff1.mpr h1]

/-- Exact identity `(D_h v)_a = √d d_a(v)` relating the discrete volumetric divergence to the
local spherical stress pairing. -/
theorem discreteDiv_eq_sqrt_mul_dVal {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (v : DispSpace d n) (a : Vertex d n) :
    discreteDiv h v a = Real.sqrt d *
      dVal (boxB d h (vertexBox hn a)) (unitSphericalMode d h (vertexBox hn a))
        (vertexDispRestrict hn a *ᵥ dispVec v) := by
  let box := vertexBox hn a; let ua := vertexDispRestrict hn a *ᵥ dispVec v
  have hB_id : boxB d h box *ᵥ identityStressDof box =
      fun qi ↦ (h / 2) ^ (d - 1) * (if qi.1.1 qi.2 = 0 then 1 else -1) := by
    ext ⟨q, k⟩; simp only [mulVec, dotProduct, boxB_def, Matrix.of_apply, identityStressDof_def]
    rw [Finset.sum_eq_single (dofOfSubcell q k k)]
    · have hc : k = (dofOfSubcell q k k).1.2.2 ∧
          ∀ j : Fin d, j ≠ (dofOfSubcell q k k).1.1 → q.1 j = (dofOfSubcell q k k).1.2.1 j :=
        ⟨rfl, fun j hj ↦ by simp [show j ≠ k from hj]⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]
      simp only [dofOfSubcell_dir, dofOfSubcell_comp, ↓reduceIte, mul_one]; rfl
    · intro l _ hl
      by_cases hcond : (k = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j) ∧
          l.1.1 = l.1.2.2
      · rcases hcond with ⟨⟨hk, hq⟩, h1⟩
        exact absurd (Subtype.ext <| Prod.ext (hk.trans h1.symm).symm <| Prod.ext
          (funext fun j ↦ by
            by_cases hj : j = k
            · subst hj; rw [hk, show l.1.2.1 l.1.2.2 = l.1.2.1 l.1.1 from congrArg l.1.2.1 h1.symm,
                l.2.1]; simp
            · simp [hj, (hq j fun h' ↦ hj (h'.trans (h1.trans hk.symm))).symm])
          hk.symm) hl
      · by_cases h1 : k = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
        · have h2 : l.1.1 ≠ l.1.2.2 := fun h2 ↦ hcond ⟨h1, h2⟩; simp [h1, h2]
        · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htot : dVal (boxB d h box) (unitSphericalMode d h box) ua =
      (1 / Real.sqrt ((d : ℝ) * boxVol d h box)) * ((h / 2) ^ (d - 1) * unweightedDiv v a) := by
    rw [dVal_def, unitSphericalMode_def, smul_dotProduct, smul_eq_mul]; congr 1
    rw [show identityStressDof box ⬝ᵥ ((boxB d h box)ᵀ *ᵥ ua) =
        ua ⬝ᵥ (boxB d h box *ᵥ identityStressDof box) by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm],
      hB_id, dotProduct, Fintype.sum_prod_type]
    have hpt : ∀ (q : Subcell box) (k : Fin d),
        ua (q, k) * ((h / 2) ^ (d - 1) * (if q.1 k = 0 then 1 else -1)) =
          (h / 2) ^ (d - 1) * ((if q.1 k = 0 then 1 else -1) *
            v (vertexSubcellCell hn a q).1 k) := fun q k ↦ by
      simp only [ua, vertexDispRestrict_mulVec_apply, dispVec_apply]; ring
    simp_rw [hpt, ← Finset.mul_sum]; congr 1
    rw [unweightedDiv_def, ← Finset.sum_coe_sort (incidentCells a)]
    exact Fintype.sum_equiv (vertexSubcellCell hn a) _ _ fun q ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [sideSign_vertexSubcellCell]
  rw [htot, discreteDiv_def, divWeight_def, boxVol_vertexBox]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; rw [Real.sqrt_mul hd_pos.le]
  field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
    (Real.sqrt_pos.mpr (interactionRegionVol_pos hn hh a)).ne']

/-- **Lemma 4.2 (`\label{lem:localschur}`, `\eqref{eq:localschurdual}`)**: constrained local
Schur complement representation of the global reduced energy. -/
theorem globalReduced_quad_eq_sum_sSup {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (v : DispSpace d n) :
    dispVec v ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ dispVec v) =
      ∑ a : Vertex d n, sSup { r : ℝ | ∃ τ : StressDof (vertexBox hn a) → ℝ,
        τ ≠ 0 ∧ boxC d h (vertexBox hn a) *ᵥ τ = 0 ∧
        r = (τ ⬝ᵥ ((boxB d h (vertexBox hn a))ᵀ *ᵥ
              (vertexDispRestrict hn a *ᵥ dispVec v))) ^ 2 /
            (τ ⬝ᵥ (vertexMσ hn h μ lam a *ᵥ τ)) } := by
  dsimp [globalReducedMat]; rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [dotProduct_vertexReducedMat_mulVec]
  refine dotProduct_reducedMat_mulVec_eq_sSup (posDef_vertexMσ hn hd hh hμ hlam a)
    (boxB d h (vertexBox hn a)) (boxC_transpose_mulVec_injective hh _)
    ⟨unitSphericalMode d h (vertexBox hn a), fun h0 ↦ ?_, boxC_mulVec_unitSphericalMode d h _⟩ _
  have h1 := unitSphericalMode_boxML2_norm hd hh (vertexBox hn a)
  rw [h0, zero_dotProduct] at h1; norm_num at h1

/-- Local remainder dual supremum `r_{λ,a}(v, v)` (`\eqref{eq:localremainder}`) at vertex `a`. -/
noncomputable def vertexRemDualSup {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ)
    (a : Vertex d n) (v : DispSpace d n) : ℝ :=
  remDualSup (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a)) (boxC d h (vertexBox hn a))
    (boxML2 d h (vertexBox hn a)) (unitSphericalMode d h (vertexBox hn a))
    (vertexDispRestrict hn a *ᵥ dispVec v)
/-- Definitional expansion of `vertexRemDualSup`. -/
theorem vertexRemDualSup_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ)
    (a : Vertex d n) (v : DispSpace d n) :
    vertexRemDualSup hn h μ lam a v =
      remDualSup (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a)) (boxC d h (vertexBox hn a))
        (boxML2 d h (vertexBox hn a)) (unitSphericalMode d h (vertexBox hn a))
        (vertexDispRestrict hn a *ᵥ dispVec v) := rfl
/-- **Lemma 4.3 (`\label{lem:sphericalsplit}`, `\eqref{eq:localsphericalenergy}`,
`\eqref{eq:localremainder}`, `\eqref{eq:localremainderbound}`)**: uniform separation of the
local spherical mode with a dimension-dependent constant `C_loc ≥ 1` independent of `n`, `h`,
`μ`, and `lam`. -/
theorem vertex_spherical_splitting {d : ℕ} (hd : d ≠ 0) :
    ∃ C_loc : ℝ, 1 ≤ C_loc ∧
      ∀ {n : ℕ} (hn : 0 < n) {h μ lam : ℝ}, 0 < h → 0 < μ → 0 ≤ lam →
        ∀ (a : Vertex d n) (v : DispSpace d n),
          (vertexDispRestrict hn a *ᵥ dispVec v) ⬝ᵥ
              (reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a))
                (boxC d h (vertexBox hn a)) *ᵥ (vertexDispRestrict hn a *ᵥ dispVec v)) =
            ((d : ℝ) * lam + 2 * μ) *
              (dVal (boxB d h (vertexBox hn a)) (unitSphericalMode d h (vertexBox hn a))
                (vertexDispRestrict hn a *ᵥ dispVec v)) ^ 2 +
              vertexRemDualSup hn h μ lam a v ∧
          vertexRemDualSup hn h μ 0 a v ≤ vertexRemDualSup hn h μ lam a v ∧
          vertexRemDualSup hn h μ lam a v ≤ C_loc * vertexRemDualSup hn h μ 0 a v := by
  obtain ⟨C_loc, hCloc_ge, hCloc⟩ := box_deviatoric_coercivity hd
  refine ⟨C_loc, hCloc_ge, fun {n} hn {h μ lam} hh hμ hlam a v ↦ ?_⟩; let box := vertexBox hn a
  exact ⟨spherical_splitting_eq hd (boxML2_posDef hh box) (boxMDev_posSemidef hh.le box)
      (boxMSph_posSemidef hh.le box) (boxML2_eq_boxMDev_add_boxMSph hd h box) hμ hlam
      (boxB d h box) (boxC_transpose_mulVec_injective hh box)
      (boxC_mulVec_unitSphericalMode d h box) (unitSphericalMode_boxML2_norm hd hh box)
      (boxMDev_mulVec_unitSphericalMode hd h box) (boxMSph_mulVec_unitSphericalMode hd h box) _,
    remDualSup_uniform_equiv_of_coercivity hd (boxML2_posDef hh box)
      (boxMDev_posSemidef hh.le box) (boxMSph_posSemidef hh.le box)
      (boxML2_eq_boxMDev_add_boxMSph hd h box) hμ hlam (boxB d h box) (boxC d h box)
      (unitSphericalMode d h box) hCloc_ge (fun τ hτ ↦ hCloc box hh τ hτ.2) _⟩

/-- **Lemma 4.4 (`\label{lem:bh-continuity}`, `\eqref{eq:bh-continuity}`)**: mesh-independent
stress-displacement coupling continuity `|b_h(τ, v)| ≤ √2 ‖τ‖_{L^2} ‖v‖_{1,h}` (`C_b = √2`). -/
theorem globalB_continuity {d n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (τ : GlobalStressDof d n hn → ℝ) (v : DispSpace d n) :
    |dispVec v ⬝ᵥ (globalB hn h *ᵥ τ)| ≤
      Real.sqrt 2 * Real.sqrt (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) * Real.sqrt (jumpSqNorm h v) := by
  cases d with
  | zero =>
    rw [show dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) = 0 by
      rw [dotProduct_globalB_mulVec]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      have : IsEmpty (StressDof (vertexBox hn a)) := ⟨fun l ↦ Fin.elim0 l.1.1⟩; simp [dotProduct],
      abs_zero]; positivity
  | succ d' =>
    have hfac : Real.sqrt ((h / 2) ^ (d' + 1)) *
        Real.sqrt (2 * h⁻¹ * subfaceArea (d := d' + 1) h) = (h / 2) ^ d' := by
      rw [← Real.sqrt_mul (by positivity), subfaceArea_def,
        show (h / 2) ^ (d' + 1) * (2 * h⁻¹ * (h / 2) ^ (d' + 1 - 1)) = ((h / 2) ^ d') ^ 2 by
          simp only [Nat.add_sub_cancel, pow_succ', div_pow]; field_simp [hh.ne'],
        Real.sqrt_sq (by positivity)]
    let f : GlobalStressDof (d' + 1) n hn → ℝ := fun al ↦ Real.sqrt ((h / 2) ^ (d' + 1)) * τ al
    let g : GlobalStressDof (d' + 1) n hn → ℝ := fun al ↦
      Real.sqrt (2 * h⁻¹ * subfaceArea (d := d' + 1) h) *
        (-subfaceJump v (dofSubface hn al.1 al.2) al.2.1.2.2)
    have hpair : dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) = ∑ al, f al * g al := by
      rw [dotProduct_globalB_mulVec, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [boxB_transpose_mulVec_vertexDispRestrict]; simp only [Nat.add_sub_cancel, f, g]
        rw [show τ ⟨a, l⟩ * (-(h / 2) ^ d' * subfaceJump v (dofSubface hn a l) l.1.2.2) =
          (h / 2) ^ d' * τ ⟨a, l⟩ * (-subfaceJump v (dofSubface hn a l) l.1.2.2) by ring,
          ← hfac]; ring
    have hf_le : ∑ al, (f al) ^ 2 ≤ τ ⬝ᵥ (globalML2 hn h *ᵥ τ) := by
      rw [Fintype.sum_sigma, dotProduct_globalML2_mulVec]
      refine Finset.sum_le_sum fun a _ ↦ (le_of_eq ?_).trans
        (sum_sq_stressDof_le_boxML2 hh.le (vertexBox hn a) fun l ↦ τ ⟨a, l⟩)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [f, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (h / 2) ^ (d' + 1))]
    have hg_le : ∑ al, (g al) ^ 2 ≤ 2 * jumpSqNorm h v := by
      have hw : 0 ≤ 2 * h⁻¹ * subfaceArea (d := d' + 1) h := by rw [subfaceArea_def]; positivity
      let φ : GlobalStressDof (d' + 1) n hn → PrimarySubface (d' + 1) n × Fin (d' + 1) :=
        fun al ↦ (dofSubface hn al.1 al.2, al.2.1.2.2)
      let W : PrimarySubface (d' + 1) n × Fin (d' + 1) → ℝ :=
        fun p ↦ 2 * h⁻¹ * subfaceArea (d := d' + 1) h * (subfaceJump v p.1 p.2) ^ 2
      have h1 : ∑ al, (g al) ^ 2 = ∑ al ∈ Finset.univ, W (φ al) :=
        Finset.sum_congr rfl fun al _ ↦ by simp [g, W, φ, mul_pow, Real.sq_sqrt hw]
      rw [h1, ← Finset.sum_image (f := W) (fun _ _ _ _ h ↦ dofSubface_injective hn h)]
      refine (Finset.sum_le_univ_sum_of_nonneg fun p ↦ mul_nonneg hw (sq_nonneg _)).trans_eq ?_
      rw [jumpSqNorm_def, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [W]; rw [← Finset.mul_sum]; ring
    have hML2_nn : 0 ≤ τ ⬝ᵥ (globalML2 hn h *ᵥ τ) := by
      simpa only [star_trivial] using
        (posDef_globalML2 (d' + 1) n hn hh).posSemidef.dotProduct_mulVec_nonneg τ
    have hcs : (∑ al, f al * g al) ^ 2 ≤
        (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) * (2 * jumpSqNorm h v) :=
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans <|
        mul_le_mul hf_le hg_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hML2_nn
    rw [← Real.sqrt_sq_eq_abs, hpair]; refine (Real.sqrt_le_sqrt hcs).trans_eq ?_
    rw [show (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) * (2 * jumpSqNorm h v) =
        2 * (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) * jumpSqNorm h v by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two hML2_nn), Real.sqrt_mul zero_le_two]

/-- **Lemma 4.5 (`\label{lem:mixed-stability-criterion}`,
`\eqref{eq:reduced-shear-lower-criterion}`)**: global block criterion for mixed shear stability
instantiated with `c_γ = 2` and `C_b = √2`. -/
theorem global_mixed_stability_criterion {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ c_0 : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hc0_pos : 0 < c_0)
    (hc0 : ∀ v : DispSpace d n,
      c_0 * μ * jumpSqNorm h v ≤ dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v))
    (v : DispSpace d n) (η : GlobalRotDof d n → ℝ) :
    mixedInfSupConst c_0 2 (Real.sqrt 2) *
        Real.sqrt (jumpSqNorm h v + η ⬝ᵥ (globalMΓ hn h *ᵥ η)) ≤
      sSup { r : ℝ | ∃ τ : GlobalStressDof d n hn → ℝ, τ ≠ 0 ∧
        r = (dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) + η ⬝ᵥ (globalC hn h *ᵥ τ)) /
            Real.sqrt (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) } := by
  have hcγ : ∀ η' : GlobalRotDof d n → ℝ, 2 * μ * (η' ⬝ᵥ (globalMΓ hn h *ᵥ η')) ≤
      η' ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • globalML2 (d := d) hn h)
        (globalC (d := d) hn h) *ᵥ η') := fun η' ↦ by
    have hSγγ : Matrix.schurComplement1 ((1 / (2 * μ)) • globalML2 (d := d) hn h)
        (globalC (d := d) hn h) = (2 * μ) • globalMΓ (d := d) hn h := by
      let G := globalC (d := d) hn h *
        Matrix.blockDiagonal' (fun i ↦ (boxML2 d h (vertexBox hn i))⁻¹) * (globalC (d := d) hn h)ᵀ
      rw [Matrix.schurComplement1_def, inv_smul_matrix_of_posDef (posDef_globalML2 d n hn hh)
        (by positivity), one_div, inv_inv, Matrix.mul_smul, Matrix.smul_mul]
      dsimp [globalML2]; rw [sigmaBlock_inv_of_posDef (fun a ↦ boxML2_posDef hh (vertexBox hn a))]
      congr 1; change G = _; ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩
      rw [← mulVec_indicator_apply G (a₁, p₁) (a₂, p₂)]; dsimp only [G]
      rw [← mulVec_mulVec, ← mulVec_mulVec, globalC_mulVec_apply]
      have hinv : (fun l ↦ (Matrix.blockDiagonal' (fun a ↦ (boxML2 d h (vertexBox hn a))⁻¹) *ᵥ
            ((globalC hn h)ᵀ *ᵥ fun k ↦ if k = (a₂, p₂) then (1 : ℝ) else 0)) ⟨a₁, l⟩) =
          (boxML2 d h (vertexBox hn a₁))⁻¹ *ᵥ
            ((boxC d h (vertexBox hn a₁))ᵀ *ᵥ fun p ↦ if (a₁, p) = (a₂, p₂) then 1 else 0) := by
        let w := (globalC hn h)ᵀ *ᵥ fun k ↦ if k = (a₂, p₂) then (1 : ℝ) else 0
        have hw : (fun m ↦ w ⟨a₁, m⟩) =
            (boxC d h (vertexBox hn a₁))ᵀ *ᵥ fun p ↦ if (a₁, p) = (a₂, p₂) then 1 else 0 :=
          funext fun m ↦ globalC_transpose_mulVec_apply hn h _ ⟨a₁, m⟩
        rw [← hw]; funext l; dsimp only [w]
        simp only [mulVec, dotProduct, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hba]
        · intro hm; exact absurd (Finset.mem_univ a₁) hm
      rw [hinv, mulVec_mulVec, mulVec_mulVec, boxC_mul_inv_boxML2_mul_transpose hh _]
      by_cases ha : a₁ = a₂
      · subst ha; simpa [globalMΓ, Matrix.blockDiagonal'_apply] using
          mulVec_indicator_apply (boxMΓ d h _) p₁ p₂
      · simp [globalMΓ, Matrix.blockDiagonal'_apply, ha, mulVec, dotProduct]
    rw [hSγγ, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := mixed_inf_sup_of_reduced_lower (posDef_globalML2 d n hn hh) hμ (globalB hn h)
    (globalC_transpose_mulVec_injective d n hn hh) (posDef_globalMΓ d n hn hh)
    (jumpMatrix_posDef hd hn hh) (by norm_num : (0 : ℝ) < 2) (Real.sqrt_nonneg 2) hc0_pos hcγ
    (fun τ' x ↦ by simpa [dispVec_curry, dotProduct_jumpMatrix_mulVec_self] using
      globalB_continuity hn hh τ' (Function.curry x))
    (fun x ↦ by simpa [dispVec_curry, dotProduct_jumpMatrix_mulVec_self,
      globalReducedMat_eq_reducedMat hn hd.ne' hh hμ le_rfl,
      globalMσ_zero_lam hn hd.ne' h μ] using hc0 (Function.curry x)) (dispVec v) η
  rwa [dotProduct_jumpMatrix_mulVec_self, curry_dispVec] at h1
end SphericalAndStability

section GlobalEquivalence
private lemma isSymm_globalReducedMat {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    (globalReducedMat (d := d) hn h μ lam).IsSymm := by
  dsimp [globalReducedMat]; rw [Matrix.IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (isSymm_vertexReducedMat hn hd hh hμ hlam a).eq

/-- Unconditional positive definiteness of `globalReducedMat` for `0 < d`, `0 < n`, `0 < h`,
`0 < μ`, and `0 ≤ lam`. -/
theorem posDef_globalReducedMat {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    (globalReducedMat (d := d) hn h μ lam).PosDef := by
  have hsymm := isSymm_globalReducedMat hn hd.ne' hh hμ hlam
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  rw [star_trivial]
  have hnn : 0 ≤ x ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ x) := by
    dsimp [globalReducedMat]; rw [sum_mulVec, dotProduct_sum]; exact Finset.sum_nonneg fun a _ ↦ by
      simpa only [star_trivial] using
        (posSemidef_vertexReducedMat hn hd.ne' hh hμ hlam a).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn fun hzero ↦ hx ?_
  let v : DispSpace d n := Function.curry x
  have hv_all : ∀ a ∈ (Finset.univ : Finset (Vertex d n)),
      dispVec v ⬝ᵥ (vertexReducedMat hn h μ lam a *ᵥ dispVec v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by
      simpa only [star_trivial] using (posSemidef_vertexReducedMat hn hd.ne' hh hμ hlam a)
        |>.dotProduct_mulVec_nonneg _).mp (by
      simpa [globalReducedMat, sum_mulVec, dotProduct_sum, v] using hzero.symm)
  have hdiag_zero : ∀ (a : Vertex d n) (l : StressDof (vertexBox hn a)), l.1.2.2 = l.1.1 →
      ((boxB d h (vertexBox hn a))ᵀ *ᵥ (vertexDispRestrict hn a *ᵥ dispVec v)) l = 0 := by
    intro a l hdiag; let box := vertexBox hn a; let ua := vertexDispRestrict hn a *ᵥ dispVec v
    have hM_pd := posDef_vertexMσ hn hd.ne' hh hμ hlam a
    have hatt := dotProduct_reducedMat_mulVec_attained hM_pd (boxB d h box)
      (boxC_transpose_mulVec_injective hh box) ua
    dsimp only at hatt; rw [← dotProduct_vertexReducedMat_mulVec,
      hv_all a (Finset.mem_univ a)] at hatt
    set ηStar := -(Matrix.schurComplement1 (vertexMσ hn h μ lam a) (boxC d h box))⁻¹ *ᵥ
      ((boxC d h box * (vertexMσ hn h μ lam a)⁻¹ * (boxB d h box)ᵀ) *ᵥ ua)
    have hw0 : (boxB d h box)ᵀ *ᵥ ua + (boxC d h box)ᵀ *ᵥ ηStar = 0 := by
      by_contra hne
      have hp := hM_pd.inv.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
    let τ0 : StressDof box → ℝ := Pi.single l 1
    have hC0 : boxC d h box *ᵥ τ0 = 0 := by
      ext p; simp only [mulVec, dotProduct, boxC_def, Matrix.of_apply, τ0, Pi.single_apply,
        Pi.zero_apply]; rw [Finset.sum_eq_single l]
      · simp only [↓reduceIte, mul_one]; refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [frobInner_skewBasisMat, stressBasisMat_apply, stressBasisMat_apply, hdiag]
        have hne : p.1.1 ≠ p.1.2 := p.2.ne
        simp [show ¬(p.1.1 = l.1.1 ∧ p.1.2 = l.1.1 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j)
            from fun ⟨a, b, _⟩ ↦ hne (a.trans b.symm),
          show ¬(p.1.2 = l.1.1 ∧ p.1.1 = l.1.1 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j)
            from fun ⟨a, b, _⟩ ↦ hne (b.trans a.symm)]
      · intro m _ hml; simp [hml]
      · intro hm; exact absurd (Finset.mem_univ l) hm
    have hd := congrArg (τ0 ⬝ᵥ ·) hw0
    rw [dotProduct_add, dotProduct_zero,
      show τ0 ⬝ᵥ ((boxC d h box)ᵀ *ᵥ ηStar) = ηStar ⬝ᵥ (boxC d h box *ᵥ τ0) by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm],
      hC0, dotProduct_zero, add_zero] at hd
    simpa only [τ0, single_dotProduct, one_mul] using hd
  have hv_zero : ∀ (k : Fin d) (m : ℕ) (c : Cell d n), (c k).val = m → v c k = 0 := by
    intro k m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro c hc
      let a : Vertex d n := fun j ↦
        if j = k then ⟨m, by have := (c k).isLt; omega⟩
        else ⟨(c j).val, Nat.lt_succ_of_lt (c j).isLt⟩
      have h1_mem : ∀ j : Fin d, (1 : Fin 2) ∈ (vertexBox hn a j).toFinset := fun j ↦ by
        rw [mem_vertexBox_toFinset]; by_cases hj : j = k
        · subst hj; have := (c j).isLt; simp [a]; omega
        · simp [a, hj, (c j).isLt]
      let l : StressDof (vertexBox hn a) := ⟨(k, (fun j ↦ if j = k then 0 else 1), k),
        ⟨by simp, fun j hj ↦ by simp only [hj, ↓reduceIte]; exact h1_mem j⟩⟩
      have hd0 := hdiag_zero a l rfl; rw [boxB_transpose_mulVec_apply] at hd0
      have hcell1 : (vertexSubcellCell hn a (l.adjSubcell 1 (h1_mem k))).1 = c := by
        funext j; apply Fin.ext; rw [vertexSubcellCell_apply_val]; by_cases hj : j = k
        · subst hj; simp [StressDof.adjSubcell_def, l, a, hc]
        · simp [StressDof.adjSubcell_def, l, hj, a]
      simp only [l, h1_mem k, ↓reduceDIte, vertexDispRestrict_mulVec_apply, dispVec_apply,
        hcell1] at hd0
      have hleft : (if h0 : (0 : Fin 2) ∈ (vertexBox hn a k).toFinset then
          v (vertexSubcellCell hn a (l.adjSubcell 0 h0)).1 k else 0) = 0 := by
        by_cases h0 : (0 : Fin 2) ∈ (vertexBox hn a k).toFinset
        · simp only [h0, ↓reduceDIte]
          have hm_pos : 0 < m := by simpa [a] using (mem_vertexBox_toFinset hn a k 0).mp h0
          exact ih (m - 1) (Nat.sub_lt hm_pos one_pos) _ (by
            rw [vertexSubcellCell_apply_val]; simp [StressDof.adjSubcell_def, l, a])
        · simp [h0]
      rw [hleft, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hd0
      exact hd0.resolve_left (by positivity)
  funext p; exact hv_zero p.2 (p.1 p.2).val p.1 rfl

/-- **Assumption 4.1 (`\label{ass:discrete-stability}`, `\eqref{eq:discrete-infsup}`)**: discrete
shear inf-sup stability condition on the `n^d` Cartesian macro-mesh with mesh-independent constant
`β_d > 0`. -/
def IsDiscreteShearStable (d n : ℕ) (hn : 0 < n) (h β_d : ℝ) : Prop :=
  0 < β_d ∧ ∀ (v : DispSpace d n) (η : GlobalRotDof d n → ℝ),
    β_d * Real.sqrt (jumpSqNorm h v + η ⬝ᵥ (globalMΓ hn h *ᵥ η)) ≤
      sSup { r : ℝ | ∃ τ : GlobalStressDof d n hn → ℝ, τ ≠ 0 ∧
        r = (dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) + η ⬝ᵥ (globalC hn h *ᵥ τ)) /
            Real.sqrt (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) }
/-- Definitional expansion of `IsDiscreteShearStable`. -/
theorem IsDiscreteShearStable_def (d n : ℕ) (hn : 0 < n) (h β_d : ℝ) :
    IsDiscreteShearStable d n hn h β_d ↔
      0 < β_d ∧ ∀ (v : DispSpace d n) (η : GlobalRotDof d n → ℝ),
        β_d * Real.sqrt (jumpSqNorm h v + η ⬝ᵥ (globalMΓ hn h *ᵥ η)) ≤
          sSup { r : ℝ | ∃ τ : GlobalStressDof d n hn → ℝ, τ ≠ 0 ∧
            r = (dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) + η ⬝ᵥ (globalC hn h *ᵥ τ)) /
                Real.sqrt (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) } := Iff.rfl

private lemma reducedMat_scale {u σ γ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype γ] [DecidableEq γ] {M : Matrix σ σ ℝ} (hM : M.PosDef)
    (B : Matrix u σ ℝ) {C : Matrix γ σ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {cm cb cc : ℝ} (hcm : 0 < cm) (hcc : cc ≠ 0) :
    reducedMat (cm⁻¹ • M) (cb • B) (cc • C) = (cm * cb ^ 2) • reducedMat M B C := by
  have hMinv : (cm⁻¹ • M)⁻¹ = cm • M⁻¹ := by
    rw [inv_smul_matrix_of_posDef hM (inv_ne_zero hcm.ne'), inv_inv]
  have hSγγ : (Matrix.schurComplement1 (cm⁻¹ • M) (cc • C))⁻¹ =
      (cm * cc ^ 2)⁻¹ • (Matrix.schurComplement1 M C)⁻¹ := by
    rw [show Matrix.schurComplement1 (cm⁻¹ • M) (cc • C) =
        (cm * cc ^ 2) • Matrix.schurComplement1 M C by
      rw [Matrix.schurComplement1_def, Matrix.schurComplement1_def, hMinv]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring,
      inv_smul_matrix_of_posDef
        (hM.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC))
        (mul_ne_zero hcm.ne' (pow_ne_zero 2 hcc))]
  rw [reducedMat_def, reducedMat_def, hSγγ]
  simp only [Matrix.schurComplement1_def, hMinv, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_sub]
  congr 1 <;> congr 1 <;> [ring; field_simp [hcm.ne', hcc]]

private lemma globalReducedMat_zero_lam_scale (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) :
    globalReducedMat (d := d) (n := n) hn h μ 0 =
      (μ * (h⁻¹ * h ^ (d - 1))) • globalReducedMat (d := d) (n := n) hn 1 1 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨d', rfl⟩
  dsimp [globalReducedMat]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let box := vertexBox hn a
  have hM1 : vertexMσ hn 1 1 0 a = ((1 : ℝ) / 2) • boxML2 d'.succ 1 box := by
    rw [vertexMσ, complianceMat_zero_eq d'.succ
      (boxML2_eq_boxMDev_add_boxMSph hd.ne' 1 box) 1]; norm_num
  have hMh : vertexMσ hn h μ 0 a = (μ / h ^ d'.succ)⁻¹ • vertexMσ hn 1 1 0 a := by
    rw [hM1, vertexMσ, complianceMat_zero_eq d'.succ
      (boxML2_eq_boxMDev_add_boxMSph hd.ne' h box) μ, boxML2_h_scale, smul_smul, smul_smul]
    congr 1; field_simp [hh.ne', hμ.ne']
  dsimp [vertexReducedMat]; rw [hMh, boxB_h_scale, boxC_h_scale,
    reducedMat_scale (posDef_vertexMσ hn hd.ne' one_pos one_pos le_rfl a) _
      (boxC_transpose_mulVec_injective one_pos box) (by positivity) (by positivity),
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1; simp only [Nat.succ_sub_one, pow_succ']; field_simp [hh.ne']

/-- Unconditional grid inhabitation of `IsDiscreteShearStable` with `β > 0` independent of `h`. -/
theorem exists_discreteShearStable_grid {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ β : ℝ, 0 < β ∧ ∀ {h : ℝ}, 0 < h → IsDiscreteShearStable d n hn h β := by
  let S : Set (GlobalDispDof d n → ℝ) := Metric.sphere (0 : GlobalDispDof d n → ℝ) 1
  let p0 : GlobalDispDof d n := (fun _ ↦ ⟨0, hn⟩, ⟨0, hd⟩)
  let u0 : GlobalDispDof d n → ℝ := Pi.single p0 1
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ by simpa [u0] using congrFun h0 p0
  have hS_ne : S.Nonempty := ⟨‖u0‖⁻¹ • u0, by simp [S, norm_smul, inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hu0_ne)]⟩
  obtain ⟨x_min, hx_min, hmin⟩ := (isCompact_sphere _ 1).exists_isMinOn hS_ne
    ((continuous_id.dotProduct ((continuous_const (y := globalReducedMat hn 1 1 0)).matrix_mulVec
      continuous_id)) : Continuous fun x : GlobalDispDof d n → ℝ ↦
        x ⬝ᵥ (globalReducedMat hn 1 1 0 *ᵥ x)).continuousOn
  set m := x_min ⬝ᵥ (globalReducedMat hn 1 1 0 *ᵥ x_min)
  have hm_pos : 0 < m := by
    simpa only [star_trivial] using (posDef_globalReducedMat hd hn one_pos one_pos le_rfl
      |>.dotProduct_mulVec_pos fun h0 ↦ by simp [h0] at hx_min)
  have : Nonempty (GlobalDispDof d n) := ⟨p0⟩
  have hc_pos : 0 < (4 * d * Fintype.card (GlobalDispDof d n) : ℝ) :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) (Nat.cast_pos.mpr Fintype.card_pos)
  set c0 : ℝ := m / (4 * d * Fintype.card (GlobalDispDof d n))
  have hc0_pos : 0 < c0 := div_pos hm_pos hc_pos
  have hc0_one : ∀ v : DispSpace d n,
      c0 * jumpSqNorm 1 v ≤ dispVec v ⬝ᵥ (globalReducedMat hn 1 1 0 *ᵥ dispVec v) := fun v ↦ by
    by_cases hv : dispVec v = 0
    · have hv0 : v = 0 := dispVec_injective hv
      rw [hv, zero_dotProduct, hv0, jumpSqNorm_def]; simp [subfaceJump_def]
    · let u := ‖dispVec v‖⁻¹ • dispVec v
      have hu_mem : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hj_le : jumpSqNorm 1 (Function.curry u) ≤ 4 * d * Fintype.card (GlobalDispDof d n) := by
        refine (jumpSqNorm_le_inv_sq_dispL2SqNorm one_pos _).trans ?_
        simp only [dispL2SqNorm_def, inv_one, one_pow, mul_one, one_mul, Function.curry_apply]
        have hsum_le : ∑ c : Cell d n, ∑ j : Fin d, (u (c, j)) ^ 2 ≤
            (Fintype.card (GlobalDispDof d n) : ℝ) := by
          rw [← Fintype.sum_prod_type' fun c j ↦ (u (c, j)) ^ 2]
          refine (Finset.sum_le_sum (g := fun _ : GlobalDispDof d n ↦ (1 : ℝ)) fun p _ ↦ ?_)
            |>.trans_eq (by simp)
          exact (sq_abs (u p)).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
            ((norm_le_pi_norm u p).trans_eq (mem_sphere_zero_iff_norm.mp hu_mem)) 2).trans_eq
              (one_pow 2))
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have hrat : c0 * jumpSqNorm 1 (Function.curry u) ≤ u ⬝ᵥ (globalReducedMat hn 1 1 0 *ᵥ u) :=
        (mul_le_mul_of_nonneg_left hj_le hc0_pos.le).trans
          ((div_mul_cancel₀ m hc_pos.ne').trans_le (hmin hu_mem))
      rw [← dotProduct_jumpMatrix_mulVec_self] at hrat
      simp only [u, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_jumpMatrix_mulVec_self, curry_dispVec] at hrat
      have hi : 0 < ‖dispVec v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (by linarith :
        ‖dispVec v‖⁻¹ * (‖dispVec v‖⁻¹ * (c0 * jumpSqNorm 1 v)) ≤
        ‖dispVec v‖⁻¹ * (‖dispVec v‖⁻¹ * (dispVec v ⬝ᵥ
          (globalReducedMat hn 1 1 0 *ᵥ dispVec v)))) hi) hi
  have hβ_pos : 0 < mixedInfSupConst c0 2 (Real.sqrt 2) :=
    mixedInfSupConst_pos hc0_pos (by norm_num) (Real.sqrt 2)
  refine ⟨mixedInfSupConst c0 2 (Real.sqrt 2), hβ_pos, fun {h} hh ↦ ⟨hβ_pos, fun v η ↦ ?_⟩⟩
  refine global_mixed_stability_criterion hd hn hh one_pos hc0_pos (fun w ↦ ?_) v η
  have hj_scale : jumpSqNorm h w = (h⁻¹ * h ^ (d - 1)) * jumpSqNorm 1 w := by
    rw [jumpSqNorm_def, jumpSqNorm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [subfaceArea_def, subfaceArea_def,
      show (h / 2) ^ (d - 1) = h ^ (d - 1) * (1 / 2) ^ (d - 1) by rw [← mul_pow]; ring]; ring
  rw [globalReducedMat_zero_lam_scale d n hd hn hh one_pos, smul_mulVec, dotProduct_smul,
    smul_eq_mul, hj_scale, one_mul, mul_one, mul_left_comm c0]
  exact mul_le_mul_of_nonneg_left (hc0_one w) (by positivity)

private lemma globalReduced_energy_decomp {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (v : DispSpace d n) :
    dispVec v ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ dispVec v) =
      lam * (∑ a : Vertex d n, (discreteDiv h v a) ^ 2) +
        (2 * μ / (d : ℝ)) * (∑ a : Vertex d n, (discreteDiv h v a) ^ 2) +
        ∑ a : Vertex d n, vertexRemDualSup hn h μ lam a v := by
  obtain ⟨_, _, hsplit⟩ := vertex_spherical_splitting hd.ne'
  dsimp [globalReducedMat]; rw [sum_mulVec, dotProduct_sum]
  have hpt : ∀ a : Vertex d n, dispVec v ⬝ᵥ (vertexReducedMat hn h μ lam a *ᵥ dispVec v) =
      lam * (discreteDiv h v a) ^ 2 + (2 * μ / (d : ℝ)) * (discreteDiv h v a) ^ 2 +
        vertexRemDualSup hn h μ lam a v := fun a ↦ by
    rw [dotProduct_vertexReducedMat_mulVec, (hsplit hn hh hμ hlam a v).1,
      discreteDiv_eq_sqrt_mul_dVal hd hn hh v a, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp [Nat.cast_ne_zero.mpr hd.ne']
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Matrix representation of the volumetric bilinear form `q_h(v, w) = (D_h v) ⬝ᵥ (D_h w)`. -/
noncomputable def volumetricMat (d n : ℕ) (h : ℝ) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  Matrix.of fun p q ↦ ∑ a : Vertex d n,
    (if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0) *
      (if q.1 ∈ incidentCells a then divWeight h a * sideSign a q.1 q.2 else 0)
/-- Definitional expansion of `volumetricMat`. -/
theorem volumetricMat_def (d n : ℕ) (h : ℝ) :
    volumetricMat d n h = Matrix.of fun p q ↦ ∑ a : Vertex d n,
      (if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0) *
        (if q.1 ∈ incidentCells a then divWeight h a * sideSign a q.1 q.2 else 0) := rfl
/-- Quadratic form evaluation of `volumetricMat d n h` on `dispVec v`. -/
theorem dotProduct_volumetricMat_mulVec_dispVec {d n : ℕ} (h : ℝ) (v : DispSpace d n) :
    dispVec v ⬝ᵥ (volumetricMat d n h *ᵥ dispVec v) =
      ∑ a : Vertex d n, (discreteDiv h v a) ^ 2 := by
  let Dmat : Matrix (Vertex d n) (GlobalDispDof d n) ℝ :=
    Matrix.of fun a p ↦ if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0
  have hvol : volumetricMat d n h = Dmatᵀ * Dmat := by
    ext p q; simp [volumetricMat, Matrix.mul_apply, Dmat]
  have hDv : Dmat *ᵥ dispVec v = discreteDiv h v := by
    ext a; simp only [mulVec, dotProduct, Dmat, Matrix.of_apply, dispVec_apply, discreteDiv_def,
      unweightedDiv_def, Fintype.sum_prod_type, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hc]).symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
    simp [hc, mul_assoc]
  rw [hvol, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hDv,
    dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma isSymm_volumetricMat (d n : ℕ) (h : ℝ) : (volumetricMat d n h).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, volumetricMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Fixed shear stiffness matrix `s_h` corresponding to `μ⁻¹ A_{0,h}`. -/
noncomputable def shearMat (d n : ℕ) (hn : 0 < n) (h : ℝ) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  globalReducedMat hn h 1 0
/-- Definitional expansion of `shearMat`. -/
theorem shearMat_def (d n : ℕ) (hn : 0 < n) (h : ℝ) :
    shearMat d n hn h = globalReducedMat hn h 1 0 := rfl
private lemma globalReducedMat_zero_lam_eq_smul_shearMat {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) :
    globalReducedMat hn h μ 0 = μ • shearMat d n hn h := by
  rw [shearMat, globalReducedMat_zero_lam_scale d n hd hn hh hμ,
    globalReducedMat_zero_lam_scale d n hd hn hh one_pos, one_mul, smul_smul]

/-- Local remainder stiffness contribution `R_aᵀ r_{λ,a} R_a` at vertex `a`. -/
noncomputable def vertexRemMat {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  (vertexDispRestrict hn a)ᵀ *
    reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a))
      (augC (boxC d h (vertexBox hn a)) (boxML2 d h (vertexBox hn a))
        (unitSphericalMode d h (vertexBox hn a))) *
    vertexDispRestrict hn a
/-- Definitional expansion of `vertexRemMat`. -/
theorem vertexRemMat_def {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) (a : Vertex d n) :
    vertexRemMat hn h μ lam a =
      (vertexDispRestrict hn a)ᵀ *
        reducedMat (vertexMσ hn h μ lam a) (boxB d h (vertexBox hn a))
          (augC (boxC d h (vertexBox hn a)) (boxML2 d h (vertexBox hn a))
            (unitSphericalMode d h (vertexBox hn a))) *
        vertexDispRestrict hn a := rfl
/-- Quadratic form evaluation of `vertexRemMat` on `dispVec v` as `vertexRemDualSup`. -/
theorem dotProduct_vertexRemMat_mulVec {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : Vertex d n) (v : DispSpace d n) :
    dispVec v ⬝ᵥ (vertexRemMat hn h μ lam a *ᵥ dispVec v) =
      vertexRemDualSup hn h μ lam a v := by
  rw [vertexRemMat_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, vertexRemDualSup_def,
    remDualSup_eq_reducedMat_augC (posDef_vertexMσ hn hd.ne' hh hμ hlam a)
      (boxB d h (vertexBox hn a)) (boxC_transpose_mulVec_injective hh _)
      (boxML2 d h (vertexBox hn a)) (boxC_mulVec_unitSphericalMode d h _)
      (unitSphericalMode_boxML2_norm hd.ne' hh _)]
private lemma isSymm_vertexRemMat {d n : ℕ} (hn : 0 < n) (hd : d ≠ 0) {h μ lam : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (a : Vertex d n) :
    (vertexRemMat hn h μ lam a).IsSymm := by
  have hK := isSymm_reducedMat_augC (posDef_vertexMσ hn hd hh hμ hlam a)
    (boxB d h (vertexBox hn a)) (boxC_transpose_mulVec_injective hh _)
    (boxML2 d h (vertexBox hn a)) (boxC_mulVec_unitSphericalMode d h _)
    (unitSphericalMode_boxML2_norm hd hh _)
  dsimp [vertexRemMat]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK.eq, Matrix.mul_assoc]

/-- Parameter-dependent shear stiffness matrix (`\eqref{eq:slambdadefinition}`)
`s_{λ,h} = (2 / d) Q_h + μ⁻¹ ∑_a R_aᵀ r_{λ,a} R_a`. -/
noncomputable def shearParamMat (d n : ℕ) (hn : 0 < n) (h μ lam : ℝ) :
    Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ :=
  (2 / (d : ℝ)) • volumetricMat d n h + μ⁻¹ • ∑ a : Vertex d n, vertexRemMat hn h μ lam a
/-- Definitional expansion of `shearParamMat`. -/
theorem shearParamMat_def (d n : ℕ) (hn : 0 < n) (h μ lam : ℝ) :
    shearParamMat d n hn h μ lam =
      (2 / (d : ℝ)) • volumetricMat d n h + μ⁻¹ • ∑ a : Vertex d n, vertexRemMat hn h μ lam a :=
  rfl
/-- Quadratic form evaluation of `shearParamMat` on `dispVec v`. -/
theorem dotProduct_shearParamMat_mulVec {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (v : DispSpace d n) :
    dispVec v ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ dispVec v) =
      (2 / (d : ℝ)) * (∑ a : Vertex d n, (discreteDiv h v a) ^ 2) +
        μ⁻¹ * ∑ a : Vertex d n, vertexRemDualSup hn h μ lam a v := by
  rw [shearParamMat_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_volumetricMat_mulVec_dispVec, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_mulVec, dotProduct_sum]
  congr 2; exact Finset.sum_congr rfl fun a _ ↦ dotProduct_vertexRemMat_mulVec hd hn hh hμ hlam a v

private lemma matrix_eq_of_isSymm_of_quad_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hquad : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) :
    A = B := by
  classical
  have hbil : ∀ x y : ι → ℝ, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := fun x y ↦ by
    have hxy := hquad (x + y); have hx := hquad x; have hy := hquad y
    have hsymA : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := hA.dotProduct_mulVec_comm
    have hsymB : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := hB.dotProduct_mulVec_comm
    simp only [add_dotProduct, mulVec_add, dotProduct_add] at hxy
    linarith
  ext i j
  have h := hbil (fun k ↦ if k = i then 1 else 0) (fun k ↦ if k = j then 1 else 0)
  simpa only [mulVec_indicator_apply, indicator_dotProduct] using h

/-- Exact nearly singular operator decomposition (`\eqref{eq:exactnearlysingularform}`)
`(1 / μ) • A_{λ,h} = s_{λ,h} + (λ / μ) • Q_h` for `0 < d`, `0 < n`, `0 < h`, `0 < μ`, and
`0 ≤ lam`. -/
theorem exact_nearly_singular_form {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    (1 / μ) • globalReducedMat hn h μ lam =
      shearParamMat d n hn h μ lam + (lam / μ) • volumetricMat d n h := by
  have hL : ((1 / μ) • globalReducedMat (d := d) hn h μ lam).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (isSymm_globalReducedMat hn hd.ne' hh hμ hlam).eq]
  have hR : (shearParamMat d n hn h μ lam + (lam / μ) • volumetricMat d n h).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, shearParamMat_def, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_sum,
      (isSymm_volumetricMat d n h).eq,
      Finset.sum_congr rfl fun a _ ↦ (isSymm_vertexRemMat hn hd.ne' hh hμ hlam a).eq]
  refine matrix_eq_of_isSymm_of_quad_eq hL hR fun x ↦ ?_
  let v : DispSpace d n := Function.curry x
  have hvx : dispVec v = x := dispVec_curry x
  rw [← hvx, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
    smul_mulVec, dotProduct_smul, smul_eq_mul, globalReduced_energy_decomp hd hn hh hμ hlam v,
    dotProduct_shearParamMat_mulVec hd hn hh hμ hlam v,
    dotProduct_volumetricMat_mulVec_dispVec]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hμ.ne', hd0]
  ring

/-- Uniform spectral equivalence (`\eqref{eq:slambdaequivalence}`) `s_h ≤ s_{λ,h} ≤ C_star s_h`
with `C_star` independent of `n`, `h`, `μ`, and `lam`. -/
theorem shearParamMat_equiv {d : ℕ} (hd : 0 < d) :
    ∃ C_star : ℝ, 1 ≤ C_star ∧
      ∀ {n : ℕ} (hn : 0 < n) {h μ lam : ℝ}, 0 < h → 0 < μ → 0 ≤ lam →
        ∀ (x : GlobalDispDof d n → ℝ),
          x ⬝ᵥ (shearMat d n hn h *ᵥ x) ≤ x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x) ∧
          x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x) ≤ C_star * (x ⬝ᵥ (shearMat d n hn h *ᵥ x)) := by
  obtain ⟨C_loc, hCloc_ge, hsplit⟩ := vertex_spherical_splitting hd.ne'
  refine ⟨C_loc, hCloc_ge, fun {n} hn {h μ lam} hh hμ hlam x ↦ ?_⟩
  let v : DispSpace d n := Function.curry x; have hvx : dispVec v = x := dispVec_curry x
  let D := ∑ a : Vertex d n, (discreteDiv h v a) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_0 : x ⬝ᵥ (shearMat d n hn h *ᵥ x) =
      (2 / (d : ℝ)) * D + ∑ a : Vertex d n, vertexRemDualSup hn h 1 0 a v := by
    rw [← hvx, shearMat]; simpa only [zero_mul, zero_add, mul_one] using
      globalReduced_energy_decomp hd hn hh one_pos le_rfl v
  have hS_μ0 : ∑ a : Vertex d n, vertexRemDualSup hn h μ 0 a v =
      μ * ∑ a : Vertex d n, vertexRemDualSup hn h 1 0 a v := by
    have he := globalReduced_energy_decomp hd hn hh hμ le_rfl v
    rw [globalReducedMat_zero_lam_eq_smul_shearMat hd hn hh hμ, smul_mulVec, dotProduct_smul,
      smul_eq_mul, hvx, hS_0] at he
    change μ * ((2 / (d : ℝ)) * D + ∑ a, vertexRemDualSup hn h 1 0 a v) =
      0 * D + (2 * μ / (d : ℝ)) * D + ∑ a, vertexRemDualSup hn h μ 0 a v at he
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hd_mul : 2 * μ / (d : ℝ) * D = μ * (2 / (d : ℝ) * D) := by field_simp [hd0]
    linarith
  have hS_lam : x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x) =
      (2 / (d : ℝ)) * D + μ⁻¹ * ∑ a : Vertex d n, vertexRemDualSup hn h μ lam a v := by
    rw [← hvx]; exact dotProduct_shearParamMat_mulVec hd hn hh hμ hlam v
  have hlo := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hsplit hn hh hμ hlam a v).2.1
  have hhi := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hsplit hn hh hμ hlam a v).2.2)
    |>.trans_eq (Finset.mul_sum _ _ _).symm
  rw [hS_μ0] at hlo hhi
  have hlo' : ∑ a, vertexRemDualSup hn h 1 0 a v ≤ μ⁻¹ * ∑ a, vertexRemDualSup hn h μ lam a v := by
    rwa [← mul_le_mul_iff_of_pos_left hμ, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  have hhi' : μ⁻¹ * ∑ a, vertexRemDualSup hn h μ lam a v ≤
      C_loc * ∑ a, vertexRemDualSup hn h 1 0 a v := by
    rwa [← mul_le_mul_iff_of_pos_left hμ, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul,
      mul_left_comm]
  have hD_le : (2 / (d : ℝ)) * D ≤ C_loc * ((2 / (d : ℝ)) * D) :=
    le_mul_of_one_le_left (by positivity) hCloc_ge
  rw [hS_0, hS_lam]; exact ⟨by linarith, by linarith⟩

/-- Positive definiteness of `shearParamMat d n hn h μ lam` for `0 < d`, `0 < n`, `0 < h`, `0 < μ`,
and `0 ≤ lam`. -/
theorem posDef_shearParamMat {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    (shearParamMat d n hn h μ lam).PosDef := by
  have hsymm : (shearParamMat d n hn h μ lam).IsSymm := by
    rw [Matrix.IsSymm, shearParamMat_def, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_sum, (isSymm_volumetricMat d n h).eq,
      Finset.sum_congr rfl fun a _ ↦ (isSymm_vertexRemMat hn hd.ne' hh hμ hlam a).eq]
  obtain ⟨_, _, heq⟩ := shearParamMat_equiv hd
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  rw [star_trivial]
  have hpos := (posDef_globalReducedMat hd hn hh one_pos le_rfl).dotProduct_mulVec_pos hx
  simp only [star_trivial] at hpos; exact hpos.trans_le (heq hn hh hμ hlam x).1

/-- **Theorem 4.6 (`\label{thm:reduced-equivalence}`, `\eqref{eq:reduced-equivalence}`,
`\eqref{eq:shear-jump-equivalence}`)**: uniform reduced-operator energy equivalence
`a_{0,h} + λ ‖D_h v‖_2^2 ≃ a_{λ,h}` and shear-jump energy equivalence
`a_{0,h} ≃ μ ‖v‖_{1,h}^2`. -/
theorem reduced_operator_equivalence {d : ℕ} (hd : 0 < d) :
    ∃ C_star : ℝ, 1 ≤ C_star ∧
      ∀ {n : ℕ} (hn : 0 < n) {h μ lam β_d : ℝ}, 0 < h → 0 < μ → 0 ≤ lam →
        IsDiscreteShearStable d n hn h β_d →
        ∀ v : DispSpace d n,
          (dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v) +
              lam * ∑ a : Vertex d n, (discreteDiv h v a) ^ 2 ≤
            dispVec v ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ dispVec v) ∧
           dispVec v ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ dispVec v) ≤
            C_star * (dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v) +
              lam * ∑ a : Vertex d n, (discreteDiv h v a) ^ 2)) ∧
          (2 * β_d ^ 2 * μ * jumpSqNorm h v ≤
            dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v) ∧
           dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v) ≤
            4 * μ * jumpSqNorm h v) := by
  obtain ⟨C_star, hC_ge, hs_eq⟩ := shearParamMat_equiv hd
  refine ⟨C_star, hC_ge, fun {n} hn {h μ lam β_d} hh hμ hlam hstab v ↦ ?_⟩
  let D := ∑ a : Vertex d n, (discreteDiv h v a) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0_eq : dispVec v ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ dispVec v) =
      μ * (dispVec v ⬝ᵥ (shearMat d n hn h *ᵥ dispVec v)) := by
    rw [globalReducedMat_zero_lam_eq_smul_shearMat hd hn hh hμ, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hlam_eq : dispVec v ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ dispVec v) =
      μ * (dispVec v ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ dispVec v)) + lam * D := by
    have hex := congrArg (fun M ↦ μ * (dispVec v ⬝ᵥ (M *ᵥ dispVec v)))
      (exact_nearly_singular_form hd hn hh hμ hlam)
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      dotProduct_volumetricMat_mulVec_dispVec] at hex
    change _ = _ + lam * D; field_simp [hμ.ne'] at hex; linarith
  obtain ⟨hs_lo, hs_hi⟩ := hs_eq hn hh hμ hlam (dispVec v)
  refine ⟨⟨by change _ + lam * D ≤ _; rw [h0_eq, hlam_eq]; nlinarith, ?_⟩, ?_⟩
  · change _ ≤ C_star * (_ + lam * D); rw [h0_eq, hlam_eq]
    nlinarith [le_mul_of_one_le_left (mul_nonneg hlam hD_nn) hC_ge]
  · let a0 : Vertex d n := fun _ ↦ ⟨0, Nat.succ_pos n⟩
    let σ0 : GlobalStressDof d n hn → ℝ :=
      fun al ↦ if hEq : al.1 = a0 then unitSphericalMode d h (vertexBox hn a0) (hEq ▸ al.2) else 0
    have hσ0_ne : σ0 ≠ 0 := fun h0 ↦ by
      have h1 := unitSphericalMode_boxML2_norm hd.ne' hh (vertexBox hn a0)
      rw [show unitSphericalMode d h (vertexBox hn a0) = 0 from funext fun l ↦ by
        simpa [σ0] using congrFun h0 ⟨a0, l⟩, zero_dotProduct] at h1; norm_num at h1
    have hML2 := posDef_globalML2 d n hn hh; have h2μ_pos : 0 < 2 * μ := by linarith
    have hu := (globalML2 hn h).isUnit_iff_isUnit_det.mp hML2.isUnit
    have hriesz : ∀ (w τ : GlobalStressDof d n hn → ℝ),
        (w ⬝ᵥ τ) ^ 2 ≤ (w ⬝ᵥ ((globalML2 hn h)⁻¹ *ᵥ w)) * (τ ⬝ᵥ (globalML2 hn h *ᵥ τ)) := by
      intro w τ
      have hcs := hML2.star_dotProduct_mulVec_mul_le ((globalML2 hn h)⁻¹ *ᵥ w) τ
      simp only [star_trivial] at hcs
      have h1 : ((globalML2 hn h)⁻¹ *ᵥ w) ⬝ᵥ (globalML2 hn h *ᵥ τ) = w ⬝ᵥ τ := by
        rw [hML2.isHermitian.isSymm.dotProduct_mulVec_comm, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
      have h2 : ((globalML2 hn h)⁻¹ *ᵥ w) ⬝ᵥ (globalML2 hn h *ᵥ ((globalML2 hn h)⁻¹ *ᵥ w)) =
          w ⬝ᵥ ((globalML2 hn h)⁻¹ *ᵥ w) := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
      rwa [h1, h2, ← sq] at hcs
    have hpairing : ∀ (η : GlobalRotDof d n → ℝ) (τ : GlobalStressDof d n hn → ℝ),
        ((globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η) ⬝ᵥ τ =
        dispVec v ⬝ᵥ (globalB hn h *ᵥ τ) + η ⬝ᵥ (globalC hn h *ᵥ τ) := fun η τ ↦ by
      rw [add_dotProduct, dotProduct_comm ((globalB hn h)ᵀ *ᵥ _),
        dotProduct_comm ((globalC hn h)ᵀ *ᵥ _), dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm _ (dispVec v), dotProduct_comm _ η]
    have hinv_form : ∀ η : GlobalRotDof d n → ℝ,
        ((globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η) ⬝ᵥ
          (((1 / (2 * μ)) • globalML2 hn h)⁻¹ *ᵥ
            ((globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η)) =
        (2 * μ) * (((globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η) ⬝ᵥ
          ((globalML2 hn h)⁻¹ *ᵥ ((globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η))) := by
      intro η; rw [inv_smul_matrix_of_posDef hML2 (div_pos one_pos h2μ_pos).ne', one_div, inv_inv,
        smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [globalReducedMat_eq_reducedMat hn hd.ne' hh hμ le_rfl, globalMσ_zero_lam hn hd.ne' h μ]
    have hM0_pd := hML2.smul (div_pos one_pos h2μ_pos)
    have hC_inj := globalC_transpose_mulVec_injective d n hn hh
    refine ⟨?_, ?_⟩
    · rw [← dotProduct_reducedMat_mulVec_attained hM0_pd (globalB hn h) hC_inj (dispVec v)]
      set η := -(Matrix.schurComplement1 ((1 / (2 * μ)) • globalML2 hn h) (globalC hn h))⁻¹ *ᵥ
        ((globalC hn h * ((1 / (2 * μ)) • globalML2 hn h)⁻¹ * (globalB hn h)ᵀ) *ᵥ dispVec v)
      rw [hinv_form η]
      have hη_nn : 0 ≤ η ⬝ᵥ (globalMΓ hn h *ᵥ η) := by
        simpa only [star_trivial] using
          (posDef_globalMΓ d n hn hh).posSemidef.dotProduct_mulVec_nonneg η
      let w := (globalB hn h)ᵀ *ᵥ dispVec v + (globalC hn h)ᵀ *ᵥ η
      have hML2_inv_nn : 0 ≤ w ⬝ᵥ ((globalML2 hn h)⁻¹ *ᵥ w) := by
        simpa only [star_trivial] using hML2.inv.posSemidef.dotProduct_mulVec_nonneg w
      have hle1 := ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right hη_nn)) hstab.1.le).trans
        (hstab.2 v η)).trans (csSup_le ⟨_, σ0, hσ0_ne, rfl⟩ fun r ⟨τ, hτ, hr⟩ ↦ by
        subst hr
        have hpos : 0 < τ ⬝ᵥ (globalML2 hn h *ᵥ τ) := by
          simpa only [star_trivial] using hML2.dotProduct_mulVec_pos hτ
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos), ← hpairing η τ, ← Real.sqrt_mul hML2_inv_nn]
        exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
          (Real.sqrt_le_sqrt (hriesz w τ))))
      rw [show 2 * β_d ^ 2 * μ * jumpSqNorm h v =
          (2 * μ) * ((β_d * Real.sqrt (jumpSqNorm h v)) ^ 2) by
        rw [mul_pow, Real.sq_sqrt (jumpSqNorm_nonneg hh v)]; ring]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
        (mul_nonneg hstab.1.le (Real.sqrt_nonneg _)) hle1 2).trans_eq
        (Real.sq_sqrt hML2_inv_nn)) h2μ_pos.le
    · refine (dotProduct_reducedMat_mulVec_le hM0_pd (globalB hn h) hC_inj (dispVec v) 0).trans ?_
      rw [hinv_form 0, mulVec_zero, add_zero]
      have hvec_id : ∀ wb : GlobalStressDof d n hn → ℝ,
          wb ⬝ᵥ ((globalML2 hn h)⁻¹ *ᵥ wb) =
            ((globalML2 hn h)⁻¹ *ᵥ wb) ⬝ᵥ (globalML2 hn h *ᵥ ((globalML2 hn h)⁻¹ *ᵥ wb)) := by
        intro wb; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
      let wb := (globalB hn h)ᵀ *ᵥ dispVec v
      let τs := (globalML2 hn h)⁻¹ *ᵥ wb
      have hq : wb ⬝ᵥ τs = τs ⬝ᵥ (globalML2 hn h *ᵥ τs) := hvec_id wb
      have hp : wb ⬝ᵥ τs = dispVec v ⬝ᵥ (globalB hn h *ᵥ τs) := by
        simpa [wb] using hpairing 0 τs
      have hq_nn : 0 ≤ τs ⬝ᵥ (globalML2 hn h *ᵥ τs) := by
        simpa only [star_trivial] using hML2.posSemidef.dotProduct_mulVec_nonneg τs
      have hcont := (pow_le_pow_left₀ (abs_nonneg _) (globalB_continuity hn hh τs v) 2).trans_eq <|
        by rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hq_nn,
             Real.sq_sqrt (jumpSqNorm_nonneg hh v)]
      rw [sq_abs, ← hp, hq] at hcont
      have hle2 : τs ⬝ᵥ (globalML2 hn h *ᵥ τs) ≤ 2 * jumpSqNorm h v := by
        by_cases h0 : τs ⬝ᵥ (globalML2 hn h *ᵥ τs) = 0
        · rw [h0]; exact mul_nonneg zero_le_two (jumpSqNorm_nonneg hh v)
        · exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne hq_nn (Ne.symm h0))
      change (2 * μ) * (wb ⬝ᵥ τs) ≤ 4 * μ * jumpSqNorm h v
      rw [hq, show 4 * μ * jumpSqNorm h v = (2 * μ) * (2 * jumpSqNorm h v) by ring]
      exact mul_le_mul_of_nonneg_left hle2 h2μ_pos.le
end GlobalEquivalence
end Papers.arxiv_2609_38871

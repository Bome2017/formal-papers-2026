module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Jesse van Rhijn, Marc Uetz,
   Wick Wijnholds, "Physics-Informed Mixed Integer Programming Methods for Optimal Patch
   Antennas", arXiv:2610.28879v1, https://arxiv.org/abs/2610.28879v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2610_28879.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Foundational MISOCP Equivalence and Electromagnetic Energy Conservation

This module formalizes the foundational equivalence between the natural sub-mesh selection problem
and the mixed-integer second-order cone program, the real non-negativity of optimal objective
values, the 3D time-harmonic Maxwell--Poynting divergence identity, the perfect electric conductor
(PEC) tangential electric-field identity, the far-field radiation asymptotics, the Galerkin
Boundary Element Method energy conservation theorem, and the resulting convex full-rank and
low-rank spectral energy cuts from Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick Wijnholds,
*Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.BEMDiscretization.phiForward`,
  `BEMDiscretization.phiInverseMesh`, `BEMDiscretization.phiInverseCurrent`,
  `BEMDiscretization.thm_base_mip`, `BEMDiscretization.thm_base_mip_attained`: transformations
  between natural submesh solutions and integer-feasible MISOCP solutions, and optimal-value
  equivalence.
* `BEMDiscretization.IsBaseMIPOptimal.objective_im_eq_zero_and_re_nonneg`,
  `BEMDiscretization.IsBaseMIPOptimal.objective_im_eq_zero`,
  `BEMDiscretization.IsBaseMIPOptimal.objective_re_nonneg`: real non-negativity of `c_ℳᵀ I*`.
* `Papers.arxiv_2610_28879.curlComplex3D`, `divComplex3D`, `divReal3D`, `poyntingVec`,
  `divComplex3D_crossProduct_star`, `divReal3D_poyntingVec_eq`: 3D curl, divergence, and
  differential time-harmonic Poynting theorem for Maxwell's equations.
* `Papers.arxiv_2610_28879.tangentialPart`, `fact_no_tangential_electric_field`,
  `BEMDiscretization.galerkin_pec_surface_power_eq`: continuous and discrete Galerkin PEC surface
  electric-field power identities.
* `Papers.arxiv_2610_28879.vacuumImpedance`, `vacuumWaveSpeed`, `fact_far_field_vec`,
  `fact_far_field`: vacuum wave relations and far-field cross-product asymptotics as `R → ∞`.
* `Papers.arxiv_2610_28879.BEMDiscretization.hermitianPart_Z_eq_radiationMatrix`,
  `BEMDiscretization.lem_energy_conservation`, `BEMDiscretization.lem_energy_conservation_cut`,
  `BEMDiscretization.convex_energy_cut`: Hermitian polarization `(Z + Zᴴ) / 2 = R`, exact integer
  energy balance `Iᴴ R I = Re((V z)ᴴ I)`, and convex energy-conservation cut.
* `Papers.arxiv_2610_28879.BEMDiscretization.lowRankRadiation`,
  `BEMDiscretization.lowRankRadiation_posSemidef`,
  `BEMDiscretization.lowRankRadiation_quadForm_le`,
  `BEMDiscretization.lowRank_energy_cut_valid`, `BEMDiscretization.convex_lowRank_energy_cut`:
  low-rank spectral surrogate of `R`, positive semidefiniteness, quadratic-form lower bound, valid
  integer cut, and convexity.

## Source correspondence

* Section 2.4 (`\label{thm: base mip}`, `\label{cor: objective real}`, `main.tex:475–512`):
  `BEMDiscretization.thm_base_mip`, `BEMDiscretization.thm_base_mip_attained`,
  `BEMDiscretization.IsBaseMIPOptimal.objective_im_eq_zero_and_re_nonneg`.
* Section 3.1 (`\label{equation: poynting}`, `\label{fact: no tangential electric field}`,
  `\label{fact: far-field}`, `\label{eq: poynting far field}`, `\label{lem: energy conservation}`,
  `main.tex:529–696`): `divReal3D_poyntingVec_eq`, `fact_no_tangential_electric_field`,
  `BEMDiscretization.galerkin_pec_surface_power_eq`, `fact_far_field`,
  `BEMDiscretization.lem_energy_conservation`, `BEMDiscretization.lem_energy_conservation_cut`,
  `BEMDiscretization.convex_energy_cut`.
* Section 5.2 (`main.tex:1659–1664`, Table 1): `BEMDiscretization.lowRankRadiation`,
  `BEMDiscretization.lowRankRadiation_posSemidef`,
  `BEMDiscretization.lowRankRadiation_quadForm_le`,
  `BEMDiscretization.lowRank_energy_cut_valid`, `BEMDiscretization.convex_lowRank_energy_cut`.
-/

public section

namespace Papers.arxiv_2610_28879

open MeasureTheory Metric
open scoped Matrix ComplexOrder

/-! ### Section 2.4: Submesh Extension, Transformation `φ_z`, and MISOCP Equivalence -/

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]

private lemma unit_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {u v : ι → ℂ} (h : A *ᵥ u = A *ᵥ v) : u = v := by
  rcases hA with ⟨U, rfl⟩
  simpa [Matrix.mulVec_mulVec] using congrArg ((↑U⁻¹ : Matrix ι ι ℂ) *ᵥ ·) h

/-- Pairing an ambient vector `c` with a zero-extended submesh vector equals pairing the
restricted vector `restrictVec T' c` with `I`. -/
lemma dotProduct_extendZero (M : BEMDiscretization V B S) (T' : Finset (Finset V)) (c : B → ℂ)
    (I : M.ActiveBasis T' → ℂ) :
    c ⬝ᵥ M.extendZero T' I = M.restrictVec T' c ⬝ᵥ I := by
  simp only [dotProduct, restrictVec_apply]
  classical
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun f : B ↦ M.basisSupp f ⊆ T'))]
  · refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨f, hf⟩ _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩, rfl⟩)
      fun f hf ↦ by rw [M.extendZero_of_subset I (Finset.mem_filter.mp hf).2]
  · intro f _ hf
    rw [M.extendZero_of_not_subset I (fun h ↦ hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)),
      mul_zero]

lemma star_extendZero_eq (M : BEMDiscretization V B S) (T' : Finset (Finset V))
    (I : M.ActiveBasis T' → ℂ) :
    star (M.extendZero T' I) = M.extendZero T' (star I) := by
  ext f; by_cases hf : M.basisSupp f ⊆ T' <;> simp [hf]

lemma star_extendZero_dotProduct (M : BEMDiscretization V B S) (T' : Finset (Finset V))
    (I : M.ActiveBasis T' → ℂ) (c : B → ℂ) :
    star (M.extendZero T' I) ⬝ᵥ c = star I ⬝ᵥ M.restrictVec T' c := by
  rw [M.star_extendZero_eq, dotProduct_comm, M.dotProduct_extendZero, dotProduct_comm]

lemma mulVec_Z_extendZero_apply (M : BEMDiscretization V B S) (T' : Finset (Finset V))
    (I : M.ActiveBasis T' → ℂ) (f : M.ActiveBasis T') :
    (M.Z *ᵥ M.extendZero T' I) f.1 = (M.submatrixZ T' *ᵥ I) f := by
  change M.Z f.1 ⬝ᵥ M.extendZero T' I = _
  rw [M.dotProduct_extendZero]; simp [dotProduct, Matrix.mulVec]

lemma mulVec_radiation_extendZero_apply (M : BEMDiscretization V B S) (T' : Finset (Finset V))
    (I : M.ActiveBasis T' → ℂ) (f : M.ActiveBasis T') :
    (M.radiationMatrix *ᵥ M.extendZero T' I) f.1 = (M.submatrixRadiation T' *ᵥ I) f := by
  change M.radiationMatrix f.1 ⬝ᵥ M.extendZero T' I = _
  rw [M.dotProduct_extendZero]; simp [dotProduct, Matrix.mulVec]

lemma star_extendZero_radiation_quadForm (M : BEMDiscretization V B S) (T' : Finset (Finset V))
    (I : M.ActiveBasis T' → ℂ) :
    star (M.extendZero T' I) ⬝ᵥ (M.radiationMatrix *ᵥ M.extendZero T' I) =
      star I ⬝ᵥ (M.submatrixRadiation T' *ᵥ I) := by
  rw [M.star_extendZero_dotProduct]; congr 1; ext f; simp [M.mulVec_radiation_extendZero_apply]

/-- Triangle incidence vector `x ∈ {0, 1}^{T(ℳ)}` of a submesh `ℳ'`. -/
def submeshTriangleVec (M : BEMDiscretization V B S) (M' : TriangleMesh V) :
    M.mesh.triangles → ℝ :=
  fun t ↦ if (t : Finset V) ∈ M'.triangles then 1 else 0

lemma submeshTriangleVec_def (M : BEMDiscretization V B S) (M' : TriangleMesh V) :
    M.submeshTriangleVec M' =
      fun t : M.mesh.triangles ↦ if (t : Finset V) ∈ M'.triangles then (1 : ℝ) else 0 := by rfl

@[simp]
lemma submeshTriangleVec_apply (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (t : M.mesh.triangles) :
    M.submeshTriangleVec M' t = if (t : Finset V) ∈ M'.triangles then 1 else 0 := by rfl

lemma submeshTriangleVec_binary (M : BEMDiscretization V B S) (M' : TriangleMesh V) :
    IsBinaryVec (M.submeshTriangleVec M') := by
  rw [isBinaryVec_iff]; intro t; rw [submeshTriangleVec_apply]; split_ifs <;> simp

lemma selectedTriangles_submeshTriangleVec {M : BEMDiscretization V B S} {M' : TriangleMesh V}
    (hsub : TriangleMesh.IsSubmesh M' M.mesh) :
    M.selectedTriangles (M.submeshTriangleVec M') = M'.triangles := by
  rw [TriangleMesh.isSubmesh_iff] at hsub
  ext t; rw [M.mem_selectedTriangles_iff]
  refine ⟨fun ⟨_, hxt⟩ ↦ ?_, fun ht' ↦ ⟨hsub.2 ht', by simp [ht']⟩⟩
  rw [submeshTriangleVec_apply] at hxt; by_contra hnot; simp [hnot] at hxt

/-- Forward transformation `φ_z` mapping `(ℳ', I, z)` to `(x, y, Ĩ, z)`. -/
def phiForward (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    (M.mesh.triangles → ℝ) × (B → ℝ) × (B → ℂ) × ℂ :=
  let x := M.submeshTriangleVec M'
  (x, M.basisIndicator x, z • M.extendZero M'.triangles I, z)

lemma phiForward_def (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    M.phiForward M' I z =
      (M.submeshTriangleVec M', M.basisIndicator (M.submeshTriangleVec M'),
        z • M.extendZero M'.triangles I, z) := by rfl

@[simp] lemma phiForward_fst (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    (M.phiForward M' I z).1 = M.submeshTriangleVec M' := by rfl

@[simp] lemma phiForward_snd_fst (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    (M.phiForward M' I z).2.1 = M.basisIndicator (M.submeshTriangleVec M') := by rfl

@[simp] lemma phiForward_snd_snd_fst (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    (M.phiForward M' I z).2.2.1 = z • M.extendZero M'.triangles I := by rfl

@[simp] lemma phiForward_snd_snd_snd (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) :
    (M.phiForward M' I z).2.2.2 = z := by rfl

/-- Objective pairing identity for `φ_z`: `cᵀ Ĩ = z · (c_{ℳ'}ᵀ I)`. -/
lemma phiForward_dotProduct (M : BEMDiscretization V B S) (M' : TriangleMesh V)
    (I : M.ActiveBasis M'.triangles → ℂ) (z : ℂ) (c : B → ℂ) :
    c ⬝ᵥ (M.phiForward M' I z).2.2.1 = z * (M.restrictVec M'.triangles c ⬝ᵥ I) := by
  rw [phiForward_snd_snd_fst, dotProduct_smul, smul_eq_mul, M.dotProduct_extendZero]

/-- `φ_z` maps any feasible submesh solution `(ℳ', I)` and `‖z‖ ≤ 1` to an integer-feasible
solution of the foundational MISOCP. -/
theorem phiForward_baseMIPFeasible (M : BEMDiscretization V B S) {M' : TriangleMesh V}
    {I : M.ActiveBasis M'.triangles → ℂ} {z : ℂ}
    (hfeas : M.NaturalFeasible M' I) (hz : ‖z‖ ≤ 1) :
    M.BaseMIPFeasible (M.phiForward M' I z).1 (M.phiForward M' I z).2.1
      (M.phiForward M' I z).2.2.1 (M.phiForward M' I z).2.2.2 := by
  rcases M.naturalFeasible_iff.mp hfeas with ⟨hsub, hZI⟩
  have hxbin := M.submeshTriangleVec_binary M'
  have hsel := M.selectedTriangles_submeshTriangleVec hsub
  refine ⟨hxbin, fun _ ↦ rfl, ?_, ?_, hz⟩
  · intro f hy1
    rw [phiForward_snd_fst, M.basisIndicator_eq_one_iff_subset hxbin f, hsel] at hy1
    rw [phiForward_snd_snd_fst, phiForward_snd_snd_snd, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, M.mulVec_Z_extendZero_apply M'.triangles I ⟨f, hy1⟩]
    have hrow := congrFun hZI ⟨f, hy1⟩
    rw [subvecV_apply] at hrow; rw [hrow, mul_comm]
  · intro f hy0
    rw [phiForward_snd_fst, M.basisIndicator_eq_zero_iff_not_subset hxbin f, hsel] at hy0
    rw [phiForward_snd_snd_fst, Pi.smul_apply, smul_eq_mul, M.extendZero_of_not_subset I hy0,
      mul_zero]

/-- Submesh `(𝒱(ℳ), {t ∈ T(ℳ) : x_t = 1})` recovered from a triangle vector `x` via `φ_z⁻¹`. -/
noncomputable def phiInverseMesh (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ) :
    TriangleMesh V :=
  M.mesh.submeshOfTriangles (M.selectedTriangles x) (M.selectedTriangles_subset x)

lemma phiInverseMesh_def (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ) :
    M.phiInverseMesh x =
      M.mesh.submeshOfTriangles (M.selectedTriangles x) (M.selectedTriangles_subset x) := by rfl

@[simp] lemma phiInverseMesh_triangles (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ) :
    (M.phiInverseMesh x).triangles = M.selectedTriangles x := by
  rw [phiInverseMesh_def, TriangleMesh.submeshOfTriangles_triangles]

@[simp] lemma phiInverseMesh_verts (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ) :
    (M.phiInverseMesh x).verts = M.mesh.verts := by
  rw [phiInverseMesh_def, TriangleMesh.submeshOfTriangles_verts]

/-- Unscaled submesh current `I_f = Ĩ_f / z` recovered on `phiInverseMesh x`. -/
noncomputable def phiInverseCurrent (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ)
    (I_tilde : B → ℂ) (z : ℂ) : M.ActiveBasis (M.phiInverseMesh x).triangles → ℂ :=
  fun f ↦ I_tilde f.1 / z

lemma phiInverseCurrent_def (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ)
    (I_tilde : B → ℂ) (z : ℂ) :
    M.phiInverseCurrent x I_tilde z = fun f ↦ I_tilde f.1 / z := by rfl

@[simp] lemma phiInverseCurrent_apply (M : BEMDiscretization V B S) (x : M.mesh.triangles → ℝ)
    (I_tilde : B → ℂ) (z : ℂ) (f : M.ActiveBasis (M.phiInverseMesh x).triangles) :
    M.phiInverseCurrent x I_tilde z f = I_tilde f.1 / z := by rfl

/-- Every integer-feasible current `Ĩ` vanishes outside the active basis of
`selectedTriangles x`. -/
lemma BaseMIPFeasible.eq_extendZero {M : BEMDiscretization V B S} {x : M.mesh.triangles → ℝ}
    {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ} (hfeas : M.BaseMIPFeasible x y I_tilde z) :
    I_tilde = M.extendZero (M.selectedTriangles x) (fun f ↦ I_tilde f.1) := by
  ext f
  by_cases hf : M.basisSupp f ⊆ M.selectedTriangles x
  · rw [M.extendZero_of_subset _ hf]
  · rw [M.extendZero_of_not_subset _ hf]
    exact hfeas.inactive_zero f
      (hfeas.y_eq_prod f ▸ (M.basisIndicator_eq_zero_iff_not_subset hfeas.x_binary f).mpr hf)

private lemma BaseMIPFeasible.eq_extendZero_of_eq {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde z) {T' : Finset (Finset V)}
    (hT' : T' = M.selectedTriangles x) :
    I_tilde = M.extendZero T' (fun f ↦ I_tilde f.1) := hT' ▸ hfeas.eq_extendZero

/-- Active principal BEM system satisfied by any integer-feasible point of the MISOCP. -/
lemma BaseMIPFeasible.submatrixZ_mulVec {M : BEMDiscretization V B S} {x : M.mesh.triangles → ℝ}
    {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ} (hfeas : M.BaseMIPFeasible x y I_tilde z) :
    M.submatrixZ (M.selectedTriangles x) *ᵥ (fun f ↦ I_tilde f.1) =
      z • M.subvecV (M.selectedTriangles x) := by
  ext f
  have hy1 : y f.1 = 1 :=
    hfeas.y_eq_prod f.1 ▸ (M.basisIndicator_eq_one_iff_subset hfeas.x_binary f.1).mpr f.2
  have hact := hfeas.active_eq f.1 hy1
  conv_lhs at hact => rw [hfeas.eq_extendZero]
  rw [M.mulVec_Z_extendZero_apply (M.selectedTriangles x) (fun g ↦ I_tilde g.1) f] at hact
  simp [hact, mul_comm]

private lemma BaseMIPFeasible.submatrixZ_mulVec_of_eq {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde z) {T' : Finset (Finset V)}
    (hT' : T' = M.selectedTriangles x) :
    M.submatrixZ T' *ᵥ (fun f ↦ I_tilde f.1) = z • M.subvecV T' := hT' ▸ hfeas.submatrixZ_mulVec

/-- Any integer-feasible point of the foundational MISOCP with `z = 0` satisfies `Ĩ = 0`. -/
theorem BaseMIPFeasible.eq_zero_of_z_eq_zero {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde 0) : I_tilde = 0 := by
  have hsub0 : (fun f : M.ActiveBasis (M.selectedTriangles x) ↦ I_tilde f.1) = 0 := by
    refine unit_mulVec_injective (M.submatrixZ_isUnit (M.selectedTriangles_subset x)) ?_
    rw [hfeas.submatrixZ_mulVec, zero_smul, Matrix.mulVec_zero]
  rw [hfeas.eq_extendZero, hsub0]
  ext f; by_cases hf : M.basisSupp f ⊆ M.selectedTriangles x <;> simp [hf]

/-- For `z ≠ 0`, `φ_z⁻¹` maps any integer-feasible MISOCP solution to a feasible submesh
solution. -/
theorem BaseMIPFeasible.phiInverse_naturalFeasible {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde z) (hz : z ≠ 0) :
    M.NaturalFeasible (M.phiInverseMesh x) (M.phiInverseCurrent x I_tilde z) := by
  rw [M.naturalFeasible_iff]
  refine ⟨by rw [phiInverseMesh_def]; exact TriangleMesh.submeshOfTriangles_isSubmesh _ _ _, ?_⟩
  have hdiv : M.phiInverseCurrent x I_tilde z =
      z⁻¹ • (fun f : M.ActiveBasis (M.phiInverseMesh x).triangles ↦ I_tilde f.1) := by
    ext f; simp [div_eq_inv_mul]
  rw [hdiv, Matrix.mulVec_smul, hfeas.submatrixZ_mulVec_of_eq (M.phiInverseMesh_triangles x),
    smul_smul, inv_mul_cancel₀ hz, one_smul]

/-- For `z ≠ 0`, `Ĩ` is recovered from `phiInverseCurrent x I_tilde z` by zero-extension and
scaling by `z`. -/
theorem BaseMIPFeasible.eq_smul_extendZero_phiInverse {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde z) (hz : z ≠ 0) :
    I_tilde =
      z • M.extendZero (M.phiInverseMesh x).triangles (M.phiInverseCurrent x I_tilde z) := by
  conv_lhs => rw [hfeas.eq_extendZero_of_eq (M.phiInverseMesh_triangles x)]
  ext f
  by_cases hf : M.basisSupp f ⊆ (M.phiInverseMesh x).triangles
  · rw [Pi.smul_apply, smul_eq_mul, M.extendZero_of_subset _ hf, M.extendZero_of_subset _ hf,
      phiInverseCurrent_apply, mul_div_cancel₀ _ hz]
  · rw [Pi.smul_apply, smul_eq_mul, M.extendZero_of_not_subset _ hf,
      M.extendZero_of_not_subset _ hf, mul_zero]

private noncomputable def phaseAlignFactor (w : ℂ) : ℂ :=
  if w = 0 then 1 else star w / (‖w‖ : ℂ)

private lemma norm_phaseAlignFactor (w : ℂ) : ‖phaseAlignFactor w‖ = 1 := by
  change ‖if w = 0 then 1 else star w / (‖w‖ : ℂ)‖ = 1
  split_ifs with hw
  · simp
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      div_self (norm_ne_zero_iff.mpr hw)]

private lemma phaseAlignFactor_mul (w : ℂ) : phaseAlignFactor w * w = (‖w‖ : ℂ) := by
  change (if w = 0 then 1 else star w / (‖w‖ : ℂ)) * w = (‖w‖ : ℂ)
  split_ifs with hw
  · simp [hw]
  · have hnorm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hnorm]; ring

private noncomputable def uniqueSubmeshSol (M : BEMDiscretization V B S)
    (T' : Finset (Finset V)) (hT' : T' ⊆ M.mesh.triangles) : M.ActiveBasis T' → ℂ :=
  (↑(M.submatrixZ_isUnit hT').unit⁻¹ :
    Matrix (M.ActiveBasis T') (M.ActiveBasis T') ℂ) *ᵥ M.subvecV T'

private lemma submatrixZ_mulVec_uniqueSubmeshSol (M : BEMDiscretization V B S)
    (T' : Finset (Finset V)) (hT' : T' ⊆ M.mesh.triangles) :
    M.submatrixZ T' *ᵥ M.uniqueSubmeshSol T' hT' = M.subvecV T' := by
  dsimp [uniqueSubmeshSol]
  set U := (M.submatrixZ_isUnit hT').unit
  have hU : (↑U : Matrix (M.ActiveBasis T') (M.ActiveBasis T') ℂ) = M.submatrixZ T' :=
    IsUnit.unit_spec _
  rw [← hU, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private lemma norm_restrictVec_uniqueSubmeshSol_congr (M : BEMDiscretization V B S) (c : B → ℂ)
    {T₁ T₂ : Finset (Finset V)} (h₁ : T₁ ⊆ M.mesh.triangles) (h₂ : T₂ ⊆ M.mesh.triangles)
    (heq : T₁ = T₂) :
    ‖M.restrictVec T₁ c ⬝ᵥ M.uniqueSubmeshSol T₁ h₁‖ =
      ‖M.restrictVec T₂ c ⬝ᵥ M.uniqueSubmeshSol T₂ h₂‖ := by subst heq; rfl

private lemma naturalObjSet_eq_coe_finset (M : BEMDiscretization V B S) (c : B → ℂ) :
    M.naturalObjSet c =
      ↑(M.mesh.triangles.powerset.attach.image fun T' ↦
        ‖M.restrictVec T'.1 c ⬝ᵥ M.uniqueSubmeshSol T'.1 (Finset.mem_powerset.mp T'.2)‖) := by
  ext v
  simp only [M.mem_naturalObjSet_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨M', I, hfeas, rfl⟩
    rw [M.naturalFeasible_iff, TriangleMesh.isSubmesh_iff] at hfeas
    rcases hfeas with ⟨⟨_, hsub⟩, hZI⟩
    have hIeq : I = M.uniqueSubmeshSol M'.triangles hsub :=
      unit_mulVec_injective (M.submatrixZ_isUnit hsub)
        (hZI.trans (M.submatrixZ_mulVec_uniqueSubmeshSol M'.triangles hsub).symm)
    exact ⟨M'.triangles, Finset.mem_powerset.mpr hsub, by rw [hIeq]⟩
  · rintro ⟨T', hT', hveq⟩
    have hsub : T' ⊆ M.mesh.triangles := Finset.mem_powerset.mp hT'
    let M' := M.mesh.submeshOfTriangles T' hsub
    have htri : M'.triangles = T' := TriangleMesh.submeshOfTriangles_triangles M.mesh T' hsub
    have hsub' : M'.triangles ⊆ M.mesh.triangles := htri ▸ hsub
    exact ⟨M', M.uniqueSubmeshSol M'.triangles hsub',
      M.naturalFeasible_iff.mpr ⟨TriangleMesh.submeshOfTriangles_isSubmesh M.mesh T' hsub,
        M.submatrixZ_mulVec_uniqueSubmeshSol M'.triangles hsub'⟩,
      hveq ▸ M.norm_restrictVec_uniqueSubmeshSol_congr c hsub hsub' htri.symm⟩

/-- Nonemptiness of the natural sub-mesh objective set. -/
theorem naturalObjSet_nonempty (M : BEMDiscretization V B S) (c : B → ℂ) :
    (M.naturalObjSet c).Nonempty := by
  rw [M.naturalObjSet_eq_coe_finset c]
  exact Finset.coe_nonempty.mpr
    (Finset.Nonempty.image M.mesh.triangles.powerset_nonempty.attach _)

/-- Upper boundedness of the natural sub-mesh objective set. -/
theorem naturalObjSet_bddAbove (M : BEMDiscretization V B S) (c : B → ℂ) :
    BddAbove (M.naturalObjSet c) := by
  rw [M.naturalObjSet_eq_coe_finset c]; exact Finset.bddAbove _

/-- Attainment of the maximum in the natural sub-mesh selection problem. -/
theorem exists_naturalOptimal (M : BEMDiscretization V B S) (c : B → ℂ) :
    ∃ (M' : TriangleMesh V) (I : M.ActiveBasis M'.triangles → ℂ),
      M.NaturalFeasible M' I ∧
        ∀ (M'' : TriangleMesh V) (I'' : M.ActiveBasis M''.triangles → ℂ),
          M.NaturalFeasible M'' I'' →
            ‖M.restrictVec M''.triangles c ⬝ᵥ I''‖ ≤ ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ := by
  let S₀ := M.mesh.triangles.powerset.attach.image fun T' ↦
    ‖M.restrictVec T'.1 c ⬝ᵥ M.uniqueSubmeshSol T'.1 (Finset.mem_powerset.mp T'.2)‖
  have hSne : S₀.Nonempty := Finset.Nonempty.image M.mesh.triangles.powerset_nonempty.attach _
  have hmem : S₀.max' hSne ∈ (S₀ : Set ℝ) := Finset.max'_mem S₀ hSne
  rw [← M.naturalObjSet_eq_coe_finset c, M.mem_naturalObjSet_iff] at hmem
  rcases hmem with ⟨M', I, hfeas, hmax_eq⟩
  refine ⟨M', I, hfeas, fun M'' I'' hfeas'' ↦ ?_⟩
  rw [← hmax_eq]
  have hv : ‖M.restrictVec M''.triangles c ⬝ᵥ I''‖ ∈ (S₀ : Set ℝ) := by
    rw [← M.naturalObjSet_eq_coe_finset c, M.mem_naturalObjSet_iff]
    exact ⟨M'', I'', hfeas'', rfl⟩
  exact Finset.le_max' S₀ _ (Finset.mem_coe.mp hv)

/-- Nonemptiness of the foundational MISOCP objective set. -/
theorem baseMIPObjSet_nonempty (M : BEMDiscretization V B S) (c : B → ℂ) :
    (M.baseMIPObjSet c).Nonempty := by
  refine ⟨0, M.mem_baseMIPObjSet_iff.mpr ⟨0, M.basisIndicator 0, 0, 0, ?_, by simp⟩⟩
  exact ⟨by rw [isBinaryVec_iff]; intro; exact Or.inl rfl, fun _ ↦ rfl,
    fun f _ ↦ by simp, fun _ _ ↦ rfl, by simp⟩

private lemma BaseMIPFeasible.re_dotProduct_le_of_naturalOptimal {M : BEMDiscretization V B S}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde c : B → ℂ} {z : ℂ}
    (hfeas : M.BaseMIPFeasible x y I_tilde z)
    {M' : TriangleMesh V} {I : M.ActiveBasis M'.triangles → ℂ}
    (hopt : ∀ (M'' : TriangleMesh V) (I'' : M.ActiveBasis M''.triangles → ℂ),
      M.NaturalFeasible M'' I'' →
        ‖M.restrictVec M''.triangles c ⬝ᵥ I''‖ ≤ ‖M.restrictVec M'.triangles c ⬝ᵥ I‖) :
    (c ⬝ᵥ I_tilde).re ≤ ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [hfeas.eq_zero_of_z_eq_zero]; simp
  · have hdot : c ⬝ᵥ I_tilde =
        z * (M.restrictVec (M.phiInverseMesh x).triangles c ⬝ᵥ
          M.phiInverseCurrent x I_tilde z) := by
      conv_lhs => rw [hfeas.eq_smul_extendZero_phiInverse hz]
      rw [dotProduct_smul, smul_eq_mul, M.dotProduct_extendZero]
    calc
      (c ⬝ᵥ I_tilde).re ≤ ‖c ⬝ᵥ I_tilde‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖M.restrictVec (M.phiInverseMesh x).triangles c ⬝ᵥ
            M.phiInverseCurrent x I_tilde z‖ := by rw [hdot, norm_mul]
      _ ≤ 1 * ‖M.restrictVec (M.phiInverseMesh x).triangles c ⬝ᵥ
            M.phiInverseCurrent x I_tilde z‖ :=
          mul_le_mul_of_nonneg_right hfeas.norm_z_le_one (norm_nonneg _)
      _ ≤ ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ := by
          rw [one_mul]; exact hopt _ _ (hfeas.phiInverse_naturalFeasible hz)

/-- Upper boundedness of the foundational MISOCP objective set. -/
theorem baseMIPObjSet_bddAbove (M : BEMDiscretization V B S) (c : B → ℂ) :
    BddAbove (M.baseMIPObjSet c) := by
  rcases M.exists_naturalOptimal c with ⟨M', I, _, hopt⟩
  refine ⟨‖M.restrictVec M'.triangles c ⬝ᵥ I‖, fun v hv ↦ ?_⟩
  rcases M.mem_baseMIPObjSet_iff.mp hv with ⟨x, y, I_tilde, z, hfeas, rfl⟩
  exact hfeas.re_dotProduct_le_of_naturalOptimal hopt

/-- Attainment of the maximum in the foundational MISOCP. -/
theorem exists_isBaseMIPOptimal (M : BEMDiscretization V B S) (c : B → ℂ) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      M.IsBaseMIPOptimal c x y I z := by
  rcases M.exists_naturalOptimal c with ⟨M', I, hfeas, hopt⟩
  let z := phaseAlignFactor (M.restrictVec M'.triangles c ⬝ᵥ I)
  let p := M.phiForward M' I z
  refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, M.isBaseMIPOptimal_iff.mpr ?_⟩
  refine ⟨M.phiForward_baseMIPFeasible hfeas (norm_phaseAlignFactor _).le,
    fun _ _ _ _ hfeas' ↦ ?_⟩
  rw [M.phiForward_dotProduct, phaseAlignFactor_mul, Complex.ofReal_re]
  exact hfeas'.re_dotProduct_le_of_naturalOptimal hopt

/-- Equivalence of optimal objective values between the natural sub-mesh selection problem and
the foundational MISOCP. -/
theorem thm_base_mip (M : BEMDiscretization V B S) (c : B → ℂ) :
    sSup (M.naturalObjSet c) = sSup (M.baseMIPObjSet c) := by
  apply le_antisymm
  · refine csSup_le (M.naturalObjSet_nonempty c) fun v hv ↦ ?_
    rcases M.mem_naturalObjSet_iff.mp hv with ⟨M', I, hfeas, rfl⟩
    let z := phaseAlignFactor (M.restrictVec M'.triangles c ⬝ᵥ I)
    refine le_csSup (M.baseMIPObjSet_bddAbove c) (M.mem_baseMIPObjSet_iff.mpr ?_)
    refine ⟨(M.phiForward M' I z).1, (M.phiForward M' I z).2.1,
      (M.phiForward M' I z).2.2.1, (M.phiForward M' I z).2.2.2,
      M.phiForward_baseMIPFeasible hfeas (norm_phaseAlignFactor _).le, ?_⟩
    rw [M.phiForward_dotProduct, phaseAlignFactor_mul, Complex.ofReal_re]
  · refine csSup_le (M.baseMIPObjSet_nonempty c) fun v hv ↦ ?_
    rcases M.mem_baseMIPObjSet_iff.mp hv with ⟨x, y, I_tilde, z, hfeas, rfl⟩
    rcases M.exists_naturalOptimal c with ⟨M', I, hfeas_nat, hopt⟩
    exact (hfeas.re_dotProduct_le_of_naturalOptimal hopt).trans
      (le_csSup (M.naturalObjSet_bddAbove c)
        (M.mem_naturalObjSet_iff.mpr ⟨M', I, hfeas_nat, rfl⟩))

/-- Attained-maximum equality between any optimal sub-mesh solution of the natural problem and
any optimal integer solution of the foundational MISOCP. -/
theorem thm_base_mip_attained (M : BEMDiscretization V B S)
    {c : B → ℂ} {M' : TriangleMesh V} {I : M.ActiveBasis M'.triangles → ℂ}
    (hNatFeas : M.NaturalFeasible M' I)
    (hNatOpt : ∀ (M'' : TriangleMesh V) (I'' : M.ActiveBasis M''.triangles → ℂ),
      M.NaturalFeasible M'' I'' →
        ‖M.restrictVec M''.triangles c ⬝ᵥ I''‖ ≤ ‖M.restrictVec M'.triangles c ⬝ᵥ I‖)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I_tilde : B → ℂ} {z : ℂ}
    (hMIPOpt : M.IsBaseMIPOptimal c x y I_tilde z) :
    ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ = (c ⬝ᵥ I_tilde).re ∧
      (c ⬝ᵥ I_tilde).re = sSup (M.naturalObjSet c) := by
  have hNatSup : sSup (M.naturalObjSet c) = ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ :=
    le_antisymm
      (csSup_le (M.naturalObjSet_nonempty c) fun v hv ↦ by
        rcases M.mem_naturalObjSet_iff.mp hv with ⟨M'', I'', hf'', rfl⟩
        exact hNatOpt M'' I'' hf'')
      (le_csSup (M.naturalObjSet_bddAbove c) (M.mem_naturalObjSet_iff.mpr ⟨M', I, hNatFeas, rfl⟩))
  rw [M.isBaseMIPOptimal_iff] at hMIPOpt
  have hMIPSup : sSup (M.baseMIPObjSet c) = (c ⬝ᵥ I_tilde).re :=
    le_antisymm
      (csSup_le (M.baseMIPObjSet_nonempty c) fun v hv ↦ by
        rcases M.mem_baseMIPObjSet_iff.mp hv with ⟨x', y', I', z', hf', rfl⟩
        exact hMIPOpt.2 x' y' I' z' hf')
      (le_csSup (M.baseMIPObjSet_bddAbove c)
        (M.mem_baseMIPObjSet_iff.mpr ⟨x, y, I_tilde, z, hMIPOpt.1, rfl⟩))
  have heq := M.thm_base_mip c
  exact ⟨by linarith, by linarith⟩

/-- Scaling invariance of integer feasibility on the unit disk. -/
lemma BaseMIPFeasible.smul {M : BEMDiscretization V B S} {x : M.mesh.triangles → ℝ} {y : B → ℝ}
    {I : B → ℂ} {z u : ℂ} (hfeas : M.BaseMIPFeasible x y I z) (hu : ‖u‖ ≤ 1) :
    M.BaseMIPFeasible x y (u • I) (u * z) :=
  ⟨hfeas.x_binary, hfeas.y_eq_prod,
    fun f hy1 ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hfeas.active_eq f hy1]; ring,
    fun f hy0 ↦ by rw [Pi.smul_apply, smul_eq_mul, hfeas.inactive_zero f hy0, mul_zero],
    by simpa [norm_mul] using mul_le_mul hu hfeas.norm_z_le_one (norm_nonneg _) zero_le_one⟩

/-- In any optimal solution `(x*, y*, I*, z*)` of the foundational MISOCP, `c_ℳᵀ I*` has zero
imaginary part and non-negative real part. -/
theorem IsBaseMIPOptimal.objective_im_eq_zero_and_re_nonneg {M : BEMDiscretization V B S}
    {c : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hopt : M.IsBaseMIPOptimal c x y I z) :
    (c ⬝ᵥ I).im = 0 ∧ 0 ≤ (c ⬝ᵥ I).re := by
  rcases M.isBaseMIPOptimal_iff.mp hopt with ⟨hfeas, hmax⟩
  let u := phaseAlignFactor (c ⬝ᵥ I)
  have hrot := hmax x y (u • I) (u * z) (hfeas.smul (norm_phaseAlignFactor _).le)
  rw [dotProduct_smul, smul_eq_mul, phaseAlignFactor_mul, Complex.ofReal_re] at hrot
  have hre_nonneg : 0 ≤ (c ⬝ᵥ I).re := (norm_nonneg _).trans hrot
  have hsq : (c ⬝ᵥ I).re ^ 2 + (c ⬝ᵥ I).im ^ 2 = ‖c ⬝ᵥ I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  exact ⟨by nlinarith [norm_nonneg (c ⬝ᵥ I), sq_nonneg (c ⬝ᵥ I).im], hre_nonneg⟩

/-- Imaginary part of `c_ℳᵀ I*` vanishes at any optimal solution of the foundational MISOCP. -/
theorem IsBaseMIPOptimal.objective_im_eq_zero {M : BEMDiscretization V B S} {c : B → ℂ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hopt : M.IsBaseMIPOptimal c x y I z) : (c ⬝ᵥ I).im = 0 :=
  hopt.objective_im_eq_zero_and_re_nonneg.1

/-- Real part of `c_ℳᵀ I*` is non-negative at any optimal solution of the foundational MISOCP. -/
theorem IsBaseMIPOptimal.objective_re_nonneg {M : BEMDiscretization V B S} {c : B → ℂ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hopt : M.IsBaseMIPOptimal c x y I z) : 0 ≤ (c ⬝ᵥ I).re :=
  hopt.objective_im_eq_zero_and_re_nonneg.2

end BEMDiscretization

/-! ### Section 3.1: Time-Harmonic Poynting Identity, Surface PEC, and Far-Field Asymptotics -/

/-- Three-dimensional curl `∇ × F` of a complex vector field `F : ℝ³ → ℂ³` evaluated at `x`. -/
noncomputable def curlComplex3D (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1),
    fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
      fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1),
    fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1)]

lemma curlComplex3D_def (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curlComplex3D F x =
      ![fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1),
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
          fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1),
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1)] := by rfl

@[simp] lemma curlComplex3D_zero (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curlComplex3D F x 0 =
      fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1) := by rfl

@[simp] lemma curlComplex3D_one (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curlComplex3D F x 1 =
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
        fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1) := by rfl

@[simp] lemma curlComplex3D_two (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curlComplex3D F x 2 =
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- Three-dimensional divergence `∇ · F` of a complex vector field `F : ℝ³ → ℂ³` at `x`. -/
noncomputable def divComplex3D (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

lemma divComplex3D_def (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    divComplex3D F x =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by rfl

/-- Three-dimensional divergence `∇ · P` of a real vector field `P : ℝ³ → ℝ³` at `x`. -/
noncomputable def divReal3D (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ (P y).ofLp i) x (EuclideanSpace.single i 1)

lemma divReal3D_def (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    divReal3D P x =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ (P y).ofLp i) x (EuclideanSpace.single i 1) := by rfl

/-- Real time-harmonic Poynting vector `(1 / μ₀) Re(E(x) × conj(B(x)))` in `ℝ³`. -/
noncomputable def poyntingVec (μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun α : Fin 3 ↦ (1 / μ₀) * (crossProduct (E x) (star (B x)) α).re

lemma poyntingVec_def (μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    poyntingVec μ₀ E B x =
      WithLp.toLp 2 fun α : Fin 3 ↦ (1 / μ₀) * (crossProduct (E x) (star (B x)) α).re := by rfl

@[simp] lemma poyntingVec_ofLp (μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    (poyntingVec μ₀ E B x).ofLp α = (1 / μ₀) * (crossProduct (E x) (star (B x)) α).re := by rfl

private lemma differentiableAt_star_comp {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ star (g y)) x :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hg.hasFDerivAt).differentiableAt

private lemma fderiv_star_comp_apply {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x v : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ star (g y)) x v = star (fderiv ℝ g x v) :=
  congrArg (fun L ↦ L v) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hg.hasFDerivAt).fderiv

private lemma fderiv_mul_sub_mul_star_apply {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x w : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    fderiv ℝ (fun y ↦ u₁ y * star (v₂ y) - u₂ y * star (v₁ y)) x w =
      (fderiv ℝ u₁ x w * star (v₂ x) + u₁ x * star (fderiv ℝ v₂ x w)) -
        (fderiv ℝ u₂ x w * star (v₁ x) + u₂ x * star (fderiv ℝ v₁ x w)) := by
  have hsv₂ := differentiableAt_star_comp hv₂
  have hsv₁ := differentiableAt_star_comp hv₁
  change fderiv ℝ ((u₁ * fun y ↦ star (v₂ y)) - (u₂ * fun y ↦ star (v₁ y))) x w = _
  rw [fderiv_sub (hu₁.mul hsv₂) (hu₂.mul hsv₁), sub_apply,
    fderiv_mul hu₁ hsv₂, fderiv_mul hu₂ hsv₁]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_star_comp_apply hv₁, fderiv_star_comp_apply hv₂]
  ring

/-- Complex vector-calculus identity `∇ · (E × conj(B)) = (∇ × E) · conj(B) - E · conj(∇ × B)` for
differentiable 3D complex vector fields. -/
theorem divComplex3D_crossProduct_star {E B : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)}
    {x : EuclideanSpace ℝ (Fin 3)} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    divComplex3D (fun y ↦ crossProduct (E y) (star (B y))) x =
      (∑ α : Fin 3, curlComplex3D E x α * star (B x α)) -
        ∑ α : Fin 3, E x α * star (curlComplex3D B x α) := by
  have hEi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ E y i) x := differentiableAt_pi.mp hE
  have hBi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ B y i) x := differentiableAt_pi.mp hB
  rw [divComplex3D_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Pi.star_apply, curlComplex3D_zero, curlComplex3D_one,
    curlComplex3D_two, star_sub]
  rw [fderiv_mul_sub_mul_star_apply (hEi 1) (hEi 2) (hBi 1) (hBi 2),
    fderiv_mul_sub_mul_star_apply (hEi 2) (hEi 0) (hBi 2) (hBi 0),
    fderiv_mul_sub_mul_star_apply (hEi 0) (hEi 1) (hBi 0) (hBi 1)]
  ring

/-- Differential time-harmonic Poynting theorem: if `E` and `B` are differentiable at `x` and
satisfy time-harmonic Maxwell's equations `∇ × E = -i ω B` and `∇ × B = μ₀ J + i ω μ₀ ε₀ E` with
`μ₀ ≠ 0`, then `∇ · ((1 / μ₀) Re(E × conj(B))) = -∑_α Re(J_α conj(E_α))`. -/
theorem divReal3D_poyntingVec_eq {E B J : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)}
    {x : EuclideanSpace ℝ (Fin 3)} {ω μ₀ ε₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (hFaraday : curlComplex3D E x = (-Complex.I * (ω : ℂ)) • B x)
    (hAmpere : curlComplex3D B x =
      (μ₀ : ℂ) • J x + (Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (ε₀ : ℂ)) • E x) :
    divReal3D (poyntingVec μ₀ E B) x = -∑ α : Fin 3, (J x α * star (E x α)).re := by
  have hEi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ E y i) x := differentiableAt_pi.mp hE
  have hBi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ B y i) x := differentiableAt_pi.mp hB
  have hcross_diff : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ crossProduct (E y) (star (B y)) i) x := by
    intro i; fin_cases i <;> simp only [cross_apply, Pi.star_apply]
    · exact ((hEi 1).mul (differentiableAt_star_comp (hBi 2))).sub
        ((hEi 2).mul (differentiableAt_star_comp (hBi 1)))
    · exact ((hEi 2).mul (differentiableAt_star_comp (hBi 0))).sub
        ((hEi 0).mul (differentiableAt_star_comp (hBi 2)))
    · exact ((hEi 0).mul (differentiableAt_star_comp (hBi 1))).sub
        ((hEi 1).mul (differentiableAt_star_comp (hBi 0)))
  have hdiv_re : divReal3D (poyntingVec μ₀ E B) x =
      (1 / μ₀) * (divComplex3D (fun y ↦ crossProduct (E y) (star (B y))) x).re := by
    rw [divReal3D_def, divComplex3D_def, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L : ℂ →L[ℝ] ℝ := (1 / μ₀) • Complex.reCLM
    have hL := (L.hasFDerivAt.comp x (hcross_diff i).hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ fun y ↦ crossProduct (E y) (star (B y)) i) x
      (EuclideanSpace.single i 1) = _
    rw [hL]; rfl
  rw [hdiv_re, divComplex3D_crossProduct_star hE hB, hFaraday, hAmpere, Complex.sub_re,
    Complex.re_sum, Complex.re_sum]
  have hmag : ∑ α : Fin 3, (((-Complex.I * (ω : ℂ)) • B x) α * star (B x α)).re = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by simp [Pi.smul_apply, smul_eq_mul, Complex.mul_re]; ring
  have helec : ∀ α : Fin 3,
      (E x α *
        star (((μ₀ : ℂ) • J x + (Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (ε₀ : ℂ)) • E x) α)).re =
      μ₀ * (J x α * star (E x α)).re := fun α ↦ by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re]; ring
  simp_rw [hmag, helec, ← Finset.mul_sum, zero_sub]
  field_simp [hμ₀]

/-- Tangential projection `E_∥ = E - (n · E) n` of `E ∈ ℂ³` orthogonal to `n ∈ ℝ³`. -/
def tangentialPart (n : EuclideanSpace ℝ (Fin 3)) (E : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun α ↦ E α - realVecDotComplex n E * (n.ofLp α : ℂ)

lemma tangentialPart_def (n : EuclideanSpace ℝ (Fin 3)) (E : Fin 3 → ℂ) :
    tangentialPart n E = fun α ↦ E α - realVecDotComplex n E * (n.ofLp α : ℂ) := by rfl

@[simp] lemma tangentialPart_apply (n : EuclideanSpace ℝ (Fin 3)) (E : Fin 3 → ℂ) (α : Fin 3) :
    tangentialPart n E α = E α - realVecDotComplex n E * (n.ofLp α : ℂ) := by rfl

/-- For a unit normal `n` (`‖n‖ = 1`), `tangentialPart n E` has zero normal component. -/
lemma realVecDotComplex_tangentialPart_eq_zero {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (E : Fin 3 → ℂ) : realVecDotComplex n (tangentialPart n E) = 0 := by
  have hnsq : ∑ α : Fin 3, (n.ofLp α) ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1
    simpa [pow_two] using h1
  have hnsqC : ∑ α : Fin 3, (n.ofLp α : ℂ) * (n.ofLp α : ℂ) = 1 := by
    simpa [pow_two] using congrArg (Complex.ofReal : ℝ → ℂ) hnsq
  simp only [realVecDotComplex_apply, tangentialPart_apply, mul_sub, Finset.sum_sub_distrib]
  have hpull :
      ∑ x : Fin 3, (n.ofLp x : ℂ) * ((∑ α : Fin 3, (n.ofLp α : ℂ) * E α) * (n.ofLp x : ℂ)) =
        (∑ α : Fin 3, (n.ofLp α : ℂ) * E α) * ∑ x : Fin 3, (n.ofLp x : ℂ) * (n.ofLp x : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull, hnsqC, mul_one, sub_self]

private lemma sum_mul_star_tangentialPart_of_tangential {n : EuclideanSpace ℝ (Fin 3)}
    {J E : Fin 3 → ℂ} (hJ : realVecDotComplex n J = 0) :
    ∑ α : Fin 3, J α * star (tangentialPart n E α) = ∑ α : Fin 3, J α * star (E α) := by
  simp only [tangentialPart_apply, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
    mul_sub, Finset.sum_sub_distrib]
  have hzero :
      ∑ x : Fin 3, J x * ((n.ofLp x : ℂ) * (starRingEnd ℂ) (realVecDotComplex n E)) = 0 := by
    calc
      ∑ x : Fin 3, J x * ((n.ofLp x : ℂ) * (starRingEnd ℂ) (realVecDotComplex n E))
        = (starRingEnd ℂ) (realVecDotComplex n E) * ∑ α : Fin 3, (n.ofLp α : ℂ) * J α := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      _ = 0 := by rw [← realVecDotComplex_apply, hJ, mul_zero]
  rw [hzero, sub_zero]

/-- Perfect electric conductor (PEC) tangential electric-field identity: if `J` is tangential
(`n(x) · J(x) = 0`) and `(E_out)_∥ + (E_inc)_∥ = 0` on `(S, μ_S)`, then the negative scattered
surface work equals the incident surface power pointwise and in integral. -/
theorem fact_no_tangential_electric_field {S : Type*} [MeasurableSpace S] (μ_S : Measure S)
    (n : S → EuclideanSpace ℝ (Fin 3)) (J E_out E_inc : S → Fin 3 → ℂ)
    (hJ : ∀ x : S, realVecDotComplex (n x) (J x) = 0)
    (hPEC : ∀ x : S, tangentialPart (n x) (E_out x) + tangentialPart (n x) (E_inc x) = 0) :
    (∀ x : S,
      (∑ α : Fin 3, J x α * star (E_out x α)).re = -(∑ α : Fin 3, J x α * star (E_inc x α)).re) ∧
      -∫ x : S, (∑ α : Fin 3, J x α * star (E_out x α)).re ∂μ_S =
        ∫ x : S, (∑ α : Fin 3, J x α * star (E_inc x α)).re ∂μ_S := by
  have hpt : ∀ x : S,
      (∑ α : Fin 3, J x α * star (E_out x α)).re =
        -(∑ α : Fin 3, J x α * star (E_inc x α)).re := by
    intro x
    rw [← sum_mul_star_tangentialPart_of_tangential (hJ x), eq_neg_of_add_eq_zero_left (hPEC x)]
    simp only [Pi.neg_apply, star_neg, mul_neg, Finset.sum_neg_distrib, Complex.neg_re]
    rw [sum_mul_star_tangentialPart_of_tangential (hJ x)]
  exact ⟨hpt, by rw [funext hpt, integral_neg, neg_neg]⟩

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]

/-- Discrete Galerkin PEC surface-power identity: for any `(ℳ', I_sub)` satisfying
`Z_{ℳ'} I_sub = V_{ℳ'}` with `I_ext = extendZero ℳ'.triangles I_sub`, negative scattered surface
work equals incident surface power and `Re(V_{ℳ'}ᴴ I_sub)`. -/
theorem galerkin_pec_surface_power_eq (M : BEMDiscretization V B S) {M' : TriangleMesh V}
    {I_sub : M.ActiveBasis M'.triangles → ℂ} (hfeas : M.NaturalFeasible M' I_sub) :
    let I_ext := M.extendZero M'.triangles I_sub
    (-∫ x : S,
        (∑ α : Fin 3, M.surfaceCurrent I_ext x α * star (M.totalScatteredField I_ext x α)).re
        ∂M.surfaceMeasure =
      ∫ x : S,
        (∑ α : Fin 3, M.surfaceCurrent I_ext x α * star (M.incidentField x α)).re
        ∂M.surfaceMeasure) ∧
      ∫ x : S,
          (∑ α : Fin 3, M.surfaceCurrent I_ext x α * star (M.incidentField x α)).re
          ∂M.surfaceMeasure =
        (star (M.subvecV M'.triangles) ⬝ᵥ I_sub).re := by
  intro I_ext
  rw [M.naturalFeasible_iff] at hfeas
  have hresV :
      M.restrictVec M'.triangles (star M.excitation) = star (M.subvecV M'.triangles) := by
    ext f; simp
  have hinc :
      ∫ x : S,
          (∑ α : Fin 3, M.surfaceCurrent I_ext x α * star (M.incidentField x α)).re
          ∂M.surfaceMeasure =
        (star (M.subvecV M'.triangles) ⬝ᵥ I_sub).re := by
    rw [M.integral_incidentPower_eq_re_excitation I_ext, M.dotProduct_extendZero, hresV]
  refine ⟨?_, hinc⟩
  rw [M.neg_integral_scatteredWork_eq_re_quadForm_Z I_ext, hinc]
  have hresZ :
      M.restrictVec M'.triangles (M.Z *ᵥ I_ext) = M.submatrixZ M'.triangles *ᵥ I_sub := by
    ext f; rw [restrictVec_apply]; exact M.mulVec_Z_extendZero_apply M'.triangles I_sub f
  rw [M.star_extendZero_dotProduct, hresZ, hfeas.2]
  have hconj : star (star I_sub ⬝ᵥ M.subvecV M'.triangles) =
      star (M.subvecV M'.triangles) ⬝ᵥ I_sub := by
    simp [dotProduct, star_sum, star_mul, mul_comm]
  rw [← Complex.conj_re, ← Complex.star_def, hconj]

end BEMDiscretization

/-- Vacuum wave impedance `η₀ = √(μ₀ / ε₀)`. -/
noncomputable def vacuumImpedance (μ₀ ε₀ : ℝ) : ℝ := Real.sqrt (μ₀ / ε₀)

lemma vacuumImpedance_def (μ₀ ε₀ : ℝ) : vacuumImpedance μ₀ ε₀ = Real.sqrt (μ₀ / ε₀) := by rfl

/-- Vacuum speed of light `c₀ = 1 / √(μ₀ ε₀)`. -/
noncomputable def vacuumWaveSpeed (μ₀ ε₀ : ℝ) : ℝ := 1 / Real.sqrt (μ₀ * ε₀)

lemma vacuumWaveSpeed_def (μ₀ ε₀ : ℝ) : vacuumWaveSpeed μ₀ ε₀ = 1 / Real.sqrt (μ₀ * ε₀) := by rfl

/-- Exact relation `c₀ = 1 / (ε₀ η₀)` for `ε₀ > 0`. -/
theorem vacuumWaveSpeed_eq_one_div_eps_mul_impedance (μ₀ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    vacuumWaveSpeed μ₀ ε₀ = 1 / (ε₀ * vacuumImpedance μ₀ ε₀) := by
  rw [vacuumWaveSpeed_def, vacuumImpedance_def]
  have hprod : ε₀ * Real.sqrt (μ₀ / ε₀) = Real.sqrt (μ₀ * ε₀) := by
    calc
      ε₀ * Real.sqrt (μ₀ / ε₀) = Real.sqrt (ε₀ ^ 2) * Real.sqrt (μ₀ / ε₀) := by
        rw [Real.sqrt_sq hε₀.le]
      _ = Real.sqrt (ε₀ ^ 2 * (μ₀ / ε₀)) := (Real.sqrt_mul (sq_nonneg ε₀) _).symm
      _ = Real.sqrt (μ₀ * ε₀) := by congr 1; field_simp [hε₀.ne']
  rw [hprod]

/-- Exact Poynting prefactor identity `1 / (μ₀ c₀) = 1 / η₀` for `μ₀ > 0` and `ε₀ > 0`. -/
theorem one_div_mu_mul_vacuumWaveSpeed_eq_one_div_impedance {μ₀ ε₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε₀ : 0 < ε₀) :
    1 / (μ₀ * vacuumWaveSpeed μ₀ ε₀) = 1 / vacuumImpedance μ₀ ε₀ := by
  rw [vacuumWaveSpeed_def, vacuumImpedance_def, mul_one_div]
  have hsqrt_pos : 0 < Real.sqrt (μ₀ * ε₀) := Real.sqrt_pos.mpr (mul_pos hμ₀ hε₀)
  have hdiv : μ₀ / Real.sqrt (μ₀ * ε₀) = Real.sqrt (μ₀ / ε₀) := by
    refine (div_eq_iff hsqrt_pos.ne').mpr ?_
    rw [← Real.sqrt_mul (div_nonneg hμ₀.le hε₀.le)]
    have h2 : μ₀ / ε₀ * (μ₀ * ε₀) = μ₀ ^ 2 := by field_simp [hε₀.ne']
    rw [h2, Real.sqrt_sq hμ₀.le]
  rw [hdiv]

/-- Vector far-field cross-product limit: if `R · E_out(R r̂) → E_FF(r̂)` and
`R · B_out(R r̂) → (1 / κ) (r̂ × E_FF(r̂))` as `R → ∞` with `r̂ · E_FF(r̂) = 0`, then
`R² Re(E_out(R r̂) × conj(B_out(R r̂))) → (1 / κ) ‖E_FF(r̂)‖² r̂`. -/
theorem fact_far_field_vec (E_out B_out : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (E_FF : UnitSphere → (Fin 3 → ℂ)) (r : UnitSphere) (κ : ℝ)
    (hE : Filter.Tendsto
      (fun R : ℝ ↦ (R : ℂ) • E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
      Filter.atTop (nhds (E_FF r)))
    (hB : Filter.Tendsto
      (fun R : ℝ ↦ (R : ℂ) • B_out (R • (r : EuclideanSpace ℝ (Fin 3))))
      Filter.atTop
      (nhds (((1 / κ : ℝ) : ℂ) •
        crossProduct (fun α ↦ ((r : EuclideanSpace ℝ (Fin 3)).ofLp α : ℂ)) (E_FF r))))
    (htrans : realVecDotComplex (r : EuclideanSpace ℝ (Fin 3)) (E_FF r) = 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ fun α : Fin 3 ↦
        R ^ 2 *
          (crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
            (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) α).re)
      Filter.atTop
      (nhds fun α : Fin 3 ↦
        ((1 / κ) * ∑ β : Fin 3, ‖E_FF r β‖ ^ 2) * (r : EuclideanSpace ℝ (Fin 3)).ofLp α) := by
  let rC : Fin 3 → ℂ := fun α ↦ ((r : EuclideanSpace ℝ (Fin 3)).ofLp α : ℂ)
  let u : ℝ → Fin 3 → ℂ := fun R ↦ (R : ℂ) • E_out (R • (r : EuclideanSpace ℝ (Fin 3)))
  let v : ℝ → Fin 3 → ℂ := fun R ↦ (R : ℂ) • B_out (R • (r : EuclideanSpace ℝ (Fin 3)))
  have hstar_v : Filter.Tendsto (fun R ↦ star (v R)) Filter.atTop
      (nhds (((1 / κ : ℝ) : ℂ) • crossProduct rC (star (E_FF r)))) := by
    have hlim := (continuous_star.tendsto _).comp hB
    have htarget : star (((1 / κ : ℝ) : ℂ) • crossProduct rC (E_FF r)) =
        ((1 / κ : ℝ) : ℂ) • crossProduct rC (star (E_FF r)) := by
      ext α; fin_cases α <;>
        · simp [rC, cross_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul]; ring
    rwa [htarget] at hlim
  rw [tendsto_pi_nhds]; intro α
  have hcross_eq : ∀ R : ℝ,
      R ^ 2 *
        (crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
          (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) α).re =
        (crossProduct (u R) (star (v R)) α).re := by
    intro R
    have hsv : star (v R) = (R : ℂ) • star (B_out (R • (r : EuclideanSpace ℝ (Fin 3)))) := by
      ext β; simp [v]
    have hvec : crossProduct (u R) (star (v R)) =
        ((R ^ 2 : ℝ) : ℂ) •
          crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
            (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) := by
      rw [hsv, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul]; congr 1; push_cast; ring
    rw [hvec, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [hcross_eq]
  have hu_i := tendsto_pi_nhds.mp hE
  have hv_i := tendsto_pi_nhds.mp hstar_v
  have hcross_lim : Filter.Tendsto (fun R ↦ crossProduct (u R) (star (v R)) α) Filter.atTop
      (nhds (crossProduct (E_FF r) (((1 / κ : ℝ) : ℂ) • crossProduct rC (star (E_FF r))) α)) := by
    fin_cases α <;> simp only [cross_apply]
    · exact ((hu_i 1).mul (hv_i 2)).sub ((hu_i 2).mul (hv_i 1))
    · exact ((hu_i 2).mul (hv_i 0)).sub ((hu_i 0).mul (hv_i 2))
    · exact ((hu_i 0).mul (hv_i 1)).sub ((hu_i 1).mul (hv_i 0))
  have hre_lim := (Complex.continuous_re.tendsto _).comp hcross_lim
  have hbac :
      (crossProduct (E_FF r) (((1 / κ : ℝ) : ℂ) • crossProduct rC (star (E_FF r))) α).re =
        ((1 / κ) * ∑ β : Fin 3, ‖E_FF r β‖ ^ 2) * (r : EuclideanSpace ℝ (Fin 3)).ofLp α := by
    rw [LinearMap.map_smul, cross_cross_eq_smul_sub_smul']
    have hrE : rC ⬝ᵥ E_FF r = 0 := by rw [realVecDotComplex_apply] at htrans; exact htrans
    have hEE : E_FF r ⬝ᵥ star (E_FF r) = ∑ β : Fin 3, ((‖E_FF r β‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm _ ((starRingEnd ℂ) _),
        Complex.conj_mul', Complex.ofReal_pow]
    rw [hrE, zero_smul, sub_zero, hEE, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [rC, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rwa [hbac] at hre_lim

/-- Radial far-field Poynting limit: under `R · E_out(R r̂) → E_FF(r̂)` and
`R · B_out(R r̂) → (1 / c₀) (r̂ × E_FF(r̂))` with `r̂ · E_FF(r̂) = 0` on `r̂ ∈ 𝕊²`,
`R² Re(r̂ · (E_out(R r̂) × conj(B_out(R r̂)))) → (1 / c₀) ‖E_FF(r̂)‖²` as `R → ∞`. -/
theorem fact_far_field (E_out B_out : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (E_FF : UnitSphere → (Fin 3 → ℂ)) (r : UnitSphere) (c₀ : ℝ)
    (hE : Filter.Tendsto
      (fun R : ℝ ↦ (R : ℂ) • E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
      Filter.atTop (nhds (E_FF r)))
    (hB : Filter.Tendsto
      (fun R : ℝ ↦ (R : ℂ) • B_out (R • (r : EuclideanSpace ℝ (Fin 3))))
      Filter.atTop
      (nhds (((1 / c₀ : ℝ) : ℂ) •
        crossProduct (fun α ↦ ((r : EuclideanSpace ℝ (Fin 3)).ofLp α : ℂ)) (E_FF r))))
    (htrans : realVecDotComplex (r : EuclideanSpace ℝ (Fin 3)) (E_FF r) = 0) :
    Filter.Tendsto
      (fun R : ℝ ↦
        R ^ 2 *
          (∑ α : Fin 3,
            ((r : EuclideanSpace ℝ (Fin 3)).ofLp α : ℂ) *
              crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
                (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) α).re)
      Filter.atTop
      (nhds ((1 / c₀) * ∑ α : Fin 3, ‖E_FF r α‖ ^ 2)) := by
  have hvec := tendsto_pi_nhds.mp (fact_far_field_vec E_out B_out E_FF r c₀ hE hB htrans)
  have hsum :=
    (((tendsto_const_nhds (x := (r : EuclideanSpace ℝ (Fin 3)).ofLp 0)).mul (hvec 0)).add
      ((tendsto_const_nhds (x := (r : EuclideanSpace ℝ (Fin 3)).ofLp 1)).mul (hvec 1))).add
      ((tendsto_const_nhds (x := (r : EuclideanSpace ℝ (Fin 3)).ofLp 2)).mul (hvec 2))
  have hrew : ∀ R : ℝ,
      (r : EuclideanSpace ℝ (Fin 3)).ofLp 0 *
          (R ^ 2 * (crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
            (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) 0).re) +
        (r : EuclideanSpace ℝ (Fin 3)).ofLp 1 *
          (R ^ 2 * (crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
            (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) 1).re) +
        (r : EuclideanSpace ℝ (Fin 3)).ofLp 2 *
          (R ^ 2 * (crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
            (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) 2).re) =
        R ^ 2 *
          (∑ α : Fin 3,
            ((r : EuclideanSpace ℝ (Fin 3)).ofLp α : ℂ) *
              crossProduct (E_out (R • (r : EuclideanSpace ℝ (Fin 3))))
                (star (B_out (R • (r : EuclideanSpace ℝ (Fin 3))))) α).re := by
    intro R
    rw [Fin.sum_univ_three, Complex.add_re, Complex.add_re]
    simp only [Complex.re_ofReal_mul]; ring
  simp_rw [hrew] at hsum
  have hr_norm : ((r : EuclideanSpace ℝ (Fin 3)).ofLp 0) ^ 2 +
      ((r : EuclideanSpace ℝ (Fin 3)).ofLp 1) ^ 2 +
      ((r : EuclideanSpace ℝ (Fin 3)).ofLp 2) ^ 2 = 1 := by
    have hn : ‖(r : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp r.2, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hn
    simpa [pow_two] using hn
  have hlim_eq :
      (r : EuclideanSpace ℝ (Fin 3)).ofLp 0 *
          (((1 / c₀) * ∑ β : Fin 3, ‖E_FF r β‖ ^ 2) * (r : EuclideanSpace ℝ (Fin 3)).ofLp 0) +
        (r : EuclideanSpace ℝ (Fin 3)).ofLp 1 *
          (((1 / c₀) * ∑ β : Fin 3, ‖E_FF r β‖ ^ 2) * (r : EuclideanSpace ℝ (Fin 3)).ofLp 1) +
        (r : EuclideanSpace ℝ (Fin 3)).ofLp 2 *
          (((1 / c₀) * ∑ β : Fin 3, ‖E_FF r β‖ ^ 2) * (r : EuclideanSpace ℝ (Fin 3)).ofLp 2) =
        (1 / c₀) * ∑ α : Fin 3, ‖E_FF r α‖ ^ 2 := by
    linear_combination ((1 / c₀) * ∑ α : Fin 3, ‖E_FF r α‖ ^ 2) * hr_norm
  rwa [hlim_eq] at hsum

/-! ### Section 3.1: Hermitian Polarization, Galerkin Energy Conservation, and Convex Cuts -/

/-- Sublevel sets `{I | Re(Iᴴ A I) ≤ P_max}` of any positive semidefinite matrix `A` are convex
over `ℝ`. -/
theorem posSemidef_sublevel_convex {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (P_max : ℝ) :
    Convex ℝ {I : ι → ℂ | (star I ⬝ᵥ (A *ᵥ I)).re ≤ P_max} := by
  intro I₁ hI₁ I₂ hI₂ a b ha hb hab
  change (star I₁ ⬝ᵥ (A *ᵥ I₁)).re ≤ P_max at hI₁
  change (star I₂ ⬝ᵥ (A *ᵥ I₂)).re ≤ P_max at hI₂
  change (star (a • I₁ + b • I₂) ⬝ᵥ (A *ᵥ (a • I₁ + b • I₂))).re ≤ P_max
  let Bq : (ι → ℂ) → (ι → ℂ) → ℝ := fun u v ↦ (star u ⬝ᵥ (A *ᵥ v)).re
  have hnonneg : 0 ≤ Bq (I₁ - I₂) (I₁ - I₂) := hA.re_dotProduct_nonneg (I₁ - I₂)
  have hident :
      Bq (a • I₁ + b • I₂) (a • I₁ + b • I₂) + a * b * Bq (I₁ - I₂) (I₁ - I₂) =
        a * (a + b) * Bq I₁ I₁ + b * (a + b) * Bq I₂ I₂ := by
    have hsmul : ∀ (r : ℝ) (u : ι → ℂ), star (r • u) = (r : ℂ) • star u := fun r u ↦ by
      ext i; simp [Complex.real_smul, star_mul, mul_comm]
    simp only [Bq, star_add, star_sub, hsmul, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Complex.real_smul, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [hab, mul_one, mul_one] at hident
  have hdiff : 0 ≤ a * b * Bq (I₁ - I₂) (I₁ - I₂) := mul_nonneg (mul_nonneg ha hb) hnonneg
  dsimp only [Bq] at hident hdiff
  have haI : a * (star I₁ ⬝ᵥ (A *ᵥ I₁)).re ≤ a * P_max := mul_le_mul_of_nonneg_left hI₁ ha
  have hbI : b * (star I₂ ⬝ᵥ (A *ᵥ I₂)).re ≤ b * P_max := mul_le_mul_of_nonneg_left hI₂ hb
  have habP : a * P_max + b * P_max = P_max := by rw [← add_mul, hab, one_mul]
  linarith

private lemma matrix_eq_zero_of_quadForm_eq_zero {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hq : ∀ I : ι → ℂ, star I ⬝ᵥ (H *ᵥ I) = 0) : H = 0 := by
  classical
  ext f g
  have hcross : ∀ c : ℂ, c * H f g + star c * H g f = 0 := by
    intro c
    let u : ι → ℂ := Pi.single f 1
    let v : ι → ℂ := c • Pi.single g 1
    have hu : star u = u := by ext i; by_cases hi : i = f <;> simp [u, hi]
    have hv : star v = star c • Pi.single g 1 := by ext i; by_cases hi : i = g <;> simp [v, hi]
    have hsum := hq (u + v)
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hq u, hq v,
      zero_add, add_zero] at hsum
    have huv : star u ⬝ᵥ (H *ᵥ v) = c * H f g := by
      simp [u, v, hu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hvu : star v ⬝ᵥ (H *ᵥ u) = star c * H g f := by
      simp [u, hv, smul_dotProduct, smul_eq_mul]
    rwa [huv, hvu] at hsum
  have h1 := hcross 1
  have hI := hcross Complex.I
  simp only [one_mul, star_one] at h1
  rw [Complex.star_def, Complex.conj_I] at hI
  calc
    H f g = (1 / 2 : ℂ) * (H f g + H g f) -
        (Complex.I / 2) * (Complex.I * H f g + -Complex.I * H g f) := by
      calc
        H f g = (1 / 2 : ℂ) * (H f g + H g f) -
            (1 / 2 : ℂ) * ((Complex.I * Complex.I) * (H f g - H g f)) := by
          rw [Complex.I_mul_I]; ring
        _ = (1 / 2 : ℂ) * (H f g + H g f) -
            (Complex.I / 2) * (Complex.I * H f g + -Complex.I * H g f) := by ring
    _ = 0 := by rw [h1, hI]; ring

private lemma isHermitian_quadForm_eq_ofReal_re {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (I : ι → ℂ) :
    star I ⬝ᵥ (H *ᵥ I) = (((star I ⬝ᵥ (H *ᵥ I)).re : ℝ) : ℂ) := by
  have hconj : star (star I ⬝ᵥ (H *ᵥ I)) = star I ⬝ᵥ (H *ᵥ I) := by
    calc
      star (star I ⬝ᵥ (H *ᵥ I))
        = star (H *ᵥ I) ⬝ᵥ I := by simp [dotProduct, star_sum, star_mul, mul_comm]
      _ = Matrix.vecMul (star I) Hᴴ ⬝ᵥ I := by rw [Matrix.star_mulVec]
      _ = star I ⬝ᵥ (Hᴴ *ᵥ I) := (Matrix.dotProduct_mulVec (star I) Hᴴ I).symm
      _ = star I ⬝ᵥ (H *ᵥ I) := by rw [hH.eq]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]; linarith

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]

/-- Hermitian polarization identity `(1 / 2) (Z_ℳ + Z_ℳᴴ) = R`. -/
theorem hermitianPart_Z_eq_radiationMatrix (M : BEMDiscretization V B S) :
    (1 / 2 : ℂ) • (M.Z + M.Zᴴ) = M.radiationMatrix := by
  let H : Matrix B B ℂ := (1 / 2 : ℂ) • (M.Z + M.Zᴴ) - M.radiationMatrix
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      M.radiationMatrix_isHermitian.eq, add_comm M.Zᴴ M.Z]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
  refine sub_eq_zero.mp (matrix_eq_zero_of_quadForm_eq_zero (H := H) fun I ↦ ?_)
  rw [isHermitian_quadForm_eq_ofReal_re hH_herm I]
  suffices (star I ⬝ᵥ (H *ᵥ I)).re = 0 by simp [this]
  have hZconj : star I ⬝ᵥ (M.Zᴴ *ᵥ I) = star (star I ⬝ᵥ (M.Z *ᵥ I)) := by
    calc
      star I ⬝ᵥ (M.Zᴴ *ᵥ I) = Matrix.vecMul (star I) M.Zᴴ ⬝ᵥ I :=
        Matrix.dotProduct_mulVec (star I) M.Zᴴ I
      _ = star (M.Z *ᵥ I) ⬝ᵥ I := by rw [← Matrix.star_mulVec]
      _ = star (star I ⬝ᵥ (M.Z *ᵥ I)) := by simp [dotProduct, star_sum, star_mul, mul_comm]
  dsimp [H]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_add, hZconj, smul_eq_mul, Complex.sub_re, ← M.re_quadForm_Z_eq_radiationMatrix I]
  simp [Complex.mul_re]; ring

/-- Positive semidefiniteness of every principal radiation submatrix `R^{ℳ'}`. -/
theorem submatrixRadiation_posSemidef (M : BEMDiscretization V B S) (T' : Finset (Finset V)) :
    (M.submatrixRadiation T').PosSemidef := by
  have hHerm : (M.submatrixRadiation T').IsHermitian := by
    ext f g
    simpa [submatrixRadiation_apply] using
      congrFun (congrFun M.radiationMatrix_isHermitian.eq f.1) g.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun I_sub ↦ ?_
  rw [← M.star_extendZero_radiation_quadForm T' I_sub,
    isHermitian_quadForm_eq_ofReal_re M.radiationMatrix_isHermitian, Complex.zero_le_real]
  exact M.radiationMatrix_posSemidef.re_dotProduct_nonneg _

/-- Submesh energy conservation: for any feasible solution `(ℳ', I_sub)` of the natural sub-mesh
selection problem, `I_subᴴ R^{ℳ'} I_sub = Re(V_{ℳ'}ᴴ I_sub)`. -/
theorem NaturalFeasible.submatrixRadiation_quadForm_eq {M : BEMDiscretization V B S}
    {M' : TriangleMesh V} {I_sub : M.ActiveBasis M'.triangles → ℂ}
    (hfeas : M.NaturalFeasible M' I_sub) :
    star I_sub ⬝ᵥ (M.submatrixRadiation M'.triangles *ᵥ I_sub) =
      (((star (M.subvecV M'.triangles) ⬝ᵥ I_sub).re : ℝ) : ℂ) := by
  let I_ext := M.extendZero M'.triangles I_sub
  rw [← M.star_extendZero_radiation_quadForm M'.triangles I_sub,
    isHermitian_quadForm_eq_ofReal_re M.radiationMatrix_isHermitian I_ext]
  congr 1
  rw [M.radiationMatrix_quadForm_re_eq_integral I_ext]
  have hpoynt := M.scattered_poynting I_ext
  simp_rw [← M.surfaceCurrent_apply, ← M.totalScatteredField_apply] at hpoynt
  rw [hpoynt]
  have hpec := M.galerkin_pec_surface_power_eq hfeas
  exact hpec.1.trans hpec.2

/-- Energy conservation for integer-feasible solutions of the foundational MISOCP: the radiated
energy `Iᴴ R I` equals the real input power `Re((V_ℳ z)ᴴ I)`. -/
theorem lem_energy_conservation (M : BEMDiscretization V B S) {x : M.mesh.triangles → ℝ}
    {y : B → ℝ} {I : B → ℂ} {z : ℂ} (hfeas : M.BaseMIPFeasible x y I z) :
    star I ⬝ᵥ (M.radiationMatrix *ᵥ I) = (((star (z • M.excitation) ⬝ᵥ I).re : ℝ) : ℂ) ∧
      (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re = (star (z • M.excitation) ⬝ᵥ I).re := by
  suffices hmain :
      star I ⬝ᵥ (M.radiationMatrix *ᵥ I) = (((star (z • M.excitation) ⬝ᵥ I).re : ℝ) : ℂ) by
    exact ⟨hmain, by rw [hmain, Complex.ofReal_re]⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [hfeas.eq_zero_of_z_eq_zero]; simp
  · let M' := M.phiInverseMesh x
    let I_sub := M.phiInverseCurrent x I z
    have hnat : M.NaturalFeasible M' I_sub := hfeas.phiInverse_naturalFeasible hz
    have hrec : I = z • M.extendZero M'.triangles I_sub :=
      hfeas.eq_smul_extendZero_phiInverse hz
    have hquad_scale :
        star I ⬝ᵥ (M.radiationMatrix *ᵥ I) =
          (star z * z) * (star I_sub ⬝ᵥ (M.submatrixRadiation M'.triangles *ᵥ I_sub)) := by
      conv_lhs => rw [hrec]
      have hstar_smul : star (z • M.extendZero M'.triangles I_sub) =
          star z • star (M.extendZero M'.triangles I_sub) := by
        ext f; simp [star_mul, mul_comm]
      rw [hstar_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, M.star_extendZero_radiation_quadForm]
    have hV_div : star (M.subvecV M'.triangles) ⬝ᵥ I_sub = (star M.excitation ⬝ᵥ I) / z := by
      have hresV : M.restrictVec M'.triangles (star M.excitation) =
          star (M.subvecV M'.triangles) := by ext f; simp
      have hVI : star M.excitation ⬝ᵥ I = z * (star (M.subvecV M'.triangles) ⬝ᵥ I_sub) := by
        conv_lhs => rw [hrec]
        rw [dotProduct_smul, smul_eq_mul, M.dotProduct_extendZero, hresV]
      rw [hVI, mul_div_cancel_left₀ _ hz]
    rw [hquad_scale, hnat.submatrixRadiation_quadForm_eq, hV_div]
    have hzz_real : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hzz_real, ← Complex.ofReal_mul]
    congr 1
    rw [← Complex.re_ofReal_mul, ← hzz_real]
    congr 1
    have hcancel : (star z * z) * ((star M.excitation ⬝ᵥ I) / z) =
        star z * (star M.excitation ⬝ᵥ I) := by field_simp [hz]
    have hsmulV : star (z • M.excitation) ⬝ᵥ I = star z * (star M.excitation ⬝ᵥ I) := by
      have hsv : star (z • M.excitation) = star z • star M.excitation := by
        ext f; simp [star_mul, mul_comm]
      rw [hsv, smul_dotProduct, smul_eq_mul]
    rw [hcancel, hsmulV]

/-- Valid energy-conservation inequality for integer-feasible solutions of the MISOCP with input
power at most `P_max`. -/
theorem lem_energy_conservation_cut (M : BEMDiscretization V B S) {x : M.mesh.triangles → ℝ}
    {y : B → ℝ} {I : B → ℂ} {z : ℂ} {P_max : ℝ}
    (hfeas : M.BaseMIPFeasible x y I z)
    (hpower : (star (z • M.excitation) ⬝ᵥ I).re ≤ P_max) :
    (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re ≤ P_max := by
  rwa [(M.lem_energy_conservation hfeas).2]

/-- Convexity of the energy-conservation feasible set `{I ∈ ℂ^{B_ℳ} | Re(Iᴴ R I) ≤ P_max}`. -/
theorem convex_energy_cut (M : BEMDiscretization V B S) (P_max : ℝ) :
    Convex ℝ {I : B → ℂ | (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re ≤ P_max} :=
  posSemidef_sublevel_convex M.radiationMatrix_posSemidef P_max

/-! ### Section 5.2: Low-Rank Spectral Surrogate Cut -/

/-- Low-rank spectral surrogate `R_K ∈ ℂ^{B_ℳ × B_ℳ}` of `radiationMatrix` retaining the spectral
modes `K ⊆ B` in the orthonormal eigenbasis `radiationMatrix_isHermitian.eigenvectorBasis`. -/
noncomputable def lowRankRadiation (M : BEMDiscretization V B S) (K : Finset B) : Matrix B B ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) M.radiationMatrix_isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun k : B ↦
      if k ∈ K then (M.radiationMatrix_isHermitian.eigenvalues k : ℂ) else 0)

lemma lowRankRadiation_def (M : BEMDiscretization V B S) (K : Finset B) :
    M.lowRankRadiation K =
      Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) M.radiationMatrix_isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun k : B ↦
          if k ∈ K then (M.radiationMatrix_isHermitian.eigenvalues k : ℂ) else 0) := by rfl

/-- Expansion of `lowRankRadiation K` in terms of `eigenvectorBasis` and `eigenvalues`. -/
lemma lowRankRadiation_apply (M : BEMDiscretization V B S) (K : Finset B) (f g : B) :
    M.lowRankRadiation K f g =
      ∑ k ∈ K,
        (M.radiationMatrix_isHermitian.eigenvalues k : ℂ) *
          (⇑(M.radiationMatrix_isHermitian.eigenvectorBasis k) f *
            star (⇑(M.radiationMatrix_isHermitian.eigenvectorBasis k) g)) := by
  let hR := M.radiationMatrix_isHermitian
  rw [lowRankRadiation_def, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    hR.eigenvectorUnitary_apply]
  classical
  rw [← Finset.sum_subset (Finset.subset_univ K)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hk, ↓reduceIte]; ring
  · intro k _ hk; simp [hk]

/-- Retaining all spectral modes (`K = Finset.univ`) recovers `radiationMatrix` exactly. -/
@[simp]
lemma lowRankRadiation_univ (M : BEMDiscretization V B S) :
    M.lowRankRadiation Finset.univ = M.radiationMatrix := by
  rw [lowRankRadiation_def]
  simpa [Function.comp_def] using M.radiationMatrix_isHermitian.spectral_theorem.symm

/-- Spectral expansion of the quadratic form `Iᴴ R_K I` along `eigenvectorBasis`. -/
lemma lowRankRadiation_quadForm_eq (M : BEMDiscretization V B S) (K : Finset B) (I : B → ℂ) :
    star I ⬝ᵥ (M.lowRankRadiation K *ᵥ I) =
      ∑ k ∈ K,
        (M.radiationMatrix_isHermitian.eigenvalues k : ℂ) *
          ((‖star ⇑(M.radiationMatrix_isHermitian.eigenvectorBasis k) ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, lowRankRadiation_apply, Pi.star_apply]
  let hR := M.radiationMatrix_isHermitian
  have h1 :
      ∑ f : B, star (I f) *
          ∑ g : B,
            (∑ k ∈ K, (hR.eigenvalues k : ℂ) *
              (⇑(hR.eigenvectorBasis k) f * star (⇑(hR.eigenvectorBasis k) g))) * I g =
        ∑ f : B, ∑ g : B, ∑ k ∈ K,
          (hR.eigenvalues k : ℂ) *
            ((star (I f) * ⇑(hR.eigenvectorBasis k) f) *
              (star (⇑(hR.eigenvectorBasis k) g) * I g)) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, (Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull :
      ∑ f : B, ∑ g : B,
          (hR.eigenvalues k : ℂ) *
            ((star (I f) * ⇑(hR.eigenvectorBasis k) f) *
              (star (⇑(hR.eigenvectorBasis k) g) * I g)) =
        (hR.eigenvalues k : ℂ) *
          ((∑ f : B, star (I f) * ⇑(hR.eigenvectorBasis k) f) *
            (∑ g : B, star (⇑(hR.eigenvectorBasis k) g) * I g)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hpull]; congr 1
  have hconj_sum :
      ∑ f : B, star (I f) * ⇑(hR.eigenvectorBasis k) f =
        star (∑ g : B, star (⇑(hR.eigenvectorBasis k) g) * I g) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun f _ ↦ by rw [star_mul, star_star, mul_comm]
  rw [hconj_sum, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]; rfl

/-- Real-part spectral expansion of `Iᴴ R_K I`. -/
lemma lowRankRadiation_quadForm_re_eq (M : BEMDiscretization V B S) (K : Finset B) (I : B → ℂ) :
    (star I ⬝ᵥ (M.lowRankRadiation K *ᵥ I)).re =
      ∑ k ∈ K,
        M.radiationMatrix_isHermitian.eigenvalues k *
          ‖star ⇑(M.radiationMatrix_isHermitian.eigenvectorBasis k) ⬝ᵥ I‖ ^ 2 := by
  rw [M.lowRankRadiation_quadForm_eq K I]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Every low-rank spectral surrogate `lowRankRadiation K` is Hermitian. -/
lemma lowRankRadiation_isHermitian (M : BEMDiscretization V B S) (K : Finset B) :
    (M.lowRankRadiation K).IsHermitian := by
  ext f g
  rw [Matrix.conjTranspose_apply, M.lowRankRadiation_apply, M.lowRankRadiation_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring

/-- Every low-rank spectral surrogate `lowRankRadiation K` has rank at most `K.card`. -/
theorem lowRankRadiation_rank_le (M : BEMDiscretization V B S) (K : Finset B) :
    (M.lowRankRadiation K).rank ≤ K.card := by
  let d : B → ℂ := fun k ↦
    if k ∈ K then (M.radiationMatrix_isHermitian.eigenvalues k : ℂ) else 0
  have hrank_eq : (M.lowRankRadiation K).rank = (Matrix.diagonal d).rank := by
    rw [lowRankRadiation_def, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    simp [-isUnit_iff_ne_zero, -Unitary.coe_star]; rfl
  rw [hrank_eq, Matrix.rank_diagonal]
  classical
  rw [Fintype.card_subtype]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  by_contra hnot; exact hk.2 (by simp [d, hnot])

/-- Positive semidefiniteness of the low-rank spectral surrogate `lowRankRadiation K`. -/
theorem lowRankRadiation_posSemidef (M : BEMDiscretization V B S) (K : Finset B) :
    (M.lowRankRadiation K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (M.lowRankRadiation_isHermitian K) fun I ↦ ?_
  rw [M.lowRankRadiation_quadForm_eq K I]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.zero_le_real]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (M.radiationMatrix_posSemidef.eigenvalues_nonneg k) (sq_nonneg _)

/-- Monotonicity of the low-rank surrogate quadratic form with respect to `K₁ ⊆ K₂`. -/
theorem lowRankRadiation_quadForm_mono (M : BEMDiscretization V B S) {K₁ K₂ : Finset B}
    (hK : K₁ ⊆ K₂) (I : B → ℂ) :
    (star I ⬝ᵥ (M.lowRankRadiation K₁ *ᵥ I)).re ≤
      (star I ⬝ᵥ (M.lowRankRadiation K₂ *ᵥ I)).re := by
  rw [M.lowRankRadiation_quadForm_re_eq, M.lowRankRadiation_quadForm_re_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ ↦
    mul_nonneg (M.radiationMatrix_posSemidef.eigenvalues_nonneg k) (sq_nonneg _)

/-- Spectral quadratic-form bound: `Re(Iᴴ R_K I) ≤ Re(Iᴴ R I)` for every `K ⊆ B`. -/
theorem lowRankRadiation_quadForm_le (M : BEMDiscretization V B S) (K : Finset B) (I : B → ℂ) :
    (star I ⬝ᵥ (M.lowRankRadiation K *ᵥ I)).re ≤ (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re := by
  simpa [M.lowRankRadiation_univ] using
    M.lowRankRadiation_quadForm_mono (Finset.subset_univ K) I

/-- Validity of the low-rank spectral energy cut `Re(Iᴴ R_K I) ≤ P_max` for all integer-feasible
solutions of the foundational MISOCP with input power at most `P_max`. -/
theorem lowRank_energy_cut_valid (M : BEMDiscretization V B S) (K : Finset B)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} {P_max : ℝ}
    (hfeas : M.BaseMIPFeasible x y I z)
    (hpower : (star (z • M.excitation) ⬝ᵥ I).re ≤ P_max) :
    (star I ⬝ᵥ (M.lowRankRadiation K *ᵥ I)).re ≤ P_max :=
  (M.lowRankRadiation_quadForm_le K I).trans (M.lem_energy_conservation_cut hfeas hpower)

/-- Convexity of the low-rank spectral energy cut `{I ∈ ℂ^{B_ℳ} | Re(Iᴴ R_K I) ≤ P_max}`. -/
theorem convex_lowRank_energy_cut (M : BEMDiscretization V B S) (K : Finset B) (P_max : ℝ) :
    Convex ℝ {I : B → ℂ | (star I ⬝ᵥ (M.lowRankRadiation K *ᵥ I)).re ≤ P_max} :=
  posSemidef_sublevel_convex (M.lowRankRadiation_posSemidef K) P_max

end BEMDiscretization

end Papers.arxiv_2610_28879

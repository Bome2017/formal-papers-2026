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

public import Papers.arxiv_2610_28879.Defs
public import Papers.arxiv_2610_28879.BaseMIPAndEnergy
public import Papers.arxiv_2610_28879.CurrentDecomposition
public import Papers.arxiv_2610_28879.ImpedanceAndPolarization

/-!
# Planar Patch Antenna Non-Vacuity, Fractional Separation, and Source Discrepancy Witnesses

This module constructs genuine Galerkin Boundary Element Method (`BEMDiscretization`) instances
establishing joint non-vacuity of the patch-antenna mixed-integer optimization framework, strict
separation of the physics-informed energy-conservation cut on fractional McCormick relaxations,
and concrete counterexamples for every mathematical discrepancy documented in
`README.md#formalization-notes` for Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick
Wijnholds, *Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.errataBEM`, `errataCorBEM`: genuine `BEMDiscretization` instances
  witnessing complex radiation eigenvectors `![1, i]`, `![1, -i]` and full-rank diagonal radiation
  `diag(1, 4, 4)`.
* `Papers.arxiv_2610_28879.errata_sec32_unconjugated_gram_zero`,
  `errata_sec32_unconjugated_decomposition_collapse`,
  `errata_sec32_cor_dual_bound_untransposed_F`: genuine-carrier refutations of unconjugated
  transpose `Fᵀ R F`, unconjugated orthogonality `uᵀ I_∥ = 0`, and untransposed objective
  projection `F c_ℳ` in Corollary 2, paired with positive definiteness of `Fᴴ R F`.
* `Papers.arxiv_2610_28879.errata_sec42_z_zero_feed_zero`,
  `errata_sec42_converse_unscaled_fails_at_neg_one`: genuine-carrier counterexamples showing why
  `z ≠ 0` is required in the forward impedance reformulations on scaled current `I` and why the
  converse auxiliary scaling requires `z / (c_feed ⬝ᵥ I)` at `z = -1`.
* `Papers.arxiv_2610_28879.errata_sec31_speed_of_light_and_excitation_sign`: algebraic
  refutation of `1 / √(μ₀ ε₀) = 1 / (μ₀ √(μ₀ / ε₀))` at `(μ₀, ε₀) = (2, 1/2)` and sign reversal of
  negated incident excitation in the radiated-power identity.
* `Papers.arxiv_2610_28879.patchAntennaBEM`,
  `patchAntennaBEM_fractional_energy_cut_separation`, `patchAntennaBEM_joint_nonvacuity`,
  `patchAntennaBEM_optimal_witnesses`: concrete 4-triangle 3D planar patch antenna discretization
  with multi-triangle edge-supported basis functions, positive-definite surface Gram matrix,
  simultaneously nontrivial radiating and dark subspaces, fractional energy-cut separation, joint
  satisfaction of base-MIP, decomposed-MIP, impedance (box, rectangular, and wedge), and
  `0.01`-pure linear polarization constraints, and strictly non-degenerate optimal witnesses for
  the base, linear-polarization, and circular-polarization MISOCPs.

## Source correspondence

* Section 3.1 (`main.tex` lines 587, 662, 699–705):
  `errata_sec31_speed_of_light_and_excitation_sign`,
  `patchAntennaBEM_fractional_energy_cut_separation`.
* Section 3.2 (`\label{thm: decomposed formulation}`, `\label{lem: variable bounds}`,
  `\label{cor: dual bound}`, `main.tex` lines 778–779, 796, 848):
  `errata_sec32_unconjugated_gram_zero`, `errata_sec32_unconjugated_decomposition_collapse`,
  `errata_sec32_cor_dual_bound_untransposed_F`.
* Section 4.2 (`\label{lem: impedance rectangular}`, `\label{lem: impedance wedge}`, `main.tex`
  lines 1100–1108, 1153, 1189–1197): `errata_sec42_z_zero_feed_zero`,
  `errata_sec42_converse_unscaled_fails_at_neg_one`.
* Section 5.1 (`\label{section: patch}`): `patchStarMesh`, `patchVertexCoord`, `patchAntennaBEM`,
  `patchAntennaBEM_joint_nonvacuity`, `patchAntennaBEM_optimal_witnesses`.
-/

public section

namespace Papers.arxiv_2610_28879

open MeasureTheory Metric
open scoped Matrix ComplexOrder

/-! ### Finite-Surface Integration and Principal Submatrix Invertibility Helpers -/

private noncomputable def northPole : UnitSphere := radialUnit 0 0

private lemma complex_eq_zero_of_re_sq_add_im_sq_eq_zero {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 0) :
    z = 0 := by
  apply Complex.ext
  · simp only [Complex.zero_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · simp only [Complex.zero_im]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma integral_count_fin {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin n → E) :
    ∫ x : Fin n, f x ∂Measure.count = ∑ x : Fin n, f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [measureReal_def, Measure.count_singleton' (measurableSet_singleton x)]

private lemma c0_mul_integral_sphere_const_real (c : ℝ) :
    (1 / (4 * Real.pi)) * (∫ _ : UnitSphere, c ∂sphereMeasure) = c := by
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

private lemma c0_mul_integral_sphere_const_complex (z : ℂ) :
    (((1 / (4 * Real.pi) : ℝ) : ℂ)) * (∫ _ : UnitSphere, z ∂sphereMeasure) = z := by
  rw [integral_const, sphereMeasure_real_univ, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma isUnit_submatrix_of_quadForm_ne_zero {B : Type*} [Fintype B] [DecidableEq B]
    (A : Matrix B B ℂ) (hQuadNe : ∀ I : B → ℂ, I ≠ 0 → star I ⬝ᵥ (A *ᵥ I) ≠ 0)
    (P : B → Prop) [DecidablePred P] :
    let idx : {f : B // P f} → B := Subtype.val
    IsUnit (A.submatrix idx idx) := by
  dsimp only
  let idx : {f : B // P f} → B := Subtype.val
  let S_mat := A.submatrix idx idx
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ne.isUnit fun hdet ↦ ?_
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
  let I : B → ℂ := fun f ↦ if h : P f then v ⟨f, h⟩ else 0
  have hI_ne : I ≠ 0 := by
    rcases Function.ne_iff.mp hv_ne with ⟨⟨f, hf⟩, hvf⟩
    have hvf0 : v ⟨f, hf⟩ ≠ 0 := by simpa using hvf
    intro h0
    exact hvf0 (by simpa [I, hf] using congrFun h0 f)
  have hQuad : star I ⬝ᵥ (A *ᵥ I) = star v ⬝ᵥ (S_mat *ᵥ v) := by
    have hInner : ∀ f : B, P f → (A *ᵥ I) f = ∑ g : {g : B // P g}, A f g.1 * v g := by
      intro f _
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ g : B, A f g * I g
          = ∑ g ∈ Finset.univ.filter P, A f g * I g := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
              have hnot : ¬ P g := fun hp ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hp⟩)
              simp [I, hnot]
        _ = ∑ g : {g : B // P g}, A f g.1 * v g := by
              refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun ⟨g, hg⟩ _ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩, rfl⟩)
                fun g hg ↦ ?_
              simp [I, (Finset.mem_filter.mp hg).2]
    simp only [dotProduct, Pi.star_apply]
    calc
      ∑ f : B, star (I f) * (A *ᵥ I) f
        = ∑ f ∈ Finset.univ.filter P, star (I f) * (A *ᵥ I) f := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
            have hnot : ¬ P f := fun hp ↦ hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hp⟩)
            simp [I, hnot]
      _ = ∑ f : {f : B // P f}, star (v f) * (S_mat *ᵥ v) f := by
            refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun ⟨f, hf⟩ _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩, rfl⟩)
              fun f hf ↦ ?_
            have hpf := (Finset.mem_filter.mp hf).2
            rw [hInner f hpf]
            simp only [I, hpf, dite_true, S_mat, idx, Matrix.mulVec, dotProduct,
              Matrix.submatrix_apply]
  rw [hv0, dotProduct_zero] at hQuad
  exact hQuadNe I hI_ne hQuad

private lemma isUnit_submatrix_of_im_quadForm_ne_zero {B : Type*} [Fintype B] [DecidableEq B]
    (A : Matrix B B ℂ) (hIm : ∀ I : B → ℂ, I ≠ 0 → (star I ⬝ᵥ (A *ᵥ I)).im ≠ 0)
    (P : B → Prop) [DecidablePred P] :
    let idx : {f : B // P f} → B := Subtype.val
    IsUnit (A.submatrix idx idx) :=
  isUnit_submatrix_of_quadForm_ne_zero A
    (fun I hI h0 ↦ hIm I hI (by rw [h0, Complex.zero_im])) P

/-! ### Section 1: Genuine-Carrier `errataBEM` and Source Discrepancy Witnesses -/

/-- Two-triangle mesh on `Fin 4` used in `errataBEM`. -/
def errataMesh : TriangleMesh (Fin 4) where
  verts := Finset.univ
  triangles := {{0, 1, 2}, {1, 2, 3}}
  triangles_subset _ _ := Finset.subset_univ _
  card_eq_three := by decide

private def errataZTarget : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 - Complex.I, Complex.I], ![-Complex.I, 1 - Complex.I]]

private def errataRadTarget : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]

private def errataFarFieldCoeff : Fin 3 → UnitSphere → Fin 2 → ℂ :=
  ![fun _ ↦ ![1, Complex.I], fun _ ↦ 0, fun _ ↦ 0]

/-- Genuine 2-basis `BEMDiscretization` with unit surface Gram matrix, radiation matrix
`Matrix.of ![![1, i], ![-i, 1]]`, impedance matrix `R - i I`, and port excitation `![2, 0]`. -/
noncomputable def errataBEM : BEMDiscretization (Fin 4) (Fin 2) (Fin 2) where
  mesh := errataMesh
  surfaceMeasure := Measure.count
  basisSupp := ![{{0, 1, 2}}, {{1, 2, 3}}]
  basisSupp_subset f := by fin_cases f <;> decide
  basisField f x := if f = x then vec3 1 0 0 else 0
  basisField_integrable _ _ := Integrable.of_finite
  scatteredField g x := ![-(errataZTarget x g), 0, 0]
  scatteredField_integrable _ _ := Integrable.of_finite
  incidentField x := if x = 0 then ![2, 0, 0] else 0
  incidentField_integrable _ := Integrable.of_finite
  farFieldCoeff := errataFarFieldCoeff
  farFieldCoeff_continuous α := by
    fin_cases α <;> simpa [errataFarFieldCoeff] using continuous_const
  c0 := 1 / (4 * Real.pi)
  c0_pos := by positivity
  scattered_poynting I := by
    change (1 / (4 * Real.pi)) *
        (∫ _ : UnitSphere,
          (∑ α : Fin 3, ‖(errataFarFieldCoeff α northPole) ⬝ᵥ I‖ ^ 2) ∂sphereMeasure) = _
    rw [c0_mul_integral_sphere_const_real, integral_count_fin]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, Complex.sq_norm,
      Complex.normSq_apply, errataFarFieldCoeff, errataZTarget]
    ring
  submatrix_isUnit T' _ := by
    have hMat :
        (Matrix.of fun f g : Fin 2 ↦
            -∫ x : Fin 2,
              realVecDotComplex (if f = x then vec3 1 0 0 else 0)
                ![-(errataZTarget x g), 0, 0] ∂Measure.count) =
          errataZTarget := by
      ext f g
      rw [Matrix.of_apply, integral_count_fin]
      fin_cases f <;> fin_cases g <;>
        simp [Fin.sum_univ_two, realVecDotComplex_apply, Fin.sum_univ_three, errataZTarget]
    rw [hMat]
    refine isUnit_submatrix_of_im_quadForm_ne_zero errataZTarget ?_ _
    intro I hI
    have hIm_eq :
        (star I ⬝ᵥ (errataZTarget *ᵥ I)).im = -((I 0).re ^ 2 + (I 0).im ^ 2 +
          (I 1).re ^ 2 + (I 1).im ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, errataZTarget]
      ring
    rw [hIm_eq]
    intro h0
    apply hI
    have hn : ∀ j : Fin 2, 0 ≤ (I j).re ^ 2 ∧ 0 ≤ (I j).im ^ 2 :=
      fun j ↦ ⟨sq_nonneg _, sq_nonneg _⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;>
      exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero (by nlinarith [hn 0, hn 1])

private lemma errataBEM_Z_eq : errataBEM.Z = errataZTarget := by
  ext f g
  rw [BEMDiscretization.Z_apply]
  change -∫ x : Fin 2, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;> fin_cases g <;>
    simp [errataBEM, errataZTarget, Fin.sum_univ_two, realVecDotComplex_apply, Fin.sum_univ_three]

private lemma errataBEM_excitation_eq : errataBEM.excitation = ![2, 0] := by
  ext f
  rw [BEMDiscretization.excitation_apply]
  change ∫ x : Fin 2, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;>
    simp [errataBEM, Fin.sum_univ_two, realVecDotComplex_apply, Fin.sum_univ_three]

private lemma errataBEM_radiationMatrix_eq :
    errataBEM.radiationMatrix = errataRadTarget := by
  ext f g
  rw [BEMDiscretization.radiationMatrix_apply]
  change (((1 / (4 * Real.pi) : ℝ) : ℂ)) *
      (∫ _ : UnitSphere,
        (∑ α : Fin 3, star (errataFarFieldCoeff α northPole f) * errataFarFieldCoeff α northPole g)
        ∂sphereMeasure) = _
  rw [c0_mul_integral_sphere_const_complex]
  fin_cases f <;> fin_cases g <;>
    simp [errataFarFieldCoeff, errataRadTarget, Fin.sum_univ_three]

/-- Nullspace basis vector `![1, i]` of `errataBEM.radiationMatrix`. -/
def errataKerVec : Fin 2 → ℂ := ![1, Complex.I]

/-- Range/row-space basis vector `![1, -i]` of `errataBEM.radiationMatrix`. -/
def errataRanVec : Fin 2 → ℂ := ![1, -Complex.I]

/-- Orthonormal basis matrix `F ∈ ℂ^{2 × 1}` for `range errataBEM.radiationMatrix`. -/
noncomputable def errataOrthonormalF : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ (1 / Real.sqrt 2 : ℂ) * errataRanVec i

private lemma errataBEM_ker_and_range :
    LinearMap.ker errataBEM.radiationMatrix.mulVecLin = Submodule.span ℂ {errataKerVec} ∧
      LinearMap.range errataBEM.radiationMatrix.mulVecLin = Submodule.span ℂ {errataRanVec} := by
  rw [errataBEM_radiationMatrix_eq]
  constructor
  · ext u
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hu
      have h0 : u 0 + Complex.I * u 1 = 0 := by
        simpa [errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
      refine ⟨-Complex.I * u 1, ?_⟩
      ext i
      fin_cases i
      · simp [errataKerVec]
        linear_combination -h0
      · simp [errataKerVec]
        ring_nf
        simp [Complex.I_sq]
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;>
        simp [errataKerVec, errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          mul_left_comm]
  · ext w
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u 0 + Complex.I * u 1, ?_⟩
      ext i
      fin_cases i
      · simp [errataRanVec, errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [errataRanVec, errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring_nf
        simp [Complex.I_sq]
    · rintro ⟨c, rfl⟩
      refine ⟨![c, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [errataRanVec, errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          mul_comm]

private lemma errataBEM_submesh0_feasible :
    let x : errataBEM.mesh.triangles → ℝ := fun t ↦ if t.1 = {0, 1, 2} then 1 else 0
    let y : Fin 2 → ℝ := ![1, 0]
    let I : Fin 2 → ℂ := ![1 + Complex.I, 0]
    errataBEM.BaseMIPFeasible x y I 1 := by
  dsimp only
  refine ⟨isBinaryVec_iff.mpr fun t ↦ ?_, ?_, ?_, ?_, by simp⟩
  · by_cases ht : t.1 = {0, 1, 2} <;> simp [ht]
  · intro f
    rw [BEMDiscretization.basisIndicator_def]
    fin_cases f
    · change (1 : ℝ) = _
      symm
      refine Finset.prod_eq_one fun t _ ↦ ?_
      have ht_mem : t.1 ∈ ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))) := t.2
      rcases Finset.mem_insert.mp ht_mem with h1 | h2
      · simp [errataBEM, h1]
      · have hne : t.1 ≠ {0, 1, 2} := by
          rw [Finset.mem_singleton.mp h2]
          decide
        simp [errataBEM, hne]
    · change (0 : ℝ) = _
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨{1, 2, 3}, by decide⟩) ?_
      have hne : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
      simp [errataBEM, hne]
  · intro f hyf
    rw [errataBEM_Z_eq, errataBEM_excitation_eq]
    fin_cases f
    · simp [errataZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [Complex.ext_iff]
    · simp at hyf
  · intro f hyf
    fin_cases f
    · simp at hyf
    · rfl

/-- Counterexample for Lemma 2 (`main.tex` line 796): on `errataBEM`, `errataOrthonormalF` has
orthonormal columns spanning `range R`, yet the unconjugated transpose product `Fᵀ R F` equals `0`
(hence is not positive definite), whereas the Hermitian product `Fᴴ R F` is positive definite. -/
theorem errata_sec32_unconjugated_gram_zero :
    errataOrthonormalFᴴ * errataOrthonormalF = 1 ∧
      LinearMap.range errataOrthonormalF.mulVecLin =
        LinearMap.range errataBEM.radiationMatrix.mulVecLin ∧
      errataOrthonormalFᵀ * errataBEM.radiationMatrix * errataOrthonormalF = 0 ∧
      ¬ (errataOrthonormalFᵀ * errataBEM.radiationMatrix * errataOrthonormalF).PosDef ∧
      (errataOrthonormalFᴴ * errataBEM.radiationMatrix * errataOrthonormalF).PosDef := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hFF : errataOrthonormalFᴴ * errataOrthonormalF = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, errataOrthonormalF, errataRanVec]
    field_simp [hsqrt_ne]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -hsq2
  have hRange :
      LinearMap.range errataOrthonormalF.mulVecLin =
        LinearMap.range errataBEM.radiationMatrix.mulVecLin := by
    rw [errataBEM_ker_and_range.2]
    ext w
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨(1 / Real.sqrt 2 : ℂ) * v 0, ?_⟩
      ext k
      fin_cases k
      · simp [errataOrthonormalF, errataRanVec, Matrix.mulVec, dotProduct]
      · simp [errataOrthonormalF, errataRanVec, Matrix.mulVec, dotProduct]
        ring
    · rintro ⟨c, rfl⟩
      refine ⟨![(Real.sqrt 2 : ℂ) * c], ?_⟩
      ext k
      fin_cases k
      · simp [errataOrthonormalF, errataRanVec, Matrix.mulVec, dotProduct]
      · simp [errataOrthonormalF, errataRanVec, Matrix.mulVec, dotProduct]
        field_simp [hsqrt_ne]
  have hZero : errataOrthonormalFᵀ * errataBEM.radiationMatrix * errataOrthonormalF = 0 := by
    rw [errataBEM_radiationMatrix_eq]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, errataOrthonormalF, errataRanVec, errataRadTarget]
    field_simp [hsqrt_ne]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have hNotPD :
      ¬ (errataOrthonormalFᵀ * errataBEM.radiationMatrix * errataOrthonormalF).PosDef := by
    rw [hZero]
    intro hpd
    have hpos := hpd.re_dotProduct_pos (x := ![1]) (by simp)
    simp at hpos
  let twoMat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
  have hHermEq :
      errataOrthonormalFᴴ * errataBEM.radiationMatrix * errataOrthonormalF = twoMat := by
    rw [errataBEM_radiationMatrix_eq]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, errataOrthonormalF, errataRanVec, errataRadTarget,
      twoMat]
    field_simp [hsqrt_ne]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -2 * hsq2
  have hHermPD :
      (errataOrthonormalFᴴ * errataBEM.radiationMatrix * errataOrthonormalF).PosDef := by
    rw [hHermEq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i; fin_cases j; simp [twoMat]
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      have hpos : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hval : star x ⬝ᵥ (twoMat *ᵥ x) = ((2 * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, Pi.star_apply,
          twoMat, Matrix.of_apply, Matrix.cons_val_fin_one]
        rw [show star (x 0) * (2 * x 0) = 2 * (star (x 0) * x 0) by ring,
          Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hval, Complex.zero_lt_real]
      positivity
  exact ⟨hFF, hRange, hZero, hNotPD, hHermPD⟩

/-- Counterexample for Theorem 3 (`main.tex` lines 778–779): imposing unconjugated `u ⬝ᵥ I_∥ = 0`
for `u ∈ B_⊥` and `u ⬝ᵥ I_⊥ = 0` for `u ∈ B_∥` on `errataBEM` forces `I_∥ ∈ ker R` and collapses
the decomposed objective `Re(cᵀ I_∥)` to `0` for every feasible point, whereas the base-MIP
supremum is strictly positive. -/
theorem errata_sec32_unconjugated_decomposition_collapse :
    let c := errataBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)
    LinearMap.ker errataBEM.radiationMatrix.mulVecLin = Submodule.span ℂ {errataKerVec} ∧
      LinearMap.range errataBEM.radiationMatrix.mulVecLin = Submodule.span ℂ {errataRanVec} ∧
      (∀ (x : errataBEM.mesh.triangles → ℝ) (y : Fin 2 → ℝ) (I I_par I_perp : Fin 2 → ℂ) (z : ℂ),
        errataBEM.BaseMIPFeasible x y I z →
        I = I_par + I_perp →
        errataKerVec ⬝ᵥ I_par = 0 →
        errataRanVec ⬝ᵥ I_perp = 0 →
        I_par ∈ LinearMap.ker errataBEM.radiationMatrix.mulVecLin ∧ (c ⬝ᵥ I_par).re = 0) ∧
      0 < sSup (errataBEM.baseMIPObjSet c) := by
  dsimp only
  set c := errataBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)
  have hc_eq : c = errataKerVec := by
    ext f
    change errataBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) f = errataKerVec f
    rw [BEMDiscretization.dirFarField_apply]
    fin_cases f <;> simp [errataBEM, errataFarFieldCoeff, errataKerVec, Fin.sum_univ_three]
  refine ⟨errataBEM_ker_and_range.1, errataBEM_ker_and_range.2, ?_, ?_⟩
  · intro _ _ _ I_par _ _ _ _ hKerDot _
    have h0 : I_par 0 + Complex.I * I_par 1 = 0 := by
      simpa [errataKerVec, dotProduct, Fin.sum_univ_two] using hKerDot
    refine ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, errataBEM_radiationMatrix_eq]
      ext i
      fin_cases i
      · simpa [errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      · simp only [errataRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply]
        have h1 : -Complex.I * I_par 0 + 1 * I_par 1 =
            -Complex.I * (I_par 0 + Complex.I * I_par 1) := by
          ring_nf
          simp [Complex.I_sq]
        rw [h1, h0, mul_zero]
    · rw [hc_eq, hKerDot, Complex.zero_re]
  · have hMem : (1 : ℝ) ∈ errataBEM.baseMIPObjSet c := by
      rw [errataBEM.mem_baseMIPObjSet_iff]
      refine ⟨_, _, ![1 + Complex.I, 0], 1, errataBEM_submesh0_feasible, ?_⟩
      rw [hc_eq]
      simp [errataKerVec, dotProduct, Fin.sum_univ_two]
    exact lt_csSup_of_lt (errataBEM.baseMIPObjSet_bddAbove c) hMem (by norm_num)

/-- Three-triangle mesh on `Fin 5` used in `errataCorBEM`. -/
def errataCorMesh : TriangleMesh (Fin 5) where
  verts := Finset.univ
  triangles := {{0, 1, 4}, {1, 2, 4}, {2, 3, 4}}
  triangles_subset _ _ := Finset.subset_univ _
  card_eq_three := by decide

private def errataCorZTarget : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 4, 0], ![0, 0, 4]]

private def errataCorFarFieldCoeff : Fin 3 → UnitSphere → Fin 3 → ℂ :=
  ![fun _ ↦ ![1, 0, 0], fun _ ↦ ![0, 2, 0], fun _ ↦ ![0, 0, 2]]

/-- Genuine 3-basis full-rank `BEMDiscretization` with `Z = R = diag(1, 4, 4)` and excitation
`![1, 0, 0]`, witnessing why Corollary 2 (`main.tex` line 848) requires `c_ℳ^∥ = Fᵀ c_ℳ` rather
than untransposed `F c_ℳ`. -/
noncomputable def errataCorBEM : BEMDiscretization (Fin 5) (Fin 3) (Fin 3) where
  mesh := errataCorMesh
  surfaceMeasure := Measure.count
  basisSupp := ![{{0, 1, 4}}, {{1, 2, 4}}, {{2, 3, 4}}]
  basisSupp_subset f := by fin_cases f <;> decide
  basisField f x := if f = x then vec3 1 0 0 else 0
  basisField_integrable _ _ := Integrable.of_finite
  scatteredField g x := ![-(errataCorZTarget x g), 0, 0]
  scatteredField_integrable _ _ := Integrable.of_finite
  incidentField x := if x = 0 then ![1, 0, 0] else 0
  incidentField_integrable _ := Integrable.of_finite
  farFieldCoeff := errataCorFarFieldCoeff
  farFieldCoeff_continuous α := by
    fin_cases α <;> simpa [errataCorFarFieldCoeff] using continuous_const
  c0 := 1 / (4 * Real.pi)
  c0_pos := by positivity
  scattered_poynting I := by
    change (1 / (4 * Real.pi)) *
        (∫ _ : UnitSphere,
          (∑ α : Fin 3, ‖errataCorFarFieldCoeff α northPole ⬝ᵥ I‖ ^ 2) ∂sphereMeasure) = _
    rw [c0_mul_integral_sphere_const_real, integral_count_fin]
    simp [Fin.sum_univ_three, dotProduct, Complex.sq_norm, Complex.normSq_apply,
      errataCorFarFieldCoeff, errataCorZTarget]
    ring
  submatrix_isUnit T' _ := by
    have hMat :
        (Matrix.of fun f g : Fin 3 ↦
            -∫ x : Fin 3,
              realVecDotComplex (if f = x then vec3 1 0 0 else 0)
                ![-(errataCorZTarget x g), 0, 0] ∂Measure.count) =
          errataCorZTarget := by
      ext f g
      rw [Matrix.of_apply, integral_count_fin]
      fin_cases f <;> fin_cases g <;>
        simp [Fin.sum_univ_three, realVecDotComplex_apply, errataCorZTarget]
    rw [hMat]
    refine isUnit_submatrix_of_quadForm_ne_zero errataCorZTarget ?_ _
    intro I hI h0
    apply hI
    have hre : (star I ⬝ᵥ (errataCorZTarget *ᵥ I)).re =
        (I 0).re ^ 2 + (I 0).im ^ 2 + 4 * ((I 1).re ^ 2 + (I 1).im ^ 2) +
          4 * ((I 2).re ^ 2 + (I 2).im ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, errataCorZTarget]
      ring
    have hre0 : (I 0).re ^ 2 + (I 0).im ^ 2 + 4 * ((I 1).re ^ 2 + (I 1).im ^ 2) +
        4 * ((I 2).re ^ 2 + (I 2).im ^ 2) = 0 := by
      rw [← hre, h0, Complex.zero_re]
    have hn : ∀ j : Fin 3, 0 ≤ (I j).re ^ 2 ∧ 0 ≤ (I j).im ^ 2 :=
      fun j ↦ ⟨sq_nonneg _, sq_nonneg _⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
      exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero (by nlinarith [hn 0, hn 1, hn 2])

private lemma errataCorBEM_Z_eq : errataCorBEM.Z = errataCorZTarget := by
  ext f g
  rw [BEMDiscretization.Z_apply]
  change -∫ x : Fin 3, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;> fin_cases g <;>
    simp [errataCorBEM, errataCorZTarget, Fin.sum_univ_three, realVecDotComplex_apply]

private lemma errataCorBEM_excitation_eq : errataCorBEM.excitation = ![1, 0, 0] := by
  ext f
  rw [BEMDiscretization.excitation_apply]
  change ∫ x : Fin 3, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;>
    simp [errataCorBEM, Fin.sum_univ_three, realVecDotComplex_apply]

private lemma errataCorBEM_radiationMatrix_eq :
    errataCorBEM.radiationMatrix = errataCorZTarget := by
  ext f g
  rw [BEMDiscretization.radiationMatrix_apply]
  change (((1 / (4 * Real.pi) : ℝ) : ℂ)) *
      (∫ _ : UnitSphere,
        (∑ α : Fin 3,
          star (errataCorFarFieldCoeff α northPole f) * errataCorFarFieldCoeff α northPole g)
        ∂sphereMeasure) = _
  rw [c0_mul_integral_sphere_const_complex]
  have h22 : (starRingEnd ℂ) 2 * 2 = 4 := by simp [map_ofNat]; norm_num
  fin_cases f <;> fin_cases g <;>
    simp [errataCorFarFieldCoeff, errataCorZTarget, Fin.sum_univ_three, h22]

/-- 3-cycle orthonormal basis matrix `F ∈ ℂ^{3 × 3}` (`F ≠ Fᵀ`) for `range errataCorBEM.R`. -/
def errataCorCycleF : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- Counterexample for Corollary 2 (`main.tex` line 848): on the full-rank 3-basis discretization
`errataCorBEM`, `errataCorCycleF` has orthonormal columns spanning `range R` and every feasible
solution has input power `≤ 1`, yet defining `c_lit = F *ᵥ c` without transpose yields a putative
bound of `1 / 2 < 1`, violating both the feasible pointwise and `sSup` bounds of Corollary 2. -/
theorem errata_sec32_cor_dual_bound_untransposed_F :
    let c := errataCorBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)
    let c_lit := errataCorCycleF *ᵥ c
    let R_par := errataCorBEM.reducedRadiation errataCorCycleF
    errataCorCycleFᴴ * errataCorCycleF = 1 ∧
      LinearMap.range errataCorCycleF.mulVecLin =
        LinearMap.range errataCorBEM.radiationMatrix.mulVecLin ∧
      (∀ x y I z, errataCorBEM.BaseMIPFeasible x y I z →
        (star (z • errataCorBEM.excitation) ⬝ᵥ I).re ≤ 1) ∧
      (∃ x y I z, errataCorBEM.BaseMIPFeasible x y I z ∧
        ¬ ((c ⬝ᵥ I).re ≤ Real.sqrt (‖c_lit ⬝ᵥ (R_par⁻¹ *ᵥ star c_lit)‖ * 1))) ∧
      ¬ (sSup (errataCorBEM.baseMIPObjSet c) ≤
        Real.sqrt (‖c_lit ⬝ᵥ (R_par⁻¹ *ᵥ star c_lit)‖ * 1)) := by
  dsimp only
  set c := errataCorBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)
  set c_lit := errataCorCycleF *ᵥ c
  set R_par := errataCorBEM.reducedRadiation errataCorCycleF
  have hOrth : errataCorCycleFᴴ * errataCorCycleF = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, errataCorCycleF]
  have hSpan : LinearMap.range errataCorCycleF.mulVecLin =
      LinearMap.range errataCorBEM.radiationMatrix.mulVecLin := by
    rw [errataCorBEM_radiationMatrix_eq]
    refine le_antisymm (fun w _ ↦ ?_) (fun w _ ↦ ?_)
    · refine ⟨![w 0, w 1 / 4, w 2 / 4], ?_⟩
      ext i
      fin_cases i <;>
        simp [errataCorZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · refine ⟨![w 1, w 2, w 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [errataCorCycleF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hInputAll : ∀ x y I z, errataCorBEM.BaseMIPFeasible x y I z →
      (star (z • errataCorBEM.excitation) ⬝ᵥ I).re ≤ 1 := by
    intro x y I z hBase
    rw [errataCorBEM_excitation_eq]
    have hy01 := (hBase.y_eq_prod 0) ▸ errataCorBEM.basisIndicator_binary_or x hBase.x_binary 0
    rcases hy01 with h0 | h1
    · have hI0 := hBase.inactive_zero 0 h0
      simp [dotProduct, Fin.sum_univ_three, hI0]
    · have hact := hBase.active_eq 0 h1
      rw [errataCorBEM_Z_eq, errataCorBEM_excitation_eq] at hact
      have hI0 : I 0 = z := by
        simpa [errataCorZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hact
      have hval : (star (z • ![(1 : ℂ), 0, 0]) ⬝ᵥ I).re = ‖z‖ ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, star_zero, zero_mul, add_zero,
          hI0]
        rw [Complex.star_def, Complex.conj_mul']
        norm_cast
      rw [hval]
      nlinarith [norm_nonneg z, hBase.norm_z_le_one]
  have hc_eq : c = ![1, 0, 0] := by
    ext f
    change errataCorBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) f = _
    rw [BEMDiscretization.dirFarField_apply]
    fin_cases f <;> simp [errataCorBEM, errataCorFarFieldCoeff, Fin.sum_univ_three]
  have hclit_eq : c_lit = ![0, 1, 0] := by
    change errataCorCycleF *ᵥ c = _
    rw [hc_eq]
    ext i
    fin_cases i <;> simp [errataCorCycleF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let invTarget : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1 / 4, 0, 0], ![0, 1 / 4, 0], ![0, 0, 1]]
  have hRpar_inv : R_par⁻¹ = invTarget := by
    apply Matrix.inv_eq_right_inv
    change errataCorBEM.reducedRadiation errataCorCycleF * invTarget = 1
    rw [BEMDiscretization.reducedRadiation_def, errataCorBEM_radiationMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, errataCorCycleF, errataCorZTarget, invTarget]
  have hBoundHalf : Real.sqrt (‖c_lit ⬝ᵥ (R_par⁻¹ *ᵥ star c_lit)‖ * 1) = 1 / 2 := by
    rw [hclit_eq, hRpar_inv]
    have hdot : (![(0 : ℂ), 1, 0] ⬝ᵥ (invTarget *ᵥ star ![(0 : ℂ), 1, 0])) = (1 / 4 : ℂ) := by
      simp [invTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hdot, mul_one, show ‖(1 / 4 : ℂ)‖ = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  let x1 : errataCorBEM.mesh.triangles → ℝ := fun _ ↦ 1
  let y1 : Fin 3 → ℝ := fun _ ↦ 1
  let I1 : Fin 3 → ℂ := ![1, 0, 0]
  have hFeas1 : errataCorBEM.BaseMIPFeasible x1 y1 I1 1 := by
    refine ⟨isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl, ?_, ?_,
      fun _ h ↦ by norm_num [y1] at h, by simp⟩
    · intro f
      rw [BEMDiscretization.basisIndicator_def]
      symm
      exact Finset.prod_eq_one fun _ _ ↦ by simp [x1]
    · intro f _
      rw [errataCorBEM_Z_eq, errataCorBEM_excitation_eq]
      fin_cases f <;>
        simp [I1, errataCorZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hObj1 : (c ⬝ᵥ I1).re = 1 := by
    rw [hc_eq]
    simp [I1, dotProduct, Fin.sum_univ_three]
  have hMem1 : (1 : ℝ) ∈ errataCorBEM.baseMIPObjSet c :=
    errataCorBEM.mem_baseMIPObjSet_iff.mpr ⟨x1, y1, I1, 1, hFeas1, hObj1.symm⟩
  have hSupGe1 : 1 ≤ sSup (errataCorBEM.baseMIPObjSet c) :=
    le_csSup (errataCorBEM.baseMIPObjSet_bddAbove c) hMem1
  refine ⟨hOrth, hSpan, hInputAll, ⟨x1, y1, I1, 1, hFeas1, ?_⟩, ?_⟩
  · rw [hObj1, hBoundHalf]
    norm_num
  · rw [hBoundHalf]
    linarith

/-- Counterexample for Theorems 4 & 5 (`main.tex` lines 1100–1108, 1189–1197): on `errataBEM`,
`(x, y, I = 0, z = 0)` is integer-feasible simultaneously with valid rectangular and wedge
auxiliary constraints `(J, a, b, u)`, yet `c_feed ⬝ᵥ 0 = 0` and `(inputImpedance V_in 0 c_feed 0)`
violates the positive lower resistance bound `R_min`. -/
theorem errata_sec42_z_zero_feed_zero :
    ∃ (x : errataBEM.mesh.triangles → ℝ) (y : Fin 2 → ℝ) (J : Fin 2 → ℂ) (a b u : ℝ),
      let c_feed : Fin 2 → ℂ := ![1, 0]
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ 2 ∧
        errataBEM.BaseMIPFeasible x y 0 0 ∧
        ImpedanceRectConstraints errataBEM 2 (1 / 2) 2 (-2) 2 c_feed y J a b ∧
        ImpedanceWedgeConstraints errataBEM 2 (1 / 2) 2 (-2) 2 c_feed y J a b u ∧
        c_feed ⬝ᵥ (0 : Fin 2 → ℂ) = 0 ∧
        ¬ ((1 / 2 : ℝ) ≤ (inputImpedance 2 0 c_feed 0).re) ∧
        ¬ ImpedanceBounds 2 (1 / 2) 2 (-2) 2 0 c_feed 0 := by
  let x : errataBEM.mesh.triangles → ℝ := fun t ↦ if t.1 = {0, 1, 2} then 1 else 0
  let y : Fin 2 → ℝ := ![1, 0]
  let J : Fin 2 → ℂ := ![1, 0]
  have hBase1 : errataBEM.BaseMIPFeasible x y ![1 + Complex.I, 0] 1 := errataBEM_submesh0_feasible
  have hBase0 : errataBEM.BaseMIPFeasible x y 0 0 :=
    ⟨hBase1.x_binary, hBase1.y_eq_prod, fun _ _ ↦ by simp, fun _ _ ↦ rfl, by simp⟩
  have hActJ : ∀ f : Fin 2, y f = 1 →
      (errataBEM.Z *ᵥ J) f =
        (((1 / 2 : ℝ) : ℂ) + Complex.I * ((-1 / 2 : ℝ) : ℂ)) * errataBEM.excitation f := by
    intro f hyf
    rw [errataBEM_Z_eq, errataBEM_excitation_eq]
    fin_cases f
    · simp [J, errataZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [Complex.ext_iff]
    · simp [y] at hyf
  have hInactJ : ∀ f : Fin 2, y f = 0 → J f = 0 := by
    intro f hyf
    fin_cases f
    · simp [y] at hyf
    · rfl
  refine ⟨x, y, J, 1 / 2, -1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    hBase0, ?_, ?_, by simp, ?_, ?_⟩
  · rw [impedanceRectConstraints_iff]
    refine ⟨hActJ, hInactJ, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · simp [J, dotProduct, Fin.sum_univ_two]
    · simp [J, dotProduct, Fin.sum_univ_two]
  · rw [impedanceWedgeConstraints_iff]
    refine ⟨Or.inl rfl, hActJ, hInactJ, fun h ↦ by norm_num at h,
      fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [J, dotProduct, Fin.sum_univ_two]
    · simp [J, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [J, dotProduct, Fin.sum_univ_two]
    · simp [J, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [J, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [inputImpedance_apply]
  · rw [impedanceBounds_iff]
    intro h
    exact h.1 (by simp)

/-- Counterexample for Theorem 4 converse (`main.tex` line 1153): at `z = -1` (`‖z‖ = 1`),
setting `w_lit = 1 / (c_feed ⬝ᵥ I)` and `J_lit = w_lit • I` without the `z` factor violates the
active BEM equation `(Z *ᵥ J_lit)_0 = w_lit * excitation_0` and `ImpedanceRectConstraints`. -/
theorem errata_sec42_converse_unscaled_fails_at_neg_one :
    ∃ (x : errataBEM.mesh.triangles → ℝ) (y : Fin 2 → ℝ) (I : Fin 2 → ℂ),
      let c_feed : Fin 2 → ℂ := ![1, 0]
      let z : ℂ := -1
      let w_lit : ℂ := 1 / (c_feed ⬝ᵥ I)
      let J_lit : Fin 2 → ℂ := w_lit • I
      ‖z‖ = 1 ∧
        errataBEM.BaseMIPFeasible x y I z ∧
        ImpedanceBounds 2 (1 / 2) 2 (-2) 2 z c_feed I ∧
        y 0 = 1 ∧
        (errataBEM.Z *ᵥ J_lit) 0 ≠ w_lit * errataBEM.excitation 0 ∧
        ¬ ImpedanceRectConstraints errataBEM 2 (1 / 2) 2 (-2) 2 c_feed y J_lit w_lit.re
            w_lit.im := by
  let x : errataBEM.mesh.triangles → ℝ := fun t ↦ if t.1 = {0, 1, 2} then 1 else 0
  let y : Fin 2 → ℝ := ![1, 0]
  let I : Fin 2 → ℂ := ![-1 - Complex.I, 0]
  have hBase1 : errataBEM.BaseMIPFeasible x y ![1 + Complex.I, 0] 1 := errataBEM_submesh0_feasible
  have hBaseNeg : errataBEM.BaseMIPFeasible x y I (-1) := by
    refine ⟨hBase1.x_binary, hBase1.y_eq_prod, ?_, ?_, by simp⟩
    · intro f hyf
      rw [errataBEM_Z_eq, errataBEM_excitation_eq]
      fin_cases f
      · simp [I, errataZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num [Complex.ext_iff]
      · simp [y] at hyf
    · intro f hyf
      fin_cases f
      · simp [y] at hyf
      · rfl
  refine ⟨x, y, I, ?_⟩
  dsimp only
  have hFeed : (![(1 : ℂ), 0] ⬝ᵥ I) = -1 - Complex.I := by
    simp [I, dotProduct, Fin.sum_univ_two]
  have hFeed_ne : (![(1 : ℂ), 0] ⬝ᵥ I) ≠ 0 := by
    rw [hFeed]
    intro h0
    have hre : (-1 - Complex.I).re = 0 := by rw [h0, Complex.zero_re]
    simp at hre
  have hZin : inputImpedance 2 (-1) ![(1 : ℂ), 0] I = 1 - Complex.I := by
    rw [inputImpedance_apply, div_eq_iff hFeed_ne, hFeed]
    norm_num [Complex.ext_iff]
  have hBounds : ImpedanceBounds 2 (1 / 2) 2 (-2) 2 (-1) ![(1 : ℂ), 0] I := by
    rw [impedanceBounds_iff, hZin]
    refine ⟨hFeed_ne, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
  have hJlit : ((1 / (![(1 : ℂ), 0] ⬝ᵥ I)) • I) = ![1, 0] := by
    ext f
    fin_cases f
    · simp [I, hFeed, one_div, inv_mul_cancel₀ (by
        intro h0
        have := congrArg Complex.re h0
        simp at this : (-1 - Complex.I) ≠ 0)]
    · simp [I]
  have hNeAct :
      (errataBEM.Z *ᵥ ((1 / (![(1 : ℂ), 0] ⬝ᵥ I)) • I)) 0 ≠
        (1 / (![(1 : ℂ), 0] ⬝ᵥ I)) * errataBEM.excitation 0 := by
    rw [hJlit, errataBEM_Z_eq, errataBEM_excitation_eq]
    have hLHS : (errataZTarget *ᵥ ![(1 : ℂ), 0]) 0 = 1 - Complex.I := by
      simp [errataZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hRHS : (1 / (![(1 : ℂ), 0] ⬝ᵥ I)) * (![(2 : ℂ), 0] 0) = -1 + Complex.I := by
      simp only [Matrix.cons_val_zero]
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hFeed_ne, hFeed]
      norm_num [Complex.ext_iff]
    rw [hLHS, hRHS]
    intro hEq
    have hre := congrArg Complex.re hEq
    simp at hre
    norm_num at hre
  refine ⟨by simp, hBaseNeg, hBounds, rfl, hNeAct, ?_⟩
  rw [impedanceRectConstraints_iff]
  rintro ⟨hAct, _⟩
  have h1 := hAct 0 rfl
  have hw_decomp :
      (((1 / (![(1 : ℂ), 0] ⬝ᵥ I)).re : ℂ) +
        Complex.I * ((1 / (![(1 : ℂ), 0] ⬝ᵥ I)).im : ℂ)) =
        1 / (![(1 : ℂ), 0] ⬝ᵥ I) := by
    rw [mul_comm Complex.I _, Complex.re_add_im]
  rw [hw_decomp] at h1
  exact hNeAct h1

/-- Counterexamples for Section 3.1 (`main.tex` lines 587 & 662): (1) at `μ₀ = 2, ε₀ = 1/2`,
`1 / √(μ₀ ε₀) ≠ 1 / (μ₀ √(μ₀ / ε₀))`; (2) on `errataBEM`, negating `excitation` reverses the sign
of `Re((z • V)ᴴ I)` and breaks the radiated-power identity `Iᴴ R I = Re((z • V)ᴴ I)` at a nonzero
radiating solution. -/
theorem errata_sec31_speed_of_light_and_excitation_sign :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧
      1 / Real.sqrt (2 * (1 / 2 : ℝ)) ≠ 1 / (2 * Real.sqrt (2 / (1 / 2 : ℝ))) ∧
      ∃ (x : errataBEM.mesh.triangles → ℝ) (y : Fin 2 → ℝ) (I : Fin 2 → ℂ) (z : ℂ),
        errataBEM.BaseMIPFeasible x y I z ∧
          0 < (star I ⬝ᵥ (errataBEM.radiationMatrix *ᵥ I)).re ∧
          (star I ⬝ᵥ (errataBEM.radiationMatrix *ᵥ I)).re =
            (star (z • errataBEM.excitation) ⬝ᵥ I).re ∧
          (star I ⬝ᵥ (errataBEM.radiationMatrix *ᵥ I)).re ≠
            (star (z • (-errataBEM.excitation)) ⬝ᵥ I).re := by
  have hSpeed : 1 / Real.sqrt (2 * (1 / 2 : ℝ)) ≠ 1 / (2 * Real.sqrt (2 / (1 / 2 : ℝ))) := by
    have h4 : Real.sqrt (2 / (1 / 2 : ℝ)) = 2 := by
      rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.sqrt_one, h4]
    norm_num
  refine ⟨by norm_num, by norm_num, hSpeed, _, _, ![1 + Complex.I, 0], 1,
    errataBEM_submesh0_feasible, ?_, ?_, ?_⟩
  · rw [errataBEM_radiationMatrix_eq]
    simp [errataRadTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · rw [errataBEM_radiationMatrix_eq, errataBEM_excitation_eq]
    simp [errataRadTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  · rw [errataBEM_radiationMatrix_eq, errataBEM_excitation_eq]
    simp [errataRadTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num

/-! ### Section 2: Concrete 4-Triangle 3D Planar Patch Antenna and Joint Non-Vacuity -/

/-- Planar 3D coordinates of the 5 vertices of the 4-triangle square patch mesh suspended at
positive height `z = 1` above the `z = 0` ground plane. -/
def patchVertexCoord : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 (-1) (-1) 1, vec3 1 (-1) 1, vec3 1 1 1, vec3 (-1) 1 1, vec3 0 0 1]

/-- First triangle `{0, 1, 4}` of the square star mesh on `Fin 5` sharing center vertex `4`. -/
def patchTri0 : Finset (Fin 5) := {0, 1, 4}

/-- Second triangle `{1, 2, 4}` of the square star mesh. -/
def patchTri1 : Finset (Fin 5) := {1, 2, 4}

/-- Third triangle `{2, 3, 4}` of the square star mesh. -/
def patchTri2 : Finset (Fin 5) := {2, 3, 4}

/-- Fourth triangle `{3, 0, 4}` of the square star mesh. -/
def patchTri3 : Finset (Fin 5) := {3, 0, 4}

/-- Concrete 4-triangle square star mesh on `Fin 5`. -/
def patchStarMesh : TriangleMesh (Fin 5) where
  verts := Finset.univ
  triangles := {patchTri0, patchTri1, patchTri2, patchTri3}
  triangles_subset _ _ := Finset.subset_univ _
  card_eq_three := by decide

private def patchBasisField : Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![![vec3 1 0 0, vec3 1 0 0, 0, 0],
    ![0, vec3 0 1 0, vec3 0 1 0, 0],
    ![0, 0, vec3 1 0 0, vec3 (-1) 0 0]]

private def patchZTarget : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1 - 2 * Complex.I, 0, 0], ![0, 1 - 2 * Complex.I, 0], ![0, 0, -2 * Complex.I]]

private def patchRadTarget : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

private def patchGramTarget : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![2, 0, 0], ![0, 2, 0], ![0, 0, 2]]

private def patchFarFieldCoeff : Fin 3 → UnitSphere → Fin 3 → ℂ :=
  ![fun _ ↦ ![1, 0, 0], fun _ ↦ ![0, 1, 0], fun _ ↦ ![0, 0, 0]]

private def patchScatteredField (g : Fin 3) (x : Fin 4) (α : Fin 3) : ℂ :=
  match x with
  | 0 => if α = 0 ∧ g = 0 then -(1 - 2 * Complex.I) else 0
  | 1 => if α = 1 ∧ g = 1 then -(1 - 2 * Complex.I) else 0
  | 2 => 0
  | 3 => if α = 0 ∧ g = 2 then -2 * Complex.I else 0

/-- Concrete 4-triangle 3D planar patch antenna `BEMDiscretization` with 3 multi-triangle
edge-supported tangential current basis functions, positive-definite surface Gram matrix `2 • I`,
co-polar (`x`) and cross-polar (`y`) radiating modes, an anti-symmetric non-radiating dark mode in
`ker R`, lossless reactive impedance `Z = R - i G`, and delta-gap port excitation `![5, 0, 0]`. -/
noncomputable def patchAntennaBEM : BEMDiscretization (Fin 5) (Fin 3) (Fin 4) where
  mesh := patchStarMesh
  surfaceMeasure := Measure.count
  basisSupp := ![{patchTri0, patchTri1}, {patchTri1, patchTri2}, {patchTri2, patchTri3}]
  basisSupp_subset f := by fin_cases f <;> decide
  basisField := patchBasisField
  basisField_integrable _ _ := Integrable.of_finite
  scatteredField := patchScatteredField
  scatteredField_integrable _ _ := Integrable.of_finite
  incidentField x α := if x = 0 ∧ α = 0 then 5 else 0
  incidentField_integrable _ := Integrable.of_finite
  farFieldCoeff := patchFarFieldCoeff
  farFieldCoeff_continuous α := by
    fin_cases α <;> simpa [patchFarFieldCoeff] using continuous_const
  c0 := 1 / (4 * Real.pi)
  c0_pos := by positivity
  scattered_poynting I := by
    change (1 / (4 * Real.pi)) *
        (∫ _ : UnitSphere,
          (∑ α : Fin 3, ‖patchFarFieldCoeff α northPole ⬝ᵥ I‖ ^ 2) ∂sphereMeasure) = _
    rw [c0_mul_integral_sphere_const_real, integral_count_fin]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, dotProduct, Complex.sq_norm,
      Complex.normSq_apply, patchFarFieldCoeff, patchBasisField, patchScatteredField]
    ring
  submatrix_isUnit T' _ := by
    have hMat :
        (Matrix.of fun f g : Fin 3 ↦
            -∫ x : Fin 4,
              realVecDotComplex (patchBasisField f x) (patchScatteredField g x)
                ∂Measure.count) =
          patchZTarget := by
      ext f g
      rw [Matrix.of_apply, integral_count_fin]
      fin_cases f <;> fin_cases g <;>
        simp [patchBasisField, patchScatteredField, patchZTarget, Fin.sum_univ_four,
          realVecDotComplex_apply, Fin.sum_univ_three]
    rw [hMat]
    refine isUnit_submatrix_of_im_quadForm_ne_zero patchZTarget ?_ _
    intro I hI
    have hIm_eq :
        (star I ⬝ᵥ (patchZTarget *ᵥ I)).im =
          -2 * ((I 0).re ^ 2 + (I 0).im ^ 2 + (I 1).re ^ 2 + (I 1).im ^ 2 +
            (I 2).re ^ 2 + (I 2).im ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, patchZTarget]
      ring
    rw [hIm_eq]
    intro h0
    apply hI
    have hn : ∀ j : Fin 3, 0 ≤ (I j).re ^ 2 ∧ 0 ≤ (I j).im ^ 2 :=
      fun j ↦ ⟨sq_nonneg _, sq_nonneg _⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
      exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero (by nlinarith [hn 0, hn 1, hn 2])

private lemma patchAntennaBEM_Z_eq : patchAntennaBEM.Z = patchZTarget := by
  ext f g
  rw [BEMDiscretization.Z_apply]
  change -∫ x : Fin 4, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;> fin_cases g <;>
    simp [patchAntennaBEM, patchBasisField, patchScatteredField, patchZTarget, Fin.sum_univ_four,
      realVecDotComplex_apply, Fin.sum_univ_three]

private lemma patchAntennaBEM_excitation_eq : patchAntennaBEM.excitation = ![5, 0, 0] := by
  ext f
  rw [BEMDiscretization.excitation_apply]
  change ∫ x : Fin 4, _ ∂Measure.count = _
  rw [integral_count_fin]
  fin_cases f <;>
    simp [patchAntennaBEM, patchBasisField, realVecDotComplex_apply, Fin.sum_univ_three]

private lemma patchAntennaBEM_radiationMatrix_eq :
    patchAntennaBEM.radiationMatrix = patchRadTarget := by
  ext f g
  rw [BEMDiscretization.radiationMatrix_apply]
  change (((1 / (4 * Real.pi) : ℝ) : ℂ)) *
      (∫ _ : UnitSphere,
        (∑ α : Fin 3, star (patchFarFieldCoeff α northPole f) * patchFarFieldCoeff α northPole g)
        ∂sphereMeasure) = _
  rw [c0_mul_integral_sphere_const_complex]
  fin_cases f <;> fin_cases g <;>
    simp [patchFarFieldCoeff, patchRadTarget, Fin.sum_univ_three]

private lemma patchAntennaBEM_surfaceGram_eq :
    patchAntennaBEM.surfaceGram = patchGramTarget := by
  ext f g
  rw [BEMDiscretization.surfaceGram_apply]
  change ((∫ x : Fin 4, _ ∂Measure.count : ℝ) : ℂ) = _
  rw [integral_count_fin]
  fin_cases f <;> fin_cases g <;>
    simp only [patchAntennaBEM, patchBasisField, patchGramTarget, Fin.sum_univ_four, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, inner_zero_left, inner_zero_right, inner_vec3] <;>
    norm_num

/-- Strict separation of the physics-informed energy-conservation cut on `patchAntennaBEM`: every
basis function has 2-triangle support, every integer-feasible solution satisfies
`Re(Iᴴ R I) ≤ 5`, yet the McCormick fractional point `x ≡ 1/2, y ≡ 1/2, I = ![10, 0, 0], z = 1`
is relaxed-feasible and radiates `Re(Iᴴ R I) = 100 > 50 > 5`. -/
theorem patchAntennaBEM_fractional_energy_cut_separation :
    (∀ f : Fin 3, (patchAntennaBEM.basisSupp f).card = 2) ∧
      (∀ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ),
        patchAntennaBEM.BaseMIPFeasible x y I z →
          (star I ⬝ᵥ (patchAntennaBEM.radiationMatrix *ᵥ I)).re ≤ 5) ∧
      ∃ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ),
        patchAntennaBEM.BaseMIPRelaxedFeasible x y I z ∧
          50 < (star I ⬝ᵥ (patchAntennaBEM.radiationMatrix *ᵥ I)).re := by
  have hCard : ∀ f : Fin 3, (patchAntennaBEM.basisSupp f).card = 2 := by
    intro f
    fin_cases f <;> decide
  refine ⟨hCard, ?_, ?_⟩
  · intro x y I z hBase
    have hy01 : ∀ f : Fin 3, y f = 0 ∨ y f = 1 :=
      fun f ↦ (hBase.y_eq_prod f) ▸ patchAntennaBEM.basisIndicator_binary_or x hBase.x_binary f
    have hI1 : I 1 = 0 := by
      rcases hy01 1 with h0 | h1
      · exact hBase.inactive_zero 1 h0
      · have hact := hBase.active_eq 1 h1
        rw [patchAntennaBEM_Z_eq, patchAntennaBEM_excitation_eq] at hact
        have hmul : (1 - 2 * Complex.I) * I 1 = 0 := by
          simpa [patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hact
        exact (mul_eq_zero.mp hmul).resolve_left (by
          intro hc; have := congrArg Complex.re hc; simp at this)
    have hNorm0 : ‖I 0‖ ^ 2 ≤ 5 := by
      rcases hy01 0 with h0 | h1
      · rw [hBase.inactive_zero 0 h0]
        norm_num
      · have hact := hBase.active_eq 0 h1
        rw [patchAntennaBEM_Z_eq, patchAntennaBEM_excitation_eq] at hact
        have hmul : (1 - 2 * Complex.I) * I 0 = 5 * z := by
          simpa [patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hact
        have hnsq := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hmul
        have h5 : ‖(1 - 2 * Complex.I : ℂ)‖ ^ 2 = 5 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          norm_num
        rw [norm_mul, mul_pow, h5, norm_mul, mul_pow,
          show ‖(5 : ℂ)‖ ^ 2 = (25 : ℝ) by norm_num] at hnsq
        have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hBase.norm_z_le_one]
        nlinarith
    have hRad : (star I ⬝ᵥ (patchAntennaBEM.radiationMatrix *ᵥ I)).re = ‖I 0‖ ^ 2 := by
      rw [patchAntennaBEM_radiationMatrix_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Pi.star_apply,
        patchRadTarget, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hI1, star_zero, mul_zero,
        zero_mul, add_zero, one_mul]
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    linarith
  · refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, ![10, 0, 0], 1, ?_, ?_⟩
    · refine ⟨isUnitIntervalVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
        isUnitIntervalVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ _ _ ↦ le_rfl, ?_, fun _ h ↦ by norm_num at h, fun _ h ↦ by norm_num at h, by simp⟩
      intro f
      have hsub : patchAntennaBEM.basisSupp f ⊆ patchAntennaBEM.mesh.triangles :=
        patchAntennaBEM.basisSupp_subset f
      have hsum :
          (∑ t : patchAntennaBEM.mesh.triangles,
              if (t : Finset (Fin 5)) ∈ patchAntennaBEM.basisSupp f then
                (1 / 2 : ℝ) - 1
              else 0) = -1 := by
        have hflt :
            (Finset.univ.filter fun t : patchAntennaBEM.mesh.triangles ↦
                (t : Finset (Fin 5)) ∈ patchAntennaBEM.basisSupp f).card = 2 := by
          have hbij :
              ((Finset.univ.filter fun t : patchAntennaBEM.mesh.triangles ↦
                (t : Finset (Fin 5)) ∈ patchAntennaBEM.basisSupp f).map
                  ⟨Subtype.val, Subtype.val_injective⟩) =
                patchAntennaBEM.basisSupp f := by
            ext u
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨t, htu, heq⟩ ↦ heq ▸ htu, fun hu ↦ ⟨⟨u, hsub hu⟩, hu, rfl⟩⟩
          simpa [Finset.card_map] using congrArg Finset.card hbij |>.trans (hCard f)
        rw [← Finset.sum_filter, Finset.sum_const, hflt]
        norm_num
      linarith
    · rw [patchAntennaBEM_radiationMatrix_eq]
      simp [patchRadTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      norm_num

/-- Joint non-vacuity of the 4-triangle 3D planar patch antenna model `patchAntennaBEM`:
simultaneously verifies positive triangle areas, 2-triangle basis supports, positive-definite
surface Gram matrix, lossless reactive impedance decomposition, simultaneously nontrivial
radiating and dark current subspaces, active co-polar and cross-polar radiation channels, delta-gap
port excitation, positive base-MIP supremum, and joint satisfaction of `BaseMIPFeasible`,
`DecomposedMIPFeasible`, `LinearPolMIPFeasible`, `IsPureLinearPolarized` (`ε = 1 / 100`),
`ImpedanceBounds`, `ImpedanceRectConstraints`, and `ImpedanceWedgeConstraints`. -/
theorem patchAntennaBEM_joint_nonvacuity :
    patchAntennaBEM.mesh.triangles.card = 4 ∧
      (∀ i : Fin 5, (patchVertexCoord i).ofLp 2 = 1) ∧
      (∀ s : Fin 4, 0 < patchAntennaBEM.surfaceMeasure.real {s}) ∧
      (∀ f : Fin 3, (patchAntennaBEM.basisSupp f).card = 2) ∧
      patchAntennaBEM.surfaceGram.PosDef ∧
      patchAntennaBEM.Z =
        patchAntennaBEM.radiationMatrix - Complex.I • patchAntennaBEM.surfaceGram ∧
      LinearMap.range patchAntennaBEM.radiationMatrix.mulVecLin ≠ ⊥ ∧
      LinearMap.ker patchAntennaBEM.radiationMatrix.mulVecLin ≠ ⊥ ∧
      realVecDotComplex (vec3 0 1 0)
          (patchAntennaBEM.farFieldVec ![0, 1, 0] (radialUnit 0 0)) = 1 ∧
      patchAntennaBEM.excitation = (5 : ℂ) • star (![(1 : ℂ), 0, 0]) ∧
      0 < sSup (patchAntennaBEM.baseMIPObjSet
        (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0))) ∧
      ∃ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ)
        (J_r : Fin 3 → ℂ) (a_r b_r : ℝ) (J_w : Fin 3 → ℂ) (a_w b_w u_w : ℝ),
        z ≠ 0 ∧
          patchAntennaBEM.BaseMIPFeasible x y I z ∧
          patchAntennaBEM.DecomposedMIPFeasible (![![1, 0, 0], ![0, 1, 0]]) (![![0, 0, 1]])
            x y I I 0 z ∧
          LinearPolMIPFeasible patchAntennaBEM (vec3 1 0 0) (vec3 0 1 0) (radialUnit 0 0)
            (1 / 100) x y I z ∧
          IsPureLinearPolarized (vec3 1 0 0) (vec3 0 1 0) (1 / 100)
            (patchAntennaBEM.farFieldVec I) (radialUnit 0 0) ∧
          ImpedanceBounds 5 (1 / 2) 2 (-3) 3 z (![(1 : ℂ), 0, 0]) I ∧
          ImpedanceRectConstraints patchAntennaBEM 5 (1 / 2) 2 (-3) 3 (![(1 : ℂ), 0, 0]) y J_r
            a_r b_r ∧
          ImpedanceWedgeConstraints patchAntennaBEM 5 (1 / 2) 2 (-3) 3 (![(1 : ℂ), 0, 0]) y J_w
            a_w b_w u_w := by
  have hTriCard : patchAntennaBEM.mesh.triangles.card = 4 := by decide
  have hHeight : ∀ i : Fin 5, (patchVertexCoord i).ofLp 2 = 1 := by
    intro i
    fin_cases i <;> simp [patchVertexCoord]
  have hArea : ∀ s : Fin 4, 0 < patchAntennaBEM.surfaceMeasure.real {s} := by
    intro s
    change 0 < (Measure.count : Measure (Fin 4)).real {s}
    simp [measureReal_def, Measure.count_singleton' (measurableSet_singleton s)]
  have hSuppCard : ∀ f : Fin 3, (patchAntennaBEM.basisSupp f).card = 2 :=
    patchAntennaBEM_fractional_energy_cut_separation.1
  have hGramPD : patchAntennaBEM.surfaceGram.PosDef := by
    rw [patchAntennaBEM_surfaceGram_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [patchGramTarget]
    · have hsum_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
        by_contra hle
        push Not at hle
        apply hv
        ext i
        have h0 : ‖v 0‖ = 0 := by
          nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, norm_nonneg (v 0)]
        have h1 : ‖v 1‖ = 0 := by
          nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, norm_nonneg (v 1)]
        have h2 : ‖v 2‖ = 0 := by
          nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, norm_nonneg (v 2)]
        fin_cases i
        · exact norm_eq_zero.mp h0
        · exact norm_eq_zero.mp h1
        · exact norm_eq_zero.mp h2
      have hval : star v ⬝ᵥ (patchGramTarget *ᵥ v) =
          ((2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Pi.star_apply,
          patchGramTarget, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add]
        have hterm : ∀ k : Fin 3, star (v k) * (2 * v k) = 2 * ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
          intro k
          rw [show star (v k) * (2 * v k) = 2 * (star (v k) * v k) by ring,
            Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hterm 0, hterm 1, hterm 2]
        push_cast
        ring
      rw [hval, Complex.zero_lt_real]
      positivity
  have hZDecomp :
      patchAntennaBEM.Z =
        patchAntennaBEM.radiationMatrix - Complex.I • patchAntennaBEM.surfaceGram := by
    rw [patchAntennaBEM_Z_eq, patchAntennaBEM_radiationMatrix_eq, patchAntennaBEM_surfaceGram_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [patchZTarget, patchRadTarget, patchGramTarget] <;> ring
  have hRangeNe : LinearMap.range patchAntennaBEM.radiationMatrix.mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : patchAntennaBEM.radiationMatrix.mulVecLin ![1, 0, 0] ∈
        LinearMap.range patchAntennaBEM.radiationMatrix.mulVecLin := ⟨![1, 0, 0], rfl⟩
    rw [hbot, Submodule.mem_bot, Matrix.mulVecLin_apply, patchAntennaBEM_radiationMatrix_eq]
      at hmem
    have := congrFun hmem 0
    simp [patchRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
  have hKerNe : LinearMap.ker patchAntennaBEM.radiationMatrix.mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ∈
        LinearMap.ker patchAntennaBEM.radiationMatrix.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, patchAntennaBEM_radiationMatrix_eq]
      ext i
      fin_cases i <;> simp [patchRadTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem 2
    simp at this
  have hCross :
      realVecDotComplex (vec3 0 1 0)
        (patchAntennaBEM.farFieldVec ![0, 1, 0] (radialUnit 0 0)) = 1 := by
    simp [realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
      patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]
  have hExc : patchAntennaBEM.excitation = (5 : ℂ) • star (![(1 : ℂ), 0, 0]) := by
    rw [patchAntennaBEM_excitation_eq]
    ext i
    fin_cases i <;> simp
  let x : patchAntennaBEM.mesh.triangles → ℝ := fun _ ↦ 1
  let y : Fin 3 → ℝ := fun _ ↦ 1
  let I : Fin 3 → ℂ := ![1 + 2 * Complex.I, 0, 0]
  have hBase : patchAntennaBEM.BaseMIPFeasible x y I 1 := by
    refine ⟨isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl, ?_, ?_,
      fun _ h ↦ by norm_num [y] at h, by simp⟩
    · intro f
      rw [BEMDiscretization.basisIndicator_def]
      symm
      exact Finset.prod_eq_one fun _ _ ↦ by simp [x]
    · intro f _
      rw [patchAntennaBEM_Z_eq, patchAntennaBEM_excitation_eq]
      fin_cases f
      · simp [I, patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num [Complex.ext_iff]
      · simp [I, patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [I, patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hDecompFeas :
      patchAntennaBEM.DecomposedMIPFeasible (![![1, 0, 0], ![0, 1, 0]]) (![![0, 0, 1]])
        x y I I 0 1 := by
    rw [patchAntennaBEM.decomposedMIPFeasible_iff]
    refine ⟨hBase, (add_zero I).symm, ?_, fun _ ↦ by simp⟩
    intro j
    fin_cases j
    simp [I, dotProduct, Fin.sum_univ_three]
  have hExVal :
      realVecDotComplex (vec3 1 0 0) (patchAntennaBEM.farFieldVec I (radialUnit 0 0)) =
        1 + 2 * Complex.I := by
    simp [I, realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
      patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]
  have hEyVal :
      realVecDotComplex (vec3 0 1 0) (patchAntennaBEM.farFieldVec I (radialUnit 0 0)) = 0 := by
    simp [I, realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
      patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]
  have hSupPos :
      0 < sSup (patchAntennaBEM.baseMIPObjSet
        (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0))) := by
    have hMem :
        (1 : ℝ) ∈ patchAntennaBEM.baseMIPObjSet
          (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)) := by
      rw [patchAntennaBEM.mem_baseMIPObjSet_iff]
      refine ⟨x, y, I, 1, hBase, ?_⟩
      rw [← patchAntennaBEM.realVecDotComplex_farFieldVec, hExVal]
      simp
    exact lt_csSup_of_lt (patchAntennaBEM.baseMIPObjSet_bddAbove _) hMem (by norm_num)
  have hLinPolFeas :
      LinearPolMIPFeasible patchAntennaBEM (vec3 1 0 0) (vec3 0 1 0) (radialUnit 0 0) (1 / 100)
        x y I 1 := by
    rw [linearPolMIPFeasible_iff, hExVal, hEyVal]
    exact ⟨hBase, by simp⟩
  have hPureLin :
      IsPureLinearPolarized (vec3 1 0 0) (vec3 0 1 0) (1 / 100)
        (patchAntennaBEM.farFieldVec I) (radialUnit 0 0) := by
    rw [isPureLinearPolarized_iff, hEyVal, norm_zero]
    positivity
  have hFeedI : (![(1 : ℂ), 0, 0] ⬝ᵥ I) = 1 + 2 * Complex.I := by
    simp [I, dotProduct, Fin.sum_univ_three]
  have hFeedI_ne : (![(1 : ℂ), 0, 0] ⬝ᵥ I) ≠ 0 := by
    rw [hFeedI]
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have hZin : inputImpedance 5 1 ![(1 : ℂ), 0, 0] I = 1 - 2 * Complex.I := by
    rw [inputImpedance_apply, div_eq_iff hFeedI_ne, hFeedI]
    norm_num [Complex.ext_iff]
  have hImpBounds : ImpedanceBounds 5 (1 / 2) 2 (-3) 3 1 ![(1 : ℂ), 0, 0] I := by
    rw [impedanceBounds_iff, hZin]
    refine ⟨hFeedI_ne, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
  rcases thm_impedance_rectangular_mpr (by norm_num) hBase hImpBounds with ⟨J_r, a_r, b_r, hRect⟩
  rcases thm_impedance_wedge_mpr (by norm_num) (by norm_num) hBase hImpBounds with
    ⟨J_w, a_w, b_w, u_w, hWedge⟩
  exact ⟨hTriCard, hHeight, hArea, hSuppCard, hGramPD, hZDecomp, hRangeNe, hKerNe, hCross, hExc,
    hSupPos, x, y, I, 1, J_r, a_r, b_r, J_w, a_w, b_w, u_w, one_ne_zero, hBase, hDecompFeas,
    hLinPolFeas, hPureLin, hImpBounds, hRect, hWedge⟩

/-- Non-degenerate optimal solution witnesses on `patchAntennaBEM` for the foundational MISOCP,
the `1 / 100`-pure linear-polarization MISOCP, and the `1`-pure circular-polarization MISOCP:
each attains an optimal solution with nonzero scaling factor `z ≠ 0`, strictly positive co-polar
objective value, and `ε`-pure polarization on the physical unscaled submesh current. -/
theorem patchAntennaBEM_optimal_witnesses :
    (∃ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ),
      z ≠ 0 ∧
        0 < (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) ⬝ᵥ I).re ∧
        patchAntennaBEM.IsBaseMIPOptimal
          (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0)) x y I z) ∧
    (∃ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ),
      z ≠ 0 ∧
        0 < (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) ⬝ᵥ I).re ∧
        IsLinearPolMIPOptimal patchAntennaBEM (vec3 1 0 0) (vec3 0 1 0) (radialUnit 0 0)
          (1 / 100) x y I z ∧
        IsPureLinearPolarized (vec3 1 0 0) (vec3 0 1 0) (1 / 100)
          (patchAntennaBEM.farFieldVec (patchAntennaBEM.extendZero
            (patchAntennaBEM.selectedTriangles x)
            ((patchAntennaBEM.submatrixZ (patchAntennaBEM.selectedTriangles x))⁻¹ *ᵥ
              patchAntennaBEM.subvecV (patchAntennaBEM.selectedTriangles x))))
          (radialUnit 0 0)) ∧
    (∃ (x : patchAntennaBEM.mesh.triangles → ℝ) (y : Fin 3 → ℝ) (I : Fin 3 → ℂ) (z : ℂ),
      z ≠ 0 ∧
        0 < (patchAntennaBEM.dirFarField (polarUnit 0 0) (radialUnit 0 0) ⬝ᵥ I).re ∧
        IsCircularPolMIPOptimal patchAntennaBEM 0 0 1 x y I z ∧
        IsPureCircularPolarized 0 0 1
          (patchAntennaBEM.farFieldVec (patchAntennaBEM.extendZero
            (patchAntennaBEM.selectedTriangles x)
            ((patchAntennaBEM.submatrixZ (patchAntennaBEM.selectedTriangles x))⁻¹ *ᵥ
              patchAntennaBEM.subvecV (patchAntennaBEM.selectedTriangles x))))) := by
  let x : patchAntennaBEM.mesh.triangles → ℝ := fun _ ↦ 1
  let y : Fin 3 → ℝ := fun _ ↦ 1
  let I : Fin 3 → ℂ := ![1 + 2 * Complex.I, 0, 0]
  have hBase : patchAntennaBEM.BaseMIPFeasible x y I 1 := by
    refine ⟨isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl,
      fun f ↦ by rw [BEMDiscretization.basisIndicator_def]; exact
        (Finset.prod_eq_one fun _ _ ↦ by simp [x]).symm,
      ?_, fun _ h ↦ by norm_num [y] at h, by simp⟩
    intro f _
    rw [patchAntennaBEM_Z_eq, patchAntennaBEM_excitation_eq]
    fin_cases f <;> simp [I, patchZTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num [Complex.ext_iff]
  have hExVal :
      realVecDotComplex (vec3 1 0 0) (patchAntennaBEM.farFieldVec I (radialUnit 0 0)) =
        1 + 2 * Complex.I := by
    simp [I, realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
      patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]
  have hEyVal :
      realVecDotComplex (vec3 0 1 0) (patchAntennaBEM.farFieldVec I (radialUnit 0 0)) = 0 := by
    simp [I, realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
      patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]
  have hPos₀ : 0 < (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) ⬝ᵥ I).re := by
    rw [← patchAntennaBEM.realVecDotComplex_farFieldVec, hExVal]
    simp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x₁, y₁, I₁, z₁, hOpt₁⟩ :=
      patchAntennaBEM.exists_isBaseMIPOptimal
        (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0))
    rcases patchAntennaBEM.isBaseMIPOptimal_iff.mp hOpt₁ with ⟨hBase₁, hMax₁⟩
    have hPos₁ : 0 < (patchAntennaBEM.dirFarField (vec3 1 0 0) (radialUnit 0 0) ⬝ᵥ I₁).re :=
      lt_of_lt_of_le hPos₀ (hMax₁ x y I 1 hBase)
    exact ⟨x₁, y₁, I₁, z₁, z_ne_zero_of_dirFarField_re_pos hBase₁ hPos₁, hPos₁, hOpt₁⟩
  · have hLinPolFeas :
        LinearPolMIPFeasible patchAntennaBEM (vec3 1 0 0) (vec3 0 1 0) (radialUnit 0 0)
          (1 / 100) x y I 1 := by
      rw [linearPolMIPFeasible_iff, hExVal, hEyVal]
      exact ⟨hBase, by simp⟩
    obtain ⟨x₂, y₂, I₂, z₂, hOpt₂, hz₂, hPos₂, _, hPure₂⟩ :=
      exists_lem_polarization_linear_submesh patchAntennaBEM (vec3 1 0 0) (vec3 0 1 0)
        (radialUnit 0 0) (by norm_num) ⟨x, y, I, 1, hLinPolFeas, hPos₀⟩
    exact ⟨x₂, y₂, I₂, z₂, hz₂, hPos₂, hOpt₂, hPure₂⟩
  · let e_θ := polarUnit 0 0
    let e_φ := azimuthalUnit 0
    have heφ2 : e_φ.ofLp 2 = 0 := by
      simpa [e_φ, sphericalPoint_def, PiLp.inner_apply, Fin.sum_univ_three] using
        inner_azimuthalUnit_sphericalPoint_one 0 0
    have heφ0 : e_φ.ofLp 0 = 0 := by
      simpa [e_φ, sphericalPoint_def, PiLp.inner_apply, Fin.sum_univ_three] using
        inner_azimuthalUnit_sphericalPoint_one (Real.pi / 2) 0
    have heφ1_ne : e_φ.ofLp 1 ≠ 0 := by
      have h1 : ‖e_φ‖ ^ 2 = 1 := by rw [norm_azimuthalUnit, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [RCLike.inner_apply, conj_trivial, heφ0, heφ2, mul_zero, zero_add, add_zero] at h1
      intro h0; rw [h0, mul_zero] at h1; norm_num at h1
    have heθ2 : e_θ.ofLp 2 = 0 := by
      simpa [e_θ, sphericalPoint_def, PiLp.inner_apply, Fin.sum_univ_three] using
        inner_polarUnit_sphericalPoint_one 0 0
    have heθ1 : e_θ.ofLp 1 = 0 := by
      have h := inner_polarUnit_azimuthalUnit 0 0
      change inner ℝ e_θ e_φ = 0 at h
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h
      simp only [RCLike.inner_apply, conj_trivial, heφ0, heφ2, zero_mul, zero_add, add_zero,
        mul_eq_zero] at h
      exact h.resolve_left heφ1_ne
    have heθ0_sq : e_θ.ofLp 0 ^ 2 = 1 := by
      have h1 : ‖e_θ‖ ^ 2 = 1 := by rw [norm_polarUnit, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [RCLike.inner_apply, conj_trivial, heθ1, heθ2, mul_zero, add_zero] at h1
      nlinarith
    have hProj : ∀ (v : EuclideanSpace ℝ (Fin 3)) (w : ℂ),
        realVecDotComplex v (patchAntennaBEM.farFieldVec (w • I) (radialUnit 0 0)) =
          (v.ofLp 0 : ℂ) * w * (1 + 2 * Complex.I) := fun v w ↦ by
      simp [I, realVecDotComplex_apply, BEMDiscretization.farFieldVec_apply, patchAntennaBEM,
        patchFarFieldCoeff, dotProduct, Fin.sum_univ_three]; ring
    let s : ℝ := e_θ.ofLp 0
    have hs_norm : ‖s‖ = 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg s, abs_mul_abs_self s, heθ0_sq]
    have hnorm12 : ‖(1 - 2 * Complex.I : ℂ)‖ = Real.sqrt 5 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    let u : ℂ := (s : ℂ) * ((1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_mul, Complex.norm_real, hs_norm, one_mul, norm_div, hnorm12, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 5), div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hu_prod : (s : ℂ) * u * (1 + 2 * Complex.I) = (Real.sqrt 5 : ℂ) := by
      have hs5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      dsimp only [u]
      rw [show (s : ℂ) * ((s : ℂ) * ((1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ))) *
          (1 + 2 * Complex.I) = ((s ^ 2 : ℝ) : ℂ) * (((1 - 2 * Complex.I) *
          (1 + 2 * Complex.I)) / (Real.sqrt 5 : ℂ)) by push_cast; ring, heθ0_sq,
        Complex.ofReal_one, one_mul, div_eq_iff hs5_ne, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num [Complex.ext_iff]
    have hPolarVal :
        realVecDotComplex (polarUnit 0 0) (patchAntennaBEM.farFieldVec (u • I) (radialUnit 0 0)) =
          (Real.sqrt 5 : ℂ) :=
      (hProj e_θ u).trans hu_prod
    have hAzimVal :
        realVecDotComplex (azimuthalUnit 0) (patchAntennaBEM.farFieldVec (u • I) (radialUnit 0 0)) =
          0 := by
      rw [show azimuthalUnit 0 = e_φ from rfl, hProj e_φ u, heφ0]; simp
    have hCircFeas : CircularPolMIPFeasible patchAntennaBEM 0 0 1 x y (u • I) (u * 1) := by
      rw [circularPolMIPFeasible_iff, hPolarVal, hAzimVal]
      exact ⟨hBase.smul hu_norm.le, by simp [abs_of_nonneg (Real.sqrt_nonneg 5)]⟩
    have hCircPos :
        0 < (patchAntennaBEM.dirFarField (polarUnit 0 0) (radialUnit 0 0) ⬝ᵥ (u • I)).re := by
      rw [← patchAntennaBEM.realVecDotComplex_farFieldVec, hPolarVal, Complex.ofReal_re]
      exact Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨x₃, y₃, I₃, z₃, hOpt₃, hz₃, hPos₃, _, hPure₃⟩ :=
      exists_lem_polarization_circular_submesh patchAntennaBEM 0 0 (by norm_num)
        ⟨x, y, u • I, u * 1, hCircFeas, hCircPos⟩
    exact ⟨x₃, y₃, I₃, z₃, hz₃, hPos₃, hOpt₃, hPure₃⟩

end Papers.arxiv_2610_28879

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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Current Decomposition and Variable Bounds for Patch Antenna Optimization

This module formalizes Section 3.2 (Current Decomposition) and Section 3.3 (Physically-Motivated
Variable Bounds) of Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick Wijnholds,
*Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.BEMDiscretization.mem_ker_radiationMatrix_iff`,
  `BEMDiscretization.mem_ker_radiationMatrix_spherical`,
  `BEMDiscretization.dirFarField_dotProduct_eq_zero_of_mem_ker`: characterization of `ker R` by
  vanishing far-field radiation on `𝕊²` (using `BEMDiscretization.farFieldCoeff_continuous` from
  Section 2.2).
* `Papers.arxiv_2610_28879.BEMDiscretization.DecomposedMIPFeasible`,
  `BEMDiscretization.decomposedMIPObjSet`, `BEMDiscretization.thm_decomposed_formulation`:
  decomposed MISOCP `(D)` and equivalence with Program `(M)`.
* `Papers.arxiv_2610_28879.BEMDiscretization.reducedRadiation`,
  `BEMDiscretization.reducedRadiation_posDef`, `posDef_norm_sq_dotProduct_le`,
  `BEMDiscretization.lem_variable_bounds`, `BEMDiscretization.lem_variable_bounds_coord`:
  positive definiteness of `R_∥ = Fᴴ R F` and sharp power-based linear and coordinate bounds on
  `I_∥`.
* `Papers.arxiv_2610_28879.projectedObj`, `BEMDiscretization.cor_dual_bound`,
  `BEMDiscretization.cor_dual_bound_baseMIP`, `BEMDiscretization.cor_dual_bound_sSup`: dual
  objective bound on Program `(M)`.
* `Papers.arxiv_2610_28879.sheetResistance`, `BEMDiscretization.ohmicHeatPower`,
  `BEMDiscretization.surfaceGram_isHermitian`, `BEMDiscretization.surfaceGram_posSemidef`,
  `joule_current_bound`, `BEMDiscretization.joule_current_bound_of_ohmicHeatPower`,
  `joule_current_bound_tight`: sheet resistance, surface Gram matrix properties, Ohmic heat power
  `Q = (R_s / 2) Re(Iᴴ G I)`, and tight Joule-heating coordinate bounds.

## Source correspondence

* Section 3.2, Lemma 1 (`\label{lem: ker R}`): `BEMDiscretization.mem_ker_radiationMatrix_iff`,
  `BEMDiscretization.mem_ker_radiationMatrix_spherical`,
  `BEMDiscretization.dirFarField_dotProduct_eq_zero_of_mem_ker`.
* Section 3.2, Theorem 3 (`\label{thm: decomposed formulation}`):
  `BEMDiscretization.DecomposedMIPFeasible`, `BEMDiscretization.decomposedMIPObjSet`,
  `BEMDiscretization.thm_decomposed_formulation`.
* Section 3.2, Lemma 2 (`\label{lem: variable bounds}`): `BEMDiscretization.reducedRadiation`,
  `BEMDiscretization.reducedRadiation_posDef`, `BEMDiscretization.lem_variable_bounds`,
  `BEMDiscretization.lem_variable_bounds_coord`.
* Section 3.2, Corollary 2 (`\label{cor: dual bound}`): `projectedObj`,
  `BEMDiscretization.cor_dual_bound`, `BEMDiscretization.cor_dual_bound_baseMIP`,
  `BEMDiscretization.cor_dual_bound_sSup`.
* Section 3.3 (`\label{sec: heatingbounds}`): `sheetResistance`, `sheetResistance_pos`,
  `BEMDiscretization.surfaceGram_isHermitian`, `BEMDiscretization.surfaceGram_posSemidef`,
  `BEMDiscretization.ohmicHeatPower`, `BEMDiscretization.ohmicHeatPower_eq_quadForm`,
  `joule_current_bound`, `BEMDiscretization.joule_current_bound_of_ohmicHeatPower`,
  `joule_current_bound_tight`.
-/

public section

namespace Papers.arxiv_2610_28879

open MeasureTheory Metric
open scoped Matrix ComplexOrder

/-! ### Hermitian Linear-Algebra Helpers -/

private lemma integrable_and_integral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hfs, ih_eq⟩
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, ih_eq]⟩

private lemma star_dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℂ} :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hsum : ∑ i : ι, ‖v i‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hv
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    ext i
    have hi0 : ‖v i‖ ^ 2 = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans hsum.le)
      (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  · rintro rfl; simp

private lemma star_dotProduct_comm_conj {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, star_sum, mul_comm]

private lemma isHermitian_star_dotProduct_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (u v : ι → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul]
  calc
    ∑ i : ι, star (u i) * ∑ j : ι, A i j * v j
      = ∑ j : ι, ∑ i : ι, star (u i) * (A i j * v j) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ j : ι, (∑ i : ι, star (u i) * star (A j i)) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : A i j = star (A j i) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA i) j).symm
          rw [hij, mul_assoc]

private lemma isHermitian_quadForm_eq_ofReal_re {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (v : ι → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = (((star v ⬝ᵥ (A *ᵥ v)).re : ℝ) : ℂ) := by
  have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    rw [star_dotProduct_comm_conj, isHermitian_star_dotProduct_mulVec hA]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext (by simp) (by simp; linarith)

private lemma isHermitian_orth_ker_range {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {w u : ι → ℂ}
    (hw : w ∈ LinearMap.ker A.mulVecLin) (hu : u ∈ LinearMap.range A.mulVecLin) :
    star w ⬝ᵥ u = 0 := by
  rcases hu with ⟨v, rfl⟩
  have hAw : A *ᵥ w = 0 := hw
  change star w ⬝ᵥ (A *ᵥ v) = 0
  rw [isHermitian_star_dotProduct_mulVec hA, hAw]; simp

private lemma isHermitian_orth_range_ker {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {u w : ι → ℂ}
    (hu : u ∈ LinearMap.range A.mulVecLin) (hw : w ∈ LinearMap.ker A.mulVecLin) :
    star u ⬝ᵥ w = 0 := by
  rw [← star_star (star u ⬝ᵥ w), star_dotProduct_comm_conj,
    isHermitian_orth_ker_range hA hw hu, star_zero]

private lemma isHermitian_exists_range_ker_decomp {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (I : ι → ℂ) :
    ∃ I_par I_perp : ι → ℂ,
      I = I_par + I_perp ∧
        I_par ∈ LinearMap.range A.mulVecLin ∧
        I_perp ∈ LinearMap.ker A.mulVecLin := by
  classical
  let b := hA.eigenvectorBasis
  let c : ι → ℂ := fun j ↦ b.repr (WithLp.toLp 2 I) j
  let I_par : ι → ℂ := ∑ j : ι, if hA.eigenvalues j = 0 then 0 else c j • (b j).ofLp
  let I_perp : ι → ℂ := ∑ j : ι, if hA.eigenvalues j = 0 then c j • (b j).ofLp else 0
  refine ⟨I_par, I_perp, ?_, ?_, ?_⟩
  · have hsum : ∑ j : ι, c j • (b j).ofLp = I := by
      simpa using congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 I))
    rw [← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · refine ⟨∑ j : ι,
      if hA.eigenvalues j = 0 then 0 else (c j / (hA.eigenvalues j : ℂ)) • (b j).ofLp, ?_⟩
    change A *ᵥ _ = I_par
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h0
    · simp
    · rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis j]
      ext i
      simp only [b, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)]
  · change A *ᵥ I_perp = 0
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h0
    · rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis j, h0]; simp
    · simp

private lemma star_dotProduct_eq_zero_of_mem_span {ι : Type*} [Fintype ι]
    {S : Set (ι → ℂ)} {v : ι → ℂ} (hS : ∀ u ∈ S, star u ⬝ᵥ v = 0)
    {u : ι → ℂ} (hu : u ∈ Submodule.span ℂ S) :
    star u ⬝ᵥ v = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => simp [star_add, add_dotProduct, hx, hy]
  | smul a x _ hx => simp [star_smul, smul_dotProduct, hx]

/-- Weighted Cauchy–Schwarz inequality for any positive-definite Hermitian matrix
`A ∈ ℂ^{K × K}`: `|vᴴ u|² ≤ Re(vᴴ A⁻¹ v) · Re(uᴴ A u)`. -/
theorem posDef_norm_sq_dotProduct_le {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℂ} (hA : A.PosDef) (v u : K → ℂ) :
    ‖star v ⬝ᵥ u‖ ^ 2 ≤ (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re * (star u ⬝ᵥ (A *ᵥ u)).re := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hAinv : A⁻¹.PosDef := hA.inv
    let d : ℝ := (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re
    have hd_pos : 0 < d := hAinv.re_dotProduct_pos hv
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hd_eq : star v ⬝ᵥ (A⁻¹ *ᵥ v) = (d : ℂ) :=
      isHermitian_quadForm_eq_ofReal_re hAinv.isHermitian v
    let s : ℂ := star v ⬝ᵥ u
    let α : ℂ := s / (d : ℂ)
    let w : K → ℂ := u - α • (A⁻¹ *ᵥ v)
    have hw_nonneg : 0 ≤ (star w ⬝ᵥ (A *ᵥ w)).re :=
      (Complex.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg w)).1
    have hAAinv : A *ᵥ (A⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.one_mulVec]
    have hexp : star w ⬝ᵥ (A *ᵥ w) = star u ⬝ᵥ (A *ᵥ u) - ((‖s‖ ^ 2 / d : ℝ) : ℂ) := by
      have hAw : A *ᵥ w = A *ᵥ u - α • v := by
        simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hAAinv]
      have hterm2 : star u ⬝ᵥ v = star s := by simp [s, star_dotProduct_comm_conj]
      have hterm3 : star (A⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ u) = s := by
        rw [isHermitian_star_dotProduct_mulVec hA.isHermitian, hAAinv]
      have hterm4 : star (A⁻¹ *ᵥ v) ⬝ᵥ v = (d : ℂ) := by
        rw [← star_star (star (A⁻¹ *ᵥ v) ⬝ᵥ v), star_dotProduct_comm_conj, hd_eq]; simp
      rw [hAw]
      simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, hterm2, hterm3, hterm4, smul_eq_mul]
      have hss : (starRingEnd ℂ) s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hα : α * star s + star α * s - star α * (α * (d : ℂ)) = ((‖s‖ ^ 2 / d : ℝ) : ℂ) := by
        simp only [α, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [Complex.ofReal_div, ← hss]
        field_simp [hd_ne]
        ring
      linear_combination -hα
    have hre : 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re - ‖s‖ ^ 2 / d := by
      have h := congrArg Complex.re hexp
      simp only [Complex.sub_re, Complex.ofReal_re] at h
      linarith
    simpa [s, d, mul_comm] using (div_le_iff₀ hd_pos).mp (sub_nonneg.mp hre)

/-- Projected objective vector `c_ℳ^∥ = Fᵀ c_ℳ` in reduced coordinates `K`. -/
def projectedObj {B K : Type*} [Fintype B] (F : Matrix B K ℂ) (c : B → ℂ) : K → ℂ :=
  Fᵀ *ᵥ c

@[simp]
lemma projectedObj_apply {B K : Type*} [Fintype B] (F : Matrix B K ℂ) (c : B → ℂ) (k : K) :
    projectedObj F c k = (Fᵀ *ᵥ c) k := by
  rfl

lemma projectedObj_def {B K : Type*} [Fintype B] (F : Matrix B K ℂ) (c : B → ℂ) :
    projectedObj F c = Fᵀ *ᵥ c := by
  rfl

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]
  (M : BEMDiscretization V B S)

/-! ### Section 3.2: Kernel of `R`, Decomposed Program `(D)`, and Dual/Variable Bounds -/

private lemma farFieldCoeff_eq_zero_of_quadForm_eq_zero {I : B → ℂ}
    (hquad : star I ⬝ᵥ (M.radiationMatrix *ᵥ I) = 0) :
    ∀ (α : Fin 3) (r : UnitSphere), M.farFieldCoeff α r ⬝ᵥ I = 0 := by
  have hc := M.farFieldCoeff_continuous
  rw [M.radiationMatrix_quadForm_eq_integral I] at hquad
  let g : UnitSphere → ℝ := fun r ↦ ∑ α : Fin 3, ‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_nonneg : 0 ≤ g := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_int : Integrable g sphereMeasure :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hreal :
      (∫ r : UnitSphere, (∑ α : Fin 3, ((‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ))
        ∂sphereMeasure) = ((∫ r : UnitSphere, g r ∂sphereMeasure : ℝ) : ℂ) := by
    simp_rw [g, ← Complex.ofReal_sum]; exact integral_ofReal
  rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at hquad
  have hint_zero : ∫ r : UnitSphere, g r ∂sphereMeasure = 0 :=
    (mul_eq_zero.mp hquad).resolve_left M.c0_pos.ne'
  have hae : g =ᵐ[sphereMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint_zero
  have hg_zero : g = 0 := (hg_cont.ae_eq_iff_eq sphereMeasure continuous_zero).mp hae
  intro α r
  have hr0 : g r = 0 := congrFun hg_zero r
  have hle : ‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 ≤ g r :=
    Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖M.farFieldCoeff β r ⬝ᵥ I‖) (Finset.mem_univ α)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans hr0.le) (sq_nonneg _)))

/-- **Lemma 1 (`lem: ker R`)**: `I_⊥ ∈ ker R` if and only if every Cartesian far-field component
`c^α_ℳ(r)ᵀ I_⊥` vanishes everywhere on `𝕊²` (using continuity `M.farFieldCoeff_continuous` of the
BEM far-field coefficient maps). -/
theorem mem_ker_radiationMatrix_iff (I_perp : B → ℂ) :
    M.radiationMatrix *ᵥ I_perp = 0 ↔
      ∀ (α : Fin 3) (r : UnitSphere), M.farFieldCoeff α r ⬝ᵥ I_perp = 0 := by
  have hc := M.farFieldCoeff_continuous
  constructor
  · intro hker
    exact M.farFieldCoeff_eq_zero_of_quadForm_eq_zero (by simp [hker])
  · intro hzero
    ext f
    simp only [Matrix.mulVec, dotProduct, radiationMatrix_apply, Pi.zero_apply]
    have hint : ∀ g : B, Integrable (fun r : UnitSphere ↦
        (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) * I_perp g)
        sphereMeasure := by
      intro g
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      fun_prop
    calc
      ∑ g : B, ((M.c0 : ℂ) * ∫ r : UnitSphere,
          (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) ∂sphereMeasure) *
          I_perp g
        = (M.c0 : ℂ) * ∑ g : B, ∫ r : UnitSphere,
            (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) * I_perp g
            ∂sphereMeasure := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_assoc, ← integral_mul_const]
      _ = (M.c0 : ℂ) * ∫ r : UnitSphere, (∑ g : B,
            (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) * I_perp g)
            ∂sphereMeasure := by
          rw [← (integrable_and_integral_finset_sum Finset.univ fun g _ ↦ hint g).2]
      _ = (M.c0 : ℂ) * ∫ _ : UnitSphere, (0 : ℂ) ∂sphereMeasure := by
          congr 2; ext r
          have hsum : ∑ g : B,
              (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) * I_perp g =
              ∑ α : Fin 3, star (M.farFieldCoeff α r f) * (M.farFieldCoeff α r ⬝ᵥ I_perp) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hsum]; simp [hzero _ r]
      _ = 0 := by simp

/-- Spherical-angle formulation of Lemma 1 (`lem: ker R`). -/
theorem mem_ker_radiationMatrix_spherical (I_perp : B → ℂ) :
    M.radiationMatrix *ᵥ I_perp = 0 ↔
      ∀ (α : Fin 3) (θ φ : ℝ), M.farFieldCoeff α (radialUnit θ φ) ⬝ᵥ I_perp = 0 := by
  rw [M.mem_ker_radiationMatrix_iff]
  exact ⟨fun h α θ φ ↦ h α (radialUnit θ φ),
    fun h α r ↦ let ⟨⟨θ, φ⟩, hr⟩ := radialUnit_surjective r; hr ▸ h α θ φ⟩

/-- Any current `I_⊥ ∈ ker R` produces zero directional far-field projection `c_ℳ(r)ᵀ I_⊥ = 0`. -/
theorem dirFarField_dotProduct_eq_zero_of_mem_ker
    (e : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) {I_perp : B → ℂ}
    (hker : M.radiationMatrix *ᵥ I_perp = 0) :
    M.dirFarField e r ⬝ᵥ I_perp = 0 := by
  rw [← M.realVecDotComplex_farFieldVec]
  have h0 : M.farFieldVec I_perp r = 0 := by
    ext α
    rw [farFieldVec_apply, Pi.zero_apply]
    exact (M.mem_ker_radiationMatrix_iff I_perp).mp hker α r
  simp [h0]

/-- Unique orthogonal decomposition `I = I_∥ + I_⊥` across `range R` and `ker R`. -/
theorem radiationMatrix_orthogonal_decomp (I : B → ℂ) :
    ∃! p : (B → ℂ) × (B → ℂ),
      I = p.1 + p.2 ∧
        p.1 ∈ LinearMap.range M.radiationMatrix.mulVecLin ∧
        p.2 ∈ LinearMap.ker M.radiationMatrix.mulVecLin := by
  rcases isHermitian_exists_range_ker_decomp M.radiationMatrix_isHermitian I with
    ⟨I_par, I_perp, hsum, hpar, hperp⟩
  refine ⟨(I_par, I_perp), ⟨hsum, hpar, hperp⟩, ?_⟩
  rintro ⟨I_par', I_perp'⟩ ⟨hsum', hpar', hperp'⟩
  have heq : I_par' - I_par = I_perp - I_perp' := by
    ext f
    have hf := congrFun (hsum'.symm.trans hsum) f
    simp only [Pi.sub_apply, Pi.add_apply] at hf ⊢
    linear_combination hf
  have hmem_range : I_par' - I_par ∈ LinearMap.range M.radiationMatrix.mulVecLin :=
    Submodule.sub_mem _ hpar' hpar
  have hmem_ker : I_par' - I_par ∈ LinearMap.ker M.radiationMatrix.mulVecLin :=
    heq ▸ Submodule.sub_mem _ hperp hperp'
  have hdiff0 : I_par' - I_par = 0 := star_dotProduct_self_eq_zero_iff.mp
    (isHermitian_orth_ker_range M.radiationMatrix_isHermitian hmem_ker hmem_range)
  exact Prod.ext (sub_eq_zero.mp hdiff0) (sub_eq_zero.mp (heq.symm.trans hdiff0)).symm

/-- Feasibility for the decomposed MISOCP `(D)` (`eq: decomposed formulation`), parameterized by
spanning/basis families `B_par` of `range R` and `B_perp` of `ker R`. -/
structure DecomposedMIPFeasible {ι_par ι_perp : Type*}
    (B_par : ι_par → (B → ℂ)) (B_perp : ι_perp → (B → ℂ))
    (x : M.mesh.triangles → ℝ) (y : B → ℝ)
    (I I_par I_perp : B → ℂ) (z : ℂ) : Prop where
  /-- Base MISOCP `(M)` feasibility of `(x, y, I, z)`. -/
  base : M.BaseMIPFeasible x y I z
  /-- Current decomposition `I = I_∥ + I_⊥`. -/
  decomp : I = I_par + I_perp
  /-- Hermitian orthogonality `uᴴ I_∥ = 0` for all `u` in `B_⊥`. -/
  orth_perp : ∀ j : ι_perp, star (B_perp j) ⬝ᵥ I_par = 0
  /-- Hermitian orthogonality `uᴴ I_⊥ = 0` for all `u` in `B_∥`. -/
  orth_par : ∀ i : ι_par, star (B_par i) ⬝ᵥ I_perp = 0

@[simp]
lemma decomposedMIPFeasible_iff {ι_par ι_perp : Type*}
    {B_par : ι_par → (B → ℂ)} {B_perp : ι_perp → (B → ℂ)}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I I_par I_perp : B → ℂ} {z : ℂ} :
    M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z ↔
      M.BaseMIPFeasible x y I z ∧ I = I_par + I_perp ∧
        (∀ j : ι_perp, star (B_perp j) ⬝ᵥ I_par = 0) ∧
        (∀ i : ι_par, star (B_par i) ⬝ᵥ I_perp = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Objective value set `{ Re(c_ℳᵀ I_∥) : (x, y, I, I_∥, I_⊥, z) feasible for (D) }`. -/
def decomposedMIPObjSet {ι_par ι_perp : Type*}
    (B_par : ι_par → (B → ℂ)) (B_perp : ι_perp → (B → ℂ)) (c : B → ℂ) : Set ℝ :=
  {v : ℝ | ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I I_par I_perp : B → ℂ) (z : ℂ),
    M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z ∧ v = (c ⬝ᵥ I_par).re}

lemma mem_decomposedMIPObjSet_iff {ι_par ι_perp : Type*}
    {B_par : ι_par → (B → ℂ)} {B_perp : ι_perp → (B → ℂ)} {c : B → ℂ} {v : ℝ} :
    v ∈ M.decomposedMIPObjSet B_par B_perp c ↔
      ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I I_par I_perp : B → ℂ) (z : ℂ),
        M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z ∧ v = (c ⬝ᵥ I_par).re := by
  rfl

/-- Subspace characterization of the orthogonality constraints in Program `(D)`. -/
theorem decomposedMIPFeasible_iff_subspaces {ι_par ι_perp : Type*}
    {B_par : ι_par → (B → ℂ)} {B_perp : ι_perp → (B → ℂ)}
    (hB_par : Submodule.span ℂ (Set.range B_par) = LinearMap.range M.radiationMatrix.mulVecLin)
    (hB_perp : Submodule.span ℂ (Set.range B_perp) = LinearMap.ker M.radiationMatrix.mulVecLin)
    (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I I_par I_perp : B → ℂ) (z : ℂ) :
    M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z ↔
      M.BaseMIPFeasible x y I z ∧ I = I_par + I_perp ∧
        I_par ∈ LinearMap.range M.radiationMatrix.mulVecLin ∧
        I_perp ∈ LinearMap.ker M.radiationMatrix.mulVecLin := by
  have hH := M.radiationMatrix_isHermitian
  constructor
  · rintro ⟨hbase, hdec, horth_perp, horth_par⟩
    refine ⟨hbase, hdec, ?_, ?_⟩
    · rcases isHermitian_exists_range_ker_decomp hH I_par with ⟨u, w, huw, hu, hw⟩
      have hw0 : star w ⬝ᵥ w = 0 := by
        have h := star_dotProduct_eq_zero_of_mem_span (S := Set.range B_perp)
          (by rintro _ ⟨j, rfl⟩; exact horth_perp j) (hB_perp.symm ▸ hw)
        rwa [huw, dotProduct_add, isHermitian_orth_ker_range hH hw hu, zero_add] at h
      rwa [huw, star_dotProduct_self_eq_zero_iff.mp hw0, add_zero]
    · rcases isHermitian_exists_range_ker_decomp hH I_perp with ⟨u, w, huw, hu, hw⟩
      have hu0 : star u ⬝ᵥ u = 0 := by
        have h := star_dotProduct_eq_zero_of_mem_span (S := Set.range B_par)
          (by rintro _ ⟨i, rfl⟩; exact horth_par i) (hB_par.symm ▸ hu)
        rwa [huw, dotProduct_add, isHermitian_orth_range_ker hH hu hw, add_zero] at h
      rwa [huw, star_dotProduct_self_eq_zero_iff.mp hu0, zero_add]
  · rintro ⟨hbase, hdec, hpar, hperp⟩
    refine ⟨hbase, hdec, fun j ↦ ?_, fun i ↦ ?_⟩
    · exact isHermitian_orth_ker_range hH
        (hB_perp ▸ Submodule.subset_span (Set.mem_range_self j)) hpar
    · exact isHermitian_orth_range_ker hH
        (hB_par ▸ Submodule.subset_span (Set.mem_range_self i)) hperp

/-- **Theorem 3 (`thm: decomposed formulation`)**: for `c = M.dirFarField e r₀`, Program `(D)` is
equivalent to Program `(M)` with identical feasible objective values and optimal supremum `sSup`.
-/
theorem thm_decomposed_formulation {ι_par ι_perp : Type*}
    {B_par : ι_par → (B → ℂ)} {B_perp : ι_perp → (B → ℂ)}
    (hB_par : Submodule.span ℂ (Set.range B_par) = LinearMap.range M.radiationMatrix.mulVecLin)
    (hB_perp : Submodule.span ℂ (Set.range B_perp) = LinearMap.ker M.radiationMatrix.mulVecLin)
    (e : EuclideanSpace ℝ (Fin 3)) (r₀ : UnitSphere) :
    (∀ x y I I_par I_perp z,
      M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z →
        M.dirFarField e r₀ ⬝ᵥ I_par = M.dirFarField e r₀ ⬝ᵥ I) ∧
    M.decomposedMIPObjSet B_par B_perp (M.dirFarField e r₀) =
      M.baseMIPObjSet (M.dirFarField e r₀) ∧
    sSup (M.decomposedMIPObjSet B_par B_perp (M.dirFarField e r₀)) =
      sSup (M.baseMIPObjSet (M.dirFarField e r₀)) := by
  have hobj : ∀ x y I I_par I_perp z,
      M.DecomposedMIPFeasible B_par B_perp x y I I_par I_perp z →
        M.dirFarField e r₀ ⬝ᵥ I_par = M.dirFarField e r₀ ⬝ᵥ I := by
    intro x y I I_par I_perp z hD
    rcases (M.decomposedMIPFeasible_iff_subspaces hB_par hB_perp x y I I_par I_perp z).mp hD with
      ⟨_, rfl, _, hperp⟩
    rw [dotProduct_add, M.dirFarField_dotProduct_eq_zero_of_mem_ker e r₀ hperp, add_zero]
  have hset : M.decomposedMIPObjSet B_par B_perp (M.dirFarField e r₀) =
      M.baseMIPObjSet (M.dirFarField e r₀) := by
    ext v
    rw [M.mem_decomposedMIPObjSet_iff, M.mem_baseMIPObjSet_iff]
    constructor
    · rintro ⟨x, y, I, I_par, I_perp, z, hD, rfl⟩
      exact ⟨x, y, I, z, hD.base, congrArg Complex.re (hobj x y I I_par I_perp z hD)⟩
    · rintro ⟨x, y, I, z, hM, rfl⟩
      rcases isHermitian_exists_range_ker_decomp M.radiationMatrix_isHermitian I with
        ⟨I_par, I_perp, hdec, hpar, hperp⟩
      have hD := (M.decomposedMIPFeasible_iff_subspaces hB_par hB_perp x y I I_par I_perp z).mpr
        ⟨hM, hdec, hpar, hperp⟩
      exact ⟨x, y, I, I_par, I_perp, z, hD,
        (congrArg Complex.re (hobj x y I I_par I_perp z hD)).symm⟩
  exact ⟨hobj, hset, congrArg sSup hset⟩

/-- Reduced radiation matrix `R_∥ = Fᴴ R F ∈ ℂ^{K × K}` on a frame `F ∈ ℂ^{B_ℳ × K}`. -/
noncomputable def reducedRadiation {K : Type*} (F : Matrix B K ℂ) : Matrix K K ℂ :=
  Fᴴ * M.radiationMatrix * F

lemma reducedRadiation_def {K : Type*} (F : Matrix B K ℂ) :
    M.reducedRadiation F = Fᴴ * M.radiationMatrix * F := by
  rfl

@[simp]
lemma reducedRadiation_apply {K : Type*} (F : Matrix B K ℂ) (j k : K) :
    M.reducedRadiation F j k = (Fᴴ * M.radiationMatrix * F) j k := by
  rfl

/-- Quadratic-form identity `(F I_∥ + I_⊥)ᴴ R (F I_∥ + I_⊥) = I_∥ᴴ R_∥ I_∥` for `I_⊥ ∈ ker R`. -/
theorem reducedRadiation_quadForm_eq {K : Type*} [Fintype K] (F : Matrix B K ℂ)
    (I_par : K → ℂ) {I_perp : B → ℂ} (hker : M.radiationMatrix *ᵥ I_perp = 0) :
    star I_par ⬝ᵥ (M.reducedRadiation F *ᵥ I_par) =
      star (F *ᵥ I_par + I_perp) ⬝ᵥ (M.radiationMatrix *ᵥ (F *ᵥ I_par + I_perp)) := by
  have hR : M.radiationMatrix *ᵥ (F *ᵥ I_par + I_perp) = M.radiationMatrix *ᵥ (F *ᵥ I_par) := by
    rw [Matrix.mulVec_add, hker, add_zero]
  have horth : star I_perp ⬝ᵥ (M.radiationMatrix *ᵥ (F *ᵥ I_par)) = 0 :=
    isHermitian_orth_ker_range M.radiationMatrix_isHermitian hker ⟨F *ᵥ I_par, rfl⟩
  rw [hR, star_add, add_dotProduct, horth, add_zero]
  simp only [reducedRadiation_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

/-- When `Fᴴ F = 1` and `range F = range R`, the reduced radiation matrix `R_∥ = Fᴴ R F` is
Hermitian positive definite. -/
theorem reducedRadiation_posDef {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin) :
    (M.reducedRadiation F).PosDef := by
  have hHerm : (M.reducedRadiation F).IsHermitian := by
    rw [Matrix.IsHermitian, reducedRadiation_def, Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      M.radiationMatrix_isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (M.reducedRadiation F *ᵥ x) =
      star (F *ᵥ x) ⬝ᵥ (M.radiationMatrix *ᵥ (F *ᵥ x)) := by
    simpa using M.reducedRadiation_quadForm_eq F x (I_perp := 0) (by simp)
  rw [hquad]
  refine lt_of_le_of_ne (M.radiationMatrix_posSemidef.dotProduct_mulVec_nonneg (F *ᵥ x))
    fun hzero ↦ hx ?_
  have hker : M.radiationMatrix *ᵥ (F *ᵥ x) = 0 :=
    (M.mem_ker_radiationMatrix_iff (F *ᵥ x)).mpr
      (M.farFieldCoeff_eq_zero_of_quadForm_eq_zero hzero.symm)
  have hmem_range : F *ᵥ x ∈ LinearMap.range M.radiationMatrix.mulVecLin := hSpan ▸ ⟨x, rfl⟩
  have hFx0 : F *ᵥ x = 0 := star_dotProduct_self_eq_zero_iff.mp
    (isHermitian_orth_ker_range M.radiationMatrix_isHermitian hker hmem_range)
  calc
    x = (1 : Matrix K K ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = Fᴴ *ᵥ (F *ᵥ x) := by rw [← hOrth, Matrix.mulVec_mulVec]
    _ = 0 := by simp [hFx0]

theorem reducedRadiation_isUnit {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin) :
    IsUnit (M.reducedRadiation F) :=
  (M.reducedRadiation_posDef hOrth hSpan).isUnit

theorem reducedRadiation_inv_posDef {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin) :
    (M.reducedRadiation F)⁻¹.PosDef :=
  (M.reducedRadiation_posDef hOrth hSpan).inv

/-- **Lemma 2 (`lem: variable bounds`, linear functional form)**: if `I = F I_∥ + I_⊥` with
`I_⊥ ∈ ker R` and `Re(Iᴴ R I) ≤ P_max`, then `|vᴴ I_∥| ≤ √(Re(vᴴ R_∥⁻¹ v) · P_max)`. -/
theorem lem_variable_bounds {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin)
    {I : B → ℂ} {I_par : K → ℂ} {I_perp : B → ℂ} {P_max : ℝ}
    (hI : I = F *ᵥ I_par + I_perp) (hker : M.radiationMatrix *ᵥ I_perp = 0)
    (hPow : (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re ≤ P_max) (v : K → ℂ) :
    ‖star v ⬝ᵥ I_par‖ ≤
      Real.sqrt ((star v ⬝ᵥ ((M.reducedRadiation F)⁻¹ *ᵥ v)).re * P_max) := by
  have hPos := M.reducedRadiation_posDef hOrth hSpan
  have hq : (star I_par ⬝ᵥ (M.reducedRadiation F *ᵥ I_par)).re =
      (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re := by
    rw [M.reducedRadiation_quadForm_eq F I_par hker, ← hI]
  have hv_nonneg : 0 ≤ (star v ⬝ᵥ ((M.reducedRadiation F)⁻¹ *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (hPos.inv.posSemidef.dotProduct_mulVec_nonneg v)).1
  refine Real.le_sqrt_of_sq_le ((posDef_norm_sq_dotProduct_le hPos v I_par).trans ?_)
  rw [hq]
  exact mul_le_mul_of_nonneg_left hPow hv_nonneg

/-- **Lemma 2 (`lem: variable bounds`, coordinate form)**: `|I_{∥, k}| ≤ √((R_∥⁻¹)_{k,k} P_max)`.
-/
theorem lem_variable_bounds_coord {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin)
    {I : B → ℂ} {I_par : K → ℂ} {I_perp : B → ℂ} {P_max : ℝ}
    (hI : I = F *ᵥ I_par + I_perp) (hker : M.radiationMatrix *ᵥ I_perp = 0)
    (hPow : (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re ≤ P_max) (k : K) :
    ‖I_par k‖ ≤ Real.sqrt (((M.reducedRadiation F)⁻¹ k k).re * P_max) := by
  simpa [Matrix.mulVec_single] using
    M.lem_variable_bounds hOrth hSpan hI hker hPow (Pi.single k 1)

private lemma baseMIP_quadForm_eq_inputPower
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hFeas : M.BaseMIPFeasible x y I z) :
    (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re = (star (z • M.excitation) ⬝ᵥ I).re := by
  rw [← M.re_quadForm_Z_eq_radiationMatrix I]
  have hZI : star I ⬝ᵥ (M.Z *ᵥ I) = star (star (z • M.excitation) ⬝ᵥ I) := by
    rw [star_dotProduct_comm_conj]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rcases M.basisIndicator_binary_or x hFeas.x_binary f with hy0 | hy1
    · simp [hFeas.inactive_zero f ((hFeas.y_eq_prod f).trans hy0)]
    · rw [hFeas.active_eq f ((hFeas.y_eq_prod f).trans hy1), mul_comm (M.excitation f) z]
  rw [hZI, Complex.star_def, Complex.conj_re]

/-- **Corollary 2 (`cor: dual bound`)**: for `c = M.dirFarField e r₀` and orthonormal frame `F`
for `range R`, any `I` with `Re(Iᴴ R I) ≤ P_max` satisfies
`Re(cᵀ I) ≤ √(|(c^∥)ᵀ R_∥⁻¹ conj(c^∥)| · P_max)` where `c^∥ = projectedObj F c = Fᵀ c`. -/
theorem cor_dual_bound {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin)
    (e : EuclideanSpace ℝ (Fin 3)) (r₀ : UnitSphere) {I : B → ℂ} {P_max : ℝ}
    (hPow : (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re ≤ P_max) :
    (M.dirFarField e r₀ ⬝ᵥ I).re ≤
      Real.sqrt
        (‖projectedObj F (M.dirFarField e r₀) ⬝ᵥ
            ((M.reducedRadiation F)⁻¹ *ᵥ
              star (projectedObj F (M.dirFarField e r₀)))‖ * P_max) := by
  let c : B → ℂ := M.dirFarField e r₀
  rcases isHermitian_exists_range_ker_decomp M.radiationMatrix_isHermitian I with
    ⟨I_par_full, I_perp, hdec, hpar, hperp⟩
  rcases (hSpan.symm ▸ hpar : I_par_full ∈ LinearMap.range F.mulVecLin) with ⟨I_par, hFI⟩
  rw [Matrix.mulVecLin_apply] at hFI
  have hI : I = F *ᵥ I_par + I_perp := by rw [hFI, ← hdec]
  have hcI : c ⬝ᵥ I = star (star (projectedObj F c)) ⬝ᵥ I_par := by
    rw [hI, dotProduct_add, M.dirFarField_dotProduct_eq_zero_of_mem_ker e r₀ hperp, add_zero,
      Matrix.dotProduct_mulVec, star_star, projectedObj_def, Matrix.mulVec_transpose]
  have hbnd := M.lem_variable_bounds hOrth hSpan hI hperp hPow (star (projectedObj F c))
  rw [← hcI, star_star] at hbnd
  have hPosInv := M.reducedRadiation_inv_posDef hOrth hSpan
  set v : K → ℂ := star (projectedObj F c)
  have hv_eq : (projectedObj F c ⬝ᵥ ((M.reducedRadiation F)⁻¹ *ᵥ v)).re =
      ‖projectedObj F c ⬝ᵥ ((M.reducedRadiation F)⁻¹ *ᵥ v)‖ := by
    rw [show projectedObj F c = star v from (star_star _).symm]
    have hnonneg : 0 ≤ (star v ⬝ᵥ ((M.reducedRadiation F)⁻¹ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hPosInv.posSemidef.dotProduct_mulVec_nonneg v)).1
    rw [isHermitian_quadForm_eq_ofReal_re hPosInv.isHermitian v, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg hnonneg]
  rw [hv_eq] at hbnd
  exact (Complex.re_le_norm (c ⬝ᵥ I)).trans hbnd

/-- Corollary 2 specialized to integer-feasible solutions of Program `(M)`. -/
theorem cor_dual_bound_baseMIP {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin)
    (e : EuclideanSpace ℝ (Fin 3)) (r₀ : UnitSphere)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} {P_max : ℝ}
    (hFeas : M.BaseMIPFeasible x y I z)
    (hInput : (star (z • M.excitation) ⬝ᵥ I).re ≤ P_max) :
    (M.dirFarField e r₀ ⬝ᵥ I).re ≤
      Real.sqrt
        (‖projectedObj F (M.dirFarField e r₀) ⬝ᵥ
            ((M.reducedRadiation F)⁻¹ *ᵥ
              star (projectedObj F (M.dirFarField e r₀)))‖ * P_max) :=
  M.cor_dual_bound hOrth hSpan e r₀ ((M.baseMIP_quadForm_eq_inputPower hFeas).trans_le hInput)

/-- Supremum form of Corollary 2 (`cor: dual bound`) bounding `sSup` of Program `(M)`. -/
theorem cor_dual_bound_sSup {K : Type*} [Fintype K] [DecidableEq K] {F : Matrix B K ℂ}
    (hOrth : Fᴴ * F = 1)
    (hSpan : LinearMap.range F.mulVecLin = LinearMap.range M.radiationMatrix.mulVecLin)
    (e : EuclideanSpace ℝ (Fin 3)) (r₀ : UnitSphere) {P_max : ℝ}
    (hInput : ∀ x y I z, M.BaseMIPFeasible x y I z →
      (star (z • M.excitation) ⬝ᵥ I).re ≤ P_max) :
    sSup (M.baseMIPObjSet (M.dirFarField e r₀)) ≤
      Real.sqrt
        (‖projectedObj F (M.dirFarField e r₀) ⬝ᵥ
            ((M.reducedRadiation F)⁻¹ *ᵥ
              star (projectedObj F (M.dirFarField e r₀)))‖ * P_max) := by
  have hzero : M.BaseMIPFeasible 0 (M.basisIndicator 0) 0 0 :=
    ⟨isBinaryVec_iff.mpr fun _ ↦ Or.inl rfl, fun _ ↦ rfl, fun _ _ ↦ by simp,
      fun _ _ ↦ rfl, by simp⟩
  have hne : (M.baseMIPObjSet (M.dirFarField e r₀)).Nonempty :=
    ⟨0, (M.mem_baseMIPObjSet_iff).mpr ⟨0, M.basisIndicator 0, 0, 0, hzero, by simp⟩⟩
  refine csSup_le hne fun v hv ↦ ?_
  rcases (M.mem_baseMIPObjSet_iff).mp hv with ⟨x, y, I, z, hFeas, rfl⟩
  exact M.cor_dual_bound_baseMIP hOrth hSpan e r₀ hFeas (hInput x y I z hFeas)

end BEMDiscretization

/-! ### Section 3.3: Physically-Motivated Variable Bounds (Ohmic / Joule Heating) -/

/-- Good-conductor surface sheet resistance `R_s = √((2 π μ₀ f) / (2 σ))`. -/
noncomputable def sheetResistance (μ₀ freq σ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * μ₀ * freq / (2 * σ))

lemma sheetResistance_def (μ₀ freq σ : ℝ) :
    sheetResistance μ₀ freq σ = Real.sqrt (2 * Real.pi * μ₀ * freq / (2 * σ)) := by
  rfl

/-- Strict positivity of `sheetResistance μ₀ freq σ` for positive physical parameters. -/
theorem sheetResistance_pos {μ₀ freq σ : ℝ} (hμ₀ : 0 < μ₀) (hfreq : 0 < freq) (hσ : 0 < σ) :
    0 < sheetResistance μ₀ freq σ := by
  rw [sheetResistance_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Section 3.3 Joule-heating coordinate bound**: for positive-definite `G`, if
`Re(Iᴴ G I) ≤ 2 P_max / R_s`, then `|I_f| ≤ √(2 P_max (G⁻¹)_{f,f} / R_s)`. -/
theorem joule_current_bound {B : Type*} [Fintype B] [DecidableEq B]
    {G : Matrix B B ℂ} (hG : G.PosDef) {R_s P_max : ℝ} {I : B → ℂ}
    (hJoule : (star I ⬝ᵥ (G *ᵥ I)).re ≤ 2 * P_max / R_s) (f : B) :
    ‖I f‖ ≤ Real.sqrt (2 * P_max * (G⁻¹ f f).re / R_s) := by
  have hcs : ‖I f‖ ^ 2 ≤ (G⁻¹ f f).re * (star I ⬝ᵥ (G *ᵥ I)).re := by
    simpa [Matrix.mulVec_single] using posDef_norm_sq_dotProduct_le hG (Pi.single f 1) I
  have hdiag : 0 ≤ (G⁻¹ f f).re := by
    have hpsd := hG.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single f 1)
    simpa [Matrix.mulVec_single] using (Complex.nonneg_iff.mp hpsd).1
  refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
  exact (mul_le_mul_of_nonneg_left hJoule hdiag).trans_eq (by ring)

/-- **Tightness of the Section 3.3 Joule-heating bound** (solving
`max { |I_f| : Re(Iᴴ G I) ≤ 2 P_max / R_s }`). -/
theorem joule_current_bound_tight {B : Type*} [Fintype B] [DecidableEq B]
    {G : Matrix B B ℂ} (hG : G.PosDef) {R_s P_max : ℝ}
    (hRs : 0 < R_s) (hP : 0 ≤ P_max) (f : B) :
    ∃ I_opt : B → ℂ,
      (star I_opt ⬝ᵥ (G *ᵥ I_opt)).re ≤ 2 * P_max / R_s ∧
        ‖I_opt f‖ = Real.sqrt (2 * P_max * (G⁻¹ f f).re / R_s) := by
  let ef : B → ℂ := Pi.single f 1
  have hef_ne : ef ≠ 0 := fun h0 ↦ by simpa [ef] using congrFun h0 f
  have hGinv : G⁻¹.PosDef := hG.inv
  let γ : ℝ := (G⁻¹ f f).re
  have hγ_quad : star ef ⬝ᵥ (G⁻¹ *ᵥ ef) = G⁻¹ f f := by simp [ef, Matrix.mulVec_single]
  have hγ_pos : 0 < γ := by simpa [γ, hγ_quad] using hGinv.re_dotProduct_pos hef_ne
  have hGff : G⁻¹ f f = (γ : ℂ) := by
    simpa [hγ_quad] using isHermitian_quadForm_eq_ofReal_re hGinv.isHermitian ef
  let t : ℝ := Real.sqrt (2 * P_max / (R_s * γ))
  let u : B → ℂ := G⁻¹ *ᵥ ef
  let I_opt : B → ℂ := (t : ℂ) • u
  have huf : u f = (γ : ℂ) := by simpa [u, ef, Matrix.mulVec_single] using hGff
  have hGu : G *ᵥ u = ef := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit),
      Matrix.one_mulVec]
  have hu_quad : star u ⬝ᵥ (G *ᵥ u) = (γ : ℂ) := by rw [hGu]; simp [ef, huf]
  have hrad : 0 ≤ 2 * P_max / (R_s * γ) := by positivity
  refine ⟨I_opt, ?_, ?_⟩
  · have hquad : star I_opt ⬝ᵥ (G *ᵥ I_opt) = ((t ^ 2 * γ : ℝ) : ℂ) := by
      simp only [I_opt, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        hu_quad, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      push_cast; ring
    rw [hquad, Complex.ofReal_re, Real.sq_sqrt hrad]
    exact le_of_eq (by field_simp [hRs.ne', hγ_pos.ne'])
  · have hIf : I_opt f = ((t * γ : ℝ) : ℂ) := by simp [I_opt, huf]
    rw [hIf, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ_pos.le)]
    calc
      t * γ = Real.sqrt (2 * P_max / (R_s * γ)) * Real.sqrt (γ ^ 2) := by
            rw [Real.sqrt_sq hγ_pos.le]
      _ = Real.sqrt ((2 * P_max / (R_s * γ)) * γ ^ 2) := (Real.sqrt_mul hrad (γ ^ 2)).symm
      _ = Real.sqrt (2 * P_max * γ / R_s) := by congr 1; field_simp [hRs.ne', hγ_pos.ne']

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]
  (M : BEMDiscretization V B S)

/-- Ohmic (Joule) heat power `Q = (R_s / 2) ∫_Σ ‖J_I(x)‖² dμ_Σ(x)` dissipated by surface current
`J_I(x) = ∑_{f ∈ B_ℳ} I_f ψ_f(x)`. -/
noncomputable def ohmicHeatPower (R_s : ℝ) (I : B → ℂ) : ℝ :=
  (R_s / 2) * ∫ x : S, (∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2) ∂M.surfaceMeasure

lemma ohmicHeatPower_def (R_s : ℝ) (I : B → ℂ) :
    M.ohmicHeatPower R_s I =
      (R_s / 2) * ∫ x : S, (∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2) ∂M.surfaceMeasure := by
  rfl

private lemma surfaceCurrent_norm_sq_eq_sum_inner (I : B → ℂ) (x : S) :
    (((∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2 : ℝ)) : ℂ) =
      ∑ f : B, ∑ g : B,
        (star (I f) * I g) * ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  calc
    ∑ α : Fin 3, ((‖M.surfaceCurrent I x α‖ ^ 2 : ℝ) : ℂ)
      = ∑ α : Fin 3, (∑ f : B, star (I f) * ((M.basisField f x).ofLp α : ℂ)) *
          (∑ g : B, I g * ((M.basisField g x).ofLp α : ℂ)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [surfaceCurrent_apply, Complex.ofReal_pow, ← Complex.conj_mul',
          ← Complex.star_def, star_sum]
        congr 1
        exact Finset.sum_congr rfl fun f _ ↦ by simp [star_mul, mul_comm]
    _ = ∑ α : Fin 3, ∑ f : B, ∑ g : B,
          (star (I f) * I g) *
            (((M.basisField f x).ofLp α * (M.basisField g x).ofLp α : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by push_cast; ring
    _ = ∑ f : B, ∑ g : B,
          (star (I f) * I g) * ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, PiLp.inner_apply]
        congr 2
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Quadratic-form identity `Iᴴ G I = ∫_Σ ‖J_I(x)‖² dμ_Σ(x)` for the BEM surface Gram matrix `G`.
-/
theorem surfaceGram_quadForm_eq_integral (I : B → ℂ) :
    star I ⬝ᵥ (M.surfaceGram *ᵥ I) =
      ((∫ x : S, (∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2) ∂M.surfaceMeasure : ℝ) : ℂ) := by
  have hreal :
      (∫ x : S, (((∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2 : ℝ)) : ℂ) ∂M.surfaceMeasure) =
        ((∫ x : S, (∑ α : Fin 3, ‖M.surfaceCurrent I x α‖ ^ 2) ∂M.surfaceMeasure : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hreal, funext (M.surfaceCurrent_norm_sq_eq_sum_inner I)]
  have hint_c : ∀ f g : B,
      Integrable (fun x : S ↦ ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ))
        M.surfaceMeasure :=
    fun f g ↦ (M.basisField_integrable f g).ofReal
  have hinner : ∀ f : B,
      Integrable (fun x : S ↦ ∑ g : B,
        (star (I f) * I g) * ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ))
        M.surfaceMeasure ∧
      (∫ x : S, (∑ g : B,
        (star (I f) * I g) * ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ))
        ∂M.surfaceMeasure) =
      ∑ g : B, ∫ x : S,
        (star (I f) * I g) * ((inner ℝ (M.basisField f x) (M.basisField g x) : ℝ) : ℂ)
        ∂M.surfaceMeasure :=
    fun f ↦ integrable_and_integral_finset_sum Finset.univ fun g _ ↦ (hint_c f g).const_mul _
  rw [(integrable_and_integral_finset_sum Finset.univ fun f _ ↦ (hinner f).1).2]
  simp only [dotProduct, Matrix.mulVec, surfaceGram_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [(hinner f).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hof :
      ∫ a : S, ((inner ℝ (M.basisField f a) (M.basisField g a) : ℝ) : ℂ) ∂M.surfaceMeasure =
        ((∫ x : S, inner ℝ (M.basisField f x) (M.basisField g x) ∂M.surfaceMeasure : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_const_mul, hof]
  ring

/-- The BEM surface Gram matrix `G` is Hermitian. -/
theorem surfaceGram_isHermitian : M.surfaceGram.IsHermitian := by
  ext f g
  simp only [Matrix.conjTranspose_apply, surfaceGram_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    real_inner_comm (M.basisField f x) (M.basisField g x))

/-- The BEM surface Gram matrix `G` is positive semidefinite. -/
theorem surfaceGram_posSemidef : M.surfaceGram.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg M.surfaceGram_isHermitian fun I ↦ ?_
  rw [M.surfaceGram_quadForm_eq_integral I, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Ohmic heating identity `Q = (R_s / 2) Re(Iᴴ G I)` in terms of `M.surfaceGram`. -/
theorem ohmicHeatPower_eq_quadForm (R_s : ℝ) (I : B → ℂ) :
    M.ohmicHeatPower R_s I = (R_s / 2) * (star I ⬝ᵥ (M.surfaceGram *ᵥ I)).re := by
  rw [M.ohmicHeatPower_def, M.surfaceGram_quadForm_eq_integral I, Complex.ofReal_re]

/-- Joule-heating coordinate bound specialized to `M.surfaceGram`: if `G` is positive definite and
`Re(Iᴴ G I) ≤ 2 P_max / R_s`, then `|I_f| ≤ √(2 P_max (G⁻¹)_{f,f} / R_s)`. -/
theorem joule_current_bound (hG : M.surfaceGram.PosDef) {R_s P_max : ℝ} {I : B → ℂ}
    (hJoule : (star I ⬝ᵥ (M.surfaceGram *ᵥ I)).re ≤ 2 * P_max / R_s) (f : B) :
    ‖I f‖ ≤ Real.sqrt (2 * P_max * (M.surfaceGram⁻¹ f f).re / R_s) :=
  Papers.arxiv_2610_28879.joule_current_bound hG hJoule f

/-- Joule-heating bound directly from the physical dissipation constraint
`M.ohmicHeatPower R_s I ≤ P_max` (`R_s > 0`). -/
theorem joule_current_bound_of_ohmicHeatPower (hG : M.surfaceGram.PosDef)
    {R_s P_max : ℝ} (hRs : 0 < R_s) {I : B → ℂ}
    (hQ : M.ohmicHeatPower R_s I ≤ P_max) (f : B) :
    ‖I f‖ ≤ Real.sqrt (2 * P_max * (M.surfaceGram⁻¹ f f).re / R_s) := by
  rw [M.ohmicHeatPower_eq_quadForm R_s I] at hQ
  refine M.joule_current_bound hG ?_ f
  have hle : (star I ⬝ᵥ (M.surfaceGram *ᵥ I)).re ≤ P_max / (R_s / 2) :=
    (le_div_iff₀' (half_pos hRs)).mpr hQ
  exact hle.trans_eq (by field_simp [hRs.ne'])

/-- Tightness of the Joule-heating coordinate bound for `M.surfaceGram`. -/
theorem joule_current_bound_tight (hG : M.surfaceGram.PosDef) {R_s P_max : ℝ}
    (hRs : 0 < R_s) (hP : 0 ≤ P_max) (f : B) :
    ∃ I_opt : B → ℂ,
      (star I_opt ⬝ᵥ (M.surfaceGram *ᵥ I_opt)).re ≤ 2 * P_max / R_s ∧
        ‖I_opt f‖ = Real.sqrt (2 * P_max * (M.surfaceGram⁻¹ f f).re / R_s) :=
  Papers.arxiv_2610_28879.joule_current_bound_tight hG hRs hP f

end BEMDiscretization

end Papers.arxiv_2610_28879

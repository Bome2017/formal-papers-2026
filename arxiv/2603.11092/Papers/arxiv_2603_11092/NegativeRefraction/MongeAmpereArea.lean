module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_11092.NegativeRefraction.HemisphereChart

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical Surface Area Element and Jacobian Inequality

Formalizes the open Euclidean unit ball `unitBall`, signed hemisphere subsets `hemisphereSet` and
`hemisphereLiftSet`, the exact spherical surface area element `dS_{S^m} = (1 / √(1 - ‖x‖²)) dx`,
change-of-variables integration on hemispheres, and the local Jacobian inequality `(5.5)` from
the spherical energy inequality in Section 5 of Haokun Sui and Feida Jiang, *Far field refraction
problem with loss of energy in negative refractive index material* (`arXiv:2603.11092v1`).

## Main declarations

* **Hemisphere chart sets and projections**: `unitBall`, `mem_unitBall_iff`, `isOpen_unitBall`,
  `hemisphereSet`, `mem_hemisphereSet_iff`, `isOpen_hemisphereSet`, `sphereProj`,
  `sphereProj_apply`, `hemisphereLiftSet`, `mem_hemisphereLiftSet_iff`,
  `measurableSet_hemisphereLiftSet`, `sphereProj_sq_add_last_sq`, `eq_hemisphereUnit_sphereProj`,
  `hemisphereLiftSet_one_eq_image`.
* **Spherical area element and change of variables (`(5.4)`)**:
  `sphereMeasure_hemisphereLiftSet`, `map_hemisphereUnit_withDensity_eq_restrict_sphereMeasure`,
  `setIntegral_hemisphereLiftSet`.
* **Jacobian inequality (`(5.3)`–`(5.5)`)**: `jacobian_bound_of_energy_inequality`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 5
(`\label{5.3}`–`\label{5.5}`).

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### 1. Hemisphere Chart Sets and Projections -/

/-- The open unit Euclidean ball `{x : Fin m → ℝ | x ⬝ᵥ x < 1}` in `Fin m → ℝ`. -/
def unitBall (m : ℕ) : Set (Fin m → ℝ) :=
  {x : Fin m → ℝ | x ⬝ᵥ x < 1}

/-- Membership characterization for `unitBall m`. -/
theorem mem_unitBall_iff {m : ℕ} {x : Fin m → ℝ} : x ∈ unitBall m ↔ x ⬝ᵥ x < 1 :=
  Iff.rfl

/-- `unitBall m` is open in `Fin m → ℝ`. -/
theorem isOpen_unitBall (m : ℕ) : IsOpen (unitBall m) :=
  isOpen_lt (continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_dotProduct continuousAt_id continuousAt_id) continuous_const

/-- The open signed hemisphere `{u : UnitSphere (m + 1) | 0 < sgn * u (Fin.last m)}`. -/
def hemisphereSet (m : ℕ) (sgn : ℝ) : Set (UnitSphere (m + 1)) :=
  {u | 0 < sgn * (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)}

/-- Membership characterization for `hemisphereSet m sgn`. -/
theorem mem_hemisphereSet_iff {m : ℕ} {sgn : ℝ} {u : UnitSphere (m + 1)} :
    u ∈ hemisphereSet m sgn ↔ 0 < sgn * (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) :=
  Iff.rfl

/-- `hemisphereSet m sgn` is open in `UnitSphere (m + 1)`. -/
theorem isOpen_hemisphereSet (m : ℕ) (sgn : ℝ) : IsOpen (hemisphereSet m sgn) :=
  isOpen_lt continuous_const (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).comp continuous_subtype_val))

/-- Orthogonal projection of a unit sphere point onto its first `m` coordinates. -/
def sphereProj {m : ℕ} (u : UnitSphere (m + 1)) : Fin m → ℝ :=
  fun i ↦ (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i)

/-- Coordinate evaluation of `sphereProj`. -/
theorem sphereProj_apply {m : ℕ} (u : UnitSphere (m + 1)) (i : Fin m) :
    sphereProj u i = (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i) :=
  rfl

/-- The hemisphere subset lying over `S : Set (Fin m → ℝ)`. -/
def hemisphereLiftSet {m : ℕ} (sgn : ℝ) (S : Set (Fin m → ℝ)) : Set (UnitSphere (m + 1)) :=
  {u ∈ hemisphereSet m sgn | sphereProj u ∈ S}

/-- Membership characterization for `hemisphereLiftSet sgn S`. -/
theorem mem_hemisphereLiftSet_iff {m : ℕ} {sgn : ℝ} {S : Set (Fin m → ℝ)} {u : UnitSphere (m + 1)} :
    u ∈ hemisphereLiftSet sgn S ↔ u ∈ hemisphereSet m sgn ∧ sphereProj u ∈ S :=
  Iff.rfl

/-- `hemisphereLiftSet sgn S` is measurable whenever `S` is measurable. -/
theorem measurableSet_hemisphereLiftSet {m : ℕ} (sgn : ℝ) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S) : MeasurableSet (hemisphereLiftSet sgn S) :=
  (isOpen_hemisphereSet m sgn).measurableSet.inter (hS.preimage
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.castSucc i)).comp
      continuous_subtype_val).measurable)

/-- Unit-sphere norm identity `sphereProj u ⬝ᵥ sphereProj u + u_last ^ 2 = 1`. -/
theorem sphereProj_sq_add_last_sq {m : ℕ} (u : UnitSphere (m + 1)) :
    sphereProj u ⬝ᵥ sphereProj u +
      ((u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)) ^ 2 = 1 := by
  have h1 : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere, one_pow]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_castSucc] at h1
  simpa [sphereProj, dotProduct, sq] using h1

/-- Chart inversion on `hemisphereSet m sgn`: `sphereProj u ∈ unitBall m` and `hemisphereUnit`
recovers `u`. -/
theorem eq_hemisphereUnit_sphereProj {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {u : UnitSphere (m + 1)} (hu : u ∈ hemisphereSet m sgn) :
    sphereProj u ∈ unitBall m ∧
      (u : EuclideanSpace ℝ (Fin (m + 1))) = hemisphereLift sgn (sphereProj u) ∧
      hemisphereUnit sgn hsgn (sphereProj u) = u := by
  have hsq := sphereProj_sq_add_last_sq u
  have hpos : 0 < sgn * (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) := hu
  have hx_lt : sphereProj u ∈ unitBall m := by
    change sphereProj u ⬝ᵥ sphereProj u < 1
    linarith [sq_pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos :
      (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) ≠ 0)]
  have hlast : (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) =
      sgn * Real.sqrt (1 - sphereProj u ⬝ᵥ sphereProj u) := by
    have h2 := Real.sqrt_sq hpos.le
    rw [show (sgn * (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)) ^ 2 =
      1 - sphereProj u ⬝ᵥ sphereProj u by rw [mul_pow, hsgn, one_mul]; linarith] at h2
    rw [h2, ← mul_assoc, ← sq, hsgn, one_mul]
  have hcoe : (u : EuclideanSpace ℝ (Fin (m + 1))) = hemisphereLift sgn (sphereProj u) := by
    ext i
    refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [sphereProj]) i
  exact ⟨hx_lt, hcoe, Subtype.ext (by rw [hemisphereUnit_coe_of_le hsgn hx_lt.le, hcoe])⟩

/-- Upper hemisphere lift set `hemisphereLiftSet 1 S` equals the image `upperSphereUnit '' S`
when `S ⊆ unitBall m`. -/
theorem hemisphereLiftSet_one_eq_image {m : ℕ} {S : Set (Fin m → ℝ)} (hS : S ⊆ unitBall m) :
    hemisphereLiftSet 1 S = upperSphereUnit '' S := by
  ext u
  constructor
  · rintro ⟨hu, hx⟩
    exact ⟨sphereProj u, hx, by
      simpa [upperSphereUnit_eq] using
        (eq_hemisphereUnit_sphereProj (sgn := 1) (by norm_num) hu).2.2⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_lt : x ⬝ᵥ x < 1 := hS hx
    have hsp : sphereProj (upperSphereUnit x) = x := by
      ext i; simp [sphereProj, upperSphereUnit_coe_of_le hx_lt.le]
    refine ⟨?_, ?_⟩
    · simp only [hemisphereSet, Set.mem_ofPred_eq, one_mul,
        upperSphereUnit_coe_of_le hx_lt.le, upperSphereLift_last]
      exact Real.sqrt_pos.mpr (sub_pos.mpr hx_lt)
    · rwa [hsp]

/-! ### 2. Spherical Surface Measure Area Element and Change of Variables (`(5.4)`) -/

private lemma measurable_ofReal_one_div_sqrt_one_sub_dot (m : ℕ) :
    Measurable (fun x : Fin m → ℝ ↦ ENNReal.ofReal (1 / Real.sqrt (1 - x ⬝ᵥ x))) :=
  ENNReal.measurable_ofReal.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
    ((continuous_const.sub (continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_dotProduct continuousAt_id continuousAt_id)).measurable)))

/-- Exact spherical surface area element `dS_{S^m} = (1 / √(1 - ‖x‖²)) dx` on a hemisphere
chart (Eq. `(5.4)`). -/
theorem sphereMeasure_hemisphereLiftSet {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {S : Set (Fin m → ℝ)} (hS_sub : S ⊆ unitBall m) (hS_meas : MeasurableSet S) :
    sphereMeasure (m + 1) (hemisphereLiftSet sgn S) =
      ∫⁻ x in S, ENNReal.ofReal (1 / Real.sqrt (1 - x ⬝ᵥ x)) ∂volume := by
  rw [sphereMeasure_def, Measure.toSphere_apply' _ (measurableSet_hemisphereLiftSet sgn hS_meas),
    finrank_euclideanSpace_fin]
  let P : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castSucc i)
  let ψ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun z ↦ z (Fin.last m) • (EuclideanSpace.equiv (Fin (m + 1)) ℝ) (hemisphereLift sgn (P z))
  let e_split : (Fin (m + 1) → ℝ) ≃ᵐ (ℝ × (Fin m → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let D : Set (Fin (m + 1) → ℝ) := e_split ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ S)
  have hD_meas : MeasurableSet D := (measurableSet_Ioo.prod hS_meas).preimage e_split.measurable
  have hP_init : ∀ z : Fin (m + 1) → ℝ, Fin.init z = P z := fun _ ↦ funext fun _ ↦ rfl
  have he_split : ∀ z : Fin (m + 1) → ℝ, e_split z = (z (Fin.last m), P z) := fun z ↦ by
    ext <;> simp [e_split, hP_init]
  have him_eq : WithLp.ofLp '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' hemisphereLiftSet sgn S)) =
      ψ '' D := by
    ext w
    constructor
    · rintro ⟨_, ⟨r, hr, _, ⟨u, ⟨huH, huS⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Fin.snoc (sphereProj u) r, ?_, ?_⟩
      · rw [Set.mem_preimage, he_split]
        exact ⟨by simpa [Fin.snoc_last] using hr,
          by convert huS using 1; ext j; simp [P, Fin.snoc_castSucc]⟩
      · simp only [ψ, Fin.snoc_last]
        rw [show P (Fin.snoc (sphereProj u) r) = sphereProj u from
            funext fun j ↦ by simp [P, Fin.snoc_castSucc],
          ← (eq_hemisphereUnit_sphereProj hsgn huH).2.1]
        rfl
    · rintro ⟨z, hzD, rfl⟩
      rw [Set.mem_preimage, he_split] at hzD
      let u : UnitSphere (m + 1) := ⟨hemisphereLift sgn (P z),
        mem_sphere_zero_iff_norm.mpr (hemisphereLift_norm_eq_one hsgn (hS_sub hzD.2).le)⟩
      refine ⟨z (Fin.last m) • (u : EuclideanSpace ℝ (Fin (m + 1))),
        ⟨z (Fin.last m), hzD.1, (u : EuclideanSpace ℝ (Fin (m + 1))), ⟨u, ?_, rfl⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [hemisphereSet, Set.mem_ofPred_eq, u, hemisphereLift_last,
          ← mul_assoc, ← sq, hsgn, one_mul]
        exact Real.sqrt_pos.mpr (sub_pos.mpr (hS_sub hzD.2))
      · convert hzD.2 using 1
        ext j
        simp [sphereProj, u]
  have hinj : InjOn ψ D := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [Set.mem_preimage, he_split] at hz₁ hz₂
    have hlift := congrArg (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm heq
    simp only [ψ, map_smul, ContinuousLinearEquiv.symm_apply_apply] at hlift
    have hnorm := congrArg norm hlift
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hz₁.1.1.le, Real.norm_of_nonneg hz₂.1.1.le,
      hemisphereLift_norm_eq_one hsgn (hS_sub hz₁.2).le,
      hemisphereLift_norm_eq_one hsgn (hS_sub hz₂.2).le, mul_one, mul_one] at hnorm
    have hvec : hemisphereLift sgn (P z₁) = hemisphereLift sgn (P z₂) := by
      rw [show z₁ (Fin.last m) = z₂ (Fin.last m) from hnorm] at hlift
      exact smul_right_injective _ hz₂.1.1.ne' hlift
    ext i
    refine Fin.lastCases hnorm (fun j ↦ ?_) i
    simpa [P] using
      congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (Fin.castSucc j)) hvec
  let ψ' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun z ↦
    z (Fin.last m) • ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap.comp
      (((liftVecCLM m).comp ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
        ((-sgn / Real.sqrt (1 - P z ⬝ᵥ P z)) • dotProductCLM (P z)))).comp P)) +
    (ContinuousLinearMap.proj (Fin.last m)).smulRight
      ((EuclideanSpace.equiv (Fin (m + 1)) ℝ) (hemisphereLift sgn (P z)))
  have hderiv : ∀ z ∈ D, HasFDerivAt ψ (ψ' z) z := fun z hzD ↦ by
    rw [Set.mem_preimage, he_split] at hzD
    exact (hasFDerivAt_apply (Fin.last m) z).smul
      ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).hasFDerivAt.comp z
        ((hasFDerivAt_hemisphereLift sgn (hS_sub hzD.2)).comp z P.hasFDerivAt))
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' hemisphereLiftSet sgn S)) =
      (volume : Measure (Fin (m + 1) → ℝ)) (ψ '' D) := by
    have hmp := (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage (s := ψ '' D)
      (measurable_image_of_fderivWithin hD_meas
        (fun z hz ↦ (hderiv z hz).hasFDerivWithinAt) hinj).nullMeasurableSet
    rw [← hmp, ← him_eq]
    congr 1
    exact (Set.preimage_image_eq _ fun _ _ h ↦ by ext i; exact congrFun h i).symm
  have hdet : ∀ z ∈ D, |(ψ' z).det| = z (Fin.last m) ^ m / Real.sqrt (1 - P z ⬝ᵥ P z) := by
    intro z hzD
    rw [Set.mem_preimage, he_split] at hzD
    set r := z (Fin.last m)
    set x := P z
    have h1x : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr (hS_sub hzD.2)
    have hs_pos : 0 < Real.sqrt (1 - x ⬝ᵥ x) := Real.sqrt_pos.mpr h1x
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix' (ψ' z : _ →ₗ[ℝ] _)
    let y : Fin (m + 1) → ℝ := Fin.snoc x (sgn * Real.sqrt (1 - x ⬝ᵥ x))
    have hy_last : y (Fin.last m) ≠ 0 := by
      have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by norm_num)] at hsgn; norm_num at hsgn
      simp [y, hsgn_ne, hs_pos.ne']
    have hy_norm : y ⬝ᵥ y = 1 := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, ← sq]
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt h1x.le,
        show ∑ i : Fin m, x i ^ 2 = x ⬝ᵥ x from by simp [dotProduct, sq]]
      ring
    have hM_last : ∀ i : Fin (m + 1), M i (Fin.last m) = y i := fun i ↦ by
      change (ψ' z) (Pi.single (Fin.last m) 1) i = y i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i <;>
        simp [ψ', y, x, P, hemisphereLift_def, liftVec_apply_equiv, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.castSucc_ne_last]
    have hM_cast : ∀ (k j : Fin m), M (Fin.castSucc k) (Fin.castSucc j) =
        if k = j then r else 0 := fun k j ↦ by
      change (ψ' z) (Pi.single (Fin.castSucc j) 1) (Fin.castSucc k) = if k = j then r else 0
      simp [ψ', r, P, liftVec_apply_equiv, Fin.snoc_castSucc, Pi.single_apply, eq_comm]
    have hOrtho : ∀ j : Fin m, (∑ i : Fin (m + 1), y i * M i (Fin.castSucc j)) = 0 := fun j ↦ by
      rw [Fin.sum_univ_castSucc,
        show ∑ k : Fin m, y (Fin.castSucc k) * M (Fin.castSucc k) (Fin.castSucc j) = x j * r by
          simp_rw [hM_cast]; simp [y, Fin.snoc_castSucc],
        show M (Fin.last m) (Fin.castSucc j) = r * (-sgn * x j / Real.sqrt (1 - x ⬝ᵥ x)) by
          change (ψ' z) (Pi.single (Fin.castSucc j) 1) (Fin.last m) = _
          simp only [ψ', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
            liftVecCLM_apply, dotProductCLM_apply, P, smul_eq_mul]
          simp [(Fin.castSucc_ne_last j).symm, dotProduct, Pi.single_apply, div_eq_mul_inv]
          dsimp [x, r, P]
          ring]
      simp only [y, Fin.snoc_last]
      field_simp [hs_pos.ne']
      rw [hsgn]
      ring
    have hsub_det : (M.submatrix Fin.castSucc Fin.castSucc).det = r ^ m := by
      rw [show M.submatrix Fin.castSucc Fin.castSucc = r • (1 : Matrix (Fin m) (Fin m) ℝ) by
        ext k j; simp [hM_cast, Matrix.one_apply],
        Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
      det_border_col_eq hy_last hy_norm hOrtho hM_last, hsub_det, abs_mul, abs_inv, abs_pow,
      abs_of_pos hzD.1.1]
    have hsgn_abs : |sgn| = 1 := by rw [← Real.sqrt_sq_eq_abs, hsgn, Real.sqrt_one]
    simp only [y, Fin.snoc_last, abs_mul, hsgn_abs, one_mul, abs_of_pos hs_pos, inv_mul_eq_div]
  rw [hvol_eq, ← lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hD_meas
    (fun z hz ↦ (hderiv z hz).hasFDerivWithinAt) hinj,
    setLIntegral_congr_fun hD_meas (fun z hz ↦ by rw [hdet z hz]),
    show ∫⁻ z in D, ENNReal.ofReal (z (Fin.last m) ^ m / Real.sqrt (1 - P z ⬝ᵥ P z)) ∂volume =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ S,
        ENNReal.ofReal (p.1 ^ m / Real.sqrt (1 - p.2 ⬝ᵥ p.2)) ∂volume by
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
        ).setLIntegral_comp_preimage_emb e_split.measurableEmbedding
        (fun p : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (p.1 ^ m / Real.sqrt (1 - p.2 ⬝ᵥ p.2)))
        (Set.Ioo (0 : ℝ) 1 ×ˢ S)]
      exact setLIntegral_congr_fun hD_meas fun z _ ↦ by simp [hP_init],
    setLIntegral_congr_fun (measurableSet_Ioo.prod hS_meas) fun p hp ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hp.1.1.le _), ← one_div],
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_g := measurable_ofReal_one_div_sqrt_one_sub_dot m
  have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ m)) :=
    (continuous_pow m).measurable.ennreal_ofReal
  rw [lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦
        ENNReal.ofReal (p.1 ^ m) * ENNReal.ofReal (1 / Real.sqrt (1 - p.2 ⬝ᵥ p.2)))
      (by exact ((hmeas_r.comp measurable_fst).mul (hmeas_g.comp measurable_snd)).aemeasurable)]
  simp_rw [lintegral_const_mul _ hmeas_g]
  rw [lintegral_mul_const _ hmeas_r]
  have hint_r : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ m) ∂volume =
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [show (1 / ((m : ℝ) + 1)) = ∫ r in Set.Ioo (0 : ℝ) 1, r ^ m by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        integral_pow]
      simp,
      ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow m).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ pow_nonneg hr.1.le _)]
  rw [hint_r, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_one_div_cancel (by positivity : (m : ℝ) + 1 ≠ 0), ENNReal.ofReal_one, one_mul]

/-- Pushforward of weighted Lebesgue volume on `unitBall m` by `hemisphereUnit sgn hsgn` equals
the restriction of `sphereMeasure (m + 1)` to `hemisphereSet m sgn`. -/
theorem map_hemisphereUnit_withDensity_eq_restrict_sphereMeasure {m : ℕ} {sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) :
    Measure.map (hemisphereUnit sgn hsgn) ((volume.restrict (unitBall m)).withDensity
      (fun x ↦ ENNReal.ofReal (1 / Real.sqrt (1 - x ⬝ᵥ x)))) =
      (sphereMeasure (m + 1)).restrict (hemisphereSet m sgn) := by
  ext T hT
  have hmeas_psi := (continuous_hemisphereUnit (m := m) sgn hsgn).measurable
  rw [Measure.map_apply hmeas_psi hT, Measure.restrict_apply hT,
    withDensity_apply _ (hT.preimage hmeas_psi), Measure.restrict_restrict (hT.preimage hmeas_psi),
    Set.inter_comm]
  rw [show T ∩ hemisphereSet m sgn =
      hemisphereLiftSet sgn (unitBall m ∩ hemisphereUnit sgn hsgn ⁻¹' T) by
      ext u
      constructor
      · rintro ⟨huT, huH⟩
        have ⟨hx, _, hEq⟩ := eq_hemisphereUnit_sphereProj hsgn huH
        exact ⟨huH, hx, by simpa [hEq] using huT⟩
      · rintro ⟨huH, _, huT⟩
        have ⟨_, _, hEq⟩ := eq_hemisphereUnit_sphereProj hsgn huH
        exact ⟨by simpa [hEq] using huT, huH⟩,
    sphereMeasure_hemisphereLiftSet hsgn Set.inter_subset_left
      ((isOpen_unitBall m).measurableSet.inter (hT.preimage hmeas_psi))]

private lemma map_withDensity_restrict_hemisphere {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {S : Set (Fin m → ℝ)} (hS_sub : S ⊆ unitBall m) (hS_meas : MeasurableSet S) :
    ((volume.restrict S).withDensity
      (fun x ↦ ENNReal.ofReal (1 / Real.sqrt (1 - x ⬝ᵥ x)))).map (hemisphereUnit sgn hsgn) =
      (sphereMeasure (m + 1)).restrict (hemisphereLiftSet sgn S) := by
  have hmeas_lift := measurableSet_hemisphereLiftSet sgn hS_meas
  have hpre : unitBall m ∩ hemisphereUnit sgn hsgn ⁻¹' hemisphereLiftSet sgn S = S := by
    have hsp : ∀ x : Fin m → ℝ, x ⬝ᵥ x < 1 → sphereProj (hemisphereUnit sgn hsgn x) = x :=
      fun x hx ↦ funext fun i ↦ by simp [sphereProj, hemisphereUnit_coe_of_le hsgn hx.le]
    ext x
    constructor
    · rintro ⟨hx, -, hxS⟩; rwa [← hsp x hx]
    · intro hxS
      have hx : x ⬝ᵥ x < 1 := hS_sub hxS
      refine ⟨hx, ?_, ?_⟩
      · simp only [hemisphereSet, Set.mem_ofPred_eq, hemisphereUnit_coe_of_le hsgn hx.le,
          hemisphereLift_last, ← mul_assoc, ← sq, hsgn, one_mul]
        exact Real.sqrt_pos.mpr (sub_pos.mpr hx)
      · rwa [hsp x hx]
  rw [show (sphereMeasure (m + 1)).restrict (hemisphereLiftSet sgn S) =
      ((sphereMeasure (m + 1)).restrict (hemisphereSet m sgn)).restrict (hemisphereLiftSet sgn S) by
      rw [Measure.restrict_restrict hmeas_lift, Set.inter_eq_self_of_subset_left
        (show hemisphereLiftSet sgn S ⊆ hemisphereSet m sgn from fun _ hu ↦ hu.1)],
    ← map_hemisphereUnit_withDensity_eq_restrict_sphereMeasure (m := m) hsgn,
    Measure.restrict_map (continuous_hemisphereUnit sgn hsgn).measurable hmeas_lift,
    restrict_withDensity (hmeas_lift.preimage (continuous_hemisphereUnit sgn hsgn).measurable),
    Measure.restrict_restrict (hmeas_lift.preimage (continuous_hemisphereUnit sgn hsgn).measurable),
    Set.inter_comm, hpre]

/-- Change-of-variables formula for Bochner integrals over `hemisphereLiftSet sgn S`. -/
theorem setIntegral_hemisphereLiftSet {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {S : Set (Fin m → ℝ)} (hS_sub : S ⊆ unitBall m) (hS_meas : MeasurableSet S)
    {g : UnitSphere (m + 1) → ℝ}
    (hg : AEStronglyMeasurable g ((sphereMeasure (m + 1)).restrict (hemisphereLiftSet sgn S))) :
    ∫ u in hemisphereLiftSet sgn S, g u ∂(sphereMeasure (m + 1)) =
      ∫ x in S, (1 / Real.sqrt (1 - x ⬝ᵥ x)) * g (hemisphereUnit sgn hsgn x) := by
  have hmap_res := map_withDensity_restrict_hemisphere hsgn hS_sub hS_meas
  rw [← hmap_res, integral_map (continuous_hemisphereUnit sgn hsgn).aemeasurable
    (by rw [hmap_res]; exact hg), ← restrict_withDensity hS_meas,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_ofReal_one_div_sqrt_one_sub_dot m) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      _ hS_meas]
  exact setIntegral_congr_fun hS_meas fun x _ ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma integrableOn_hemisphereLiftSet {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {S : Set (Fin m → ℝ)} (hS_sub : S ⊆ unitBall m) (hS_meas : MeasurableSet S)
    {g : UnitSphere (m + 1) → ℝ}
    (hg : IntegrableOn g (hemisphereLiftSet sgn S) (sphereMeasure (m + 1))) :
    IntegrableOn (fun x ↦ (1 / Real.sqrt (1 - x ⬝ᵥ x)) * g (hemisphereUnit sgn hsgn x))
      S volume := by
  have hmap_res := map_withDensity_restrict_hemisphere hsgn hS_sub hS_meas
  have h1 := (integrable_map_measure (by rw [hmap_res]; exact hg.aestronglyMeasurable)
    (continuous_hemisphereUnit sgn hsgn).aemeasurable).mp (by rwa [hmap_res])
  rw [integrable_withDensity_iff (measurable_ofReal_one_div_sqrt_one_sub_dot m)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  exact h1.congr (ae_restrict_of_forall_mem hS_meas fun x _ ↦ by
    dsimp only; rw [Function.comp_apply, ENNReal.toReal_ofReal (by positivity), mul_comm])

/-! ### 3. Local Jacobian Inequality from the Spherical Energy Inequality (`(5.5)`) -/

/-- **Jacobian inequality `(5.5)`**: derived from the spherical energy inequality
`∫_{T(U)} g ≤ ∫_U f t_Γ` via `(5.4)`, change of variables, and differentiation at `x₀`. -/
theorem jacobian_bound_of_energy_inequality {m : ℕ} {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀)
    (hU₀_sub : U₀ ⊆ unitBall m) {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U₀)
    {T : (Fin m → ℝ) → UnitSphere (m + 1)} (hT_inj : InjOn T U₀)
    (hDiff : ∀ x ∈ U₀, DifferentiableAt ℝ
      (fun u i ↦ (T u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i)) x)
    (hDetCont : ContinuousAt (fun x ↦ (fderiv ℝ
      (fun u i ↦ (T u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i)) x).det) x₀)
    (hContT : ContinuousAt T x₀)
    (hy_last : (T x₀ : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) ≠ 0)
    {f t g : UnitSphere (m + 1) → ℝ}
    (hf_int : IntegrableOn (fun u ↦ f u * t u) (upperSphereUnit '' U₀) (sphereMeasure (m + 1)))
    (hg_int : IntegrableOn g (T '' U₀) (sphereMeasure (m + 1)))
    (hf_cont : ContinuousAt f (upperSphereUnit x₀)) (ht_cont : ContinuousAt t (upperSphereUnit x₀))
    (hg_cont : ContinuousAt g (T x₀)) (hg_pos : 0 < g (T x₀))
    (hEnergy : ∀ U, IsOpen U → U ⊆ U₀ →
      ∫ u in T '' U, g u ∂(sphereMeasure (m + 1)) ≤
        ∫ u in upperSphereUnit '' U, f u * t u ∂(sphereMeasure (m + 1))) :
    |((T x₀ : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m))⁻¹ *
        (fderiv ℝ (fun u i ↦ (T u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i)) x₀).det| ≤
      f (upperSphereUnit x₀) * t (upperSphereUnit x₀) /
        (Real.sqrt (1 - x₀ ⬝ᵥ x₀) * g (T x₀)) := by
  let y : (Fin m → ℝ) → (Fin m → ℝ) := fun u i ↦
    (T u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.castSucc i)
  let y_last : (Fin m → ℝ) → ℝ := fun u ↦ (T u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)
  let sgn : ℝ := if 0 < y_last x₀ then 1 else -1
  have hsgn : sgn ^ 2 = 1 := by by_cases h : 0 < y_last x₀ <;> simp [sgn, h]
  have hsgn_pos : 0 < sgn * y_last x₀ := by
    by_cases h : 0 < y_last x₀
    · simp [sgn, h]
    · have hlt : y_last x₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hy_last
      simp only [sgn, h, ↓reduceIte]
      linarith
  have hCont_last : ContinuousAt (fun x ↦ sgn * y_last x) x₀ :=
    continuousAt_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp hContT))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp
    ((hU₀_open.eventually_mem hx₀).and
      (hCont_last.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hsgn_pos)))
  let A : (Fin m → ℝ) → ℝ := fun x ↦ |(fderiv ℝ y x).det| * ((|y_last x|)⁻¹ * g (T x))
  let B : (Fin m → ℝ) → ℝ := fun x ↦
    (1 / Real.sqrt (1 - x ⬝ᵥ x)) * (f (upperSphereUnit x) * t (upperSphereUnit x))
  have hA_cont : ContinuousAt A x₀ :=
    hDetCont.abs.mul (((continuous_abs.continuousAt.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp hContT))).inv₀ (abs_ne_zero.mpr hy_last)).mul
      (hg_cont.comp hContT))
  have hB_cont : ContinuousAt B x₀ := by
    have hdot_c : Continuous (fun x : Fin m → ℝ ↦ x ⬝ᵥ x) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_dotProduct continuousAt_id continuousAt_id
    exact (continuousAt_const.div (continuousAt_const.sub hdot_c.continuousAt).sqrt
      (Real.sqrt_pos.mpr (sub_pos.mpr (hU₀_sub hx₀))).ne').mul
      ((hf_cont.comp (continuous_hemisphereUnit 1 (by norm_num)).continuousAt).mul
        (ht_cont.comp (continuous_hemisphereUnit 1 (by norm_num)).continuousAt))
  have hpt : A x₀ ≤ B x₀ := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp
      ((hA_cont.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
        (hB_cont.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    set r := min r₀ r₁
    let U := Metric.ball x₀ r
    have hU_r0 : U ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball (min_le_left _ _)
    have hU_r1 : U ⊆ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_right _ _)
    have hU_U0 : U ⊆ U₀ := fun x hxU ↦ (hr₀_ball (hU_r0 hxU)).1
    have hU_ball : U ⊆ unitBall m := hU_U0.trans hU₀_sub
    have hy_mem : ∀ x ∈ U, y x ∈ unitBall m ∧ T x = hemisphereUnit sgn hsgn (y x) ∧
        Real.sqrt (1 - y x ⬝ᵥ y x) = |y_last x| := fun x hxU ↦ by
      have ⟨h1, _, h3⟩ := eq_hemisphereUnit_sphereProj hsgn (hr₀_ball (hU_r0 hxU)).2
      have hsq := sphereProj_sq_add_last_sq (T x)
      exact ⟨h1, h3.symm, by rw [show y x = sphereProj (T x) from rfl,
        show 1 - sphereProj (T x) ⬝ᵥ sphereProj (T x) = y_last x ^ 2 by linarith,
        Real.sqrt_sq_eq_abs]⟩
    have hTU_eq : T '' U = hemisphereLiftSet sgn (y '' U) := by
      ext u
      constructor
      · rintro ⟨x, hxU, rfl⟩; exact ⟨(hr₀_ball (hU_r0 hxU)).2, ⟨x, hxU, rfl⟩⟩
      · rintro ⟨huH, x, hxU, hx_eq⟩
        rw [← (eq_hemisphereUnit_sphereProj hsgn huH).2.2, ← hx_eq, ← (hy_mem x hxU).2.1]
        exact ⟨x, hxU, rfl⟩
    have hy_inj : InjOn y U := fun x₁ hx₁ x₂ hx₂ hxy ↦
      hT_inj (hU_U0 hx₁) (hU_U0 hx₂) (by rw [(hy_mem x₁ hx₁).2.1, (hy_mem x₂ hx₂).2.1, hxy])
    have hy_deriv : ∀ x ∈ U, HasFDerivWithinAt y (fderiv ℝ y x) U x :=
      fun x hxU ↦ (hDiff x (hU_U0 hxU)).hasFDerivAt.hasFDerivWithinAt
    have hyU_meas := measurable_image_of_fderivWithin isOpen_ball.measurableSet hy_deriv hy_inj
    have hyU_sub : y '' U ⊆ unitBall m := by rintro _ ⟨x, hxU, rfl⟩; exact (hy_mem x hxU).1
    have hE := hEnergy U isOpen_ball hU_U0
    rw [hTU_eq, ← hemisphereLiftSet_one_eq_image hU_ball] at hE
    have hg_U : IntegrableOn g (hemisphereLiftSet sgn (y '' U)) (sphereMeasure (m + 1)) := by
      rw [← hTU_eq]; exact hg_int.mono_set (Set.image_mono hU_U0)
    have hf_U : IntegrableOn (fun u ↦ f u * t u) (hemisphereLiftSet 1 U)
        (sphereMeasure (m + 1)) := by
      rw [hemisphereLiftSet_one_eq_image hU_ball]; exact hf_int.mono_set (Set.image_mono hU_U0)
    rw [setIntegral_hemisphereLiftSet hsgn hyU_sub hyU_meas hg_U.aestronglyMeasurable,
      setIntegral_hemisphereLiftSet (sgn := 1) (by norm_num) hU_ball isOpen_ball.measurableSet
        hf_U.aestronglyMeasurable,
      integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet hy_deriv
        hy_inj] at hE
    have hA_pt : ∀ x ∈ U, |(fderiv ℝ y x).det| •
        ((1 / Real.sqrt (1 - y x ⬝ᵥ y x)) * g (hemisphereUnit sgn hsgn (y x))) = A x :=
      fun x hxU ↦ by rw [smul_eq_mul, ← (hy_mem x hxU).2.1, (hy_mem x hxU).2.2]; simp [A, one_div]
    have hA_int : IntegrableOn A U volume :=
      ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume isOpen_ball.measurableSet
        hy_deriv hy_inj _).mp (integrableOn_hemisphereLiftSet hsgn hyU_sub hyU_meas hg_U)
      ).congr_fun hA_pt isOpen_ball.measurableSet
    have hB_int : IntegrableOn B U volume :=
      integrableOn_hemisphereLiftSet (sgn := 1) (by norm_num) hU_ball isOpen_ball.measurableSet hf_U
    have hvol_pos : 0 < volume.real U := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨x₀,
        Metric.mem_ball_self (lt_min hr₀_pos hr₁_pos)⟩) measure_ball_lt_top.ne
    have hlow : (A x₀ - ε / 2) * volume.real U ≤ ∫ x in U, A x := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hA_int
        isOpen_ball.measurableSet fun x hxU ↦ ?_
      have hd := (hr₁ (hU_r1 hxU)).1
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hhigh : ∫ x in U, B x ≤ (B x₀ + ε / 2) * volume.real U := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on hB_int (integrableOn_const measure_ball_lt_top.ne)
        isOpen_ball.measurableSet fun x hxU ↦ ?_
      have hd := (hr₁ (hU_r1 hxU)).2
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hAB : ∫ x in U, A x ≤ ∫ x in U, B x := by
      rw [setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ (hA_pt x hx).symm]
      exact hE
    linarith [le_of_mul_le_mul_right (hlow.trans (hAB.trans hhigh)) hvol_pos]
  rw [← show |(y_last x₀)⁻¹ * (fderiv ℝ y x₀).det| * g (T x₀) = A x₀ by
    simp only [A, abs_mul, abs_inv]; ring] at hpt
  convert (le_div_iff₀ hg_pos).mpr hpt using 1
  simp only [B, one_div]
  field_simp [hg_pos.ne']

end Papers.arxiv_2603_11092

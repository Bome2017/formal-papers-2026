module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.OctonionFano
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# $\mathrm{SU}(3)$ Stabilizer of a Unit Imaginary Octonion in $G_2$

Formalizes `lem:G2-stabilizer-SU3` from Grigorian (arXiv:2606.08299): for a unit imaginary
octonion $u \in \mathrm{Im}\,\mathbb{O}$, the cross product $J_u(v) = u \times v$ endows the
orthogonal complement $u^\perp \subset \mathrm{Im}\,\mathbb{O}$ with a $3$-dimensional complex
Hermitian structure (`UnitImagPerp u hu`), and the stabilizer `imagStabilizer u` of $u$ in
$G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$ acts on `UnitImagPerp u hu` by $\mathbb{C}$-linear
unitary transformations preserving `complexVolForm u hu`, yielding a group isomorphism
`imagStabilizerEquivSU3 u hu : imagStabilizer u ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ`.

## Main declarations

- `Papers.arxiv_2606_08299.imagStabilizer`: the stabilizer subgroup of $u$ in `AlgAut`.
- `Papers.arxiv_2606_08299.complexStruct`: the orthogonal complex structure $J_u(v) = u \times v$
  on `(ℝ ∙ u)ᗮ`.
- `Papers.arxiv_2606_08299.UnitImagPerp`: wrapper around `(ℝ ∙ u)ᗮ` carrying compatible
  `InnerProductSpace ℝ`, `Module ℂ`, `InnerProductSpace ℂ`, and `FiniteDimensional ℂ` instances.
- `Papers.arxiv_2606_08299.su3Basis`: a $\mathbb{C}$-orthonormal basis of `UnitImagPerp u hu`
  satisfying `(su3Basis u hu 0) × (su3Basis u hu 1) = su3Basis u hu 2`.
- `Papers.arxiv_2606_08299.complexVolForm`: the $\mathbb{C}$-trilinear alternating volume form
  $\Omega(x, y, z) = \langle x \times y, z \rangle - i \langle x \times y, J_u z \rangle$.
- `Papers.arxiv_2606_08299.imagStabilizerAction`: the unitary $\mathbb{C}$-linear action of
  `imagStabilizer u` on `UnitImagPerp u hu`.
- `Papers.arxiv_2606_08299.imagStabilizerEquivSU3`: group isomorphism
  `imagStabilizer u ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ` (`lem:G2-stabilizer-SU3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace

/-! ### Stabilizer in $G_2$ and the orthogonal complex structure $J_u$ -/

/-- The stabilizer subgroup of an imaginary octonion `u` in `AlgAut` ($G_2$). -/
def imagStabilizer (u : imaginary ℝ) : Subgroup AlgAut where
  carrier := {g : AlgAut | g.restrictImag u = u}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    change a.restrictImag (b.restrictImag u) = u
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, AlgAut.restrictImag_inv] at ha ⊢
    calc
      a.restrictImag⁻¹ u = a.restrictImag⁻¹ (a.restrictImag u) := by rw [ha]
      _ = u := a.restrictImag.symm_apply_apply u

@[simp]
theorem mem_imagStabilizer_iff (u : imaginary ℝ) (g : AlgAut) :
    g ∈ imagStabilizer u ↔ g.restrictImag u = u :=
  Iff.rfl

theorem imagStabilizer_map_mem_orthogonal {u : imaginary ℝ} {g : AlgAut}
    (hg : g ∈ imagStabilizer u) {v : imaginary ℝ} (hv : v ∈ (ℝ ∙ u)ᗮ) :
    g.restrictImag v ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv ⊢
  rw [← (mem_imagStabilizer_iff u g).mp hg, LinearIsometryEquiv.inner_map_map, hv]

/-- The cross-product endomorphism $J_u(v) = u \times v$ on the orthogonal complement
`(ℝ ∙ u)ᗮ` inside `imaginary ℝ`. -/
def complexStruct (u : imaginary ℝ) : (ℝ ∙ u)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ where
  toFun v := ⟨imaginaryCross u v.1, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_self_imaginaryCross_left u v.1⟩
  map_add' v₁ v₂ := Subtype.ext (imaginaryCross_add_right u v₁.1 v₂.1)
  map_smul' r v := Subtype.ext (imaginaryCross_smul_right r u v.1)

@[simp]
theorem coe_complexStruct_apply (u : imaginary ℝ) (v : (ℝ ∙ u)ᗮ) :
    ((complexStruct u v : (ℝ ∙ u)ᗮ) : imaginary ℝ) = imaginaryCross u v.1 := by
  rfl

@[simp]
theorem complexStruct_apply_complexStruct {u : imaginary ℝ} (hu : ‖u‖ = 1) (v : (ℝ ∙ u)ᗮ) :
    complexStruct u (complexStruct u v) = -v := by
  ext1
  rw [coe_complexStruct_apply, coe_complexStruct_apply,
    imaginaryCross_imaginaryCross_eq_smul_sub_smul]
  have huv : ⟪u, v.1⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
  rw [huv, zero_smul, hu, one_pow, one_smul, zero_sub, Submodule.coe_neg]

theorem complexStruct_comp_complexStruct {u : imaginary ℝ} (hu : ‖u‖ = 1) :
    (complexStruct u).comp (complexStruct u) = -LinearMap.id :=
  LinearMap.ext fun v ↦ complexStruct_apply_complexStruct hu v

theorem inner_complexStruct_left (u : imaginary ℝ) (x y : (ℝ ∙ u)ᗮ) :
    ⟪complexStruct u x, y⟫_ℝ = -⟪x, complexStruct u y⟫_ℝ := by
  change ⟪(complexStruct u x).1, y.1⟫_ℝ = -⟪x.1, (complexStruct u y).1⟫_ℝ
  rw [coe_complexStruct_apply, coe_complexStruct_apply,
    inner_imaginaryCross_rotate y.1 u x.1, imaginaryCross_swap u y.1, inner_neg_left,
    real_inner_comm x.1]

theorem inner_complexStruct_right (u : imaginary ℝ) (x y : (ℝ ∙ u)ᗮ) :
    ⟪x, complexStruct u y⟫_ℝ = -⟪complexStruct u x, y⟫_ℝ := by
  rw [inner_complexStruct_left, neg_neg]

theorem inner_self_complexStruct (u : imaginary ℝ) (x : (ℝ ∙ u)ᗮ) :
    ⟪x, complexStruct u x⟫_ℝ = 0 := by
  linarith [inner_complexStruct_left u x x, real_inner_comm x (complexStruct u x)]

theorem inner_complexStruct_complexStruct {u : imaginary ℝ} (hu : ‖u‖ = 1) (x y : (ℝ ∙ u)ᗮ) :
    ⟪complexStruct u x, complexStruct u y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_complexStruct_left, complexStruct_apply_complexStruct hu, inner_neg_right, neg_neg]

theorem norm_complexStruct {u : imaginary ℝ} (hu : ‖u‖ = 1) (x : (ℝ ∙ u)ᗮ) :
    ‖complexStruct u x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_complexStruct_complexStruct hu]

theorem imagStabilizer_comm_complexStruct {u : imaginary ℝ} {g : AlgAut}
    (hg : g ∈ imagStabilizer u) (v : (ℝ ∙ u)ᗮ) :
    g.restrictImag (complexStruct u v).1 =
      (complexStruct u ⟨g.restrictImag v.1, imagStabilizer_map_mem_orthogonal hg v.2⟩).1 := by
  rw [coe_complexStruct_apply, coe_complexStruct_apply, AlgAut.map_imaginaryCross,
    (mem_imagStabilizer_iff u g).mp hg]

/-! ### The complex 3-dimensional Hermitian space `UnitImagPerp u hu` -/

/-- Wrapper around `(ℝ ∙ u)ᗮ` carrying the complex Hermitian structure induced by
$J_u(v) = u \times v$ for a unit imaginary octonion `u`. -/
@[ext]
structure UnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) where
  /-- The underlying vector in the orthogonal complement `(ℝ ∙ u)ᗮ` inside `imaginary ℝ`. -/
  val : (ℝ ∙ u)ᗮ

section UnitImagPerpInstances

instance instZeroUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) : Zero (UnitImagPerp u hu) :=
  ⟨⟨0⟩⟩

instance instAddUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) : Add (UnitImagPerp u hu) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNegUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) : Neg (UnitImagPerp u hu) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSubUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) : Sub (UnitImagPerp u hu) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMulNatUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    SMul ℕ (UnitImagPerp u hu) :=
  ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMulIntUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    SMul ℤ (UnitImagPerp u hu) :=
  ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance instSMulRealUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    SMul ℝ (UnitImagPerp u hu) :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instSMulComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    SMul ℂ (UnitImagPerp u hu) :=
  ⟨fun c x ↦ ⟨c.re • x.val + c.im • complexStruct u x.val⟩⟩

@[simp]
theorem UnitImagPerp.val_zero {u : imaginary ℝ} {hu : ‖u‖ = 1} :
    (0 : UnitImagPerp u hu).val = 0 := by rfl

@[simp]
theorem UnitImagPerp.val_add {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) : (x + y).val = x.val + y.val := by rfl

@[simp]
theorem UnitImagPerp.val_neg {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x : UnitImagPerp u hu) : (-x).val = -x.val := by rfl

@[simp]
theorem UnitImagPerp.val_sub {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) : (x - y).val = x.val - y.val := by rfl

@[simp]
theorem UnitImagPerp.val_smul_real {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (r : ℝ) (x : UnitImagPerp u hu) :
    (r • x).val = r • x.val := by rfl

@[simp]
theorem UnitImagPerp.val_smul_complex {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (c : ℂ) (x : UnitImagPerp u hu) :
    (c • x).val = c.re • x.val + c.im • complexStruct u x.val := by rfl

theorem UnitImagPerp.val_I_smul {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x : UnitImagPerp u hu) :
    (Complex.I • x).val = complexStruct u x.val := by
  simp

instance instAddCommGroupUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    AddCommGroup (UnitImagPerp u hu) where
  add_assoc x y z := UnitImagPerp.ext (add_assoc x.val y.val z.val)
  zero_add x := UnitImagPerp.ext (zero_add x.val)
  add_zero x := UnitImagPerp.ext (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := UnitImagPerp.ext (zero_nsmul x.val)
  nsmul_succ n x := UnitImagPerp.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := UnitImagPerp.ext (sub_eq_add_neg x.val y.val)
  zsmul := (· • ·)
  zsmul_zero' x := UnitImagPerp.ext (zero_zsmul x.val)
  zsmul_succ' n x := UnitImagPerp.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := UnitImagPerp.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := UnitImagPerp.ext (neg_add_cancel x.val)
  add_comm x y := UnitImagPerp.ext (add_comm x.val y.val)

instance instNormedAddCommGroupUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    NormedAddCommGroup (UnitImagPerp u hu) :=
  { MetricSpace.induced UnitImagPerp.val (fun _ _ h ↦ UnitImagPerp.ext h) inferInstance with
    norm x := ‖x.val‖
    dist_eq x y := by
      change dist x.val y.val = ‖(-x + y).val‖
      rw [UnitImagPerp.val_add, UnitImagPerp.val_neg, dist_eq_norm, norm_sub_rev,
        sub_eq_add_neg, add_comm] }

theorem UnitImagPerp.norm_val {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x : UnitImagPerp u hu) : ‖x.val‖ = ‖x‖ := by rfl

instance instModuleRealUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Module ℝ (UnitImagPerp u hu) where
  one_smul x := UnitImagPerp.ext (one_smul ℝ x.val)
  mul_smul r s x := UnitImagPerp.ext (mul_smul r s x.val)
  smul_zero r := UnitImagPerp.ext (smul_zero r)
  smul_add r x y := UnitImagPerp.ext (smul_add r x.val y.val)
  add_smul r s x := UnitImagPerp.ext (add_smul r s x.val)
  zero_smul x := UnitImagPerp.ext (zero_smul ℝ x.val)

instance instInnerRealUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Inner ℝ (UnitImagPerp u hu) where
  inner x y := ⟪x.val, y.val⟫_ℝ

@[simp]
theorem UnitImagPerp.real_inner_def {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) :
    ⟪x, y⟫_ℝ = ⟪x.val, y.val⟫_ℝ := by rfl

instance instInnerProductSpaceRealUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    InnerProductSpace ℝ (UnitImagPerp u hu) where
  norm_smul_le r x := norm_smul_le r x.val
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℝ) x.val
  conj_inner_symm x y := inner_conj_symm x.val y.val
  add_left x y z := inner_add_left x.val y.val z.val
  smul_left x y r := inner_smul_left x.val y.val r

instance instModuleComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Module ℂ (UnitImagPerp u hu) where
  one_smul x := UnitImagPerp.ext (by simp)
  mul_smul c d x := by
    apply UnitImagPerp.ext
    simp only [UnitImagPerp.val_smul_complex, Complex.mul_re, Complex.mul_im, map_add,
      map_smul, complexStruct_apply_complexStruct hu]
    module
  smul_zero c := UnitImagPerp.ext (by simp)
  smul_add c x y := by
    apply UnitImagPerp.ext
    simp only [UnitImagPerp.val_smul_complex, UnitImagPerp.val_add, map_add]
    module
  add_smul c d x := by
    apply UnitImagPerp.ext
    simp only [UnitImagPerp.val_smul_complex, UnitImagPerp.val_add, Complex.add_re,
      Complex.add_im]
    module
  zero_smul x := UnitImagPerp.ext (by simp)

instance instIsScalarTowerRealComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    IsScalarTower ℝ ℂ (UnitImagPerp u hu) where
  smul_assoc r c x := UnitImagPerp.ext (by
    simp only [UnitImagPerp.val_smul_complex, UnitImagPerp.val_smul_real, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    module)

instance instSMulCommClassRealComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    SMulCommClass ℝ ℂ (UnitImagPerp u hu) where
  smul_comm r c x := UnitImagPerp.ext (by
    simp only [UnitImagPerp.val_smul_real, UnitImagPerp.val_smul_complex, map_smul]
    module)

instance instInnerComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Inner ℂ (UnitImagPerp u hu) where
  inner x y := ⟨⟪x.val, y.val⟫_ℝ, -⟪x.val, complexStruct u y.val⟫_ℝ⟩

theorem UnitImagPerp.complex_inner_def {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) :
    ⟪x, y⟫_ℂ = ⟨⟪x.val, y.val⟫_ℝ, -⟪x.val, complexStruct u y.val⟫_ℝ⟩ := by rfl

@[simp]
theorem UnitImagPerp.complex_inner_re {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) :
    (⟪x, y⟫_ℂ).re = ⟪x.val, y.val⟫_ℝ := by rfl

@[simp]
theorem UnitImagPerp.complex_inner_im {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (x y : UnitImagPerp u hu) :
    (⟪x, y⟫_ℂ).im = -⟪x.val, complexStruct u y.val⟫_ℝ := by rfl

instance instInnerProductSpaceComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    InnerProductSpace ℂ (UnitImagPerp u hu) where
  norm_smul_le c x := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hperp : ⟪c.re • x.val, c.im • complexStruct u x.val⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_self_complexStruct, mul_zero,
        mul_zero]
    change ‖(c • x).val‖ ^ 2 ≤ (‖c‖ * ‖x.val‖) ^ 2
    rw [UnitImagPerp.val_smul_complex, norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_complexStruct hu, mul_pow, mul_pow,
      sq_abs, sq_abs, ← add_mul]
    have hcsq : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hcsq, ← mul_pow]
  norm_sq_eq_re_inner x := by
    change ‖x.val‖ ^ 2 = ⟪x.val, x.val⟫_ℝ
    exact (real_inner_self_eq_norm_sq x.val).symm
  conj_inner_symm x y := by
    rw [UnitImagPerp.complex_inner_def y x, UnitImagPerp.complex_inner_def x y]
    apply Complex.ext
    · rw [Complex.conj_re]
      exact real_inner_comm x.val y.val
    · rw [Complex.conj_im, neg_neg, inner_complexStruct_right, real_inner_comm]
  add_left x y z := by
    rw [UnitImagPerp.complex_inner_def (x + y) z, UnitImagPerp.complex_inner_def x z,
      UnitImagPerp.complex_inner_def y z, UnitImagPerp.val_add]
    apply Complex.ext
    · exact inner_add_left x.val y.val z.val
    · simp only [inner_add_left, Complex.add_im]
      ring
  smul_left x y c := by
    rw [UnitImagPerp.complex_inner_def (c • x) y, UnitImagPerp.complex_inner_def x y,
      UnitImagPerp.val_smul_complex]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, inner_add_left,
        real_inner_smul_left, inner_complexStruct_left]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, inner_add_left,
        real_inner_smul_left, inner_complexStruct_complexStruct hu]
      ring

end UnitImagPerpInstances

/-! ### A canonical $\mathbb{C}$-orthonormal basis of `UnitImagPerp u hu` -/

private theorem fanoBasis_norm_zero : ‖fanoBasis 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    orthonormal_iff_ite.1 fanoBasis.orthonormal]
  simp

private def baseAut (u : imaginary ℝ) (hu : ‖u‖ = 1) : AlgAut :=
  Classical.choose (AlgAut.exists_map_eq_of_norm_eq (a := fanoBasis 0) (a' := u)
    (by rw [fanoBasis_norm_zero, hu]))

private theorem baseAut_zero (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (baseAut u hu).restrictImag (fanoBasis 0) = u :=
  Classical.choose_spec (AlgAut.exists_map_eq_of_norm_eq (a := fanoBasis 0) (a' := u)
    (by rw [fanoBasis_norm_zero, hu]))

private def baseFrame (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 7) ℝ (imaginary ℝ) :=
  fanoBasis.map (baseAut u hu).restrictImag

private theorem baseFrame_zero (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    baseFrame u hu 0 = u := by
  rw [baseFrame, OrthonormalBasis.map_apply, baseAut_zero]

private theorem baseFrame_mem_perp (u : imaginary ℝ) (hu : ‖u‖ = 1) {k : Fin 7} (hk : k ≠ 0) :
    baseFrame u hu k ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  nth_rw 1 [← baseFrame_zero u hu]
  rw [orthonormal_iff_ite.1 (baseFrame u hu).orthonormal]
  simp [hk.symm]

private theorem imaginaryCross_fanoBasis_0_1 :
    imaginaryCross (fanoBasis 0) (fanoBasis 1) = fanoBasis 2 := by
  rw [imaginaryCross_fanoBasis]
  have h01 : ∀ k : Fin 7, g2TripleSign 0 1 k = if k = 2 then 1 else 0 := by decide
  simp [h01]

private theorem imaginaryCross_fanoBasis_0_3 :
    imaginaryCross (fanoBasis 0) (fanoBasis 3) = fanoBasis 4 := by
  rw [imaginaryCross_fanoBasis]
  have h03 : ∀ k : Fin 7, g2TripleSign 0 3 k = if k = 4 then 1 else 0 := by decide
  simp [h03]

private theorem imaginaryCross_fanoBasis_0_5 :
    imaginaryCross (fanoBasis 0) (fanoBasis 5) = fanoBasis 6 := by
  rw [imaginaryCross_fanoBasis]
  have h05 : ∀ k : Fin 7, g2TripleSign 0 5 k = if k = 6 then 1 else 0 := by decide
  simp [h05]

private theorem imaginaryCross_fanoBasis_1_3 :
    imaginaryCross (fanoBasis 1) (fanoBasis 3) = fanoBasis 5 := by
  rw [imaginaryCross_fanoBasis]
  have h13 : ∀ k : Fin 7, g2TripleSign 1 3 k = if k = 5 then 1 else 0 := by decide
  simp [h13]

private theorem complexStruct_baseFrame_1 (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (complexStruct u ⟨baseFrame u hu 1, baseFrame_mem_perp u hu (by decide)⟩).1 =
      baseFrame u hu 2 := by
  rw [coe_complexStruct_apply]
  nth_rw 1 [← baseFrame_zero u hu]
  simp only [baseFrame, OrthonormalBasis.map_apply, ← AlgAut.map_imaginaryCross,
    imaginaryCross_fanoBasis_0_1]

private theorem complexStruct_baseFrame_3 (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (complexStruct u ⟨baseFrame u hu 3, baseFrame_mem_perp u hu (by decide)⟩).1 =
      baseFrame u hu 4 := by
  rw [coe_complexStruct_apply]
  nth_rw 1 [← baseFrame_zero u hu]
  simp only [baseFrame, OrthonormalBasis.map_apply, ← AlgAut.map_imaginaryCross,
    imaginaryCross_fanoBasis_0_3]

private theorem complexStruct_baseFrame_5 (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (complexStruct u ⟨baseFrame u hu 5, baseFrame_mem_perp u hu (by decide)⟩).1 =
      baseFrame u hu 6 := by
  rw [coe_complexStruct_apply]
  nth_rw 1 [← baseFrame_zero u hu]
  simp only [baseFrame, OrthonormalBasis.map_apply, ← AlgAut.map_imaginaryCross,
    imaginaryCross_fanoBasis_0_5]

private def su3Vec (u : imaginary ℝ) (hu : ‖u‖ = 1) (k : Fin 3) : UnitImagPerp u hu :=
  match k with
  | 0 => ⟨⟨baseFrame u hu 1, baseFrame_mem_perp u hu (by decide)⟩⟩
  | 1 => ⟨⟨baseFrame u hu 3, baseFrame_mem_perp u hu (by decide)⟩⟩
  | 2 => ⟨⟨baseFrame u hu 5, baseFrame_mem_perp u hu (by decide)⟩⟩

private def su3Idx : Fin 3 → Fin 7
  | 0 => 1
  | 1 => 3
  | 2 => 5

private def su3JIdx : Fin 3 → Fin 7
  | 0 => 2
  | 1 => 4
  | 2 => 6

private theorem su3Vec_coe (u : imaginary ℝ) (hu : ‖u‖ = 1) (k : Fin 3) :
    (su3Vec u hu k).val.1 = baseFrame u hu (su3Idx k) := by
  fin_cases k <;> rfl

private theorem complexStruct_su3Vec_coe (u : imaginary ℝ) (hu : ‖u‖ = 1) (k : Fin 3) :
    (complexStruct u (su3Vec u hu k).val).1 = baseFrame u hu (su3JIdx k) := by
  fin_cases k
  · exact complexStruct_baseFrame_1 u hu
  · exact complexStruct_baseFrame_3 u hu
  · exact complexStruct_baseFrame_5 u hu

private theorem su3Idx_eq_iff (i j : Fin 3) : su3Idx i = su3Idx j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem su3Idx_ne_su3JIdx (i j : Fin 3) : su3Idx i ≠ su3JIdx j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem orthonormal_su3Vec (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Orthonormal ℂ (su3Vec u hu) := by
  rw [orthonormal_iff_ite]
  intro i j
  have horth := orthonormal_iff_ite.1 (baseFrame u hu).orthonormal
  apply Complex.ext
  · rw [UnitImagPerp.complex_inner_re, Submodule.coe_inner, su3Vec_coe, su3Vec_coe, horth]
    simp only [su3Idx_eq_iff]
    split_ifs <;> simp
  · rw [UnitImagPerp.complex_inner_im, Submodule.coe_inner, su3Vec_coe, complexStruct_su3Vec_coe,
      horth, ite_eq_right_iff.mpr (fun h ↦ absurd h (su3Idx_ne_su3JIdx i j)), neg_zero]
    split_ifs <;> simp

private theorem span_su3Vec (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    ⊤ ≤ Submodule.span ℂ (Set.range (su3Vec u hu)) := by
  intro x _
  have hsum : ∑ k : Fin 3, ⟪su3Vec u hu k, x⟫_ℂ • su3Vec u hu k = x := by
    apply UnitImagPerp.ext
    ext1
    have h7 := (baseFrame u hu).sum_repr' x.val.1
    have h0 : ⟪baseFrame u hu 0, x.val.1⟫_ℝ = 0 := by
      rw [baseFrame_zero]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.val.2
    have hre1 : (⟪su3Vec u hu 0, x⟫_ℂ).re = ⟪baseFrame u hu 1, x.val.1⟫_ℝ := by rfl
    have hre3 : (⟪su3Vec u hu 1, x⟫_ℂ).re = ⟪baseFrame u hu 3, x.val.1⟫_ℝ := by rfl
    have hre5 : (⟪su3Vec u hu 2, x⟫_ℂ).re = ⟪baseFrame u hu 5, x.val.1⟫_ℝ := by rfl
    have him2 : (⟪su3Vec u hu 0, x⟫_ℂ).im = ⟪baseFrame u hu 2, x.val.1⟫_ℝ := by
      rw [UnitImagPerp.complex_inner_im, inner_complexStruct_right, neg_neg,
        Submodule.coe_inner]
      change ⟪(complexStruct u (su3Vec u hu 0).val).1, x.val.1⟫_ℝ = _
      rw [show (su3Vec u hu 0).val = ⟨baseFrame u hu 1, baseFrame_mem_perp u hu (by decide)⟩
          from rfl,
        complexStruct_baseFrame_1]
    have him4 : (⟪su3Vec u hu 1, x⟫_ℂ).im = ⟪baseFrame u hu 4, x.val.1⟫_ℝ := by
      rw [UnitImagPerp.complex_inner_im, inner_complexStruct_right, neg_neg,
        Submodule.coe_inner]
      change ⟪(complexStruct u (su3Vec u hu 1).val).1, x.val.1⟫_ℝ = _
      rw [show (su3Vec u hu 1).val = ⟨baseFrame u hu 3, baseFrame_mem_perp u hu (by decide)⟩
          from rfl,
        complexStruct_baseFrame_3]
    have him6 : (⟪su3Vec u hu 2, x⟫_ℂ).im = ⟪baseFrame u hu 6, x.val.1⟫_ℝ := by
      rw [UnitImagPerp.complex_inner_im, inner_complexStruct_right, neg_neg,
        Submodule.coe_inner]
      change ⟪(complexStruct u (su3Vec u hu 2).val).1, x.val.1⟫_ℝ = _
      rw [show (su3Vec u hu 2).val = ⟨baseFrame u hu 5, baseFrame_mem_perp u hu (by decide)⟩
          from rfl,
        complexStruct_baseFrame_5]
    rw [Fin.sum_univ_three]
    simp only [UnitImagPerp.val_add, UnitImagPerp.val_smul_complex, Submodule.coe_add,
      SetLike.val_smul]
    rw [hre1, hre3, hre5, him2, him4, him6]
    dsimp only [su3Vec]
    rw [complexStruct_baseFrame_1, complexStruct_baseFrame_3, complexStruct_baseFrame_5]
    change _ = x.val.1
    conv_rhs => rw [← h7]
    simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.sum_univ_zero, add_zero, h0, zero_smul, zero_add]
    abel
  rw [← hsum]
  exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Canonical $\mathbb{C}$-orthonormal basis `(e₀, e₁, e₂)` of `UnitImagPerp u hu` satisfying
`e₀ × e₁ = e₂`. -/
def su3Basis (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 3) ℂ (UnitImagPerp u hu) :=
  OrthonormalBasis.mk (orthonormal_su3Vec u hu) (span_su3Vec u hu)

theorem su3Basis_cross (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    imaginaryCross (su3Basis u hu 0).val.1 (su3Basis u hu 1).val.1 =
      (su3Basis u hu 2).val.1 := by
  simp only [su3Basis, OrthonormalBasis.coe_mk, su3Vec, baseFrame, OrthonormalBasis.map_apply,
    ← AlgAut.map_imaginaryCross, imaginaryCross_fanoBasis_1_3]

theorem complexStruct_su3Basis_zero (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (complexStruct u (su3Basis u hu 0).val).1 = (Complex.I • su3Basis u hu 0).val.1 := by
  rw [UnitImagPerp.val_I_smul]

instance instFiniteDimensionalComplexUnitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    FiniteDimensional ℂ (UnitImagPerp u hu) :=
  Module.Finite.of_basis (su3Basis u hu).toBasis

@[simp]
theorem finrank_unitImagPerp (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    finrank ℂ (UnitImagPerp u hu) = 3 := by
  rw [Module.finrank_eq_card_basis (su3Basis u hu).toBasis, Fintype.card_fin]

/-! ### The $\mathbb{C}$-trilinear alternating volume form $\Omega$ -/

private theorem imaginaryCross_inner_complexStruct_eq_coassoc {u : imaginary ℝ}
    (x y z : (ℝ ∙ u)ᗮ) :
    ⟪imaginaryCross x.1 y.1, (complexStruct u z).1⟫_ℝ = coassociativeForm u x.1 y.1 z.1 := by
  have hxu : ⟪x.1, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2
  have hyu : ⟪y.1, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
  rw [coe_complexStruct_apply, inner_imaginaryCross_imaginaryCross, hxu, hyu, zero_mul, mul_zero,
    sub_zero, zero_add, ← neg_neg (coassociativeForm x.1 y.1 u z.1),
    ← coassociativeForm_swap_middle x.1 y.1 u z.1, coassociativeForm_swap_first u x.1 y.1 z.1,
    neg_neg]

private theorem inner_imaginaryCross_swap_right (a b c : imaginary ℝ) :
    ⟪imaginaryCross a c, b⟫_ℝ = -⟪imaginaryCross a b, c⟫_ℝ := by
  rw [← inner_imaginaryCross_rotate a c b, imaginaryCross_swap b c, inner_neg_left,
    inner_imaginaryCross_rotate a b c]

private def complexVolRealMulti (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ UnitImagPerp u hu) ℂ where
  toFun v := ⟨⟪imaginaryCross (v 0).val.1 (v 1).val.1, (v 2).val.1⟫_ℝ,
    -⟪imaginaryCross (v 0).val.1 (v 1).val.1, (complexStruct u (v 2).val).1⟫_ℝ⟩
  map_update_add' v i x y := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, Submodule.coe_add, imaginaryCross_add_left,
          inner_add_left, Complex.add_re]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, Submodule.coe_add, imaginaryCross_add_left,
          inner_add_left, Complex.add_im]
        ring
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, Submodule.coe_add, imaginaryCross_add_right,
          inner_add_left, Complex.add_re]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, Submodule.coe_add, imaginaryCross_add_right,
          inner_add_left, Complex.add_im]
        ring
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, Submodule.coe_add, inner_add_right,
          Complex.add_re]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_add, map_add, Submodule.coe_add, inner_add_right,
          Complex.add_im]
        ring
  map_update_smul' v i r x := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, SetLike.val_smul,
          imaginaryCross_smul_left, Complex.smul_re, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_left, ← Submodule.coe_inner]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, SetLike.val_smul,
          imaginaryCross_smul_left, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_left, ← Submodule.coe_inner,
          mul_neg]
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, SetLike.val_smul,
          imaginaryCross_smul_right, Complex.smul_re, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_left, ← Submodule.coe_inner]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, SetLike.val_smul,
          imaginaryCross_smul_right, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_left, ← Submodule.coe_inner,
          mul_neg]
    · apply Complex.ext
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, SetLike.val_smul,
          Complex.smul_re, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_right, ← Submodule.coe_inner]
      · simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, UnitImagPerp.val_smul_real, map_smul, SetLike.val_smul,
          Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_right, ← Submodule.coe_inner,
          mul_neg]

private theorem complexVolRealMulti_swap_zero_one {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) :
    complexVolRealMulti u hu (v ∘ Equiv.swap 0 1) = -complexVolRealMulti u hu v := by
  apply Complex.ext
  · change ⟪imaginaryCross (v 1).val.1 (v 0).val.1, (v 2).val.1⟫_ℝ =
      -⟪imaginaryCross (v 0).val.1 (v 1).val.1, (v 2).val.1⟫_ℝ
    rw [imaginaryCross_swap, inner_neg_left]
  · change -⟪imaginaryCross (v 1).val.1 (v 0).val.1, (complexStruct u (v 2).val).1⟫_ℝ =
      -(-⟪imaginaryCross (v 0).val.1 (v 1).val.1, (complexStruct u (v 2).val).1⟫_ℝ)
    rw [imaginaryCross_swap, inner_neg_left, neg_neg]

private theorem complexVolRealMulti_swap_one_two {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) :
    complexVolRealMulti u hu (v ∘ Equiv.swap 1 2) = -complexVolRealMulti u hu v := by
  apply Complex.ext
  · change ⟪imaginaryCross (v 0).val.1 (v 2).val.1, (v 1).val.1⟫_ℝ =
      -⟪imaginaryCross (v 0).val.1 (v 1).val.1, (v 2).val.1⟫_ℝ
    exact inner_imaginaryCross_swap_right (v 0).val.1 (v 1).val.1 (v 2).val.1
  · change -⟪imaginaryCross (v 0).val.1 (v 2).val.1, (complexStruct u (v 1).val).1⟫_ℝ =
      -(-⟪imaginaryCross (v 0).val.1 (v 1).val.1, (complexStruct u (v 2).val).1⟫_ℝ)
    rw [imaginaryCross_inner_complexStruct_eq_coassoc,
      imaginaryCross_inner_complexStruct_eq_coassoc, coassociativeForm_swap_last, neg_neg]

private theorem complexVolRealMulti_swap_zero_two {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) :
    complexVolRealMulti u hu (v ∘ Equiv.swap 0 2) = -complexVolRealMulti u hu v := by
  have hc : Equiv.swap (0 : Fin 3) 2 =
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
    ext k
    fin_cases k <;> rfl
  rw [hc]
  change complexVolRealMulti u hu
      (((v ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1) = -complexVolRealMulti u hu v
  rw [complexVolRealMulti_swap_zero_one, complexVolRealMulti_swap_one_two,
    complexVolRealMulti_swap_zero_one]
  ring

private theorem complexVolRealMulti_alt {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) {i j : Fin 3} (hij : v i = v j) (hne : i ≠ j) :
    complexVolRealMulti u hu v = 0 := by
  have hswap : v ∘ Equiv.swap i j = v := by
    funext k
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hneg : complexVolRealMulti u hu (v ∘ Equiv.swap i j) = -complexVolRealMulti u hu v := by
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact (hne rfl).elim
    · exact complexVolRealMulti_swap_zero_one v
    · exact complexVolRealMulti_swap_zero_two v
    · rw [Equiv.swap_comm]; exact complexVolRealMulti_swap_zero_one v
    · exact (hne rfl).elim
    · exact complexVolRealMulti_swap_one_two v
    · rw [Equiv.swap_comm]; exact complexVolRealMulti_swap_zero_two v
    · rw [Equiv.swap_comm]; exact complexVolRealMulti_swap_one_two v
    · exact (hne rfl).elim
  rw [hswap] at hneg
  have h2 : (2 : ℂ) * complexVolRealMulti u hu v = 0 := by
    calc
      (2 : ℂ) * complexVolRealMulti u hu v =
          complexVolRealMulti u hu v - (-complexVolRealMulti u hu v) := by ring
      _ = 0 := by rw [← hneg, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem complexVolRealMulti_I_last {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) :
    complexVolRealMulti u hu (Function.update v 2 (Complex.I • v 2)) =
      Complex.I * complexVolRealMulti u hu v := by
  apply Complex.ext
  · simp only [complexVolRealMulti, MultilinearMap.coe_mk, Function.update_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Function.update_self, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, zero_sub]
    rw [UnitImagPerp.val_I_smul, neg_neg]
  · simp only [complexVolRealMulti, MultilinearMap.coe_mk, Function.update_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Function.update_self, Complex.mul_im, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, zero_add]
    rw [UnitImagPerp.val_I_smul, complexStruct_apply_complexStruct hu, Submodule.coe_neg,
      inner_neg_right, neg_neg]

private theorem complexVolRealMulti_smul_last {u : imaginary ℝ} {hu : ‖u‖ = 1}
    (v : Fin 3 → UnitImagPerp u hu) (c : ℂ) (x : UnitImagPerp u hu) :
    complexVolRealMulti u hu (Function.update v 2 (c • x)) =
      c * complexVolRealMulti u hu (Function.update v 2 x) := by
  have hc : c • x = c.re • x + c.im • (Complex.I • x) := by
    apply UnitImagPerp.ext
    simp
  have h1 := (complexVolRealMulti u hu).map_update_add v 2 (c.re • x) (c.im • (Complex.I • x))
  have h2 := (complexVolRealMulti u hu).map_update_smul v 2 c.re x
  have h3 := (complexVolRealMulti u hu).map_update_smul v 2 c.im (Complex.I • x)
  have h4 := complexVolRealMulti_I_last (Function.update v 2 x)
  simp only [Function.update_idem, Function.update_self] at h4
  rw [hc, h1, h2, h3, h4, Complex.real_smul, Complex.real_smul]
  calc
    (c.re : ℂ) * complexVolRealMulti u hu (Function.update v 2 x) +
        (c.im : ℂ) * (Complex.I * complexVolRealMulti u hu (Function.update v 2 x)) =
      ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
        complexVolRealMulti u hu (Function.update v 2 x) := by ring
    _ = c * complexVolRealMulti u hu (Function.update v 2 x) := by rw [Complex.re_add_im]

/-- The $\mathbb{C}$-trilinear alternating complex volume form on `UnitImagPerp u hu`,
$\Omega(x, y, z) = \langle x \times y, z \rangle - i \langle x \times y, J_u z \rangle$. -/
def complexVolForm (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    (UnitImagPerp u hu) [⋀^Fin 3]→ₗ[ℂ] ℂ where
  toFun v := complexVolRealMulti u hu v
  map_update_add' v i x y := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    exact (complexVolRealMulti u hu).map_update_add v i x y
  map_update_smul' v i c x := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · have hswap : ∀ z : UnitImagPerp u hu,
          Function.update v 0 z ∘ Equiv.swap 0 1 =
            Function.update (Function.update v 0 x ∘ Equiv.swap 0 1) 1 z := by
        intro z; funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
      have hswap2 : ∀ w : Fin 3 → UnitImagPerp u hu, ∀ z : UnitImagPerp u hu,
          Function.update w 1 z ∘ Equiv.swap 1 2 =
            Function.update (w ∘ Equiv.swap 1 2) 2 z := by
        intro w z; funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
      have hperm : ∀ z : UnitImagPerp u hu,
          complexVolRealMulti u hu (Function.update v 0 z) =
            complexVolRealMulti u hu (Function.update
              ((Function.update v 0 x ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) 2 z) := by
        intro z
        calc
          complexVolRealMulti u hu (Function.update v 0 z)
            = -complexVolRealMulti u hu (Function.update v 0 z ∘ Equiv.swap 0 1) := by
                rw [complexVolRealMulti_swap_zero_one, neg_neg]
          _ = -complexVolRealMulti u hu
                (Function.update (Function.update v 0 x ∘ Equiv.swap 0 1) 1 z) := by
                rw [hswap z]
          _ = complexVolRealMulti u hu
                (Function.update (Function.update v 0 x ∘ Equiv.swap 0 1) 1 z ∘
                  Equiv.swap 1 2) := by
                rw [complexVolRealMulti_swap_one_two]
          _ = complexVolRealMulti u hu (Function.update
                ((Function.update v 0 x ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) 2 z) := by
                rw [hswap2 _ z]
      change complexVolRealMulti u hu (Function.update v 0 (c • x)) =
        c * complexVolRealMulti u hu (Function.update v 0 x)
      rw [hperm (c • x), hperm x, complexVolRealMulti_smul_last]
    · have hswap : ∀ z : UnitImagPerp u hu,
          Function.update v 1 z ∘ Equiv.swap 1 2 =
            Function.update (Function.update v 1 x ∘ Equiv.swap 1 2) 2 z := by
        intro z; funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
      have hperm : ∀ z : UnitImagPerp u hu,
          complexVolRealMulti u hu (Function.update v 1 z) =
            -complexVolRealMulti u hu
              (Function.update (Function.update v 1 x ∘ Equiv.swap 1 2) 2 z) := by
        intro z
        calc
          complexVolRealMulti u hu (Function.update v 1 z)
            = -complexVolRealMulti u hu (Function.update v 1 z ∘ Equiv.swap 1 2) := by
                rw [complexVolRealMulti_swap_one_two, neg_neg]
          _ = -complexVolRealMulti u hu
                (Function.update (Function.update v 1 x ∘ Equiv.swap 1 2) 2 z) := by
                rw [hswap z]
      change complexVolRealMulti u hu (Function.update v 1 (c • x)) =
        c * complexVolRealMulti u hu (Function.update v 1 x)
      rw [hperm (c • x), hperm x, complexVolRealMulti_smul_last, mul_neg]
    · exact complexVolRealMulti_smul_last v c x
  map_eq_zero_of_eq' v {i j} hij hne := complexVolRealMulti_alt v hij hne

@[simp]
theorem complexVolForm_apply (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (v : Fin 3 → UnitImagPerp u hu) :
    complexVolForm u hu v =
      ⟨⟪imaginaryCross (v 0).val.1 (v 1).val.1, (v 2).val.1⟫_ℝ,
        -⟪imaginaryCross (v 0).val.1 (v 1).val.1, (complexStruct u (v 2).val).1⟫_ℝ⟩ := by
  rfl

theorem complexVolForm_su3Basis (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    complexVolForm u hu (su3Basis u hu) = 1 := by
  rw [complexVolForm_apply, su3Basis_cross]
  have h22 : ⟪su3Basis u hu 2, su3Basis u hu 2⟫_ℂ = 1 := by simp
  apply Complex.ext
  · have hre := congrArg Complex.re h22
    rw [UnitImagPerp.complex_inner_re, Submodule.coe_inner, Complex.one_re] at hre
    exact hre
  · have him := congrArg Complex.im h22
    rw [UnitImagPerp.complex_inner_im, Submodule.coe_inner, Complex.one_im] at him
    exact him

theorem complexVolForm_eq_basisDet (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    complexVolForm u hu = (su3Basis u hu).toBasis.det := by
  have h := (complexVolForm u hu).eq_smul_basis_det (su3Basis u hu).toBasis
  have hev : complexVolForm u hu (su3Basis u hu).toBasis = 1 := by
    rw [OrthonormalBasis.coe_toBasis]
    exact complexVolForm_su3Basis u hu
  rw [hev, one_smul] at h
  exact h

/-! ### Action of `imagStabilizer u` on `UnitImagPerp u hu` and isomorphism to $\mathrm{SU}(3)$ -/

/-- Unitary $\mathbb{C}$-linear action of an element of `imagStabilizer u` on
`UnitImagPerp u hu`. -/
def imagStabilizerAction (u : imaginary ℝ) (hu : ‖u‖ = 1) (g : imagStabilizer u) :
    UnitImagPerp u hu ≃ₗᵢ[ℂ] UnitImagPerp u hu where
  toFun x := ⟨⟨(g : AlgAut).restrictImag x.val.1,
    imagStabilizer_map_mem_orthogonal g.2 x.val.2⟩⟩
  invFun x := ⟨⟨(g⁻¹ : imagStabilizer u).1.restrictImag x.val.1,
    imagStabilizer_map_mem_orthogonal (g⁻¹).2 x.val.2⟩⟩
  left_inv x := UnitImagPerp.ext (Subtype.ext (by
    change (g⁻¹ : AlgAut).restrictImag ((g : AlgAut).restrictImag x.val.1) = x.val.1
    simp))
  right_inv x := UnitImagPerp.ext (Subtype.ext (by
    change (g : AlgAut).restrictImag ((g⁻¹ : AlgAut).restrictImag x.val.1) = x.val.1
    simp))
  map_add' x y := UnitImagPerp.ext (Subtype.ext (by
    simp only [UnitImagPerp.val_add, Submodule.coe_add, map_add]))
  map_smul' c x := UnitImagPerp.ext (Subtype.ext (by
    change (g : AlgAut).restrictImag (c.re • x.val.1 + c.im • (complexStruct u x.val).1) =
      c.re • (g : AlgAut).restrictImag x.val.1 +
        c.im • (complexStruct u ⟨(g : AlgAut).restrictImag x.val.1,
          imagStabilizer_map_mem_orthogonal g.2 x.val.2⟩).1
    rw [map_add, map_smul, map_smul, imagStabilizer_comm_complexStruct g.2 x.val]))
  norm_map' x := by
    change ‖(⟨(g : AlgAut).restrictImag x.val.1,
      imagStabilizer_map_mem_orthogonal g.2 x.val.2⟩ : (ℝ ∙ u)ᗮ)‖ = ‖x.val‖
    rw [← Submodule.norm_coe ⟨(g : AlgAut).restrictImag x.val.1,
        imagStabilizer_map_mem_orthogonal g.2 x.val.2⟩,
      ← Submodule.norm_coe x.val, LinearIsometryEquiv.norm_map]

@[simp]
theorem coe_imagStabilizerAction_apply (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) (x : UnitImagPerp u hu) :
    ((imagStabilizerAction u hu g x).val : imaginary ℝ) = (g : AlgAut).restrictImag x.val.1 := by
  rfl

@[simp]
theorem imagStabilizerAction_one (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    imagStabilizerAction u hu 1 = 1 := by
  refine LinearIsometryEquiv.ext fun x ↦ UnitImagPerp.ext (Subtype.ext ?_)
  simp

@[simp]
theorem imagStabilizerAction_mul (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g h : imagStabilizer u) :
    imagStabilizerAction u hu (g * h) =
      imagStabilizerAction u hu g * imagStabilizerAction u hu h := by
  refine LinearIsometryEquiv.ext fun x ↦ UnitImagPerp.ext (Subtype.ext ?_)
  simp

/-- Group homomorphism from `imagStabilizer u` to the unitary group of `UnitImagPerp u hu`. -/
def imagStabilizerRep (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    imagStabilizer u →* (UnitImagPerp u hu ≃ₗᵢ[ℂ] UnitImagPerp u hu) where
  toFun := imagStabilizerAction u hu
  map_one' := imagStabilizerAction_one u hu
  map_mul' := imagStabilizerAction_mul u hu

@[simp]
theorem imagStabilizerRep_apply (u : imaginary ℝ) (hu : ‖u‖ = 1) (g : imagStabilizer u) :
    imagStabilizerRep u hu g = imagStabilizerAction u hu g := by
  rfl

theorem imagStabilizerAction_map_complexVolForm (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) (v : Fin 3 → UnitImagPerp u hu) :
    complexVolForm u hu (fun i ↦ imagStabilizerAction u hu g (v i)) = complexVolForm u hu v := by
  apply Complex.ext
  · simp only [complexVolForm_apply, coe_imagStabilizerAction_apply, ← AlgAut.map_imaginaryCross,
      LinearIsometryEquiv.inner_map_map]
  · simp only [complexVolForm_apply, coe_imagStabilizerAction_apply, ← AlgAut.map_imaginaryCross]
    have hcomm : (complexStruct u (imagStabilizerAction u hu g (v 2)).val).1 =
        (g : AlgAut).restrictImag (complexStruct u (v 2).val).1 :=
      (imagStabilizer_comm_complexStruct g.2 (v 2).val).symm
    rw [hcomm, LinearIsometryEquiv.inner_map_map]

theorem det_toMatrix_imagStabilizerAction (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) :
    (LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
      (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu)).det = 1 := by
  have h1 := imagStabilizerAction_map_complexVolForm u hu g (su3Basis u hu)
  rw [complexVolForm_su3Basis, complexVolForm_eq_basisDet] at h1
  have h2 := (su3Basis u hu).toBasis.det_comp
    (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu)
    (su3Basis u hu).toBasis
  have hself : (su3Basis u hu).toBasis.det (su3Basis u hu).toBasis = 1 :=
    (su3Basis u hu).toBasis.det_self
  have hcomp : (fun i ↦ imagStabilizerAction u hu g (su3Basis u hu i)) =
      (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) ∘
        (su3Basis u hu).toBasis := by
    funext i
    change imagStabilizerAction u hu g (su3Basis u hu i) =
      imagStabilizerAction u hu g ((su3Basis u hu).toBasis i)
    rw [OrthonormalBasis.coe_toBasis]
  rw [hcomp] at h1
  rw [h1, hself, mul_one] at h2
  rw [LinearMap.det_toMatrix, ← h2]

/-- The matrix representation homomorphism from `imagStabilizer u` to
`Matrix.specialUnitaryGroup (Fin 3) ℂ` with respect to `su3Basis u hu`. -/
def imagStabilizerToSU3 (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    imagStabilizer u →* Matrix.specialUnitaryGroup (Fin 3) ℂ where
  toFun g :=
    ⟨LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
      (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu),
      ⟨(imagStabilizerAction u hu g).toMatrix_mem_unitaryGroup
        (su3Basis u hu) (su3Basis u hu),
        det_toMatrix_imagStabilizerAction u hu g⟩⟩
  map_one' := by
    ext1
    change LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
      (imagStabilizerAction u hu 1 : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) = 1
    have hone :
        (imagStabilizerAction u hu 1 : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) = 1 :=
      LinearMap.ext fun x ↦ UnitImagPerp.ext (Subtype.ext (by
        change (imagStabilizerAction u hu 1 x).val.1 = x.val.1
        simp))
    rw [hone, LinearMap.toMatrix_one]
  map_mul' g h := by
    ext1
    change LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
      (imagStabilizerAction u hu (g * h) : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) =
      LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
        (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) *
      LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
        (imagStabilizerAction u hu h : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu)
    have hmul :
        (imagStabilizerAction u hu (g * h) : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) =
          (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) *
            (imagStabilizerAction u hu h : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) :=
      LinearMap.ext fun x ↦ UnitImagPerp.ext (Subtype.ext (by
        change (imagStabilizerAction u hu (g * h) x).val.1 =
          (imagStabilizerAction u hu g (imagStabilizerAction u hu h x)).val.1
        simp))
    rw [hmul, LinearMap.toMatrix_mul]

@[simp]
theorem coe_imagStabilizerToSU3_apply (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) :
    ((imagStabilizerToSU3 u hu g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
        (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) := by
  rfl

theorem imagStabilizerToSU3_injective (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Function.Injective (imagStabilizerToSU3 u hu) := by
  intro g₁ g₂ hg
  have hmat :
      LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
        (imagStabilizerAction u hu g₁ : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) =
      LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis
        (imagStabilizerAction u hu g₂ : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) :=
    congrArg (fun M : Matrix.specialUnitaryGroup (Fin 3) ℂ ↦ (M : Matrix (Fin 3) (Fin 3) ℂ)) hg
  have hlin :
      (imagStabilizerAction u hu g₁ : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) =
        (imagStabilizerAction u hu g₂ : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu) :=
    (LinearMap.toMatrix (su3Basis u hu).toBasis (su3Basis u hu).toBasis).injective hmat
  have hperp : ∀ v ∈ (ℝ ∙ u)ᗮ,
      (g₁ : AlgAut).restrictImag v = (g₂ : AlgAut).restrictImag v := by
    intro v hv
    have hval := congrArg (fun f : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu ↦
      ((f ⟨⟨v, hv⟩⟩).val : imaginary ℝ)) hlin
    simpa using hval
  have himag : (g₁ : AlgAut).restrictImag = (g₂ : AlgAut).restrictImag := by
    ext1 w
    let c : ℝ := ⟪u, w⟫_ℝ
    let wperp : imaginary ℝ := w - c • u
    have hwperp : wperp ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
      have hcu : ⟪u, c • u⟫_ℝ = c := by
        rw [Submodule.coe_inner, SetLike.val_smul, real_inner_smul_right,
          ← Submodule.coe_inner, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      rw [hcu]
      exact sub_self ⟪u, w⟫_ℝ
    have hw : w = c • u + wperp := by simp [wperp]
    rw [hw, map_add, map_add, map_smul, map_smul, (mem_imagStabilizer_iff u g₁).mp g₁.2,
      (mem_imagStabilizer_iff u g₂).mp g₂.2, hperp wperp hwperp]
  exact Subtype.ext (AlgAut.restrictImag_injective himag)

theorem imagStabilizerToSU3_surjective (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    Function.Surjective (imagStabilizerToSU3 u hu) := by
  intro A
  let M : Matrix (Fin 3) (Fin 3) ℂ := A
  have hMu : M ∈ Matrix.unitaryGroup (Fin 3) ℂ := A.2.1
  have hMdet : M.det = 1 := A.2.2
  have hMstar : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hMu
  let v : Fin 3 → UnitImagPerp u hu := fun j ↦ ∑ i : Fin 3, M i j • su3Basis u hu i
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro j k
    have horth := orthonormal_iff_ite.1 (su3Basis u hu).orthonormal
    simp only [v, inner_sum, sum_inner, inner_smul_left, inner_smul_right, horth, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hjk := congrFun (congrFun hMstar j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at hjk
    simp only [Matrix.star_apply, Complex.star_def] at hjk
    exact (Finset.sum_congr rfl fun i _ ↦
      mul_comm (M i k) (starRingEnd ℂ (M i j))).trans hjk
  have hv0 : ‖(v 0).val.1‖ = 1 := by
    rw [Submodule.norm_coe, UnitImagPerp.norm_val]
    exact hv_orth.1 0
  have hv1 : ‖(v 1).val.1‖ = 1 := by
    rw [Submodule.norm_coe, UnitImagPerp.norm_val]
    exact hv_orth.1 1
  have huv0 : ⟪u, (v 0).val.1⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v 0).val.2
  have hv1_orth : (v 1).val.1 ∈ (quatSubalgebraImag u (v 0).val.1)ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff]
    have h01 : ⟪v 0, v 1⟫_ℂ = 0 := hv_orth.2 (by decide)
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp (v 1).val.2, ?_, ?_⟩
    · have hre := congrArg Complex.re h01
      rw [UnitImagPerp.complex_inner_re, Submodule.coe_inner, Complex.zero_re,
        real_inner_comm] at hre
      exact hre
    · have him := congrArg Complex.im h01
      rw [UnitImagPerp.complex_inner_im, inner_complexStruct_right, neg_neg, Complex.zero_im,
        Submodule.coe_inner, coe_complexStruct_apply, real_inner_comm] at him
      exact him
  have he0 : ‖(su3Basis u hu 0).val.1‖ = 1 := by
    rw [Submodule.norm_coe, UnitImagPerp.norm_val]
    exact (su3Basis u hu).orthonormal.1 0
  have he1 : ‖(su3Basis u hu 1).val.1‖ = 1 := by
    rw [Submodule.norm_coe, UnitImagPerp.norm_val]
    exact (su3Basis u hu).orthonormal.1 1
  have hue0 : ⟪u, (su3Basis u hu 0).val.1⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (su3Basis u hu 0).val.2
  have he1_orth : (su3Basis u hu 1).val.1 ∈
      (quatSubalgebraImag u (su3Basis u hu 0).val.1)ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff]
    have h01 : ⟪su3Basis u hu 0, su3Basis u hu 1⟫_ℂ = 0 :=
      (su3Basis u hu).orthonormal.2 (by decide)
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp (su3Basis u hu 1).val.2,
      ?_, ?_⟩
    · have hre := congrArg Complex.re h01
      rw [UnitImagPerp.complex_inner_re, Submodule.coe_inner, Complex.zero_re,
        real_inner_comm] at hre
      exact hre
    · have him := congrArg Complex.im h01
      rw [UnitImagPerp.complex_inner_im, inner_complexStruct_right, neg_neg, Complex.zero_im,
        Submodule.coe_inner, coe_complexStruct_apply, real_inner_comm] at him
      exact him
  obtain ⟨g₀, hg₀u, hg₀0, hg₀1⟩ := AlgAut.exists_map_cayleyTriple
    hu he0 hue0 he1 he1_orth hu hv0 huv0 hv1 hv1_orth
  let g : imagStabilizer u := ⟨g₀, hg₀u⟩
  have hgv0 : imagStabilizerAction u hu g (su3Basis u hu 0) = v 0 :=
    UnitImagPerp.ext (Subtype.ext hg₀0)
  have hgv1 : imagStabilizerAction u hu g (su3Basis u hu 1) = v 1 :=
    UnitImagPerp.ext (Subtype.ext hg₀1)
  let w := imagStabilizerAction u hu g (su3Basis u hu 2)
  let bv : Fin 3 → UnitImagPerp u hu := ![v 0, v 1, w]
  have hbv_orth : Orthonormal ℂ bv := by
    have hbv_eq : bv = fun i ↦ imagStabilizerAction u hu g (su3Basis u hu i) := by
      funext i
      fin_cases i <;> simp [bv, hgv0, hgv1, w]
    rw [hbv_eq, orthonormal_iff_ite]
    intro i j
    rw [LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.1 (su3Basis u hu).orthonormal]
  have hbv_span : ⊤ ≤ Submodule.span ℂ (Set.range bv) := by
    have hcard : finrank ℂ (Submodule.span ℂ (Set.range bv)) = 3 := by
      rw [finrank_span_eq_card hbv_orth.linearIndependent, Fintype.card_fin]
    exact le_of_eq (Submodule.eq_top_of_finrank_eq
      (hcard.trans (finrank_unitImagPerp u hu).symm)).symm
  let b : OrthonormalBasis (Fin 3) ℂ (UnitImagPerp u hu) := OrthonormalBasis.mk hbv_orth hbv_span
  have hv2_repr : v 2 = ⟪w, v 2⟫_ℂ • w := by
    have hr := b.sum_repr' (v 2)
    simp only [b, OrthonormalBasis.coe_mk, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, bv] at hr
    have h02 : ⟪v 0, v 2⟫_ℂ = 0 := hv_orth.2 (by decide)
    have h12 : ⟪v 1, v 2⟫_ℂ = 0 := hv_orth.2 (by decide)
    rw [h02, h12, zero_smul, zero_smul, zero_add, zero_add] at hr
    exact hr.symm
  have hOm_v : complexVolForm u hu v = 1 := by
    rw [complexVolForm_eq_basisDet, (su3Basis u hu).toBasis.det_apply]
    have hmat : (su3Basis u hu).toBasis.toMatrix v = M := by
      ext i j
      simp [v, Basis.toMatrix_apply]
    rw [hmat, hMdet]
  have hOm_bv : complexVolForm u hu bv = 1 := by
    have hbv_eq : bv = fun i ↦ imagStabilizerAction u hu g (su3Basis u hu i) := by
      funext i
      fin_cases i <;> simp [bv, hgv0, hgv1, w]
    rw [hbv_eq, imagStabilizerAction_map_complexVolForm, complexVolForm_su3Basis]
  have hcw : ⟪w, v 2⟫_ℂ = 1 := by
    have hv_upd : v = Function.update bv 2 (⟪w, v 2⟫_ℂ • w) := by
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · simp [bv]
      · simp [bv]
      · rw [Function.update_self]
        exact hv2_repr
    have hbv_eq : bv = Function.update bv 2 w := by
      funext i
      fin_cases i <;> simp [bv]
    have hcalc : complexVolForm u hu v = ⟪w, v 2⟫_ℂ * complexVolForm u hu bv := by
      conv_lhs => rw [hv_upd]
      rw [(complexVolForm u hu).map_update_smul, smul_eq_mul, ← hbv_eq]
    rw [hOm_v, hOm_bv, mul_one] at hcalc
    exact hcalc.symm
  have hgv2 : imagStabilizerAction u hu g (su3Basis u hu 2) = v 2 := by
    change w = v 2
    rw [hv2_repr, hcw, one_smul]
  refine ⟨g, Subtype.ext ?_⟩
  ext i j
  have hgj : imagStabilizerAction u hu g (su3Basis u hu j) = v j := by
    fin_cases j
    · exact hgv0
    · exact hgv1
    · exact hgv2
  have hgj' : (imagStabilizerAction u hu g : UnitImagPerp u hu →ₗ[ℂ] UnitImagPerp u hu)
      ((su3Basis u hu).toBasis j) = v j := by
    change imagStabilizerAction u hu g ((su3Basis u hu).toBasis j) = v j
    rw [OrthonormalBasis.coe_toBasis]
    exact hgj
  rw [coe_imagStabilizerToSU3_apply, LinearMap.toMatrix_apply, hgj']
  change ((su3Basis u hu).toBasis.repr (v j)) i = M i j
  simp [v]

/-- **Lemma `lem:G2-stabilizer-SU3`**: for any unit imaginary octonion
$u \in \mathrm{Im}\,\mathbb{O}$, the stabilizer of $u$ in
$G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$ is isomorphic as a group to $\mathrm{SU}(3)$. -/
def imagStabilizerEquivSU3 (u : imaginary ℝ) (hu : ‖u‖ = 1) :
    imagStabilizer u ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  MulEquiv.ofBijective (imagStabilizerToSU3 u hu)
    ⟨imagStabilizerToSU3_injective u hu, imagStabilizerToSU3_surjective u hu⟩

@[simp]
theorem imagStabilizerEquivSU3_apply (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) :
    imagStabilizerEquivSU3 u hu g = imagStabilizerToSU3 u hu g := by
  rfl

theorem imagStabilizerAction_su3Basis (u : imaginary ℝ) (hu : ‖u‖ = 1)
    (g : imagStabilizer u) (j : Fin 3) :
    imagStabilizerAction u hu g (su3Basis u hu j) =
      ∑ i : Fin 3, ((imagStabilizerEquivSU3 u hu g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) i j • su3Basis u hu i := by
  have hr := (su3Basis u hu).toBasis.sum_equivFun
    (imagStabilizerAction u hu g (su3Basis u hu j))
  refine hr.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  rw [imagStabilizerEquivSU3_apply, coe_imagStabilizerToSU3_apply, LinearMap.toMatrix_apply]
  change (su3Basis u hu).toBasis.equivFun (imagStabilizerAction u hu g (su3Basis u hu j)) i =
    (su3Basis u hu).toBasis.repr
      (imagStabilizerAction u hu g ((su3Basis u hu).toBasis j)) i
  rw [OrthonormalBasis.coe_toBasis]
  rfl

end Papers.arxiv_2606_08299

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Complexification and Realification of Hilbert Space Operators

This module formalizes Appendices A and B of `arXiv:2610.04608`:
1. **Complexification (`app:complexification`)**: on the Hilbert-space complexification
   $H_{\mathbb{C}} = \mathrm{WithLp}\ 2\ (\mathrm{Complexification}\ H)$ of a real Hilbert space
   $H$, the canonical conjugate-linear isometric involution $\kappa(x + iy) = x - iy$, the
   properties of $T_{\mathbb{C}}$ (`prop:complexification`), and the square-root and modulus
   identities $(P^{1/2})_{\mathbb{C}} = (P_{\mathbb{C}})^{1/2}$ and
   $|T|_{\mathbb{C}} = |T_{\mathbb{C}}|$ (`prop:abs`).
2. **Realification (`app:realification`)**: for a complex Hilbert space $H$, its realification
   $H_{\mathbb{R}}$ with inner product $\langle x, y \rangle_{\mathbb{R}} =
   \mathrm{Re}\langle x, y \rangle_{\mathbb{C}}$, the complex structure $J x = i x$
   ($J^2 = -I$, $J^* = -J$, $J$ orthogonal), the commutant characterization of complex-linear
   operators (`prop:realification`), the complex-symmetrization map
   $A \mapsto \frac{1}{2}(A - J A J)$, and the square-root identity
   $(P^{1/2})_{\mathbb{R}} = (P_{\mathbb{R}})^{1/2}$.

## Main declarations

- `Papers.arxiv_2610_04608.complexificationConj`: the canonical conjugation $\kappa$ on
  `WithLp 2 (TauCeti.Complexification H)`.
- `Papers.arxiv_2610_04608.complexifyL2_complexificationConj`,
  `Papers.arxiv_2610_04608.isStarNormal_complexifyL2_iff`,
  `Papers.arxiv_2610_04608.norm_complexifyL2_le_one_iff`,
  `Papers.arxiv_2610_04608.isometry_complexifyL2_iff`,
  `Papers.arxiv_2610_04608.mem_unitary_complexifyL2_iff`,
  `Papers.arxiv_2610_04608.nonneg_complexifyL2_iff`: Proposition A.1 (`prop:complexification`).
- `Papers.arxiv_2610_04608.complexifyL2_sqrt` and
  `Papers.arxiv_2610_04608.complexifyL2_modulus`: Proposition A.2 (`prop:abs`) and the positive
  square-root identity.
- `Papers.arxiv_2610_04608.RealificationHilbert`, `Papers.arxiv_2610_04608.complexJ`,
  `Papers.arxiv_2610_04608.opRealify`, `Papers.arxiv_2610_04608.complexSymmetrize`, and
  `Papers.arxiv_2610_04608.opRealify_sqrt`: Appendix B (`prop:realification` and square-root
  identity).

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`):
- Appendix A (`app:complexification`), `prop:complexification`, `prop:abs`.
- Appendix B (`app:realification`), `prop:realification`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04608

open TauCeti WithLp
open scoped ComplexOrder InnerProduct InnerProductSpace

/-! ### Appendix A: Complexification of a Real Hilbert Space -/

section Complexification

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical conjugation `κ (x + i y) = x - i y` on the Hilbert-space complexification
`WithLp 2 (TauCeti.Complexification H)`. -/
def complexificationConj :
    WithLp 2 (Complexification H) →ₗᵢ[ℝ] WithLp 2 (Complexification H) where
  toFun z := toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  map_add' z w := by
    apply ofLp_injective 2
    ext <;> simp [add_comm]
  map_smul' r z := by
    apply ofLp_injective 2
    ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp

@[simp] lemma complexificationConj_re (z : WithLp 2 (Complexification H)) :
    (complexificationConj H z).ofLp.re = z.ofLp.re := rfl

@[simp] lemma complexificationConj_im (z : WithLp 2 (Complexification H)) :
    (complexificationConj H z).ofLp.im = -z.ofLp.im := rfl

/-- `κ` is an involution (`κ (κ z) = z`). -/
@[simp] theorem complexificationConj_apply_apply (z : WithLp 2 (Complexification H)) :
    complexificationConj H (complexificationConj H z) = z := by
  apply ofLp_injective 2
  ext <;> simp

/-- `κ` is conjugate-linear (`κ (c • z) = star c • κ z`). -/
theorem complexificationConj_smul (c : ℂ) (z : WithLp 2 (Complexification H)) :
    complexificationConj H (c • z) = star c • complexificationConj H z := by
  apply ofLp_injective 2
  ext <;> simp [add_comm]

/-- `κ` conjugates the complex inner product: `⟪κ u, κ v⟫_ℂ = star ⟪u, v⟫_ℂ`. -/
theorem inner_complexificationConj (u v : WithLp 2 (Complexification H)) :
    ⟪complexificationConj H u, complexificationConj H v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  apply Complex.ext <;> simp [real_inner_comm, sub_eq_neg_add, add_comm]

/-- Fixed points of `κ` are precisely the real vectors (`im = 0`). -/
theorem complexificationConj_eq_self_iff (z : WithLp 2 (Complexification H)) :
    complexificationConj H z = z ↔ z.ofLp.im = 0 := by
  constructor
  · intro h
    have him := congrArg (fun w : WithLp 2 (Complexification H) ↦ w.ofLp.im) h
    simp only [complexificationConj_im] at him
    have h2 : (2 : ℝ) • z.ofLp.im = 0 := by
      rw [two_smul]
      calc z.ofLp.im + z.ofLp.im = -z.ofLp.im + z.ofLp.im := by nth_rw 1 [← him]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro him
    apply ofLp_injective 2
    ext <;> simp [him]

/-- `κ` as a continuous `ℝ`-linear map. -/
def complexificationConjCLM :
    WithLp 2 (Complexification H) →L[ℝ] WithLp 2 (Complexification H) :=
  (complexificationConj H).toContinuousLinearMap

@[simp] lemma complexificationConjCLM_apply (z : WithLp 2 (Complexification H)) :
    complexificationConjCLM H z = complexificationConj H z := rfl

variable {H}

/-- Complexified operators commute with the canonical conjugation `κ`:
`T_ℂ (κ z) = κ (T_ℂ z)`. -/
theorem complexifyL2_complexificationConj (T : H →L[ℝ] H)
    (z : WithLp 2 (Complexification H)) :
    T.complexifyL2 (complexificationConj H z) = complexificationConj H (T.complexifyL2 z) := by
  apply ofLp_injective 2
  ext <;> simp

/-- `T` is normal iff `T_ℂ` is normal (`prop:complexification`). -/
theorem isStarNormal_complexifyL2_iff [CompleteSpace H] (T : H →L[ℝ] H) :
    IsStarNormal T.complexifyL2 ↔ IsStarNormal T := by
  rw [isStarNormal_iff, isStarNormal_iff, Commute, SemiconjBy, Commute, SemiconjBy]
  have h1 : star T.complexifyL2 * T.complexifyL2 = (star T * T).complexifyL2 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_complexifyL2, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.complexifyL2_comp]
  have h2 : T.complexifyL2 * star T.complexifyL2 = (T * star T).complexifyL2 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_complexifyL2, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.complexifyL2_comp]
  rw [h1, h2]
  simpa only [ContinuousLinearMap.complexifyL2ₗᵢ_apply] using
    (ContinuousLinearMap.complexifyL2ₗᵢ H H).injective.eq_iff

/-- `T` is a contraction iff `T_ℂ` is a contraction (`prop:complexification`). -/
theorem norm_complexifyL2_le_one_iff (T : H →L[ℝ] H) :
    ‖T.complexifyL2‖ ≤ 1 ↔ ‖T‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_complexifyL2]

/-- `T` is an isometry iff `T_ℂ` is an isometry (`prop:complexification`). -/
theorem isometry_complexifyL2_iff (T : H →L[ℝ] H) :
    Isometry T.complexifyL2 ↔ Isometry T := by
  constructor
  · intro h
    rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
    intro x
    have hx := h (toLp 2 (Complexification.ofReal x))
    simpa using hx
  · intro h
    rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
    intro z
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp [h z.ofLp.re, h z.ofLp.im]

/-- `T` is orthogonal iff `T_ℂ` is unitary (`prop:complexification`). -/
theorem mem_unitary_complexifyL2_iff [CompleteSpace H] (T : H →L[ℝ] H) :
    T.complexifyL2 ∈ unitary (WithLp 2 (Complexification H) →L[ℂ]
      WithLp 2 (Complexification H)) ↔ T ∈ unitary (H →L[ℝ] H) := by
  rw [Unitary.mem_iff, Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_complexifyL2,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_comp,
    ContinuousLinearMap.one_def, ContinuousLinearMap.one_def,
    ← ContinuousLinearMap.complexifyL2_id]
  simpa only [ContinuousLinearMap.complexifyL2ₗᵢ_apply] using
    and_congr (ContinuousLinearMap.complexifyL2ₗᵢ H H).injective.eq_iff
      (ContinuousLinearMap.complexifyL2ₗᵢ H H).injective.eq_iff

/-- `T` is positive iff `T_ℂ` is positive (`prop:complexification`). -/
theorem nonneg_complexifyL2_iff [CompleteSpace H] (T : H →L[ℝ] H) :
    0 ≤ T.complexifyL2 ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def', ContinuousLinearMap.isPositive_def',
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hx := h (toLp 2 (Complexification.ofReal x))
    simpa [ContinuousLinearMap.reApplyInnerSelf] using hx
  · simp only [ContinuousLinearMap.reApplyInnerSelf]
    simp only [RCLike.re_to_complex, complexification_re_inner,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im]
    exact add_nonneg (h z.ofLp.re) (h z.ofLp.im)

section SquareRootAndAbs

/-- Positive square-root identity `(P^{1/2})_ℂ = (P_ℂ)^{1/2}` for positive `P : H →L[ℝ] H`
(`app:complexification`). -/
theorem complexifyL2_sqrt [CompleteSpace H] {P : H →L[ℝ] H} (hP : 0 ≤ P) :
    (CFC.sqrt P).complexifyL2 = CFC.sqrt P.complexifyL2 := by
  symm
  refine CFC.sqrt_unique ?_ ?_
  · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.complexifyL2_comp,
      ← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self P hP]
  · exact (nonneg_complexifyL2_iff (CFC.sqrt P)).mpr (CFC.sqrt_nonneg P)

/-- Modulus identity `|T|_ℂ = |T_ℂ|` (`prop:abs`). -/
theorem complexifyL2_modulus [CompleteSpace H] (T : H →L[ℝ] H) :
    T.modulus.complexifyL2 = T.complexifyL2.modulus := by
  rw [ContinuousLinearMap.modulus_eq_sqrt, ContinuousLinearMap.modulus_eq_sqrt,
    complexifyL2_sqrt (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T)),
    ContinuousLinearMap.adjoint_complexifyL2, ContinuousLinearMap.complexifyL2_comp]

end SquareRootAndAbs

end Complexification

/-! ### Appendix B: Realification of a Complex Hilbert Space -/

/-- Realification `H_ℝ` of a complex Hilbert space `H`, carrying restricted `ℝ`-scalar
multiplication and the real inner product `⟪x, y⟫_ℝ = Re ⟪x, y⟫_ℂ`. -/
@[ext] structure RealificationHilbert (H : Type*) where
  /-- Underlying vector of `H`. -/
  ofComplex : H

namespace RealificationHilbert

section Basic

variable {H : Type*} [NormedAddCommGroup H]

/-- Canonical bijection between `RealificationHilbert H` and `H`. -/
def equiv (H : Type*) : RealificationHilbert H ≃ H :=
  ⟨ofComplex, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (RealificationHilbert H) :=
  (equiv H).addCommGroup

instance instModule [Module ℂ H] : Module ℝ (RealificationHilbert H) :=
  (equiv H).addEquiv.module ℝ

instance instNormedAddCommGroup : NormedAddCommGroup (RealificationHilbert H) :=
  NormedAddCommGroup.induced (RealificationHilbert H) H
    (equiv H).addEquiv.toAddMonoidHom (equiv H).injective

@[simp] lemma norm_ofComplex (x : RealificationHilbert H) : ‖x.ofComplex‖ = ‖x‖ := rfl

@[simp] lemma norm_mk (x : H) : ‖(⟨x⟩ : RealificationHilbert H)‖ = ‖x‖ := rfl

instance instNormedSpace [NormedSpace ℂ H] :
    NormedSpace ℝ (RealificationHilbert H) where
  norm_smul_le r x := by
    change ‖(r : ℂ) • x.ofComplex‖ ≤ ‖r‖ * ‖x.ofComplex‖
    rw [norm_smul, Complex.norm_real]

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (RealificationHilbert H) := by
  let e : RealificationHilbert H ≃ᵢ H :=
    { toEquiv := equiv H, isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact e.completeSpace

end Basic

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instInnerProductSpace : InnerProductSpace ℝ (RealificationHilbert H) where
  inner x y := (⟪x.ofComplex, y.ofComplex⟫_ℂ).re
  norm_sq_eq_re_inner x := by
    change ‖x.ofComplex‖ ^ 2 = (⟪x.ofComplex, x.ofComplex⟫_ℂ).re
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.ofComplex
  conj_inner_symm x y := by
    change (⟪y.ofComplex, x.ofComplex⟫_ℂ).re = (⟪x.ofComplex, y.ofComplex⟫_ℂ).re
    exact inner_re_symm (𝕜 := ℂ) y.ofComplex x.ofComplex
  add_left x y z := by
    change (⟪x.ofComplex + y.ofComplex, z.ofComplex⟫_ℂ).re =
      (⟪x.ofComplex, z.ofComplex⟫_ℂ).re + (⟪y.ofComplex, z.ofComplex⟫_ℂ).re
    rw [inner_add_left, Complex.add_re]
  smul_left x y r := by
    change (⟪(r : ℂ) • x.ofComplex, y.ofComplex⟫_ℂ).re = r * (⟪x.ofComplex, y.ofComplex⟫_ℂ).re
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

@[simp] lemma inner_def (x y : RealificationHilbert H) :
    ⟪x, y⟫_ℝ = (⟪x.ofComplex, y.ofComplex⟫_ℂ).re := rfl

end Inner

section ComplexJ

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex structure `J : H_ℝ →L[ℝ] H_ℝ` defined by `J x = i • x`. -/
def complexJ : RealificationHilbert H →L[ℝ] RealificationHilbert H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨Complex.I • x.ofComplex⟩
      map_add' := fun x y ↦ by ext; exact smul_add Complex.I x.ofComplex y.ofComplex
      map_smul' := fun r x ↦ by
        ext
        change Complex.I • ((r : ℂ) • x.ofComplex) = (r : ℂ) • (Complex.I • x.ofComplex)
        rw [smul_smul, mul_comm, ← smul_smul] }
    1
    (fun x ↦ by
      change ‖Complex.I • x.ofComplex‖ ≤ 1 * ‖x.ofComplex‖
      rw [norm_smul, Complex.norm_I, one_mul])

/-- `J^2 = -I` (`app:realification`). -/
@[simp] theorem complexJ_comp_complexJ :
    (complexJ H).comp (complexJ H) = -1 := by
  ext x
  change Complex.I • (Complex.I • x.ofComplex) = -x.ofComplex
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

end ComplexJ

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] lemma ofComplex_complexJ (x : RealificationHilbert H) :
    (complexJ H x).ofComplex = Complex.I • x.ofComplex := rfl

/-- `J^* = -J` (`app:realification`). -/
@[simp] theorem adjoint_complexJ [CompleteSpace H] :
    (complexJ H)† = -complexJ H := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [inner_def, ofComplex_complexJ, neg_apply, inner_neg_left,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  simp [Complex.mul_re]

/-- `J` is orthogonal (`J^* J = I`) (`app:realification`). -/
theorem complexJ_mem_unitary [CompleteSpace H] :
    complexJ H ∈ unitary (RealificationHilbert H →L[ℝ] RealificationHilbert H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_complexJ]
  constructor
  · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, complexJ_comp_complexJ,
      neg_neg]
  · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_neg, complexJ_comp_complexJ,
      neg_neg]

/-- Recovery of the complex inner product from the realification inner product and `J`:
`⟪x, y⟫_ℂ = ⟪x, y⟫_ℝ - i ⟪x, J y⟫_ℝ` in Mathlib's second-slot-linear inner product convention
(`app:realification`). -/
theorem inner_complex_eq_real (x y : RealificationHilbert H) :
    ⟪x.ofComplex, y.ofComplex⟫_ℂ = ⟨⟪x, y⟫_ℝ, -⟪x, complexJ H y⟫_ℝ⟩ := by
  apply Complex.ext
  · rfl
  · change (⟪x.ofComplex, y.ofComplex⟫_ℂ).im = -(⟪x.ofComplex, Complex.I • y.ofComplex⟫_ℂ).re
    rw [inner_smul_right, Complex.I_mul_re, neg_neg]

/-- Restricting a bounded `ℂ`-linear operator `T : H →L[ℂ] H` to `H_ℝ →L[ℝ] H_ℝ`. -/
def opRealify (T : H →L[ℂ] H) : RealificationHilbert H →L[ℝ] RealificationHilbert H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨T x.ofComplex⟩
      map_add' := fun x y ↦ by ext; exact map_add T x.ofComplex y.ofComplex
      map_smul' := fun r x ↦ by
        ext
        change T ((r : ℂ) • x.ofComplex) = (r : ℂ) • T x.ofComplex
        exact map_smul T (r : ℂ) x.ofComplex }
    ‖T‖
    (fun x ↦ T.le_opNorm x.ofComplex)

@[simp] lemma ofComplex_opRealify (T : H →L[ℂ] H) (x : RealificationHilbert H) :
    (opRealify T x).ofComplex = T x.ofComplex := rfl

@[simp] lemma opRealify_zero : opRealify (0 : H →L[ℂ] H) = 0 := by ext; rfl

@[simp] lemma opRealify_one : opRealify (1 : H →L[ℂ] H) = 1 := by ext; rfl

@[simp] lemma opRealify_add (S T : H →L[ℂ] H) :
    opRealify (S + T) = opRealify S + opRealify T := by ext; rfl

@[simp] lemma opRealify_sub (S T : H →L[ℂ] H) :
    opRealify (S - T) = opRealify S - opRealify T := by ext; rfl

@[simp] lemma opRealify_smul (r : ℝ) (T : H →L[ℂ] H) :
    opRealify (r • T) = r • opRealify T := by
  ext x
  change ((r : ℂ) • T x.ofComplex) = (r : ℂ) • T x.ofComplex
  rfl

@[simp] lemma opRealify_comp (S T : H →L[ℂ] H) :
    opRealify (S.comp T) = (opRealify S).comp (opRealify T) := by ext; rfl

lemma opRealify_injective : Function.Injective (opRealify (H := H)) := by
  intro S T h
  ext v
  exact congrArg RealificationHilbert.ofComplex (DFunLike.congr_fun h ⟨v⟩)

/-- `‖T_ℝ‖ = ‖T‖` (`prop:realification`). -/
@[simp] theorem norm_opRealify (T : H →L[ℂ] H) : ‖opRealify T‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  refine T.opNorm_le_bound (norm_nonneg (opRealify T)) fun v ↦ ?_
  exact (opRealify T).le_opNorm ⟨v⟩

/-- `(T_ℝ)^* = (T^*)_ℝ` (`prop:realification`). -/
@[simp] theorem adjoint_opRealify [CompleteSpace H] (T : H →L[ℂ] H) :
    (opRealify T)† = opRealify (T†) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [inner_def, ofComplex_opRealify, ContinuousLinearMap.adjoint_inner_left]

/-- `T_ℝ` commutes with `J` (`prop:realification`). -/
theorem opRealify_comp_complexJ (T : H →L[ℂ] H) :
    (opRealify T).comp (complexJ H) = (complexJ H).comp (opRealify T) := by
  ext x
  change T (Complex.I • x.ofComplex) = Complex.I • T x.ofComplex
  exact map_smul T Complex.I x.ofComplex

/-- A bounded `ℝ`-linear operator `A` on `H_ℝ` is of the form `T_ℝ` for a bounded `ℂ`-linear
operator `T` if and only if `A` commutes with `J` (`prop:realification`). -/
theorem exists_opRealify_iff_comm_complexJ
    (A : RealificationHilbert H →L[ℝ] RealificationHilbert H) :
    (∃ T : H →L[ℂ] H, opRealify T = A) ↔ A.comp (complexJ H) = (complexJ H).comp A := by
  refine ⟨by rintro ⟨T, rfl⟩; exact opRealify_comp_complexJ T, fun hcomm ↦ ?_⟩
  let T : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (A ⟨v⟩).ofComplex
        map_add' := fun u v ↦ congrArg RealificationHilbert.ofComplex (map_add A ⟨u⟩ ⟨v⟩)
        map_smul' := fun c v ↦ by
          have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
            conv_lhs => rw [← Complex.re_add_im c]
            rw [add_smul, mul_smul]
            rfl
          have hI : (A (complexJ H ⟨v⟩)).ofComplex = Complex.I • (A ⟨v⟩).ofComplex :=
            congrArg RealificationHilbert.ofComplex (DFunLike.congr_fun hcomm ⟨v⟩)
          have hre : (A ⟨(c.re : ℝ) • v⟩).ofComplex = (c.re : ℂ) • (A ⟨v⟩).ofComplex :=
            congrArg RealificationHilbert.ofComplex (A.map_smul c.re ⟨v⟩)
          have him : (A ⟨(c.im : ℝ) • (Complex.I • v)⟩).ofComplex =
              (c.im : ℂ) • (Complex.I • (A ⟨v⟩).ofComplex) := by
            calc (A ⟨(c.im : ℝ) • (Complex.I • v)⟩).ofComplex
                = (A (c.im • complexJ H ⟨v⟩)).ofComplex := rfl
              _ = (c.im • A (complexJ H ⟨v⟩)).ofComplex :=
                  congrArg RealificationHilbert.ofComplex (A.map_smul c.im (complexJ H ⟨v⟩))
              _ = (c.im : ℝ) • (A (complexJ H ⟨v⟩)).ofComplex := rfl
              _ = (c.im : ℂ) • (Complex.I • (A ⟨v⟩).ofComplex) := by
                  rw [hI]
                  rfl
          calc (A ⟨c • v⟩).ofComplex
              = (A (⟨(c.re : ℝ) • v⟩ + ⟨(c.im : ℝ) • (Complex.I • v)⟩)).ofComplex := by
                  rw [hc]; rfl
            _ = (A ⟨(c.re : ℝ) • v⟩).ofComplex +
                  (A ⟨(c.im : ℝ) • (Complex.I • v)⟩).ofComplex :=
                  congrArg RealificationHilbert.ofComplex
                    (map_add A ⟨(c.re : ℝ) • v⟩ ⟨(c.im : ℝ) • (Complex.I • v)⟩)
            _ = (c.re : ℂ) • (A ⟨v⟩).ofComplex +
                  (c.im : ℂ) • (Complex.I • (A ⟨v⟩).ofComplex) := by
                  rw [hre, him]
            _ = c • (A ⟨v⟩).ofComplex := by
                  conv_rhs => rw [← Complex.re_add_im c]
                  rw [add_smul, mul_smul] }
      ‖A‖
      (fun v ↦ A.le_opNorm ⟨v⟩)
  refine ⟨T, ?_⟩
  ext x
  rfl

lemma half_sub_conj_comm_complexJ
    (A : RealificationHilbert H →L[ℝ] RealificationHilbert H) :
    ((1 / 2 : ℝ) • (A - (complexJ H).comp (A.comp (complexJ H)))).comp (complexJ H) =
      (complexJ H).comp ((1 / 2 : ℝ) • (A - (complexJ H).comp (A.comp (complexJ H)))) := by
  ext x
  have hj2 (y : RealificationHilbert H) : complexJ H (complexJ H y) = -y :=
    DFunLike.congr_fun (complexJ_comp_complexJ H) y
  have h1 : (A - (complexJ H).comp (A.comp (complexJ H))) (complexJ H x) =
      A (complexJ H x) + complexJ H (A x) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hj2, map_neg]
    abel
  have h2 : complexJ H ((A - (complexJ H).comp (A.comp (complexJ H))) x) =
      complexJ H (A x) + A (complexJ H x) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hj2]
    abel
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, h1, h2, add_comm]

/-- Complex symmetrization `1/2 (A - J A J)` of a bounded `ℝ`-linear operator `A` on `H_ℝ`,
lifted to a bounded `ℂ`-linear operator on `H` (`prop:realification`). -/
def complexSymmetrize (A : RealificationHilbert H →L[ℝ] RealificationHilbert H) : H →L[ℂ] H :=
  Classical.choose
    ((exists_opRealify_iff_comm_complexJ
      ((1 / 2 : ℝ) • (A - (complexJ H).comp (A.comp (complexJ H))))).mpr
      (half_sub_conj_comm_complexJ A))

/-- `opRealify (complexSymmetrize A) = (1 / 2) • (A - J A J)` (`prop:realification`). -/
theorem opRealify_complexSymmetrize (A : RealificationHilbert H →L[ℝ] RealificationHilbert H) :
    opRealify (complexSymmetrize A) =
      (1 / 2 : ℝ) • (A - (complexJ H).comp (A.comp (complexJ H))) :=
  Classical.choose_spec
    ((exists_opRealify_iff_comm_complexJ
      ((1 / 2 : ℝ) • (A - (complexJ H).comp (A.comp (complexJ H))))).mpr
      (half_sub_conj_comm_complexJ A))

/-- `‖complexSymmetrize A‖ ≤ ‖A‖` (`prop:realification`). -/
theorem norm_complexSymmetrize_le (A : RealificationHilbert H →L[ℝ] RealificationHilbert H) :
    ‖complexSymmetrize A‖ ≤ ‖A‖ := by
  rw [← norm_opRealify, opRealify_complexSymmetrize, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hJ : ‖complexJ H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hcomp : ‖(complexJ H).comp (A.comp (complexJ H))‖ ≤ ‖A‖ := by
    calc ‖(complexJ H).comp (A.comp (complexJ H))‖
        ≤ ‖complexJ H‖ * ‖A.comp (complexJ H)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A‖ * ‖complexJ H‖) :=
          mul_le_mul hJ (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hJ (norm_nonneg A)) zero_le_one
      _ = ‖A‖ := by ring
  have hsub : ‖A - (complexJ H).comp (A.comp (complexJ H))‖ ≤ ‖A‖ + ‖A‖ :=
    (norm_sub_le _ _).trans (add_le_add_right hcomp _)
  linarith

/-- `T` is self-adjoint iff `T_ℝ` is self-adjoint (`prop:realification`). -/
theorem isSelfAdjoint_opRealify_iff [CompleteSpace H] (T : H →L[ℂ] H) :
    IsSelfAdjoint (opRealify T) ↔ IsSelfAdjoint T := by
  rw [IsSelfAdjoint, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, adjoint_opRealify]
  exact opRealify_injective.eq_iff

/-- `T` is normal iff `T_ℝ` is normal (`prop:realification`). -/
theorem isStarNormal_opRealify_iff [CompleteSpace H] (T : H →L[ℂ] H) :
    IsStarNormal (opRealify T) ↔ IsStarNormal T := by
  rw [isStarNormal_iff, isStarNormal_iff, Commute, SemiconjBy, Commute, SemiconjBy,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    adjoint_opRealify, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← opRealify_comp, ← opRealify_comp]
  exact opRealify_injective.eq_iff

/-- `T` is a contraction iff `T_ℝ` is a contraction (`prop:realification`). -/
theorem norm_opRealify_le_one_iff (T : H →L[ℂ] H) :
    ‖opRealify T‖ ≤ 1 ↔ ‖T‖ ≤ 1 := by
  rw [norm_opRealify]

/-- `T` is an isometry iff `T_ℝ` is an isometry (`prop:realification`). -/
theorem isometry_opRealify_iff (T : H →L[ℂ] H) :
    Isometry (opRealify T) ↔ Isometry T := by
  rw [AddMonoidHomClass.isometry_iff_norm, AddMonoidHomClass.isometry_iff_norm]
  exact ⟨fun h v ↦ h ⟨v⟩, fun h x ↦ h x.ofComplex⟩

/-- `T` is unitary iff `T_ℝ` is orthogonal (`prop:realification`). -/
theorem mem_unitary_opRealify_iff [CompleteSpace H] (T : H →L[ℂ] H) :
    opRealify T ∈ unitary (RealificationHilbert H →L[ℝ] RealificationHilbert H) ↔
      T ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, adjoint_opRealify, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← opRealify_comp, ← opRealify_comp, ← opRealify_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨opRealify_injective h1, opRealify_injective h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg opRealify h1, congrArg opRealify h2⟩⟩

/-- `T` is positive iff `T_ℝ` is positive (`prop:realification`). -/
theorem nonneg_opRealify_iff [CompleteSpace H] (T : H →L[ℂ] H) :
    0 ≤ opRealify T ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def', ContinuousLinearMap.isPositive_def',
    isSelfAdjoint_opRealify_iff]
  exact and_congr_right fun _ ↦ ⟨fun h v ↦ h ⟨v⟩, fun h x ↦ h x.ofComplex⟩

section SquareRoot

/-- Positive square-root identity `(P^{1/2})_ℝ = (P_ℝ)^{1/2}` (`app:realification`). -/
theorem opRealify_sqrt [CompleteSpace H] {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    opRealify (CFC.sqrt P) = CFC.sqrt (opRealify P) := by
  symm
  refine CFC.sqrt_unique ?_ ?_
  · rw [ContinuousLinearMap.mul_def, ← opRealify_comp, ← ContinuousLinearMap.mul_def,
      CFC.sqrt_mul_sqrt_self P hP]
  · exact (nonneg_opRealify_iff (CFC.sqrt P)).mpr (CFC.sqrt_nonneg P)

end SquareRoot

end Inner

end RealificationHilbert

end Papers.arxiv_2610_04608

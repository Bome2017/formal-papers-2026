module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Structure Theory for $u$-Generalized Hessian Pre-Lie Algebras

This file formalizes Section 4.1 of Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`), proving the structure theorems for $u$-generalized Hessian pre-Lie algebras
in both the non-isotropic ($\gamma(u, u) \neq 0$) and isotropic ($\gamma(u, u) = 0$) regimes:

- **Non-isotropic annihilator extension** (`thm:nonisotropic-u-construction`,
  `thm:nonisotropic-u-characterization`): `nonisotropic_isGenHessianPreLie` constructs a
  $u$-generalized Hessian pre-Lie algebra on $V \times F$ from any Hessian pre-Lie algebra
  $(V, *, f)$ and nonzero scalar $c$, and `exists_nonisotropic_equiv` (with explicit equivalence
  `nonisotropicEquiv`) proves that every $u$-generalized Hessian pre-Lie algebra with
  $\gamma(u, u) \neq 0$ arises in this way.
- **Isotropic double extension** (`thm:isotropic-u-construction`,
  `cor:isotropic-u-simple-extension`, `thm:isotropic-u-characterization`):
  `doubleExt_isGenHessianPreLie` constructs a $u$-generalized Hessian pre-Lie algebra on
  $F \times A \times F$ from a Hessian pre-Lie algebra $(A, *, \gamma)$ together with compatible
  double-extension data (`DoubleExtData`), `simpleDoubleExt_isGenHessianPreLie` specializes this
  to a $\gamma$-skew-symmetric derivation $D$, and `exists_doubleExt_equiv` proves that over any
  field of characteristic not $2$, every $u$-generalized Hessian pre-Lie algebra with $u \neq 0$
  and $\gamma(u, u) = 0$ arises from this construction.

All results are proved from scratch under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_04041

open LinearMap

private theorem nondegenerate_of_isSymm {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : LinearMap.BilinForm R M} (hsymm : B.IsSymm)
    (hsep : ∀ x : M, (∀ y : M, B x y = 0) → x = 0) : B.Nondegenerate :=
  ⟨hsep, fun y hy => hsep y fun x => by rw [hsymm.eq]; exact hy x⟩

/-! ### 1. Non-Isotropic Annihilator Extension -/

section NonIsotropicElement

variable {F V : Type*} [CommRing F] [AddCommGroup V]

/-- The distinguished annihilator element `(0, 1) ∈ V × F` in the non-isotropic extension. -/
def nonisotropicU : V × F := (0, 1)

/-- Definitional unfolding of `nonisotropicU`. -/
theorem nonisotropicU_def : nonisotropicU (F := F) (V := V) = (0, 1) := by rfl

@[simp]
theorem nonisotropicU_fst : (nonisotropicU (F := F) (V := V)).1 = 0 := by rfl

@[simp]
theorem nonisotropicU_snd : (nonisotropicU (F := F) (V := V)).2 = 1 := by rfl

end NonIsotropicElement

section NonIsotropicConstruction

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- The non-isotropic annihilator extension multiplication on `V × F`, sending
`((x, s), (y, t)) ↦ (star x y, -f x y)`. -/
def nonisotropicMul (star : V →ₗ[F] V →ₗ[F] V) (f : LinearMap.BilinForm F V) :
    (V × F) →ₗ[F] (V × F) →ₗ[F] (V × F) :=
  LinearMap.mk₂ F (fun p q => (star p.1 q.1, -f p.1 q.1))
    (fun p₁ p₂ q => Prod.ext (by simp) (by simp; ring))
    (fun c p q => Prod.ext (by simp) (by simp))
    (fun p q₁ q₂ => Prod.ext (by simp) (by simp; ring))
    (fun c p q => Prod.ext (by simp) (by simp))

@[simp]
theorem nonisotropicMul_apply (star : V →ₗ[F] V →ₗ[F] V) (f : LinearMap.BilinForm F V)
    (p q : V × F) :
    nonisotropicMul star f p q = (star p.1 q.1, -f p.1 q.1) := by rfl

/-- The extended symmetric bilinear form on `V × F`, sending
`((x, s), (y, t)) ↦ f x y + c * s * t`. -/
def nonisotropicForm (f : LinearMap.BilinForm F V) (c : F) : LinearMap.BilinForm F (V × F) :=
  LinearMap.mk₂ F (fun p q => f p.1 q.1 + c * p.2 * q.2)
    (fun p₁ p₂ q => by simp; ring)
    (fun r p q => by simp; ring)
    (fun p q₁ q₂ => by simp; ring)
    (fun r p q => by simp; ring)

@[simp]
theorem nonisotropicForm_apply (f : LinearMap.BilinForm F V) (c : F) (p q : V × F) :
    nonisotropicForm f c p q = f p.1 q.1 + c * p.2 * q.2 := by rfl

/-- The non-isotropic annihilator extension of a Hessian pre-Lie algebra `(V, star, f)` with
nonzero scalar `c` is a `u`-generalized Hessian pre-Lie algebra. -/
theorem nonisotropic_isGenHessianPreLie [IsDomain F]
    {star : V →ₗ[F] V →ₗ[F] V} {f : LinearMap.BilinForm F V} {c : F}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0) :
    IsGenHessianPreLie (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) := by
  rw [isHessianPreLie_iff] at hV
  rcases hV with ⟨hls, hsymm, hnondeg, hcoc⟩
  have hsymm' : (nonisotropicForm f c).IsSymm := ⟨fun p q => by
    simp only [nonisotropicForm_apply]
    rw [hsymm.eq p.1 q.1]
    ring⟩
  rw [isGenHessianPreLie_iff]
  refine ⟨?_, ?_, hsymm', ?_, ?_⟩
  · rw [isLeftSymmetric_iff] at hls ⊢
    intro p q r
    refine Prod.ext ?_ ?_
    · simpa [nonisotropicMul_apply] using hls p.1 q.1 r.1
    · simp only [nonisotropicMul_apply, Prod.snd_sub]
      have h := hcoc p.1 q.1 r.1
      linear_combination -h
  · rw [mem_annihilator]
    intro p
    constructor <;> refine Prod.ext ?_ ?_ <;> simp [nonisotropicMul_apply, nonisotropicU_def]
  · refine nondegenerate_of_isSymm hsymm' fun p hp => ?_
    have hp2 : p.2 = 0 := by
      have h0 := hp (0, 1)
      simp only [nonisotropicForm_apply, map_zero, zero_add, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc
    have hp1 : p.1 = 0 := by
      apply hnondeg.1
      intro y
      have h0 := hp (y, 0)
      simpa [nonisotropicForm_apply] using h0
    exact Prod.ext hp1 hp2
  · rw [isGenHessianCocycle_iff]
    intro p q r
    simp only [nonisotropicForm_apply, nonisotropicMul_apply, nonisotropicU_fst, nonisotropicU_snd,
      map_zero, zero_add, mul_one]
    have h1 := hcoc p.1 q.1 r.1
    have h2 : f p.1 q.1 - f q.1 p.1 = 0 := sub_eq_zero.mpr (hsymm.eq p.1 q.1)
    linear_combination h1 - c * r.2 * h2

end NonIsotropicConstruction

section NonIsotropicCharacterization

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Orthogonal projection of `a : A` onto `ker (γ u)` along `u` when `γ u u ≠ 0`. -/
def nonisotropicProj (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0) :
    A →ₗ[F] LinearMap.ker (γ u) where
  toFun a :=
    ⟨a - ((γ u u)⁻¹ * γ u a) • u, by
      simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      field_simp [hu]
      ring⟩
  map_add' a b := by
    ext
    simp only [Submodule.coe_add, map_add, mul_add, add_smul]
    abel
  map_smul' c a := by
    ext
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_eq_mul, smul_sub, smul_smul]
    ring_nf

@[simp]
theorem nonisotropicProj_coe (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0) (a : A) :
    (nonisotropicProj γ u hu a : A) = a - ((γ u u)⁻¹ * γ u a) • u := by rfl

@[simp]
theorem nonisotropicProj_self (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0) :
    nonisotropicProj γ u hu u = 0 := by
  ext
  simp [inv_mul_cancel₀ hu]

@[simp]
theorem nonisotropicProj_mem (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0)
    (x : LinearMap.ker (γ u)) :
    nonisotropicProj γ u hu x.1 = x := by
  ext
  simp [LinearMap.mem_ker.mp x.2]

/-- Canonical linear equivalence `A ≃ₗ[F] ker (γ u) × F` splitting along a non-isotropic
vector `u`. -/
def nonisotropicLinearEquiv (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0) :
    A ≃ₗ[F] LinearMap.ker (γ u) × F where
  toFun a := (nonisotropicProj γ u hu a, (γ u u)⁻¹ * γ u a)
  invFun p := p.1.1 + p.2 • u
  map_add' a b := Prod.ext (by simp) (by simp [mul_add])
  map_smul' c a := Prod.ext (by simp) (by simp; ring)
  left_inv a := by simp [nonisotropicProj_coe]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp [nonisotropicProj_mem, nonisotropicProj_self]
    · simp only [map_add, map_smul, smul_eq_mul, LinearMap.mem_ker.mp p.1.2, zero_add]
      rw [← mul_assoc, mul_comm (γ u u)⁻¹ p.2, mul_assoc, inv_mul_cancel₀ hu, mul_one]

@[simp]
theorem nonisotropicLinearEquiv_apply (γ : LinearMap.BilinForm F A) (u : A)
    (hu : γ u u ≠ 0) (a : A) :
    nonisotropicLinearEquiv γ u hu a = (nonisotropicProj γ u hu a, (γ u u)⁻¹ * γ u a) := by rfl

@[simp]
theorem nonisotropicLinearEquiv_symm_apply (γ : LinearMap.BilinForm F A) (u : A)
    (hu : γ u u ≠ 0) (p : LinearMap.ker (γ u) × F) :
    (nonisotropicLinearEquiv γ u hu).symm p = p.1.1 + p.2 • u := by rfl

/-- Dimension relation `finrank (ker (γ u)) + 1 = finrank A` for a non-isotropic vector `u`. -/
theorem finrank_nonisotropic_ker [Module.Finite F A]
    (γ : LinearMap.BilinForm F A) (u : A) (hu : γ u u ≠ 0) :
    Module.finrank F (LinearMap.ker (γ u)) + 1 = Module.finrank F A := by
  have h := (nonisotropicLinearEquiv γ u hu).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact h.symm

/-- The induced product `star` on `ker (γ u)` obtained by projecting `mul` onto `ker (γ u)`. -/
def nonisotropicStar (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (γ : LinearMap.BilinForm F A)
    (hu : γ u u ≠ 0) :
    LinearMap.ker (γ u) →ₗ[F] LinearMap.ker (γ u) →ₗ[F] LinearMap.ker (γ u) :=
  LinearMap.mk₂ F (fun x y => nonisotropicProj γ u hu (mul x.1 y.1))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem nonisotropicStar_apply (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    (γ : LinearMap.BilinForm F A) (hu : γ u u ≠ 0) (x y : LinearMap.ker (γ u)) :
    nonisotropicStar mul u γ hu x y = nonisotropicProj γ u hu (mul x.1 y.1) := by rfl

/-- The restriction of `γ` to `ker (γ u)`. -/
def nonisotropicSubForm (γ : LinearMap.BilinForm F A) (u : A) :
    LinearMap.BilinForm F (LinearMap.ker (γ u)) :=
  LinearMap.mk₂ F (fun x y => γ x.1 y.1)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem nonisotropicSubForm_apply (γ : LinearMap.BilinForm F A) (u : A)
    (x y : LinearMap.ker (γ u)) :
    nonisotropicSubForm γ u x y = γ x.1 y.1 := by rfl

private theorem nonisotropic_gamma_u_mul {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ)
    (x y : LinearMap.ker (γ u)) :
    γ u (mul x.1 y.1) = -(γ u u * γ x.1 y.1) := by
  rw [isGenHessianPreLie_iff] at hA
  rcases hA with ⟨_, hann, hsymm, _, hcoc⟩
  rw [isGenHessianCocycle_iff] at hcoc
  have h := hcoc u x.1 y.1
  have hux : mul u x.1 = 0 := (mem_annihilator.mp hann x.1).1
  have hxu : mul x.1 u = 0 := (mem_annihilator.mp hann x.1).2
  have huy : mul u y.1 = 0 := (mem_annihilator.mp hann y.1).1
  have hgx : γ x.1 u = 0 := by rw [hsymm.eq x.1 u]; exact LinearMap.mem_ker.mp x.2
  simp only [hux, hxu, huy, hgx, map_zero, LinearMap.zero_apply, zero_mul] at h
  linear_combination -h

private theorem nonisotropic_mul_eq {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ) (hu : γ u u ≠ 0)
    (x y : LinearMap.ker (γ u)) :
    mul x.1 y.1 = (nonisotropicStar mul u γ hu x y).1 - γ x.1 y.1 • u := by
  simp only [nonisotropicStar_apply, nonisotropicProj_coe, nonisotropic_gamma_u_mul hA x y,
    mul_neg, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, neg_smul, sub_neg_eq_add]
  abel

/-- On `ker (γ u)`, the induced product and restricted form give a Hessian pre-Lie algebra
whenever `γ u u ≠ 0`. -/
theorem nonisotropic_isHessianPreLie {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ) (hu : γ u u ≠ 0) :
    IsHessianPreLie (nonisotropicStar mul u γ hu) (nonisotropicSubForm γ u) := by
  have hA' := hA
  rw [isGenHessianPreLie_iff] at hA
  rcases hA with ⟨hls, hann, hsymm, hnondeg, hcoc⟩
  have hsymm' : (nonisotropicSubForm γ u).IsSymm := ⟨fun x y => hsymm.eq x.1 y.1⟩
  rw [isHessianPreLie_iff]
  refine ⟨?_, hsymm', ?_, ?_⟩
  · rw [isLeftSymmetric_iff] at hls ⊢
    intro x y z
    have hxy := nonisotropic_mul_eq hA' hu x y
    have hyz := nonisotropic_mul_eq hA' hu y z
    have hyx := nonisotropic_mul_eq hA' hu y x
    have hxz := nonisotropic_mul_eq hA' hu x z
    have huL : ∀ a, mul u a = 0 := fun a => (mem_annihilator.mp hann a).1
    have huR : ∀ a, mul a u = 0 := fun a => (mem_annihilator.mp hann a).2
    have h1 := congrArg (nonisotropicProj γ u hu) (hls x.1 y.1 z.1)
    simp only [map_sub] at h1
    rw [hxy, hyz, hyx, hxz] at h1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, huL, huR,
      smul_zero, sub_zero] at h1
    simpa [nonisotropicStar_apply] using h1
  · refine nondegenerate_of_isSymm hsymm' fun x hx => ?_
    ext
    apply hnondeg.1
    intro a
    have ha : a = (nonisotropicProj γ u hu a).1 + ((γ u u)⁻¹ * γ u a) • u := by
      simp [nonisotropicProj_coe]
    rw [ha, map_add, map_smul, smul_eq_mul]
    have h1 : γ x.1 (nonisotropicProj γ u hu a).1 = 0 := hx (nonisotropicProj γ u hu a)
    have h2 : γ x.1 u = 0 := by rw [hsymm.eq x.1 u]; exact LinearMap.mem_ker.mp x.2
    rw [h1, h2, mul_zero, add_zero]
  · intro x y z
    rw [isGenHessianCocycle_iff] at hcoc
    have h := hcoc x.1 y.1 z.1
    have hgx : γ x.1 u = 0 := by rw [hsymm.eq x.1 u]; exact LinearMap.mem_ker.mp x.2
    have hgy : γ y.1 u = 0 := by rw [hsymm.eq y.1 u]; exact LinearMap.mem_ker.mp y.2
    have hgz : γ u z.1 = 0 := LinearMap.mem_ker.mp z.2
    have h1 : γ (mul x.1 y.1) z.1 = γ (nonisotropicStar mul u γ hu x y).1 z.1 := by
      rw [nonisotropic_mul_eq hA' hu x y, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hgz, smul_zero, sub_zero]
    have h2 : γ x.1 (mul y.1 z.1) = γ x.1 (nonisotropicStar mul u γ hu y z).1 := by
      rw [nonisotropic_mul_eq hA' hu y z, map_sub, map_smul, hgx, smul_zero, sub_zero]
    have h3 : γ (mul y.1 x.1) z.1 = γ (nonisotropicStar mul u γ hu y x).1 z.1 := by
      rw [nonisotropic_mul_eq hA' hu y x, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hgz, smul_zero, sub_zero]
    have h4 : γ y.1 (mul x.1 z.1) = γ y.1 (nonisotropicStar mul u γ hu x z).1 := by
      rw [nonisotropic_mul_eq hA' hu x z, map_sub, map_smul, hgy, smul_zero, sub_zero]
    simp only [nonisotropicSubForm_apply]
    rw [← h1, ← h2, ← h3, ← h4]
    simpa [hgx, hgy] using h

/-- Explicit isomorphism of `u`-generalized Hessian pre-Lie algebras identifying `(A, mul, γ, u)`
with the non-isotropic annihilator extension of `ker (γ u)`. -/
def nonisotropicEquiv {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {γ : LinearMap.BilinForm F A}
    (hA : IsGenHessianPreLie mul u γ) (hu : γ u u ≠ 0) :
    GenHessianPreLieEquiv mul u γ
      (nonisotropicMul (nonisotropicStar mul u γ hu) (nonisotropicSubForm γ u))
      nonisotropicU
      (nonisotropicForm (nonisotropicSubForm γ u) (γ u u)) where
  toLinearEquiv := nonisotropicLinearEquiv γ u hu
  map_mul' a b := by
    have hann := (isGenHessianPreLie_iff.mp hA).2.1
    have huL : ∀ z, mul u z = 0 := fun z => (mem_annihilator.mp hann z).1
    have huR : ∀ z, mul z u = 0 := fun z => (mem_annihilator.mp hann z).2
    let x := nonisotropicProj γ u hu a
    let y := nonisotropicProj γ u hu b
    have ha : a = x.1 + ((γ u u)⁻¹ * γ u a) • u := by simp [x, nonisotropicProj_coe]
    have hb : b = y.1 + ((γ u u)⁻¹ * γ u b) • u := by simp [y, nonisotropicProj_coe]
    have hmul : mul a b = mul x.1 y.1 := by
      conv_lhs => rw [ha, hb]
      simp [huL, huR]
    apply (nonisotropicLinearEquiv γ u hu).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    simp only [nonisotropicLinearEquiv_symm_apply, nonisotropicMul_apply,
      nonisotropicSubForm_apply]
    change mul a b = (nonisotropicStar mul u γ hu x y).1 + (-γ x.1 y.1) • u
    rw [hmul, nonisotropic_mul_eq hA hu x y, neg_smul, sub_eq_add_neg]
  map_u' := by
    refine Prod.ext ?_ ?_
    · exact nonisotropicProj_self γ u hu
    · change (γ u u)⁻¹ * γ u u = 1
      exact inv_mul_cancel₀ hu
  map_gamma' a b := by
    have hsymm := (isGenHessianPreLie_iff.mp hA).2.2.1
    let x := nonisotropicProj γ u hu a
    let y := nonisotropicProj γ u hu b
    let s := (γ u u)⁻¹ * γ u a
    let t := (γ u u)⁻¹ * γ u b
    have ha : a = x.1 + s • u := by simp [x, s, nonisotropicProj_coe]
    have hb : b = y.1 + t • u := by simp [y, t, nonisotropicProj_coe]
    have hgx : γ x.1 u = 0 := by rw [hsymm.eq x.1 u]; exact LinearMap.mem_ker.mp x.2
    have hgy : γ u y.1 = 0 := LinearMap.mem_ker.mp y.2
    change γ x.1 y.1 + γ u u * s * t = γ a b
    conv_rhs => rw [ha, hb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hgx, hgy, mul_zero, add_zero, zero_add]
    ring

/-- Every `u`-generalized Hessian pre-Lie algebra with `γ u u ≠ 0` is isomorphic to the
non-isotropic annihilator extension of a Hessian pre-Lie algebra on `ker (γ u)`. -/
theorem exists_nonisotropic_equiv {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ) (hu : γ u u ≠ 0) :
    ∃ (star : LinearMap.ker (γ u) →ₗ[F] LinearMap.ker (γ u) →ₗ[F] LinearMap.ker (γ u))
      (f : LinearMap.BilinForm F (LinearMap.ker (γ u))),
      IsHessianPreLie star f ∧
        Nonempty (GenHessianPreLieEquiv mul u γ
          (nonisotropicMul star f) nonisotropicU (nonisotropicForm f (γ u u))) :=
  ⟨nonisotropicStar mul u γ hu, nonisotropicSubForm γ u,
    nonisotropic_isHessianPreLie hA hu, ⟨nonisotropicEquiv hA hu⟩⟩

end NonIsotropicCharacterization

/-! ### 2. Isotropic Double Extension -/

section IsotropicElement

variable {F A : Type*} [CommRing F] [AddCommGroup A]

/-- The distinguished isotropic annihilator element `(1, 0, 0) ∈ F × A × F`. -/
def doubleExtU : F × A × F := (1, 0, 0)

/-- Definitional unfolding of `doubleExtU`. -/
theorem doubleExtU_def : doubleExtU (F := F) (A := A) = (1, 0, 0) := by rfl

@[simp]
theorem doubleExtU_fst : (doubleExtU (F := F) (A := A)).1 = 1 := by rfl

@[simp]
theorem doubleExtU_snd_fst : (doubleExtU (F := F) (A := A)).2.1 = 0 := by rfl

@[simp]
theorem doubleExtU_snd_snd : (doubleExtU (F := F) (A := A)).2.2 = 0 := by rfl

end IsotropicElement

section IsotropicConstruction

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Compatible double-extension parameters `(β, D, E, del, ρ, b₀, μ)` on a Hessian pre-Lie algebra
`(A, star, γ)` satisfying the ten compatibility identities for an isotropic double extension. -/
structure DoubleExtData (star : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) where
  /-- Scalar bilinear form `β : A × A → F` appearing in `x · y = x * y + β(x, y) u`. -/
  β : LinearMap.BilinForm F A
  /-- Endomorphism `D : A → A` appearing in `v · x = D(x) + ∂(x) u`. -/
  D : Module.End F A
  /-- Endomorphism `E : A → A` appearing in `x · v = E(x) + ρ(x) u`. -/
  E : Module.End F A
  /-- Linear functional `∂ : A → F` appearing in `v · x = D(x) + ∂(x) u`. -/
  del : Module.Dual F A
  /-- Linear functional `ρ : A → F` appearing in `x · v = E(x) + ρ(x) u`. -/
  ρ : Module.Dual F A
  /-- Element `b₀ ∈ A` appearing in `v · v = b₀ + μ u + v`. -/
  b₀ : A
  /-- Scalar `μ ∈ F` appearing in `v · v = b₀ + μ u + v`. -/
  μ : F
  /-- Cocycle compatibility on `(v, x, z)`. -/
  G1 : ∀ x z : A, γ (D x) z - β x z - γ (E x) z + γ x (D z) - γ x z = 0
  /-- Cocycle compatibility on `(v, x, v)`. -/
  G2 : ∀ x : A, del x - 2 * ρ x + γ x b₀ = 0
  /-- Cocycle compatibility on `(x, y, v)`. -/
  G3 : ∀ x y : A, β x y - β y x - γ x (E y) + γ y (E x) = 0
  /-- Left-symmetric `u`-component compatibility on `(x, y, z)`. -/
  L1 : ∀ x y z : A, β (star x y) z - β x (star y z) - β (star y x) z + β y (star x z) = 0
  /-- Left-symmetric `A`-component compatibility on `(x, y, v)`. -/
  L2 : ∀ x y : A, E (star x y) - star x (E y) - E (star y x) + star y (E x) = 0
  /-- Left-symmetric `u`-component compatibility on `(x, y, v)`. -/
  L3 : ∀ x y : A, ρ (star x y) - β x (E y) - ρ (star y x) + β y (E x) = 0
  /-- Left-symmetric `A`-component compatibility on `(v, x, z)`. -/
  L4 : ∀ x z : A, star (D x) z - D (star x z) - star (E x) z + star x (D z) = 0
  /-- Left-symmetric `u`-component compatibility on `(v, x, z)`. -/
  L5 : ∀ x z : A, β (D x) z - del (star x z) - β (E x) z + β x (D z) = 0
  /-- Left-symmetric `A`-component compatibility on `(v, x, v)`. -/
  L6 : ∀ x : A, E (D x) - D (E x) - E (E x) + star x b₀ + E x = 0
  /-- Left-symmetric `u`-component compatibility on `(v, x, v)`. -/
  L7 : ∀ x : A, ρ (D x) - del (E x) - ρ (E x) + β x b₀ + ρ x = 0

/-- Raw bilinear product on `F × A × F` built from the seven double-extension parameters. -/
private def doubleExtMulRaw (star : A →ₗ[F] A →ₗ[F] A) (β : LinearMap.BilinForm F A)
    (D E : Module.End F A) (del ρ : Module.Dual F A) (b₀ : A) (μ : F) :
    (F × A × F) →ₗ[F] (F × A × F) →ₗ[F] (F × A × F) :=
  LinearMap.mk₂ F
    (fun p q =>
      (β p.2.1 q.2.1 + p.2.2 * del q.2.1 + q.2.2 * ρ p.2.1 + p.2.2 * q.2.2 * μ,
        star p.2.1 q.2.1 + p.2.2 • D q.2.1 + q.2.2 • E p.2.1 + (p.2.2 * q.2.2) • b₀,
        p.2.2 * q.2.2))
    (fun p₁ p₂ q => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; module
      · simp only [Prod.snd_add]; ring)
    (fun c p q => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
        module
      · simp only [Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q₁ q₂ => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      · simp only [Prod.fst_add, Prod.snd_add, map_add]; module
      · simp only [Prod.snd_add]; ring)
    (fun c p q => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; module
      · simp only [Prod.smul_snd, smul_eq_mul]; ring)

/-- The double-extension bilinear product on `F × A × F` determined by `star` and `data`. -/
def doubleExtMul (star : A →ₗ[F] A →ₗ[F] A) {γ : LinearMap.BilinForm F A}
    (data : DoubleExtData star γ) :
    (F × A × F) →ₗ[F] (F × A × F) →ₗ[F] (F × A × F) :=
  doubleExtMulRaw star data.β data.D data.E data.del data.ρ data.b₀ data.μ

@[simp]
theorem doubleExtMul_apply (star : A →ₗ[F] A →ₗ[F] A) {γ : LinearMap.BilinForm F A}
    (data : DoubleExtData star γ) (p q : F × A × F) :
    doubleExtMul star data p q =
      (data.β p.2.1 q.2.1 + p.2.2 * data.del q.2.1 + q.2.2 * data.ρ p.2.1 +
          p.2.2 * q.2.2 * data.μ,
        star p.2.1 q.2.1 + p.2.2 • data.D q.2.1 + q.2.2 • data.E p.2.1 +
          (p.2.2 * q.2.2) • data.b₀,
        p.2.2 * q.2.2) := by rfl

/-- The extended symmetric bilinear form on `F × A × F`, sending
`((s₁, x, t₁), (s₂, y, t₂)) ↦ γ x y + s₁ * t₂ + t₁ * s₂`. -/
def doubleExtForm (γ : LinearMap.BilinForm F A) : LinearMap.BilinForm F (F × A × F) :=
  LinearMap.mk₂ F (fun p q => γ p.2.1 q.2.1 + p.1 * q.2.2 + p.2.2 * q.1)
    (fun p₁ p₂ q => by simp; ring)
    (fun c p q => by simp; ring)
    (fun p q₁ q₂ => by simp; ring)
    (fun c p q => by simp; ring)

@[simp]
theorem doubleExtForm_apply (γ : LinearMap.BilinForm F A) (p q : F × A × F) :
    doubleExtForm γ p q = γ p.2.1 q.2.1 + p.1 * q.2.2 + p.2.2 * q.1 := by rfl

/-- The isotropic double extension of a Hessian pre-Lie algebra `(A, star, γ)` by compatible
data `DoubleExtData star γ` is a `u`-generalized Hessian pre-Lie algebra. -/
theorem doubleExt_isGenHessianPreLie {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (data : DoubleExtData star γ) :
    IsGenHessianPreLie (doubleExtMul star data) doubleExtU (doubleExtForm γ) := by
  rw [isHessianPreLie_iff] at hA
  rcases hA with ⟨hls, hsymm, hnondeg, hcoc⟩
  have hsymm' : (doubleExtForm γ).IsSymm := ⟨fun p q => by
    simp only [doubleExtForm_apply]
    rw [hsymm.eq p.2.1 q.2.1]
    ring⟩
  rw [isGenHessianPreLie_iff]
  refine ⟨?_, ?_, hsymm', ?_, ?_⟩
  · rw [isLeftSymmetric_iff] at hls ⊢
    intro ⟨s₁, x, t₁⟩ ⟨s₂, y, t₂⟩ ⟨s₃, z, t₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [doubleExtMul_apply, Prod.fst_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination data.L1 x y z + t₃ * data.L3 x y + t₁ * data.L5 y z -
        t₂ * data.L5 x z + t₁ * t₃ * data.L7 y - t₂ * t₃ * data.L7 x
    · simp only [doubleExtMul_apply, Prod.snd_sub, Prod.fst_sub, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      have hls' : star (star x y) z - star x (star y z) -
          (star (star y x) z - star y (star x z)) = 0 := sub_eq_zero.mpr (hls x y z)
      have hcomb :
          (star (star x y) z - star x (star y z) -
              (star (star y x) z - star y (star x z))) +
            t₃ • (data.E (star x y) - star x (data.E y) -
              data.E (star y x) + star y (data.E x)) +
            t₁ • (star (data.D y) z - data.D (star y z) -
              star (data.E y) z + star y (data.D z)) -
            t₂ • (star (data.D x) z - data.D (star x z) -
              star (data.E x) z + star x (data.D z)) +
            (t₁ * t₃) • (data.E (data.D y) - data.D (data.E y) -
              data.E (data.E y) + star y data.b₀ + data.E y) -
            (t₂ * t₃) • (data.E (data.D x) - data.D (data.E x) -
              data.E (data.E x) + star x data.b₀ + data.E x) = 0 := by
        rw [hls', data.L2 x y, data.L4 y z, data.L4 x z, data.L6 y, data.L6 x]
        simp
      apply sub_eq_zero.mp
      rw [← hcomb]
      module
    · simp only [doubleExtMul_apply, Prod.snd_sub]
      ring
  · rw [mem_annihilator]
    intro p
    constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [doubleExtMul_apply, doubleExtU_def]
  · refine nondegenerate_of_isSymm hsymm' fun p hp => ?_
    have hp2 : p.2.2 = 0 := by
      have h0 := hp (1, 0, 0)
      simpa [doubleExtForm_apply] using h0
    have hp1 : p.1 = 0 := by
      have h0 := hp (0, 0, 1)
      simpa [doubleExtForm_apply] using h0
    have hpx : p.2.1 = 0 := by
      apply hnondeg.1
      intro y
      have h0 := hp (0, y, 0)
      simpa [doubleExtForm_apply] using h0
    exact Prod.ext hp1 (Prod.ext hpx hp2)
  · rw [isGenHessianCocycle_iff]
    intro ⟨s₁, x, t₁⟩ ⟨s₂, y, t₂⟩ ⟨s₃, z, t₃⟩
    simp only [doubleExtForm_apply, doubleExtMul_apply, doubleExtU_fst, doubleExtU_snd_fst,
      doubleExtU_snd_snd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, map_zero, zero_add, mul_zero, mul_one, add_zero]
    linear_combination hcoc x y z + t₁ * data.G1 y z - t₂ * data.G1 x z +
      t₁ * t₃ * data.G2 y - t₂ * t₃ * data.G2 x + t₃ * data.G3 x y

/-- Simple double-extension data associated to a `γ`-skew-symmetric derivation `D` of a Hessian
pre-Lie algebra `(A, star, γ)`, taking `β = -γ` and all other parameters zero. -/
def simpleDoubleExtData {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    DoubleExtData star γ where
  β := -γ
  D := D
  E := 0
  del := 0
  ρ := 0
  b₀ := 0
  μ := 0
  G1 x z := by
    simp only [LinearMap.neg_apply, LinearMap.zero_apply, map_zero]
    linear_combination hSkew x z
  G2 _ := by simp
  G3 x y := by
    simp only [LinearMap.neg_apply, LinearMap.zero_apply, map_zero]
    rw [(isHessianPreLie_iff.mp hA).2.1.eq x y]
    ring
  L1 x y z := by
    simp only [LinearMap.neg_apply]
    linear_combination -(isHessianPreLie_iff.mp hA).2.2.2 x y z
  L2 _ _ := by simp
  L3 _ _ := by simp
  L4 x z := by
    simp only [LinearMap.zero_apply, map_zero, sub_zero]
    rw [hDer x z]
    abel
  L5 x z := by
    simp only [LinearMap.neg_apply, LinearMap.zero_apply, map_zero]
    linear_combination -(hSkew x z)
  L6 _ := by simp
  L7 _ := by simp

@[simp]
theorem simpleDoubleExtData_β {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).β = -γ := by rfl

@[simp]
theorem simpleDoubleExtData_D {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).D = D := by rfl

@[simp]
theorem simpleDoubleExtData_E {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).E = 0 := by rfl

@[simp]
theorem simpleDoubleExtData_del {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).del = 0 := by rfl

@[simp]
theorem simpleDoubleExtData_ρ {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).ρ = 0 := by rfl

@[simp]
theorem simpleDoubleExtData_b₀ {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).b₀ = 0 := by rfl

@[simp]
theorem simpleDoubleExtData_μ {star : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A}
    (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    (simpleDoubleExtData hA D hDer hSkew).μ = 0 := by rfl

/-- Any `γ`-skew-symmetric derivation `D` of a Hessian pre-Lie algebra `(A, star, γ)` yields a
`u`-generalized Hessian pre-Lie algebra via the simple isotropic double extension. -/
theorem simpleDoubleExt_isGenHessianPreLie {star : A →ₗ[F] A →ₗ[F] A}
    {γ : LinearMap.BilinForm F A} (hA : IsHessianPreLie star γ) (D : Module.End F A)
    (hDer : ∀ x y : A, D (star x y) = star (D x) y + star x (D y))
    (hSkew : ∀ x y : A, γ (D x) y + γ x (D y) = 0) :
    IsGenHessianPreLie (doubleExtMul star (simpleDoubleExtData hA D hDer hSkew))
      doubleExtU (doubleExtForm γ) :=
  doubleExt_isGenHessianPreLie hA (simpleDoubleExtData hA D hDer hSkew)

end IsotropicConstruction

section IsotropicCharacterization

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Given a nonzero isotropic vector `u` for a nondegenerate symmetric bilinear form `γ` over a
field of characteristic not `2`, there exists an isotropic vector `v` with `γ u v = 1`. -/
theorem exists_isotropic_dual {γ : LinearMap.BilinForm F A} (hsymm : γ.IsSymm)
    (hnondeg : γ.Nondegenerate) (h2 : (2 : F) ≠ 0) {u : A} (hu : u ≠ 0) (huu : γ u u = 0) :
    ∃ v : A, γ u v = 1 ∧ γ v v = 0 := by
  have hex : ∃ w : A, γ u w ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (hnondeg.1 u h)
  rcases hex with ⟨w, hw⟩
  let v₁ : A := (γ u w)⁻¹ • w
  have hv₁ : γ u v₁ = 1 := by
    simp only [v₁, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hw
  let v : A := v₁ - ((2 : F)⁻¹ * γ v₁ v₁) • u
  refine ⟨v, ?_, ?_⟩
  · simp only [v, map_sub, map_smul, smul_eq_mul, hv₁, huu, mul_zero, sub_zero]
  · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, hv₁, hsymm.eq v₁ u]
    field_simp [h2]
    ring

/-- The orthogonal complement `ker (γ u) ⊓ ker (γ v)` of a hyperbolic pair `(u, v)`. -/
def doubleExtSubspace (γ : LinearMap.BilinForm F A) (u v : A) : Submodule F A :=
  LinearMap.ker (γ u) ⊓ LinearMap.ker (γ v)

@[simp]
theorem mem_doubleExtSubspace {γ : LinearMap.BilinForm F A} {u v x : A} :
    x ∈ doubleExtSubspace γ u v ↔ γ u x = 0 ∧ γ v x = 0 := by
  simp [doubleExtSubspace]

/-- Projection of `A` onto `doubleExtSubspace γ u v` along a hyperbolic pair `(u, v)`. -/
def doubleExtProj (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    A →ₗ[F] doubleExtSubspace γ u v where
  toFun a :=
    ⟨a - γ v a • u - γ u a • v, by
      rw [mem_doubleExtSubspace]
      exact ⟨by simp [huu, huv], by simp [hsymm.eq v u, huv, hvv]⟩⟩
  map_add' a b := by
    ext
    simp only [Submodule.coe_add, map_add, add_smul]
    abel
  map_smul' c a := by
    ext
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_eq_mul, smul_sub, smul_smul]

@[simp]
theorem doubleExtProj_coe (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) (a : A) :
    (doubleExtProj γ hsymm huu huv hvv a : A) = a - γ v a • u - γ u a • v := by rfl

@[simp]
theorem doubleExtProj_u (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    doubleExtProj γ hsymm huu huv hvv u = 0 := by
  ext
  simp [hsymm.eq v u, huv, huu]

@[simp]
theorem doubleExtProj_v (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    doubleExtProj γ hsymm huu huv hvv v = 0 := by
  ext
  simp [hvv, huv]

@[simp]
theorem doubleExtProj_mem (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) (x : doubleExtSubspace γ u v) :
    doubleExtProj γ hsymm huu huv hvv x.1 = x := by
  ext
  simp [(mem_doubleExtSubspace.mp x.2).1, (mem_doubleExtSubspace.mp x.2).2]

/-- Canonical linear equivalence `A ≃ₗ[F] F × doubleExtSubspace γ u v × F` induced by a
hyperbolic pair `(u, v)`. -/
def doubleExtLinearEquiv (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    A ≃ₗ[F] F × doubleExtSubspace γ u v × F where
  toFun a := (γ v a, doubleExtProj γ hsymm huu huv hvv a, γ u a)
  invFun p := p.1 • u + p.2.1.1 + p.2.2 • v
  map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  map_smul' _ _ := Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  left_inv a := by simp only [doubleExtProj_coe]; abel
  right_inv p := by
    have hxu : γ u p.2.1.1 = 0 := (mem_doubleExtSubspace.mp p.2.1.2).1
    have hxv : γ v p.2.1.1 = 0 := (mem_doubleExtSubspace.mp p.2.1.2).2
    have hvu : γ v u = 1 := by rw [hsymm.eq v u, huv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hvu, hxv, hvv]
    · simp [doubleExtProj_u, doubleExtProj_v, doubleExtProj_mem]
    · simp [huu, hxu, huv]

@[simp]
theorem doubleExtLinearEquiv_apply (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm)
    {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) (a : A) :
    doubleExtLinearEquiv γ hsymm huu huv hvv a =
      (γ v a, doubleExtProj γ hsymm huu huv hvv a, γ u a) := by rfl

@[simp]
theorem doubleExtLinearEquiv_symm_apply (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm)
    {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0)
    (p : F × doubleExtSubspace γ u v × F) :
    (doubleExtLinearEquiv γ hsymm huu huv hvv).symm p = p.1 • u + p.2.1.1 + p.2.2 • v := by rfl

/-- Dimension relation `finrank (doubleExtSubspace γ u v) + 2 = finrank A` for a hyperbolic
pair `(u, v)`. -/
theorem finrank_doubleExt_subspace [Module.Finite F A]
    (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm) {u v : A}
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    Module.finrank F (doubleExtSubspace γ u v) + 2 = Module.finrank F A := by
  have h := (doubleExtLinearEquiv γ hsymm huu huv hvv).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
  omega

private theorem isotropic_gamma_u_mul {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ) (huu : γ u u = 0)
    (a b : A) :
    γ u (mul a b) = γ u a * γ u b := by
  rw [isGenHessianPreLie_iff] at hA
  rcases hA with ⟨_, hann, hsymm, _, hcoc⟩
  rw [isGenHessianCocycle_iff] at hcoc
  have h := hcoc u a b
  have hua : mul u a = 0 := (mem_annihilator.mp hann a).1
  have hau : mul a u = 0 := (mem_annihilator.mp hann a).2
  have hub : mul u b = 0 := (mem_annihilator.mp hann b).1
  simp only [hua, hau, hub, huu, map_zero, LinearMap.zero_apply, zero_mul] at h
  rw [hsymm.eq a u] at h
  linear_combination -h

/-- The induced product on `doubleExtSubspace γ u v` from a hyperbolic pair `(u, v)`. -/
def doubleExtStar (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) (hsymm : γ.IsSymm)
    {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    doubleExtSubspace γ u v →ₗ[F] doubleExtSubspace γ u v →ₗ[F] doubleExtSubspace γ u v :=
  LinearMap.mk₂ F (fun x y => doubleExtProj γ hsymm huu huv hvv (mul x.1 y.1))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem doubleExtStar_apply (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A)
    (hsymm : γ.IsSymm) {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0)
    (x y : doubleExtSubspace γ u v) :
    doubleExtStar mul γ hsymm huu huv hvv x y =
      doubleExtProj γ hsymm huu huv hvv (mul x.1 y.1) := by rfl

/-- The restriction of `γ` to `doubleExtSubspace γ u v`. -/
def doubleExtSubForm (γ : LinearMap.BilinForm F A) (u v : A) :
    LinearMap.BilinForm F (doubleExtSubspace γ u v) :=
  LinearMap.mk₂ F (fun x y => γ x.1 y.1)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem doubleExtSubForm_apply (γ : LinearMap.BilinForm F A) (u v : A)
    (x y : doubleExtSubspace γ u v) :
    doubleExtSubForm γ u v x y = γ x.1 y.1 := by rfl

private def doubleExtBeta (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) (u v : A) :
    LinearMap.BilinForm F (doubleExtSubspace γ u v) :=
  LinearMap.mk₂ F (fun x y => γ v (mul x.1 y.1))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

private def doubleExtEndL (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A)
    (hsymm : γ.IsSymm) {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    Module.End F (doubleExtSubspace γ u v) where
  toFun x := doubleExtProj γ hsymm huu huv hvv (mul v x.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def doubleExtEndR (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A)
    (hsymm : γ.IsSymm) {u v : A} (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    Module.End F (doubleExtSubspace γ u v) where
  toFun x := doubleExtProj γ hsymm huu huv hvv (mul x.1 v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def doubleExtDualL (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) (u v : A) :
    Module.Dual F (doubleExtSubspace γ u v) where
  toFun x := γ v (mul v x.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def doubleExtDualR (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) (u v : A) :
    Module.Dual F (doubleExtSubspace γ u v) where
  toFun x := γ v (mul x.1 v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem doubleExt_raw_transport {mul : A →ₗ[F] A →ₗ[F] A} {u v : A}
    {γ : LinearMap.BilinForm F A} (hA : IsGenHessianPreLie mul u γ)
    (huu : γ u u = 0) (huv : γ u v = 1) (hvv : γ v v = 0) :
    let hsymm := (isGenHessianPreLie_iff.mp hA).2.2.1
    let e := doubleExtLinearEquiv γ hsymm huu huv hvv
    let mul' := doubleExtMulRaw
      (doubleExtStar mul γ hsymm huu huv hvv)
      (doubleExtBeta mul γ u v)
      (doubleExtEndL mul γ hsymm huu huv hvv)
      (doubleExtEndR mul γ hsymm huu huv hvv)
      (doubleExtDualL mul γ u v)
      (doubleExtDualR mul γ u v)
      (doubleExtProj γ hsymm huu huv hvv (mul v v))
      (γ v (mul v v))
    (∀ a b, e (mul a b) = mul' (e a) (e b)) ∧
      e u = doubleExtU ∧
      (∀ a b, doubleExtForm (doubleExtSubForm γ u v) (e a) (e b) = γ a b) := by
  intro hsymm e mul'
  have hann := (isGenHessianPreLie_iff.mp hA).2.1
  have huL : ∀ z, mul u z = 0 := fun z => (mem_annihilator.mp hann z).1
  have huR : ∀ z, mul z u = 0 := fun z => (mem_annihilator.mp hann z).2
  have hvu : γ v u = 1 := by rw [hsymm.eq v u, huv]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    let p := e a
    let q := e b
    have ha : a = p.1 • u + p.2.1.1 + p.2.2 • v := (e.symm_apply_apply a).symm
    have hb : b = q.1 • u + q.2.1.1 + q.2.2 • v := (e.symm_apply_apply b).symm
    have hmul : mul a b =
        mul p.2.1.1 q.2.1.1 + p.2.2 • mul v q.2.1.1 + q.2.2 • mul p.2.1.1 v +
          (p.2.2 * q.2.2) • mul v v := by
      conv_lhs => rw [ha, hb]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, huL, huR,
        smul_zero, zero_add, add_zero]
      module
    have hxu : γ u p.2.1.1 = 0 := (mem_doubleExtSubspace.mp p.2.1.2).1
    have hyu : γ u q.2.1.1 = 0 := (mem_doubleExtSubspace.mp q.2.1.2).1
    have h1 : γ u (mul p.2.1.1 q.2.1.1) = 0 := by
      rw [isotropic_gamma_u_mul hA huu, hxu, zero_mul]
    have h2 : γ u (mul v q.2.1.1) = 0 := by
      rw [isotropic_gamma_u_mul hA huu, hyu, mul_zero]
    have h3 : γ u (mul p.2.1.1 v) = 0 := by
      rw [isotropic_gamma_u_mul hA huu, hxu, zero_mul]
    have h4 : γ u (mul v v) = 1 := by
      rw [isotropic_gamma_u_mul hA huu, huv, mul_one]
    change (γ v (mul a b), doubleExtProj γ hsymm huu huv hvv (mul a b), γ u (mul a b)) = _
    rw [hmul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_add, map_smul, smul_eq_mul, mul', doubleExtMulRaw, doubleExtBeta,
        doubleExtDualL, doubleExtDualR, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rfl
    · simp only [map_add, map_smul, mul', doubleExtMulRaw, doubleExtStar, doubleExtEndL,
        doubleExtEndR, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rfl
    · simp only [map_add, map_smul, smul_eq_mul, h1, h2, h3, h4, mul_zero, add_zero, zero_add,
        mul_one]
      rfl
  · refine Prod.ext hvu (Prod.ext (doubleExtProj_u γ hsymm huu huv hvv) huu)
  · intro a b
    let p := e a
    let q := e b
    have ha : a = p.1 • u + p.2.1.1 + p.2.2 • v := (e.symm_apply_apply a).symm
    have hb : b = q.1 • u + q.2.1.1 + q.2.2 • v := (e.symm_apply_apply b).symm
    have hxu' : γ p.2.1.1 u = 0 := by
      rw [hsymm.eq p.2.1.1 u]; exact (mem_doubleExtSubspace.mp p.2.1.2).1
    have hxv' : γ p.2.1.1 v = 0 := by
      rw [hsymm.eq p.2.1.1 v]; exact (mem_doubleExtSubspace.mp p.2.1.2).2
    have hyu : γ u q.2.1.1 = 0 := (mem_doubleExtSubspace.mp q.2.1.2).1
    have hyv : γ v q.2.1.1 = 0 := (mem_doubleExtSubspace.mp q.2.1.2).2
    change γ p.2.1.1 q.2.1.1 + p.1 * q.2.2 + p.2.2 * q.1 = γ a b
    conv_rhs => rw [ha, hb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hvv, hyu, hyv, hxu', hxv', mul_zero, mul_one, zero_add, add_zero]
    ring

/-- Every `u`-generalized Hessian pre-Lie algebra with `u ≠ 0` and `γ u u = 0` over a field of
characteristic not `2` is isomorphic to an isotropic double extension of a Hessian pre-Lie
algebra on a codimension-2 subspace. -/
theorem exists_doubleExt_equiv {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} (h2 : (2 : F) ≠ 0) (hA : IsGenHessianPreLie mul u γ)
    (hu : u ≠ 0) (huu : γ u u = 0) :
    ∃ (A₀ : Submodule F A) (star : A₀ →ₗ[F] A₀ →ₗ[F] A₀) (γ₀ : LinearMap.BilinForm F A₀)
      (data : DoubleExtData star γ₀),
      IsHessianPreLie star γ₀ ∧
        (∀ [Module.Finite F A], Module.finrank F A₀ + 2 = Module.finrank F A) ∧
        Nonempty (GenHessianPreLieEquiv mul u γ
          (doubleExtMul star data) doubleExtU (doubleExtForm γ₀)) := by
  have hA' := hA
  rw [isGenHessianPreLie_iff] at hA
  rcases hA with ⟨hls, _, hsymm, hnondeg, hcoc⟩
  rcases exists_isotropic_dual hsymm hnondeg h2 hu huu with ⟨v, huv, hvv⟩
  let A₀ := doubleExtSubspace γ u v
  let e := doubleExtLinearEquiv γ hsymm huu huv hvv
  let star := doubleExtStar mul γ hsymm huu huv hvv
  let γ₀ := doubleExtSubForm γ u v
  let β := doubleExtBeta mul γ u v
  let D := doubleExtEndL mul γ hsymm huu huv hvv
  let E := doubleExtEndR mul γ hsymm huu huv hvv
  let del := doubleExtDualL mul γ u v
  let ρ := doubleExtDualR mul γ u v
  let b₀ := doubleExtProj γ hsymm huu huv hvv (mul v v)
  let μ := γ v (mul v v)
  let mul' := doubleExtMulRaw star β D E del ρ b₀ μ
  let γ' := doubleExtForm γ₀
  rcases doubleExt_raw_transport hA' huu huv hvv with ⟨hmul, hu_eq, hγ⟩
  change ∀ a b, e (mul a b) = mul' (e a) (e b) at hmul
  change e u = doubleExtU at hu_eq
  change ∀ a b, γ' (e a) (e b) = γ a b at hγ
  have hls' : ∀ p q r : F × A₀ × F,
      mul' (mul' p q) r - mul' p (mul' q r) = mul' (mul' q p) r - mul' q (mul' p r) := by
    rw [isLeftSymmetric_iff] at hls
    intro p q r
    have h := congrArg e (hls (e.symm p) (e.symm q) (e.symm r))
    simp only [map_sub, hmul, LinearEquiv.apply_symm_apply] at h
    exact h
  have hcoc' : ∀ p q r : F × A₀ × F,
      γ' (mul' p q) r - γ' p (mul' q r) - γ' (mul' q p) r + γ' q (mul' p r) -
        γ' p doubleExtU * γ' q r + γ' q doubleExtU * γ' p r = 0 := by
    rw [isGenHessianCocycle_iff] at hcoc
    intro p q r
    have h := hcoc (e.symm p) (e.symm q) (e.symm r)
    rw [← hγ, ← hγ, ← hγ, ← hγ, ← hγ, ← hγ, ← hγ, ← hγ] at h
    simp only [hmul, hu_eq, LinearEquiv.apply_symm_apply] at h
    exact h
  have hmul'_apply : ∀ p q : F × A₀ × F,
      mul' p q =
        (β p.2.1 q.2.1 + p.2.2 * del q.2.1 + q.2.2 * ρ p.2.1 + p.2.2 * q.2.2 * μ,
          star p.2.1 q.2.1 + p.2.2 • D q.2.1 + q.2.2 • E p.2.1 + (p.2.2 * q.2.2) • b₀,
          p.2.2 * q.2.2) := fun _ _ => rfl
  let data : DoubleExtData star γ₀ :=
    { β := β
      D := D
      E := E
      del := del
      ρ := ρ
      b₀ := b₀
      μ := μ
      G1 := fun x z => by
        have h := hcoc' (0, 0, 1) (0, x, 0) (0, z, 0)
        simpa [γ', hmul'_apply, doubleExtForm_apply, doubleExtU_def] using h
      G2 := fun x => by
        have h := hcoc' (0, 0, 1) (0, x, 0) (0, 0, 1)
        simp only [γ', hmul'_apply, doubleExtForm_apply, doubleExtU_def, map_zero, zero_smul,
          one_smul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at h
        linear_combination h
      G3 := fun x y => by
        have h := hcoc' (0, x, 0) (0, y, 0) (0, 0, 1)
        simp only [γ', hmul'_apply, doubleExtForm_apply, doubleExtU_def, map_zero, zero_smul,
          one_smul, zero_mul, mul_zero, mul_one, add_zero, zero_add] at h
        linear_combination h
      L1 := fun x y z => by
        have h := congrArg Prod.fst (hls' (0, x, 0) (0, y, 0) (0, z, 0))
        simp only [hmul'_apply, Prod.fst_sub, zero_smul, zero_mul, mul_zero, add_zero] at h
        linear_combination h
      L2 := fun x y => by
        have h := congrArg (fun t : F × A₀ × F => t.2.1) (hls' (0, x, 0) (0, y, 0) (0, 0, 1))
        simp only [hmul'_apply, Prod.snd_sub, Prod.fst_sub, map_zero, zero_smul, one_smul,
          zero_mul, mul_zero, add_zero, zero_add] at h
        have h' := sub_eq_zero.mpr h
        rw [← h']
        abel
      L3 := fun x y => by
        have h := congrArg Prod.fst (hls' (0, x, 0) (0, y, 0) (0, 0, 1))
        simp only [hmul'_apply, Prod.fst_sub, map_zero, zero_smul, one_smul, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add] at h
        linear_combination h
      L4 := fun x z => by
        have h := congrArg (fun t : F × A₀ × F => t.2.1) (hls' (0, 0, 1) (0, x, 0) (0, z, 0))
        simp only [hmul'_apply, Prod.snd_sub, Prod.fst_sub, map_zero, LinearMap.zero_apply,
          zero_smul, one_smul, zero_mul, mul_zero, add_zero, zero_add] at h
        have h' := sub_eq_zero.mpr h
        rw [← h']
        abel
      L5 := fun x z => by
        have h := congrArg Prod.fst (hls' (0, 0, 1) (0, x, 0) (0, z, 0))
        simp only [hmul'_apply, Prod.fst_sub, map_zero, LinearMap.zero_apply, zero_smul, one_smul,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at h
        linear_combination h
      L6 := fun x => by
        have h := congrArg (fun t : F × A₀ × F => t.2.1) (hls' (0, 0, 1) (0, x, 0) (0, 0, 1))
        simp only [hmul'_apply, Prod.snd_sub, Prod.fst_sub, map_zero, LinearMap.zero_apply,
          zero_smul, one_smul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at h
        have h' := sub_eq_zero.mpr h
        rw [← h']
        abel
      L7 := fun x => by
        have h := congrArg Prod.fst (hls' (0, 0, 1) (0, x, 0) (0, 0, 1))
        simp only [hmul'_apply, Prod.fst_sub, map_zero, LinearMap.zero_apply, zero_smul,
          one_smul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at h
        linear_combination h }
  have hsymm₀ : γ₀.IsSymm := ⟨fun x y => hsymm.eq x.1 y.1⟩
  have hHess : IsHessianPreLie star γ₀ := by
    rw [isHessianPreLie_iff]
    refine ⟨?_, hsymm₀, ?_, ?_⟩
    · rw [isLeftSymmetric_iff]
      intro x y z
      have h := congrArg (fun t : F × A₀ × F => t.2.1) (hls' (0, x, 0) (0, y, 0) (0, z, 0))
      simpa [hmul'_apply] using h
    · refine nondegenerate_of_isSymm hsymm₀ fun x hx => ?_
      ext
      apply hnondeg.1
      intro a
      have ha : a = (e a).1 • u + (e a).2.1.1 + (e a).2.2 • v := (e.symm_apply_apply a).symm
      rw [ha, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hxu : γ x.1 u = 0 := by rw [hsymm.eq x.1 u]; exact (mem_doubleExtSubspace.mp x.2).1
      have hxv : γ x.1 v = 0 := by rw [hsymm.eq x.1 v]; exact (mem_doubleExtSubspace.mp x.2).2
      have hxy : γ x.1 (e a).2.1.1 = 0 := hx (e a).2.1
      rw [hxu, hxv, hxy]
      ring
    · intro x y z
      have h := hcoc' (0, x, 0) (0, y, 0) (0, z, 0)
      simpa [γ', hmul'_apply, doubleExtForm_apply, doubleExtU_def] using h
  refine ⟨A₀, star, γ₀, data, hHess, fun [Module.Finite F A] =>
    finrank_doubleExt_subspace γ hsymm huu huv hvv, ⟨?_⟩⟩
  exact
    { toLinearEquiv := e
      map_mul' := hmul
      map_u' := hu_eq
      map_gamma' := hγ }

end IsotropicCharacterization

end Papers.arxiv_2606_04041

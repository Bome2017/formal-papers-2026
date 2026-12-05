module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2601_17105.QuaternionicTime

import Mathlib.Tactic.Ring

/-!
# Reductions of Quaternionic Time to Complex and Real Times

This module formalizes Sections 3.3.2–3.3.3 of Jean-Pierre Magnot, *"A Lorentzian
SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`),
under standard Lean axioms:

1. **Complex-time subalgebras and projection (`Section 3.3.2`)**:
   - The complex subalgebra `complexLineSubalgebra u hu` (`ℂ_u = Span_ℝ(1, u) ⊂ ℍ[ℝ]`) associated
     to an imaginary unit `u` with `u ^ 2 = -1`, its `ℝ`-algebra isomorphism
     `complexLineEquivComplex : ℂ ≃ₐ[ℝ] complexLineSubalgebra u hu`, and the orthogonal
     projection `quatComplexLineProj u : ℍ[ℂ] →ₗ[ℂ] ℂ`.
   - The complex-time reduction map `toComplexTimeLinear u : QuatTimeAlg →ₗ[ℂ] MvPolynomial ℕ ℂ`
     sending `timeGen n ↦ MvPolynomial.X n` and intertwining `timeDeriv n` with
     `MvPolynomial.pderiv n`.
2. **Real-time embeddings and projections (`Section 3.3.3`)**:
   - Canonical `ℝ`-algebra embedding `ofRealTimeAlgHom : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℂ`,
     coefficientwise real slice `reRealTimeLinear : MvPolynomial ℕ ℂ →ₗ[ℝ] MvPolynomial ℕ ℝ`,
     and full real-time reduction `toRealTimeLinear u : QuatTimeAlg →ₗ[ℝ] MvPolynomial ℕ ℝ`
     intertwining `timeDeriv n` with `MvPolynomial.pderiv n`.

## Main declarations

* `complexLineSubalgebra`, `complexLineEquivComplex`, `quatComplexLineProj`,
  `toComplexTimeLinear`, `toComplexTimeLinear_timeDeriv`
* `ofRealTimeAlgHom`, `reRealTimeLinear`, `toRealTimeLinear`, `toRealTimeLinear_timeDeriv`

## Source correspondence

* `main_1_.tex`:
  - Section 3.3.2 (lines 461–472): `complexLineSubalgebra`, `complexLineEquivComplex`,
    `quatComplexLineProj`, `toComplexTimeLinear`, `toComplexTimeLinear_timeDeriv`.
  - Section 3.3.3 (lines 473–485): `ofRealTimeAlgHom`, `reRealTimeLinear`, `toRealTimeLinear`,
    `toRealTimeLinear_timeDeriv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion TensorProduct RealInnerProductSpace

namespace Papers.arxiv_2601_17105

/-! ### Reductions to Complex Times (`Section 3.3.2`) and Real Times (`Section 3.3.3`) -/

section ComplexAndRealReductions

/-- The complex line `ℂ_u := Span_ℝ(1, u) ⊂ ℍ[ℝ]` associated to a unit imaginary real quaternion
`u : ℍ[ℝ]` with `u ^ 2 = -1` (`Section 3.3.2`). -/
def complexLineSubalgebra (u : ℍ[ℝ]) (hu : u ^ 2 = -1) : Subalgebra ℝ ℍ[ℝ] where
  carrier := {q | ∃ a b : ℝ, q = a • (1 : ℍ[ℝ]) + b • u}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    have hu2 : u * u = -1 := by simpa [sq] using hu
    calc
      (a₁ • (1 : ℍ[ℝ]) + b₁ • u) * (a₂ • (1 : ℍ[ℝ]) + b₂ • u)
          = (a₁ * a₂) • (1 : ℍ[ℝ]) + (a₁ * b₂) • u + (b₁ * a₂) • u + (b₁ * b₂) • (u * u) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one,
              one_mul, smul_smul, mul_comm a₂ a₁, mul_comm b₂ a₁, mul_comm a₂ b₁, mul_comm b₂ b₁]
            abel
      _ = (a₁ * a₂ - b₁ * b₂) • (1 : ℍ[ℝ]) + (a₁ * b₂ + b₁ * a₂) • u := by
            rw [hu2, smul_neg, sub_smul, add_smul]
            abel
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_smul]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' r := ⟨r, 0, by ext <;> simp⟩

private theorem quaternion_sq_eq_neg_one_props {u : ℍ[ℝ]} (hu : u ^ 2 = -1) :
    u.re = 0 ∧ u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 := by
  have hsq : u * u = -1 := by simpa [sq] using hu
  have h0 := congrArg QuaternionAlgebra.re hsq
  have h1 := congrArg QuaternionAlgebra.imI hsq
  have h2 := congrArg QuaternionAlgebra.imJ hsq
  have h3 := congrArg QuaternionAlgebra.imK hsq
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_neg,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_neg, QuaternionAlgebra.imK_one,
    neg_zero] at h0 h1 h2 h3
  have hre : u.re = 0 := by
    by_cases hre0 : u.re = 0
    · exact hre0
    · exfalso
      have hi0 : u.re * u.imI = 0 := by linarith
      have hj0 : u.re * u.imJ = 0 := by linarith
      have hk0 : u.re * u.imK = 0 := by linarith
      have hi : u.imI = 0 := (mul_eq_zero.mp hi0).resolve_left hre0
      have hj : u.imJ = 0 := (mul_eq_zero.mp hj0).resolve_left hre0
      have hk : u.imK = 0 := (mul_eq_zero.mp hk0).resolve_left hre0
      rw [hi, hj, hk] at h0
      nlinarith
  refine ⟨hre, ?_⟩
  rw [hre] at h0
  linarith

private theorem complexLine_linearIndependent (u : ℍ[ℝ]) (hu : u ^ 2 = -1)
    {a b : ℝ} (h : a • (1 : ℍ[ℝ]) + b • u = 0) : a = 0 ∧ b = 0 := by
  have hu_re := (quaternion_sq_eq_neg_one_props hu).1
  have hre : a = 0 := by
    have h0 := congrArg QuaternionAlgebra.re h
    simpa [hu_re] using h0
  subst hre
  simp only [zero_smul, zero_add] at h
  have hb : b = 0 := by
    by_contra hb0
    have hu0 : u = 0 := (smul_eq_zero.mp h).resolve_left hb0
    rw [hu0] at hu
    simp at hu
  exact ⟨rfl, hb⟩

/-- Explicit `ℝ`-algebra isomorphism `ℂ ≃ₐ[ℝ] complexLineSubalgebra u hu` sending
`z ↦ z.re + z.im u` (`Complex.I ↦ u`, `Section 3.3.2`). -/
noncomputable def complexLineEquivComplex (u : ℍ[ℝ]) (hu : u ^ 2 = -1) :
    ℂ ≃ₐ[ℝ] complexLineSubalgebra u hu where
  toFun z := ⟨z.re • (1 : ℍ[ℝ]) + z.im • u, ⟨z.re, z.im, rfl⟩⟩
  invFun q := ⟨q.2.choose, q.2.choose_spec.choose⟩
  left_inv z := by
    let h : ∃ a b : ℝ, z.re • (1 : ℍ[ℝ]) + z.im • u = a • (1 : ℍ[ℝ]) + b • u := ⟨z.re, z.im, rfl⟩
    have hspec : z.re • (1 : ℍ[ℝ]) + z.im • u = h.choose • (1 : ℍ[ℝ]) + h.choose_spec.choose • u :=
      h.choose_spec.choose_spec
    have hdiff : (h.choose - z.re) • (1 : ℍ[ℝ]) + (h.choose_spec.choose - z.im) • u = 0 := by
      simp only [sub_smul]
      have hsub : (h.choose • (1 : ℍ[ℝ]) + h.choose_spec.choose • u) -
          (z.re • (1 : ℍ[ℝ]) + z.im • u) = 0 := sub_eq_zero.mpr hspec.symm
      calc
        h.choose • (1 : ℍ[ℝ]) - z.re • (1 : ℍ[ℝ]) + (h.choose_spec.choose • u - z.im • u)
            = (h.choose • (1 : ℍ[ℝ]) + h.choose_spec.choose • u) -
                (z.re • (1 : ℍ[ℝ]) + z.im • u) := by abel
        _ = 0 := hsub
    rcases complexLine_linearIndependent u hu hdiff with ⟨ha, hb⟩
    exact Complex.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  right_inv q := by
    ext1
    exact q.2.choose_spec.choose_spec.symm
  map_mul' z w := by
    ext1
    have hu2 : u * u = -1 := by simpa [sq] using hu
    change ((z * w).re • (1 : ℍ[ℝ]) + (z * w).im • u) =
      (z.re • (1 : ℍ[ℝ]) + z.im • u) * (w.re • (1 : ℍ[ℝ]) + w.im • u)
    simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, mul_one, one_mul, smul_smul, hu2, smul_neg, sub_smul, add_smul,
      mul_comm w.re z.re, mul_comm w.im z.re, mul_comm w.re z.im, mul_comm w.im z.im]
    abel
  map_add' z w := by
    ext1
    change ((z + w).re • (1 : ℍ[ℝ]) + (z + w).im • u) =
      (z.re • (1 : ℍ[ℝ]) + z.im • u) + (w.re • (1 : ℍ[ℝ]) + w.im • u)
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  commutes' r := by
    ext <;> simp

/-- `complexLineEquivComplex u hu` sends `Complex.I` to `u`. -/
@[simp]
theorem coe_complexLineEquivComplex_I (u : ℍ[ℝ]) (hu : u ^ 2 = -1) :
    ((complexLineEquivComplex u hu Complex.I : complexLineSubalgebra u hu) : ℍ[ℝ]) = u := by
  simp [complexLineEquivComplex]

/-- `ℂ`-linear orthogonal projection `ℍ[ℂ] →ₗ[ℂ] ℂ` onto the complex line `ℂ_u` spanned by `1` and
an imaginary direction `u : ℍ[ℝ]`, annihilating imaginary directions orthogonal to `u`. -/
noncomputable def quatComplexLineProj (u : ℍ[ℝ]) : ℍ[ℂ] →ₗ[ℂ] ℂ where
  toFun q := q.re + (q.imI * (u.imI : ℂ) + q.imJ * (u.imJ : ℂ) + q.imK * (u.imK : ℂ)) * Complex.I
  map_add' p q := by
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add]
    ring
  map_smul' z q := by
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- `quatComplexLineProj u` fixes scalar multiples `(z : ℍ[ℂ])`. -/
@[simp]
theorem quatComplexLineProj_coe (u : ℍ[ℝ]) (z : ℂ) :
    quatComplexLineProj u (z : ℍ[ℂ]) = z := by
  simp [quatComplexLineProj]

/-- When `u : ℍ[ℝ]` satisfies `u ^ 2 = -1`, `quatComplexLineProj u` maps `Quaternion.toComplex u`
to `Complex.I`. -/
theorem quatComplexLineProj_toComplex_self {u : ℍ[ℝ]} (hu : u ^ 2 = -1) :
    quatComplexLineProj u (Quaternion.toComplex u) = Complex.I := by
  rcases quaternion_sq_eq_neg_one_props hu with ⟨hre, hnorm⟩
  have hnormC : (u.imI : ℂ) * (u.imI : ℂ) + (u.imJ : ℂ) * (u.imJ : ℂ) +
      (u.imK : ℂ) * (u.imK : ℂ) = 1 := by
    exact_mod_cast hnorm
  simp [quatComplexLineProj, hre, hnormC]

/-- `quatComplexLineProj u` annihilates every pure imaginary quaternion `v : ℍ[ℝ]` orthogonal to
`u` (`⟪u, v⟫ = 0`). -/
theorem quatComplexLineProj_toComplex_of_orthogonal {u v : ℍ[ℝ]} (hv : v.re = 0)
    (horth : ⟪u, v⟫ = 0) :
    quatComplexLineProj u (Quaternion.toComplex v) = 0 := by
  rw [Quaternion.inner_eq_re_mul_add, hv, mul_zero, zero_add] at horth
  have horthC : (v.imI : ℂ) * (u.imI : ℂ) + (v.imJ : ℂ) * (u.imJ : ℂ) +
      (v.imK : ℂ) * (u.imK : ℂ) = 0 := by
    have horth' : v.imI * u.imI + v.imJ * u.imJ + v.imK * u.imK = 0 := by linarith
    exact_mod_cast horth'
  simp [quatComplexLineProj, hv, horthC]

@[ext]
private structure SymDualExt (A : Type*) where
  val : A
  der : A

private instance {A : Type*} [Ring A] : Ring (SymDualExt A) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.val + y.val, x.der + y.der⟩
  neg x := ⟨-x.val, -x.der⟩
  sub x y := ⟨x.val - y.val, x.der - y.der⟩
  mul x y := ⟨x.val * y.val, x.val * y.der + x.der * y.val⟩
  nsmul n x := ⟨n • x.val, n • x.der⟩
  zsmul z x := ⟨z • x.val, z • x.der⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  left_distrib x y z := by
    ext
    · exact left_distrib _ _ _
    · change x.val * (y.der + z.der) + x.der * (y.val + z.val) =
        (x.val * y.der + x.der * y.val) + (x.val * z.der + x.der * z.val)
      simp only [mul_add]
      abel
  right_distrib x y z := by
    ext
    · exact right_distrib _ _ _
    · change (x.val + y.val) * z.der + (x.der + y.der) * z.val =
        (x.val * z.der + x.der * z.val) + (y.val * z.der + y.der * z.val)
      simp only [add_mul]
      abel
  zero_mul x := by
    ext
    · change (0 : A) * x.val = 0; simp
    · change (0 : A) * x.der + 0 * x.val = 0; simp
  mul_zero x := by
    ext
    · change x.val * (0 : A) = 0; simp
    · change x.val * (0 : A) + x.der * 0 = 0; simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change (x.val * y.val) * z.der + (x.val * y.der + x.der * y.val) * z.val =
        x.val * (y.val * z.der + y.der * z.val) + x.der * (y.val * z.val)
      simp only [mul_assoc, mul_add, add_mul]
      abel
  one_mul x := by
    ext
    · change (1 : A) * x.val = x.val; simp
    · change (1 : A) * x.der + 0 * x.val = x.der; simp
  mul_one x := by
    ext
    · change x.val * (1 : A) = x.val; simp
    · change x.val * (0 : A) + x.der * 1 = x.der; simp
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  natCast_zero := by
    ext
    · change ((0 : ℕ) : A) = 0; simp
    · rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : A) = (n : A) + 1; simp
    · change (0 : A) = 0 + 0; simp
  intCast_ofNat n := by
    ext
    · change ((n : ℤ) : A) = (n : A); simp
    · rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : A) = -((n + 1 : ℕ) : A); simp
    · change (0 : A) = -0; simp
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _

private instance {A : Type*} [Ring A] [Algebra ℂ A] : Algebra ℂ (SymDualExt A) where
  algebraMap :=
    { toFun := fun z ↦ ⟨algebraMap ℂ A z, 0⟩
      map_one' := by
        ext
        · change algebraMap ℂ A 1 = 1; simp
        · rfl
      map_mul' := fun z w ↦ by
        ext
        · change algebraMap ℂ A (z * w) = algebraMap ℂ A z * algebraMap ℂ A w; simp
        · change (0 : A) = algebraMap ℂ A z * 0 + 0 * algebraMap ℂ A w; simp
      map_zero' := by
        ext
        · change algebraMap ℂ A 0 = 0; simp
        · rfl
      map_add' := fun z w ↦ by
        ext
        · change algebraMap ℂ A (z + w) = algebraMap ℂ A z + algebraMap ℂ A w; simp
        · change (0 : A) = 0 + 0; simp }
  smul z x := ⟨z • x.val, z • x.der⟩
  commutes' z x := by
    ext
    · exact Algebra.commutes z x.val
    · change algebraMap ℂ A z * x.der + 0 * x.val = x.val * 0 + x.der * algebraMap ℂ A z
      simp [Algebra.commutes]
  smul_def' z x := by
    ext
    · exact Algebra.smul_def z x.val
    · change z • x.der = algebraMap ℂ A z * x.der + 0 * x.val
      simp [Algebra.smul_def]

@[simp] private theorem SymDualExt.one_val {A : Type*} [Ring A] : (1 : SymDualExt A).val = 1 := rfl
@[simp] private theorem SymDualExt.one_der {A : Type*} [Ring A] : (1 : SymDualExt A).der = 0 := rfl
@[simp] private theorem SymDualExt.zero_val {A : Type*} [Ring A] : (0 : SymDualExt A).val = 0 := rfl
@[simp] private theorem SymDualExt.zero_der {A : Type*} [Ring A] : (0 : SymDualExt A).der = 0 := rfl
@[simp] private theorem SymDualExt.add_val {A : Type*} [Ring A] (x y : SymDualExt A) :
    (x + y).val = x.val + y.val := rfl
@[simp] private theorem SymDualExt.add_der {A : Type*} [Ring A] (x y : SymDualExt A) :
    (x + y).der = x.der + y.der := rfl
@[simp] private theorem SymDualExt.mul_val {A : Type*} [Ring A] (x y : SymDualExt A) :
    (x * y).val = x.val * y.val := rfl
@[simp] private theorem SymDualExt.mul_der {A : Type*} [Ring A] (x y : SymDualExt A) :
    (x * y).der = x.val * y.der + x.der * y.val := rfl
@[simp] private theorem SymDualExt.algebraMap_val {A : Type*} [Ring A] [Algebra ℂ A] (z : ℂ) :
    (algebraMap ℂ (SymDualExt A) z).val = algebraMap ℂ A z := rfl
@[simp] private theorem SymDualExt.algebraMap_der {A : Type*} [Ring A] [Algebra ℂ A] (z : ℂ) :
    (algebraMap ℂ (SymDualExt A) z).der = 0 := rfl
@[simp] private theorem SymDualExt.smul_der {A : Type*} [Ring A] [Algebra ℂ A] (z : ℂ)
    (x : SymDualExt A) : (z • x).der = z • x.der := rfl

/-- Fock-space representation of `QuatTimeAlg` on `ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ` used to define
the complex-time reduction map (`Section 3.3.2`). -/
noncomputable def quatTimeFockRep :
    QuatTimeAlg →ₐ[ℂ] Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ) :=
  QuatTimeAlg.lift
    { toFun := fun q ↦ LinearMap.rTensor (MvPolynomial ℕ ℂ) (Algebra.lmul ℂ ℍ[ℂ] q)
      map_one' := by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q p; simp
        · intro x y hx hy; rw [map_add, map_add, hx, hy]
      map_mul' := fun q₁ q₂ ↦ by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q p; simp [mul_assoc]
        · intro x y hx hy; rw [map_add, map_add, hx, hy]
      map_zero' := by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q p; simp
        · intro x y hx hy; rw [map_add, map_add, hx, hy]
      map_add' := fun q₁ q₂ ↦ by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q p; simp
        · intro x y hx hy; rw [map_add _ x y, map_add _ x y, hx, hy]
      commutes' := fun z ↦ by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q p
          simp [Algebra.smul_def]
        · intro x y hx hy; rw [map_add, map_add, hx, hy] }
    (fun n ↦ LinearMap.lTensor ℍ[ℂ]
      (Algebra.lmul ℂ (MvPolynomial ℕ ℂ) (MvPolynomial.X n)))

private theorem quatTimeFockRep_timeDeriv (n : ℕ) (w : QuatTimeAlg) :
    quatTimeFockRep ((timeDeriv n : Module.End ℂ QuatTimeAlg) w) =
      LinearMap.lTensor ℍ[ℂ] (MvPolynomial.pderiv n).toLinearMap ∘ₗ quatTimeFockRep w -
        quatTimeFockRep w ∘ₗ LinearMap.lTensor ℍ[ℂ] (MvPolynomial.pderiv n).toLinearMap := by
  let P : Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ) :=
    LinearMap.lTensor ℍ[ℂ] (MvPolynomial.pderiv n).toLinearMap
  let adHom : Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ) →ₐ[ℂ]
      SymDualExt (Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ)) :=
    { toFun := fun T ↦ ⟨T, P ∘ₗ T - T ∘ₗ P⟩
      map_one' := by
        refine SymDualExt.ext rfl ?_
        refine LinearMap.ext fun x ↦ ?_
        simp
      map_mul' := fun S T ↦ by
        refine SymDualExt.ext rfl ?_
        refine LinearMap.ext fun x ↦ ?_
        simp only [SymDualExt.mul_der, mul_apply_eq_comp, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
        rw [LinearMap.map_sub]
        abel
      map_zero' := by
        refine SymDualExt.ext rfl ?_
        refine LinearMap.ext fun x ↦ ?_
        simp
      map_add' := fun S T ↦ by
        refine SymDualExt.ext rfl ?_
        refine LinearMap.ext fun x ↦ ?_
        simp only [SymDualExt.add_der, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply]
        rw [LinearMap.map_add]
        abel
      commutes' := fun z ↦ by
        refine SymDualExt.ext rfl ?_
        refine LinearMap.ext fun x ↦ ?_
        simp [Algebra.algebraMap_eq_smul_one] }
  let rhsHom : QuatTimeAlg →ₐ[ℂ]
      SymDualExt (Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ)) :=
    QuatTimeAlg.lift
      { toFun := fun q ↦ ⟨quatTimeFockRep (quatEmbed q), 0⟩
        map_one' := by refine SymDualExt.ext ?_ rfl; simp
        map_mul' := fun q₁ q₂ ↦ by refine SymDualExt.ext ?_ ?_ <;> simp
        map_zero' := by refine SymDualExt.ext ?_ rfl; simp
        map_add' := fun q₁ q₂ ↦ by refine SymDualExt.ext ?_ ?_ <;> simp
        commutes' := fun z ↦ by
          refine SymDualExt.ext ?_ rfl
          refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
          · intro q p
            simp [quatTimeFockRep, Algebra.smul_def]
          · intro x y hx hy
            rw [map_add, map_add, hx, hy] }
      (fun m ↦ ⟨quatTimeFockRep (timeGen m), quatTimeFockRep (if n = m then 1 else 0)⟩)
  let derivHom : QuatTimeAlg →ₐ[ℂ]
      SymDualExt (Module.End ℂ (ℍ[ℂ] ⊗[ℂ] MvPolynomial ℕ ℂ)) :=
    { toFun := fun x ↦
        ⟨quatTimeFockRep x, quatTimeFockRep ((timeDeriv n : Module.End ℂ QuatTimeAlg) x)⟩
      map_one' := by
        refine SymDualExt.ext (by simp) ?_
        rw [TauCeti.derivationLieAlgebra.apply_one_eq_zero, map_zero]
        rfl
      map_mul' := fun x y ↦ by
        refine SymDualExt.ext (by simp [map_mul]) ?_
        rw [TauCeti.derivationLieAlgebra.leibniz, map_add, map_mul, map_mul,
          SymDualExt.mul_der, add_comm]
        dsimp only
        rw [map_mul]
      map_zero' := by
        refine SymDualExt.ext (by simp) (by simp)
      map_add' := fun x y ↦ by
        refine SymDualExt.ext (by simp [map_add]) (by simp [map_add])
      commutes' := fun z ↦ by
        refine SymDualExt.ext (by simp) ?_
        rw [TauCeti.derivationLieAlgebra.map_algebraMap, map_zero]
        rfl }
  have h1 : adHom.comp quatTimeFockRep = rhsHom := by
    apply QuatTimeAlg.algHom_ext
    · intro q
      have hcomm : P ∘ₗ quatTimeFockRep (quatEmbed q) - quatTimeFockRep (quatEmbed q) ∘ₗ P = 0 := by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q' p; simp [P, quatTimeFockRep]
        · intro x y hx hy; rw [map_add, map_add, hx, hy]
      simp only [AlgHom.comp_apply, rhsHom, QuatTimeAlg.lift_quatEmbed]
      exact SymDualExt.ext rfl hcomm
    · intro m
      have hcomm : P ∘ₗ quatTimeFockRep (timeGen m) - quatTimeFockRep (timeGen m) ∘ₗ P =
          quatTimeFockRep (if n = m then 1 else 0) := by
        refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
        · intro q' p
          have hlmul : ∀ r : MvPolynomial ℕ ℂ,
              (Algebra.lmul ℂ (MvPolynomial ℕ ℂ) (MvPolynomial.X m)) r =
                MvPolynomial.X m * r := fun _ ↦ rfl
          have hp : MvPolynomial.pderiv n (MvPolynomial.X m * p) =
              (if m = n then 1 else 0) * p + MvPolynomial.X m * MvPolynomial.pderiv n p := by
            rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
              add_comm, smul_eq_mul, mul_comm p]
          simp only [P, quatTimeFockRep, QuatTimeAlg.lift_timeGen, LinearMap.sub_apply,
            LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
            Derivation.coeFn_coe, hlmul]
          rw [hp, TensorProduct.tmul_add, add_sub_cancel_right]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm, Ne.symm hnm]
        · intro x y hx hy; rw [map_add, map_add, hx, hy]
      simp only [AlgHom.comp_apply, rhsHom, QuatTimeAlg.lift_timeGen]
      exact SymDualExt.ext rfl hcomm
  have h2 : derivHom = rhsHom := by
    apply QuatTimeAlg.algHom_ext
    · intro q
      simp only [derivHom, rhsHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, QuatTimeAlg.lift_quatEmbed]
      refine SymDualExt.ext rfl ?_
      simp
    · intro m
      simp only [derivHom, rhsHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, QuatTimeAlg.lift_timeGen]
      refine SymDualExt.ext rfl ?_
      simp
  exact congrArg SymDualExt.der (AlgHom.congr_fun (h2.trans h1.symm) w)

/-- Complex-time reduction map `QuatTimeAlg →ₗ[ℂ] MvPolynomial ℕ ℂ` (`Section 3.3.2`) projecting
biquaternion coefficients onto the complex line `ℂ_u` (`u ↦ I`) and sending the formal time
generators `t_n` to commuting polynomial variables `X n`. -/
noncomputable def toComplexTimeLinear (u : ℍ[ℝ]) : QuatTimeAlg →ₗ[ℂ] MvPolynomial ℕ ℂ where
  toFun w :=
    (TensorProduct.lid ℂ (MvPolynomial ℕ ℂ))
      (LinearMap.rTensor (MvPolynomial ℕ ℂ) (quatComplexLineProj u)
        (quatTimeFockRep w ((1 : ℍ[ℂ]) ⊗ₜ[ℂ] (1 : MvPolynomial ℕ ℂ))))
  map_add' w₁ w₂ := by simp [map_add]
  map_smul' z w := by simp [map_smul]

/-- `toComplexTimeLinear u` sends `quatEmbed q` to `MvPolynomial.C (quatComplexLineProj u q)`. -/
@[simp]
theorem toComplexTimeLinear_quatEmbed (u : ℍ[ℝ]) (q : ℍ[ℂ]) :
    toComplexTimeLinear u (quatEmbed q) = MvPolynomial.C (quatComplexLineProj u q) := by
  simp [toComplexTimeLinear, quatTimeFockRep, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- For `u : ℍ[ℝ]` with `u ^ 2 = -1`, `toComplexTimeLinear u` sends `quatEmbed (toComplex u)` to
`MvPolynomial.C Complex.I` (`Section 3.3.2`). -/
theorem toComplexTimeLinear_quatEmbed_self {u : ℍ[ℝ]} (hu : u ^ 2 = -1) :
    toComplexTimeLinear u (quatEmbed (Quaternion.toComplex u)) = MvPolynomial.C Complex.I := by
  rw [toComplexTimeLinear_quatEmbed, quatComplexLineProj_toComplex_self hu]

/-- `toComplexTimeLinear u` maps `timeGen n` to `MvPolynomial.X n` (`Section 3.3.2`). -/
@[simp]
theorem toComplexTimeLinear_timeGen (u : ℍ[ℝ]) (n : ℕ) :
    toComplexTimeLinear u (timeGen n) = MvPolynomial.X n := by
  simp [toComplexTimeLinear, quatTimeFockRep, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    quatComplexLineProj]

/-- `toComplexTimeLinear u` intertwines the quaternionic time derivation `timeDeriv n` with the
partial derivative `MvPolynomial.pderiv n` (`Section 3.3.2`). -/
theorem toComplexTimeLinear_timeDeriv (u : ℍ[ℝ]) (n : ℕ) (w : QuatTimeAlg) :
    toComplexTimeLinear u ((timeDeriv n : Module.End ℂ QuatTimeAlg) w) =
      MvPolynomial.pderiv n (toComplexTimeLinear u w) := by
  simp only [toComplexTimeLinear, LinearMap.coe_mk, AddHom.coe_mk, quatTimeFockRep_timeDeriv,
    LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
    Derivation.coeFn_coe, MvPolynomial.pderiv_one, TensorProduct.tmul_zero, map_zero, sub_zero]
  generalize quatTimeFockRep w ((1 : ℍ[ℂ]) ⊗ₜ[ℂ] (1 : MvPolynomial ℕ ℂ)) = z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul q p =>
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Canonical `ℝ`-algebra embedding `MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℂ` identifying real-time
polynomials inside complex-time polynomials (`Section 3.3.3`). -/
noncomputable def ofRealTimeAlgHom : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℂ :=
  MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)

/-- `ofRealTimeAlgHom` maps `MvPolynomial.X n` to `MvPolynomial.X n`. -/
@[simp]
theorem ofRealTimeAlgHom_X (n : ℕ) :
    ofRealTimeAlgHom (MvPolynomial.X n) = MvPolynomial.X n := by
  simp [ofRealTimeAlgHom]

/-- `ofRealTimeAlgHom` maps `MvPolynomial.C r` to `MvPolynomial.C (r : ℂ)`. -/
theorem ofRealTimeAlgHom_C (r : ℝ) :
    ofRealTimeAlgHom (MvPolynomial.C r) = MvPolynomial.C (r : ℂ) := by
  simp [ofRealTimeAlgHom]

/-- `ofRealTimeAlgHom` intertwines real and complex partial derivatives `MvPolynomial.pderiv n`
(`Section 3.3.3`). -/
theorem ofRealTimeAlgHom_pderiv (n : ℕ) (p : MvPolynomial ℕ ℝ) :
    ofRealTimeAlgHom (MvPolynomial.pderiv n p) = MvPolynomial.pderiv n (ofRealTimeAlgHom p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, ofRealTimeAlgHom_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, hp, map_add]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [Ne.symm hnm]

/-- Coefficientwise real-slice projection `MvPolynomial ℕ ℂ →ₗ[ℝ] MvPolynomial ℕ ℝ` taking the real
part of each complex polynomial coefficient (`Section 3.3.3`). -/
noncomputable def reRealTimeLinear : MvPolynomial ℕ ℂ →ₗ[ℝ] MvPolynomial ℕ ℝ where
  toFun p := { coeff := Finsupp.mapRange.linearMap Complex.reLm p.coeff }
  map_add' p q := by
    ext m
    simp
  map_smul' r p := by
    ext m
    simp

/-- Coefficient formula for `reRealTimeLinear`. -/
@[simp]
theorem reRealTimeLinear_coeff (p : MvPolynomial ℕ ℂ) (m : ℕ →₀ ℕ) :
    (reRealTimeLinear p).coeff m = (p.coeff m).re :=
  rfl

/-- `reRealTimeLinear` is a left inverse to `ofRealTimeAlgHom` (`Section 3.3.3`). -/
@[simp]
theorem reRealTimeLinear_ofRealTimeAlgHom (p : MvPolynomial ℕ ℝ) :
    reRealTimeLinear (ofRealTimeAlgHom p) = p := by
  ext m
  simp [ofRealTimeAlgHom, MvPolynomial.coeff_map]

/-- `reRealTimeLinear` intertwines `MvPolynomial.pderiv n` (`Section 3.3.3`). -/
theorem reRealTimeLinear_pderiv (n : ℕ) (p : MvPolynomial ℕ ℂ) :
    reRealTimeLinear (MvPolynomial.pderiv n p) = MvPolynomial.pderiv n (reRealTimeLinear p) := by
  ext m
  simp [MvPolynomial.coeff_pderiv]

/-- Full real-time reduction map `QuatTimeAlg →ₗ[ℝ] MvPolynomial ℕ ℝ` (`Section 3.3.3`), projecting
onto the real scalar slice and commuting with `timeDeriv n`. -/
noncomputable def toRealTimeLinear (u : ℍ[ℝ]) : QuatTimeAlg →ₗ[ℝ] MvPolynomial ℕ ℝ :=
  reRealTimeLinear.comp ((toComplexTimeLinear u).restrictScalars ℝ)

/-- `toRealTimeLinear u` maps `timeGen n` to `MvPolynomial.X n`. -/
@[simp]
theorem toRealTimeLinear_timeGen (u : ℍ[ℝ]) (n : ℕ) :
    toRealTimeLinear u (timeGen n) = MvPolynomial.X n := by
  ext m
  simp only [toRealTimeLinear, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, toComplexTimeLinear_timeGen, reRealTimeLinear_coeff, MvPolynomial.coeff_X]
  by_cases h : Finsupp.single n 1 = m <;> simp [h]

/-- `toRealTimeLinear u` intertwines `timeDeriv n` with `MvPolynomial.pderiv n`
(`Section 3.3.3`). -/
theorem toRealTimeLinear_timeDeriv (u : ℍ[ℝ]) (n : ℕ) (w : QuatTimeAlg) :
    toRealTimeLinear u ((timeDeriv n : Module.End ℂ QuatTimeAlg) w) =
      MvPolynomial.pderiv n (toRealTimeLinear u w) := by
  simp [toRealTimeLinear, toComplexTimeLinear_timeDeriv, reRealTimeLinear_pderiv]

end ComplexAndRealReductions

end Papers.arxiv_2601_17105

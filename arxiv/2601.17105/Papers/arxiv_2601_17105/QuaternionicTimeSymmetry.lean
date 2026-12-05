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

public import Papers.arxiv_2601_17105.QuaternionicTime

import Mathlib.Tactic.Ring

/-!
# Quaternionic Time Symmetries and Combined Symmetry Group `G`

This module formalizes Sections 3.3.1 and 4.2–4.3 of Jean-Pierre Magnot, *"A Lorentzian
SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`),
under standard Lean axioms:

1. **Quaternionic time symmetries (`Section 3.3.1`, `Section 4.2.2`)**:
   - Left (`t_n ↦ q t_n`), right (`t_n ↦ t_n q`), and adjoint (`t_n ↦ q t_n q⁻¹`) actions of
     `ℍ[ℂ]ˣ` on `QuatTimeAlg`, transformation laws of `timeDeriv n`, and unitary adjoint
     `★`-automorphisms `quatTimeUnitaryAdjointAction`.
2. **Combined unitary symmetry group `G` and intertwined subgroups (`Sections 4.2.3 & 4.3`,
   `\eqref{eq:G-sym}`)**:
   - `CombinedSymmetryGroup ASpin ACol := unitary ASpin × unitary ACol × unitary ℍ[ℂ]`, its
     action `combinedSymmetryAction` by `ℂ`-`★`-automorphisms on `FullCoeffAlg ASpin ACol`,
     twisted derivation covariance `TwistedDerivation.conj`, and intertwined subgroups
     `intertwinedSymmetrySubgroup`.

## Main declarations

* `quatTimeLeftAction`, `quatTimeRightAction`, `quatTimeAdjointAction`,
  `quatTimeUnitaryAdjointAction`, `quatTimeAdjointAction_comm_timeDeriv`
* `CombinedSymmetryGroup`, `combinedSymmetryAction`, `TwistedDerivation.conj`,
  `intertwinedSymmetrySubgroup`

## Source correspondence

* `main_1_.tex`:
  - Section 3.3.1 (lines 441–460): `quatTimeLeftAction`, `quatTimeRightAction`,
    `quatTimeAdjointAction`, `timeDeriv_quatTimeLeftAction_timeGen`,
    `timeDeriv_quatTimeRightAction_timeGen`, `quatTimeAdjointAction_comm_timeDeriv`.
  - Sections 4.2–4.3 (lines 638–724, `\eqref{eq:G-sym}`): `CombinedSymmetryGroup`,
    `combinedSymmetryAction`, `TwistedDerivation.conj`, `intertwinedSymmetrySubgroup`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_17105/ErrataCounterexamples.lean`
regarding Section 3.3.1 (`timeDeriv_quatTimeLeftAction_timeGen`,
`timeDeriv_quatTimeRightAction_timeGen`).
-/

@[expose] public section

open scoped Matrix Quaternion TensorProduct

namespace Papers.arxiv_2601_17105

/-! ### 1. Quaternionic Time Symmetries and Combined Symmetry `G` (`Sections 3.3.1, 4.2–4.3`) -/

section QuatTimeSymmetries

/-- Left quaternionic endomorphism `t_n ↦ q t_n`, `q' ↦ q'` on `QuatTimeAlg`. -/
noncomputable def quatTimeLeftHom (q : ℍ[ℂ]ˣ) : QuatTimeAlg →ₐ[ℂ] QuatTimeAlg :=
  QuatTimeAlg.lift quatEmbed (fun n ↦ quatEmbed (q : ℍ[ℂ]) * timeGen n)

theorem quatTimeLeftHom_comp (q₁ q₂ : ℍ[ℂ]ˣ) :
    (quatTimeLeftHom q₁).comp (quatTimeLeftHom q₂) = quatTimeLeftHom (q₂ * q₁) := by
  apply QuatTimeAlg.algHom_ext
  · intro q'
    simp [quatTimeLeftHom]
  · intro n
    simp [quatTimeLeftHom, mul_assoc]

theorem quatTimeLeftHom_one : quatTimeLeftHom 1 = AlgHom.id ℂ QuatTimeAlg := by
  apply QuatTimeAlg.algHom_ext <;> simp [quatTimeLeftHom]

/-- Left quaternionic action on times `t_n ↦ q t_n`, `q' ↦ q'` (`Section 3.3.1`). -/
noncomputable def quatTimeLeftAction (q : ℍ[ℂ]ˣ) : QuatTimeAlg ≃ₐ[ℂ] QuatTimeAlg where
  toFun := quatTimeLeftHom q
  invFun := quatTimeLeftHom q⁻¹
  left_inv u := by
    have h := AlgHom.congr_fun (quatTimeLeftHom_comp q⁻¹ q) u
    simpa [quatTimeLeftHom_one] using h
  right_inv u := by
    have h := AlgHom.congr_fun (quatTimeLeftHom_comp q q⁻¹) u
    simpa [quatTimeLeftHom_one] using h
  map_mul' u v := map_mul (quatTimeLeftHom q) u v
  map_add' u v := map_add (quatTimeLeftHom q) u v
  commutes' z := (quatTimeLeftHom q).commutes z

/-- `quatTimeLeftAction q` fixes embedded biquaternions `quatEmbed q'`. -/
@[simp]
theorem quatTimeLeftAction_quatEmbed (q : ℍ[ℂ]ˣ) (q' : ℍ[ℂ]) :
    quatTimeLeftAction q (quatEmbed q') = quatEmbed q' :=
  QuatTimeAlg.lift_quatEmbed _ _ q'

/-- `quatTimeLeftAction q` maps `timeGen n` to `quatEmbed (q : ℍ[ℂ]) * timeGen n`. -/
@[simp]
theorem quatTimeLeftAction_timeGen (q : ℍ[ℂ]ˣ) (n : ℕ) :
    quatTimeLeftAction q (timeGen n) = quatEmbed (q : ℍ[ℂ]) * timeGen n :=
  QuatTimeAlg.lift_timeGen _ _ n

/-- Exact transformation law of `timeDeriv n` on `quatTimeLeftAction q (timeGen m)`
(`Section 3.3.1`): `∂_{t_n}(q t_m) = δ_{nm} q`. -/
theorem timeDeriv_quatTimeLeftAction_timeGen (q : ℍ[ℂ]ˣ) (n m : ℕ) :
    (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeLeftAction q (timeGen m)) =
      if n = m then quatEmbed (q : ℍ[ℂ]) else 0 := by
  rw [quatTimeLeftAction_timeGen, TauCeti.derivationLieAlgebra.leibniz, timeDeriv_quatEmbed,
    zero_mul, zero_add, timeDeriv_timeGen]
  split_ifs <;> simp

/-- Right quaternionic endomorphism `t_n ↦ t_n q`, `q' ↦ q'` on `QuatTimeAlg`. -/
noncomputable def quatTimeRightHom (q : ℍ[ℂ]ˣ) : QuatTimeAlg →ₐ[ℂ] QuatTimeAlg :=
  QuatTimeAlg.lift quatEmbed (fun n ↦ timeGen n * quatEmbed (q : ℍ[ℂ]))

theorem quatTimeRightHom_comp (q₁ q₂ : ℍ[ℂ]ˣ) :
    (quatTimeRightHom q₁).comp (quatTimeRightHom q₂) = quatTimeRightHom (q₁ * q₂) := by
  apply QuatTimeAlg.algHom_ext
  · intro q'
    simp [quatTimeRightHom]
  · intro n
    simp [quatTimeRightHom, mul_assoc]

theorem quatTimeRightHom_one : quatTimeRightHom 1 = AlgHom.id ℂ QuatTimeAlg := by
  apply QuatTimeAlg.algHom_ext <;> simp [quatTimeRightHom]

/-- Right quaternionic action on times `t_n ↦ t_n q`, `q' ↦ q'` (`Section 3.3.1`). -/
noncomputable def quatTimeRightAction (q : ℍ[ℂ]ˣ) : QuatTimeAlg ≃ₐ[ℂ] QuatTimeAlg where
  toFun := quatTimeRightHom q
  invFun := quatTimeRightHom q⁻¹
  left_inv u := by
    have h := AlgHom.congr_fun (quatTimeRightHom_comp q⁻¹ q) u
    simpa [quatTimeRightHom_one] using h
  right_inv u := by
    have h := AlgHom.congr_fun (quatTimeRightHom_comp q q⁻¹) u
    simpa [quatTimeRightHom_one] using h
  map_mul' u v := map_mul (quatTimeRightHom q) u v
  map_add' u v := map_add (quatTimeRightHom q) u v
  commutes' z := (quatTimeRightHom q).commutes z

/-- `quatTimeRightAction q` fixes embedded biquaternions `quatEmbed q'`. -/
@[simp]
theorem quatTimeRightAction_quatEmbed (q : ℍ[ℂ]ˣ) (q' : ℍ[ℂ]) :
    quatTimeRightAction q (quatEmbed q') = quatEmbed q' :=
  QuatTimeAlg.lift_quatEmbed _ _ q'

/-- `quatTimeRightAction q` maps `timeGen n` to `timeGen n * quatEmbed (q : ℍ[ℂ])`. -/
@[simp]
theorem quatTimeRightAction_timeGen (q : ℍ[ℂ]ˣ) (n : ℕ) :
    quatTimeRightAction q (timeGen n) = timeGen n * quatEmbed (q : ℍ[ℂ]) :=
  QuatTimeAlg.lift_timeGen _ _ n

/-- Exact transformation law of `timeDeriv n` on `quatTimeRightAction q (timeGen m)`
(`Section 3.3.1`): `∂_{t_n}(t_m q) = δ_{nm} q`. -/
theorem timeDeriv_quatTimeRightAction_timeGen (q : ℍ[ℂ]ˣ) (n m : ℕ) :
    (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeRightAction q (timeGen m)) =
      if n = m then quatEmbed (q : ℍ[ℂ]) else 0 := by
  rw [quatTimeRightAction_timeGen, TauCeti.derivationLieAlgebra.leibniz, timeDeriv_quatEmbed,
    mul_zero, add_zero, timeDeriv_timeGen]
  split_ifs <;> simp

/-- Conjugation `ℂ`-algebra endomorphism `q' ↦ q q' q⁻¹` on `ℍ[ℂ]`. -/
noncomputable def biquatConjAlgHom (q : ℍ[ℂ]ˣ) : ℍ[ℂ] →ₐ[ℂ] ℍ[ℂ] where
  toFun q' := (q : ℍ[ℂ]) * q' * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ])
  map_one' := by simp
  map_mul' a b := by
    calc
      (q : ℍ[ℂ]) * (a * b) * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ])
          = (q : ℍ[ℂ]) * (a * 1 * b) * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) := by simp
      _ = (q : ℍ[ℂ]) * (a * (((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) * (q : ℍ[ℂ])) * b) *
            ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) := by simp
      _ = ((q : ℍ[ℂ]) * a * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ])) *
            ((q : ℍ[ℂ]) * b * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ])) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      Units.mul_inv]

/-- Adjoint quaternionic `ℂ`-algebra endomorphism `t_n ↦ q t_n q⁻¹`, `q' ↦ q q' q⁻¹` on
`QuatTimeAlg`. -/
noncomputable def quatTimeAdjointHom (q : ℍ[ℂ]ˣ) : QuatTimeAlg →ₐ[ℂ] QuatTimeAlg :=
  QuatTimeAlg.lift
    (quatEmbed.comp (biquatConjAlgHom q))
    (fun n ↦ quatEmbed (q : ℍ[ℂ]) * timeGen n * quatEmbed ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]))

theorem quatTimeAdjointHom_comp (q₁ q₂ : ℍ[ℂ]ˣ) :
    (quatTimeAdjointHom q₁).comp (quatTimeAdjointHom q₂) = quatTimeAdjointHom (q₁ * q₂) := by
  apply QuatTimeAlg.algHom_ext
  · intro q'
    simp only [quatTimeAdjointHom, biquatConjAlgHom, AlgHom.comp_apply, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuatTimeAlg.lift_quatEmbed, Units.val_mul,
      mul_inv_rev, mul_assoc]
  · intro n
    simp only [quatTimeAdjointHom, biquatConjAlgHom, AlgHom.comp_apply, map_mul, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuatTimeAlg.lift_quatEmbed,
      QuatTimeAlg.lift_timeGen, Units.val_mul, mul_inv_rev, mul_assoc]
    simp only [← _root_.mul_assoc, ← map_mul, Units.inv_mul, map_one, _root_.one_mul]

theorem quatTimeAdjointHom_one : quatTimeAdjointHom 1 = AlgHom.id ℂ QuatTimeAlg := by
  apply QuatTimeAlg.algHom_ext <;> simp [quatTimeAdjointHom, biquatConjAlgHom]

/-- Adjoint quaternionic action `t_n ↦ q t_n q⁻¹`, `q' ↦ q q' q⁻¹` on `QuatTimeAlg`
(`Sections 3.3.1 & 4.2.2`). -/
noncomputable def quatTimeAdjointAction (q : ℍ[ℂ]ˣ) : QuatTimeAlg ≃ₐ[ℂ] QuatTimeAlg where
  toFun := quatTimeAdjointHom q
  invFun := quatTimeAdjointHom q⁻¹
  left_inv u := by
    have h := AlgHom.congr_fun (quatTimeAdjointHom_comp q⁻¹ q) u
    simpa [quatTimeAdjointHom_one] using h
  right_inv u := by
    have h := AlgHom.congr_fun (quatTimeAdjointHom_comp q q⁻¹) u
    simpa [quatTimeAdjointHom_one] using h
  map_mul' u v := map_mul (quatTimeAdjointHom q) u v
  map_add' u v := map_add (quatTimeAdjointHom q) u v
  commutes' z := (quatTimeAdjointHom q).commutes z

/-- `quatTimeAdjointAction q` acts by conjugation on `quatEmbed q'`. -/
@[simp]
theorem quatTimeAdjointAction_quatEmbed (q : ℍ[ℂ]ˣ) (q' : ℍ[ℂ]) :
    quatTimeAdjointAction q (quatEmbed q') =
      quatEmbed ((q : ℍ[ℂ]) * q' * ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ])) :=
  QuatTimeAlg.lift_quatEmbed _ _ q'

/-- `quatTimeAdjointAction q` maps `timeGen n` to `q * timeGen n * q⁻¹`. -/
@[simp]
theorem quatTimeAdjointAction_timeGen (q : ℍ[ℂ]ˣ) (n : ℕ) :
    quatTimeAdjointAction q (timeGen n) =
      quatEmbed (q : ℍ[ℂ]) * timeGen n * quatEmbed ((q⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) :=
  QuatTimeAlg.lift_timeGen _ _ n

/-- The identity unit quaternion acts trivially under `quatTimeAdjointAction`. -/
@[simp]
theorem quatTimeAdjointAction_one (u : QuatTimeAlg) :
    quatTimeAdjointAction 1 u = u := by
  simp [quatTimeAdjointAction, quatTimeAdjointHom_one]

/-- `quatTimeAdjointAction` is a left group action of `ℍ[ℂ]ˣ` on `QuatTimeAlg`. -/
theorem quatTimeAdjointAction_mul (q₁ q₂ : ℍ[ℂ]ˣ) (u : QuatTimeAlg) :
    quatTimeAdjointAction (q₁ * q₂) u =
      quatTimeAdjointAction q₁ (quatTimeAdjointAction q₂ u) :=
  (AlgHom.congr_fun (quatTimeAdjointHom_comp q₁ q₂) u).symm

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
      simp only [mul_add]; abel
  right_distrib x y z := by
    ext
    · exact right_distrib _ _ _
    · change (x.val + y.val) * z.der + (x.der + y.der) * z.val =
        (x.val * z.der + x.der * z.val) + (y.val * z.der + y.der * z.val)
      simp only [add_mul]; abel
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
      simp only [mul_assoc, mul_add, add_mul]; abel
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

/-- Every time derivation `∂_{t_n}` commutes with `quatTimeAdjointAction q`
(`Sections 3.3.1 & 4.2.2`). -/
theorem quatTimeAdjointAction_comm_timeDeriv (q : ℍ[ℂ]ˣ) (n : ℕ) (u : QuatTimeAlg) :
    (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeAdjointAction q u) =
      quatTimeAdjointAction q ((timeDeriv n : Module.End ℂ QuatTimeAlg) u) := by
  let lhsHom : QuatTimeAlg →ₐ[ℂ] SymDualExt QuatTimeAlg :=
    { toFun := fun x ↦
        ⟨quatTimeAdjointAction q x,
          (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeAdjointAction q x)⟩
      map_one' := by
        refine SymDualExt.ext (map_one _) ?_
        simp [TauCeti.derivationLieAlgebra.apply_one_eq_zero]
      map_mul' := fun x y ↦ by
        refine SymDualExt.ext (map_mul _ x y) ?_
        simp [TauCeti.derivationLieAlgebra.leibniz, add_comm]
      map_zero' := by
        refine SymDualExt.ext (map_zero _) ?_
        simp
      map_add' := fun x y ↦ by
        refine SymDualExt.ext (map_add _ x y) ?_
        simp
      commutes' := fun z ↦ by
        refine SymDualExt.ext ((quatTimeAdjointAction q).commutes z) ?_
        simp [(quatTimeAdjointAction q).commutes z, TauCeti.derivationLieAlgebra.map_algebraMap] }
  let rhsHom : QuatTimeAlg →ₐ[ℂ] SymDualExt QuatTimeAlg :=
    { toFun := fun x ↦
        ⟨quatTimeAdjointAction q x,
          quatTimeAdjointAction q ((timeDeriv n : Module.End ℂ QuatTimeAlg) x)⟩
      map_one' := by
        refine SymDualExt.ext (map_one _) ?_
        simp [TauCeti.derivationLieAlgebra.apply_one_eq_zero]
      map_mul' := fun x y ↦ by
        refine SymDualExt.ext (map_mul _ x y) ?_
        simp [TauCeti.derivationLieAlgebra.leibniz, add_comm]
      map_zero' := by
        refine SymDualExt.ext (map_zero _) ?_
        simp
      map_add' := fun x y ↦ by
        refine SymDualExt.ext (map_add _ x y) ?_
        simp
      commutes' := fun z ↦ by
        refine SymDualExt.ext ((quatTimeAdjointAction q).commutes z) ?_
        simp [TauCeti.derivationLieAlgebra.map_algebraMap] }
  have h : lhsHom = rhsHom := by
    apply QuatTimeAlg.algHom_ext
    · intro q'
      refine SymDualExt.ext rfl ?_
      simp [lhsHom, rhsHom]
    · intro m
      refine SymDualExt.ext rfl ?_
      simp only [lhsHom, rhsHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        quatTimeAdjointAction_timeGen, TauCeti.derivationLieAlgebra.leibniz, timeDeriv_quatEmbed,
        zero_mul, zero_add, mul_zero, add_zero, timeDeriv_timeGen]
      split_ifs with hnm
      · subst hnm
        simp only [map_one, mul_one, ← map_mul, Units.mul_inv]
      · simp
  exact congrArg SymDualExt.der (AlgHom.congr_fun h u)

private theorem star_toComplex_eq_toComplex_star (q : ℍ[ℝ]) :
    star (Quaternion.toComplex q) = Quaternion.toComplex (star q) := by
  ext <;> simp

/-- Embed a real unit quaternion `q : unitary ℍ[ℝ]` (`S³`) into `unitary ℍ[ℂ]`. -/
noncomputable def quatToComplexUnitary (q : unitary ℍ[ℝ]) : unitary ℍ[ℂ] :=
  ⟨Quaternion.toComplex (q : ℍ[ℝ]), by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · rw [star_toComplex_eq_toComplex_star, ← map_mul, ← Unitary.coe_star,
        ← Submonoid.coe_mul, Unitary.star_mul_self q, Submonoid.coe_one, map_one]
    · rw [star_toComplex_eq_toComplex_star, ← map_mul, ← Unitary.coe_star,
        ← Submonoid.coe_mul, Unitary.mul_star_self q, Submonoid.coe_one, map_one]⟩

private theorem coe_inv_toUnits_quatToComplexUnitary (q : unitary ℍ[ℝ]) :
    (((Unitary.toUnits (quatToComplexUnitary q))⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) =
      Quaternion.toComplex (star (q : ℍ[ℝ])) := by
  change ((star (quatToComplexUnitary q) : unitary ℍ[ℂ]) : ℍ[ℂ]) = _
  rw [Unitary.coe_star]
  exact star_toComplex_eq_toComplex_star (q : ℍ[ℝ])

/-- For unitary `q : unitary ℍ[ℝ]` (`q ∈ S³`), `quatTimeAdjointAction` commutes with the involution
on `QuatTimeAlg` (`Section 4.2.2`). -/
theorem quatTimeAdjointAction_star (q : unitary ℍ[ℝ]) (u : QuatTimeAlg) :
    quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q)) (star u) =
      star (quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q)) u) := by
  let qC := quatToComplexUnitary q
  apply QuatTimeAlg.algHom_comm_star (quatTimeAdjointAction (Unitary.toUnits qC)).toAlgHom
  · intro q'
    have hqC : ((Unitary.toUnits qC : ℍ[ℂ]ˣ) : ℍ[ℂ]) = Quaternion.toComplex (q : ℍ[ℝ]) := rfl
    have hinv : (((Unitary.toUnits qC)⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) =
        Quaternion.toComplex (star (q : ℍ[ℝ])) := coe_inv_toUnits_quatToComplexUnitary q
    simp only [AlgEquiv.coe_toAlgHom, quatTimeAdjointAction_quatEmbed, hqC,
      hinv, star_quatEmbed, biquatHermConj_mul, biquatHermConj_toComplex,
      star_star, mul_assoc]
  · intro n
    have hqC : ((Unitary.toUnits qC : ℍ[ℂ]ˣ) : ℍ[ℂ]) = Quaternion.toComplex (q : ℍ[ℝ]) := rfl
    have hinv : (((Unitary.toUnits qC)⁻¹ : ℍ[ℂ]ˣ) : ℍ[ℂ]) =
        Quaternion.toComplex (star (q : ℍ[ℝ])) := coe_inv_toUnits_quatToComplexUnitary q
    have hb1 : biquatHermConj (Quaternion.toComplex (q : ℍ[ℝ])) =
        Quaternion.toComplex (star (q : ℍ[ℝ])) := biquatHermConj_toComplex (q : ℍ[ℝ])
    have hb2 : biquatHermConj (Quaternion.toComplex (star (q : ℍ[ℝ]))) =
        Quaternion.toComplex (q : ℍ[ℝ]) := by
      rw [biquatHermConj_toComplex, star_star]
    simp only [AlgEquiv.coe_toAlgHom, quatTimeAdjointAction_timeGen, hqC,
      hinv, star_timeGen, star_quatEmbed, hb1, hb2, star_mul, mul_assoc]

/-- Unitary adjoint `★`-automorphism of `QuatTimeAlg` induced by `q : unitary ℍ[ℝ]` (`q ∈ S³`,
`Section 4.2.2`). -/
noncomputable def quatTimeUnitaryAdjointAction (q : unitary ℍ[ℝ]) :
    QuatTimeAlg ≃⋆ₐ[ℂ] QuatTimeAlg where
  __ := quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q))
  map_smul' z u := map_smul (quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q))) z u
  map_star' u := quatTimeAdjointAction_star q u

/-- Evaluation of `quatTimeUnitaryAdjointAction q` on `quatEmbed q'`. -/
@[simp]
theorem quatTimeUnitaryAdjointAction_quatEmbed (q : unitary ℍ[ℝ]) (q' : ℍ[ℂ]) :
    quatTimeUnitaryAdjointAction q (quatEmbed q') =
      quatEmbed (Quaternion.toComplex (q : ℍ[ℝ]) * q' *
        Quaternion.toComplex (star (q : ℍ[ℝ]))) := by
  change quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q)) (quatEmbed q') = _
  rw [quatTimeAdjointAction_quatEmbed, coe_inv_toUnits_quatToComplexUnitary]
  rfl

/-- Evaluation of `quatTimeUnitaryAdjointAction q` on `timeGen n`. -/
@[simp]
theorem quatTimeUnitaryAdjointAction_timeGen (q : unitary ℍ[ℝ]) (n : ℕ) :
    quatTimeUnitaryAdjointAction q (timeGen n) =
      quatEmbed (Quaternion.toComplex (q : ℍ[ℝ])) * timeGen n *
        quatEmbed (Quaternion.toComplex (star (q : ℍ[ℝ]))) := by
  change quatTimeAdjointAction (Unitary.toUnits (quatToComplexUnitary q)) (timeGen n) = _
  rw [quatTimeAdjointAction_timeGen, coe_inv_toUnits_quatToComplexUnitary]
  rfl

/-- The combined unitary symmetry group `G := U(A_spin) × U(A_col) × 𝕊³` (`\eqref{eq:G-sym}`,
`Section 4.2.3`). -/
abbrev CombinedSymmetryGroup (ASpin ACol : Type*) [Ring ASpin] [StarRing ASpin]
    [Ring ACol] [StarRing ACol] : Type _ :=
  unitary ASpin × unitary ACol × unitary ℍ[ℝ]

/-- Inner `ℂ`-algebra automorphism `a ↦ u a u*` induced by a unitary element `u ∈ unitary A`. -/
def unitaryConjAlgEquiv {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) : A ≃ₐ[ℂ] A where
  toFun := unitaryConjStarAlgHom ℂ u
  invFun := unitaryConjStarAlgHom ℂ (star u)
  left_inv a := by
    rw [unitaryConjStarAlgHom_apply, unitaryConjStarAlgHom_apply, Unitary.coe_star, star_star]
    have hu : star (u : A) * (u : A) = 1 :=
      (congrArg Subtype.val (Unitary.star_mul_self u)).trans (Submonoid.coe_one _)
    calc
      star (u : A) * ((u : A) * a * star (u : A)) * (u : A)
          = (star (u : A) * (u : A)) * a * (star (u : A) * (u : A)) := by noncomm_ring
      _ = a := by rw [hu, one_mul, mul_one]
  right_inv a := by
    rw [unitaryConjStarAlgHom_apply, unitaryConjStarAlgHom_apply, Unitary.coe_star, star_star]
    have hu : (u : A) * star (u : A) = 1 :=
      (congrArg Subtype.val (Unitary.mul_star_self u)).trans (Submonoid.coe_one _)
    calc
      (u : A) * (star (u : A) * a * (u : A)) * star (u : A)
          = ((u : A) * star (u : A)) * a * ((u : A) * star (u : A)) := by noncomm_ring
      _ = a := by rw [hu, one_mul, mul_one]
  map_mul' a b := map_mul (unitaryConjStarAlgHom ℂ u) a b
  map_add' a b := map_add (unitaryConjStarAlgHom ℂ u) a b
  commutes' z := (unitaryConjStarAlgHom ℂ u).commutes z

/-- Tensor-product `ℂ`-algebra automorphism induced by `unitary ASpin × unitary ACol`. -/
noncomputable def spinColorUnitaryEquiv {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    (g : unitary ASpin × unitary ACol) :
    SpinColorAlg ASpin ACol ≃ₐ[ℂ] SpinColorAlg ASpin ACol :=
  Algebra.TensorProduct.congr (unitaryConjAlgEquiv g.1) (unitaryConjAlgEquiv g.2)

private theorem spinColorUnitaryEquiv_apply {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g : unitary ASpin × unitary ACol) (a₀ : SpinColorAlg ASpin ACol) :
    spinColorUnitaryEquiv g a₀ = spinColorUnitaryAction g a₀ := by
  refine TensorProduct.inductionOn a₀ ?_ ?_
  · intro a c
    simp [spinColorUnitaryEquiv, unitaryConjAlgEquiv, spinColorUnitaryAction_tmul,
      unitaryConjStarAlgHom_apply]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

/-- Action of `G := U(A_spin) × U(A_col) × 𝕊³` on `FullCoeffAlg ASpin ACol` by `ℂ`-`★`-algebra
automorphisms (`\eqref{eq:G-sym}`, `Section 4.2.3`). -/
noncomputable def combinedSymmetryAction {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g : CombinedSymmetryGroup ASpin ACol) :
    FullCoeffAlg ASpin ACol ≃⋆ₐ[ℂ] FullCoeffAlg ASpin ACol where
  toFun := Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv
  invFun := (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv).symm
  left_inv x := (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv).left_inv x
  right_inv x := (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv).right_inv x
  map_mul' x y := map_mul (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv) x y
  map_add' x y := map_add (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv) x y
  map_smul' z x := map_smul (Algebra.TensorProduct.congr
    (spinColorUnitaryEquiv (g.1, g.2.1))
    (quatTimeUnitaryAdjointAction g.2.2).toAlgEquiv) z x
  map_star' x := by
    refine TensorProduct.inductionOn x ?_ ?_
    · intro a₀ u
      refine TensorProduct.inductionOn a₀ ?_ ?_
      · intro a c
        simp only [TensorProduct.star_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
          spinColorUnitaryEquiv, unitaryConjAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
          StarAlgEquiv.coe_toAlgEquiv, map_star]
      · intro a₁ a₂ ha₁ ha₂
        simp only [TensorProduct.add_tmul, star_add, map_add, ha₁, ha₂]
    · intro x₁ x₂ hx₁ hx₂
      simp only [star_add, map_add, hx₁, hx₂]

/-- Evaluation of `combinedSymmetryAction (u, v, q)` on pure tensors `(a ⊗ₜ c) ⊗ₜ w`
(`Section 4.2.3`). -/
@[simp]
theorem combinedSymmetryAction_tmul {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g : CombinedSymmetryGroup ASpin ACol)
    (a : ASpin) (c : ACol) (u : QuatTimeAlg) :
    combinedSymmetryAction g ((a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] u) =
      (((g.1 : ASpin) * a * star (g.1 : ASpin)) ⊗ₜ[ℂ]
        ((g.2.1 : ACol) * c * star (g.2.1 : ACol))) ⊗ₜ[ℂ]
        quatTimeUnitaryAdjointAction g.2.2 u := by
  simp [combinedSymmetryAction, spinColorUnitaryEquiv, unitaryConjAlgEquiv,
    unitaryConjStarAlgHom_apply]

/-- The identity element of `CombinedSymmetryGroup ASpin ACol` acts trivially. -/
@[simp]
theorem combinedSymmetryAction_one {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (x : FullCoeffAlg ASpin ACol) :
    combinedSymmetryAction (1 : CombinedSymmetryGroup ASpin ACol) x = x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a₀ u
    refine TensorProduct.inductionOn a₀ ?_ ?_
    · intro a c
      have h1 : Unitary.toUnits (quatToComplexUnitary (1 : unitary ℍ[ℝ])) = 1 := by
        ext <;> simp [quatToComplexUnitary]
      simp [quatTimeUnitaryAdjointAction, h1]
    · intro a₁ a₂ ha₁ ha₂
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha₁ ha₂
  · intro x₁ x₂ hx₁ hx₂
    rw [map_add, hx₁, hx₂]

/-- `combinedSymmetryAction` is a left group action of `CombinedSymmetryGroup ASpin ACol` on
`FullCoeffAlg ASpin ACol`. -/
theorem combinedSymmetryAction_mul {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g₁ g₂ : CombinedSymmetryGroup ASpin ACol)
    (x : FullCoeffAlg ASpin ACol) :
    combinedSymmetryAction (g₁ * g₂) x =
      combinedSymmetryAction g₁ (combinedSymmetryAction g₂ x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a₀ u
    refine TensorProduct.inductionOn a₀ ?_ ?_
    · intro a c
      have hmul : quatToComplexUnitary (g₁.2.2 * g₂.2.2) =
          quatToComplexUnitary g₁.2.2 * quatToComplexUnitary g₂.2.2 := by
        ext <;> simp [quatToComplexUnitary]
      simp [quatTimeUnitaryAdjointAction, mul_assoc, hmul, quatTimeAdjointAction_mul]
    · intro a₁ a₂ ha₁ ha₂
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha₁ ha₂
  · intro x₁ x₂ hx₁ hx₂
    rw [map_add, map_add, map_add, hx₁, hx₂]

/-- Every extended time derivation `extendTimeDeriv n` commutes with `combinedSymmetryAction g`
(`Section 4.3.1`). -/
theorem combinedSymmetryAction_comm_extendTimeDeriv {ASpin ACol : Type*} [Ring ASpin]
    [StarRing ASpin] [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol]
    [Algebra ℂ ACol] [StarModule ℂ ACol] (g : CombinedSymmetryGroup ASpin ACol) (n : ℕ)
    (x : FullCoeffAlg ASpin ACol) :
    (extendTimeDeriv (ASpin := ASpin) (ACol := ACol) n :
        Module.End ℂ (FullCoeffAlg ASpin ACol))
      (combinedSymmetryAction g x) =
      combinedSymmetryAction g
        ((extendTimeDeriv (ASpin := ASpin) (ACol := ACol) n :
          Module.End ℂ (FullCoeffAlg ASpin ACol)) x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a₀ u
    refine TensorProduct.inductionOn a₀ ?_ ?_
    · intro a c
      simp [quatTimeUnitaryAdjointAction, quatTimeAdjointAction_comm_timeDeriv]
    · intro a₁ a₂ ha₁ ha₂
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha₁ ha₂
  · intro x₁ x₂ hx₁ hx₂
    simp [map_add, hx₁, hx₂]

/-- If `D` is `(unitary ASpin × unitary ACol)`-covariant on `SpinColorAlg ASpin ACol`, then
`extendDiracDeriv D` commutes with `combinedSymmetryAction g` (`Section 4.3.1`). -/
theorem combinedSymmetryAction_comm_extendDiracDeriv {ASpin ACol : Type*} [Ring ASpin]
    [StarRing ASpin] [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol]
    [Algebra ℂ ACol] [StarModule ℂ ACol]
    {D : TauCeti.derivationLieAlgebra ℂ (SpinColorAlg ASpin ACol)}
    (hD : ∀ (h : unitary ASpin × unitary ACol) (a₀ : SpinColorAlg ASpin ACol),
      (D : Module.End ℂ (SpinColorAlg ASpin ACol)) (spinColorUnitaryAction h a₀) =
        spinColorUnitaryAction h ((D : Module.End ℂ (SpinColorAlg ASpin ACol)) a₀))
    (g : CombinedSymmetryGroup ASpin ACol) (x : FullCoeffAlg ASpin ACol) :
    (extendDiracDeriv D : Module.End ℂ (FullCoeffAlg ASpin ACol))
        (combinedSymmetryAction g x) =
      combinedSymmetryAction g
        ((extendDiracDeriv D : Module.End ℂ (FullCoeffAlg ASpin ACol)) x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a₀ u
    refine TensorProduct.inductionOn a₀ ?_ ?_
    · intro a c
      rw [combinedSymmetryAction_tmul, extendDiracDeriv_tmul, extendDiracDeriv_tmul]
      have h1 := hD (g.1, g.2.1) (a ⊗ₜ[ℂ] c)
      simp only [spinColorUnitaryAction_tmul] at h1
      exact congrArg (· ⊗ₜ[ℂ] quatTimeUnitaryAdjointAction g.2.2 u)
        (h1.trans (spinColorUnitaryEquiv_apply (g.1, g.2.1) _).symm)
    · intro a₁ a₂ ha₁ ha₂
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha₁ ha₂
  · intro x₁ x₂ hx₁ hx₂
    simp [map_add, hx₁, hx₂]

/-- Conjugating a `σ`-twisted derivation `δ` by an automorphism `g : A ≃ₐ[R] A` yields a
`(g⁻¹ * σ * g)`-twisted derivation `a ↦ g (δ (g⁻¹ a))` (`Section 4.3.1`). -/
def TwistedDerivation.conj {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {σ : A ≃ₐ[R] A} (g : A ≃ₐ[R] A) (δ : TwistedDerivation R A σ) :
    TwistedDerivation R A (g.symm.trans (σ.trans g)) where
  toLinearMap := g.toLinearMap.comp (δ.toLinearMap.comp g.symm.toLinearMap)
  leibniz' a b := by
    change g (δ (g.symm (a * b))) =
      g (δ (g.symm a)) * b + g (σ (g.symm a)) * g (δ (g.symm b))
    rw [map_mul, δ.leibniz, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply]

/-- Covariance of a `σ`-twisted derivation `δ` under `combinedSymmetryAction g` when `g` commutes
with `δ` (`Section 4.3.1`). -/
theorem combinedSymmetryAction_twistedDerivation_covariant {ASpin ACol : Type*} [Ring ASpin]
    [StarRing ASpin] [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol]
    [Algebra ℂ ACol] [StarModule ℂ ACol]
    {σ : FullCoeffAlg ASpin ACol ≃ₐ[ℂ] FullCoeffAlg ASpin ACol}
    (δ : TwistedDerivation ℂ (FullCoeffAlg ASpin ACol) σ)
    (g : CombinedSymmetryGroup ASpin ACol)
    (hδ : ∀ x, δ (combinedSymmetryAction g x) = combinedSymmetryAction g (δ x))
    (x y : FullCoeffAlg ASpin ACol) :
    δ (combinedSymmetryAction g (x * y)) =
      combinedSymmetryAction g (δ x) * combinedSymmetryAction g y +
        σ (combinedSymmetryAction g x) * combinedSymmetryAction g (δ y) := by
  rw [map_mul, δ.leibniz, hδ x, hδ y]

/-- Intertwined symmetry homomorphism `H →* U(A_spin) × U(A_col) × 𝕊³` tying quaternionic time
rotations `ρTime` to spinorial (`ρSpin`) and color (`ρCol`) transformations (`Section 4.3.2`). -/
def intertwinedSymmetryHom {H ASpin ACol : Type*} [Group H] [Ring ASpin] [StarRing ASpin]
    [Ring ACol] [StarRing ACol] (ρSpin : H →* unitary ASpin) (ρCol : H →* unitary ACol)
    (ρTime : H →* unitary ℍ[ℝ]) : H →* CombinedSymmetryGroup ASpin ACol where
  toFun h := (ρSpin h, ρCol h, ρTime h)
  map_one' := by simp
  map_mul' h₁ h₂ := by simp

/-- The intertwined symmetry subgroup `G̃ := range (intertwinedSymmetryHom ρSpin ρCol ρTime)`
inside `CombinedSymmetryGroup ASpin ACol` (`Section 4.3.2`). -/
def intertwinedSymmetrySubgroup {H ASpin ACol : Type*} [Group H] [Ring ASpin] [StarRing ASpin]
    [Ring ACol] [StarRing ACol] (ρSpin : H →* unitary ASpin) (ρCol : H →* unitary ACol)
    (ρTime : H →* unitary ℍ[ℝ]) : Subgroup (CombinedSymmetryGroup ASpin ACol) :=
  (intertwinedSymmetryHom ρSpin ρCol ρTime).range

/-- Any element `g ∈ intertwinedSymmetrySubgroup ρSpin ρCol ρTime` that preserves `D` on
`SpinColorAlg ASpin ACol` commutes with `extendDiracDeriv D` (`Section 4.3.2`). -/
theorem intertwinedSymmetryAction_comm_extendDiracDeriv {H ASpin ACol : Type*} [Group H]
    [Ring ASpin] [StarRing ASpin] [Algebra ℂ ASpin] [StarModule ℂ ASpin]
    [Ring ACol] [StarRing ACol] [Algebra ℂ ACol] [StarModule ℂ ACol]
    (ρSpin : H →* unitary ASpin) (ρCol : H →* unitary ACol) (ρTime : H →* unitary ℍ[ℝ])
    {D : TauCeti.derivationLieAlgebra ℂ (SpinColorAlg ASpin ACol)}
    (hD : ∀ (h : H) (a₀ : SpinColorAlg ASpin ACol),
      (D : Module.End ℂ (SpinColorAlg ASpin ACol))
          (spinColorUnitaryAction (ρSpin h, ρCol h) a₀) =
        spinColorUnitaryAction (ρSpin h, ρCol h)
          ((D : Module.End ℂ (SpinColorAlg ASpin ACol)) a₀))
    {g : CombinedSymmetryGroup ASpin ACol}
    (hg : g ∈ intertwinedSymmetrySubgroup ρSpin ρCol ρTime)
    (x : FullCoeffAlg ASpin ACol) :
    (extendDiracDeriv D : Module.End ℂ (FullCoeffAlg ASpin ACol))
        (combinedSymmetryAction g x) =
      combinedSymmetryAction g
        ((extendDiracDeriv D : Module.End ℂ (FullCoeffAlg ASpin ACol)) x) := by
  rcases hg with ⟨h, rfl⟩
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a₀ u
    refine TensorProduct.inductionOn a₀ ?_ ?_
    · intro a c
      simp only [intertwinedSymmetryHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [combinedSymmetryAction_tmul, extendDiracDeriv_tmul, extendDiracDeriv_tmul]
      have h1 := hD h (a ⊗ₜ[ℂ] c)
      simp only [spinColorUnitaryAction_tmul] at h1
      exact congrArg (· ⊗ₜ[ℂ] quatTimeUnitaryAdjointAction (ρTime h) u)
        (h1.trans (spinColorUnitaryEquiv_apply (ρSpin h, ρCol h) _).symm)
    · intro a₁ a₂ ha₁ ha₂
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha₁ ha₂
  · intro x₁ x₂ hx₁ hx₂
    simp [map_add, hx₁, hx₂]

end QuatTimeSymmetries

end Papers.arxiv_2601_17105

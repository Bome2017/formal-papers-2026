module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Algebra.CharZero.Quotient
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.Circle
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Compact.Unitarizable
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Shared-Determinant Rank-Pair Group `G_{3,2}`, Residue Lattice, and `SU(3)` Scalar Images

Formalizes Section 3 of *Universal Hermitian Projective Calculus for CH2*:
- Shared-determinant rank-pair group `G32 = {(A, B) ∈ U(3) × U(2) : det A = det B}` (`isClosed_G32`,
  `isCompact_G32`) and quotient `G32_quotient_equiv : (SU(3) × SU(2) × U(1)) ⧸ μ₆ ≃ₜ* G32`.
- Central residue coordinates `centralResidue`, `Q32`, lattice `residueCoordY6`, and exact
  rational values for `(t = 0, w = 1)` and `(t = 1, w = 1)`.
- Projection quotients `Un_quotient_equiv`, `U3_quotient_equiv`, `U2_quotient_equiv` and
  determinant locking (`G32_proj_det_eq`).
- Scalar images `Hom_{SU(3)}(W, ℂ)` (`su3_exists_invariant_hermitian_inner`,
  `su3_hom_trivial_equiv_dual`, `su3_hom_trivial_eq_zero_of_isIrreducible`) and vanishing
  infinitesimal determinant (`su3_hasDerivAt_det_one_add_smul_eq_zero`).
-/

namespace Papers.arxiv_2606_26129

public section

open scoped InnerProductSpace Matrix

/-! ### Shared-determinant rank-pair group `G_{3,2}` -/

section RankPairGroupDef

/-- The shared-determinant rank-pair group
`G_{3,2} = {(A, B) ∈ U(3) × U(2) : det A = det B}`. -/
def G32 : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {p | (p.1 : Matrix (Fin 3) (Fin 3) ℂ).det = (p.2 : Matrix (Fin 2) (Fin 2) ℂ).det}
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1 : _).1.det = (a.2 * b.2 : _).1.det
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.det_mul]; rw [ha, hb]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change (a.1⁻¹ : _).1.det = (a.2⁻¹ : _).1.det
    simp only [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact congrArg star ha

theorem G32_def :
    (G32 : Set (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ)) =
      {p | (p.1 : Matrix (Fin 3) (Fin 3) ℂ).det = (p.2 : Matrix (Fin 2) (Fin 2) ℂ).det} := by rfl

@[simp] theorem mem_G32_iff (p : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) :
    p ∈ G32 ↔
      (p.1 : Matrix (Fin 3) (Fin 3) ℂ).det = (p.2 : Matrix (Fin 2) (Fin 2) ℂ).det := by rfl

theorem isClosed_G32 :
    IsClosed (G32 : Set (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ)) := by
  simpa [G32_def] using isClosed_eq
    (continuous_subtype_val.comp continuous_fst).matrix_det
    (continuous_subtype_val.comp continuous_snd).matrix_det

theorem isCompact_G32 :
    IsCompact (G32 : Set (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ)) :=
  isClosed_G32.isCompact

instance instCompactSpaceG32 : CompactSpace G32 := isCompact_iff_compactSpace.mp isCompact_G32

end RankPairGroupDef

/-! ### Shared-determinant quotient isomorphism -/

section QuotientIso

/-- Scalar multiplication of an `n × n` complex matrix by a unit-modulus scalar `z : Circle`. -/
def circleSmulMatrix (n : ℕ) (z : Circle) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (z : ℂ) • U

@[simp] theorem circleSmulMatrix_apply (n : ℕ) (z : Circle) (U : Matrix (Fin n) (Fin n) ℂ) :
    circleSmulMatrix n z U = (z : ℂ) • U := by rfl

private lemma circleSmulMatrix_mem_unitary {n : ℕ} (z : Circle)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    circleSmulMatrix n z U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [circleSmulMatrix_apply, Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm,
    Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    Matrix.mem_unitaryGroup_iff'.mp hU, one_smul]

private lemma det_circleSmulMatrix {n : ℕ} (z : Circle) (U : Matrix (Fin n) (Fin n) ℂ) :
    (circleSmulMatrix n z U).det = (z : ℂ) ^ n * U.det := by
  rw [circleSmulMatrix_apply, Matrix.det_smul, Fintype.card_fin]

private lemma su_inv_smul_one {n : ℕ} {A : Matrix.specialUnitaryGroup (Fin n) ℂ} {z : Circle}
    (h : A.1 = ((z⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (A⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ).1 = (z : ℂ) • 1 := by
  simpa using (Matrix.inv_eq_right_inv (Subtype.ext_iff.mp (mul_inv_cancel A))).symm.trans
    (Matrix.inv_eq_right_inv (by rw [h, smul_mul_smul_comm, one_mul, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_smul] : A.1 * ((z : ℂ) • (1 : _)) = 1))

private lemma su_lift_mem {n : ℕ} {A : Matrix.unitaryGroup (Fin n) ℂ} {z : Circle}
    (hz : (z : ℂ) ^ n = A.1.det) :
    circleSmulMatrix n z⁻¹ A.1 ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨circleSmulMatrix_mem_unitary _ A.2, by
    rw [det_circleSmulMatrix, Circle.coe_inv, inv_pow, ← hz]; field_simp [Circle.coe_ne_zero z]⟩

private lemma circleSmul_eq_one_iff {n : ℕ} (z : Circle)
    (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ((z : ℂ) • A.1 = 1) ↔ z ^ n = 1 ∧ A.1 = ((z⁻¹ : Circle) : ℂ) • 1 :=
  ⟨fun h1 => ⟨Circle.ext (by
      have hd := congrArg Matrix.det h1
      rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2,
        mul_one, Matrix.det_one] at hd; simpa [Circle.coe_pow] using hd),
    by rw [← h1, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]⟩,
   fun ⟨_, hA⟩ => by rw [hA, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩

private noncomputable def unitaryDetCircle {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) : Circle :=
  ⟨A.1.det, mem_sphere_zero_iff_norm.mpr <| by
    have hn : ‖A.1.det‖ * ‖A.1.det‖ = 1 := by
      simpa [norm_mul, norm_star] using
        congrArg norm (Unitary.coe_star_mul_self ⟨_, Matrix.det_of_mem_unitary A.2⟩)
    nlinarith [norm_nonneg A.1.det]⟩

private noncomputable def quotientKerEquivOfEq {G H : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [Group H] [TopologicalSpace H]
    [T2Space H] (f : G →ₜ* H) (hf : Function.Surjective f) (N : Subgroup G) [N.Normal]
    (hN : (f : G →* H).ker = N) : (G ⧸ N) ≃ₜ* H :=
  let e : (G ⧸ N) ≃* H := (QuotientGroup.quotientMulEquivOfEq hN.symm).trans
    (f.quotientKerEquivOfSurjective hf).toMulEquiv
  let h : (G ⧸ N) ≃ₜ H := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) <| by
    have heq : (e : G ⧸ N → H) = f.quotientLift N (le_of_eq hN.symm) := by
      ext q; induction q using QuotientGroup.induction_on with | H x =>
        exact (f.quotientKerEquivOfSurjective_apply_mk hf x).trans (f.quotientLift_mk _ _ _).symm
    exact heq ▸ (f.quotientLift N (le_of_eq hN.symm)).continuous
  { toMulEquiv := e, continuous_toFun := h.continuous_toFun,
    continuous_invFun := h.continuous_invFun }

private lemma circle_pow_eq_one_iff_roots (n : ℕ) (z : Circle) :
    z ^ n = 1 ↔ ∃ l : rootsOfUnity n Circle, z = (l.1 : Circle) :=
  ⟨fun h => ⟨⟨⟨z, z⁻¹, mul_inv_cancel z, inv_mul_cancel z⟩, Units.ext (by simpa using h)⟩, rfl⟩,
   fun ⟨l, hl⟩ => by rw [hl]; exact Units.ext_iff.mp l.2⟩

private lemma smul_one_conj_eq {n : ℕ} (g : Matrix.specialUnitaryGroup (Fin n) ℂ) (z : ℂ) :
    g.1 * (z • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (g⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ).1 = z • 1 := by
  have hg : g.1 * (g⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ).1 = 1 :=
    Subtype.ext_iff.mp (mul_inv_cancel g)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hg]

private lemma phiG32_det_eq
    (p : Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) :
    (circleSmulMatrix 3 (p.2.2 ^ 2) p.1.1).det =
      (circleSmulMatrix 2 (p.2.2 ^ 3) p.2.1.1).det := by
  rw [det_circleSmulMatrix, det_circleSmulMatrix, (Matrix.mem_specialUnitaryGroup_iff.mp p.1.2).2,
    (Matrix.mem_specialUnitaryGroup_iff.mp p.2.1.2).2, mul_one, mul_one, Circle.coe_pow,
    Circle.coe_pow]; ring

/-- Continuous homomorphism `Φ : SU(3) × SU(2) × U(1) → G_{3,2}`,
`(U, V, λ) ↦ (λ² U, λ³ V)`. -/
noncomputable def phiG32 :
    (Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) →ₜ*
      G32 where
  toFun p :=
    ⟨(⟨circleSmulMatrix 3 (p.2.2 ^ 2) p.1.1,
        circleSmulMatrix_mem_unitary _ (Matrix.specialUnitaryGroup_le_unitaryGroup p.1.2)⟩,
      ⟨circleSmulMatrix 2 (p.2.2 ^ 3) p.2.1.1,
        circleSmulMatrix_mem_unitary _ (Matrix.specialUnitaryGroup_le_unitaryGroup p.2.1.2)⟩),
      phiG32_det_eq p⟩
  map_one' := Subtype.ext (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
  map_mul' a b :=
    have h {n : ℕ} (k : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) :
        (((a.2.2 * b.2.2) ^ k : Circle) : ℂ) • (U * V) =
          (((a.2.2 ^ k : Circle) : ℂ) • U) * (((b.2.2 ^ k : Circle) : ℂ) • V) := by
      rw [mul_pow, Circle.coe_mul, smul_mul_smul_comm]
    Subtype.ext (Prod.ext (Subtype.ext (h 2 a.1.1 b.1.1)) (Subtype.ext (h 3 a.2.1.1 b.2.1.1)))
  continuous_toFun := Continuous.subtype_mk
    ((((continuous_subtype_val.comp ((continuous_snd.comp continuous_snd).pow 2)).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp ((continuous_snd.comp continuous_snd).pow 3)).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _))
    phiG32_det_eq

@[simp] theorem phiG32_apply_fst
    (p : Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) :
    ((phiG32 p).1.1 : Matrix (Fin 3) (Fin 3) ℂ) = ((p.2.2 ^ 2 : Circle) : ℂ) • p.1.1 := by rfl

@[simp] theorem phiG32_apply_snd
    (p : Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) :
    ((phiG32 p).1.2 : Matrix (Fin 2) (Fin 2) ℂ) = ((p.2.2 ^ 3 : Circle) : ℂ) • p.2.1.1 := by rfl

private lemma circle_inv_pow_mul {n : ℕ} (a b : Circle) (k : ℕ) :
    (((a⁻¹ ^ k : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((b⁻¹ ^ k : Circle) : ℂ) • 1) = (((a * b)⁻¹ ^ k : Circle) : ℂ) • 1 := by
  rw [mul_inv_rev, mul_comm b⁻¹ a⁻¹, mul_pow, Circle.coe_mul, smul_mul_smul_comm, one_mul]

/-- Embedded central subgroup `μ₆ = {(λ⁻² I₃, λ⁻³ I₂, λ) : λ⁶ = 1}` in
`SU(3) × SU(2) × U(1)`. -/
def mu6Subgroup :
    Subgroup (Matrix.specialUnitaryGroup (Fin 3) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) where
  carrier := {p | p.2.2 ^ 6 = 1 ∧
    p.1.1 = ((p.2.2⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    p.2.1.1 = ((p.2.2⁻¹ ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)}
  mul_mem' {a b} ha hb :=
    ⟨by change (a.2.2 * b.2.2) ^ 6 = 1; rw [mul_pow, ha.1, hb.1, mul_one],
     by change a.1.1 * b.1.1 = (((a.2.2 * b.2.2)⁻¹ ^ 2 : Circle) : ℂ) • 1
        rw [ha.2.1, hb.2.1, circle_inv_pow_mul],
     by change a.2.1.1 * b.2.1.1 = (((a.2.2 * b.2.2)⁻¹ ^ 3 : Circle) : ℂ) • 1
        rw [ha.2.2, hb.2.2, circle_inv_pow_mul]⟩
  one_mem' := ⟨by simp, by simp, by simp⟩
  inv_mem' {a} ha :=
    ⟨by change (a.2.2⁻¹) ^ 6 = 1; rw [inv_pow, ha.1, inv_one],
     by change (a.1⁻¹ : _).1 = ((a.2.2⁻¹⁻¹ ^ 2 : Circle) : ℂ) • 1
        rw [inv_inv]; exact su_inv_smul_one (by rw [← inv_pow]; exact ha.2.1),
     by change (a.2.1⁻¹ : _).1 = ((a.2.2⁻¹⁻¹ ^ 3 : Circle) : ℂ) • 1
        rw [inv_inv]; exact su_inv_smul_one (by rw [← inv_pow]; exact ha.2.2)⟩

@[simp] theorem mem_mu6Subgroup_iff
    (p : Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) :
    p ∈ mu6Subgroup ↔ p.2.2 ^ 6 = 1 ∧
      p.1.1 = ((p.2.2⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      p.2.1.1 = ((p.2.2⁻¹ ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

theorem mem_mu6Subgroup_iff_rootsOfUnity
    (p : Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) :
    p ∈ mu6Subgroup ↔ ∃ l : rootsOfUnity 6 Circle, p.2.2 = (l.1 : Circle) ∧
      p.1.1 = (((l.1 : Circle)⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      p.2.1.1 = (((l.1 : Circle)⁻¹ ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [mem_mu6Subgroup_iff, circle_pow_eq_one_iff_roots 6 p.2.2]
  exact ⟨fun ⟨⟨l, hl⟩, h⟩ => ⟨l, hl, by rwa [← hl]⟩, fun ⟨l, hl, h⟩ => ⟨⟨l, hl⟩, by rwa [hl]⟩⟩

instance instNormalMu6Subgroup : mu6Subgroup.Normal where
  conj_mem n hn g := by
    rcases (mem_mu6Subgroup_iff n).mp hn with ⟨h6, h1, h2⟩
    have hc : (g * n * g⁻¹).2.2 = n.2.2 := mul_inv_cancel_comm g.2.2 n.2.2
    refine (mem_mu6Subgroup_iff _).mpr ⟨by rw [hc, h6], ?_, ?_⟩
    · change g.1.1 * n.1.1 * (g.1⁻¹ : _).1 = _; rw [hc, h1, smul_one_conj_eq]
    · change g.2.1.1 * n.2.1.1 * (g.2.1⁻¹ : _).1 = _; rw [hc, h2, smul_one_conj_eq]

private lemma circle_smul_inv_cancel {n : ℕ} (z : Circle) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((z : ℂ) • (((z⁻¹ : Circle) : ℂ) • A)) = A := by
  rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]

theorem phiG32_surjective : Function.Surjective phiG32 := by
  rintro ⟨⟨A, B⟩, hdet⟩
  rcases Circle.exists_pow_nat_eq (unitaryDetCircle A) (by norm_num : (6 : ℕ) ≠ 0) with ⟨l, hl⟩
  have hlA : (l : ℂ) ^ 6 = A.1.det := congrArg Subtype.val hl
  refine ⟨(⟨circleSmulMatrix 3 (l ^ 2)⁻¹ A.1, su_lift_mem (z := l ^ 2)
      (by rw [Circle.coe_pow, ← pow_mul]; exact hlA)⟩,
    ⟨circleSmulMatrix 2 (l ^ 3)⁻¹ B.1, su_lift_mem (z := l ^ 3)
      (by rw [Circle.coe_pow, ← pow_mul]; exact hlA.trans hdet)⟩, l),
    Subtype.ext (Prod.ext (Subtype.ext (circle_smul_inv_cancel (l ^ 2) A.1))
      (Subtype.ext (circle_smul_inv_cancel (l ^ 3) B.1)))⟩

theorem phiG32_ker_eq_mu6 : (phiG32 : _ →* G32).ker = mu6Subgroup := by
  ext p; rw [MonoidHom.mem_ker, mem_mu6Subgroup_iff]; constructor
  · intro hp
    have h1 := (circleSmul_eq_one_iff (p.2.2 ^ 2) p.1).mp
      (by simpa using congrArg (fun x : G32 => (x.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) hp)
    have h2 := (circleSmul_eq_one_iff (p.2.2 ^ 3) p.2.1).mp
      (by simpa using congrArg (fun x : G32 => (x.1.2 : Matrix (Fin 2) (Fin 2) ℂ)) hp)
    exact ⟨by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact h1.1,
      by rw [inv_pow]; exact h1.2, by rw [inv_pow]; exact h2.2⟩
  · rintro ⟨_, hp1, hp2⟩; refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change ((p.2.2 ^ 2 : Circle) : ℂ) • p.1.1 = 1; rw [hp1, inv_pow, circle_smul_inv_cancel]
    · change ((p.2.2 ^ 3 : Circle) : ℂ) • p.2.1.1 = 1; rw [hp2, inv_pow, circle_smul_inv_cancel]

/-- Topological group isomorphism `(SU(3) × SU(2) × U(1)) ⧸ μ₆ ≃ₜ* G_{3,2}`. -/
noncomputable def G32_quotient_equiv :
    (Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) ⧸
      mu6Subgroup ≃ₜ* G32 :=
  quotientKerEquivOfEq phiG32 phiG32_surjective mu6Subgroup phiG32_ker_eq_mu6

end QuotientIso

/-! ### Central residue coordinates and rank-pair residue lattice -/

section ResidueLattice

/-- Rational representative `(a₁ + 3 * y₂) / 6` of the central residue `Q_{3,2}`. -/
def centralResidueRat (a₁ y₂ : ℤ) : ℚ := ((a₁ + 3 * y₂ : ℤ) : ℚ) / 6

theorem centralResidueRat_def (a₁ y₂ : ℤ) :
    centralResidueRat a₁ y₂ = ((a₁ + 3 * y₂ : ℤ) : ℚ) / 6 := by rfl

/-- Central residue coordinate `Q_{3,2} = A₁/6 + Y₂/2 = (A₁ + 3Y₂)/6 ∈ ℚ / ℤ`. -/
def centralResidue (A₁ : ZMod 6) (Y₂ : ZMod 2) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  QuotientAddGroup.mk (((((A₁.val : ℤ) + 3 * (Y₂.val : ℤ)) : ℤ) : ℚ) / 6)

private lemma zmod_val_eq_add_mul (n : ℕ) [NeZero n] (a : ℤ) :
    ∃ m : ℤ, ((a : ZMod n).val : ℤ) = a + n * m :=
  let ⟨m, hm⟩ := (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp :
    (n : ℤ) ∣ (((a : ZMod n).val : ℤ) - a))
  ⟨m, by linarith⟩

theorem centralResidue_mk_int (a₁ y₂ : ℤ) :
    centralResidue (a₁ : ZMod 6) (y₂ : ZMod 2) =
      QuotientAddGroup.mk (centralResidueRat a₁ y₂) := by
  rcases zmod_val_eq_add_mul 6 a₁ with ⟨m, hm⟩; rcases zmod_val_eq_add_mul 2 y₂ with ⟨n, hn⟩
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-(m + n), ?_⟩)
  have hm' : (((a₁ : ZMod 6).val : ℤ) : ℚ) = a₁ + 6 * m := by exact_mod_cast hm
  have hn' : (((y₂ : ZMod 2).val : ℤ) : ℚ) = y₂ + 2 * n := by exact_mod_cast hn
  simp only [centralResidueRat_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    zsmul_eq_mul, mul_one, hm', hn']; ring

theorem centralResidue_eq_sum (A₁ : ZMod 6) (Y₂ : ZMod 2) :
    centralResidue A₁ Y₂ =
      QuotientAddGroup.mk ((A₁.val : ℚ) / 6) + QuotientAddGroup.mk ((Y₂.val : ℚ) / 2) := by
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; congr 1; push_cast; ring

/-- Combined `μ₆`-lattice coordinate `Y₆ ≡ -2t + 3w (mod 6)`. -/
def residueCoordY6 (t : ZMod 3) (w : ZMod 2) : ZMod 6 :=
  -(2 : ZMod 6) * (t.val : ZMod 6) + (3 : ZMod 6) * (w.val : ZMod 6)

theorem residueCoordY6_def (t : ZMod 3) (w : ZMod 2) : residueCoordY6 t w =
    -(2 : ZMod 6) * (t.val : ZMod 6) + (3 : ZMod 6) * (w.val : ZMod 6) := by rfl

theorem residueCoordY6_mk (t w : ℤ) :
    residueCoordY6 (t : ZMod 3) (w : ZMod 2) = ((-2 * t + 3 * w : ℤ) : ZMod 6) := by
  rcases zmod_val_eq_add_mul 3 t with ⟨m, hm⟩; rcases zmod_val_eq_add_mul 2 w with ⟨n, hn⟩
  have hcast {x : ℤ} {c : ℤ} (h : x = c) : (x : ZMod 6) = (c : ZMod 6) := congrArg Int.cast h
  have hm' : ((t : ZMod 3).val : ZMod 6) = t + 3 * m := by simpa using hcast hm
  have hn' : ((w : ZMod 2).val : ZMod 6) = w + 2 * n := by simpa using hcast hn
  rw [residueCoordY6_def]; push_cast; rw [hm', hn']
  have hz6 : (6 : ZMod 6) = 0 := by decide
  linear_combination -(m : ZMod 6) * hz6 + (n : ZMod 6) * hz6

/-- Rational residue formula `Q_{3,2}(Y₆, k) = (Y₆ + 3k) / 6`. -/
def Q32 (Y₆ k : ℤ) : ℚ := ((Y₆ + 3 * k : ℤ) : ℚ) / 6
theorem Q32_def (Y₆ k : ℤ) : Q32 Y₆ k = ((Y₆ + 3 * k : ℤ) : ℚ) / 6 := by rfl

theorem centralResidue_residueCoordY6_eq_Q32 {t : ZMod 3} {w : ZMod 2} {Y₆ : ℤ}
    (hY : (Y₆ : ZMod 6) = residueCoordY6 t w) (k : ℤ) :
    centralResidue (residueCoordY6 t w) (k : ZMod 2) = QuotientAddGroup.mk (Q32 Y₆ k) := by
  rw [← hY, centralResidue_mk_int Y₆ k]; rfl

theorem residueCoordY6_zero_one :
    residueCoordY6 (0 : ZMod 3) (1 : ZMod 2) = (3 : ZMod 6) := by decide
theorem residueCoordY6_one_one :
    residueCoordY6 (1 : ZMod 3) (1 : ZMod 2) = (1 : ZMod 6) := by decide
theorem Q32_neg_three_one : Q32 (-3) 1 = 0 := by norm_num [Q32_def]
theorem Q32_neg_three_neg_one : Q32 (-3) (-1) = -1 := by norm_num [Q32_def]
theorem Q32_one_one : Q32 1 1 = 2 / 3 := by norm_num [Q32_def]
theorem Q32_one_neg_one : Q32 1 (-1) = -1 / 3 := by norm_num [Q32_def]

theorem Q32_neg_three_mod_one (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (QuotientAddGroup.mk (Q32 (-3) k) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
  rcases hk with rfl | rfl
  · rw [Q32_neg_three_one]; rfl
  · exact QuotientAddGroup.eq.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by rw [Q32_neg_three_neg_one]; norm_num⟩)

theorem Q32_one_mod_eq (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (QuotientAddGroup.mk (Q32 1 k) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
      QuotientAddGroup.mk (2 / 3 : ℚ) := by
  rcases hk with rfl | rfl
  · rw [Q32_one_one]
  · exact QuotientAddGroup.eq.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by rw [Q32_one_neg_one]; norm_num⟩)

end ResidueLattice

/-! ### Projection quotients of the rank pair -/

section ProjectionQuotients

/-- Continuous homomorphism `SU(n) × U(1) →ₜ* U(n)` given by `(S, λ) ↦ λ S`. -/
noncomputable def phiUn (n : ℕ) :
    (Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) →ₜ* Matrix.unitaryGroup (Fin n) ℂ where
  toFun p := ⟨circleSmulMatrix n p.2 p.1.1,
    circleSmulMatrix_mem_unitary _ (Matrix.specialUnitaryGroup_le_unitaryGroup p.1.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    change ((a.2 * b.2 : Circle) : ℂ) • (a.1.1 * b.1.1) = ((a.2 : ℂ) • a.1.1) * ((b.2 : ℂ) • b.1.1)
    rw [Circle.coe_mul, smul_mul_smul_comm])
  continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)) _

@[simp] theorem phiUn_apply (n : ℕ) (p : Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) :
    (phiUn n p : Matrix (Fin n) (Fin n) ℂ) = (p.2 : ℂ) • p.1.1 := by rfl

/-- Embedded central subgroup `μₙ = {(λ⁻¹ Iₙ, λ) : λⁿ = 1}` in `SU(n) × U(1)`. -/
def muNSubgroup (n : ℕ) : Subgroup (Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) where
  carrier := {p | p.2 ^ n = 1 ∧ p.1.1 = ((p.2⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)}
  mul_mem' {a b} ha hb :=
    ⟨by change (a.2 * b.2) ^ n = 1; rw [mul_pow, ha.1, hb.1, mul_one],
     by change a.1.1 * b.1.1 = (((a.2 * b.2)⁻¹ : Circle) : ℂ) • 1
        rw [ha.2, hb.2]; simpa [pow_one] using circle_inv_pow_mul (n := n) a.2 b.2 1⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' {a} ha := ⟨by change (a.2⁻¹) ^ n = 1; rw [inv_pow, ha.1, inv_one],
    by change (a.1⁻¹ : _).1 = ((a.2⁻¹⁻¹ : Circle) : ℂ) • 1
       rw [inv_inv]; exact su_inv_smul_one ha.2⟩

@[simp] theorem mem_muNSubgroup_iff (n : ℕ)
    (p : Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) :
    p ∈ muNSubgroup n ↔
      p.2 ^ n = 1 ∧ p.1.1 = ((p.2⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

theorem mem_muNSubgroup_iff_rootsOfUnity (n : ℕ)
    (p : Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) :
    p ∈ muNSubgroup n ↔ ∃ l : rootsOfUnity n Circle,
      p.2 = (l.1 : Circle) ∧ p.1.1 = (((l.1 : Circle)⁻¹ : Circle) : ℂ) • 1 := by
  rw [mem_muNSubgroup_iff, circle_pow_eq_one_iff_roots n p.2]
  exact ⟨fun ⟨⟨l, hl⟩, h⟩ => ⟨l, hl, by rwa [← hl]⟩, fun ⟨l, hl, h⟩ => ⟨⟨l, hl⟩, by rwa [hl]⟩⟩

instance instNormalMuNSubgroup (n : ℕ) : (muNSubgroup n).Normal where
  conj_mem m hm g := by
    rcases (mem_muNSubgroup_iff n m).mp hm with ⟨hn, h1⟩
    have hc : (g * m * g⁻¹).2 = m.2 := mul_inv_cancel_comm g.2 m.2
    refine (mem_muNSubgroup_iff n _).mpr ⟨by rw [hc, hn], ?_⟩
    change g.1.1 * m.1.1 * (g.1⁻¹ : _).1 = _; rw [hc, h1, smul_one_conj_eq]

theorem phiUn_surjective (n : ℕ) [NeZero n] : Function.Surjective (phiUn n) := fun A => by
  rcases Circle.exists_pow_nat_eq (unitaryDetCircle A) (NeZero.ne n) with ⟨l, hl⟩
  refine ⟨(⟨circleSmulMatrix n l⁻¹ A.1, su_lift_mem (congrArg Subtype.val hl)⟩, l),
    Subtype.ext (circle_smul_inv_cancel l A.1)⟩

theorem phiUn_ker_eq_muN (n : ℕ) :
    ((phiUn n : (Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) →*
      Matrix.unitaryGroup (Fin n) ℂ)).ker = muNSubgroup n := by
  ext p; rw [MonoidHom.mem_ker, mem_muNSubgroup_iff, ← circleSmul_eq_one_iff p.2 p.1]
  exact Subtype.ext_iff

/-- Topological group isomorphism `(SU(n) × U(1)) ⧸ μₙ ≃ₜ* U(n)` for `n ≠ 0`. -/
noncomputable def Un_quotient_equiv (n : ℕ) [NeZero n] :
    (Matrix.specialUnitaryGroup (Fin n) ℂ × Circle) ⧸ muNSubgroup n ≃ₜ*
      Matrix.unitaryGroup (Fin n) ℂ :=
  quotientKerEquivOfEq (phiUn n) (phiUn_surjective n) (muNSubgroup n) (phiUn_ker_eq_muN n)

/-- Topological group isomorphism `(SU(3) × U(1)) ⧸ μ₃ ≃ₜ* U(3)`. -/
noncomputable def U3_quotient_equiv :
    (Matrix.specialUnitaryGroup (Fin 3) ℂ × Circle) ⧸ muNSubgroup 3 ≃ₜ*
      Matrix.unitaryGroup (Fin 3) ℂ := Un_quotient_equiv 3

/-- Topological group isomorphism `(SU(2) × U(1)) ⧸ μ₂ ≃ₜ* U(2)`. -/
noncomputable def U2_quotient_equiv :
    (Matrix.specialUnitaryGroup (Fin 2) ℂ × Circle) ⧸ muNSubgroup 2 ≃ₜ*
      Matrix.unitaryGroup (Fin 2) ℂ := Un_quotient_equiv 2

/-- First continuous projection `G_{3,2} →ₜ* U(3)`. -/
def G32_fst : G32 →ₜ* Matrix.unitaryGroup (Fin 3) ℂ :=
  { toFun := fun p => p.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
    continuous_toFun := continuous_fst.comp continuous_subtype_val }

/-- Second continuous projection `G_{3,2} →ₜ* U(2)`. -/
def G32_snd : G32 →ₜ* Matrix.unitaryGroup (Fin 2) ℂ :=
  { toFun := fun p => p.1.2, map_one' := rfl, map_mul' := fun _ _ => rfl,
    continuous_toFun := continuous_snd.comp continuous_subtype_val }

@[simp] theorem G32_fst_apply (p : G32) : G32_fst p = p.1.1 := by rfl
@[simp] theorem G32_snd_apply (p : G32) : G32_snd p = p.1.2 := by rfl

theorem G32_proj_det_eq (p : G32) :
    (G32_fst p : Matrix (Fin 3) (Fin 3) ℂ).det =
      (G32_snd p : Matrix (Fin 2) (Fin 2) ℂ).det := p.2

end ProjectionQuotients

/-! ### Scalar image for `SU(3)`-types -/

section SU3ScalarImage

/-- Borel measurable space on `SU(3)` used locally for Haar averaging. -/
noncomputable local instance instMeasurableSpaceSU3 :
    MeasurableSpace (Matrix.specialUnitaryGroup (Fin 3) ℂ) := borel _
/-- Borel space instance matching `instMeasurableSpaceSU3`. -/
local instance instBorelSpaceSU3 : BorelSpace (Matrix.specialUnitaryGroup (Fin 3) ℂ) := ⟨rfl⟩

/-- Existence of an `SU(3)`-invariant positive-definite Hermitian inner product by Haar
averaging over compact `SU(3)`. -/
theorem su3_exists_invariant_hermitian_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    ∃ B : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ, (∀ u v, star (B u v) = B v u) ∧
      (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ (∀ g u v, B (π g u) (π g v) = B u v) := by
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let G := ContRepresentation.gramOperator π hπ
  refine ⟨
    { toFun := fun u => { toFun := fun v => ⟪v, G u⟫_ℂ
                          map_add' := fun v₁ v₂ => inner_add_left v₁ v₂ (G u)
                          map_smul' := fun c v => inner_smul_left v (G u) c }
      map_add' := fun u₁ u₂ => by ext v; simp [G, map_add, inner_add_right]
      map_smul' := fun c u => by ext v; simp [G, map_smul, inner_smul_right] },
    fun u v => by
      change star ⟪v, G u⟫_ℂ = ⟪u, G v⟫_ℂ; rw [Complex.star_def, inner_conj_symm]
      exact ContRepresentation.isSymmetric_gramOperator π hπ u v,
    fun v hv => by
      change 0 < RCLike.re ⟪v, (π.gramOperator hπ : W →ₗ[ℂ] W) v⟫_ℂ
      rw [← ContRepresentation.isSymmetric_gramOperator π hπ v v]
      exact ContRepresentation.re_inner_gramOperator_self_pos π hπ hv,
    fun g u v => ContRepresentation.inner_gramOperator_map_map π hπ g v u⟩

/-- Every finite-dimensional continuous complex representation of `SU(3)` is equivalent to a
unitary representation. -/
theorem su3_exists_isUnitary_congr {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W)
    (hπ : Continuous π) :
    ∃ e : W ≃L[ℂ] W, (ContinuousLinearEquiv.congr e π).IsUnitary :=
  ContRepresentation.exists_isUnitary_congr π hπ

/-- Every continuous finite-dimensional complex representation of `SU(3)` is semisimple. -/
theorem su3_isSemisimple_of_continuous {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [T2Space W] [IsTopologicalAddGroup W] [Module ℂ W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    π.toRepresentation.IsSemisimpleRepresentation :=
  have _ : IsNormableSpace ℂ W := isNormableSpace_of_finiteDimensional
  Representation.isSemisimpleRepresentation_of_continuous π.toRepresentation fun f v =>
    (LinearMap.continuous_of_finiteDimensional f).comp
      ((ContinuousLinearMap.apply ℂ W v).continuous.comp hπ)

/-- The trivial isotypic summand `W^{SU(3)} = {w : ∀ g, π g w = w}` as a subrepresentation. -/
noncomputable def su3TrivSubrep {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [Module ℂ W]
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) :
    Subrepresentation π.toRepresentation where
  toSubmodule := π.invariants
  apply_mem_toSubmodule g v hv h := by
    rw [ContRepresentation.mem_invariants] at hv
    rw [ContRepresentation.toRepresentation_apply, hv g, hv h]

@[simp] theorem toSubmodule_su3TrivSubrep {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [Module ℂ W]
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) :
    (su3TrivSubrep π).toSubmodule = π.invariants := by rfl

section NormedSU3

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The `SU(3)`-invariant complement `W' = ker(P_haar)` where `P_haar` is Haar averaging. -/
noncomputable def su3ComplSubrep
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    Subrepresentation π.toRepresentation where
  toSubmodule := LinearMap.ker (ContRepresentation.haarAverageMap π hπ : W →ₗ[ℂ] W)
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
    change ContRepresentation.haarAverageMap π hπ (π g v) = 0
    rw [ContRepresentation.haarAverageMap_comp_apply, hv]

omit [FiniteDimensional ℂ W] in
private lemma mem_su3ComplSubrep_ker
    {π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W} {hπ : Continuous π}
    {w : W} (hw : w ∈ (su3ComplSubrep π hπ).toSubmodule) :
    ContRepresentation.haarAverageMap π hπ w = 0 :=
  (LinearMap.mem_ker.mp hw : (ContRepresentation.haarAverageMap π hπ : W →ₗ[ℂ] W) w = 0)

/-- Direct-sum decomposition `W = W^{SU(3)} ⊕ W'` of subrepresentations. -/
theorem isCompl_su3Triv_su3Compl
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    IsCompl (su3TrivSubrep π) (su3ComplSubrep π hπ) := by
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  rw [← Subrepresentation.isCompl_toSubmodule, toSubmodule_su3TrivSubrep]
  exact (ContRepresentation.isProj_haarAverageMap π hπ).isCompl

/-- Product equivalence `W ≃ₗ[ℂ] W^{SU(3)} × W'` as `SU(3)`-representations. -/
noncomputable def su3Rep_equiv_triv_prod_compl
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    π.toRepresentation.Equiv
      ((su3TrivSubrep π).toRepresentation.prod (su3ComplSubrep π hπ).toRepresentation) :=
  Subrepresentation.equivProdOfIsCompl (isCompl_su3Triv_su3Compl π hπ)

theorem su3Compl_invariants_eq_bot
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    (su3ComplSubrep π hπ).toRepresentation.invariants = ⊥ := by
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  rw [eq_bot_iff]; rintro ⟨w, hw⟩ hinv; rw [Representation.mem_invariants] at hinv
  exact Subtype.ext ((ContRepresentation.haarAverageMap_id π hπ
    (fun g => congrArg Subtype.val (hinv g))).symm.trans (mem_su3ComplSubrep_ker hw))

/-- The invariant complement `W'` has no nonzero trivial subrepresentation. -/
theorem su3Compl_no_trivial_subrep
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π)
    (S : Subrepresentation (su3ComplSubrep π hπ).toRepresentation)
    (hS : S.toRepresentation.IsTrivial) : S = ⊥ := by
  rw [← le_bot_iff, ← Subrepresentation.toSubmodule_le_toSubmodule,
    Subrepresentation.toSubmodule_bot]
  intro x hx; rw [← su3Compl_invariants_eq_bot π hπ]
  exact fun g => congrArg Subtype.val
    (by have _ := hS; exact Representation.isTrivial_apply S.toRepresentation g ⟨x, hx⟩)

private lemma intertwining_trivial_comp_haarAverageMap
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π)
    (f : Representation.IntertwiningMap π.toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) (v : W) :
    f (ContRepresentation.haarAverageMap π hπ v) = f v := by
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let F : W →L[ℂ] ℂ := f.toLinearMap.toContinuousLinearMap
  have hint : MeasureTheory.Integrable (fun g => π g v)
      (TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin 3) ℂ)) :=
    ((ContinuousLinearMap.apply ℂ W v).continuous.comp hπ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcongr : (fun g => F (π g v)) = fun _ => F v := by
    ext g; have hfg := LinearMap.congr_fun (f.isIntertwining' g) v
    dsimp only [LinearMap.comp_apply] at hfg
    rw [ContRepresentation.toRepresentation_apply, Representation.trivial_apply] at hfg; exact hfg
  change F (ContRepresentation.haarAverageMap π hπ v) = F v
  rw [ContRepresentation.haarAverageMap_apply, ← ContinuousLinearMap.integral_comp_comm F hint,
    hcongr]; simp

/-- Every `SU(3)`-equivariant linear map from the complement `W'` to `ℂ` is zero. -/
theorem su3Compl_hom_trivial_subsingleton
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    Subsingleton (Representation.IntertwiningMap (su3ComplSubrep π hπ).toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) := by
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let P := ContRepresentation.haarAverageMap π hπ
  let q : W →ₗ[ℂ] (su3ComplSubrep π hπ).toSubmodule :=
    (LinearMap.id - (P : W →ₗ[ℂ] W)).codRestrict _ fun v => by
      change v - P v ∈ LinearMap.ker (P : W →ₗ[ℂ] W)
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      change P v - (P.comp P) v = 0; rw [ContRepresentation.haarAverageMap_comp_self, sub_self]
  have hzero (f : Representation.IntertwiningMap (su3ComplSubrep π hπ).toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ))
      (w : (su3ComplSubrep π hπ).toSubmodule) : f w = 0 := by
    let F : Representation.IntertwiningMap π.toRepresentation
        (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ) :=
      { toLinearMap := f.toLinearMap.comp q
        isIntertwining' := fun g => LinearMap.ext fun v => by
          have hqg : q (π g v) = (su3ComplSubrep π hπ).toRepresentation g (q v) := Subtype.ext (by
            change π g v - P (π g v) = π g (v - P v)
            rw [ContRepresentation.haarAverageMap_comp_apply, map_sub,
              ContRepresentation.comp_haarAverageMap_apply])
          dsimp only [LinearMap.comp_apply]; rw [ContRepresentation.toRepresentation_apply, hqg]
          exact LinearMap.congr_fun (f.isIntertwining' g) (q v) }
    have hw0 : P w.1 = 0 := mem_su3ComplSubrep_ker w.2
    have hwq : q w.1 = w := Subtype.ext (by change w.1 - P w.1 = w.1; rw [hw0, sub_zero])
    have hF := intertwining_trivial_comp_haarAverageMap π hπ F w.1
    change F (P w.1) = f (q w.1) at hF; rw [hw0, map_zero, hwq] at hF; exact hF.symm
  exact ⟨fun f₁ f₂ => Representation.IntertwiningMap.ext (LinearMap.ext fun w =>
    (hzero f₁ w).trans (hzero f₂ w).symm)⟩

/-- Equivalence `Hom_{SU(3)}(W, ℂ) ≃ₗ[ℂ] (W^{SU(3)})*` identifying scalar images with dual
functionals on the trivial summand. -/
noncomputable def su3_hom_trivial_equiv_dual
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    Representation.IntertwiningMap π.toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ) ≃ₗ[ℂ]
      Module.Dual ℂ π.invariants where
  toFun f := f.toLinearMap.comp π.invariants.subtype
  invFun φ :=
    { toLinearMap := φ.comp ((ContRepresentation.haarAverageMap π hπ : W →ₗ[ℂ] W).codRestrict
        π.invariants (ContRepresentation.haarAverageMap_invariant π hπ))
      isIntertwining' := fun g => LinearMap.ext fun v => by
        simpa [ContRepresentation.toRepresentation_apply, Representation.trivial_apply] using
          congrArg φ (Subtype.ext (ContRepresentation.haarAverageMap_comp_apply π hπ g v)) }
  left_inv f := Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
    intertwining_trivial_comp_haarAverageMap π hπ f v)
  right_inv φ := LinearMap.ext fun v => by
    have _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    exact congrArg φ (Subtype.ext (ContRepresentation.haarAverageMap_id π hπ v.2))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem mem_su3ComplSubrep_iff
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π)
    (w : W) :
    w ∈ (su3ComplSubrep π hπ).toSubmodule ↔
      ∀ f : Representation.IntertwiningMap π.toRepresentation
        (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ), f w = 0 := by
  refine ⟨fun hw f => by
      rw [← intertwining_trivial_comp_haarAverageMap π hπ f w, mem_su3ComplSubrep_ker hw, map_zero],
    fun h => ?_⟩
  change ContRepresentation.haarAverageMap π hπ w = 0; by_contra hne
  rcases Module.Projective.exists_dual_ne_zero ℂ (V := π.invariants)
    (fun h0 => hne (congrArg Subtype.val h0) :
      (⟨ContRepresentation.haarAverageMap π hπ w,
        ContRepresentation.haarAverageMap_invariant π hπ w⟩ : π.invariants) ≠ 0) with ⟨φ, hφ⟩
  exact hφ (h ((su3_hom_trivial_equiv_dual π hπ).symm φ))

theorem su3_hom_trivial_finrank
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    Module.finrank ℂ (Representation.IntertwiningMap π.toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) =
      Module.finrank ℂ π.invariants := by
  rw [(su3_hom_trivial_equiv_dual π hπ).finrank_eq, Subspace.dual_finrank_eq]

theorem su3_hom_trivial_nontrivial_iff
    (π : ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W) (hπ : Continuous π) :
    Nontrivial (Representation.IntertwiningMap π.toRepresentation
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) ↔
      π.invariants ≠ ⊥ := by
  rw [(su3_hom_trivial_equiv_dual π hπ).toEquiv.nontrivial_congr, Module.nontrivial_dual_iff,
    Submodule.nontrivial_iff_ne_bot]

end NormedSU3

/-- By Schur's lemma, every `SU(3)`-equivariant linear map from an irreducible nontrivial
`SU(3)`-representation to `ℂ` vanishes identically. -/
theorem su3_hom_trivial_eq_zero_of_isIrreducible {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) W)
    (hIrr : ρ.IsIrreducible) (hNontriv : ∃ g w, ρ g w ≠ w) :
    Subsingleton (Representation.IntertwiningMap ρ
      (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) :=
  ⟨fun f₁ f₂ =>
    have hz (f : Representation.IntertwiningMap ρ
        (Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ)) : f = 0 :=
      (hIrr.injective_or_eq_zero f).resolve_left fun hinj =>
        let ⟨g, w, hgw⟩ := hNontriv
        hgw (hinj (by simpa [Representation.trivial_apply] using
          LinearMap.congr_fun (f.isIntertwining' g) w))
    (hz f₁).trans (hz f₂).symm⟩

/-- Infinitesimal determinant identity on `su(3)`: `d/dt|_{t=0} det(I + t X) = tr X = 0`. -/
theorem su3_hasDerivAt_det_one_add_smul_eq_zero (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : Xᴴ = -X ∧ X.trace = 0) :
    HasDerivAt (fun t : ℝ => (1 + (t : ℂ) • X).det) 0 0 := by
  simpa [hX.2] using (Matrix.hasDerivAt_det_one_add_smul X).comp_ofReal

end SU3ScalarImage

end

end Papers.arxiv_2606_26129

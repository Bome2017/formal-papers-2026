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

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2606_26129.Defs
public import TauCeti.RepresentationTheory.SU2.SymmetricPower

import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.Complex.RealForm
import TauCeti.LinearAlgebra.SymmetricPower.Lift
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.SU2.Irreducible

/-!
# Local Positive Frame, Representation Dictionary, and Cartan Split

Formalizes Section 2 of *Universal Hermitian Projective Calculus for CH2*:
- Orthogonal splitting `V = L_x ⊕ E_x` at `z ∈ V_-`, positive definiteness of `h|_{E_x}`,
  adapted orthonormal frames, and `U(E_x) ≃* U(2)`, `SU(E_x) ≃* SU(2)`.
- Irreducible `SU(2)` and `SU(E_x)` representations (`ℂ²`, `sl₂(ℂ)`, `ℂ`) with dimensions
  (`finrank_su2FundamentalRep`, `finrank_su2AdjointRep`, `finrank_su2TrivialRep`), and
  `ℂ ⊗[ℝ] su(2) ≃ₗ⁅ℂ⁆ sl₂(ℂ)`.
- Real Lie algebra `su(V, h)`, Cartan decomposition `su(V, h) = k_x ⊕ p_x`, bracket relations,
  `k_x ≃ₗ⁅ℝ⁆ u(2)`, adapted block form, and `p_x ≃ₗ[ℝ] Hom_ℂ(L_x, E_x)`.
-/

namespace Papers.arxiv_2606_26129

public section

open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Local positive frame and unitary frame groups -/

section LocalFrame

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The complex negative line `L_x = ℂ z` spanned by a representative vector `z`. -/
def negLine (z : V) : Submodule ℂ V := Submodule.span ℂ {z}
theorem negLine_def (z : V) : negLine z = Submodule.span ℂ {z} := by rfl

@[simp] theorem mem_negLine_iff (z w : V) : w ∈ negLine z ↔ ∃ c : ℂ, c • z = w := by
  simp [negLine_def, Submodule.mem_span_singleton]

/-- The local positive frame `E_x = L_x⊥ = {w : h(w, z) = 0}` at `z`. -/
noncomputable def posFrame (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : Submodule ℂ V := hermOrth h z
theorem posFrame_def (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : posFrame h z = hermOrth h z := by rfl

@[simp] theorem mem_posFrame_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z w : V) :
    w ∈ posFrame h z ↔ h w z = 0 := by rw [posFrame_def, mem_hermOrth_iff]

/-- On an interior point `z ∈ V_-`, `h` restricted to `posFrame h z` is positive definite. -/
theorem posFrame_pos_def {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) {w : V} (hw : w ∈ posFrame h z) (hw0 : w ≠ 0) : w ∈ VPos h :=
  hh.pos_of_mem_hermOrth_neg hz hw0 ((mem_posFrame_iff h z w).mp hw)

theorem posFrame_self_re_pos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) {w : posFrame h z} (hw : w ≠ 0) : 0 < (h w w).re :=
  (mem_VPos_iff h w).mp (posFrame_pos_def hh hz w.2 (Subtype.coe_ne_coe.mpr hw))

/-- Orthogonal splitting `V = L_x ⊕ E_x` at an interior point `z ∈ V_-`. -/
theorem isCompl_negLine_posFrame {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V}
    (hz : z ∈ VNeg h) : IsCompl (negLine z) (posFrame h z) := by
  have hzz : h z z ≠ 0 := self_ne_zero_of_mem_VNeg hz
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun w hw => ?_, eq_top_iff.mpr fun v _ => ?_⟩
  · rcases (mem_negLine_iff z w).mp hw.1 with ⟨c, rfl⟩
    have hcz : c * h z z = 0 := by simpa using (mem_posFrame_iff h z (c • z)).mp hw.2
    simp [(mul_eq_zero.mp hcz).resolve_right hzz]
  · have hw : v - (h v z / h z z) • z ∈ posFrame h z := by
      rw [mem_posFrame_iff]; simp [div_mul_cancel₀ _ hzz]
    simpa only [add_sub_cancel] using
      Submodule.add_mem_sup ((mem_negLine_iff z ((h v z / h z z) • z)).mpr ⟨_, rfl⟩) hw

theorem finrank_negLine {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNeg h) :
    Module.finrank ℂ (negLine z) = 1 := finrank_span_singleton (ne_zero_of_mem_VNeg hz)

theorem finiteDimensional_posFrame {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) (z : V) :
    FiniteDimensional ℂ (posFrame h z) :=
  let _ : FiniteDimensional ℂ V := hh.finiteDimensional; inferInstance

theorem finrank_posFrame {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : Module.finrank ℂ (posFrame h z) = 2 := by
  have := hh.finiteDimensional; have hc := isCompl_negLine_posFrame hz
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (negLine z) (posFrame h z)
  rw [hc.codisjoint.eq_top, hc.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
    hh.finrank_eq_three, finrank_negLine hz] at hadd; omega

private lemma h_real_smul_sq {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (r : ℝ) (v : V) : h (r • v) (r • v) = ((r * r * (h v v).re : ℝ) : ℂ) := by
  rw [← Complex.coe_smul, LinearMap.map_smul h, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul,
    smul_eq_mul, Complex.conj_ofReal]
  conv_lhs => rw [hh.self_eq_ofReal v]
  push_cast; ring

private noncomputable def posFrameUnitVec {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V}
    (v : posFrame h z) : posFrame h z := ((Real.sqrt (h (v : V) v).re)⁻¹ : ℝ) • v

private lemma posFrameUnitVec_self {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) {v : posFrame h z} (hv : v ≠ 0) :
    h (posFrameUnitVec v : V) (posFrameUnitVec v) = 1 := by
  have hpos : 0 < (h (v : V) v).re := posFrame_self_re_pos hh hz hv
  let r : ℝ := Real.sqrt (h (v : V) v).re; have hr : 0 < r := Real.sqrt_pos.mpr hpos
  change h (r⁻¹ • (v : V)) (r⁻¹ • (v : V)) = 1
  rw [h_real_smul_sq hh.isHermitian r⁻¹ v, ← Real.mul_self_sqrt (le_of_lt hpos)]
  have h1 : r⁻¹ * r⁻¹ * (r * r) = 1 := by field_simp [hr.ne']
  rw [h1, Complex.ofReal_one]

private noncomputable def posFramePair {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) : Fin 2 → posFrame h z :=
  let _ := finiteDimensional_posFrame hh z
  let b0 := Module.finBasisOfFinrankEq ℂ (posFrame h z) (finrank_posFrame hh hz)
  let e0 := posFrameUnitVec (b0 0)
  ![e0, posFrameUnitVec (b0 1 - h (b0 1 : V) e0 • e0)]

private lemma posFramePair_gram {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (i j : Fin 2) :
    h (posFramePair hh hz i) (posFramePair hh hz j) = if i = j then 1 else 0 := by
  let _ := finiteDimensional_posFrame hh z
  let b0 := Module.finBasisOfFinrankEq ℂ (posFrame h z) (finrank_posFrame hh hz)
  let e0 := posFrameUnitVec (b0 0); let v1 := b0 1 - h (b0 1 : V) e0 • e0
  have hv1_ne : v1 ≠ 0 := fun h0 => by
    have hr1 := congrArg (fun u => b0.repr u 1) h0
    have he01 : b0.repr e0 1 = 0 := by
      simp [e0, posFrameUnitVec, ← Complex.coe_smul, b0.repr_self]
    simp [v1, he01] at hr1
  have he0 : h (e0 : V) e0 = 1 := posFrameUnitVec_self hh hz (b0.ne_zero 0)
  have hv1_orth : h (v1 : V) e0 = 0 := by simp [v1, he0]
  have he1 : h (posFrameUnitVec v1 : V) (posFrameUnitVec v1) = 1 :=
    posFrameUnitVec_self hh hz hv1_ne
  have he1_e0 : h (posFrameUnitVec v1 : V) e0 = 0 := by
    simp [posFrameUnitVec, ← Complex.coe_smul, hv1_orth]
  have he0_e1 : h (e0 : V) (posFrameUnitVec v1) = 0 := hh.isHermitian.eq_zero_comm.mp he1_e0
  fin_cases i <;> fin_cases j <;> dsimp only [posFramePair]
  exacts [he0, he0_e1, he1_e0, he1]

/-- An explicit `h`-orthonormal basis of the positive frame `E_x` at an interior point `z`. -/
noncomputable def posFrameBasis {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : Module.Basis (Fin 2) ℂ (posFrame h z) :=
  have hli : LinearIndependent ℂ (posFramePair hh hz) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have happ := congrArg (fun w => h w (posFramePair hh hz i)) (congrArg Subtype.val hc)
    fin_cases i <;> simpa [Fin.sum_univ_two, posFramePair_gram hh hz] using happ
  basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_posFrame hh hz])

theorem posFrameBasis_orthonormal {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (i j : Fin 2) :
    h (posFrameBasis hh hz i) (posFrameBasis hh hz j) = if i = j then 1 else 0 := by
  dsimp only [posFrameBasis]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact posFramePair_gram hh hz i j

private lemma apply_in_posFrameBasis {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) (u v : posFrame h z) :
    h u v = (posFrameBasis hh hz).repr u 0 * star ((posFrameBasis hh hz).repr v 0) +
      (posFrameBasis hh hz).repr u 1 * star ((posFrameBasis hh hz).repr v 1) := by
  conv_lhs => rw [← (posFrameBasis hh hz).sum_repr u, ← (posFrameBasis hh hz).sum_repr v,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [posFrameBasis_orthonormal hh hz]

/-- Identification `E_x ≃ₗ[ℂ] ℂ²` sending `h|_{E_x}` to the standard Hermitian inner product. -/
noncomputable def posFrame_equiv_fin2 {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : posFrame h z ≃ₗ[ℂ] (Fin 2 → ℂ) := (posFrameBasis hh hz).equivFun

@[simp] theorem posFrame_equiv_fin2_apply {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) (u : posFrame h z) :
    posFrame_equiv_fin2 hh hz u = ⇑((posFrameBasis hh hz).repr u) := by rfl

theorem posFrame_equiv_fin2_preserves {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (u v : posFrame h z) :
    posFrame_equiv_fin2 hh hz u 0 * star (posFrame_equiv_fin2 hh hz v 0) +
      posFrame_equiv_fin2 hh hz u 1 * star (posFrame_equiv_fin2 hh hz v 1) = h u v :=
  (apply_in_posFrameBasis hh hz u v).symm

/-- Unit negative vector `e₀ = (-(h z z).re)^(-1/2) • z` spanning `L_x` with `h(e₀, e₀) = -1`. -/
noncomputable def negLineUnitVec {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (z : V) : V :=
  ((Real.sqrt (-(h z z).re))⁻¹ : ℝ) • z

theorem negLineUnitVec_mem {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} :
    negLineUnitVec (h := h) z ∈ negLine z :=
  (mem_negLine_iff z _).mpr ⟨((Real.sqrt (-(h z z).re))⁻¹ : ℝ), Complex.coe_smul _ _⟩

theorem negLineUnitVec_self {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {z : V}
    (hz : z ∈ VNeg h) : h (negLineUnitVec (h := h) z) (negLineUnitVec (h := h) z) = -1 := by
  have hneg : 0 < -(h z z).re := neg_pos.mpr ((mem_VNeg_iff h z).mp hz)
  let r : ℝ := Real.sqrt (-(h z z).re); have hr : 0 < r := Real.sqrt_pos.mpr hneg
  have hzz : (h z z).re = -(r * r) := by linarith [Real.mul_self_sqrt (le_of_lt hneg)]
  change h (r⁻¹ • z) (r⁻¹ • z) = -1; rw [h_real_smul_sq hh r⁻¹ z, hzz]
  have h1 : r⁻¹ * r⁻¹ * -(r * r) = -1 := by field_simp [hr.ne']
  rw [h1, Complex.ofReal_neg, Complex.ofReal_one]

private lemma z_eq_sqrt_negLineUnitVec {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNeg h) :
    z = (Real.sqrt (-(h z z).re) : ℂ) • negLineUnitVec (h := h) z := by
  have hr : (Real.sqrt (-(h z z).re) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (neg_pos.mpr ((mem_VNeg_iff h z).mp hz))).ne'
  change z = _ • (((Real.sqrt (-(h z z).re))⁻¹ : ℝ) • z)
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr, one_smul]

/-- Adapted `h`-orthonormal basis of `V = L_x ⊕ E_x` with Gram matrix `diag(-1, 1, 1)`. -/
noncomputable def adaptedFrameBasis {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : Module.Basis (Fin 3) ℂ V :=
  have hc := isCompl_negLine_posFrame hz
  have hne : negLineUnitVec (h := h) z ≠ 0 := fun h0 => by
    have h1 := negLineUnitVec_self hh.isHermitian hz; rw [h0] at h1; simp at h1
  Module.Basis.mkFinCons (negLineUnitVec (h := h) z) (posFrameBasis hh hz)
    (fun c x hx hsum => (smul_eq_zero.mp ((Submodule.disjoint_def.mp hc.disjoint) _
      ((negLine z).smul_mem c negLineUnitVec_mem)
      (by rw [eq_neg_of_add_eq_zero_left hsum]
          exact (posFrame h z).neg_mem hx))).resolve_right hne)
    (fun v => by
      rcases Submodule.mem_sup.mp (by rw [hc.codisjoint.eq_top]; trivial :
        v ∈ negLine z ⊔ posFrame h z) with ⟨u, hu, w, hw, rfl⟩
      rcases (mem_negLine_iff z u).mp hu with ⟨a, rfl⟩
      refine ⟨-(a * (Real.sqrt (-(h z z).re) : ℂ)), ?_⟩
      have hz1 : a • z = (a * (Real.sqrt (-(h z z).re) : ℂ)) • negLineUnitVec (h := h) z := by
        nth_rw 1 [z_eq_sqrt_negLineUnitVec (h := h) hz]; rw [smul_smul]
      rwa [hz1, add_right_comm, ← add_smul, add_neg_cancel, zero_smul, zero_add])

theorem adaptedFrameBasis_gram {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (i j : Fin 3) :
    h (adaptedFrameBasis hh hz i) (adaptedFrameBasis hh hz j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  have hcoe : (adaptedFrameBasis hh hz : Fin 3 → V) =
      Fin.cons (negLineUnitVec (h := h) z) (Subtype.val ∘ posFrameBasis hh hz) := by
    dsimp only [adaptedFrameBasis]; exact Module.Basis.coe_mkFinCons _ _ _ _
  have he0_orth (k : Fin 2) : h (posFrameBasis hh hz k : V) (negLineUnitVec (h := h) z) = 0 := by
    change h _ (((Real.sqrt (-(h z z).re))⁻¹ : ℝ) • z) = 0
    rw [← Complex.coe_smul, map_smulₛₗ, smul_eq_mul,
      (mem_posFrame_iff h z _).mp (posFrameBasis hh hz k).2, mul_zero]
  have h0_orth (k : Fin 2) := (hh.isHermitian.eq_zero_comm).mp (he0_orth k)
  induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => simp [hcoe, negLineUnitVec_self hh.isHermitian hz]
    | succ j => simp [hcoe, h0_orth, (Fin.succ_ne_zero j).symm]
  | succ i => induction j using Fin.cases with
    | zero => simp [hcoe, he0_orth, Fin.succ_ne_zero]
    | succ j => simp [hcoe, posFrameBasis_orthonormal hh hz, Fin.succ_ne_zero]

/-- The local frame unitary group `U(E_x)` preserving `h|_{E_x}`. -/
noncomputable def localUnitaryGroup (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    Subgroup (posFrame h z ≃ₗ[ℂ] posFrame h z) where
  carrier := {g | ∀ u v : posFrame h z, h (g u) (g v) = h u v}
  mul_mem' {a b} ha hb u v := by change h (a (b u)) (a (b v)) = h u v; rw [ha, hb]
  one_mem' _ _ := rfl
  inv_mem' {a} ha u v := by
    change h (a.symm u) (a.symm v) = h u v; simpa using (ha (a.symm u) (a.symm v)).symm

theorem localUnitaryGroup_def (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    (localUnitaryGroup h z : Set (posFrame h z ≃ₗ[ℂ] posFrame h z)) =
      {g | ∀ u v : posFrame h z, h (g u) (g v) = h u v} := by rfl

@[simp] theorem mem_localUnitaryGroup_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V)
    (g : posFrame h z ≃ₗ[ℂ] posFrame h z) :
    g ∈ localUnitaryGroup h z ↔ ∀ u v : posFrame h z, h (g u) (g v) = h u v := by rfl

/-- The local frame special unitary group `SU(E_x)` preserving `h|_{E_x}` with determinant `1`. -/
noncomputable def localSpecialUnitaryGroup (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    Subgroup (posFrame h z ≃ₗ[ℂ] posFrame h z) where
  carrier := {g | g ∈ localUnitaryGroup h z ∧ LinearMap.det g.toLinearMap = 1}
  mul_mem' {a b} ha hb := ⟨(localUnitaryGroup h z).mul_mem ha.1 hb.1, by
    change LinearMap.det (a.toLinearMap * b.toLinearMap) = 1
    rw [map_mul, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨(localUnitaryGroup h z).one_mem, LinearMap.det_id⟩
  inv_mem' {a} ha := ⟨(localUnitaryGroup h z).inv_mem ha.1, by
    have hdet := congrArg LinearMap.det (by ext u; simp : a.symm.toLinearMap * a.toLinearMap = 1)
    change LinearMap.det a.symm.toLinearMap = 1; simpa [map_mul, map_one, ha.2] using hdet⟩

theorem localSpecialUnitaryGroup_def (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    (localSpecialUnitaryGroup h z : Set (posFrame h z ≃ₗ[ℂ] posFrame h z)) =
      {g | g ∈ localUnitaryGroup h z ∧ LinearMap.det g.toLinearMap = 1} := by rfl

@[simp] theorem mem_localSpecialUnitaryGroup_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V)
    (g : posFrame h z ≃ₗ[ℂ] posFrame h z) : g ∈ localSpecialUnitaryGroup h z ↔
      g ∈ localUnitaryGroup h z ∧ LinearMap.det g.toLinearMap = 1 := by rfl

private lemma mem_unitaryGroup_toMatrix_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) (g : posFrame h z ≃ₗ[ℂ] posFrame h z) :
    LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz) g.toLinearMap ∈
      Matrix.unitaryGroup (Fin 2) ℂ ↔ g ∈ localUnitaryGroup h z := by
  let b := posFrameBasis hh hz; let M := LinearMap.toMatrixAlgEquiv b g.toLinearMap
  have hM (i j : Fin 2) : (star M * M) j i = h (g (b i)) (g (b j)) := by
    rw [apply_in_posFrameBasis hh hz]
    simp [b, M, Matrix.mul_apply, Fin.sum_univ_two, LinearMap.toMatrixAlgEquiv_apply, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff']; constructor
  · intro hstar u v
    have hij (i j : Fin 2) : h (g (b i)) (g (b j)) = h (b i) (b j) := by
      rw [← hM, hstar, posFrameBasis_orthonormal hh hz]; fin_cases i <;> fin_cases j <;> simp
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, map_smulₛₗ, hij]
  · intro hg; ext j i; rw [hM, hg (b i) (b j), posFrameBasis_orthonormal hh hz]
    fin_cases i <;> fin_cases j <;> simp

/-- Group isomorphism `U(E_x) ≃* U(2)` induced by an orthonormal frame on `E_x`. -/
noncomputable def localUnitaryGroup_equiv_U2 {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) : localUnitaryGroup h z ≃* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz) g.1.toLinearMap,
    (mem_unitaryGroup_toMatrix_iff hh hz g.1).mpr g.2⟩
  invFun A :=
    let b := posFrameBasis hh hz; let ϕ := (LinearMap.toMatrixAlgEquiv b).symm
    let e := LinearEquiv.ofLinearMap (ϕ A.1) (ϕ (star A.1))
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Matrix.mem_unitaryGroup_iff.mp A.2, map_one]
          rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp A.2, map_one]
          rfl)
    ⟨e, (mem_unitaryGroup_toMatrix_iff hh hz e).mp (by
      change LinearMap.toMatrixAlgEquiv b (ϕ A.1) ∈ _; simp [ϕ])⟩
  left_inv g := Subtype.ext (LinearEquiv.ext fun v => LinearMap.congr_fun
    ((LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz)).symm_apply_apply g.1.toLinearMap) v)
  right_inv A := Subtype.ext
    ((LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz)).apply_symm_apply A.1)
  map_mul' g₁ g₂ := Subtype.ext (by
    change LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz)
      (g₁.1.toLinearMap * g₂.1.toLinearMap) = _
    rw [map_mul]; rfl)

@[simp] theorem localUnitaryGroup_equiv_U2_apply {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) (g : localUnitaryGroup h z) :
    (localUnitaryGroup_equiv_U2 hh hz g : Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz) g.1.toLinearMap := by rfl

/-- Group isomorphism `SU(E_x) ≃* SU(2)` induced by an orthonormal frame on `E_x`. -/
noncomputable def localSpecialUnitaryGroup_equiv_SU2 {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z : V} (hz : z ∈ VNeg h) :
    localSpecialUnitaryGroup h z ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun g := ⟨(localUnitaryGroup_equiv_U2 hh hz ⟨g.1, g.2.1⟩).1,
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(localUnitaryGroup_equiv_U2 hh hz ⟨g.1, g.2.1⟩).2, by
      change (LinearMap.toMatrix (posFrameBasis hh hz) (posFrameBasis hh hz)
        g.1.toLinearMap).det = 1
      rw [LinearMap.det_toMatrix, g.2.2]⟩⟩
  invFun A :=
    let u := (localUnitaryGroup_equiv_U2 hh hz).symm
      ⟨A.1, Matrix.specialUnitaryGroup_le_unitaryGroup A.2⟩
    ⟨u.1, ⟨u.2, by
      have hg : LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz) u.1.toLinearMap = A.1 :=
        congrArg Subtype.val ((localUnitaryGroup_equiv_U2 hh hz).apply_symm_apply _)
      rw [← LinearMap.det_toMatrix (posFrameBasis hh hz)]
      exact (congrArg Matrix.det hg).trans (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2⟩⟩
  left_inv g := Subtype.ext (congrArg (Subtype.val : localUnitaryGroup h z → _)
    ((localUnitaryGroup_equiv_U2 hh hz).symm_apply_apply ⟨g.1, g.2.1⟩))
  right_inv A := Subtype.ext (congrArg (Subtype.val : Matrix.unitaryGroup (Fin 2) ℂ → _)
    ((localUnitaryGroup_equiv_U2 hh hz).apply_symm_apply _))
  map_mul' g₁ g₂ := Subtype.ext (congrArg (Subtype.val : Matrix.unitaryGroup (Fin 2) ℂ → _)
    ((localUnitaryGroup_equiv_U2 hh hz).map_mul ⟨g₁.1, g₁.2.1⟩ ⟨g₂.1, g₂.2.1⟩))

@[simp] theorem localSpecialUnitaryGroup_equiv_SU2_apply {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z : V} (hz : z ∈ VNeg h) (g : localSpecialUnitaryGroup h z) :
    (localSpecialUnitaryGroup_equiv_SU2 hh hz g : Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.toMatrixAlgEquiv (posFrameBasis hh hz) g.1.toLinearMap := by rfl

end LocalFrame

/-! ### Local frame representation dictionary and `su(2)` complexification -/

section RepDictionary

private lemma real_smul_conjTranspose {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (r • A)ᴴ = (r : ℂ) • Aᴴ := by ext i j; simp [← Complex.coe_smul]

/-- Real Lie algebra `u(n)` of skew-Hermitian `n × n` complex matrices. -/
def uMatrixLieAlg (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A : Matrix (Fin n) (Fin n) ℂ | Aᴴ = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᴴ = -(A + B)
    rw [Matrix.conjTranspose_add, show Aᴴ = -A from hA, show Bᴴ = -B from hB, neg_add]
  smul_mem' r {A} hA := by
    change (r • A)ᴴ = -(r • A)
    rw [real_smul_conjTranspose, show Aᴴ = -A from hA, smul_neg, Complex.coe_smul]
  lie_mem' {A B} hA hB := by
    change (A * B - B * A)ᴴ = -(A * B - B * A)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      show Aᴴ = -A from hA, show Bᴴ = -B from hB, neg_mul_neg, neg_mul_neg, neg_sub]

@[simp] theorem mem_uMatrixLieAlg_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ uMatrixLieAlg n ↔ Aᴴ = -A := by rfl

/-- Real Lie algebra `su(n)` of traceless skew-Hermitian `n × n` complex matrices. -/
def suMatrixLieAlg (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A : Matrix (Fin n) (Fin n) ℂ | Aᴴ = -A ∧ A.trace = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := ⟨(uMatrixLieAlg n).add_mem hA.1 hB.1, by simp [hA.2, hB.2]⟩
  smul_mem' r {A} hA := ⟨(uMatrixLieAlg n).smul_mem r hA.1, by simp [← Complex.coe_smul, hA.2]⟩
  lie_mem' {A B} hA hB := ⟨(uMatrixLieAlg n).lie_mem hA.1 hB.1, by
    change (A * B - B * A).trace = 0; simp [Matrix.trace_mul_comm B A]⟩

@[simp] theorem mem_suMatrixLieAlg_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ suMatrixLieAlg n ↔ Aᴴ = -A ∧ A.trace = 0 := by rfl

private theorem su2RealFormIsBaseChange :
    IsBaseChange ℂ (((suMatrixLieAlg 2).incl :
      suMatrixLieAlg 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).codRestrict
      ((LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule.restrictScalars ℝ) (fun x => x.2.2)) :=
  LinearMap.isBaseChange_complex_codRestrict_of_star_eq_neg
    (f := ((suMatrixLieAlg 2).incl : suMatrixLieAlg 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ))
    (P := (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule)
    (fun v hv => by change Matrix.trace vᴴ = 0; simp [show v.trace = 0 from hv])
    (fun x => x.2.2) Subtype.val_injective (fun x => x.2.1)
    (fun v hv hskew => ⟨⟨v, hskew, hv⟩, rfl⟩)

/-- Complexification isomorphism `ℂ ⊗[ℝ] su(2) ≃ₗ⁅ℂ⁆ sl₂(ℂ)`. -/
noncomputable def su2_complexification_equiv_sl2 :
    ℂ ⊗[ℝ] suMatrixLieAlg 2 ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  su2RealFormIsBaseChange.lieEquivOfCodRestrict

/-- Explicit Cartan real-form decomposition `sl₂(ℂ) = su(2) ⊕ i • su(2)`. -/
theorem su2_add_i_su2 (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    ∃! p : suMatrixLieAlg 2 × suMatrixLieAlg 2,
      (X : Matrix (Fin 2) (Fin 2) ℂ) = (p.1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • (p.2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨p, hp, huniq⟩ := (LinearMap.isBaseChange_complex_iff _).mp su2RealFormIsBaseChange X
  refine ⟨p, (congrArg Subtype.val hp).symm, fun q hq => huniq q (Subtype.ext ?_)⟩
  change (q.1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • (q.2 : Matrix (Fin 2) (Fin 2) ℂ) =
    (X : Matrix (Fin 2) (Fin 2) ℂ)
  exact hq.symm

/-- Fundamental 2-dimensional representation of `SU(2)` on `ℂ²`. -/
def su2FundamentalRep :
    Representation ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp

@[simp] theorem su2FundamentalRep_apply (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    su2FundamentalRep g v = (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by rfl

theorem finrank_su2FundamentalRep : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp

/-- Complexified adjoint 3-dimensional representation of `SU(2)` on `sl₂(ℂ)` by conjugation. -/
noncomputable def su2AdjointRep :
    Representation ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toFun g :=
    { toFun := fun X =>
        ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * (g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1,
          by change Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * (g⁻¹ : _).1) = 0
             have hmul : (g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 *
                 (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := Subtype.ext_iff.mp (inv_mul_cancel g)
             rw [Matrix.trace_mul_cycle, hmul, Matrix.one_mul]; exact X.2⟩
      map_add' := fun X Y => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by ext i j; simp }
  map_one' := by ext X i j; simp
  map_mul' g₁ g₂ := by ext X i j; simp [mul_inv_rev, Matrix.mul_assoc]

@[simp] theorem su2AdjointRep_apply (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (su2AdjointRep g X : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * (g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 := by
  rfl

theorem finrank_su2AdjointRep :
    Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) = 3 := by
  rw [(TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun]

/-- Trivial 1-dimensional representation of `SU(2)` on `ℂ`. -/
def su2TrivialRep : Representation ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ) ℂ :=
  Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ) ℂ

@[simp] theorem su2TrivialRep_apply (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (c : ℂ) :
    su2TrivialRep g c = c := by rfl

theorem finrank_su2TrivialRep : Module.finrank ℂ ℂ = 1 := by simp

private noncomputable def symPowerEquivOfSurj {k : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ) W}
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => (Fin 2 → ℂ)) W)
    (hperm : ∀ e : Equiv.Perm (Fin k), f.domDomCongr e = f)
    (hsurj : Function.Surjective (SymmetricPower.lift f hperm))
    (hfin : Module.finrank ℂ W = k + 1)
    (hint : ∀ (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (m : Fin k → Fin 2 → ℂ),
      f (fun i => (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ m i) = ρ g (f m)) :
    (TauCeti.SU2.symPower k).Equiv ρ :=
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
  have hfeq : Module.finrank ℂ (Sym[ℂ]^k (Fin 2 → ℂ)) = Module.finrank ℂ W := by
    rw [TauCeti.SU2.finrank_symPower, hfin]
  Representation.Equiv.mk (LinearEquiv.ofBijective (SymmetricPower.lift f hperm)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).mpr hsurj, hsurj⟩)
    (fun g => SymmetricPower.ext fun m => by
      change SymmetricPower.lift f hperm (TauCeti.SU2.symPower k g (⨂ₛ[ℂ] i, m i)) =
        ρ g (SymmetricPower.lift f hperm (⨂ₛ[ℂ] i, m i))
      rw [TauCeti.SU2.symPower_apply_tprod, SymmetricPower.lift_tprod,
        SymmetricPower.lift_tprod]; exact hint g m)

/-- Equivariant linear equivalence `Sym¹(ℂ²) ≃ₗ[ℂ] ℂ²` for the fundamental representation. -/
noncomputable def symPower1EquivFundamental : (TauCeti.SU2.symPower 1).Equiv su2FundamentalRep :=
  let f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 => (Fin 2 → ℂ)) (Fin 2 → ℂ) :=
    { toFun := fun m => m 0
      map_update_add' := fun m i x y => by fin_cases i; simp
      map_update_smul' := fun m i c x => by fin_cases i; simp }
  symPowerEquivOfSurj f (fun e => by rw [Subsingleton.elim e 1]; rfl)
    (fun v => ⟨⨂ₛ[ℂ] (_ : Fin 1), v, by simp [f]⟩) finrank_su2FundamentalRep (fun _ _ => rfl)

theorem su2FundamentalRep_isIrreducible : su2FundamentalRep.IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv symPower1EquivFundamental.toLinearEquiv
    (fun (g : TauCeti.SU2) v => LinearMap.congr_fun (symPower1EquivFundamental.isIntertwining' g) v)
    (TauCeti.SU2.isIrreducible_symPower 1)

private def adjSymMatrix (u w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u 0 * w 1 + w 0 * u 1, -2 * u 0 * w 0; 2 * u 1 * w 1, -(u 0 * w 1 + w 0 * u 1)]

private lemma adjSymMatrix_conj (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (u w : Fin 2 → ℂ) :
    adjSymMatrix ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * adjSymMatrix u w *
        (g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 := by
  let G := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet2 : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hmul2 : G * !![G 1 1, -G 0 1; -G 1 0, G 0 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_neg] using hdet2
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_neg, mul_comm,
        add_comm] using hdet2
  have hginv : (g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 =
      !![G 1 1, -G 0 1; -G 1 0, G 0 0] :=
    (Matrix.inv_eq_right_inv (Subtype.ext_iff.mp (mul_inv_cancel g))).symm.trans
      (Matrix.inv_eq_right_inv hmul2)
  change adjSymMatrix (G *ᵥ u) (G *ᵥ w) = G * adjSymMatrix u w * _
  rw [hginv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjSymMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Equivariant linear equivalence `Sym²(ℂ²) ≃ₗ[ℂ] 𝔰𝔩₂(ℂ)` for the adjoint representation. -/
noncomputable def symPower2EquivAdjoint : (TauCeti.SU2.symPower 2).Equiv su2AdjointRep :=
  let f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => (Fin 2 → ℂ))
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    { toFun := fun m => ⟨adjSymMatrix (m 0) (m 1), by simp [adjSymMatrix, Matrix.trace]⟩
      map_update_add' := fun m i x y => Subtype.ext (by
        fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [adjSymMatrix] <;> ring))
      map_update_smul' := fun m i c x => Subtype.ext (by
        fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [adjSymMatrix] <;> ring)) }
  have hperm : ∀ e : Equiv.Perm (Fin 2), f.domDomCongr e = f := fun e => by
    rcases (by omega : e 0 = 0 ∨ e 0 = 1) with h0 | h0 <;>
      rcases (by omega : e 1 = 0 ∨ e 1 = 1) with h1 | h1
    · exact absurd (e.injective (h0.trans h1.symm)) (by decide)
    · have he : e = 1 := by ext i; fin_cases i <;> simp [h0, h1]
      subst he; rfl
    · have he : e = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      subst he; ext m a b; fin_cases a <;> fin_cases b <;> simp [f, adjSymMatrix] <;> ring
    · exact absurd (e.injective (h0.trans h1.symm)) (by decide)
  let e0 : Fin 2 → ℂ := ![1, 0]; let e1 : Fin 2 → ℂ := ![0, 1]
  symPowerEquivOfSurj f hperm (fun A => by
    refine ⟨(-A.1 0 1 / 2) • (⨂ₛ[ℂ] i, ![e0, e0] i) + (A.1 0 0) • (⨂ₛ[ℂ] i, ![e0, e1] i) +
      (A.1 1 0 / 2) • (⨂ₛ[ℂ] i, ![e1, e1] i), Subtype.ext ?_⟩
    have htr : A.1 1 1 = -A.1 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero A
    simp only [map_add, map_smul, SymmetricPower.lift_tprod, f]
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjSymMatrix, e0, e1, htr])
    finrank_su2AdjointRep (fun g m => Subtype.ext (adjSymMatrix_conj g (m 0) (m 1)))

theorem su2AdjointRep_isIrreducible : su2AdjointRep.IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv symPower2EquivAdjoint.toLinearEquiv
    (fun (g : TauCeti.SU2) v => LinearMap.congr_fun (symPower2EquivAdjoint.isIntertwining' g) v)
    (TauCeti.SU2.isIrreducible_symPower 2)

/-- Equivariant linear equivalence `Sym⁰(ℂ²) ≃ₗ[ℂ] ℂ` for the trivial representation. -/
noncomputable def symPower0EquivTrivial : (TauCeti.SU2.symPower 0).Equiv su2TrivialRep :=
  let f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 0 => (Fin 2 → ℂ)) ℂ :=
    { toFun := fun _ => 1
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i }
  symPowerEquivOfSurj f (fun _ => by ext; rfl)
    (fun c => ⟨c • ⨂ₛ[ℂ] (i : Fin 0), Fin.elim0 i, by simp [f]⟩) finrank_su2TrivialRep
    (fun _ _ => rfl)

theorem su2TrivialRep_isIrreducible : su2TrivialRep.IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one su2TrivialRep finrank_su2TrivialRep

section LocalFrameReps

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Fundamental representation of `SU(E_x)` on `E_x`. -/
noncomputable def localFrameFundamentalRep (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    Representation ℂ (localSpecialUnitaryGroup h z) (posFrame h z) where
  toFun g := g.1.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem localFrameFundamentalRep_apply (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V)
    (g : localSpecialUnitaryGroup h z) (v : posFrame h z) :
    localFrameFundamentalRep h z g v = g.1 v := by rfl

/-- Complexified adjoint representation of `SU(E_x)` on `sl(E_x)`. -/
noncomputable def localFrameAdjointRep (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    Representation ℂ (localSpecialUnitaryGroup h z)
      (LinearMap.ker (LinearMap.trace ℂ (posFrame h z))) where
  toFun g :=
    { toFun := fun X => ⟨g.1.conj X.1, by rw [LinearMap.mem_ker, LinearMap.trace_conj']; exact X.2⟩
      map_add' := fun X Y => by ext v; simp [LinearEquiv.conj_apply]
      map_smul' := fun c X => by ext v; simp [LinearEquiv.conj_apply] }
  map_one' := by ext X v; rfl
  map_mul' g₁ g₂ := by ext X v; rfl

@[simp] theorem localFrameAdjointRep_apply (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V)
    (g : localSpecialUnitaryGroup h z) (X : LinearMap.ker (LinearMap.trace ℂ (posFrame h z))) :
    (localFrameAdjointRep h z g X).1 = g.1.conj X.1 := by rfl

/-- Trivial 1-dimensional representation of `SU(E_x)` on `ℂ`. -/
noncomputable def localFrameTrivialRep (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    Representation ℂ (localSpecialUnitaryGroup h z) ℂ :=
  Representation.trivial ℂ (localSpecialUnitaryGroup h z) ℂ

@[simp] theorem localFrameTrivialRep_apply (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V)
    (g : localSpecialUnitaryGroup h z) (c : ℂ) : localFrameTrivialRep h z g c = c := by rfl

theorem finrank_localFrameFundamentalRep {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) : Module.finrank ℂ (posFrame h z) = 2 := finrank_posFrame hh hz

theorem localFrameFundamentalRep_isIrreducible {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z : V} (hz : z ∈ VNeg h) :
    (localFrameFundamentalRep h z).IsIrreducible := by
  have h1 := (MulEquiv.isIrreducible_comp_equiv_iff (localSpecialUnitaryGroup_equiv_SU2 hh hz)
    su2FundamentalRep).mpr su2FundamentalRep_isIrreducible
  refine Representation.isIrreducible_of_linearEquiv (posFrame_equiv_fin2 hh hz).symm
    (fun g v => ?_) h1
  apply (posFrame_equiv_fin2 hh hz).injective; rw [(posFrame_equiv_fin2 hh hz).apply_symm_apply]
  have hv : ⇑((posFrameBasis hh hz).repr ((posFrame_equiv_fin2 hh hz).symm v)) = v := by
    rw [← posFrame_equiv_fin2_apply hh hz, (posFrame_equiv_fin2 hh hz).apply_symm_apply]
  change (LinearMap.toMatrix (posFrameBasis hh hz) (posFrameBasis hh hz) g.1.toLinearMap) *ᵥ v =
    posFrame_equiv_fin2 hh hz (g.1 ((posFrame_equiv_fin2 hh hz).symm v))
  rw [posFrame_equiv_fin2_apply hh hz, ← hv, LinearMap.toMatrix_mulVec_repr, hv]; rfl

private noncomputable def localFrameSlEquiv {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) :
    LinearMap.ker (LinearMap.trace ℂ (posFrame h z)) ≃ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  let b := posFrameBasis hh hz; let phi := (LinearMap.toMatrixAlgEquiv b).toLinearEquiv
  { toFun := fun X => ⟨phi X.1, by
      change (LinearMap.toMatrix b b X.1).trace = 0
      rw [← LinearMap.trace_eq_matrix_trace ℂ b]; exact X.2⟩
    invFun := fun M => ⟨phi.symm M.1, by
      rw [LinearMap.mem_ker, LinearMap.trace_eq_matrix_trace ℂ b]
      change (LinearMap.toMatrixAlgEquiv b (phi.symm M.1)).trace = 0
      rw [show LinearMap.toMatrixAlgEquiv b (phi.symm M.1) = M.1 from phi.apply_symm_apply M.1]
      exact M.2⟩
    left_inv := fun X => Subtype.ext (phi.symm_apply_apply X.1)
    right_inv := fun M => Subtype.ext (phi.apply_symm_apply M.1)
    map_add' := fun X Y => Subtype.ext (phi.map_add X.1 Y.1)
    map_smul' := fun c X => Subtype.ext (phi.map_smul c X.1) }

theorem finrank_localFrameAdjointRep {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) :
    Module.finrank ℂ (LinearMap.ker (LinearMap.trace ℂ (posFrame h z))) = 3 := by
  rw [(localFrameSlEquiv hh hz).finrank_eq, finrank_su2AdjointRep]

theorem localFrameAdjointRep_isIrreducible {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z : V} (hz : z ∈ VNeg h) :
    (localFrameAdjointRep h z).IsIrreducible := by
  let b := posFrameBasis hh hz
  have h1 := (MulEquiv.isIrreducible_comp_equiv_iff (localSpecialUnitaryGroup_equiv_SU2 hh hz)
    su2AdjointRep).mpr su2AdjointRep_isIrreducible
  refine Representation.isIrreducible_of_linearEquiv (localFrameSlEquiv hh hz).symm
    (fun g M => ?_) h1
  apply (localFrameSlEquiv hh hz).injective; rw [(localFrameSlEquiv hh hz).apply_symm_apply]
  apply Subtype.ext
  have hg : ((localSpecialUnitaryGroup_equiv_SU2 hh hz g) : Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.toMatrixAlgEquiv b g.1.toLinearMap := rfl
  have hginv : ((localSpecialUnitaryGroup_equiv_SU2 hh hz g)⁻¹ :
      Matrix.specialUnitaryGroup (Fin 2) ℂ).1 =
      LinearMap.toMatrixAlgEquiv b g.1.symm.toLinearMap := by rw [← map_inv]; rfl
  have hrhs : (localFrameSlEquiv hh hz
      ((localFrameAdjointRep h z g) ((localFrameSlEquiv hh hz).symm M))).1 =
      LinearMap.toMatrixAlgEquiv b (g.1.toLinearMap *
        ((LinearMap.toMatrixAlgEquiv b).symm M.1) * g.1.symm.toLinearMap) := rfl
  rw [hrhs, map_mul, map_mul, (LinearMap.toMatrixAlgEquiv b).apply_symm_apply, ← hg, ← hginv]; rfl

theorem localFrameTrivialRep_isIrreducible (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    (localFrameTrivialRep h z).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one (localFrameTrivialRep h z) (by simp)

end LocalFrameReps

end RepDictionary

/-! ### Cartan tangent split at an interior point -/

section CartanSplit

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Real Lie algebra `su(V, h)` of traceless `h`-skew-Hermitian `ℂ`-linear endomorphisms. -/
noncomputable def su21LieAlg (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    LieSubalgebra ℝ (RestrictScalars ℝ ℂ (Module.End ℂ V)) where
  carrier := {X | LinearMap.trace ℂ V (RestrictScalars.ringEquiv ℝ ℂ _ X) = 0 ∧
    ∀ u v : V, h (RestrictScalars.ringEquiv ℝ ℂ _ X u) v +
      h u (RestrictScalars.ringEquiv ℝ ℂ _ X v) = 0}
  zero_mem' := ⟨by simp, fun _ _ => by simp⟩
  add_mem' {X Y} hX hY := ⟨by rw [map_add, map_add, hX.1, hY.1, add_zero],
    fun u v => by simp only [map_add, LinearMap.add_apply]; linear_combination hX.2 u v + hY.2 u v⟩
  smul_mem' r {X} hX :=
    ⟨by rw [RestrictScalars.ringEquiv_map_smul, show algebraMap ℝ ℂ r = (r : ℂ) from rfl,
          map_smul, hX.1, smul_zero],
     fun u v => by
       rw [RestrictScalars.ringEquiv_map_smul, show algebraMap ℝ ℂ r = (r : ℂ) from rfl]
       simp only [LinearMap.smul_apply, map_smul, map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal]
       linear_combination (r : ℂ) * hX.2 u v⟩
  lie_mem' {X Y} hX hY :=
    ⟨by change LinearMap.trace ℂ V (RestrictScalars.ringEquiv ℝ ℂ _ (X * Y - Y * X)) = 0
        rw [map_sub, map_mul, map_mul, map_sub, LinearMap.trace_mul_comm, sub_self],
     fun u v => by
       change h (RestrictScalars.ringEquiv ℝ ℂ _ (X * Y - Y * X) u) v +
         h u (RestrictScalars.ringEquiv ℝ ℂ _ (X * Y - Y * X) v) = 0
       rw [map_sub, map_mul, map_mul]
       let A := RestrictScalars.ringEquiv ℝ ℂ _ X; let B := RestrictScalars.ringEquiv ℝ ℂ _ Y
       simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
       linear_combination hX.2 (B u) v - hY.2 (A u) v + hX.2 u (B v) - hY.2 u (A v)⟩

/-- Coercion of `su(V, h)` elements to `ℂ`-linear endomorphisms of `V`. -/
def su21ToEnd {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X : su21LieAlg h) : Module.End ℂ V :=
  RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ V) X.1

theorem su21ToEnd_def {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X : su21LieAlg h) :
    su21ToEnd X = RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ V) X.1 := by rfl

theorem su21LieAlg_ext {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {X Y : su21LieAlg h}
    (hXY : su21ToEnd X = su21ToEnd Y) : X = Y :=
  Subtype.ext ((RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ V)).injective hXY)

@[simp] theorem su21ToEnd_zero (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : su21ToEnd (0 : su21LieAlg h) = 0 :=
  map_zero _
@[simp] theorem su21ToEnd_add {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X Y : su21LieAlg h) :
    su21ToEnd (X + Y) = su21ToEnd X + su21ToEnd Y := map_add _ _ _
@[simp] theorem su21ToEnd_sub {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X Y : su21LieAlg h) :
    su21ToEnd (X - Y) = su21ToEnd X - su21ToEnd Y := map_sub _ _ _
@[simp] theorem su21ToEnd_neg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X : su21LieAlg h) :
    su21ToEnd (-X) = -su21ToEnd X := map_neg _ _
@[simp] theorem su21ToEnd_smul {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (r : ℝ) (X : su21LieAlg h) :
    su21ToEnd (r • X) = (r : ℂ) • su21ToEnd X := by
  change RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ V) (r • X.1) = _
  rw [RestrictScalars.ringEquiv_map_smul]; rfl
@[simp] theorem su21ToEnd_lie {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X Y : su21LieAlg h) :
    su21ToEnd ⁅X, Y⁆ = su21ToEnd X * su21ToEnd Y - su21ToEnd Y * su21ToEnd X := by
  change RestrictScalars.ringEquiv ℝ ℂ _ (X.1 * Y.1 - Y.1 * X.1) = _
  rw [map_sub, map_mul, map_mul]; rfl

theorem su21ToEnd_trace {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X : su21LieAlg h) :
    LinearMap.trace ℂ V (su21ToEnd X) = 0 := X.2.1
theorem su21ToEnd_skew {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (X : su21LieAlg h) (u v : V) :
    h (su21ToEnd X u) v + h u (su21ToEnd X v) = 0 := X.2.2 u v

/-- Signature `(2, 1)` matrix `J = diag(-1, 1, 1)` in adapted coordinates. -/
def sig21Matrix : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![-1, 1, 1]

/-- Adapted matrix model of `su(2, 1)`: `{X : Xᴴ J + J X = 0 ∧ tr X = 0}`. -/
def su21MatrixLieAlg : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | Xᴴ * sig21Matrix + sig21Matrix * X = 0 ∧ X.trace = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {X Y} hX hY := ⟨by
    change (X + Y)ᴴ * sig21Matrix + sig21Matrix * (X + Y) = 0
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hX.1, hY.1,
      zero_add], by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' r {X} hX :=
    ⟨by change (r • X)ᴴ * sig21Matrix + sig21Matrix * (r • X) = 0
        rw [real_smul_conjTranspose, ← Complex.coe_smul r X, Matrix.smul_mul, Matrix.mul_smul,
          ← smul_add, hX.1, smul_zero],
     by rw [← Complex.coe_smul r X, Matrix.trace_smul, hX.2, smul_zero]⟩
  lie_mem' {X Y} hX hY :=
    ⟨by change (X * Y - Y * X)ᴴ * sig21Matrix + sig21Matrix * (X * Y - Y * X) = 0
        have hX' : Xᴴ * sig21Matrix = -(sig21Matrix * X) := eq_neg_of_add_eq_zero_left hX.1
        have hY' : Yᴴ * sig21Matrix = -(sig21Matrix * Y) := eq_neg_of_add_eq_zero_left hY.1
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hX', Matrix.mul_assoc, hY',
          Matrix.mul_neg, ← Matrix.mul_assoc Yᴴ sig21Matrix X, hY',
          Matrix.mul_neg, ← Matrix.mul_assoc Xᴴ sig21Matrix Y, hX']
        simp only [neg_mul, neg_neg, Matrix.mul_assoc]; abel,
     by change (X * Y - Y * X).trace = 0; simp [Matrix.trace_mul_comm Y X]⟩

@[simp] theorem mem_su21MatrixLieAlg_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ su21MatrixLieAlg ↔ Xᴴ * sig21Matrix + sig21Matrix * X = 0 ∧ X.trace = 0 := by rfl

private lemma adapted_matrix_pairing {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (T : Module.End ℂ V) (i j : Fin 3) :
    h (T (adaptedFrameBasis hh hz i)) (adaptedFrameBasis hh hz j) =
      (sig21Matrix * LinearMap.toMatrixAlgEquiv (adaptedFrameBasis hh hz) T) j i := by
  have hT : T (adaptedFrameBasis hh hz i) = ∑ k : Fin 3,
      LinearMap.toMatrixAlgEquiv (adaptedFrameBasis hh hz) T k i • adaptedFrameBasis hh hz k := by
    rw [← (adaptedFrameBasis hh hz).sum_repr (T (adaptedFrameBasis hh hz i))]
    simp [LinearMap.toMatrixAlgEquiv_apply]
  rw [hT, map_sum]; simp only [map_smul, Matrix.mul_apply, sig21Matrix, Matrix.diagonal_apply,
    Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [adaptedFrameBasis_gram hh hz]

private lemma adapted_skew_eq {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (T : Module.End ℂ V) (i j : Fin 3) :
    h (T (adaptedFrameBasis hh hz i)) (adaptedFrameBasis hh hz j) +
      h (adaptedFrameBasis hh hz i) (T (adaptedFrameBasis hh hz j)) =
      ((LinearMap.toMatrixAlgEquiv (adaptedFrameBasis hh hz) T)ᴴ * sig21Matrix +
        sig21Matrix * LinearMap.toMatrixAlgEquiv (adaptedFrameBasis hh hz) T) j i := by
  have h2 : h (adaptedFrameBasis hh hz i) (T (adaptedFrameBasis hh hz j)) =
      star (h (T (adaptedFrameBasis hh hz j)) (adaptedFrameBasis hh hz i)) :=
    (hh.isHermitian.star_apply _ _).symm
  rw [h2, adapted_matrix_pairing hh hz T i j, adapted_matrix_pairing hh hz T j i]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sig21Matrix,
    Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Real Lie algebra isomorphism `su(V, h) ≃ₗ⁅ℝ⁆ su21MatrixLieAlg` in an adapted frame. -/
noncomputable def su21LieAlg_equiv_matrix {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) : su21LieAlg h ≃ₗ⁅ℝ⁆ su21MatrixLieAlg :=
  let b := adaptedFrameBasis hh hz
  have hmem (X : su21LieAlg h) : LinearMap.toMatrixAlgEquiv b (su21ToEnd X) ∈ su21MatrixLieAlg :=
    ⟨by ext j i; rw [← adapted_skew_eq hh hz (su21ToEnd X) i j, su21ToEnd_skew]; rfl,
     by change (LinearMap.toMatrix b b (su21ToEnd X)).trace = 0
        rw [← LinearMap.trace_eq_matrix_trace ℂ b, su21ToEnd_trace]⟩
  { toFun := fun X => ⟨LinearMap.toMatrixAlgEquiv b (su21ToEnd X), hmem X⟩
    invFun := fun M =>
      let T := (LinearMap.toMatrixAlgEquiv b).symm M.1
      ⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm T, by
        have hTb : LinearMap.toMatrixAlgEquiv b T = M.1 :=
          (LinearMap.toMatrixAlgEquiv b).apply_symm_apply M.1
        have htr : LinearMap.trace ℂ V T = 0 := by
          rw [LinearMap.trace_eq_matrix_trace ℂ b]
          change (LinearMap.toMatrixAlgEquiv b T).trace = 0; rw [hTb]; exact M.2.2
        have hb (i j : Fin 3) : h (T (b i)) (b j) + h (b i) (T (b j)) = 0 := by
          rw [adapted_skew_eq hh hz T i j, hTb]; exact congrFun (congrFun M.2.1 j) i
        refine ⟨htr, fun u v => ?_⟩; change h (T u) v + h u (T v) = 0
        conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          linear_combination (b.repr u j * starRingEnd ℂ (b.repr v i)) * hb j i⟩
    left_inv := fun X => su21LieAlg_ext ((LinearMap.toMatrixAlgEquiv b).symm_apply_apply _)
    right_inv := fun M => Subtype.ext ((LinearMap.toMatrixAlgEquiv b).apply_symm_apply M.1)
    map_add' := fun _ _ => Subtype.ext (by simp)
    map_smul' := fun _ _ => Subtype.ext (by simp [← Complex.coe_smul])
    map_lie' := fun {_ _} => Subtype.ext (by simp only [su21ToEnd_lie, map_sub, map_mul]; rfl) }

/-- Compact Cartan subalgebra `k_x = {X ∈ su(V, h) : X(L_x) ⊆ L_x}`. -/
noncomputable def cartanK (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : LieSubalgebra ℝ (su21LieAlg h) where
  carrier := {X | ∀ u ∈ negLine z, su21ToEnd X u ∈ negLine z}
  zero_mem' u _ := by simp
  add_mem' {X Y} hX hY u hu := by simp [(negLine z).add_mem (hX u hu) (hY u hu)]
  smul_mem' r {X} hX u hu := by
    change su21ToEnd (r • X) u ∈ negLine z
    rw [su21ToEnd_smul, LinearMap.smul_apply]; exact (negLine z).smul_mem (r : ℂ) (hX u hu)
  lie_mem' {X Y} hX hY u hu := by
    simp only [su21ToEnd_lie, LinearMap.sub_apply, mul_apply_eq_comp]
    exact (negLine z).sub_mem (hX _ (hY u hu)) (hY _ (hX u hu))

@[simp] theorem mem_cartanK_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) (X : su21LieAlg h) :
    X ∈ cartanK h z ↔ ∀ u ∈ negLine z, su21ToEnd X u ∈ negLine z := by rfl

theorem cartanK_preserves_posFrame {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} {X : su21LieAlg h}
    (hX : X ∈ cartanK h z) {w : V} (hw : w ∈ posFrame h z) :
    su21ToEnd X w ∈ posFrame h z := by
  rw [mem_posFrame_iff] at hw ⊢
  rcases (mem_negLine_iff z _).mp (hX z ((mem_negLine_iff z z).mpr ⟨1, one_smul ℂ z⟩)) with ⟨c, hc⟩
  have hskew := su21ToEnd_skew X w z
  rw [← hc, map_smulₛₗ, smul_eq_mul, hw, mul_zero, add_zero] at hskew; exact hskew

/-- Cartan tangent complement `p_x = {X ∈ su(V, h) : X(L_x) ⊆ E_x ∧ X(E_x) ⊆ L_x}`. -/
noncomputable def cartanP (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : Submodule ℝ (su21LieAlg h) where
  carrier := {X | (∀ u ∈ negLine z, su21ToEnd X u ∈ posFrame h z) ∧
    (∀ w ∈ posFrame h z, su21ToEnd X w ∈ negLine z)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  add_mem' {X Y} hX hY :=
    ⟨fun u hu => by simp [(posFrame h z).add_mem (hX.1 u hu) (hY.1 u hu)],
     fun w hw => by simp [(negLine z).add_mem (hX.2 w hw) (hY.2 w hw)]⟩
  smul_mem' r {X} hX :=
    ⟨fun u hu => by
      change su21ToEnd (r • X) u ∈ posFrame h z
      rw [su21ToEnd_smul, LinearMap.smul_apply]; exact (posFrame h z).smul_mem (r : ℂ) (hX.1 u hu),
     fun w hw => by
      change su21ToEnd (r • X) w ∈ negLine z
      rw [su21ToEnd_smul, LinearMap.smul_apply]; exact (negLine z).smul_mem (r : ℂ) (hX.2 w hw)⟩

@[simp] theorem mem_cartanP_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) (X : su21LieAlg h) :
    X ∈ cartanP h z ↔ (∀ u ∈ negLine z, su21ToEnd X u ∈ posFrame h z) ∧
      (∀ w ∈ posFrame h z, su21ToEnd X w ∈ negLine z) := by rfl

private noncomputable def projNeg (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : Module.End ℂ V where
  toFun v := (h v z / h z z) • z
  map_add' u v := by simp [add_div, add_smul]
  map_smul' c v := by simp [mul_div_assoc, smul_smul]

/-- Cartan decomposition `su(V, h) = k_x ⊕ p_x` at an interior point `z ∈ V_-`. -/
theorem isCompl_cartanK_cartanP {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : IsCompl (cartanK h z).toSubmodule (cartanP h z) := by
  have hc := isCompl_negLine_posFrame hz
  have hzz : h z z ≠ 0 := self_ne_zero_of_mem_VNeg hz
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun X hX => su21LieAlg_ext ?_, eq_top_iff.mpr fun X _ => ?_⟩
  · ext v
    have hL {u : V} (hu : u ∈ negLine z) : su21ToEnd X u = 0 :=
      (Submodule.disjoint_def.mp hc.disjoint) _ (hX.1 u hu) (hX.2.1 u hu)
    have hE {w : V} (hw : w ∈ posFrame h z) : su21ToEnd X w = 0 :=
      (Submodule.disjoint_def.mp hc.disjoint) _ (hX.2.2 w hw) (cartanK_preserves_posFrame hX.1 hw)
    rcases Submodule.mem_sup.mp (by rw [hc.codisjoint.eq_top]; trivial :
      v ∈ negLine z ⊔ posFrame h z) with ⟨u, hu, w, hw, rfl⟩
    simp [map_add, hL hu, hE hw]
  · have _ := hh.finiteDimensional
    let PL := projNeg h z; let PE : Module.End ℂ V := 1 - PL; let T := su21ToEnd X
    have hPL_mem (v : V) : PL v ∈ negLine z := (mem_negLine_iff z _).mpr ⟨_, rfl⟩
    have hPE_mem (v : V) : PE v ∈ posFrame h z := by
      rw [mem_posFrame_iff]; simp [PE, PL, projNeg, div_mul_cancel₀ _ hzz]
    have hPL_id {u : V} (hu : u ∈ negLine z) : PL u = u := by
      rcases (mem_negLine_iff z u).mp hu with ⟨c, rfl⟩; simp [PL, projNeg, div_self hzz]
    have hPE_id {w : V} (hw : w ∈ posFrame h z) : PE w = w := by
      simp [PE, PL, projNeg, (mem_posFrame_iff h z w).mp hw]
    have hPL_adj (u v : V) : h (PL u) v = h u (PL v) := by
      simp only [PL, projNeg, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
        map_smulₛₗ, smul_eq_mul, starRingEnd_apply, star_div₀, hh.isHermitian.self_star z,
        hh.isHermitian.star_apply v z]; ring
    have hPE_adj (u v : V) : h (PE u) v = h u (PE v) := by simp [PE, hPL_adj]
    have hPL_PE : PL * PE = 0 := by
      ext v; simp [PL, projNeg, (mem_posFrame_iff h z _).mp (hPE_mem v)]
    have hPE_PL : PE * PL = 0 := by ext v; simp [PE, hPL_id (hPL_mem v)]
    let PE_T_PL := PL * T * PE + PE * T * PL; let PK_end := PL * T * PL + PE * T * PE
    have hsum : PK_end + PE_T_PL = T := by
      calc PK_end + PE_T_PL = (PL + PE) * T * (PL + PE) := by
            simp only [PK_end, PE_T_PL, add_mul, mul_add]; abel
        _ = T := by simp [PE]
    have hP_tr : LinearMap.trace ℂ V PE_T_PL = 0 := by
      rw [map_add, LinearMap.trace_mul_comm (R := ℂ) (PL * T : V →ₗ[ℂ] V) PE, ← mul_assoc, hPE_PL,
        zero_mul, map_zero, LinearMap.trace_mul_comm (R := ℂ) (PE * T : V →ₗ[ℂ] V) PL,
        ← mul_assoc, hPL_PE, zero_mul, map_zero, add_zero]
    have hK_tr : LinearMap.trace ℂ V PK_end = 0 := by
      have := congrArg (LinearMap.trace ℂ V) hsum
      rw [map_add, hP_tr, add_zero, su21ToEnd_trace] at this; exact this
    have hskew_pair (A B : Module.End ℂ V) (hA : ∀ u v, h (A u) v = h u (A v))
        (hB : ∀ u v, h (B u) v = h u (B v)) (u v : V) :
        h ((A * T * B) u) v + h u ((B * T * A) v) = 0 := by
      simp only [mul_apply_eq_comp]; rw [hA _ v, ← hB u _, su21ToEnd_skew X (B u) (A v)]
    let K : su21LieAlg h := ⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm PK_end, ⟨hK_tr, fun u v => by
      change h (PK_end u) v + h u (PK_end v) = 0
      simp only [PK_end, LinearMap.add_apply, map_add]
      linear_combination hskew_pair PL PL hPL_adj hPL_adj u v +
        hskew_pair PE PE hPE_adj hPE_adj u v⟩⟩
    let P : su21LieAlg h := ⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm PE_T_PL, ⟨hP_tr, fun u v => by
      change h (PE_T_PL u) v + h u (PE_T_PL v) = 0
      simp only [PE_T_PL, LinearMap.add_apply, map_add]
      linear_combination hskew_pair PL PE hPL_adj hPE_adj u v +
        hskew_pair PE PL hPE_adj hPL_adj u v⟩⟩
    have hPEu {u : V} (hu : u ∈ negLine z) : PE u = 0 := by simp [PE, hPL_id hu]
    have hPLw {w : V} (hw : w ∈ posFrame h z) : PL w = 0 := by
      simp [PL, projNeg, (mem_posFrame_iff h z w).mp hw]
    have hK : K ∈ (cartanK h z).toSubmodule := fun u hu => by
      change PK_end u ∈ negLine z
      simp only [PK_end, LinearMap.add_apply, mul_apply_eq_comp, hPEu hu, map_zero, add_zero]
      exact hPL_mem _
    have hP : P ∈ cartanP h z :=
      ⟨fun u hu => by
        change PE_T_PL u ∈ posFrame h z
        simp only [PE_T_PL, LinearMap.add_apply, mul_apply_eq_comp, hPEu hu, map_zero, zero_add]
        exact hPE_mem _,
       fun w hw => by
        change PE_T_PL w ∈ negLine z
        simp only [PE_T_PL, LinearMap.add_apply, mul_apply_eq_comp, hPLw hw, map_zero, add_zero]
        exact hPL_mem _⟩
    have hEq : K + P = X := su21LieAlg_ext (by
      change RestrictScalars.ringEquiv ℝ ℂ _ (K.1 + P.1) = _
      rw [map_add]; simpa [K, P] using hsum)
    rw [← hEq]; exact Submodule.add_mem_sup hK hP

theorem cartanK_lie_cartanK {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} {k₁ k₂ : su21LieAlg h}
    (hk₁ : k₁ ∈ cartanK h z) (hk₂ : k₂ ∈ cartanK h z) : ⁅k₁, k₂⁆ ∈ cartanK h z :=
  (cartanK h z).lie_mem hk₁ hk₂

theorem cartanK_lie_cartanP {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} {k p : su21LieAlg h}
    (hk : k ∈ cartanK h z) (hp : p ∈ cartanP h z) : ⁅k, p⁆ ∈ cartanP h z :=
  ⟨fun u hu => by
    simp only [su21ToEnd_lie, LinearMap.sub_apply, mul_apply_eq_comp]
    exact (posFrame h z).sub_mem (cartanK_preserves_posFrame hk (hp.1 u hu)) (hp.1 _ (hk u hu)),
   fun w hw => by
    simp only [su21ToEnd_lie, LinearMap.sub_apply, mul_apply_eq_comp]
    exact (negLine z).sub_mem (hk _ (hp.2 w hw)) (hp.2 _ (cartanK_preserves_posFrame hk hw))⟩

theorem cartanP_lie_cartanP {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} {p₁ p₂ : su21LieAlg h}
    (hp₁ : p₁ ∈ cartanP h z) (hp₂ : p₂ ∈ cartanP h z) : ⁅p₁, p₂⁆ ∈ cartanK h z := fun u hu => by
  simp only [su21ToEnd_lie, LinearMap.sub_apply, mul_apply_eq_comp]
  exact (negLine z).sub_mem (hp₁.2 _ (hp₂.1 u hu)) (hp₂.2 _ (hp₁.1 u hu))

private def blockMat (x00 : ℂ) (b : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![x00, star (b 0), star (b 1); b 0, A 0 0, A 0 1; b 1, A 1 0, A 1 1]

private lemma sig21_skew_entry (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (Xᴴ * sig21Matrix + sig21Matrix * X) i j =
      star (X j i) * (if j = 0 then -1 else 1) + (if i = 0 then -1 else 1) * X i j := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [sig21Matrix, Matrix.conjTranspose_apply]

private lemma uMatrix2_conj_entry (A : uMatrixLieAlg 2) (i j : Fin 2) :
    star (A.1 j i) = -A.1 i j := congrFun (congrFun A.2 i) j

/-- Block form of `su(2, 1)` matrices relative to `J = diag(-1, 1, 1)`. -/
theorem mem_su21MatrixLieAlg_iff_block (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ su21MatrixLieAlg ↔
      ∃ (α : ℝ) (b : Fin 2 → ℂ) (A : uMatrixLieAlg 2),
        Complex.I * (α : ℂ) + A.1.trace = 0 ∧
        X = !![Complex.I * α, star (b 0), star (b 1);
               b 0, A.1 0 0, A.1 0 1; b 1, A.1 1 0, A.1 1 1] := by
  constructor
  · rintro ⟨hskew, htr⟩
    have hij (i j : Fin 3) : star (X j i) * (if j = 0 then -1 else 1) +
        (if i = 0 then -1 else 1) * X i j = 0 := by
      rw [← sig21_skew_entry X i j]; exact congrFun (congrFun hskew i) j
    have h00_re : (X 0 0).re = 0 := by
      have := congrArg Complex.re (hij 0 0)
      simp only [ite_true, mul_neg, mul_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re,
        Complex.zero_re, Complex.star_def, Complex.conj_re] at this; linarith
    let α : ℝ := (X 0 0).im
    have hX00 : X 0 0 = Complex.I * α := by apply Complex.ext <;> simp [α, h00_re]
    let b : Fin 2 → ℂ := ![X 1 0, X 2 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![X 1 1, X 1 2; X 2 1, X 2 2]
    have hA : A ∈ uMatrixLieAlg 2 := by
      ext i j; have h := hij i.succ j.succ
      simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one, one_mul] at h
      fin_cases i <;> fin_cases j <;> exact eq_neg_of_add_eq_zero_left h
    refine ⟨α, b, ⟨A, hA⟩, ?_, ?_⟩
    · simpa [A, hX00, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc] using htr
    · have hb0 : X 0 1 = star (b 0) := by
        have h := hij 0 1; simp only [ite_true, ite_false, one_ne_zero, mul_one] at h
        change X 0 1 = star (X 1 0); linear_combination -h
      have hb1 : X 0 2 = star (b 1) := by
        have h := hij 0 2; simp only [ite_true, ite_false, Fin.reduceEq, mul_one] at h
        change X 0 2 = star (X 2 0); linear_combination -h
      ext i j; fin_cases i <;> fin_cases j <;> simp [hX00, b, A, hb0, hb1]
  · rintro ⟨α, b, A, htr, rfl⟩
    refine ⟨?_, by simpa [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc] using htr⟩
    ext i j; rw [sig21_skew_entry]
    fin_cases i <;> fin_cases j <;> simp [uMatrix2_conj_entry A]

private def blockK (A : uMatrixLieAlg 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  blockMat (-A.1.trace) ![0, 0] A.1

private def sub2x2 (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, M 1 2; M 2 1, M 2 2]

private lemma sub2x2_blockK (A : uMatrixLieAlg 2) : sub2x2 (blockK A) = A.1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma blockK_mem (A : uMatrixLieAlg 2) : blockK A ∈ su21MatrixLieAlg := by
  refine ⟨?_, by simp [blockK, blockMat, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]⟩
  ext i j; rw [sig21_skew_entry]
  fin_cases i <;> fin_cases j <;>
    simp [blockK, blockMat, Matrix.trace, Fin.sum_univ_two, uMatrix2_conj_entry A]; ring

private lemma mem_cartanK_iff_blockK {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (k : su21LieAlg h) :
    k ∈ cartanK h z ↔ ∃ A : uMatrixLieAlg 2, (su21LieAlg_equiv_matrix hh hz k).1 = blockK A := by
  let b3 := adaptedFrameBasis hh hz
  have h0 : b3 0 = negLineUnitVec (h := h) z := by
    dsimp [b3, adaptedFrameBasis]; rw [Module.Basis.coe_mkFinCons]; rfl
  have hz_b0 := z_eq_sqrt_negLineUnitVec (h := h) hz
  constructor
  · intro hk
    rcases (mem_su21MatrixLieAlg_iff_block _).mp (su21LieAlg_equiv_matrix hh hz k).2 with
      ⟨α, b, A, htr, hM⟩
    rcases (mem_negLine_iff z _).mp (hk (b3 0) (by rw [h0]; exact negLineUnitVec_mem)) with ⟨c, hc⟩
    have hrep : su21ToEnd k (b3 0) = (c * (Real.sqrt (-(h z z).re) : ℂ)) • b3 0 := by
      rw [← hc]; nth_rw 1 [hz_b0]; rw [← h0, smul_smul]
    have hcol (r : Fin 3) (hr0 : r ≠ 0) : (su21LieAlg_equiv_matrix hh hz k).1 r 0 = 0 := by
      change (LinearMap.toMatrixAlgEquiv b3 (su21ToEnd k)) r 0 = 0
      rw [LinearMap.toMatrixAlgEquiv_apply, hrep, map_smul, Finsupp.smul_apply, b3.repr_self]
      simp [hr0]
    have hb0 : b 0 = 0 := (congrFun (congrFun hM 1) 0).symm.trans (hcol 1 one_ne_zero)
    have hb1 : b 1 = 0 := (congrFun (congrFun hM 2) 0).symm.trans (hcol 2 (by decide))
    refine ⟨A, ?_⟩; rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockK, blockMat, eq_neg_of_add_eq_zero_left htr, hb0, hb1]
  · rintro ⟨A, hM⟩ u hu
    rcases (mem_negLine_iff z u).mp hu with ⟨c, rfl⟩
    have hX0 : su21ToEnd k (b3 0) = (-A.1.trace) • b3 0 := by
      rw [← b3.sum_repr (su21ToEnd k (b3 0))]
      have hmat (i : Fin 3) : b3.repr (su21ToEnd k (b3 0)) i = blockK A i 0 := by
        rw [← hM, ← LinearMap.toMatrixAlgEquiv_apply b3 (su21ToEnd k) i 0]; rfl
      simp [Fin.sum_univ_three, hmat, blockK, blockMat]
    have hcz : c • z = (c * (Real.sqrt (-(h z z).re) : ℂ)) • b3 0 := by
      nth_rw 1 [hz_b0]; rw [← h0, smul_smul]
    rw [hcz, map_smul, hX0, smul_smul, h0]; exact (negLine z).smul_mem _ negLineUnitVec_mem

/-- Lie algebra isomorphism `k_x ≃ₗ⁅ℝ⁆ u(2)` by extracting the adapted `E_x`-block. -/
noncomputable def cartanK_equiv_u2 {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : cartanK h z ≃ₗ⁅ℝ⁆ uMatrixLieAlg 2 :=
  let eM := su21LieAlg_equiv_matrix hh hz
  have hA_mem (k : cartanK h z) : sub2x2 (eM k.1).1 ∈ uMatrixLieAlg 2 := by
    rcases (mem_cartanK_iff_blockK hh hz k.1).mp k.2 with ⟨A, hA⟩
    rw [show sub2x2 (eM k.1).1 = A.1 from by rw [hA, sub2x2_blockK]]; exact A.2
  { toFun := fun k => ⟨sub2x2 (eM k.1).1, hA_mem k⟩
    invFun := fun A => ⟨eM.symm ⟨blockK A, blockK_mem A⟩, (mem_cartanK_iff_blockK hh hz _).mpr
      ⟨A, congrArg Subtype.val (eM.apply_symm_apply ⟨blockK A, blockK_mem A⟩)⟩⟩
    left_inv := fun k => Subtype.ext (eM.injective (Subtype.ext (by
      change (eM (eM.symm ⟨blockK ⟨sub2x2 (eM k.1).1, hA_mem k⟩, blockK_mem _⟩)).1 = (eM k.1).1
      rw [congrArg Subtype.val (eM.apply_symm_apply _)]
      rcases (mem_cartanK_iff_blockK hh hz k.1).mp k.2 with ⟨A, hA⟩
      have hsub : (⟨sub2x2 (eM k.1).1, hA_mem k⟩ : uMatrixLieAlg 2) = A :=
        Subtype.ext (by change sub2x2 (eM k.1).1 = A.1; rw [hA, sub2x2_blockK])
      rw [hsub, hA])))
    right_inv := fun A => Subtype.ext (by
      change sub2x2 (eM (eM.symm ⟨blockK A, blockK_mem A⟩)).1 = A.1
      rw [congrArg Subtype.val (eM.apply_symm_apply _), sub2x2_blockK])
    map_add' := fun _ _ => Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [eM, sub2x2, map_add])
    map_smul' := fun _ _ => Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [eM, sub2x2, map_smul, ← Complex.coe_smul])
    map_lie' := fun {k₁ k₂} => Subtype.ext (by
      rcases (mem_cartanK_iff_blockK hh hz k₁.1).mp k₁.2 with ⟨A₁, hA₁⟩
      rcases (mem_cartanK_iff_blockK hh hz k₂.1).mp k₂.2 with ⟨A₂, hA₂⟩
      have hlie : (eM ⁅k₁.1, k₂.1⁆).1 = ⁅(eM k₁.1).1, (eM k₂.1).1⁆ :=
        congrArg Subtype.val (eM.map_lie k₁.1 k₂.1)
      change sub2x2 (eM ⁅k₁.1, k₂.1⁆).1 = ⁅sub2x2 (eM k₁.1).1, sub2x2 (eM k₂.1).1⁆
      rw [hlie, hA₁, hA₂, sub2x2_blockK, sub2x2_blockK]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sub2x2, blockK, blockMat, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]) }

private noncomputable def cartanPHomToLie {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : z ∈ VNeg h) (f : negLine z →ₗ[ℂ] posFrame h z) : cartanP h z :=
  have _ := hh.finiteDimensional
  have hzz : h z z ≠ 0 := self_ne_zero_of_mem_VNeg hz
  have hzL : z ∈ negLine z := (mem_negLine_iff z z).mpr ⟨1, one_smul ℂ z⟩
  let w : posFrame h z := f ⟨z, hzL⟩
  let φz : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => h v z / h z z, map_add' := fun _ _ => by simp [add_div],
      map_smul' := fun _ _ => by simp [mul_div_assoc] }
  let φw : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => h v w / h z z, map_add' := fun _ _ => by simp [add_div],
      map_smul' := fun _ _ => by simp [mul_div_assoc] }
  let T : Module.End ℂ V := φz.smulRight w.1 - φw.smulRight z
  have hwz : h w.1 z = 0 := (mem_posFrame_iff h z w.1).mp w.2
  have hzw : h z w.1 = 0 := hh.isHermitian.eq_zero_comm.mp hwz
  have hT_tr : LinearMap.trace ℂ V T = 0 := by
    simp [T, map_sub, LinearMap.trace_smulRight, φz, φw, hwz, hzw]
  have hT_skew (u v : V) : h (T u) v + h u (T v) = 0 := by
    simp only [T, LinearMap.sub_apply, LinearMap.smulRight_apply, φz, φw, LinearMap.coe_mk,
      AddHom.coe_mk, map_sub, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_div₀, hh.isHermitian.self_star z,
      hh.isHermitian.star_apply v z, hh.isHermitian.star_apply v w.1]; ring
  ⟨⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm T, ⟨hT_tr, hT_skew⟩⟩,
   ⟨fun u hu => by
      rcases (mem_negLine_iff z u).mp hu with ⟨c, rfl⟩
      have hTu : su21ToEnd ⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm T, ⟨hT_tr, hT_skew⟩⟩
          (c • z) = c • w.1 := by
        change T (c • z) = c • w.1; simp [T, φz, φw, div_self hzz, hzw]
      rw [hTu]; exact (posFrame h z).smul_mem c w.2,
    fun v hv => by
      have hvz : h v z = 0 := (mem_posFrame_iff h z v).mp hv
      have hTv : su21ToEnd ⟨(RestrictScalars.ringEquiv ℝ ℂ _).symm T, ⟨hT_tr, hT_skew⟩⟩ v =
          -(h v w.1 / h z z) • z := by
        change T v = -(h v w.1 / h z z) • z; simp [T, φz, φw, hvz]
      rw [hTv]; exact (negLine z).smul_mem _ hzL⟩⟩

private lemma cartanPHomToLie_apply {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) (f : negLine z →ₗ[ℂ] posFrame h z) (v : V) :
    su21ToEnd (cartanPHomToLie hh hz f).1 v =
      (h v z / h z z) • (f ⟨z, (mem_negLine_iff z z).mpr ⟨1, one_smul ℂ z⟩⟩ : V) -
      (h v (f ⟨z, (mem_negLine_iff z z).mpr ⟨1, one_smul ℂ z⟩⟩) / h z z) • z := rfl

/-- Real-linear isomorphism `p_x ≃ₗ[ℝ] Hom_ℂ(L_x, E_x)` at an interior point `z ∈ V_-`. -/
noncomputable def cartanP_equiv_hom {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : cartanP h z ≃ₗ[ℝ] (negLine z →ₗ[ℂ] posFrame h z) :=
  have _ := hh.finiteDimensional
  have hzz : h z z ≠ 0 := self_ne_zero_of_mem_VNeg hz
  have hzL : z ∈ negLine z := (mem_negLine_iff z z).mpr ⟨1, one_smul ℂ z⟩
  { toFun := fun p =>
      ((su21ToEnd p.1).comp (negLine z).subtype).codRestrict (posFrame h z) (fun u => p.2.1 u.1 u.2)
    invFun := cartanPHomToLie hh hz
    left_inv := fun p => Subtype.ext (su21LieAlg_ext (by
      ext v; have hc := isCompl_negLine_posFrame hz
      rcases Submodule.mem_sup.mp (by rw [hc.codisjoint.eq_top]; trivial :
        v ∈ negLine z ⊔ posFrame h z) with ⟨u, hu, w', hw', rfl⟩
      rcases (mem_negLine_iff z u).mp hu with ⟨c, rfl⟩
      have hwz : h z (su21ToEnd p.1 z) = 0 :=
        hh.isHermitian.eq_zero_comm.mp ((mem_posFrame_iff h z _).mp (p.2.1 z hzL))
      have h_on_w : -(h w' (su21ToEnd p.1 z) / h z z) • z = su21ToEnd p.1 w' := by
        rcases (mem_negLine_iff z _).mp (p.2.2 w' hw') with ⟨d, hd⟩
        have hskew := su21ToEnd_skew p.1 w' z; rw [← hd, map_smul, LinearMap.smul_apply] at hskew
        have hd' : d = -(h w' (su21ToEnd p.1 z) / h z z) := by
          rw [← mul_div_cancel_right₀ d hzz,
            show d * h z z = -(h w' (su21ToEnd p.1 z)) from by linear_combination hskew, neg_div]
        rw [← hd, hd']
      have hfz : (((((su21ToEnd p.1).comp (negLine z).subtype).codRestrict (posFrame h z)
          (fun u => p.2.1 u.1 u.2)) ⟨z, hzL⟩ : posFrame h z) : V) = su21ToEnd p.1 z := rfl
      have h_add : h (c • z + w') z = c * h z z := by
        simp [map_add, map_smul, (mem_posFrame_iff h z w').mp hw']
      have h_add2 : h (c • z + w') (su21ToEnd p.1 z) = h w' (su21ToEnd p.1 z) := by
        simp [map_add, map_smul, hwz]
      change su21ToEnd (cartanPHomToLie hh hz _).1 (c • z + w') = su21ToEnd p.1 (c • z + w')
      rw [cartanPHomToLie_apply, hfz, h_add, h_add2, mul_div_cancel_right₀ c hzz,
        sub_eq_add_neg, ← neg_smul, h_on_w, map_add, map_smul]))
    right_inv := fun f => by
      ext ⟨u, hu⟩; rcases (mem_negLine_iff z u).mp hu with ⟨c, rfl⟩
      have h_sub : (⟨c • z, (negLine z).smul_mem c hzL⟩ : negLine z) = c • ⟨z, hzL⟩ := rfl
      have hwz : h z (f ⟨z, hzL⟩ : V) = 0 :=
        hh.isHermitian.eq_zero_comm.mp ((mem_posFrame_iff h z _).mp (f ⟨z, hzL⟩).2)
      have h1 : h (c • z) z = c * h z z := by simp
      have h2 : h (c • z) (f ⟨z, hzL⟩ : V) = 0 := by simp [hwz]
      change su21ToEnd (cartanPHomToLie hh hz f).1 (c • z) = (f ⟨c • z, _⟩ : V)
      rw [cartanPHomToLie_apply, h1, h2, mul_div_cancel_right₀ c hzz, zero_div, zero_smul,
        sub_zero, h_sub]
      exact congrArg Subtype.val (f.map_smul c ⟨z, hzL⟩).symm
    map_add' := fun p₁ p₂ => by
      ext ⟨u, _⟩; change su21ToEnd (p₁.1 + p₂.1) u = su21ToEnd p₁.1 u + su21ToEnd p₂.1 u; simp
    map_smul' := fun r p => by
      ext ⟨u, _⟩; change su21ToEnd (r • p.1) u = (r : ℂ) • su21ToEnd p.1 u; simp }

theorem finrank_hom_complex {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : Module.finrank ℂ (negLine z →ₗ[ℂ] posFrame h z) = 2 := by
  have _ := hh.finiteDimensional; have _ := finiteDimensional_posFrame hh z
  rw [Module.finrank_linearMap, finrank_negLine hz, finrank_posFrame hh hz, one_mul]

theorem finrank_cartanP_real {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {z : V}
    (hz : z ∈ VNeg h) : Module.finrank ℝ (cartanP h z) = 4 := by
  have _ := hh.finiteDimensional; have _ := finiteDimensional_posFrame hh z
  rw [(cartanP_equiv_hom hh hz).finrank_eq, finrank_real_of_complex, finrank_hom_complex hh hz]

end CartanSplit

end

end Papers.arxiv_2606_26129

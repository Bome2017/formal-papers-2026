module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.PIEDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Dual $C_0$-Semigroup Construction via the Lumer--Phillips Theorem

Constructs the exponentially decaying dual $C_0$-semigroup associated with a dissipative
dual PIE operator inequality via the Lumer--Phillips theorem on a $P$-weighted Hilbert space.

## Main declarations

- `Papers.arxiv_2605_16631.dense_range_adjoint_of_injective`: an injective bounded linear
  operator on `RL2 m n` has densely ranging adjoint.
- `Papers.arxiv_2605_16631.dual_semigroup_of_lpi`: given an injective operator `T` with
  injective adjoint, a resolvent point `μ > -α`, a coercive self-adjoint weight `P`, and the
  dual LPI inequality, constructs an exponentially decaying dual semigroup `S_dual` and
  continuously differentiable resolvent orbits satisfying `T* (dx_dual r) = A_cl* (x_dual r)`.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace

/-! ### Generic Semigroup Helpers -/

private lemma linearPMap_eq_mem_and_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : X} (hx : x ∈ A.domain) :
    x ∈ B.domain ∧ A ⟨x, hx⟩ = B ⟨x, h ▸ hx⟩ := by
  subst h
  exact ⟨hx, rfl⟩

private lemma resolvent_eq_of_smul_sub_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (U : TauCeti.Semigroups.ContractionSemigroup X)
    {B : X →ₗ.[ℝ] X} (hUgen : U.toStronglyContinuousSemigroup.generator = B)
    {lam : ℝ} (hlam : 0 < lam) {x y : X} (hx : x ∈ B.domain)
    (hEq : lam • x - B ⟨x, hx⟩ = y) : U.resolvent lam hlam y = x := by
  have hxS : x ∈ U.toStronglyContinuousSemigroup.domain := by
    rw [← U.toStronglyContinuousSemigroup.generator_domain, hUgen]
    exact hx
  have hgen_apply : U.toStronglyContinuousSemigroup.generator
      ⟨x, by rw [U.toStronglyContinuousSemigroup.generator_domain]; exact hxS⟩ = B ⟨x, hx⟩ :=
    (linearPMap_eq_mem_and_apply hUgen
      (show x ∈ U.toStronglyContinuousSemigroup.generator.domain by
        rw [U.toStronglyContinuousSemigroup.generator_domain]; exact hxS)).2
  rw [← hEq, ← hgen_apply]
  exact U.resolventLeftInv lam hlam ⟨x, hxS⟩

private lemma realOperator_comm_resolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (U : TauCeti.Semigroups.ContractionSemigroup X)
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) (y : X) :
    U.toStronglyContinuousSemigroup.realOperator t (U.resolvent lam hlam y) =
      U.resolvent lam hlam (U.toStronglyContinuousSemigroup.realOperator t y) := by
  let S := U.toStronglyContinuousSemigroup
  rw [U.resolvent_apply lam hlam y, U.resolvent_apply lam hlam (S.realOperator t y)]
  have hint : IntegrableOn (fun s => Real.exp (-(lam * s)) • S.realOperator s y) (Set.Ioi 0) :=
    S.integrableOn_resolvent_integrand U.hasGrowthBound lam (by simpa using hlam) y
  rw [← (S.realOperator t).integral_comp_comm hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [map_smul, ← S.realOperator_add_apply t s ht hs.le y, add_comm t s,
    S.realOperator_add_apply s t hs.le ht y]

private lemma scaled_orbit_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (U : TauCeti.Semigroups.ContractionSemigroup X)
    (α : ℝ) (y : U.toStronglyContinuousSemigroup.domain) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt
      (fun s => Real.exp (-α * s) • U.toStronglyContinuousSemigroup.realOperator s (y : X))
      (((-α) * Real.exp (-α * r)) • U.toStronglyContinuousSemigroup.realOperator r (y : X) +
        Real.exp (-α * r) • U.toStronglyContinuousSemigroup.realOperator r
          (U.toStronglyContinuousSemigroup.generator
            ⟨y, by rw [U.toStronglyContinuousSemigroup.generator_domain]; exact y.2⟩))
      (Set.Ici 0) r := by
  have hexp : HasDerivWithinAt (fun s => Real.exp (-α * s))
      ((-α) * Real.exp (-α * r)) (Set.Ici 0) r := by
    have h1 : HasDerivAt (fun s => -α * s) (-α) r := by
      simpa using (hasDerivAt_id r).const_mul (-α)
    simpa only [mul_comm] using h1.exp.hasDerivWithinAt (s := Set.Ici 0)
  have horb := U.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_Ici y hr
  rw [U.toStronglyContinuousSemigroup.realOperator_generator_map y] at horb
  exact (hexp.smul horb).congr_deriv (add_comm _ _)

/-! ### Dense Range of the Adjoint of an Injective Operator -/

public section

/-- An injective bounded linear operator on `RL2 m n` has densely ranging adjoint. -/
theorem dense_range_adjoint_of_injective {m n : ℕ}
    (T : RL2 m n →L[ℝ] RL2 m n) (hT : Function.Injective T) :
    Dense (Set.range T.adjoint) := by
  let K : Submodule ℝ (RL2 m n) := LinearMap.range T.adjoint.toLinearMap
  have hKorth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hTw : T w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have h0 := (Submodule.mem_orthogonal K w).mp hw (T.adjoint (T w)) ⟨T w, rfl⟩
      rwa [ContinuousLinearMap.adjoint_inner_left] at h0
    exact hT (hTw.trans (map_zero T).symm)
  have hcl : K.topologicalClosure = ⊤ := by
    have hcl_orth : K.topologicalClosureᗮ = ⊥ :=
      le_bot_iff.mp (hKorth ▸ Submodule.orthogonal_le K.le_topologicalClosure)
    have : CompleteSpace K.topologicalClosure := K.isClosed_topologicalClosure.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal K.topologicalClosure, hcl_orth,
      Submodule.bot_orthogonal_eq_top]
  exact (Submodule.dense_iff_topologicalClosure_eq_top).mpr hcl

end

/-! ### $P$-Weighted Real Hilbert Space and Shifted Dual Generator -/

section PWeightedSpace

private structure PWeight (m n : ℕ) where
  P : RL2 m n →L[ℝ] RL2 m n
  δ : ℝ
  hδ : 0 < δ
  hPsa : P.adjoint = P
  hPcoerc : OpCoercive P δ

private structure PWeighted {m n : ℕ} (pw : PWeight m n) where
  val : RL2 m n

variable {m n : ℕ}

private theorem PWeighted.ext {pw : PWeight m n} {x y : PWeighted pw}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable local instance instAddCommGroupPWeighted {pw : PWeight m n} :
    AddCommGroup (PWeighted pw) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  sub_eq_add_neg _ _ := PWeighted.ext (sub_eq_add_neg _ _)
  add_assoc _ _ _ := PWeighted.ext (add_assoc _ _ _)
  zero_add _ := PWeighted.ext (zero_add _)
  add_zero _ := PWeighted.ext (add_zero _)
  nsmul_zero _ := PWeighted.ext (zero_nsmul _)
  nsmul_succ _ _ := PWeighted.ext (succ_nsmul _ _)
  zsmul_zero' _ := PWeighted.ext (zero_zsmul _)
  zsmul_succ' n x := PWeighted.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := PWeighted.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel _ := PWeighted.ext (neg_add_cancel _)
  add_comm _ _ := PWeighted.ext (add_comm _ _)

noncomputable local instance instModulePWeighted {pw : PWeight m n} :
    Module ℝ (PWeighted pw) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := PWeighted.ext (one_smul ℝ _)
  mul_smul _ _ _ := PWeighted.ext (mul_smul _ _ _)
  smul_zero _ := PWeighted.ext (smul_zero _)
  smul_add _ _ _ := PWeighted.ext (smul_add _ _ _)
  add_smul _ _ _ := PWeighted.ext (add_smul _ _ _)
  zero_smul _ := PWeighted.ext (zero_smul ℝ _)

@[instance_reducible]
private noncomputable def pWeightedCore (pw : PWeight m n) :
    InnerProductSpace.Core ℝ (PWeighted pw) where
  inner x y := ⟪x.val, pw.P y.val⟫_ℝ
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [← ContinuousLinearMap.adjoint_inner_left, pw.hPsa, real_inner_comm]
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact le_trans (mul_nonneg pw.hδ.le (sq_nonneg ‖x.val‖)) (pw.hPcoerc x.val)
  definite x hx := by
    have h1 : pw.δ * ‖x.val‖ ^ 2 ≤ 0 := by linarith [pw.hPcoerc x.val]
    have h3 : pw.δ * ‖x.val‖ ^ 2 = 0 :=
      le_antisymm h1 (mul_nonneg pw.hδ.le (sq_nonneg ‖x.val‖))
    exact PWeighted.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h3).resolve_left pw.hδ.ne')))
  add_left x y z := inner_add_left x.val y.val (pw.P z.val)
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    exact inner_smul_left x.val (pw.P y.val) r

noncomputable local instance instNormedAddCommGroupPWeighted {pw : PWeight m n} :
    NormedAddCommGroup (PWeighted pw) :=
  (pWeightedCore pw).toNormedAddCommGroup

noncomputable local instance instInnerProductSpacePWeighted {pw : PWeight m n} :
    InnerProductSpace ℝ (PWeighted pw) :=
  InnerProductSpace.ofCore (pWeightedCore pw).toCore

private lemma pWeighted_inner_eq {pw : PWeight m n} (x y : PWeighted pw) :
    ⟪x, y⟫_ℝ = ⟪x.val, pw.P y.val⟫_ℝ := rfl

private lemma pWeighted_norm_sq {pw : PWeight m n} (x : PWeighted pw) :
    ‖x‖ ^ 2 = ⟪x.val, pw.P x.val⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, pWeighted_inner_eq]

private lemma pWeighted_norm_val_le {pw : PWeight m n} (x : PWeighted pw) :
    ‖x.val‖ ≤ (Real.sqrt pw.δ)⁻¹ * ‖x‖ := by
  have hpos : 0 < Real.sqrt pw.δ := Real.sqrt_pos.mpr pw.hδ
  have hlow : Real.sqrt pw.δ * ‖x.val‖ ≤ ‖x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [mul_pow, Real.sq_sqrt pw.hδ.le, pWeighted_norm_sq]
    exact pw.hPcoerc x.val
  calc ‖x.val‖ = (Real.sqrt pw.δ)⁻¹ * (Real.sqrt pw.δ * ‖x.val‖) := by field_simp [hpos.ne']
    _ ≤ (Real.sqrt pw.δ)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)

private lemma pWeighted_norm_upper {pw : PWeight m n} (x : PWeighted pw) :
    ‖x‖ ≤ Real.sqrt ‖pw.P‖ * ‖x.val‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (norm_nonneg pw.P), pWeighted_norm_sq]
  calc ⟪x.val, pw.P x.val⟫_ℝ ≤ ‖x.val‖ * ‖pw.P x.val‖ := real_inner_le_norm x.val (pw.P x.val)
    _ ≤ ‖x.val‖ * (‖pw.P‖ * ‖x.val‖) :=
        mul_le_mul_of_nonneg_left (pw.P.le_opNorm x.val) (norm_nonneg x.val)
    _ = ‖pw.P‖ * ‖x.val‖ ^ 2 := by ring

private noncomputable def toPWeighted (pw : PWeight m n) : RL2 m n ≃L[ℝ] PWeighted pw :=
  let e : RL2 m n ≃ₗ[ℝ] PWeighted pw :=
    ⟨⟨⟨fun u => ⟨u⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x => x.val, fun _ => rfl, fun _ => rfl⟩
  { e with
    continuous_toFun :=
      (e.toLinearMap.mkContinuous (Real.sqrt ‖pw.P‖) fun u =>
        pWeighted_norm_upper (pw := pw) ⟨u⟩).continuous
    continuous_invFun :=
      (e.symm.toLinearMap.mkContinuous (Real.sqrt pw.δ)⁻¹ fun x =>
        pWeighted_norm_val_le x).continuous }

noncomputable local instance instCompleteSpacePWeighted {pw : PWeight m n} :
    CompleteSpace (PWeighted pw) := by
  let e := toPWeighted pw
  refine ⟨fun {f} hf => ?_⟩
  obtain ⟨u, hu⟩ := CompleteSpace.complete (hf.map e.symm.toContinuousLinearMap.uniformContinuous)
  have h1 : Tendsto (fun y => e (e.symm y)) f (nhds (e u)) := (e.continuous.tendsto u).comp hu
  exact ⟨e u, show Tendsto (fun y => y) f (nhds (e u)) by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h1⟩

private noncomputable def dualDomain (pw : PWeight m n) (T : RL2 m n →L[ℝ] RL2 m n) :
    Submodule ℝ (PWeighted pw) :=
  (LinearMap.range T.adjoint.toLinearMap).map (toPWeighted pw).toLinearMap

private lemma mem_dualDomain_iff (pw : PWeight m n) (T : RL2 m n →L[ℝ] RL2 m n)
    (z : PWeighted pw) :
    z ∈ dualDomain pw T ↔ ∃ v : RL2 m n, toPWeighted pw (T.adjoint v) = z := by
  simp only [dualDomain, Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨_, ⟨v, hv⟩, h⟩ => ⟨v, hv.symm ▸ h⟩, fun ⟨v, h⟩ => ⟨T.adjoint v, ⟨v, rfl⟩, h⟩⟩

private noncomputable def dualPreimage (pw : PWeight m n) (T : RL2 m n →L[ℝ] RL2 m n)
    (z : dualDomain pw T) : RL2 m n :=
  Classical.choose ((mem_dualDomain_iff pw T z.1).mp z.2)

private lemma toPWeighted_Tadj_dualPreimage (pw : PWeight m n) (T : RL2 m n →L[ℝ] RL2 m n)
    (z : dualDomain pw T) :
    toPWeighted pw (T.adjoint (dualPreimage pw T z)) = z.1 :=
  Classical.choose_spec ((mem_dualDomain_iff pw T z.1).mp z.2)

private lemma dualPreimage_toPWeighted (pw : PWeight m n) (T : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (v : RL2 m n)
    (hv : toPWeighted pw (T.adjoint v) ∈ dualDomain pw T) :
    dualPreimage pw T ⟨toPWeighted pw (T.adjoint v), hv⟩ = v :=
  hTadj_inj ((toPWeighted pw).injective
    (toPWeighted_Tadj_dualPreimage pw T ⟨toPWeighted pw (T.adjoint v), hv⟩))

private noncomputable def dualShiftOp (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (α : ℝ) :
    PWeighted pw →ₗ.[ℝ] PWeighted pw where
  domain := dualDomain pw T
  toFun :=
    { toFun := fun z =>
        toPWeighted pw (A_cl.adjoint (dualPreimage pw T z) + α • T.adjoint (dualPreimage pw T z))
      map_add' := fun z₁ z₂ => by
        have hadd : dualPreimage pw T (z₁ + z₂) = dualPreimage pw T z₁ + dualPreimage pw T z₂ := by
          apply hTadj_inj; apply (toPWeighted pw).injective
          rw [map_add, map_add, toPWeighted_Tadj_dualPreimage, toPWeighted_Tadj_dualPreimage,
            toPWeighted_Tadj_dualPreimage]; rfl
        rw [← map_add]; congr 1
        rw [hadd, map_add, map_add, smul_add]; abel
      map_smul' := fun c z => by
        have hsmul : dualPreimage pw T (c • z) = c • dualPreimage pw T z := by
          apply hTadj_inj; apply (toPWeighted pw).injective
          rw [map_smul, map_smul, toPWeighted_Tadj_dualPreimage, toPWeighted_Tadj_dualPreimage]
          rfl
        change toPWeighted pw _ = c • toPWeighted pw _
        rw [← (toPWeighted pw).map_smul]; congr 1
        rw [hsmul, map_smul, map_smul, smul_add, smul_comm c α] }

private lemma dualShiftOp_apply (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (α : ℝ) (v : RL2 m n)
    (hv : toPWeighted pw (T.adjoint v) ∈ (dualShiftOp pw T A_cl hTadj_inj α).domain) :
    dualShiftOp pw T A_cl hTadj_inj α ⟨toPWeighted pw (T.adjoint v), hv⟩ =
      toPWeighted pw (A_cl.adjoint v + α • T.adjoint v) := by
  change toPWeighted pw (A_cl.adjoint (dualPreimage pw T ⟨toPWeighted pw (T.adjoint v), hv⟩) +
    α • T.adjoint (dualPreimage pw T ⟨toPWeighted pw (T.adjoint v), hv⟩)) = _
  rw [dualPreimage_toPWeighted pw T hTadj_inj v hv]

private lemma dense_dualShiftOp_domain (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hT_inj : Function.Injective T) (hTadj_inj : Function.Injective T.adjoint) (α : ℝ) :
    Dense ((dualShiftOp pw T A_cl hTadj_inj α).domain : Set (PWeighted pw)) := by
  let e := toPWeighted pw
  have hset : ((dualShiftOp pw T A_cl hTadj_inj α).domain : Set _) = e '' Set.range T.adjoint := by
    ext z
    simp only [SetLike.mem_coe, dualShiftOp, mem_dualDomain_iff, Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨v, h⟩ => ⟨T.adjoint v, ⟨v, rfl⟩, h⟩, fun ⟨_, ⟨v, hv⟩, h⟩ => ⟨v, hv.symm ▸ h⟩⟩
  rw [hset]
  exact e.surjective.denseRange.dense_image e.continuous (dense_range_adjoint_of_injective T hT_inj)

private lemma isDissipative_dualShiftOp (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (α : ℝ)
    (hLPI : OpNonpos
      (A_cl.comp (pw.P.comp T.adjoint) + T.comp (pw.P.comp A_cl.adjoint) +
        (2 * α) • (T.comp (pw.P.comp T.adjoint)))) :
    TauCeti.Semigroups.IsDissipative (dualShiftOp pw T A_cl hTadj_inj α) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro z
  set v := dualPreimage pw T z
  have hz_eq : (z : PWeighted pw) = toPWeighted pw (T.adjoint v) :=
    (toPWeighted_Tadj_dualPreimage pw T z).symm
  have hinner : ⟪dualShiftOp pw T A_cl hTadj_inj α z, (z : PWeighted pw)⟫_ℝ =
      ⟪A_cl.adjoint v, pw.P (T.adjoint v)⟫_ℝ + α * ⟪T.adjoint v, pw.P (T.adjoint v)⟫_ℝ := by
    rw [hz_eq, pWeighted_inner_eq]
    change ⟪A_cl.adjoint v + α • T.adjoint v, pw.P (T.adjoint v)⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left]
  have hquad := hLPI v
  have h1 : ⟪v, (A_cl.comp (pw.P.comp T.adjoint)) v⟫_ℝ =
      ⟪A_cl.adjoint v, pw.P (T.adjoint v)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪v, (T.comp (pw.P.comp A_cl.adjoint)) v⟫_ℝ =
      ⟪A_cl.adjoint v, pw.P (T.adjoint v)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.adjoint_inner_left pw.P,
      pw.hPsa, real_inner_comm]
  have h3 : ⟪v, ((2 * α) • (T.comp (pw.P.comp T.adjoint))) v⟫_ℝ =
      2 * α * ⟪T.adjoint v, pw.P (T.adjoint v)⟫_ℝ := by
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left T]
  simp only [add_apply, inner_add_right, h1, h2, h3] at hquad
  linarith

private lemma dualShiftOp_lam_sub (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (α μ : ℝ) (v : RL2 m n)
    (hv : toPWeighted pw (T.adjoint v) ∈ (dualShiftOp pw T A_cl hTadj_inj α).domain) :
    (μ + α) • toPWeighted pw (T.adjoint v) -
        dualShiftOp pw T A_cl hTadj_inj α ⟨toPWeighted pw (T.adjoint v), hv⟩ =
      toPWeighted pw ((μ • T - A_cl).adjoint v) := by
  rw [dualShiftOp_apply pw T A_cl hTadj_inj α v hv, ← map_smul, ← map_sub]
  congr 1
  simp only [map_sub, map_smul, sub_apply, smul_apply]
  module

private noncomputable def dualRes {T A_cl : RL2 m n →L[ℝ] RL2 m n} {μ : ℝ}
    (hres : IsUnit (μ • T - A_cl)) : RL2 m n →L[ℝ] RL2 m n :=
  ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n).adjoint

private lemma resolvent_adjoint_right_inv {T A_cl : RL2 m n →L[ℝ] RL2 m n} {μ : ℝ}
    (hres : IsUnit (μ • T - A_cl)) :
    (μ • T - A_cl).adjoint.comp (dualRes hres) = ContinuousLinearMap.id ℝ (RL2 m n) := by
  have hmul : ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n).comp
      (μ • T - A_cl) = ContinuousLinearMap.id ℝ (RL2 m n) := by
    have h1 : ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n) *
        (hres.unit : RL2 m n →L[ℝ] RL2 m n) = 1 := Units.inv_mul hres.unit
    simpa only [hres.unit_spec, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h1
  have hadj := congr_arg ContinuousLinearMap.adjoint hmul
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hadj

private lemma dualShiftOp_lam_sub_dualRes (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) (α : ℝ) {μ : ℝ} (hres : IsUnit (μ • T - A_cl))
    (y : PWeighted pw) :
    let z := toPWeighted pw (T.adjoint (dualRes hres ((toPWeighted pw).symm y)))
    ∀ hz : z ∈ (dualShiftOp pw T A_cl hTadj_inj α).domain,
      (μ + α) • z - dualShiftOp pw T A_cl hTadj_inj α ⟨z, hz⟩ = y := by
  intro z hz
  rw [dualShiftOp_lam_sub pw T A_cl hTadj_inj α μ _ hz]
  have hcomp : (μ • T - A_cl).adjoint (dualRes hres ((toPWeighted pw).symm y)) =
      (toPWeighted pw).symm y := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (resolvent_adjoint_right_inv hres) ((toPWeighted pw).symm y)
  rw [hcomp, (toPWeighted pw).apply_symm_apply]

private lemma isMDissipative_dualShiftOp (pw : PWeight m n) (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hTadj_inj : Function.Injective T.adjoint) {α μ : ℝ} (hμ : -α < μ)
    (hres : IsUnit (μ • T - A_cl))
    (hLPI : OpNonpos
      (A_cl.comp (pw.P.comp T.adjoint) + T.comp (pw.P.comp A_cl.adjoint) +
        (2 * α) • (T.comp (pw.P.comp T.adjoint)))) :
    TauCeti.Semigroups.IsMDissipative (dualShiftOp pw T A_cl hTadj_inj α) := by
  refine (isDissipative_dualShiftOp pw T A_cl hTadj_inj α hLPI).isMDissipative
    (show 0 < μ + α by linarith) fun y => ?_
  have hv : toPWeighted pw (T.adjoint (dualRes hres ((toPWeighted pw).symm y))) ∈
      (dualShiftOp pw T A_cl hTadj_inj α).domain :=
    (mem_dualDomain_iff pw T _).mpr ⟨dualRes hres ((toPWeighted pw).symm y), rfl⟩
  exact ⟨⟨_, hv⟩, dualShiftOp_lam_sub_dualRes pw T A_cl hTadj_inj α hres y hv⟩

private lemma resolvent_eq_dualShiftOp (pw : PWeight m n)
    {T A_cl : RL2 m n →L[ℝ] RL2 m n} {hTadj_inj : Function.Injective T.adjoint}
    {α μ : ℝ} (hμ : -α < μ) (hres : IsUnit (μ • T - A_cl))
    (U : TauCeti.Semigroups.ContractionSemigroup (PWeighted pw))
    (hUgen : U.toStronglyContinuousSemigroup.generator = dualShiftOp pw T A_cl hTadj_inj α)
    (y : PWeighted pw) :
    U.resolvent (μ + α) (by linarith) y =
      toPWeighted pw (T.adjoint (dualRes hres ((toPWeighted pw).symm y))) := by
  have hmem : toPWeighted pw (T.adjoint (dualRes hres ((toPWeighted pw).symm y))) ∈
      (dualShiftOp pw T A_cl hTadj_inj α).domain :=
    (mem_dualDomain_iff pw T _).mpr ⟨dualRes hres ((toPWeighted pw).symm y), rfl⟩
  exact resolvent_eq_of_smul_sub_eq U hUgen (by linarith) hmem
    (dualShiftOp_lam_sub_dualRes pw T A_cl hTadj_inj α hres y hmem)

private noncomputable def scaledDualSemigroup (pw : PWeight m n)
    (U : TauCeti.Semigroups.ContractionSemigroup (PWeighted pw)) (α t : ℝ) :
    RL2 m n →L[ℝ] RL2 m n :=
  Real.exp (-α * t) •
    ((toPWeighted pw).symm.toContinuousLinearMap.comp
      ((U.toStronglyContinuousSemigroup.realOperator t).comp
        (toPWeighted pw).toContinuousLinearMap))

private lemma norm_scaledDualSemigroup_le (pw : PWeight m n)
    (U : TauCeti.Semigroups.ContractionSemigroup (PWeighted pw)) (α t : ℝ) :
    ‖scaledDualSemigroup pw U α t‖ ≤ Real.sqrt (‖pw.P‖ / pw.δ) * Real.exp (-α * t) := by
  let e := toPWeighted pw
  let S := U.toStronglyContinuousSemigroup
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) fun w => ?_
  have hsqrt_pos : 0 < Real.sqrt pw.δ := Real.sqrt_pos.mpr pw.hδ
  have h2 : ‖S.realOperator t (e w)‖ ≤ ‖e w‖ :=
    le_trans ((S.realOperator t).le_opNorm (e w))
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (U.contracting_real t) (norm_nonneg (e w)))
  have h4 : ‖e.symm (S.realOperator t (e w))‖ ≤ Real.sqrt (‖pw.P‖ / pw.δ) * ‖w‖ := by
    calc ‖e.symm (S.realOperator t (e w))‖
        ≤ (Real.sqrt pw.δ)⁻¹ * ‖S.realOperator t (e w)‖ := pWeighted_norm_val_le _
      _ ≤ (Real.sqrt pw.δ)⁻¹ * ‖e w‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsqrt_pos.le)
      _ ≤ (Real.sqrt pw.δ)⁻¹ * (Real.sqrt ‖pw.P‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (pWeighted_norm_upper (e w)) (inv_nonneg.mpr hsqrt_pos.le)
      _ = Real.sqrt (‖pw.P‖ / pw.δ) * ‖w‖ := by rw [Real.sqrt_div (norm_nonneg pw.P)]; ring
  calc ‖scaledDualSemigroup pw U α t w‖
      = Real.exp (-α * t) * ‖e.symm (S.realOperator t (e w))‖ := by
        change ‖Real.exp (-α * t) • e.symm (S.realOperator t (e w))‖ = _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (-α * t) * (Real.sqrt (‖pw.P‖ / pw.δ) * ‖w‖) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = Real.sqrt (‖pw.P‖ / pw.δ) * Real.exp (-α * t) * ‖w‖ := by ring

private lemma dual_orbit_exists (pw : PWeight m n)
    (T A_cl : RL2 m n →L[ℝ] RL2 m n) (hTadj_inj : Function.Injective T.adjoint)
    {α μ : ℝ} (hμ : -α < μ) (hres : IsUnit (μ • T - A_cl))
    (U : TauCeti.Semigroups.ContractionSemigroup (PWeighted pw))
    (hUgen : U.toStronglyContinuousSemigroup.generator = dualShiftOp pw T A_cl hTadj_inj α)
    (v₀ : RL2 m n) :
    let x_dual : ℝ → RL2 m n := fun r => dualRes hres (scaledDualSemigroup pw U α r (T.adjoint v₀))
    ∃ dx_dual : ℝ → RL2 m n,
      ContinuousOn dx_dual (Set.Ici 0) ∧
      (∀ r : ℝ, 0 ≤ r → HasDerivWithinAt x_dual (dx_dual r) (Set.Ici 0) r) ∧
      (∀ r : ℝ, 0 ≤ r → T.adjoint (dx_dual r) = A_cl.adjoint (x_dual r)) := by
  dsimp only
  let e := toPWeighted pw
  let S := U.toStronglyContinuousSemigroup
  let B := dualShiftOp pw T A_cl hTadj_inj α
  let R_μ := dualRes hres
  let S_dual := scaledDualSemigroup pw U α
  have hdom_eq : S.domain = B.domain := by rw [← S.generator_domain, hUgen]
  have hlam : 0 < μ + α := by linarith
  have hS_comm : ∀ {t : ℝ}, 0 ≤ t → ∀ w : RL2 m n,
      T.adjoint (R_μ (S_dual t w)) = S_dual t (T.adjoint (R_μ w)) := by
    intro t ht w
    have hres_y := resolvent_eq_dualShiftOp pw hμ hres U hUgen
    have h1 : T.adjoint (R_μ (S_dual t w)) =
        Real.exp (-α * t) • e.symm (U.resolvent (μ + α) hlam (S.realOperator t (e w))) := by
      simp only [S_dual, scaledDualSemigroup, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, map_smul]
      congr 1; rw [hres_y, e.symm_apply_apply]
    rw [h1, ← realOperator_comm_resolvent U hlam ht (e w), hres_y, e.symm_apply_apply]; rfl
  let y₀ : S.domain := ⟨e (T.adjoint v₀), hdom_eq ▸ (mem_dualDomain_iff pw T _).mpr ⟨v₀, rfl⟩⟩
  let g₀ : PWeighted pw := S.generator ⟨y₀, by rw [S.generator_domain]; exact y₀.2⟩
  let L : PWeighted pw →L[ℝ] RL2 m n := R_μ.comp e.symm.toContinuousLinearMap
  let dx_dual : ℝ → RL2 m n := fun r =>
    L (((-α) * Real.exp (-α * r)) • S.realOperator r (y₀ : PWeighted pw) +
      Real.exp (-α * r) • S.realOperator r g₀)
  refine ⟨dx_dual, ?_, fun r hr =>
      L.hasFDerivAt.comp_hasDerivWithinAt r (scaled_orbit_hasDerivWithinAt U α y₀ hr), ?_⟩
  · refine (L.continuous.comp (Continuous.add ?_ ?_)).continuousOn
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).smul (S.continuous_realOperator_apply y₀))
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).smul (S.continuous_realOperator_apply g₀))
  · intro r hr
    have hLHS : HasDerivWithinAt (fun s => T.adjoint (R_μ (S_dual s (T.adjoint v₀))))
        (T.adjoint (dx_dual r)) (Set.Ici 0) r :=
      T.adjoint.hasFDerivAt.comp_hasDerivWithinAt r
        (L.hasFDerivAt.comp_hasDerivWithinAt r (scaled_orbit_hasDerivWithinAt U α y₀ hr))
    let y₁ : S.domain := ⟨e (T.adjoint (R_μ (T.adjoint v₀))),
      hdom_eq ▸ (mem_dualDomain_iff pw T _).mpr ⟨R_μ (T.adjoint v₀), rfl⟩⟩
    have hcomm_eq : ∀ s : ℝ, 0 ≤ s →
        T.adjoint (R_μ (S_dual s (T.adjoint v₀))) =
          (e.symm.toContinuousLinearMap ∘
            fun t => Real.exp (-α * t) • S.realOperator t (y₁ : PWeighted pw)) s := by
      intro s hs
      rw [hS_comm hs (T.adjoint v₀)]
      simp only [S_dual, scaledDualSemigroup, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Function.comp_apply, map_smul, y₁]
      rfl
    have hRHS : HasDerivWithinAt (fun s => T.adjoint (R_μ (S_dual s (T.adjoint v₀))))
        (e.symm (((-α) * Real.exp (-α * r)) • S.realOperator r (y₁ : PWeighted pw) +
          Real.exp (-α * r) • S.realOperator r
            (S.generator ⟨y₁, by rw [S.generator_domain]; exact y₁.2⟩)))
        (Set.Ici 0) r :=
      (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r
        (scaled_orbit_hasDerivWithinAt U α y₁ hr)).congr (fun s hs => hcomm_eq s hs) (hcomm_eq r hr)
    have huniq := (hLHS.derivWithin (uniqueDiffOn_Ici (0 : ℝ) r hr)).symm.trans
      (hRHS.derivWithin (uniqueDiffOn_Ici (0 : ℝ) r hr))
    let x_r : RL2 m n := R_μ (S_dual r (T.adjoint v₀))
    have hscale_eq :
        Real.exp (-α * r) • S.realOperator r (y₁ : PWeighted pw) = e (T.adjoint x_r) := by
      apply e.symm.injective; rw [e.symm_apply_apply,
        map_smul]; exact (hS_comm hr (T.adjoint v₀)).symm
    have hy1r_mem : S.realOperator r (y₁ : PWeighted pw) ∈ B.domain :=
      hdom_eq ▸ S.realOperator_mem_domain y₁.2
    have hgen_r : S.realOperator r (S.generator ⟨y₁, by rw [S.generator_domain]; exact y₁.2⟩) =
        B ⟨S.realOperator r (y₁ : PWeighted pw), hy1r_mem⟩ := by
      rw [← S.realOperator_generator_map y₁]
      exact (linearPMap_eq_mem_and_apply hUgen
        (show S.realOperator r (y₁ : PWeighted pw) ∈ S.generator.domain by
          rw [S.generator_domain]; exact S.realOperator_mem_domain y₁.2)).2
    have hB_scale : Real.exp (-α * r) • B ⟨S.realOperator r (y₁ : PWeighted pw), hy1r_mem⟩ =
        e (A_cl.adjoint x_r + α • T.adjoint x_r) := by
      have hmem_xr : e (T.adjoint x_r) ∈ B.domain := (mem_dualDomain_iff pw T _).mpr ⟨x_r, rfl⟩
      rw [← B.map_smul]
      have hsub_eq : (Real.exp (-α * r) • ⟨S.realOperator r (y₁ : PWeighted pw), hy1r_mem⟩ :
          B.domain) = ⟨e (T.adjoint x_r), hmem_xr⟩ := Subtype.ext hscale_eq
      rw [hsub_eq, dualShiftOp_apply pw T A_cl hTadj_inj α x_r hmem_xr]
    rw [huniq, hgen_r, hB_scale, mul_smul, hscale_eq, map_add, map_smul,
      e.symm_apply_apply, e.symm_apply_apply]
    module

end PWeightedSpace

public section

/-- Construction of the exponentially decaying dual $C_0$-semigroup and its continuously
differentiable resolvent orbits from the dual LPI operator inequality via the Lumer--Phillips
theorem on the $P$-weighted Hilbert space. -/
theorem dual_semigroup_of_lpi {m n : ℕ}
    (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hT_inj : Function.Injective T)
    (hTadj_inj : Function.Injective T.adjoint)
    {δ α μ : ℝ} (hδ : 0 < δ) (_hα : 0 < α) (hμ : -α < μ)
    (hres : IsUnit (μ • T - A_cl))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (hPsa : P.adjoint = P)
    (hPcoerc : OpCoercive P δ)
    (hLPI : OpNonpos
      (A_cl.comp (P.comp T.adjoint) + T.comp (P.comp A_cl.adjoint) +
        (2 * α) • (T.comp (P.comp T.adjoint)))) :
    ∃ (S_dual : ℝ → RL2 m n →L[ℝ] RL2 m n),
      S_dual 0 = ContinuousLinearMap.id ℝ (RL2 m n) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S_dual t‖ ≤ Real.sqrt (‖P‖ / δ) * Real.exp (-α * t)) ∧
      ∀ v₀ : RL2 m n,
        let R_μ : RL2 m n →L[ℝ] RL2 m n :=
          ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n).adjoint
        let x_dual : ℝ → RL2 m n := fun r => R_μ (S_dual r (T.adjoint v₀))
        ∃ dx_dual : ℝ → RL2 m n,
          ContinuousOn dx_dual (Set.Ici 0) ∧
          (∀ r : ℝ, 0 ≤ r → HasDerivWithinAt x_dual (dx_dual r) (Set.Ici 0) r) ∧
          (∀ r : ℝ, 0 ≤ r → T.adjoint (dx_dual r) = A_cl.adjoint (x_dual r)) := by
  let pw : PWeight m n := ⟨P, δ, hδ, hPsa, hPcoerc⟩
  let _ := instAddCommGroupPWeighted (pw := pw)
  let _ := instModulePWeighted (pw := pw)
  let _ := instNormedAddCommGroupPWeighted (pw := pw)
  let _ := instInnerProductSpacePWeighted (pw := pw)
  let _ := instCompleteSpacePWeighted (pw := pw)
  have hB_dense := dense_dualShiftOp_domain pw T A_cl hT_inj hTadj_inj α
  have hB_mdiss := isMDissipative_dualShiftOp pw T A_cl hTadj_inj hμ hres hLPI
  obtain ⟨U, hUgen⟩ := hB_mdiss.exists_contractionSemigroup_generator_eq hB_dense
  refine ⟨scaledDualSemigroup pw U α, ?_, fun t _ => norm_scaledDualSemigroup_le pw U α t,
    fun v₀ => dual_orbit_exists pw T A_cl hTadj_inj hμ hres U hUgen v₀⟩
  ext w
  simp [scaledDualSemigroup, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero]

end

end Papers.arxiv_2605_16631

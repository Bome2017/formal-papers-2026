module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.OrderUnitAndOperatorSystem

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Subsystems and Quotients of Operator Systems in Duality

Formalization of Section 3.4 Theorem 3.4 (`\label{thm:real}`, lines 622–651) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- Subsystem operator systems `OperatorSystem.comap`, weak-closure quotient duals
  `OperatorSystem.quotientDual`, and duality of subsystems and quotients
  `operatorSystemDuality_comap_quotientDual` (Theorem 3.4, first statement).
- Matrix-level quotient weak topology `isQuotientMap_ampMap_inducedQuotientPairing`, explicit
  quotient operator system `OperatorSystem.quotient`, quotient-topology closure identification
  `OperatorSystem.quotient_cone_eq_quotientTopology_closure`, explicit duality
  `operatorSystemDuality_quotient`, and `operatorSystemDuality_annihilator_quotient`
  (Theorem 3.4, second statement).

## Main declarations

- `Papers.arxiv_2608_16395.OperatorSystem.comap`,
  `Papers.arxiv_2608_16395.OperatorSystem.quotientDual`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_comap_quotientDual`: Theorem 3.4 (subsystems).
- `Papers.arxiv_2608_16395.OperatorSystem.quotient`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_quotient`,
  `Papers.arxiv_2608_16395.OperatorSystem.quotient_cone_eq_quotientTopology_closure`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_annihilator_quotient`: Theorem 3.4 (quotients).

## Source correspondence

- `duality.tex`, Section 3.4 (`\label{thm:real}`, lines 622–651).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology

namespace Papers.arxiv_2608_16395

section SubsystemsAndQuotientsTheorem

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Induced subsystem operator system on `U` along an injective linear map `ι : U →ₗ[ℝ] V`
satisfying `ι e_U = C.unit` (Theorem 3.4, lines 625–627). -/
def OperatorSystem.comap {U : Type*} [AddCommGroup U] [Module ℝ U]
    (C : OperatorSystem V) (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι)
    (e_U : U) (he_U : ι e_U = C.unit) : OperatorSystem U where
  cone m := (C.cone m).comap (ampMap m ι)
  unit := e_U
  aous m :=
    { cone := (C.cone m).comap (ampMap m ι)
      unit := herUnit m e_U
      unit_mem := by
        change ampMap m ι (herUnit m e_U) ∈ C.cone m
        rw [herUnit_def, ampMap_tmul, he_U, ← herUnit_def, ← C.aous_unit, ← C.aous_cone]
        exact (C.aous m).unit_mem
      salient := fun u hu hnegu ↦ by
        apply ampMap_injective hι m
        rw [map_zero]
        have h1 : ampMap m ι u ∈ (C.aous m).cone := by rw [C.aous_cone]; exact hu
        have h2 : -(ampMap m ι u) ∈ (C.aous m).cone := by
          rw [← map_neg, C.aous_cone]; exact hnegu
        exact (C.aous m).salient _ h1 h2
      orderUnit := fun u ↦ by
        obtain ⟨r, hr, hru⟩ := (C.aous m).orderUnit (ampMap m ι u)
        refine ⟨r, hr, ?_⟩
        change ampMap m ι (r • herUnit m e_U + u) ∈ C.cone m
        rw [map_add, map_smul, herUnit_def, ampMap_tmul, he_U, ← herUnit_def,
          ← C.aous_unit, ← C.aous_cone]
        exact hru
      archimedean := fun u hu ↦ by
        change ampMap m ι u ∈ C.cone m
        rw [← C.aous_cone]
        refine (C.aous m).archimedean _ fun ε hε ↦ ?_
        have h := hu ε hε
        change ampMap m ι (ε • herUnit m e_U + u) ∈ C.cone m at h
        rw [map_add, map_smul, herUnit_def, ampMap_tmul, he_U, ← herUnit_def, ← C.aous_unit,
          ← C.aous_cone] at h
        exact h }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem {m n} x {u} hu := by
    change ampMap n ι (conjHerSpace U x u) ∈ C.cone n
    rw [ampMap_conjHerSpace]
    exact C.conj_mem x hu

/-- Compatibility of `inducedSubspacePairing` with `matrixDualPairing`. -/
theorem inducedSubspacePairing_matrixDualPairing {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ι : U →ₗ[ℝ] V) (m : ℕ) :
    let π := (annihilatorSubmodule B (Set.range ι)).mkQ
    ∀ (a : HerSpace m U) (b : HerSpace m W),
      matrixDualPairing (inducedSubspacePairing B ι) m a (ampMap m π b) =
        matrixDualPairing B m (ampMap m ι a) b := by
  intro π a b
  induction a using TensorProduct.inductionOn with
  | tmul A u =>
    induction b using TensorProduct.inductionOn with
    | tmul C w =>
      simp only [ampMap_tmul, matrixDualPairing_tmul, π, Submodule.mkQ_apply,
        inducedSubspacePairing_apply_mk]
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

/-- Levelwise conic pairing between `(C.comap ι).cone m` and the weak-closure quotient cone
`E_cone m = \overline{(id ⊗ π)(D_m)}`. -/
theorem isConicPairing_comap_quotientCone {U : Type*} [AddCommGroup U] [Module ℝ U]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι) (e_U : U) (he_U : ι e_U = C.unit) (m : ℕ) :
    let B := hCD.pairing
    let π := (annihilatorSubmodule B (Set.range ι)).mkQ
    let B' := inducedSubspacePairing B ι
    IsConicPairing (matrixDualPairing B' m) ((C.comap ι hι e_U he_U).cone m)
      ((PointedCone.closure (((D.cone m).map (ampMap m π)).map
        (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)).comap
        (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap) := by
  intro B π B'
  let C_U := C.comap ι hι e_U he_U
  let E_cone : PointedCone ℝ (HerSpace m (W ⧸ annihilatorSubmodule B (Set.range ι))) :=
    (PointedCone.closure (((D.cone m).map (ampMap m π)).map
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)).comap
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap
  have hB'm : IsDualPair (matrixDualPairing B' m) :=
    isDualPair_matrixDualPairing (isDualPair_inducedSubspacePairing hCD.isDualPair hι) m
  have hclosed_CU : IsClosed (X := WeakBilin (matrixDualPairing B' m))
      ((toWeakBilin (matrixDualPairing B' m)) '' (C_U.cone m : Set (HerSpace m U))) := by
    have himg : ((toWeakBilin (matrixDualPairing B' m)) '' (C_U.cone m : Set (HerSpace m U))) =
        (toWeakBilin (matrixDualPairing B m) ∘ ampMap m ι ∘
          (toWeakBilin (matrixDualPairing B' m)).symm) ⁻¹'
        ((toWeakBilin (matrixDualPairing B m)) '' (C.cone m : Set (HerSpace m V))) := by
      ext q
      simp only [mem_image, SetLike.mem_coe, C_U, OperatorSystem.comap, PointedCone.mem_comap,
        mem_preimage, Function.comp_apply]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨ampMap m ι x, hx, rfl⟩,
        by rintro ⟨y, hy, hyq⟩; exact ⟨(toWeakBilin (matrixDualPairing B' m)).symm q,
          by have h := (toWeakBilin (matrixDualPairing B m)).injective hyq; simpa [h] using hy,
          rfl⟩⟩
    have hcont : Continuous (toWeakBilin (matrixDualPairing B m) ∘ ampMap m ι ∘
        (toWeakBilin (matrixDualPairing B' m)).symm) := by
      refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B m) fun b ↦ ?_
      have heq : (fun a : WeakBilin (matrixDualPairing B' m) ↦
          matrixDualPairing B m ((toWeakBilin (matrixDualPairing B m) ∘ ampMap m ι ∘
            (toWeakBilin (matrixDualPairing B' m)).symm) a) b) =
          fun a : WeakBilin (matrixDualPairing B' m) ↦
            matrixDualPairing B' m a (ampMap m π b) := funext fun a ↦
        (inducedSubspacePairing_matrixDualPairing B ι m a b).symm
      rw [heq]
      exact WeakBilin.eval_continuous (matrixDualPairing B' m) (ampMap m π b)
    rw [himg]
    exact (hCD.levelwise_conic m).isClosed_left.preimage hcont
  have hE_eq : E_cone = PointedCone.dual (matrixDualPairing B' m)
      (C_U.cone m : Set (HerSpace m U)) := by
    refine le_antisymm ?_ ?_
    · let Bw : HerSpace m U →ₗ[ℝ] WeakBilin (matrixDualPairing B' m).flip →ₗ[ℝ] ℝ :=
        ((matrixDualPairing B' m).flip.comp
          (toWeakBilin (matrixDualPairing B' m).flip).symm.toLinearMap).flip
      have hsub : ((((D.cone m).map (ampMap m π)).map
          (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap :
          Set (WeakBilin (matrixDualPairing B' m).flip))) ⊆
          (PointedCone.dual Bw (C_U.cone m : Set (HerSpace m U)) :
            Set (WeakBilin (matrixDualPairing B' m).flip)) := by
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩ u hu
        change 0 ≤ matrixDualPairing B' m u (ampMap m π d)
        rw [inducedSubspacePairing_matrixDualPairing]
        rw [(hCD.levelwise_conic m).1] at hd
        exact hd hu
      have hcl : IsClosed (X := WeakBilin (matrixDualPairing B' m).flip)
          (PointedCone.dual Bw (C_U.cone m : Set (HerSpace m U)) :
            Set (WeakBilin (matrixDualPairing B' m).flip)) :=
        PointedCone.isClosed_dual (p := Bw) fun u ↦
          WeakBilin.eval_continuous (matrixDualPairing B' m).flip u
      intro q hq
      exact closure_minimal hsub hcl hq
    · intro x hx
      by_contra hxE
      have : T2Space (WeakBilin (matrixDualPairing B' m).flip) := hB'm.symm.t2Space_left
      let Eproper : ProperCone ℝ (WeakBilin (matrixDualPairing B' m).flip) :=
        { toSubmodule := PointedCone.closure (((D.cone m).map (ampMap m π)).map
            (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)
          isClosed' := isClosed_closure }
      have hxEw : toWeakBilin (matrixDualPairing B' m).flip x ∉ Eproper := hxE
      obtain ⟨f, hf_nonneg, hfx_lt⟩ := Eproper.hyperplane_separation_point hxEw
      let u : HerSpace m U := (LinearMap.leftDualEquiv (matrixDualPairing B' m) hB'm.1).symm f
      have hfu : ∀ q, f (toWeakBilin (matrixDualPairing B' m).flip q) =
          matrixDualPairing B' m u q := fun q ↦ by
        have h := congrArg (fun g : StrongDual ℝ (WeakBilin (matrixDualPairing B' m).flip) ↦
          g (toWeakBilin (matrixDualPairing B' m).flip q))
          ((LinearMap.leftDualEquiv (matrixDualPairing B' m) hB'm.1).apply_symm_apply f)
        exact h.symm
      have hu_CU : u ∈ C_U.cone m := by
        change ampMap m ι u ∈ C.cone m
        rw [(hCD.levelwise_conic m).2]
        intro d hd
        have hmem : toWeakBilin (matrixDualPairing B' m).flip (ampMap m π d) ∈
            (((D.cone m).map (ampMap m π)).map
              (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap) :=
          ⟨ampMap m π d, ⟨d, hd, rfl⟩, rfl⟩
        have hnonneg := hf_nonneg _ (subset_closure hmem)
        rw [hfu (ampMap m π d), inducedSubspacePairing_matrixDualPairing] at hnonneg
        exact hnonneg
      have hxu : 0 ≤ matrixDualPairing B' m u x := hx hu_CU
      rw [← hfu x] at hxu
      linarith
  refine ⟨hE_eq, ?_⟩
  change (C.comap ι hι e_U he_U).cone m =
    PointedCone.dual (matrixDualPairing B' m).flip (E_cone : Set _)
  rw [hE_eq]
  ext u
  change u ∈ C_U.cone m ↔
    u ∈ (PointedCone.dual (matrixDualPairing B' m).flip
      (PointedCone.dual (matrixDualPairing B' m) (C_U.cone m : Set (HerSpace m U))) :
      Set (HerSpace m U))
  rw [dual_dual_flip_eq_closure hB'm (C_U.cone m), mem_preimage, hclosed_CU.closure_eq]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, by
    rintro ⟨x, hx, hxu⟩; exact (toWeakBilin (matrixDualPairing B' m)).injective hxu ▸ hx⟩

/-- Weak-closure quotient cones `E_m = \overline{(id ⊗ π)(D_m)}` in `Her_m(W ⧸ (range ι)^\perp)`
forming an operator system in duality with `C.comap ι` (Theorem 3.4, lines 636–641). -/
def OperatorSystem.quotientDual {U : Type*} [AddCommGroup U] [Module ℝ U]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι) (e_U : U) (he_U : ι e_U = C.unit) :
    OperatorSystem (W ⧸ annihilatorSubmodule hCD.pairing (Set.range ι)) :=
  let B := hCD.pairing
  let π := (annihilatorSubmodule B (Set.range ι)).mkQ
  let B' := inducedSubspacePairing B ι
  let C_U := C.comap ι hι e_U he_U
  let E_cone : ∀ m : ℕ, PointedCone ℝ (HerSpace m (W ⧸ annihilatorSubmodule B (Set.range ι))) :=
    fun m ↦ (PointedCone.closure (((D.cone m).map (ampMap m π)).map
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)).comap
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap
  have hconic : ∀ m : ℕ, IsConicPairing (matrixDualPairing B' m) (C_U.cone m) (E_cone m) :=
    isConicPairing_comap_quotientCone hCD ι hι e_U he_U
  have hunit_mem : ∀ m : ℕ, herUnit m (π D.unit) ∈ E_cone m := fun m ↦ by
    change toWeakBilin (matrixDualPairing B' m).flip (herUnit m (π D.unit)) ∈
      PointedCone.closure (((D.cone m).map (ampMap m π)).map
        (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)
    apply subset_closure (X := WeakBilin (matrixDualPairing B' m).flip)
    refine ⟨ampMap m π (herUnit m D.unit), ⟨herUnit m D.unit, ?_, rfl⟩, rfl⟩
    rw [← D.aous_unit, ← D.aous_cone]
    exact (D.aous m).unit_mem
  have horderUnit : ∀ m : ℕ, ∀ x, ∃ r : ℝ, 0 < r ∧ r • herUnit m (π D.unit) + x ∈ E_cone m := by
    intro m x
    obtain ⟨d, rfl⟩ := ampMap_surjective (Submodule.mkQ_surjective _) m x
    obtain ⟨r, hr, hrd⟩ := (D.aous m).orderUnit d
    refine ⟨r, hr, ?_⟩
    change toWeakBilin (matrixDualPairing B' m).flip
      (r • herUnit m (π D.unit) + ampMap m π d) ∈
      PointedCone.closure (((D.cone m).map (ampMap m π)).map
        (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap)
    apply subset_closure (X := WeakBilin (matrixDualPairing B' m).flip)
    refine ⟨ampMap m π (r • herUnit m D.unit + d), ?_, ?_⟩
    · refine ⟨r • herUnit m D.unit + d, ?_, rfl⟩
      rw [← D.aous_unit, ← D.aous_cone]
      exact hrd
    · refine congrArg (toWeakBilin (matrixDualPairing B' m).flip) ?_
      rw [map_add, map_smul, herUnit_def, ampMap_tmul, ← herUnit_def]
  { cone := E_cone
    unit := π D.unit
    aous := fun m ↦
      { cone := E_cone m
        unit := herUnit m (π D.unit)
        unit_mem := hunit_mem m
        salient := salient_of_isConicPairing_of_orderUnit
          (isDualPair_matrixDualPairing (isDualPair_inducedSubspacePairing hCD.isDualPair hι) m)
          (hconic m) (e := (C_U.aous m).unit)
          ⟨(C_U.aous m).unit_mem, (C_U.aous m).orderUnit⟩
        orderUnit := horderUnit m
        archimedean := fun x hx ↦ by
          rw [(hconic m).1]
          intro u hu
          have hlim : ∀ ε : ℝ, 0 < ε →
              0 ≤ matrixDualPairing B' m u (ε • herUnit m (π D.unit) + x) := fun ε hε ↦ by
            have hmem := hx ε hε
            rw [(hconic m).1] at hmem
            exact hmem hu
          by_contra hneg
          push Not at hneg
          have hpos_val : 0 < -matrixDualPairing B' m u x := neg_pos.mpr hneg
          rcases le_or_gt (matrixDualPairing B' m u (herUnit m (π D.unit))) 0 with hle | hgt
          · have h1 := hlim 1 zero_lt_one
            rw [map_add, map_smul, one_smul] at h1
            linarith
          · let ε := (-matrixDualPairing B' m u x) /
              (2 * matrixDualPairing B' m u (herUnit m (π D.unit)))
            have hε : 0 < ε := div_pos hpos_val (mul_pos two_pos hgt)
            have h1 := hlim ε hε
            rw [map_add, map_smul, smul_eq_mul] at h1
            have hmul : ε * matrixDualPairing B' m u (herUnit m (π D.unit)) =
                (-matrixDualPairing B' m u x) / 2 := by
              dsimp [ε]
              rw [div_mul_eq_mul_div, mul_comm 2, ← div_div,
                mul_div_cancel_right₀ _ hgt.ne']
            linarith }
    aous_cone := fun _ ↦ rfl
    aous_unit := fun _ ↦ rfl
    conj_mem := fun {m n} x {b} hb ↦ by
      rw [(hconic m).1] at hb
      rw [(hconic n).1]
      exact dual_cone_conj_closed B' (fun k ↦ C_U.cone k) (fun {_ _} y {_} hc ↦ C_U.conj_mem y hc)
        x hb }

/-- **Theorem 3.4 (first statement)**: for operator systems `(C, D)` in
duality and an injective linear map `ι : U →ₗ[ℝ] V` with `ι e_U = C.unit`, the subsystem
`C.comap ι hι e_U he_U` and the weak-closure quotient `quotientDual hCD ι hι e_U he_U` form
an operator system duality under `inducedSubspacePairing hCD.pairing ι`. -/
theorem operatorSystemDuality_comap_quotientDual {U : Type*} [AddCommGroup U] [Module ℝ U]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι) (e_U : U) (he_U : ι e_U = C.unit) :
    ∃ (E : OperatorSystem (W ⧸ annihilatorSubmodule hCD.pairing (Set.range ι))),
      Nonempty (OperatorSystemDuality (C.comap ι hι e_U he_U) E) :=
  ⟨OperatorSystem.quotientDual hCD ι hι e_U he_U, ⟨
    { pairing := inducedSubspacePairing hCD.pairing ι
      isDualPair := isDualPair_inducedSubspacePairing hCD.isDualPair hι
      levelwise_conic := isConicPairing_comap_quotientCone hCD ι hι e_U he_U }⟩⟩

private theorem ampMap_symm_self {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (e : U ≃ₗ[ℝ] X) (m : ℕ) (q : HerSpace m U) :
    ampMap m e.symm.toLinearMap (ampMap m e.toLinearMap q) = q := by
  induction q using TensorProduct.inductionOn with
  | tmul A z => simp only [ampMap_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  | add q₁ q₂ hq₁ hq₂ => simp only [map_add, hq₁, hq₂]

private theorem ampMap_self_symm {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (e : U ≃ₗ[ℝ] X) (m : ℕ) (x : HerSpace m X) :
    ampMap m e.toLinearMap (ampMap m e.symm.toLinearMap x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul A z => simp only [ampMap_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Compatibility of `inducedQuotientPairing` with `matrixDualPairing`. -/
theorem inducedQuotientPairing_matrixDualPairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π) (m : ℕ)
    (a : HerSpace m (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)))
    (b : HerSpace m W) :
    matrixDualPairing (inducedQuotientPairing B π hπ) m a (ampMap m π b) =
      matrixDualPairing B m
        (ampMap m (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype a) b := by
  induction a using TensorProduct.inductionOn with
  | tmul A u =>
    induction b using TensorProduct.inductionOn with
    | tmul C w =>
      simp only [ampMap_tmul, matrixDualPairing_tmul, Submodule.coe_subtype,
        inducedQuotientPairing_apply_map]
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

/-- Matrix-level quotient weak topology: `ampMap m π` is a topological quotient map from
`WeakBilin (matrixDualPairing B m).flip` onto
`WeakBilin (matrixDualPairing (inducedQuotientPairing B π hπ) m).flip`. -/
theorem isQuotientMap_ampMap_inducedQuotientPairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π) (m : ℕ) :
    let B_X := inducedQuotientPairing B π hπ
    IsQuotientMap (toWeakBilin (matrixDualPairing B_X m).flip ∘ ampMap m π ∘
      (toWeakBilin (matrixDualPairing B m).flip).symm) := by
  intro B_X
  let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
  let B_m := matrixDualPairing B m
  let π_m := ampMap m π
  have hπ_m : Function.Surjective π_m := ampMap_surjective hπ m
  let B_Xm := inducedQuotientPairing B_m π_m hπ_m
  have hsub_ann : ∀ a : HerSpace m U,
      ampMap m U.subtype a ∈ annihilatorSubmodule B_m.flip (LinearMap.ker π_m : Set _) := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul A u =>
      intro b hb
      let compW : HerSpace m W →ₗ[ℝ] W := TensorProduct.lift
        { toFun := fun C ↦ herTracePairing m A C • LinearMap.id
          map_add' := fun C₁ C₂ ↦ LinearMap.ext fun w ↦ by
            simp only [map_add, add_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.id_apply]
          map_smul' := fun r C ↦ LinearMap.ext fun w ↦ by
            simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply] }
      let compX : HerSpace m X →ₗ[ℝ] X := TensorProduct.lift
        { toFun := fun C ↦ herTracePairing m A C • LinearMap.id
          map_add' := fun C₁ C₂ ↦ LinearMap.ext fun x ↦ by
            simp only [map_add, add_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.id_apply]
          map_smul' := fun r C ↦ LinearMap.ext fun x ↦ by
            simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply] }
      have hpair : ∀ z : HerSpace m W, B_m (A ⊗ₜ[ℝ] u.1) z = B u.1 (compW z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul C w =>
          simp only [B_m, compW, matrixDualPairing_tmul, TensorProduct.lift.tmul,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
            smul_eq_mul]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      have hcomm : ∀ z : HerSpace m W, π (compW z) = compX (π_m z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul C w =>
          simp only [compW, compX, π_m, ampMap_tmul, TensorProduct.lift.tmul, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      change B_m (A ⊗ₜ[ℝ] u.1) b = 0
      rw [hpair b]
      exact u.2 (compW b)
        (LinearMap.mem_ker.mpr (by rw [hcomm b, LinearMap.mem_ker.mp hb, map_zero]))
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ha₁ ha₂
  let hhomeo : WeakBilin B_Xm.flip ≃ₜ WeakBilin (matrixDualPairing B_X m).flip :=
    { toFun := toWeakBilin (matrixDualPairing B_X m).flip ∘ (toWeakBilin B_Xm.flip).symm
      invFun := toWeakBilin B_Xm.flip ∘ (toWeakBilin (matrixDualPairing B_X m).flip).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B_X m).flip fun a ↦ ?_
        let z : annihilatorSubmodule B_m.flip (LinearMap.ker π_m : Set _) :=
          ⟨ampMap m U.subtype a, hsub_ann a⟩
        have heq : (fun q : WeakBilin B_Xm.flip ↦
            (matrixDualPairing B_X m).flip
              ((toWeakBilin (matrixDualPairing B_X m).flip ∘ (toWeakBilin B_Xm.flip).symm) q) a) =
            fun q : WeakBilin B_Xm.flip ↦ B_Xm.flip q z := funext fun q ↦ by
          obtain ⟨b, hb⟩ := hπ_m ((toWeakBilin B_Xm.flip).symm q)
          change matrixDualPairing B_X m a ((toWeakBilin B_Xm.flip).symm q) =
            B_Xm z ((toWeakBilin B_Xm.flip).symm q)
          rw [← hb, inducedQuotientPairing_apply_map, inducedQuotientPairing_matrixDualPairing]
        rw [heq]
        exact WeakBilin.eval_continuous B_Xm.flip z
      continuous_invFun := by
        have : FiniteDimensional ℝ (HerMat m) := finiteDimensional_herMat m
        let eH := Module.Basis.ofVectorSpace ℝ (HerMat m)
        let bDual : Module.Basis.ofVectorSpaceIndex ℝ (HerMat m) → HerMat m :=
          fun α ↦ (dualEquiv_of_isDualPair (isDualPair_herTracePairing m)).symm (eH.coord α)
        let comp : Module.Basis.ofVectorSpaceIndex ℝ (HerMat m) → HerSpace m V →ₗ[ℝ] V :=
          fun α ↦ TensorProduct.lift
            { toFun := fun A ↦ eH.coord α A • LinearMap.id
              map_add' := fun A₁ A₂ ↦ LinearMap.ext fun v ↦ by
                simp only [map_add, add_smul, LinearMap.add_apply, LinearMap.smul_apply,
                  LinearMap.id_apply]
              map_smul' := fun r A ↦ LinearMap.ext fun v ↦ by
                simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply,
                  LinearMap.smul_apply, LinearMap.id_apply] }
        refine WeakBilin.continuous_of_continuous_eval B_Xm.flip fun z ↦ ?_
        have hcomp_mem : ∀ α, comp α z.1 ∈ U := fun α k hk ↦ by
          have hb_pair : B_m z.1 (bDual α ⊗ₜ[ℝ] k) = B (comp α z.1) k := by
            induction z.1 using TensorProduct.inductionOn with
            | tmul A v =>
              have hbA : herTracePairing m A (bDual α) = eH.repr A α := by
                have h1 : dualEquiv_of_isDualPair (isDualPair_herTracePairing m) (bDual α) A =
                    eH.coord α A := by simp only [bDual, LinearEquiv.apply_symm_apply]
                exact h1
              simp only [B_m, comp, matrixDualPairing_tmul, hbA, TensorProduct.lift.tmul,
                LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.coord_apply, LinearMap.smul_apply,
                LinearMap.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
          rw [LinearMap.flip_apply, ← hb_pair]
          exact z.2 (bDual α ⊗ₜ[ℝ] k) (LinearMap.mem_ker.mpr (by
            simp only [π_m, ampMap_tmul, LinearMap.mem_ker.mp hk, TensorProduct.tmul_zero]))
        let a : HerSpace m U := ∑ α, eH α ⊗ₜ[ℝ] (⟨comp α z.1, hcomp_mem α⟩ : U)
        have ha_eq : ampMap m U.subtype a = z.1 := by
          change ampMap m U.subtype (∑ α, eH α ⊗ₜ[ℝ] (⟨comp α z.1, hcomp_mem α⟩ : U)) = z.1
          rw [map_sum]
          simp only [ampMap_tmul, Submodule.coe_subtype]
          induction z.1 using TensorProduct.inductionOn with
          | tmul A v =>
            conv_rhs => rw [← eH.sum_repr A, TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [comp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              Module.Basis.coord_apply, LinearMap.smul_apply, LinearMap.id_apply,
              TensorProduct.smul_tmul]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz₁, hz₂]
        have heq : (fun q : WeakBilin (matrixDualPairing B_X m).flip ↦
            B_Xm.flip ((toWeakBilin B_Xm.flip ∘
              (toWeakBilin (matrixDualPairing B_X m).flip).symm) q) z) =
            fun q : WeakBilin (matrixDualPairing B_X m).flip ↦
              (matrixDualPairing B_X m).flip q a := funext fun q ↦ by
          obtain ⟨b, hb⟩ := hπ_m ((toWeakBilin (matrixDualPairing B_X m).flip).symm q)
          change B_Xm z ((toWeakBilin (matrixDualPairing B_X m).flip).symm q) =
            matrixDualPairing B_X m a ((toWeakBilin (matrixDualPairing B_X m).flip).symm q)
          rw [← hb, inducedQuotientPairing_apply_map, inducedQuotientPairing_matrixDualPairing,
            ha_eq]
        rw [heq]
        exact WeakBilin.eval_continuous (matrixDualPairing B_X m).flip a }
  exact hhomeo.isQuotientMap.comp (isQuotientMap_toWeakBilin_inducedQuotientPairing B_m π_m hπ_m)

/-- Canonical linear equivalence `(W ⧸ ((ker π)^\perp)^\perp) ≃ₗ[ℝ] X` along a surjective `π`
with weakly closed kernel. -/
def annihilatorQuotEquiv {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) :
    (W ⧸ annihilatorSubmodule B
      (Set.range (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype)) ≃ₗ[ℝ] X :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker π) (by
    rw [show Set.range (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype =
        (annihilatorSubmodule B.flip (LinearMap.ker π : Set W) : Set V) by
      ext v; simp [Submodule.coe_subtype]]
    exact annihilator_annihilator_eq_of_isClosed hB.symm (LinearMap.ker π) hK_closed)).trans
    (π.quotKerEquivOfSurjective hπ)

@[grind =] theorem annihilatorQuotEquiv_mkQ {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (w : W) :
    annihilatorQuotEquiv hB π hπ hK_closed
      ((annihilatorSubmodule B
        (Set.range (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype)).mkQ w) =
      π w :=
  rfl

/-- **Quotient operator system (`\label{thm:real}`, Theorem 3.4, lines 628–633)** on `X` along a
surjective linear map `π : W →ₗ[ℝ] X` with weakly closed kernel and `C.unit ∈ (ker π)^\perp`. -/
def OperatorSystem.quotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)) :
    OperatorSystem X :=
  let U := annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)
  let eQ := annihilatorQuotEquiv hCD.isDualPair π hπ hK_closed
  let E_Q := OperatorSystem.quotientDual hCD U.subtype Subtype.val_injective ⟨C.unit, hunit⟩ rfl
  { cone := fun m ↦ (E_Q.cone m).map (ampMap m eQ.toLinearMap)
    unit := π D.unit
    aous := fun m ↦
      let equivM : HerSpace m (W ⧸ annihilatorSubmodule hCD.pairing (Set.range U.subtype)) ≃ₗ[ℝ]
          HerSpace m X := LinearEquiv.lTensor (HerMat m) eQ
      have hmap : ∀ (S : PointedCone ℝ (HerSpace m _)),
          S.map (ampMap m eQ.toLinearMap) = S.map equivM.toLinearMap := fun _ ↦ rfl
      have hunit_eq : equivM (herUnit m E_Q.unit) = herUnit m (π D.unit) := by
        change ampMap m eQ.toLinearMap (herUnit m ((annihilatorSubmodule hCD.pairing
          (Set.range U.subtype)).mkQ D.unit)) = herUnit m (π D.unit)
        rw [herUnit_def, ampMap_tmul, herUnit_def, LinearEquiv.coe_coe, annihilatorQuotEquiv_mkQ]
      { cone := (E_Q.cone m).map (ampMap m eQ.toLinearMap)
        unit := herUnit m (π D.unit)
        unit_mem := by
          rw [← hunit_eq, hmap]
          exact ⟨herUnit m E_Q.unit, (E_Q.aous m).unit_mem, rfl⟩
        salient := fun x hx hnegx ↦ by
          rw [hmap] at hx hnegx
          obtain ⟨q₁, hq₁, rfl⟩ := hx
          obtain ⟨q₂, hq₂, hq₂eq⟩ := hnegx
          have hq : q₂ = -q₁ := equivM.injective (hq₂eq.trans (map_neg equivM q₁).symm)
          rw [hq] at hq₂
          rw [(E_Q.aous m).salient q₁ hq₁ hq₂, map_zero]
        orderUnit := fun x ↦ by
          obtain ⟨r, hr, hrq⟩ := (E_Q.aous m).orderUnit (equivM.symm x)
          refine ⟨r, hr, ?_⟩
          rw [hmap, ← hunit_eq]
          refine ⟨r • herUnit m E_Q.unit + equivM.symm x, hrq, ?_⟩
          change equivM (r • herUnit m E_Q.unit + equivM.symm x) =
            r • equivM (herUnit m E_Q.unit) + x
          rw [map_add, map_smul, equivM.apply_symm_apply]
        archimedean := fun x hx ↦ by
          rw [hmap]
          refine ⟨equivM.symm x, ?_, equivM.apply_symm_apply x⟩
          refine (E_Q.aous m).archimedean _ fun ε hε ↦ ?_
          obtain ⟨q, hq, hqeq⟩ := hx ε hε
          have hq' : equivM q = equivM (ε • herUnit m E_Q.unit + equivM.symm x) := by
            rw [map_add, map_smul, hunit_eq, equivM.apply_symm_apply]
            exact hqeq
          rw [E_Q.aous_cone, E_Q.aous_unit, ← equivM.injective hq']
          exact hq }
    aous_cone := fun _ ↦ rfl
    aous_unit := fun _ ↦ rfl
    conj_mem := fun {m n} y {x} hx ↦ by
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨conjHerSpace _ y q, E_Q.conj_mem y hq, ampMap_conjHerSpace eQ.toLinearMap y q⟩ }

@[simp, grind =] theorem OperatorSystem.quotient_unit {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)) :
    (OperatorSystem.quotient hCD π hπ hK_closed hunit).unit = π D.unit := rfl

private lemma inducedQuotientPairing_eq_annihilator_comp {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) :
    let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
    let eQ := annihilatorQuotEquiv hB π hπ hK_closed
    let B' := inducedSubspacePairing B U.subtype
    inducedQuotientPairing B π hπ = (B'.flip.comp eQ.symm.toLinearMap).flip := by
  intro U eQ B'
  refine LinearMap.ext fun u ↦ LinearMap.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := hπ x
  have heQ : eQ.symm (π w) =
      (annihilatorSubmodule B (Set.range U.subtype)).mkQ w :=
    eQ.injective ((eQ.apply_symm_apply (π w)).trans
      (annihilatorQuotEquiv_mkQ hB π hπ hK_closed w).symm)
  change inducedQuotientPairing B π hπ u (π w) = B' u (eQ.symm (π w))
  rw [inducedQuotientPairing_apply_map, heQ, Submodule.mkQ_apply,
    inducedSubspacePairing_apply_mk, Submodule.coe_subtype]

private lemma matrixDualPairing_inducedQuotientPairing_eq {X : Type*} [AddCommGroup X]
    [Module ℝ X] {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ) :
    let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
    let eQ := annihilatorQuotEquiv hB π hπ hK_closed
    let B' := inducedSubspacePairing B U.subtype
    matrixDualPairing (inducedQuotientPairing B π hπ) m =
      ((matrixDualPairing B' m).flip.comp (ampMap m eQ.symm.toLinearMap)).flip := by
  intro U eQ B'
  rw [inducedQuotientPairing_eq_annihilator_comp hB π hπ hK_closed]
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  induction a using TensorProduct.inductionOn with
  | tmul A u =>
    induction b using TensorProduct.inductionOn with
    | tmul C x => rfl
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

private lemma mem_quotientDual_cone_iff {U : Type*} [AddCommGroup U] [Module ℝ U]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι) (e_U : U) (he_U : ι e_U = C.unit) (m : ℕ)
    (q : HerSpace m (W ⧸ annihilatorSubmodule hCD.pairing (Set.range ι))) :
    q ∈ (OperatorSystem.quotientDual hCD ι hι e_U he_U).cone m ↔
      ∀ u ∈ ((C.comap ι hι e_U he_U).cone m : Set (HerSpace m U)),
        0 ≤ matrixDualPairing (inducedSubspacePairing hCD.pairing ι) m u q := by
  have h1 := (isConicPairing_comap_quotientCone hCD ι hι e_U he_U m).1
  change q ∈ (PointedCone.closure (((D.cone m).map
      (ampMap m (annihilatorSubmodule hCD.pairing (Set.range ι)).mkQ)).map
      (toWeakBilin (matrixDualPairing
        (inducedSubspacePairing hCD.pairing ι) m).flip).toLinearMap)).comap
      (toWeakBilin (matrixDualPairing
        (inducedSubspacePairing hCD.pairing ι) m).flip).toLinearMap ↔ _
  rw [h1]
  rfl

private lemma mem_comap_cone_iff_dual {U : Type*} [AddCommGroup U] [Module ℝ U]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (ι : U →ₗ[ℝ] V) (hι : Function.Injective ι) (e_U : U) (he_U : ι e_U = C.unit) (m : ℕ)
    (u : HerSpace m U) :
    u ∈ (C.comap ι hι e_U he_U).cone m ↔
      ∀ q ∈ ((OperatorSystem.quotientDual hCD ι hι e_U he_U).cone m :
          Set (HerSpace m (W ⧸ annihilatorSubmodule hCD.pairing (Set.range ι)))),
        0 ≤ matrixDualPairing (inducedSubspacePairing hCD.pairing ι) m u q := by
  have h2 := (isConicPairing_comap_quotientCone hCD ι hι e_U he_U m).2
  change u ∈ (C.comap ι hι e_U he_U).cone m ↔ _
  rw [h2]
  rfl

/-- Explicit operator system duality between the subsystem on `(ker π)^\perp` and
`OperatorSystem.quotient hCD π hπ hK_closed hunit` under `inducedQuotientPairing hCD.pairing π hπ`
(Theorem 3.4, lines 642–650). -/
def operatorSystemDuality_quotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)) :
    OperatorSystemDuality
      (C.comap (annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)).subtype
        Subtype.val_injective ⟨C.unit, hunit⟩ rfl)
      (OperatorSystem.quotient hCD π hπ hK_closed hunit) where
  pairing := inducedQuotientPairing hCD.pairing π hπ
  isDualPair := isDualPair_inducedQuotientPairing hCD.isDualPair hπ hK_closed
  levelwise_conic m := by
    let U := annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)
    let eQ := annihilatorQuotEquiv hCD.isDualPair π hπ hK_closed
    let B' := inducedSubspacePairing hCD.pairing U.subtype
    have hpair_m :=
      matrixDualPairing_inducedQuotientPairing_eq hCD.isDualPair π hπ hK_closed m
    rw [hpair_m]
    refine ⟨?_, ?_⟩
    · ext x
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨q, hq, hqx⟩ u hu
        have hqx' : ampMap m eQ.toLinearMap q = x := hqx
        rw [← hqx']
        change 0 ≤ matrixDualPairing B' m u
          (ampMap m eQ.symm.toLinearMap (ampMap m eQ.toLinearMap q))
        rw [ampMap_symm_self]
        exact (mem_quotientDual_cone_iff hCD U.subtype Subtype.val_injective
          ⟨C.unit, hunit⟩ rfl m q).mp hq u hu
      · refine ⟨ampMap m eQ.symm.toLinearMap x, ?_, ampMap_self_symm eQ m x⟩
        exact (mem_quotientDual_cone_iff hCD U.subtype Subtype.val_injective
          ⟨C.unit, hunit⟩ rfl m (ampMap m eQ.symm.toLinearMap x)).mpr hx
    · ext u
      change u ∈ (C.comap U.subtype Subtype.val_injective ⟨C.unit, hunit⟩ rfl).cone m ↔
        ∀ x ∈ (((OperatorSystem.quotientDual hCD U.subtype Subtype.val_injective
            ⟨C.unit, hunit⟩ rfl).cone m).map (ampMap m eQ.toLinearMap) : Set (HerSpace m X)),
          0 ≤ matrixDualPairing B' m u (ampMap m eQ.symm.toLinearMap x)
      rw [mem_comap_cone_iff_dual hCD U.subtype Subtype.val_injective ⟨C.unit, hunit⟩ rfl m u]
      refine ⟨fun hu x hx ↦ ?_, fun hu q hq ↦ ?_⟩
      · rcases hx with ⟨q, hq, hqx⟩
        have hqx' : ampMap m eQ.toLinearMap q = x := hqx
        rw [← hqx']
        change 0 ≤ matrixDualPairing B' m u
          (ampMap m eQ.symm.toLinearMap (ampMap m eQ.toLinearMap q))
        rw [ampMap_symm_self]
        exact hu q hq
      · have h1 := hu (ampMap m eQ.toLinearMap q) ⟨q, hq, rfl⟩
        change 0 ≤ matrixDualPairing B' m u
          (ampMap m eQ.symm.toLinearMap (ampMap m eQ.toLinearMap q)) at h1
        rwa [ampMap_symm_self] at h1

@[simp, grind =] theorem operatorSystemDuality_quotient_pairing
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)) :
    (operatorSystemDuality_quotient hCD π hπ hK_closed hunit).pairing =
      inducedQuotientPairing hCD.pairing π hπ := rfl

private lemma matrixDualPairing_quot_ampMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ)
    (a : HerSpace m (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)))
    (b : HerSpace m (W ⧸ annihilatorSubmodule B
      (Set.range (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype))) :
    matrixDualPairing (inducedQuotientPairing B π hπ) m a
        (ampMap m (annihilatorQuotEquiv hB π hπ hK_closed).toLinearMap b) =
      matrixDualPairing (inducedSubspacePairing B
        (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype) m a b := by
  have hpair_eq := inducedQuotientPairing_eq_annihilator_comp hB π hπ hK_closed
  induction a using TensorProduct.inductionOn with
  | tmul A u =>
    induction b using TensorProduct.inductionOn with
    | tmul C y =>
      rw [ampMap_tmul, matrixDualPairing_tmul, matrixDualPairing_tmul, hpair_eq]
      congr 1
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

private lemma matrixDualPairing_quot_symm {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ)
    (a : HerSpace m (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)))
    (x : HerSpace m X) :
    matrixDualPairing (inducedSubspacePairing B
        (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype) m a
        (ampMap m (annihilatorQuotEquiv hB π hπ hK_closed).symm.toLinearMap x) =
      matrixDualPairing (inducedQuotientPairing B π hπ) m a x := by
  have hpair_eq := inducedQuotientPairing_eq_annihilator_comp hB π hπ hK_closed
  induction a using TensorProduct.inductionOn with
  | tmul A u =>
    induction x using TensorProduct.inductionOn with
    | tmul C y =>
      rw [ampMap_tmul, matrixDualPairing_tmul, matrixDualPairing_tmul, hpair_eq]
      rfl
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

private def quotientWeakHomeo {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ) :
    let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
    let B' := inducedSubspacePairing B U.subtype
    let B_X := inducedQuotientPairing B π hπ
    WeakBilin (matrixDualPairing B' m).flip ≃ₜ WeakBilin (matrixDualPairing B_X m).flip :=
  let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
  let eQ := annihilatorQuotEquiv hB π hπ hK_closed
  let B' := inducedSubspacePairing B U.subtype
  let B_X := inducedQuotientPairing B π hπ
  { toFun := toWeakBilin (matrixDualPairing B_X m).flip ∘ ampMap m eQ.toLinearMap ∘
      (toWeakBilin (matrixDualPairing B' m).flip).symm
    invFun := toWeakBilin (matrixDualPairing B' m).flip ∘ ampMap m eQ.symm.toLinearMap ∘
      (toWeakBilin (matrixDualPairing B_X m).flip).symm
    left_inv := fun q ↦ (toWeakBilin (matrixDualPairing B' m).flip).symm.injective
      (ampMap_symm_self eQ m _)
    right_inv := fun x ↦ (toWeakBilin (matrixDualPairing B_X m).flip).symm.injective
      (ampMap_self_symm eQ m _)
    continuous_toFun := by
      refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B_X m).flip fun a ↦ ?_
      have heq : (fun q : WeakBilin (matrixDualPairing B' m).flip ↦
          matrixDualPairing B_X m a
            (ampMap m eQ.toLinearMap ((toWeakBilin (matrixDualPairing B' m).flip).symm q))) =
          fun q : WeakBilin (matrixDualPairing B' m).flip ↦
            matrixDualPairing B' m a ((toWeakBilin (matrixDualPairing B' m).flip).symm q) :=
        funext fun q ↦ matrixDualPairing_quot_ampMap hB π hπ hK_closed m a _
      change Continuous fun q : WeakBilin (matrixDualPairing B' m).flip ↦
        matrixDualPairing B_X m a
          (ampMap m eQ.toLinearMap ((toWeakBilin (matrixDualPairing B' m).flip).symm q))
      rw [heq]
      exact WeakBilin.eval_continuous (matrixDualPairing B' m).flip a
    continuous_invFun := by
      refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B' m).flip fun a ↦ ?_
      have heq : (fun x : WeakBilin (matrixDualPairing B_X m).flip ↦
          matrixDualPairing B' m a
            (ampMap m eQ.symm.toLinearMap
              ((toWeakBilin (matrixDualPairing B_X m).flip).symm x))) =
          fun x : WeakBilin (matrixDualPairing B_X m).flip ↦
            matrixDualPairing B_X m a ((toWeakBilin (matrixDualPairing B_X m).flip).symm x) :=
        funext fun x ↦ matrixDualPairing_quot_symm hB π hπ hK_closed m a _
      change Continuous fun x : WeakBilin (matrixDualPairing B_X m).flip ↦
        matrixDualPairing B' m a
          (ampMap m eQ.symm.toLinearMap ((toWeakBilin (matrixDualPairing B_X m).flip).symm x))
      rw [heq]
      exact WeakBilin.eval_continuous (matrixDualPairing B_X m).flip a }

private lemma quotientWeakHomeo_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ)
    (q : WeakBilin (matrixDualPairing (inducedSubspacePairing B
      (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype) m).flip) :
    quotientWeakHomeo hB π hπ hK_closed m q =
      toWeakBilin (matrixDualPairing (inducedQuotientPairing B π hπ) m).flip
        (ampMap m (annihilatorQuotEquiv hB π hπ hK_closed).toLinearMap
          ((toWeakBilin (matrixDualPairing (inducedSubspacePairing B
            (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype) m).flip).symm q)) :=
  rfl

private lemma ampMap_annihilatorQuotEquiv_mkQ {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) (m : ℕ) (d : HerSpace m W) :
    ampMap m (annihilatorQuotEquiv hB π hπ hK_closed).toLinearMap
      (ampMap m (annihilatorSubmodule B
        (Set.range (annihilatorSubmodule B.flip (LinearMap.ker π : Set W)).subtype)).mkQ d) =
      ampMap m π d := by
  induction d using TensorProduct.inductionOn with
  | tmul A w =>
    simp only [ampMap_tmul, LinearEquiv.coe_coe, annihilatorQuotEquiv_mkQ]
  | add d₁ d₂ hd₁ hd₂ => simp only [map_add, hd₁, hd₂]

/-- **Quotient-topology closure characterization (`\label{thm:real}`, Theorem 3.4, lines 630–632)**:
the `m`-th cone of `OperatorSystem.quotient hCD π hπ hK_closed hunit` equals the closure of
`(id ⊗ π)(D_m)` in the quotient topology on `Her_m(X)` induced from the weak topology on
`Her_m(W)`. -/
theorem OperatorSystem.quotient_cone_eq_quotientTopology_closure
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W))
    (m : ℕ) :
    ((OperatorSystem.quotient hCD π hπ hK_closed hunit).cone m : Set (HerSpace m X)) =
      @closure (HerSpace m X)
        (TopologicalSpace.coinduced
          (ampMap m π ∘ (toWeakBilin (matrixDualPairing hCD.pairing m).flip).symm) inferInstance)
        (((D.cone m).map (ampMap m π) : PointedCone ℝ (HerSpace m X)) : Set (HerSpace m X)) := by
  let U := annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)
  let eQ := annihilatorQuotEquiv hCD.isDualPair π hπ hK_closed
  let B' := inducedSubspacePairing hCD.pairing U.subtype
  let B_X := inducedQuotientPairing hCD.pairing π hπ
  let φ := quotientWeakHomeo hCD.isDualPair π hπ hK_closed m
  have hquot : WeakBilin.instTopologicalSpace (matrixDualPairing B_X m).flip =
      TopologicalSpace.coinduced
        (ampMap m π ∘ (toWeakBilin (matrixDualPairing hCD.pairing m).flip).symm) inferInstance :=
    (isQuotientMap_ampMap_inducedQuotientPairing hCD.pairing π hπ m).isCoinducing.eq_coinduced
  have himg_eq : φ '' (((D.cone m).map
      (ampMap m (annihilatorSubmodule hCD.pairing (Set.range U.subtype)).mkQ)).map
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap :
      Set (WeakBilin (matrixDualPairing B' m).flip)) =
      (((D.cone m).map (ampMap m π)).map
        (toWeakBilin (matrixDualPairing B_X m).flip).toLinearMap :
        Set (WeakBilin (matrixDualPairing B_X m).flip)) := by
    ext x
    simp only [mem_image, SetLike.mem_coe, PointedCone.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩
      refine ⟨ampMap m π d, ⟨d, hd, rfl⟩, ?_⟩
      simp only [LinearEquiv.coe_coe, U, B', B_X]
      exact (congrArg (toWeakBilin (matrixDualPairing B_X m).flip)
        (ampMap_annihilatorQuotEquiv_mkQ hCD.isDualPair π hπ hK_closed m d)).symm
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨toWeakBilin (matrixDualPairing B' m).flip
        (ampMap m (annihilatorSubmodule hCD.pairing (Set.range U.subtype)).mkQ d),
        ⟨_, ⟨d, hd, rfl⟩, rfl⟩, ?_⟩
      simp only [LinearEquiv.coe_coe, U, B', B_X]
      exact congrArg (toWeakBilin (matrixDualPairing B_X m).flip)
        (ampMap_annihilatorQuotEquiv_mkQ hCD.isDualPair π hπ hK_closed m d)
  have hcone_weak :
      ((OperatorSystem.quotient hCD π hπ hK_closed hunit).cone m : Set (HerSpace m X)) =
      closure (X := WeakBilin (matrixDualPairing B_X m).flip)
        (((D.cone m).map (ampMap m π)).map
          (toWeakBilin (matrixDualPairing B_X m).flip).toLinearMap :
          Set (WeakBilin (matrixDualPairing B_X m).flip)) := by
    have h := (φ.image_closure (((D.cone m).map
      (ampMap m (annihilatorSubmodule hCD.pairing (Set.range U.subtype)).mkQ)).map
      (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap :
      Set (WeakBilin (matrixDualPairing B' m).flip))).symm
    rw [himg_eq] at h
    ext x
    change x ∈ ((OperatorSystem.quotientDual hCD U.subtype Subtype.val_injective
      ⟨C.unit, hunit⟩ rfl).cone m).map (ampMap m eQ.toLinearMap) ↔
      toWeakBilin (matrixDualPairing B_X m).flip x ∈ _
    rw [h]
    change (∃ y ∈ (OperatorSystem.quotientDual hCD U.subtype Subtype.val_injective
          ⟨C.unit, hunit⟩ rfl).cone m, ampMap m eQ.toLinearMap y = x) ↔
      ∃ q ∈ (PointedCone.closure (((D.cone m).map
          (ampMap m (annihilatorSubmodule hCD.pairing (Set.range U.subtype)).mkQ)).map
          (toWeakBilin (matrixDualPairing B' m).flip).toLinearMap) :
          Set (WeakBilin (matrixDualPairing B' m).flip)),
        φ q = toWeakBilin (matrixDualPairing B_X m).flip x
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨toWeakBilin (matrixDualPairing B' m).flip q, hq, ?_⟩
      rw [quotientWeakHomeo_apply]; rfl
    · rintro ⟨q, hq, hqx⟩
      refine ⟨(toWeakBilin (matrixDualPairing B' m).flip).symm q, hq, ?_⟩
      rw [quotientWeakHomeo_apply] at hqx
      exact (toWeakBilin (matrixDualPairing B_X m).flip).injective hqx
  rw [hcone_weak]
  have hset_eq : (((D.cone m).map (ampMap m π)).map
      (toWeakBilin (matrixDualPairing B_X m).flip).toLinearMap :
      Set (WeakBilin (matrixDualPairing B_X m).flip)) =
      (((D.cone m).map (ampMap m π) : PointedCone ℝ (HerSpace m X)) : Set (HerSpace m X)) := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  change @closure (HerSpace m X) (WeakBilin.instTopologicalSpace (matrixDualPairing B_X m).flip)
      (((D.cone m).map (ampMap m π)).map
        (toWeakBilin (matrixDualPairing B_X m).flip).toLinearMap :
        Set (WeakBilin (matrixDualPairing B_X m).flip)) = _
  rw [hquot, hset_eq]

/-- **Theorem 3.4 (second statement)**: for operator systems `(C, D)` in
duality and a surjective linear map `π : W →ₗ[ℝ] X` whose kernel `K = ker π` is weakly closed in
`WeakBilin B.flip` and satisfies `C.unit ∈ K^\perp`, the quotient system
`OperatorSystem.quotient hCD π hπ hK_closed hunit` on `X` with cones
`E_m = \overline{(id ⊗ π)(D_m)}` (closure in the quotient topology on `Her_m(X)`) admits a dual
operator system (namely the subsystem on `K^\perp`). -/
theorem operatorSystemDuality_annihilator_quotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing.flip)
      ((toWeakBilin hCD.pairing.flip) '' (LinearMap.ker π : Set W)))
    (hunit : C.unit ∈ annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)) :
    let U := annihilatorSubmodule hCD.pairing.flip (LinearMap.ker π : Set W)
    let C_U := C.comap U.subtype Subtype.val_injective ⟨C.unit, hunit⟩ rfl
    let eQ := annihilatorQuotEquiv hCD.isDualPair π hπ hK_closed
    let E_Q := OperatorSystem.quotientDual hCD U.subtype Subtype.val_injective ⟨C.unit, hunit⟩ rfl
    ∃ (E : OperatorSystem X),
      (∀ m : ℕ, E.cone m = (E_Q.cone m).map (ampMap m eQ.toLinearMap)) ∧
      (∀ m : ℕ, (E.cone m : Set (HerSpace m X)) =
        @closure (HerSpace m X)
          (TopologicalSpace.coinduced
            (ampMap m π ∘ (toWeakBilin (matrixDualPairing hCD.pairing m).flip).symm) inferInstance)
          (((D.cone m).map (ampMap m π) : PointedCone ℝ (HerSpace m X)) : Set (HerSpace m X))) ∧
      E.unit = π D.unit ∧
      Nonempty (OperatorSystemDuality C_U E) :=
  ⟨OperatorSystem.quotient hCD π hπ hK_closed hunit, fun _ ↦ rfl,
    OperatorSystem.quotient_cone_eq_quotientTopology_closure hCD π hπ hK_closed hunit, rfl,
    ⟨operatorSystemDuality_quotient hCD π hπ hK_closed hunit⟩⟩

end SubsystemsAndQuotientsTheorem

end Papers.arxiv_2608_16395

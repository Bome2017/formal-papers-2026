module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2601_08365.QuadraticOrders
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Order Ideal Index, Recurrence, Ideal Types, and Type Classification

Formalizes Sections 4.1, 4.3, and 4.4 (up to Theorem 4 and repaired Theorem 5, together with
the counterexample for Discrepancy 3) of Malors Espinosa and Zander Karaganis, *Impacted
Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard Lean axioms.

* **Ideal index and formal recurrence** (`idealIndex`, `travelingMap_idealIndex`,
  `exists_idealIndex_eq_pow`, `finite_setOf_idealIndex_eq`, `orderZetaSeries`,
  `principalOrderZetaSeries`, `orderZetaSeries_succ`): power-of-$q$ index, finiteness per
  index level, and the formal power series recurrence of Theorem 4.
* **Element and ideal types** (`QuadType`, `nonsplitElemType`, `nonsplitIdealType`,
  `splitElemType`, `splitIdealType`, `QuadType.eta`, `QuadType.contrib`): generator-independent
  types and the repaired index formula `[𝒪_n : I] = q ^ c(ε(I))`.
* **Type classification** (`orderUnits_index_pos`, `orderUnits_relIndex_mul_index`,
  `nonsplitTypeFiber`, `splitTypeFiber`, repaired Theorem 5 for high and low types,
  `thm_type_situation_source_discrepancy`): exact characterization and unit-index fiber counts,
  plus the counterexample on `ℚ_[3]` / `TriadicSqrtThree` to the source `n = d e` condition.
* **Analytic zeta series & grouping by type** (`orderZeta`, `principalOrderZeta`,
  `summable_orderZeta`, `summable_principalOrderZeta`, `orderZeta_succ`, and type-fiber grouping).
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDiscreteValuationRing (addVal addVal_def addVal_eq_top_iff addVal_eq_zero_iff
  exists_irreducible eq_unit_mul_pow_irreducible)
open TauCeti (ramificationIndex inertiaDegree integerRingEquivIntegralClosure)

namespace Papers.arxiv_2601_08365

private abbrev R2 := RankTwoIdeal
private abbrev MO := mainOrder
private abbrev IC (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] :=
  integralClosure 𝒪[K] L
private abbrev icCoe {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    {p : 𝒪[K]} {n : ℕ} (x : MO K L p n) : IC K L :=
  ⟨(x : L), mainOrder_le_integralClosure p n x.2⟩
private abbrev unitIncl {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (m : ℕ) : (MO K L p m)ˣ →* (IC K L)ˣ :=
  Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure p m)).toRingHom.toMonoidHom
private abbrev ι (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] :=
  algebraMap 𝒪[K] L
private abbrev icAlg (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] :=
  algebraMap 𝒪[K] (IC K L)
private abbrev iRing := TauCeti.integerRingEquivIntegralClosure
private abbrev qK (K : Type*) [Field K] [ValuativeRel K] := Nat.card 𝓀[K]
private abbrev spEquiv {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) :
    IC K L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
  (e.restrictScalars 𝒪[K]).mapIntegralClosure.trans (integralClosureProdEquiv K)

private lemma one_lt_natCard_residueField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : 1 < qK K := Finite.one_lt_card
private lemma qK_ne_zero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : qK K ≠ 0 :=
  Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_natCard_residueField K))

section Helpers
variable {K L : Type*} [Field K] [ValuativeRel K]
private lemma coe_ne_zero {r : 𝒪[K]} (hr : r ≠ 0) : (r : K) ≠ 0 :=
  ZeroMemClass.coe_eq_zero.not.mpr hr
private lemma algMap_int_eq [CommRing L] [Algebra K L] (r : 𝒪[K]) :
    ι K L r = algebraMap K L (r : K) := rfl
private lemma coe_algMap_subalg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (r : R) : ((algebraMap R S r : S) : A) = algebraMap R A r := rfl
private lemma isUnit_algMap_ne_zero [CommRing L] [Algebra K L] {r : 𝒪[K]} (hr : r ≠ 0) :
    IsUnit (ι K L r) := (Ne.isUnit (coe_ne_zero hr)).map (algebraMap K L)
private lemma algMap_subalg_ne_zero [CommRing L] [Nontrivial L] [Algebra K L]
    (S : Subalgebra 𝒪[K] L) {r : 𝒪[K]} (hr : r ≠ 0) : algebraMap 𝒪[K] S r ≠ 0 := fun h ↦
  coe_ne_zero hr
    ((algebraMap K L).injective (by simpa [algMap_int_eq] using congrArg Subtype.val h))
private lemma coe_unit_isUnit [CommRing L] [Algebra K L] (u : (IC K L)ˣ) :
    IsUnit ((u : IC K L) : L) := u.isUnit.map (IC K L).subtype
private lemma untop_addVal_pow {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {p : R} (hp : Irreducible p) (d : ℕ) : WithTop.untop (addVal R (p ^ d))
      (mt addVal_eq_top_iff.mp (pow_ne_zero d hp.ne_zero)) = d := Nat.cast_injective
  (R := ℕ∞) ((WithTop.coe_untop _ _).trans (addVal_def (p ^ d) 1 hp d (by simp)))
private lemma not_finite_quotient_exists_nz [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [Algebra K L] {p : 𝒪[K]} {n : ℕ} {I : Ideal (MO K L p n)}
    (_ : Finite (MO K L p n ⧸ I)) : ∃ r : 𝒪[K], r ≠ 0 ∧ algebraMap 𝒪[K] (MO K L p n) r ∈ I := by
  have : Infinite 𝒪[K] := TauCeti.IsDiscreteValuationRing.infinite
  have hnot := not_injective_infinite_finite (fun r : 𝒪[K] ↦ Ideal.Quotient.mk I (algebraMap 𝒪[K]
    _ r))
  simp only [Function.Injective, not_forall] at hnot; obtain ⟨r₁, r₂, hq, hne⟩ := hnot
  exact ⟨r₁ - r₂, sub_ne_zero.mpr hne, by rw [map_sub, ← Ideal.Quotient.eq]; exact hq⟩
end Helpers

/-! ### 1. Order ideal index `[𝒪_n : I]`, power-of-`q`, and formal recurrence (Theorem 4) -/

section IdealIndex
section IdealIndexDefs
/-- The additive index `[𝒪_n : I]` of a rank-2 ideal `I` in `mainOrder K L p n`. -/
def idealIndex {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) : ℕ := Nat.card (mainOrder K L p n ⧸ I.ideal)
/-- The formal ideal zeta power series `ζ_{𝒪_n}(X) ∈ ℚ⟦X⟧`. -/
def orderZetaSeries (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k ↦
  (Nat.card {I : RankTwoIdeal K L p n | idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ)
/-- The formal principal ideal zeta power series `ζ_{𝒪_n}^P(X) ∈ ℚ⟦X⟧`. -/
def principalOrderZetaSeries (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k ↦ (Nat.card
  {I : RankTwoIdeal K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ)
variable {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
theorem idealIndex_def {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) :
    idealIndex I = Nat.card (mainOrder K L p n ⧸ I.ideal) := by rfl
theorem idealIndex_pos {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) :
    0 < idealIndex I := @Nat.card_pos _ ⟨0⟩ I.finite_quotient
theorem one_le_idealIndex {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) :
    1 ≤ idealIndex I := idealIndex_pos I
@[simp] theorem idealIndex_top (p : 𝒪[K]) (n : ℕ) : idealIndex (⟨⊤,
    have : Subsingleton (mainOrder K L p n ⧸ (⊤ : Ideal _)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    Finite.of_subsingleton⟩ : RankTwoIdeal K L p n) = 1 :=
  @Nat.card_unique _ ⟨0⟩ (Submodule.Quotient.subsingleton_iff.mpr rfl)
theorem idealIndex_eq_one_iff {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) :
    idealIndex I = 1 ↔ I.ideal = ⊤ :=
  ⟨fun h ↦ Submodule.Quotient.subsingleton_iff.mp (Finite.card_le_one_iff_subsingleton.mp h.le),
   fun h ↦ @Nat.card_unique _ ⟨0⟩ (Submodule.Quotient.subsingleton_iff.mpr h)⟩
theorem orderZetaSeries_def (p : 𝒪[K]) (n : ℕ) : orderZetaSeries K L p n = PowerSeries.mk fun k ↦
    (Nat.card {I : RankTwoIdeal K L p n | idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ) := by rfl
theorem principalOrderZetaSeries_def (p : 𝒪[K]) (n : ℕ) : principalOrderZetaSeries K L p n =
    PowerSeries.mk fun k ↦ (Nat.card {I : RankTwoIdeal K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ) := by rfl
@[simp] theorem coeff_orderZetaSeries (p : 𝒪[K]) (n k : ℕ) :
    PowerSeries.coeff k (orderZetaSeries K L p n) = (Nat.card {I : RankTwoIdeal K L p n |
      idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ) := by simp [orderZetaSeries]
@[simp] theorem coeff_principalOrderZetaSeries (p : 𝒪[K]) (n k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) = (Nat.card {I : RankTwoIdeal K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = (Nat.card 𝓀[K]) ^ k} : ℚ) := by
  simp [principalOrderZetaSeries]
end IdealIndexDefs

private def travelingMulHom {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) : MO K L p n →+ MO K L p (n + 1) where
  toFun x := ⟨ι K L p * (x : L), mul_mem_mainOrder_succ_of_mem_mainOrder x.2⟩
  map_zero' := Subtype.ext (by simp); map_add' _ _ := Subtype.ext (by simp [mul_add])
private lemma travelingMulHom_injective {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ) :
    Function.Injective (travelingMulHom (K := K) (L := L) p n) := fun _ _ hxy ↦
  Subtype.ext ((isUnit_algMap_ne_zero hp0).mul_left_cancel (congrArg Subtype.val hxy))

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private lemma travelingMulHom_range_index (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    (travelingMulHom (K := K) (L := L) p n).range.index = qK K := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  let B := mainOrderBasis hdim hp.ne_zero (n + 1) hΔ; let φ : MO K L p (n + 1) →+ 𝓀[K] :=
    { toFun := fun z ↦ residue 𝒪[K] (B.repr z 0)
      map_zero' := by rw [B.repr.map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero]
      map_add' := fun _ _ ↦ by rw [B.repr.map_add, Finsupp.coe_add, Pi.add_apply, map_add] }
  have hker : φ.ker = (travelingMulHom (K := K) (L := L) p n).range := by
    ext z; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change residue 𝒪[K] (B.repr z 0) = 0 ↔ ∃ x : MO K L p n,
      (⟨ι K L p * (x : L), _⟩ : MO K L p (n + 1)) = z
    rw [residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hsum := congrArg Subtype.val (B.sum_repr z)
      rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
        coe_mainOrderBasis_zero, coe_mainOrderBasis_one] at hsum
      refine ⟨⟨ι K L c + ι K L (B.repr z 1) * (ι K L p ^ n * (Δ : L)),
        (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨c, B.repr z 1, rfl⟩⟩, Subtype.ext (by
          change ι K L p * _ = (z : L)
          rw [← hsum, hc]; simp [Algebra.smul_def, pow_succ']; ring)⟩
    · obtain ⟨a, b, hab⟩ := (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mp x.2
      have hz : z = (p * a) • B 0 + b • B 1 := Subtype.ext (by
        rw [← hx, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
          coe_mainOrderBasis_zero, coe_mainOrderBasis_one]
        change ι K L p * (x : L) = _; rw [hab]; simp [Algebra.smul_def, pow_succ']; ring)
      exact ⟨a, by rw [hz]; simp⟩
  have hsurj : Function.Surjective φ := fun r ↦ let ⟨c, hc⟩ := residue_surjective r
    ⟨c • B 0, by dsimp [φ]; rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, B.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, hc]⟩
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective φ hsurj,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
/-- The traveling map multiplies the ideal index by `q = Nat.card 𝓀[K]`. -/
theorem travelingMap_idealIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (J : RankTwoIdeal K L p n) :
    idealIndex (travelingMap hdim hp.ne_zero n J) = Nat.card 𝓀[K] * idealIndex J := by
  let m := travelingMulHom (K := K) (L := L) p n; let T := travelingMap hdim hp.ne_zero n
  let e : MO K L p n ≃+ m.range :=
    { toFun := fun x ↦ ⟨m x, x, rfl⟩, invFun := fun z ↦ z.2.choose
      left_inv := fun x ↦
        travelingMulHom_injective hp.ne_zero n (⟨m x, x, rfl⟩ : m.range).2.choose_spec
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec
      map_add' := fun _ _ ↦ Subtype.ext (map_add m _ _) }
  let TJ := (T J).ideal.toAddSubgroup
  have hmap : J.ideal.toAddSubgroup.map e.toAddMonoidHom = TJ.addSubgroupOf m.range := by
    ext ⟨z, hz⟩; rw [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
    change (∃ x ∈ J.ideal, e x = ⟨z, hz⟩) ↔ z ∈ (T J).ideal
    rw [travelingMap_ideal, mem_travelingIdeal_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (congrArg (fun t : m.range ↦ (t.1 : L)) h).symm⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, Subtype.ext (Subtype.ext h.symm)⟩⟩
  have hrel : TJ.relIndex m.range = idealIndex J := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    exact (Nat.card_congr (QuotientAddGroup.congr _ _ e hmap).toEquiv).symm
  have hTJ_le : TJ ≤ m.range := fun z hz ↦ by
    change z ∈ (T J).ideal at hz; rw [travelingMap_ideal, mem_travelingIdeal_iff] at hz
    obtain ⟨x, -, hx⟩ := hz; exact ⟨x, Subtype.ext hx.symm⟩
  have hTJ_idx : TJ.index = idealIndex (T J) :=
    (AddSubgroup.index_eq_card (H := TJ)).trans (idealIndex_def (T J)).symm
  rw [← hTJ_idx, ← AddSubgroup.relIndex_mul_index hTJ_le, hrel,
    travelingMulHom_range_index hdim hp n, mul_comm]
private def mulpMap (p : 𝒪[K]) (M : Type*) [AddCommGroup M] [Module 𝒪[K] M] : M →ₗ[𝒪[K]] M where
  toFun x := p • x; map_add' := smul_add p; map_smul' r x := smul_comm p r x
private lemma finite_residueField_card_pow_of_smul_eq_zero {p : 𝒪[K]} (hp : Irreducible p)
    (Q : Type*) [AddCommGroup Q] [Module 𝒪[K] Q] [Finite Q] (hpQ : ∀ x : Q, p • x = 0) :
    ∃ d : ℕ, Nat.card Q = (qK K) ^ d := by
  let toEnd : 𝒪[K] →+* Module.End ℤ Q :=
    { toFun := fun r ↦ { toFun := (r • ·), map_add' := smul_add r, map_smul' := smul_comm r }
      map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp [mul_smul]
      map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp [add_smul] }
  let _ : Module 𝓀[K] Q := Module.compHom Q (Ideal.Quotient.lift 𝓂[K] toEnd fun r hr ↦ by
    rcases Ideal.mem_span_singleton.mp (hp.maximalIdeal_eq ▸ hr) with ⟨c, rfl⟩
    ext x; change (p * c) • x = 0; rw [mul_comm, mul_smul, hpQ x, smul_zero])
  have _ : Module.Finite 𝓀[K] Q := .of_finite; let b := Module.Free.chooseBasis 𝓀[K] Q
  have _ : Finite (Module.Free.ChooseBasisIndex 𝓀[K] Q) := by
    classical exact Module.Finite.finite_basis b
  exact ⟨Nat.card (Module.Free.ChooseBasisIndex 𝓀[K] Q),
    by rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun]⟩
private lemma exists_card_smul_range_quotient {p : 𝒪[K]} (hp : Irreducible p) (M : Type*)
    [AddCommGroup M] [Module 𝒪[K] M] [Finite M] : let N := LinearMap.range (mulpMap p M)
    ∃ d : ℕ, Nat.card N * (qK K) ^ d = Nat.card M := by
  intro N; have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective N)
  obtain ⟨d, hd⟩ := finite_residueField_card_pow_of_smul_eq_zero hp (M ⧸ N) fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
  have hmul : Nat.card N * Nat.card (M ⧸ N) = Nat.card M :=
    AddSubgroup.card_mul_index N.toAddSubgroup
  exact ⟨d, by rw [← hd, hmul]⟩
private lemma finite_dvr_module_card_pow {p : 𝒪[K]} (hp : Irreducible p) :
    ∀ m : ℕ, ∀ (M : Type*) [AddCommGroup M] [Module 𝒪[K] M] [Finite M],
      (∀ x : M, p ^ m • x = 0) → ∃ k : ℕ, Nat.card M = (qK K) ^ k
  | 0, M, _, _, _, h =>
    ⟨0, @Nat.card_unique _ ⟨0⟩ ⟨fun x y ↦ by simpa using (h x).trans (h y).symm⟩⟩
  | m + 1, M, _, _, _, h => by
    obtain ⟨k₁, hk₁⟩ := finite_dvr_module_card_pow hp m (LinearMap.range (mulpMap p M))
      fun ⟨y, x, hx⟩ ↦ Subtype.ext (by
        dsimp [mulpMap] at hx; change p ^ m • y = 0; rw [← hx, ← mul_smul, ← pow_succ, h x])
    obtain ⟨d, hd⟩ := exists_card_smul_range_quotient hp M
    exact ⟨k₁ + d, by rw [← hd, hk₁, pow_add]⟩
private lemma finite_dvr_module_pow_smul_eq_zero {p : 𝒪[K]} (hp : Irreducible p) :
    ∀ k : ℕ, ∀ (M : Type*) [AddCommGroup M] [Module 𝒪[K] M] [Finite M],
      (∃ m : ℕ, ∀ x : M, p ^ m • x = 0) → Nat.card M = (qK K) ^ k → ∀ x : M, p ^ k • x = 0
  | 0, M, _, _, _, _, hcard, _ =>
    @Subsingleton.elim _ (Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard.le)) _ 0
  | k + 1, M, _, _, _, ⟨m, hm⟩, hcard, x => by
    let N := LinearMap.range (mulpMap p M)
    obtain ⟨k', hk'⟩ := finite_dvr_module_card_pow hp m N fun ⟨y, _⟩ ↦ Subtype.ext (hm y)
    obtain ⟨d, hd⟩ := exists_card_smul_range_quotient hp M
    have hq := one_lt_natCard_residueField K
    have hkd : k' + d = k + 1 := Nat.pow_right_injective hq (by
      change qK K ^ (k' + d) = qK K ^ (k + 1); rw [pow_add, ← hk', hd, hcard])
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ by
      have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective N)
      have hmul : Nat.card N * Nat.card (M ⧸ N) = Nat.card M :=
        AddSubgroup.card_mul_index N.toAddSubgroup
      rw [hd0, pow_zero, mul_one] at hd
      have : Subsingleton (M ⧸ N) := Finite.card_le_one_iff_subsingleton.mp
        (by have : 0 < Nat.card N := @Nat.card_pos _ ⟨0⟩ _; nlinarith)
      have hNtop : N = ⊤ := eq_top_iff.mpr fun y _ ↦
        (Submodule.Quotient.mk_eq_zero N).mp (Subsingleton.elim _ 0)
      have hpow : ∀ t : ℕ, ∀ z : M, ∃ w : M, p ^ t • w = z := Nat.rec (fun z ↦ ⟨z, by simp⟩)
        fun t ih z ↦ let ⟨u, hu⟩ := ih z; let ⟨w, hw⟩ := (hNtop ▸ Submodule.mem_top : u ∈ N)
        ⟨w, by dsimp [mulpMap] at hw; rw [pow_succ, mul_smul, hw, hu]⟩
      have h1 : Nat.card M = 1 := @Nat.card_unique _ ⟨0⟩ ⟨fun a b ↦ by
        obtain ⟨a', rfl⟩ := hpow m a; obtain ⟨b', rfl⟩ := hpow m b; rw [hm a', hm b']⟩
      rw [h1] at hcard; have := Nat.one_lt_pow (by omega : k + 1 ≠ 0) hq; omega
    have hpx : p ^ k' • (p • x) = 0 := congrArg Subtype.val (finite_dvr_module_pow_smul_eq_zero
      hp k' N ⟨m, fun ⟨y, _⟩ ↦ Subtype.ext (hm y)⟩ hk' ⟨p • x, ⟨x, rfl⟩⟩)
    rw [pow_succ, mul_smul, show k = (k - k') + k' by omega, pow_add, mul_smul, hpx, smul_zero]
private lemma exists_pow_smul_quotient_eq_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I : R2 K L p n) :
    ∃ m : ℕ, ∀ q : MO K L p n ⧸ I.ideal, p ^ m • q = 0 := by
  obtain ⟨r, hr0, hr_mem⟩ := (finite_quotient_iff_exists_nonzero_int_mem hdim hp.ne_zero
    I.ideal).mp I.finite_quotient
  obtain ⟨m, u, rfl⟩ := eq_unit_mul_pow_irreducible hr0 hp
  have hm : algebraMap 𝒪[K] (MO K L p n) (p ^ m) ∈ I.ideal :=
    (show algebraMap 𝒪[K] (MO K L p n) (p ^ m) = algebraMap 𝒪[K] _ (u⁻¹ : 𝒪[K]ˣ) *
      algebraMap 𝒪[K] _ ((u : 𝒪[K]) * p ^ m) by rw [← map_mul, ← mul_assoc, Units.inv_mul,
        one_mul]) ▸ I.ideal.mul_mem_left _ hr_mem
  exact ⟨m, fun q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I.ideal ((p ^ m : 𝒪[K]) • x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]; exact I.ideal.mul_mem_right x hm⟩
/-- Every rank-2 ideal of `mainOrder K L p n` has index a power of `q = Nat.card 𝓀[K]`. -/
theorem exists_idealIndex_eq_pow (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (I : RankTwoIdeal K L p n) : ∃ k : ℕ, idealIndex I = (Nat.card 𝓀[K]) ^ k :=
  let ⟨m, hm⟩ := exists_pow_smul_quotient_eq_zero hdim hp I
  finite_dvr_module_card_pow hp m (MO K L p n ⧸ I.ideal) hm
theorem pow_mem_ideal_of_idealIndex_eq (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n k : ℕ} {I : RankTwoIdeal K L p n}
    (hI : idealIndex I = (Nat.card 𝓀[K]) ^ k) :
    algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) ∈ I.ideal := by
  have hann := finite_dvr_module_pow_smul_eq_zero hp k (MO K L p n ⧸ I.ideal)
    (exists_pow_smul_quotient_eq_zero hdim hp I) hI (1 : MO K L p n ⧸ I.ideal)
  change Ideal.Quotient.mk I.ideal ((p ^ k : 𝒪[K]) • 1) = 0 at hann
  rwa [Algebra.smul_def, mul_one, Ideal.Quotient.eq_zero_iff_mem] at hann
/-- For every `k : ℕ`, there are only finitely many rank-2 ideals of `mainOrder K L p n` of index
`(Nat.card 𝓀[K]) ^ k`. -/
theorem finite_setOf_idealIndex_eq (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) :
    Finite {I : RankTwoIdeal K L p n | idealIndex I = (Nat.card 𝓀[K]) ^ k} := by
  let J : Ideal (MO K L p n) := Ideal.span {algebraMap 𝒪[K] _ (p ^ k)}
  have : Finite (MO K L p n ⧸ J) := (finite_quotient_iff_exists_nonzero_int_mem hdim hp.ne_zero
    J).mpr ⟨p ^ k, pow_ne_zero k hp.ne_zero, Ideal.subset_span rfl⟩
  let f : {I : R2 K L p n | idealIndex I = (qK K) ^ k} → Set (MO K L p n ⧸ J) :=
    fun I ↦ (Ideal.Quotient.mk J) '' (I.1.ideal : Set _)
  refine Finite.of_injective f fun I₁ I₂ h12 ↦
    Subtype.ext (RankTwoIdeal.ext (Ideal.ext fun x ↦ ?_))
  have hmem (I : {I : R2 K L p n | idealIndex I = (qK K) ^ k}) :
      x ∈ I.1.ideal ↔ Ideal.Quotient.mk J x ∈ f I := ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
    have hJ : J ≤ I.1.ideal := Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (pow_mem_ideal_of_idealIndex_eq hdim hp I.2))
    simpa using I.1.ideal.sub_mem hy (hJ (Ideal.Quotient.eq.mp hyx))⟩
  rw [hmem I₁, hmem I₂, h12]
private lemma finite_prop_idealIndex_eq (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) (P : R2 K L p n → Prop) :
    Finite {I : R2 K L p n | P I ∧ idealIndex I = (qK K) ^ k} := Set.Finite.to_subtype
  ((Set.finite_coe_iff.mp (finite_setOf_idealIndex_eq hdim hp n k)).subset fun _ h ↦ h.2)
/-- **Theorem 4 (`thm: recurrencestatement`, formal power series form)**:
`ζ_{𝒪_{n+1}}(X) = ζ_{𝒪_{n+1}}^P(X) + X * ζ_{𝒪_n}(X)`. -/
theorem orderZetaSeries_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) : orderZetaSeries K L p (n + 1) =
      principalOrderZetaSeries K L p (n + 1) + PowerSeries.X * orderZetaSeries K L p n := by
  classical
  ext k; rw [map_add, coeff_orderZetaSeries, coeff_principalOrderZetaSeries,
    ← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  rcases k with _ | k'
  · rw [show {I : R2 K L p (n + 1) | idealIndex I = (qK K) ^ 0} = {I | I.ideal.IsPrincipal ∧
        idealIndex I = (qK K) ^ 0} by ext I; simp only [Set.mem_ofPred_eq, pow_zero]; exact
      ⟨fun h ↦ ⟨(idealIndex_eq_one_iff I).mp h ▸ ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩, h⟩,
        And.right⟩]; simp
  · simp only [show 1 ≤ k' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, coeff_orderZetaSeries]
    let P := {I : R2 K L p (n + 1) | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ (k' + 1)}
    let NP := {I : R2 K L p (n + 1) | ¬ I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ (k' + 1)}
    let eSplit : {I : R2 K L p (n + 1) | idealIndex I = (qK K) ^ (k' + 1)} ≃ P ⊕ NP :=
      { toFun := fun ⟨I, hI⟩ ↦
          if h : I.ideal.IsPrincipal then .inl ⟨I, h, hI⟩ else .inr ⟨I, h, hI⟩
        invFun := Sum.elim (fun ⟨I, _, hI⟩ ↦ ⟨I, hI⟩) (fun ⟨I, _, hI⟩ ↦ ⟨I, hI⟩)
        left_inv := fun ⟨I, _⟩ ↦ by by_cases h : I.ideal.IsPrincipal <;> simp [h]
        right_inv := fun x ↦ by rcases x with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h] }
    let eNP : {J : R2 K L p n | idealIndex J = (qK K) ^ k'} ≃ NP := Equiv.ofBijective
      (fun ⟨J, hJ⟩ ↦ ⟨travelingMap hdim hp.ne_zero n J, not_isPrincipal_of_mem_range_travelingMap
        hdim hp n J, by rw [travelingMap_idealIndex hdim hp n J, hJ, pow_succ']⟩)
      ⟨fun _ _ h ↦ Subtype.ext (travelingMap_injective hdim hp.ne_zero n
        (congrArg Subtype.val h)), fun ⟨I, hnp, hI⟩ ↦ let ⟨J, hJ⟩ :=
        (mem_range_travelingMap_iff_not_isPrincipal hdim hp n I).mpr hnp; ⟨⟨J, mul_left_cancel₀
        (qK_ne_zero K) (by rw [← travelingMap_idealIndex hdim hp n J, hJ, hI, pow_succ'])⟩,
        Subtype.ext hJ⟩⟩
    have _ := finite_prop_idealIndex_eq hdim hp (n + 1) (k' + 1) (·.ideal.IsPrincipal)
    have _ := finite_prop_idealIndex_eq hdim hp (n + 1) (k' + 1) (¬ ·.ideal.IsPrincipal)
    rw [Nat.card_congr eSplit, Nat.card_sum, ← Nat.card_congr eNP]; norm_cast

end IdealIndex

/-! ### 2. Element and ideal types (`ε`, `η`), contribution `c(ω)`, and index formula -/

section IdealTypes
/-- The type `ω` of an element or principal rank-2 ideal in a quadratic `K`-algebra: either a
nonnegative integer `nonsplit w` (for `L` a field) or `split w₁ w₂` (for `L ≃ₐ[K] K × K`). -/
inductive QuadType : Type
  | nonsplit (w : ℕ) : QuadType | split (w₁ w₂ : ℕ) : QuadType
  deriving DecidableEq
/-- Componentwise addition on `QuadType` within each case. -/
def QuadType.add : QuadType → QuadType → QuadType
  | .nonsplit a, .nonsplit b => .nonsplit (a + b)
  | .split a₁ a₂, .split b₁ b₂ => .split (a₁ + b₁) (a₂ + b₂)
  | .nonsplit a, .split _ _ => .nonsplit a | .split a₁ a₂, .nonsplit _ => .split a₁ a₂
instance : Add QuadType := ⟨QuadType.add⟩
@[simp] theorem QuadType.nonsplit_add_nonsplit (a b : ℕ) :
    QuadType.nonsplit a + QuadType.nonsplit b = QuadType.nonsplit (a + b) := by rfl
@[simp] theorem QuadType.split_add_split (a₁ a₂ b₁ b₂ : ℕ) :
    QuadType.split a₁ a₂ + QuadType.split b₁ b₂ = QuadType.split (a₁ + b₁) (a₂ + b₂) := by rfl
/-- Componentwise partial order on `QuadType` within each case. -/
def QuadType.le : QuadType → QuadType → Prop
  | .nonsplit a, .nonsplit b => a ≤ b | .split a₁ a₂, .split b₁ b₂ => a₁ ≤ b₁ ∧ a₂ ≤ b₂
  | .nonsplit _, .split _ _ => False | .split _ _, .nonsplit _ => False
instance : PartialOrder QuadType where
  le := QuadType.le; le_refl x := by cases x <;> simp [QuadType.le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [QuadType.le] <;> omega
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [QuadType.le] <;> omega
@[simp] theorem QuadType.nonsplit_le_nonsplit (a b : ℕ) :
    QuadType.nonsplit a ≤ QuadType.nonsplit b ↔ a ≤ b := by rfl
@[simp] theorem QuadType.split_le_split (a₁ a₂ b₁ b₂ : ℕ) :
    QuadType.split a₁ a₂ ≤ QuadType.split b₁ b₂ ↔ a₁ ≤ b₁ ∧ a₂ ≤ b₂ := by rfl
@[simp] theorem QuadType.not_nonsplit_le_split (a b₁ b₂ : ℕ) :
    ¬ (QuadType.nonsplit a ≤ QuadType.split b₁ b₂) := fun h ↦ h
@[simp] theorem QuadType.not_split_le_nonsplit (a₁ a₂ b : ℕ) :
    ¬ (QuadType.split a₁ a₂ ≤ QuadType.nonsplit b) := fun h ↦ h
/-- Minimum coordinate valuation `η(ω)` (`Def. 6`). -/
def QuadType.eta : QuadType → ℕ | .nonsplit w => w | .split w₁ w₂ => min w₁ w₂
@[simp] theorem QuadType.eta_nonsplit (w : ℕ) : (QuadType.nonsplit w).eta = w := by rfl
@[simp] theorem QuadType.eta_split (w₁ w₂ : ℕ) : (QuadType.split w₁ w₂).eta = min w₁ w₂ := by rfl
/-- Type contribution `c(ω)` (`Def. 9`): `f * ω` in the nonsplit case (`f = inertiaDegree K L`)
and `ω₁ + ω₂` in the split case. -/
def QuadType.contrib (f : ℕ) : QuadType → ℕ | .nonsplit w => f * w | .split w₁ w₂ => w₁ + w₂
@[simp] theorem QuadType.contrib_nonsplit (f w : ℕ) :
    (QuadType.nonsplit w).contrib f = f * w := by rfl
@[simp] theorem QuadType.contrib_split (f w₁ w₂ : ℕ) :
    (QuadType.split w₁ w₂).contrib f = w₁ + w₂ := by rfl
/-- Ideal threshold `t_n`: `n * e` in the nonsplit case (`e = ramificationIndex K L`) and `n` in
the split case (`Def. 8`). -/
def QuadType.threshold (e n : ℕ) : QuadType → ℕ | .nonsplit _ => n * e | .split _ _ => n
@[simp] theorem QuadType.threshold_nonsplit (e n w : ℕ) :
    (QuadType.nonsplit w).threshold e n = n * e := by rfl
@[simp] theorem QuadType.threshold_split (e n w₁ w₂ : ℕ) :
    (QuadType.split w₁ w₂).threshold e n = n := by rfl
/-- Low type (`Def. 7` / `Def. 8`): `η(ω) < t_n`. -/
def QuadType.IsLow (e n : ℕ) (ω : QuadType) : Prop := ω.eta < ω.threshold e n
/-- High type (`Def. 7` / `Def. 8`): `t_n ≤ η(ω)`. -/
def QuadType.IsHigh (e n : ℕ) (ω : QuadType) : Prop := ω.threshold e n ≤ ω.eta
@[simp] theorem QuadType.isLow_nonsplit_iff (e n w : ℕ) :
    (QuadType.nonsplit w).IsLow e n ↔ w < n * e := by rfl
@[simp] theorem QuadType.isLow_split_iff (e n w₁ w₂ : ℕ) :
    (QuadType.split w₁ w₂).IsLow e n ↔ w₁ < n ∨ w₂ < n := by simp [QuadType.IsLow, min_lt_iff]
@[simp] theorem QuadType.isHigh_nonsplit_iff (e n w : ℕ) :
    (QuadType.nonsplit w).IsHigh e n ↔ n * e ≤ w := by rfl
@[simp] theorem QuadType.isHigh_split_iff (e n w₁ w₂ : ℕ) :
    (QuadType.split w₁ w₂).IsHigh e n ↔ n ≤ w₁ ∧ n ≤ w₂ := by simp [QuadType.IsHigh, le_min_iff]

private lemma isUnit_span_generator {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] {p : 𝒪[K]} {n : ℕ}
    (I : R2 K L p n) {α : MO K L p n} (hα : I.ideal = Ideal.span {α}) : IsUnit (α : L) := by
  obtain ⟨r, hr0, hr_mem⟩ := not_finite_quotient_exists_nz I.finite_quotient
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα ▸ hr_mem)
  have hL : (α : L) * (c : L) = algebraMap K L (r : K) := by
    simpa [algMap_int_eq] using congrArg Subtype.val hc.symm
  exact isUnit_of_mul_isUnit_left (hL ▸ (Ne.isUnit (coe_ne_zero hr0)).map (algebraMap K L))
private lemma span_singleton_eq_iff_exists_unit_mul {K L : Type*} [Field K] [ValuativeRel K]
    [CommRing L] [Algebra K L] {p : 𝒪[K]} {n : ℕ} {α β : MO K L p n} (hα : IsUnit (α : L)) :
    (Ideal.span {α} : Ideal (MO K L p n)) = Ideal.span {β} ↔ ∃ u : (MO K L p n)ˣ, β = u * α := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ (Ideal.span_singleton_mul_left_unit u.isUnit α).symm⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span rfl)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span rfl)
  have hrs : r * s = 1 := Subtype.ext <| hα.mul_right_cancel (by
    have h1 := congrArg Subtype.val hr; have h2 := congrArg Subtype.val hs
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, one_mul]; simp only [Subalgebra.coe_mul] at h1 h2
    linear_combination -(s : L) * h1 - h2)
  exact ⟨(isUnit_iff_exists_inv.mpr ⟨s, hrs⟩).unit, by rw [hr, mul_comm]; rfl⟩
private lemma choose_principal_eq_unit_mul {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] {p : 𝒪[K]}
    {n : ℕ} (I : R2 K L p n) (hpr : I.ideal.IsPrincipal) {α : MO K L p n}
    (hα : I.ideal = Ideal.span {α}) : ∃ u : (MO K L p n)ˣ,
      icCoe (Classical.choose hpr.principal) = (unitIncl p n u : IC K L) * icCoe α := by
  obtain ⟨u, hu⟩ := (span_singleton_eq_iff_exists_unit_mul (isUnit_span_generator I hα)).mp
    (hα.symm.trans (Classical.choose_spec hpr.principal))
  exact ⟨u, Subtype.ext (by rw [hu]; rfl)⟩
private lemma relIndex_mainOrder_integralClosure {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) :
    ∀ n : ℕ, (MO K L p n).toSubring.toAddSubgroup.relIndex
        (IC K L).toSubring.toAddSubgroup = (qK K) ^ n
  | 0 => by
    rw [show MO K L p 0 = IC K L from mainOrder_zero p, AddSubgroup.relIndex_self, pow_zero]
  | n + 1 => by
    rw [← AddSubgroup.relIndex_mul_relIndex _ (MO K L p n).toSubring.toAddSubgroup _
        (mainOrder_succ_le p n) (mainOrder_le_integralClosure p n),
      relIndex_mainOrder_succ hdim hp n, relIndex_mainOrder_integralClosure hdim hp n, pow_succ']
private lemma idealIndex_span_eq_integralClosure_card {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (I : R2 K L p n) {α : MO K L p n} (hI : I.ideal = Ideal.span {α})
    (hα : IsUnit (α : L)) : idealIndex I = Nat.card (IC K L ⧸ Ideal.span {icCoe α}) := by
  let α₀ := icCoe α; let sub (S : Subalgebra 𝒪[K] L) := S.toSubring.toAddSubgroup
  let mulL : L ≃+ L :=
    { toFun := ((α : L) * ·), invFun := (((hα.unit⁻¹ : Lˣ) : L) * ·), map_add' := mul_add _
      left_inv := fun _ ↦ by
        dsimp; rw [← mul_assoc, (congrArg _ hα.unit_spec.symm).trans (Units.inv_mul _), one_mul]
      right_inv := fun _ ↦ by
        dsimp
        rw [← mul_assoc, (congrArg (· * _) hα.unit_spec.symm).trans (Units.mul_inv _), one_mul] }
  let φ := mulL.toAddMonoidHom
  have card_span (S : Subalgebra 𝒪[K] L) (a : S) (ha : (a : L) = (α : L)) :
      Nat.card (S ⧸ Ideal.span {a}) = ((sub S).map φ).relIndex (sub S) := by
    let e := QuotientAddGroup.congr (Ideal.span {a}).toAddSubgroup
      (((sub S).map φ).addSubgroupOf (sub S)) (AddEquiv.refl _) (by
        ext ⟨x, hx⟩; rw [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
        change (∃ y ∈ Ideal.span {a}, y = ⟨x, hx⟩) ↔ ∃ y ∈ S, (α : L) * y = x
        exact ⟨fun ⟨_, hy, hyx⟩ ↦ let ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy; ⟨c, c.2, by
            simpa [Subalgebra.coe_mul, ha] using congrArg Subtype.val (hc.symm.trans hyx)⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨⟨x, hx⟩, Ideal.mem_span_singleton.mpr ⟨⟨y, hy⟩, Subtype.ext
            (by simpa [Subalgebra.coe_mul, ha] using hyx.symm)⟩, rfl⟩⟩)
    change Nat.card (S ⧸ (Ideal.span {a}).toAddSubgroup) = _
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
  let O₀ := sub (IC K L); let Oₙ := sub (MO K L p n)
  have hOₙ_le : Oₙ ≤ O₀ := mainOrder_le_integralClosure p n
  have hprod : (Oₙ.map φ).relIndex Oₙ * Oₙ.relIndex O₀ =
      (Oₙ.map φ).relIndex (O₀.map φ) * (O₀.map φ).relIndex O₀ := by
    rw [AddSubgroup.relIndex_mul_relIndex _ Oₙ O₀
        (by rintro _ ⟨x, hx, rfl⟩; exact (MO K L p n).mul_mem α.2 hx) hOₙ_le,
      AddSubgroup.relIndex_mul_relIndex _ (O₀.map φ) O₀ (AddSubgroup.map_mono hOₙ_le)
        (by rintro _ ⟨x, hx, rfl⟩; exact (IC K L).mul_mem α₀.2 hx)]
  have hrel_map : (Oₙ.map φ).relIndex (O₀.map φ) = Oₙ.relIndex O₀ := by
    let eQ := QuotientAddGroup.congr (Oₙ.addSubgroupOf O₀) ((Oₙ.map φ).addSubgroupOf (O₀.map φ))
      (mulL.addSubgroupMap O₀) (by
        ext ⟨z, hz⟩; rw [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
        exact ⟨fun ⟨⟨x, _⟩, hxₙ, hzx⟩ ↦ ⟨x, AddSubgroup.mem_addSubgroupOf.mp hxₙ,
            congrArg (fun t : O₀.map φ ↦ (t : L)) hzx⟩,
          fun ⟨x, hxₙ, hzx⟩ ↦ ⟨⟨x, hOₙ_le hxₙ⟩, hxₙ, Subtype.ext hzx⟩⟩)
    simp only [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_congr eQ.toEquiv]
  have hOₙ_pos : Oₙ.relIndex O₀ ≠ 0 :=
    (relIndex_mainOrder_integralClosure hdim hp n).symm ▸ pow_ne_zero n (qK_ne_zero K)
  rw [hrel_map, mul_comm (Oₙ.relIndex O₀)] at hprod
  rw [idealIndex_def, hI, card_span _ α rfl, card_span _ α₀ rfl]
  exact mul_right_cancel₀ hOₙ_pos hprod
private lemma natCard_quotient_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {z : R} (hz : z ≠ 0) : Nat.card (R ⧸ Ideal.span {z}) =
      (Nat.card (ResidueField R)) ^ WithTop.untop (addVal R z) (mt addVal_eq_top_iff.mp hz) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  obtain ⟨k, u, hz_eq⟩ := eq_unit_mul_pow_irreducible hz hπ
  have hk : k = WithTop.untop (addVal R z) (mt addVal_eq_top_iff.mp hz) := Nat.cast_injective
    (R := ℕ∞) ((addVal_def z u hπ k hz_eq).symm.trans (WithTop.coe_untop _ _).symm)
  rw [show Ideal.span {z} = maximalIdeal R ^ k by rw [hz_eq,
      Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hπ.maximalIdeal_eq],
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, hk]

section NonsplitType
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L]
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
private lemma coe_symm_integerRingEquiv_ne_zero {x : IC K L} (hx : x ≠ 0) :
    ((iRing K L).symm x : 𝒪[L]) ≠ 0 := fun h ↦ hx ((iRing K L).symm.injective (by simpa using h))
/-- The type `ε(x) = val_π(x) : ℕ` of a nonzero element `x ∈ 𝒪_L` in the nonsplit case
(`Def. 6`). -/
def nonsplitElemType (x : integralClosure 𝒪[K] L) (hx : x ≠ 0) : ℕ := WithTop.untop
  (IsDiscreteValuationRing.addVal 𝒪[L] ((TauCeti.integerRingEquivIntegralClosure K L).symm x))
  (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp (coe_symm_integerRingEquiv_ne_zero hx))
theorem nonsplitElemType_coe_eq_addVal (x : integralClosure 𝒪[K] L) (hx : x ≠ 0) :
    ((nonsplitElemType x hx : ℕ) : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[L]
      ((TauCeti.integerRingEquivIntegralClosure K L).symm x) := WithTop.coe_untop _ _
theorem nonsplitElemType_congr {x y : integralClosure 𝒪[K] L} (h : x = y) (hx : x ≠ 0)
    (hy : y ≠ 0) : nonsplitElemType x hx = nonsplitElemType y hy := by subst h; rfl
@[simp] theorem nonsplitElemType_one : nonsplitElemType (K := K) (L := L) 1 one_ne_zero = 0 :=
  Nat.cast_injective (R := ℕ∞) (by simp [nonsplitElemType_coe_eq_addVal, AddValuation.map_one])
@[simp] theorem nonsplitElemType_unit (u : (integralClosure 𝒪[K] L)ˣ) :
    nonsplitElemType (u : integralClosure 𝒪[K] L) u.isUnit.ne_zero = 0 :=
  Nat.cast_injective (R := ℕ∞) (by
    rw [nonsplitElemType_coe_eq_addVal, Nat.cast_zero]
    exact addVal_eq_zero_iff.mpr (u.isUnit.map (iRing K L).symm.toRingHom))
theorem nonsplitElemType_mul {x y : integralClosure 𝒪[K] L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y ≠ 0) : nonsplitElemType (x * y) hxy =
      nonsplitElemType x hx + nonsplitElemType y hy := Nat.cast_injective (R := ℕ∞) (by
  simp only [Nat.cast_add, nonsplitElemType_coe_eq_addVal, map_mul, AddValuation.map_mul])
theorem nonsplitElemType_unit_mul (u : (integralClosure 𝒪[K] L)ˣ) {x : integralClosure 𝒪[K] L}
    (hx : x ≠ 0) (hux : (u : integralClosure 𝒪[K] L) * x ≠ 0) :
    nonsplitElemType ((u : integralClosure 𝒪[K] L) * x) hux = nonsplitElemType x hx := by
  rw [nonsplitElemType_mul u.isUnit.ne_zero hx hux, nonsplitElemType_unit, zero_add]
theorem nonsplitElemType_algebraMap {a : 𝒪[K]} (ha : a ≠ 0)
    (hx : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) a ≠ 0) :
    nonsplitElemType (algebraMap 𝒪[K] (integralClosure 𝒪[K] L) a) hx =
      TauCeti.ramificationIndex K L * WithTop.untop (IsDiscreteValuationRing.addVal 𝒪[K] a)
        (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha) := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [nonsplitElemType_coe_eq_addVal, AlgEquiv.commutes, TauCeti.addVal_algebraMap, nsmul_eq_mul,
    Nat.cast_mul]
  exact congrArg _ (WithTop.coe_untop _ _).symm
/-- The type `ε(I) : ℕ` of a principal rank-2 ideal `I ⊆ 𝒪_n` in the nonsplit case (`Def. 6`). -/
def nonsplitIdealType {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) : ℕ :=
  nonsplitElemType (icCoe (Classical.choose hpr.principal)) fun h ↦
    (isUnit_span_generator I (Classical.choose_spec hpr.principal)).ne_zero
      (congrArg Subtype.val h)
/-- `nonsplitIdealType I` equals `nonsplitElemType` of any generator `α` of `I`
(generator independence, `Def. 6`). -/
theorem nonsplitIdealType_eq_nonsplitElemType {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) {α : mainOrder K L p n} (hα : I.ideal = Ideal.span {α}) :
    ∃ hα0 : (⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ : integralClosure 𝒪[K] L) ≠ 0,
      nonsplitIdealType I hpr =
        nonsplitElemType ⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ hα0 := by
  have hα0 : icCoe α ≠ 0 := fun h ↦ (isUnit_span_generator I hα).ne_zero (congrArg Subtype.val h)
  obtain ⟨u, hgu⟩ := choose_principal_eq_unit_mul I hpr hα
  exact ⟨hα0, (nonsplitElemType_congr hgu _ (mul_ne_zero (unitIncl p n u).isUnit.ne_zero
    hα0)).trans (nonsplitElemType_unit_mul (unitIncl p n u) hα0 _)⟩
/-- **Index formula (`eq: index value contribution`, nonsplit case, repaired sign)**:
`[𝒪_n : I] = q ^ (f * ε(I))`. -/
theorem nonsplit_idealIndex_eq (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    idealIndex I = (Nat.card 𝓀[K]) ^ (TauCeti.inertiaDegree K L * nonsplitIdealType I hpr) := by
  have _ := TauCeti.finite_of_valuativeExtension K L
  obtain ⟨α, hα⟩ := hpr.principal; have hαu := isUnit_span_generator I hα
  obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hα
  let α₀ := icCoe α; let y : 𝒪[L] := (iRing K L).symm α₀
  have hcard_eq := Nat.card_congr (Ideal.quotientEquiv (Ideal.span {α₀}) (Ideal.span {y})
    (iRing K L).symm.toRingEquiv (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toEquiv
  rw [idealIndex_span_eq_integralClosure_card hdim hp I hα hαu, hcard_eq,
    natCard_quotient_span_singleton (coe_symm_integerRingEquiv_ne_zero hα0),
    show WithTop.untop (addVal 𝒪[L] y) (mt addVal_eq_top_iff.mp
      (coe_symm_integerRingEquiv_ne_zero hα0)) = nonsplitIdealType I hpr from htype.symm,
    TauCeti.natCard_residueField (K := K) (L := L), ← pow_mul]
end NonsplitType

section SplitType
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]
private lemma splitElem_ne_zero (e : L ≃ₐ[K] K × K) {x : IC K L} (hx : IsUnit (x : L)) :
    (spEquiv e x).1 ≠ 0 ∧ (spEquiv e x).2 ≠ 0 := by
  have hc := coe_integralClosureProdEquiv_apply ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)
  rw [AlgEquiv.coe_mapIntegralClosure] at hc; have hu := Prod.isUnit_iff.mp (hx.map e.toRingHom)
  exact ⟨fun h ↦ hu.1.ne_zero (hc.1.symm.trans (congrArg Subtype.val h)),
    fun h ↦ hu.2.ne_zero (hc.2.symm.trans (congrArg Subtype.val h))⟩
/-- The type `ε(x) = (val_p(x₁), val_p(x₂)) : ℕ × ℕ` of an element `x ∈ 𝒪_L` that is a unit
in `L` in the split case (`Def. 6`). -/
def splitElemType (e : L ≃ₐ[K] K × K) (x : integralClosure 𝒪[K] L) (hx : IsUnit (x : L)) :
    ℕ × ℕ :=
  let y := integralClosureProdEquiv K ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)
  (WithTop.untop (addVal 𝒪[K] y.1) (mt addVal_eq_top_iff.mp (splitElem_ne_zero e hx).1),
    WithTop.untop (addVal 𝒪[K] y.2) (mt addVal_eq_top_iff.mp (splitElem_ne_zero e hx).2))
theorem splitElemType_fst_coe (e : L ≃ₐ[K] K × K) (x : integralClosure 𝒪[K] L)
    (hx : IsUnit (x : L)) : (((splitElemType e x hx).1 : ℕ) : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K]
        (integralClosureProdEquiv K ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)).1 :=
  WithTop.coe_untop _ _
theorem splitElemType_snd_coe (e : L ≃ₐ[K] K × K) (x : integralClosure 𝒪[K] L)
    (hx : IsUnit (x : L)) : (((splitElemType e x hx).2 : ℕ) : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K]
        (integralClosureProdEquiv K ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)).2 :=
  WithTop.coe_untop _ _
theorem splitElemType_congr (e : L ≃ₐ[K] K × K) {x y : integralClosure 𝒪[K] L} (h : x = y)
    (hx : IsUnit (x : L)) (hy : IsUnit (y : L)) :
    splitElemType e x hx = splitElemType e y hy := by subst h; rfl
@[simp] theorem splitElemType_one (e : L ≃ₐ[K] K × K) : splitElemType e 1 isUnit_one = (0, 0) :=
  by ext <;> apply Nat.cast_injective (R := ℕ∞) <;>
    simp [splitElemType_fst_coe, splitElemType_snd_coe]
@[simp] theorem splitElemType_unit (e : L ≃ₐ[K] K × K) (u : (integralClosure 𝒪[K] L)ˣ)
    (hu : IsUnit ((u : integralClosure 𝒪[K] L) : L)) :
    splitElemType e (u : integralClosure 𝒪[K] L) hu = (0, 0) := by
  have hu' := Prod.isUnit_iff.mp (u.isUnit.map (spEquiv e).toRingHom)
  ext <;> apply Nat.cast_injective (R := ℕ∞)
  · rw [splitElemType_fst_coe, Nat.cast_zero]; exact addVal_eq_zero_iff.mpr hu'.1
  · rw [splitElemType_snd_coe, Nat.cast_zero]; exact addVal_eq_zero_iff.mpr hu'.2
theorem splitElemType_mul (e : L ≃ₐ[K] K × K) {x y : integralClosure 𝒪[K] L}
    (hx : IsUnit (x : L)) (hy : IsUnit (y : L))
    (hxy : IsUnit ((x * y : integralClosure 𝒪[K] L) : L)) :
    splitElemType e (x * y) hxy = ((splitElemType e x hx).1 + (splitElemType e y hy).1,
      (splitElemType e x hx).2 + (splitElemType e y hy).2) := by
  ext <;> apply Nat.cast_injective (R := ℕ∞) <;>
    simp [splitElemType_fst_coe, splitElemType_snd_coe, AddValuation.map_mul]
theorem splitElemType_unit_mul (e : L ≃ₐ[K] K × K) (u : (integralClosure 𝒪[K] L)ˣ)
    {x : integralClosure 𝒪[K] L} (hx : IsUnit (x : L))
    (hux : IsUnit (((u : integralClosure 𝒪[K] L) * x : integralClosure 𝒪[K] L) : L)) :
    splitElemType e ((u : integralClosure 𝒪[K] L) * x) hux = splitElemType e x hx := by
  rw [splitElemType_mul e (coe_unit_isUnit u) hx hux, splitElemType_unit]; simp
theorem splitElemType_algebraMap (e : L ≃ₐ[K] K × K) {a : 𝒪[K]} (ha : a ≠ 0)
    (hx : IsUnit ((algebraMap 𝒪[K] (integralClosure 𝒪[K] L) a : integralClosure 𝒪[K] L) : L)) :
    let d := WithTop.untop (IsDiscreteValuationRing.addVal 𝒪[K] a)
      (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha)
    splitElemType e (algebraMap 𝒪[K] (integralClosure 𝒪[K] L) a) hx = (d, d) := by
  intro d; have hc := (spEquiv e).commutes a
  ext <;> apply Nat.cast_injective (R := ℕ∞)
  · rw [splitElemType_fst_coe]
    exact (congrArg (addVal 𝒪[K] ·.1) hc).trans (WithTop.coe_untop _ _).symm
  · rw [splitElemType_snd_coe]
    exact (congrArg (addVal 𝒪[K] ·.2) hc).trans (WithTop.coe_untop _ _).symm
/-- The type `ε(I) : ℕ × ℕ` of a principal rank-2 ideal `I ⊆ 𝒪_n` in the split case (`Def. 6`). -/
def splitIdealType (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) : ℕ × ℕ :=
  splitElemType e (icCoe (Classical.choose hpr.principal))
    (isUnit_span_generator I (Classical.choose_spec hpr.principal))
/-- `splitIdealType e I` equals `splitElemType e` of any generator `α` of `I`
(generator independence, `Def. 6`). -/
theorem splitIdealType_eq_splitElemType (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) : ∃ hαu : IsUnit (α : L), splitIdealType e I hpr =
      splitElemType e ⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ hαu := by
  have hαu := isUnit_span_generator I hα; refine ⟨hαu, ?_⟩
  obtain ⟨u, hgu⟩ := choose_principal_eq_unit_mul I hpr hα; let u₀ := unitIncl p n u
  exact (splitElemType_congr e hgu _ ((coe_unit_isUnit u₀).mul hαu)).trans
    (splitElemType_unit_mul e u₀ hαu _)
private def prodQuotEquiv {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) :
    ((R × S) ⧸ I.prod J) ≃+* (R ⧸ I) × (S ⧸ J) :=
  RingEquiv.ofBijective (Ideal.Quotient.lift (I.prod J)
    (RingHom.prod ((Ideal.Quotient.mk I).comp (RingHom.fst R S))
      ((Ideal.Quotient.mk J).comp (RingHom.snd R S))) fun ⟨_, _⟩ h ↦ by
    rw [Ideal.mem_prod] at h; ext <;> simp [Ideal.Quotient.eq_zero_iff_mem, h.1, h.2])
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [RingHom.mem_ker] at hq
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_prod]
      exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hq),
        Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hq)⟩), fun ⟨p₁, p₂⟩ ↦
    let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective p₁
    let ⟨b, hb⟩ := Ideal.Quotient.mk_surjective p₂
    ⟨Ideal.Quotient.mk (I.prod J) (a, b), Prod.ext ha hb⟩⟩
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma split_isReduced_and_finite (e : L ≃ₐ[K] K × K) :
    IsReduced L ∧ Module.Finite K L ∧ Module.finrank K L = 2 :=
  ⟨⟨fun _ ⟨m, hm⟩ ↦ e.injective (by
    rw [map_zero]; exact IsNilpotent.eq_zero ⟨m, by rw [← map_pow, hm, map_zero]⟩)⟩,
    Module.Finite.equiv e.symm.toLinearEquiv,
    by rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]⟩
/-- **Index formula (`eq: index value contribution`, split case, repaired sign)**:
`[𝒪_n : I] = q ^ (ε(I).1 + ε(I).2)`. -/
theorem split_idealIndex_eq (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) : idealIndex I =
      (Nat.card 𝓀[K]) ^ ((splitIdealType e I hpr).1 + (splitIdealType e I hpr).2) := by
  obtain ⟨_, _, hdim⟩ := split_isReduced_and_finite e; obtain ⟨α, hα⟩ := hpr.principal
  obtain ⟨hαu, htype⟩ := splitIdealType_eq_splitElemType e I hpr hα
  let α₀ := icCoe α; let φ := (spEquiv e).toRingEquiv; let y := φ α₀
  have hy1 : y.1 ≠ 0 := (splitElem_ne_zero e (x := α₀) hαu).1
  have hy2 : y.2 ≠ 0 := (splitElem_ne_zero e (x := α₀) hαu).2
  have hspan_prod : (Ideal.span {y} : Ideal (𝒪[K] × 𝒪[K])) =
      (Ideal.span {y.1}).prod (Ideal.span {y.2}) := by
    ext ⟨a, b⟩; simp only [Ideal.mem_span_singleton, Ideal.mem_prod]
    exact ⟨fun ⟨⟨c₁, c₂⟩, h⟩ ↦ ⟨⟨c₁, congrArg Prod.fst h⟩, ⟨c₂, congrArg Prod.snd h⟩⟩,
      fun ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ ↦ ⟨(c₁, c₂), Prod.ext h₁ h₂⟩⟩
  have hcard_prod : Nat.card (IC K L ⧸ Ideal.span {α₀}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {y.1}) * Nat.card (𝒪[K] ⧸ Ideal.span {y.2}) := by
    rw [Nat.card_congr (((Ideal.quotientEquiv (Ideal.span {α₀}) (Ideal.span {y}) φ
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)).trans
      ((Ideal.quotEquivOfEq hspan_prod).trans (prodQuotEquiv _ _))).toEquiv), Nat.card_prod]
  rw [idealIndex_span_eq_integralClosure_card hdim hp I hα hαu, hcard_prod,
    natCard_quotient_span_singleton hy1, natCard_quotient_span_singleton hy2, ← pow_add, htype]
  rfl
end SplitType
end IdealTypes

/-! ### 3. Type classification (Repaired Theorem 5) and Discrepancy 3 counterexample -/

section TypeClassification

private abbrev orderUnitRng (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (m : ℕ) : Subgroup (IC K L)ˣ := MonoidHom.range (unitIncl (K := K) (L := L) p m)

section UnitIndices
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
private lemma mem_range_unitIncl_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (m : ℕ) (u : (IC K L)ˣ) :
    u ∈ orderUnitRng K L p m ↔ ((u : IC K L) : L) ∈ MO K L p m := by
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.1.2, fun hu ↦ ?_⟩; rcases m with _ | m
  · have hinv : ((u⁻¹ : (IC K L)ˣ) : L) ∈ MO K L p 0 := by
      dsimp only [MO]; rw [mainOrder_zero]; exact (u⁻¹ : (IC K L)ˣ).1.2
    exact ⟨⟨⟨(u : L), hu⟩, ⟨_, hinv⟩, Subtype.ext (congrArg (fun t : IC K L ↦ (t : L)) u.mul_inv),
      Subtype.ext (congrArg (fun t : IC K L ↦ (t : L)) u.inv_mul)⟩, Units.ext (Subtype.ext rfl)⟩
  · obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hu
    have ha : IsUnit a := by_contra fun hnu ↦ by
      rw [← mem_nonunits_iff, ← mem_maximalIdeal, hp.maximalIdeal_eq,
        Ideal.mem_span_singleton] at hnu
      obtain ⟨c, rfl⟩ := hnu; let ι₀ := icAlg K L; let w : IC K L := ι₀ c + ι₀ (p ^ m) * ⟨y, hy⟩
      have huw : (u : IC K L) = ι₀ p * w := Subtype.ext (by
        change ((u : IC K L) : L) = ι K L p * (w : L); rw [hxy]; dsimp [w, ι₀]
        simp only [map_mul, map_pow, pow_succ']; ring)
      obtain ⟨q, hq⟩ := isUnit_of_mul_isUnit_left (huw ▸ u.isUnit)
      have hnorm : p * (p * integralNorm hdim (q⁻¹ : _ˣ).1) = 1 := Subtype.ext (by
        have hmul := congrArg (Algebra.norm K) (congrArg (fun t : IC K L ↦ (t : L))
          (by rw [← hq]; exact q.mul_inv : ι₀ p * (q⁻¹ : _ˣ).1 = 1))
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, coe_algMap_subalg, algMap_int_eq, map_mul,
          map_one, Algebra.norm_algebraMap, hdim] at hmul
        push_cast; rw [coe_integralNorm, ← mul_assoc, ← sq, hmul])
      exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨p * integralNorm hdim (q⁻¹ : _ˣ).1, hnorm⟩)
    obtain ⟨v, hv⟩ := (isUnit_mainOrder_iff hdim hp (n := m + 1) (by omega) hy
      (x := (⟨(u : L), hu⟩ : MO K L p (m + 1))) hxy).mpr ha
    exact ⟨v, Units.ext (Subtype.ext (by change (v.1 : L) = (u : L); rw [hv]))⟩
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsReduced L] [Module.Finite K L] in
private lemma antitone_range_unitIncl (p : 𝒪[K]) : Antitone (orderUnitRng K L p) :=
  fun _ _ hle _ ⟨v, hv⟩ ↦ ⟨Units.map (Subalgebra.inclusion
    (mainOrder_antitone p hle)).toRingHom.toMonoidHom v,
    Units.ext (Subtype.ext (by simpa using congrArg (fun t : (IC K L)ˣ ↦ (t.1 : L)) hv))⟩
private lemma finite_quotient_range_unitIncl (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (m : ℕ) : Finite ((IC K L)ˣ ⧸ orderUnitRng K L p m) := by
  let O₀ := IC K L; let J : Ideal O₀ := Ideal.span {icAlg K L (p ^ m)}
  let J₀ : Ideal (MO K L p 0) := Ideal.span {algebraMap 𝒪[K] _ (p ^ m)}
  have _ : Finite (MO K L p 0 ⧸ J₀) := (finite_quotient_iff_exists_nonzero_int_mem hdim hp.ne_zero
    J₀).mpr ⟨p ^ m, pow_ne_zero m hp.ne_zero, Ideal.subset_span rfl⟩
  have _ : Finite (O₀ ⧸ J) := Finite.of_equiv _ (Ideal.quotientEquiv J J₀ (Subalgebra.equivOfEq
    O₀ (MO K L p 0) (mainOrder_zero p).symm).toRingEquiv
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)).symm.toEquiv
  have _ : Finite (O₀ ⧸ J)ˣ := Finite.of_injective Units.val Units.val_injective
  let ψ : O₀ˣ →* (O₀ ⧸ J)ˣ := Units.map (Ideal.Quotient.mk J).toMonoidHom
  have hker_le : ψ.ker ≤ orderUnitRng K L p m := fun u hu ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Units.ext_iff.mp hu))
    rw [mem_range_unitIncl_iff hdim hp m]; refine mem_mainOrder_iff.mpr ⟨1, (c : L), c.2, ?_⟩
    have hL := congrArg Subtype.val hc; rw [Subalgebra.coe_sub, Subalgebra.coe_one,
      Subalgebra.coe_mul, coe_algMap_subalg, map_pow] at hL
    have h1 : (ι K L 1 : L) = 1 := map_one _; linear_combination hL + h1.symm
  have _ : Finite (O₀ˣ ⧸ ψ.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψ).symm.toEquiv
  exact Finite.of_surjective (QuotientGroup.map _ _ (MonoidHom.id _) (by simpa using hker_le))
    fun q ↦ Quotient.inductionOn' q fun u ↦ ⟨QuotientGroup.mk u, rfl⟩
/-- The index `[𝒪_0^* : 𝒪_m^*]` is positive for every `m : ℕ`. -/
theorem orderUnits_index_pos (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (m : ℕ) : 0 < (MonoidHom.range (Units.map (Subalgebra.inclusion
      (mainOrder_le_integralClosure (K := K) (L := L) p m)).toRingHom.toMonoidHom)).index := by
  have _ := finite_quotient_range_unitIncl hdim hp m
  rw [Subgroup.index_eq_card]; exact @Nat.card_pos _ ⟨1⟩ _
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsReduced L] [Module.Finite K L] in
/-- Index relation `[𝒪_{n-d}^* : 𝒪_n^*] * [𝒪_0^* : 𝒪_{n-d}^*] = [𝒪_0^* : 𝒪_n^*]`. -/
theorem orderUnits_relIndex_mul_index (p : 𝒪[K]) (d n : ℕ) :
    (MonoidHom.range (Units.map (Subalgebra.inclusion
        (mainOrder_le_integralClosure (K := K) (L := L) p n)).toRingHom.toMonoidHom)).relIndex
        (MonoidHom.range (Units.map (Subalgebra.inclusion
          (mainOrder_le_integralClosure (K := K) (L := L) p (n - d))).toRingHom.toMonoidHom)) *
      (MonoidHom.range (Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure
        (K := K) (L := L) p (n - d))).toRingHom.toMonoidHom)).index =
      (MonoidHom.range (Units.map (Subalgebra.inclusion
        (mainOrder_le_integralClosure (K := K) (L := L) p n)).toRingHom.toMonoidHom)).index :=
  Subgroup.relIndex_mul_index (antitone_range_unitIncl p (Nat.sub_le n d))
private lemma algebraMap_pow_mul_mem_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {d n : ℕ} (hdn : d ≤ n) (z : IC K L) :
    ι K L (p ^ d) * (z : L) ∈ MO K L p n ↔ (z : L) ∈ MO K L p (n - d) := by
  have hp' : (ι K L p) ^ n = ι K L (p ^ d) * ι K L (p ^ (n - d)) := by
    rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_of_le hdn]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hmem
    let w₀ : IC K L := z - icAlg K L (p ^ (n - d)) * ⟨y, hy⟩
    have haw : icAlg K L a = icAlg K L (p ^ d) * w₀ := Subtype.ext (by
      change ι K L a = ι K L (p ^ d) * (w₀ : L); dsimp [w₀]; rw [mul_sub, hxy]
      simp only [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdn, map_pow]; ring)
    have hnorm : a ^ 2 = p ^ (2 * d) * integralNorm hdim w₀ := Subtype.ext (by
      have hn := congrArg (Algebra.norm K) (congrArg Subtype.val haw)
      rw [coe_algMap_subalg, algMap_int_eq, Subalgebra.coe_mul, coe_algMap_subalg, algMap_int_eq,
        Algebra.norm_algebraMap, map_mul, Algebra.norm_algebraMap, hdim,
        ← coe_integralNorm hdim w₀] at hn
      push_cast; rw [hn, Subring.coe_pow, ← pow_mul, mul_comm d 2])
    have hdvd : p ^ d ∣ a := by
      by_cases ha0 : a = 0; · exact ha0 ▸ dvd_zero _
      · obtain ⟨r, u, ha_eq⟩ := eq_unit_mul_pow_irreducible ha0 hp
        have hdr := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
          ((u.isUnit.pow 2).dvd_mul_left.mp ⟨integralNorm hdim w₀, (by
            rw [ha_eq, mul_pow, ← pow_mul, mul_comm r 2] :
            (u : 𝒪[K]) ^ 2 * p ^ (2 * r) = a ^ 2).trans hnorm⟩)
        exact ⟨u * p ^ (r - d), by
          rw [ha_eq, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
    rcases hdvd with ⟨b, rfl⟩
    exact mem_mainOrder_iff.mpr ⟨b, y, hy, (isUnit_algMap_ne_zero (pow_ne_zero d
      hp.ne_zero)).mul_left_cancel (by rw [hxy, hp', map_mul]; simp only [map_pow]; ring)⟩
  · obtain ⟨a, y, hy, hz⟩ := mem_mainOrder_iff.mp hmem
    exact mem_mainOrder_iff.mpr ⟨p ^ d * a, y, hy, by rw [hz, hp', map_mul]; simp [map_pow]; ring⟩
private lemma mul_algMap_pow_mem_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {d n : ℕ} (hd : d ≤ n) (u : (IC K L)ˣ) :
    ((u : IC K L) : L) * (icAlg K L (p ^ d) : L) ∈ MO K L p n ↔
      u ∈ orderUnitRng K L p (n - d) := by
  rw [mul_comm, coe_algMap_subalg, algebraMap_pow_mul_mem_mainOrder_iff hdim hp hd,
    mem_range_unitIncl_iff hdim hp (n - d)]
private lemma fiber_card_eq_relIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x₀ : IC K L) (hx₀ : IsUnit (x₀ : L))
    (F : Set {I : R2 K L p n // I.ideal.IsPrincipal})
    (hF : ∀ I, I ∈ F ↔ ∃ (α : MO K L p n) (u : (IC K L)ˣ),
      I.1.ideal = Ideal.span {α} ∧ (α : L) = ((u : IC K L) : L) * (x₀ : L))
    (Ksub : Subgroup (IC K L)ˣ) (_ : orderUnitRng K L p n ≤ Ksub)
    (hK : ∀ u : (IC K L)ˣ, ((u : IC K L) : L) * (x₀ : L) ∈ MO K L p n ↔ u ∈ Ksub) :
    F.Nonempty ∧ Nat.card F = (orderUnitRng K L p n).relIndex Ksub := by
  let incl := unitIncl (K := K) (L := L) p n; let Hₙ := orderUnitRng K L p n
  let mkα (u : Ksub) : MO K L p n := ⟨((u.1 : IC K L) : L) * (x₀ : L), (hK u.1).mpr u.2⟩
  let g (u : Ksub) : F := ⟨⟨⟨Ideal.span {mkα u}, (finite_quotient_iff_exists_isUnit hdim
    hp.ne_zero _).mpr ⟨mkα u, Ideal.subset_span rfl, (coe_unit_isUnit u.1).mul hx₀⟩⟩,
    ⟨⟨mkα u, rfl⟩⟩⟩, (hF _).mpr ⟨mkα u, u.1, rfl, rfl⟩⟩
  have hiff (a b : Ksub) : g a = g b ↔ a⁻¹ * b ∈ Hₙ.subgroupOf Ksub := by
    rw [Subtype.ext_iff, Subtype.ext_iff, RankTwoIdeal.ext_iff, Subgroup.mem_subgroupOf]
    change Ideal.span {mkα a} = Ideal.span {mkα b} ↔ _
    rw [span_singleton_eq_iff_exists_unit_mul ((coe_unit_isUnit a.1).mul hx₀)]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext ?_⟩⟩
    · have h := congrArg Subtype.val hv; dsimp [mkα] at h
      have hvL : (b.1 : (IC K L)ˣ) = incl v * a.1 :=
        Units.ext (Subtype.ext (hx₀.mul_right_cancel (by rw [h]; simp [incl, mul_assoc])))
      change incl v = a.1⁻¹ * b.1; rw [hvL, mul_comm (incl v), inv_mul_cancel_left]
    · have hba : (b.1 : (IC K L)ˣ) = incl v * a.1 := by
        rw [show incl v = a.1⁻¹ * b.1 from hv, mul_comm, mul_inv_cancel_left]
      simpa [mkα, incl, Subalgebra.coe_mul, mul_assoc] using
        congrArg (fun t : (IC K L)ˣ ↦ ((t : IC K L) : L) * (x₀ : L)) hba
  let q : Ksub ⧸ Hₙ.subgroupOf Ksub → F := Quotient.lift g fun a b hab ↦
    (hiff a b).mpr (QuotientGroup.leftRel_apply.mp hab)
  have hbij : Function.Bijective q := ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y
      (fun a b h ↦ QuotientGroup.eq.mpr ((hiff a b).mp h)) hxy, fun ⟨I, hI⟩ ↦ by
    obtain ⟨α, u, hα, hu⟩ := (hF I).mp hI
    refine ⟨QuotientGroup.mk ⟨u, (hK u).mp (hu ▸ α.2)⟩, Subtype.ext (Subtype.ext
      (RankTwoIdeal.ext ?_))⟩; change Ideal.span {mkα ⟨u, _⟩} = I.1.ideal
    rw [show mkα ⟨u, (hK u).mp (hu ▸ α.2)⟩ = α from Subtype.ext hu.symm, hα]⟩
  exact ⟨⟨(g 1).1, (g 1).2⟩, by
    rw [← Nat.card_congr (Equiv.ofBijective q hbij), Subgroup.relIndex, Subgroup.index_eq_card]⟩
private lemma exists_unit_mul_of_addVal_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hval : addVal R x = addVal R y) : ∃ u : Rˣ, y = (u : R) * x := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  obtain ⟨kx, ux, hxeq⟩ := eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨ky, uy, hyeq⟩ := eq_unit_mul_pow_irreducible hy hπ
  have hk : kx = ky := Nat.cast_injective (R := ℕ∞)
    (by rw [← addVal_def x ux hπ kx hxeq, hval, addVal_def y uy hπ ky hyeq])
  exact ⟨uy * ux⁻¹, by
    rw [hyeq, hxeq, hk, Units.val_mul, mul_assoc (uy : R), Units.inv_mul_cancel_left]⟩
private lemma exists_low_pow_decomp (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (α : MO K L p n) :
    (∃ z : IC K L, (α : L) = ι K L (p ^ n) * (z : L)) ∨
      ∃ (d : ℕ) (w : (IC K L)ˣ), d < n ∧ (α : L) = (w : L) * ι K L (p ^ d) := by
  obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp α.2
  rcases eq_or_ne a 0 with rfl | ha0; · exact Or.inl ⟨⟨y, hy⟩, by simpa using hxy⟩
  obtain ⟨d, v, ha_eq⟩ := eq_unit_mul_pow_irreducible ha0 hp; by_cases hdn : n ≤ d
  · refine Or.inl ⟨algebraMap 𝒪[K] _ (v * p ^ (d - n)) + ⟨y, hy⟩, ?_⟩
    rw [hxy, ha_eq, show (p ^ d : 𝒪[K]) = p ^ n * p ^ (d - n) from by
      rw [← pow_add, Nat.add_sub_of_le hdn]]
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_algMap_subalg,
      map_mul, map_pow]; ring
  · have hd : d < n := Nat.lt_of_not_ge hdn
    let w₀ : MO K L p (n - d) := ⟨ι K L v + ι K L p ^ (n - d) * y,
      mem_mainOrder_iff.mpr ⟨v, y, hy, rfl⟩⟩
    obtain ⟨w, hw⟩ := (isUnit_mainOrder_iff hdim hp (x := w₀) (by omega) hy rfl).mpr v.isUnit
    refine Or.inr ⟨d, unitIncl p (n - d) w, hd, ?_⟩
    change (α : L) = ((w : MO K L p (n - d)) : L) * ι K L (p ^ d)
    rw [hw]; simp only [w₀, hxy, ha_eq, ← map_pow (ι K L) p n, show (p ^ n : 𝒪[K]) =
      p ^ d * p ^ (n - d) from by rw [← pow_add, Nat.add_sub_of_le hd.le], map_mul, map_pow]; ring
end UnitIndices

section NonsplitClassification
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
/-- The set `X_ω` of principal rank-2 ideals of `𝒪_n` of type `ω` in the nonsplit case. -/
def nonsplitTypeFiber (p : 𝒪[K]) (n ω : ℕ) :
    Set {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} := {I | nonsplitIdealType I.1 I.2 = ω}
@[simp] theorem mem_nonsplitTypeFiber (p : 𝒪[K]) (n ω : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    I ∈ nonsplitTypeFiber (K := K) (L := L) p n ω ↔ nonsplitIdealType I.1 I.2 = ω := Iff.rfl
private lemma nonsplitTypeFiber_iff_exists_unit_mul {p : 𝒪[K]} {n ω : ℕ}
    (x₀ : IC K L) (hx₀ : x₀ ≠ 0) (ht : nonsplitElemType x₀ hx₀ = ω)
    (I : {I : R2 K L p n // I.ideal.IsPrincipal}) :
    I ∈ nonsplitTypeFiber (K := K) (L := L) p n ω ↔ ∃ (α : MO K L p n) (u : (IC K L)ˣ),
      I.1.ideal = Ideal.span {α} ∧ (α : L) = ((u : IC K L) : L) * (x₀ : L) := by
  refine ⟨fun hI ↦ ?_, fun ⟨α, u, hα, hu⟩ ↦ ?_⟩
  · obtain ⟨α, hα⟩ := I.2.principal; let eL := (iRing K L).symm
    obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I.1 I.2 hα
    have hval : addVal 𝒪[L] (eL x₀) = addVal 𝒪[L] (eL (icCoe α)) := by
      rw [← nonsplitElemType_coe_eq_addVal x₀ hx₀, ← nonsplitElemType_coe_eq_addVal _ hα0, ht,
        ← htype, hI]
    obtain ⟨uL, huL⟩ := exists_unit_mul_of_addVal_eq (coe_symm_integerRingEquiv_ne_zero hx₀)
      (coe_symm_integerRingEquiv_ne_zero hα0) hval
    refine ⟨α, Units.map eL.symm.toRingHom.toMonoidHom uL, hα, ?_⟩
    simpa [eL] using congrArg (fun t : 𝒪[L] ↦ ((eL.symm t : IC K L) : L)) huL
  · obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I.1 I.2 hα
    rw [mem_nonsplitTypeFiber, htype, nonsplitElemType_congr (Subtype.ext hu : icCoe α =
        (u : IC K L) * x₀) hα0 (mul_ne_zero u.isUnit.ne_zero hx₀),
      nonsplitElemType_unit_mul u hx₀ _, ht]
/-- **Repaired Theorem 5 (`thm:Type situation`, nonsplit high types)**:
every high type `ω ≥ n * e` occurs with `|X_ω| = [𝒪_0^* : 𝒪_n^*]`. -/
theorem nonsplitTypeFiber_high (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n ω : ℕ} (hω : (QuadType.nonsplit ω).IsHigh (TauCeti.ramificationIndex K L) n) :
    (nonsplitTypeFiber (K := K) (L := L) p n ω).Nonempty ∧
      Nat.card (nonsplitTypeFiber (K := K) (L := L) p n ω) = (MonoidHom.range (Units.map
        (Subalgebra.inclusion (mainOrder_le_integralClosure
          (K := K) (L := L) p n)).toRingHom.toMonoidHom)).index := by
  obtain ⟨π, hπ⟩ := exists_irreducible 𝒪[L]; let x₀ : IC K L := iRing K L (π ^ ω)
  have hx₀ : x₀ ≠ 0 := fun h ↦ pow_ne_zero ω hπ.ne_zero ((iRing K L).map_eq_zero_iff.mp h)
  have htype : nonsplitElemType x₀ hx₀ = ω := Nat.cast_injective (R := ℕ∞) (by
    rw [nonsplitElemType_coe_eq_addVal, AlgEquiv.symm_apply_apply]
    exact addVal_def (π ^ ω) 1 hπ ω (by simp))
  have hall (u : (IC K L)ˣ) : ((u : IC K L) : L) * (x₀ : L) ∈ MO K L p n := by
    have hpL : 𝓂[L] ^ (n * ramificationIndex K L) =
        Ideal.span {algebraMap 𝒪[K] 𝒪[L] (p ^ n)} := by
      rw [mul_comm, pow_mul, ← TauCeti.map_maximalIdeal_eq_maximalIdeal_pow, ← Ideal.map_pow,
        hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hpL ▸ Ideal.pow_le_pow_right hω
      (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]; exact Ideal.subset_span rfl))
    refine mem_mainOrder_iff.mpr ⟨0, ((u * iRing K L z : IC K L) : L), (u * iRing K L z).2, ?_⟩
    have hz' : (x₀ : L) = ι K L (p ^ n) * (iRing K L z : L) := by
      simpa [x₀, mul_comm, map_pow] using congrArg (fun t : 𝒪[L] ↦ (iRing K L t : L)) hz
    rw [map_zero, zero_add, hz', Subalgebra.coe_mul, map_pow]; ring
  simpa only [Subgroup.relIndex_top_right] using fiber_card_eq_relIndex hdim hp n x₀
    (Ne.isUnit (fun h ↦ hx₀ (Subtype.ext h))) _ (nonsplitTypeFiber_iff_exists_unit_mul x₀ hx₀
      htype) ⊤ le_top fun u ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall u⟩
private lemma nonsplitElemType_algMap_pow {p : 𝒪[K]} (hp : Irreducible p) (d : ℕ) :
    let x₀ : IC K L := icAlg K L (p ^ d)
    ∃ hx₀ : x₀ ≠ 0, nonsplitElemType x₀ hx₀ = d * ramificationIndex K L := by
  intro x₀; have hx₀ := algMap_subalg_ne_zero (IC K L) (pow_ne_zero d hp.ne_zero)
  exact ⟨hx₀, by rw [nonsplitElemType_algebraMap (pow_ne_zero d hp.ne_zero) hx₀,
    untop_addVal_pow hp d, mul_comm]⟩
/-- **Repaired Theorem 5 (`thm:Type situation`, nonsplit low count)**:
for `d < n` and `ω = d * e`, `|X_ω| = [𝒪_{n-d}^* : 𝒪_n^*]`. -/
theorem nonsplitTypeFiber_low_of_eq_mul (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n d : ℕ} (hd : d < n) :
    let e := TauCeti.ramificationIndex K L
    (nonsplitTypeFiber (K := K) (L := L) p n (d * e)).Nonempty ∧
      Nat.card (nonsplitTypeFiber (K := K) (L := L) p n (d * e)) =
        (MonoidHom.range (Units.map (Subalgebra.inclusion
          (mainOrder_le_integralClosure (K := K) (L := L) p n)).toRingHom.toMonoidHom)).relIndex
          (MonoidHom.range (Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure
            (K := K) (L := L) p (n - d))).toRingHom.toMonoidHom)) := by
  intro e; obtain ⟨hx₀, htype⟩ := nonsplitElemType_algMap_pow (L := L) hp d
  exact fiber_card_eq_relIndex hdim hp n _ (isUnit_algMap_ne_zero (pow_ne_zero d hp.ne_zero))
    _ (nonsplitTypeFiber_iff_exists_unit_mul _ hx₀ htype) _
    (antitone_range_unitIncl p (Nat.sub_le n d)) (mul_algMap_pow_mem_mainOrder_iff hdim hp hd.le)
/-- **Repaired Theorem 5 (`thm:Type situation`, nonsplit low realizability)**:
a low type `ω < n * e` occurs iff `∃ d < n, ω = d * e`. -/
theorem nonsplitTypeFiber_low_nonempty_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n ω : ℕ}
    (hω : (QuadType.nonsplit ω).IsLow (TauCeti.ramificationIndex K L) n) :
    (nonsplitTypeFiber (K := K) (L := L) p n ω).Nonempty ↔
      ∃ d : ℕ, d < n ∧ ω = d * TauCeti.ramificationIndex K L := by
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨d, hd, hωeq⟩ ↦
    hωeq ▸ (nonsplitTypeFiber_low_of_eq_mul hdim hp hd).1⟩
  obtain ⟨α, hα⟩ := I.2.principal
  obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I.1 I.2 hα
  rcases exists_low_pow_decomp hdim hp α with ⟨z, hz⟩ | ⟨d, w, hd, hdw⟩
  · have hpnz := algMap_subalg_ne_zero (IC K L) (pow_ne_zero n hp.ne_zero)
    have hz0 : z ≠ 0 := fun h ↦ hα0 (Subtype.ext (by simp [hz, h]))
    obtain ⟨_, hpn_t⟩ := nonsplitElemType_algMap_pow (L := L) hp n
    have hmul := (nonsplitElemType_congr (Subtype.ext hz : icCoe α = icAlg K L (p ^ n) * z)
      hα0 (mul_ne_zero hpnz hz0)).trans (nonsplitElemType_mul hpnz hz0 (mul_ne_zero hpnz hz0))
    rw [← htype, hI, hpn_t] at hmul; exact absurd (hmul ▸ Nat.le_add_right _ _) (not_le_of_gt hω)
  · have hpdz := algMap_subalg_ne_zero (IC K L) (pow_ne_zero d hp.ne_zero)
    obtain ⟨_, hpd_t⟩ := nonsplitElemType_algMap_pow (L := L) hp d
    have hval := (nonsplitElemType_congr (Subtype.ext hdw : icCoe α =
        (w : IC K L) * icAlg K L (p ^ d)) hα0 (mul_ne_zero w.isUnit.ne_zero hpdz)).trans
      ((nonsplitElemType_unit_mul w hpdz _).trans hpd_t)
    exact ⟨d, hd, hI.symm.trans (htype.trans hval)⟩
/-- **Repaired Theorem 5 (`thm:Type situation`, nonsplit empty low fibers)**:
when `ω < n * e` and `¬ e ∣ ω`, `X_ω = ∅`. -/
theorem nonsplitTypeFiber_low_eq_empty (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n ω : ℕ}
    (hω : (QuadType.nonsplit ω).IsLow (TauCeti.ramificationIndex K L) n)
    (hndvd : ¬ TauCeti.ramificationIndex K L ∣ ω) :
    nonsplitTypeFiber (K := K) (L := L) p n ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun I hI ↦
  let ⟨d, _, hdvd⟩ := (nonsplitTypeFiber_low_nonempty_iff hdim hp hω).mp ⟨I, hI⟩
  hndvd ⟨d, hdvd.trans (mul_comm _ _)⟩
end NonsplitClassification

section SplitClassification
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]
/-- The set `X_ω` of principal rank-2 ideals of `𝒪_n` of type `ω` in the split case. -/
def splitTypeFiber (e : L ≃ₐ[K] K × K) (p : 𝒪[K]) (n : ℕ) (ω : ℕ × ℕ) :
    Set {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} := {I | splitIdealType e I.1 I.2 = ω}
@[simp] theorem mem_splitTypeFiber (e : L ≃ₐ[K] K × K) (p : 𝒪[K]) (n : ℕ) (ω : ℕ × ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    I ∈ splitTypeFiber e p n ω ↔ splitIdealType e I.1 I.2 = ω := Iff.rfl
private lemma splitTypeFiber_iff_exists_unit_mul (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} {n : ℕ}
    {ω : ℕ × ℕ} (x₀ : IC K L) (hx₀ : IsUnit (x₀ : L)) (ht : splitElemType e x₀ hx₀ = ω)
    (I : {I : R2 K L p n // I.ideal.IsPrincipal}) :
    I ∈ splitTypeFiber e p n ω ↔ ∃ (α : MO K L p n) (u : (IC K L)ˣ),
      I.1.ideal = Ideal.span {α} ∧ (α : L) = ((u : IC K L) : L) * (x₀ : L) := by
  refine ⟨fun hI ↦ ?_, fun ⟨α, u, hα, hu⟩ ↦ ?_⟩
  · obtain ⟨α, hα⟩ := I.2.principal; let α₀ := icCoe α; let φ := spEquiv e
    obtain ⟨hαu, htype⟩ := splitIdealType_eq_splitElemType e I.1 I.2 hα
    have hv1 : addVal 𝒪[K] (φ x₀).1 = addVal 𝒪[K] (φ α₀).1 := by
      dsimp only [φ, spEquiv, AlgEquiv.trans_apply]
      rw [← splitElemType_fst_coe e x₀ hx₀, ← splitElemType_fst_coe e α₀ hαu, ht, ← htype, hI]
    have hv2 : addVal 𝒪[K] (φ x₀).2 = addVal 𝒪[K] (φ α₀).2 := by
      dsimp only [φ, spEquiv, AlgEquiv.trans_apply]
      rw [← splitElemType_snd_coe e x₀ hx₀, ← splitElemType_snd_coe e α₀ hαu, ht, ← htype, hI]
    obtain ⟨u₁, hu₁⟩ := exists_unit_mul_of_addVal_eq (splitElem_ne_zero e hx₀).1
      (splitElem_ne_zero e hαu).1 hv1
    obtain ⟨u₂, hu₂⟩ := exists_unit_mul_of_addVal_eq (splitElem_ne_zero e hx₀).2
      (splitElem_ne_zero e hαu).2 hv2
    let uP : (𝒪[K] × 𝒪[K])ˣ := MulEquiv.prodUnits.symm (u₁, u₂)
    refine ⟨α, Units.map φ.symm.toRingHom.toMonoidHom uP, hα, ?_⟩
    simpa [φ, uP, α₀] using congrArg (fun z : 𝒪[K] × 𝒪[K] ↦ ((φ.symm z : IC K L) : L))
      (Prod.ext hu₁ hu₂ : φ α₀ = (uP : 𝒪[K] × 𝒪[K]) * φ x₀)
  · obtain ⟨hαu, htype⟩ := splitIdealType_eq_splitElemType e I.1 I.2 hα
    have hu₀ : IsUnit (((u : IC K L) * x₀ : IC K L) : L) := (coe_unit_isUnit u).mul hx₀
    rw [mem_splitTypeFiber, htype, splitElemType_congr e (Subtype.ext hu) hαu hu₀,
      splitElemType_unit_mul e u hx₀ _, ht]
/-- **Repaired Theorem 5 (`thm:Type situation`, split high types)**:
every high type `(ω₁, ω₂)` with `n ≤ ω₁` and `n ≤ ω₂` occurs with `|X_ω| = [𝒪_0^* : 𝒪_n^*]`. -/
theorem splitTypeFiber_high (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} {ω : ℕ × ℕ} (hω : (QuadType.split ω.1 ω.2).IsHigh 1 n) :
    (splitTypeFiber e p n ω).Nonempty ∧
      Nat.card (splitTypeFiber e p n ω) = (MonoidHom.range (Units.map
        (Subalgebra.inclusion (mainOrder_le_integralClosure
          (K := K) (L := L) p n)).toRingHom.toMonoidHom)).index := by
  obtain ⟨_, _, hdim⟩ := split_isReduced_and_finite e
  let φ := spEquiv e; let x₀ : IC K L := φ.symm (p ^ ω.1, p ^ ω.2)
  have hφx : integralClosureProdEquiv K ((e.restrictScalars 𝒪[K]).mapIntegralClosure x₀) =
      (p ^ ω.1, p ^ ω.2) := φ.apply_symm_apply _
  have hx₀ : IsUnit (x₀ : L) := by
    have hc :=
      coe_integralClosureProdEquiv_apply ((e.restrictScalars 𝒪[K]).mapIntegralClosure x₀)
    rw [hφx, AlgEquiv.coe_mapIntegralClosure] at hc
    have hpK (k : ℕ) : IsUnit ((p ^ k : 𝒪[K]) : K) :=
      Ne.isUnit (coe_ne_zero (pow_ne_zero k hp.ne_zero))
    have hu : IsUnit (e (x₀ : L)) := Prod.isUnit_iff.mpr ⟨hc.1 ▸ hpK _, hc.2 ▸ hpK _⟩
    simpa using hu.map e.symm.toRingHom
  have htype : splitElemType e x₀ hx₀ = ω := by
    ext <;> apply Nat.cast_injective (R := ℕ∞)
    · rw [splitElemType_fst_coe, hφx]; exact addVal_def (p ^ ω.1) 1 hp ω.1 (by simp)
    · rw [splitElemType_snd_coe, hφx]; exact addVal_def (p ^ ω.2) 1 hp ω.2 (by simp)
  obtain ⟨hn1, hn2⟩ := (QuadType.isHigh_split_iff 1 n ω.1 ω.2).mp hω
  have hall (u : (IC K L)ˣ) : ((u : IC K L) : L) * (x₀ : L) ∈ MO K L p n := by
    let z : IC K L := φ.symm (p ^ (ω.1 - n), p ^ (ω.2 - n))
    have hz0 : x₀ = icAlg K L (p ^ n) * z := φ.injective (by
      simp only [φ, x₀, z, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      ext <;> simp [← pow_add, Nat.add_sub_of_le hn1, Nat.add_sub_of_le hn2])
    exact mem_mainOrder_iff.mpr ⟨0, ((u * z : IC K L) : L), (u * z).2, by
      rw [map_zero, zero_add, congrArg Subtype.val hz0, Subalgebra.coe_mul, coe_algMap_subalg,
        Subalgebra.coe_mul, map_pow]; ring⟩
  simpa only [Subgroup.relIndex_top_right] using fiber_card_eq_relIndex hdim hp n x₀ hx₀ _
    (splitTypeFiber_iff_exists_unit_mul e x₀ hx₀ htype) ⊤ le_top fun u ↦ ⟨fun _ ↦ trivial,
      fun _ ↦ hall u⟩
private lemma splitElemType_algMap_pow (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (d : ℕ) : let x₀ : IC K L := icAlg K L (p ^ d)
    ∃ hx₀ : IsUnit (x₀ : L), splitElemType e x₀ hx₀ = (d, d) := by
  intro x₀; have hx₀ : IsUnit (x₀ : L) := isUnit_algMap_ne_zero (pow_ne_zero d hp.ne_zero)
  exact ⟨hx₀, by rw [splitElemType_algebraMap e (pow_ne_zero d hp.ne_zero) hx₀,
    untop_addVal_pow hp d]⟩
/-- **Repaired Theorem 5 (`thm:Type situation`, split low count)**:
for `d < n`, `|X_{(d, d)}| = [𝒪_{n-d}^* : 𝒪_n^*]`. -/
theorem splitTypeFiber_low_of_eq (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n d : ℕ} (hd : d < n) :
    (splitTypeFiber e p n (d, d)).Nonempty ∧
      Nat.card (splitTypeFiber e p n (d, d)) =
        (MonoidHom.range (Units.map (Subalgebra.inclusion
          (mainOrder_le_integralClosure (K := K) (L := L) p n)).toRingHom.toMonoidHom)).relIndex
          (MonoidHom.range (Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure
            (K := K) (L := L) p (n - d))).toRingHom.toMonoidHom)) := by
  obtain ⟨_, _, hdim⟩ := split_isReduced_and_finite e
  obtain ⟨hx₀, htype⟩ := splitElemType_algMap_pow e hp d
  exact fiber_card_eq_relIndex hdim hp n _ hx₀ _
    (splitTypeFiber_iff_exists_unit_mul e _ hx₀ htype) _
    (antitone_range_unitIncl p (Nat.sub_le n d)) (mul_algMap_pow_mem_mainOrder_iff hdim hp hd.le)
/-- **Repaired Theorem 5 (`thm:Type situation`, split low realizability)**:
a low type `(ω₁, ω₂)` (`ω₁ < n ∨ ω₂ < n`) occurs iff `ω₁ = ω₂`. -/
theorem splitTypeFiber_low_nonempty_iff (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} {ω : ℕ × ℕ} (hω : (QuadType.split ω.1 ω.2).IsLow 1 n) :
    (splitTypeFiber e p n ω).Nonempty ↔ ω.1 = ω.2 := by
  obtain ⟨_, _, hdim⟩ := split_isReduced_and_finite e; refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨α, hα⟩ := I.2.principal
    obtain ⟨hαu, htype⟩ := splitIdealType_eq_splitElemType e I.1 I.2 hα
    rcases exists_low_pow_decomp hdim hp α with ⟨z, hz⟩ | ⟨d, w, _, hdw⟩
    · have hpnz : IsUnit ((icAlg K L (p ^ n) : IC K L) : L) :=
        isUnit_algMap_ne_zero (pow_ne_zero n hp.ne_zero)
      have hzL : IsUnit (z : L) := isUnit_of_mul_isUnit_right (hz ▸ hαu)
      obtain ⟨_, hpn_sp⟩ := splitElemType_algMap_pow e hp n
      have hsp := (splitElemType_congr e (Subtype.ext hz : icCoe α = icAlg K L (p ^ n) * z)
        hαu (hpnz.mul hzL)).trans (splitElemType_mul e hpnz hzL (hpnz.mul hzL))
      rw [← htype, hI, hpn_sp] at hsp; rw [QuadType.isLow_split_iff] at hω
      have := Prod.ext_iff.mp hsp; omega
    · obtain ⟨hpdz, hpd_sp⟩ := splitElemType_algMap_pow e hp d
      have hval := (splitElemType_congr e (Subtype.ext hdw : icCoe α = (w : IC K L) *
        icAlg K L (p ^ d)) hαu ((coe_unit_isUnit w).mul hpdz)).trans
        ((splitElemType_unit_mul e w hpdz _).trans hpd_sp)
      rw [← htype, hI] at hval; rw [hval]
  · have hd : ω.1 < n := by rw [QuadType.isLow_split_iff] at hω; omega
    exact (Prod.ext rfl heq : (ω.1, ω.1) = ω) ▸ (splitTypeFiber_low_of_eq e hp hd).1
/-- **Repaired Theorem 5 (`thm:Type situation`, split empty low fibers)**:
when `ω₁ < n ∨ ω₂ < n` and `ω₁ ≠ ω₂`, `X_ω = ∅`. -/
theorem splitTypeFiber_low_eq_empty (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} {ω : ℕ × ℕ} (hω : (QuadType.split ω.1 ω.2).IsLow 1 n) (hne : ω.1 ≠ ω.2) :
    splitTypeFiber e p n ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun I hI ↦
  hne ((splitTypeFiber_low_nonempty_iff e hp hω).mp ⟨I, hI⟩)
end SplitClassification

/-- **Discrepancy 3 counterexample (`thm:Type situation`)**: over `K = ℚ_[3]` and
`L = TauCeti.TriadicSqrtThree` (`e = 2`): (1) at `n = 1` and low type `ω = 0 < 1 * 2`,
`I = ⊤` lies in `nonsplitTypeFiber (3 : 𝒪[ℚ_[3]]) 1 0` even though `1 ≠ d * 2` for every `d`;
(2) at `n = 2` (`2 = 1 * 2`) and low type `ω = 1 < 2 * 2`, `nonsplitTypeFiber (3 : 𝒪[ℚ_[3]]) 2 1`
is empty. Thus the source low-type criterion `n = d e` must be repaired to `ω = d e`. -/
theorem thm_type_situation_source_discrepancy :
    let e := TauCeti.ramificationIndex ℚ_[3] TauCeti.TriadicSqrtThree
    (QuadType.nonsplit 0).IsLow e 1 ∧ (nonsplitTypeFiber (K := ℚ_[3])
        (L := TauCeti.TriadicSqrtThree) (3 : 𝒪[ℚ_[3]]) 1 0).Nonempty ∧
      (∀ d : ℕ, 1 ≠ d * e) ∧ (QuadType.nonsplit 1).IsLow e 2 ∧ 2 = 1 * e ∧
      nonsplitTypeFiber (K := ℚ_[3]) (L := TauCeti.TriadicSqrtThree) (3 : 𝒪[ℚ_[3]]) 2 1 = ∅ := by
  have he2 := TauCeti.TriadicSqrtThree.ramificationIndex_eq_two
  have hp : Irreducible (3 : 𝒪[ℚ_[3]]) := @TauCeti.Padic.irreducible_natCast_self 3 ⟨by decide⟩
  let I₀ : R2 ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) 1 :=
    ⟨⊤, @Finite.of_subsingleton _ (Submodule.Quotient.subsingleton_iff.mpr rfl)⟩
  have hpr : I₀.ideal.IsPrincipal := ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
  refine ⟨by rw [QuadType.isLow_nonsplit_iff, he2]; omega,
    ⟨⟨I₀, hpr⟩, (nonsplitIdealType_eq_nonsplitElemType I₀ hpr
      Ideal.span_singleton_one.symm).choose_spec.trans nonsplitElemType_one⟩,
    fun d ↦ by rw [he2]; omega, by rw [QuadType.isLow_nonsplit_iff, he2]; omega, by rw [he2],
    nonsplitTypeFiber_low_eq_empty TauCeti.TriadicSqrtThree.finrank_eq_two hp
      (by rw [QuadType.isLow_nonsplit_iff, he2]; omega) (by rw [he2]; omega)⟩

end TypeClassification

/-! ### 4. Principal zeta type grouping and analytic zeta functions (`orderZeta`, Theorem 4) -/

section AnalyticZeta

section TypeGrouping
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
/-- Principal zeta series coefficient grouping by type in the nonsplit case
(divisibility form). -/
theorem coeff_principalOrderZetaSeries_nonsplit_ite [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n k : ℕ) : PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      if TauCeti.inertiaDegree K L ∣ k then
        (Nat.card (nonsplitTypeFiber (K := K) (L := L) p n (k / TauCeti.inertiaDegree K L)) : ℚ)
      else 0 := by
  rw [coeff_principalOrderZetaSeries]; have hq := one_lt_natCard_residueField K
  have hfpos : 0 < inertiaDegree K L := TauCeti.inertiaDegree_pos (K := K) (L := L)
  split_ifs with hdvd
  · rcases hdvd with ⟨ω, rfl⟩; rw [Nat.mul_div_cancel_left _ hfpos]; congr 1
    exact Nat.card_congr ({
      toFun := fun ⟨I, hpr, hI⟩ ↦ ⟨⟨I, hpr⟩, by
        rw [mem_nonsplitTypeFiber]; rw [nonsplit_idealIndex_eq hdim hp I hpr] at hI
        exact mul_left_cancel₀ hfpos.ne' (Nat.pow_right_injective hq hI)⟩
      invFun := fun ⟨⟨I, hpr⟩, hI⟩ ↦ ⟨I, ⟨hpr, by
        rw [nonsplit_idealIndex_eq hdim hp I hpr, (mem_nonsplitTypeFiber _ _ _ _).mp hI]⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } :
      {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ (inertiaDegree K L * ω)} ≃
        nonsplitTypeFiber p n ω)
  · have : IsEmpty {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k} :=
      ⟨fun ⟨I, hpr, hI⟩ ↦ hdvd ⟨nonsplitIdealType I hpr, (Nat.pow_right_injective hq
        ((nonsplit_idealIndex_eq hdim hp I hpr).symm.trans hI)).symm⟩⟩
    simp
/-- **Principal zeta series coefficient grouping by type (nonsplit case)**:
`coeff k (ζ_{𝒪_n}^P(X)) = ∑_{c(ω) = k} |X_ω|`. -/
theorem coeff_principalOrderZetaSeries_nonsplit [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) (n k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      ∑ ω ∈ (Finset.range (k + 1)).filter (fun ω ↦ TauCeti.inertiaDegree K L * ω = k),
        (Nat.card (nonsplitTypeFiber (K := K) (L := L) p n ω) : ℚ) := by
  rw [coeff_principalOrderZetaSeries_nonsplit_ite hdim hp]
  have hfpos : 0 < inertiaDegree K L := TauCeti.inertiaDegree_pos (K := K) (L := L)
  split_ifs with hdvd
  · rcases hdvd with ⟨ω₀, hω₀⟩
    have hfilt : (Finset.range (k + 1)).filter (fun ω ↦ inertiaDegree K L * ω = k) = {ω₀} := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ mul_left_cancel₀ hfpos.ne' (h.trans hω₀),
        fun h ↦ h ▸ ⟨Nat.lt_succ_of_le (hω₀ ▸ Nat.le_mul_of_pos_left ω₀ hfpos), hω₀.symm⟩⟩
    rw [hω₀, Nat.mul_div_cancel_left _ hfpos, ← hω₀, hfilt, Finset.sum_singleton]
  · rw [Finset.filter_eq_empty_iff.mpr fun ω _ h ↦ hdvd ⟨ω, h.symm⟩, Finset.sum_empty]
/-- **Principal zeta series coefficient grouping by type (split case)**:
`coeff k (ζ_{𝒪_n}^P(X)) = ∑_{c(ω) = k} |X_ω|`. -/
theorem coeff_principalOrderZetaSeries_split [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      ∑ ω ∈ Finset.antidiagonal k, (Nat.card (splitTypeFiber e p n ω) : ℚ) := by
  obtain ⟨_, _, hdim⟩ := split_isReduced_and_finite e; rw [coeff_principalOrderZetaSeries]
  have hq := one_lt_natCard_residueField K; have _ := finite_setOf_idealIndex_eq hdim hp n k
  have _ (ω : Finset.antidiagonal k) : Finite (splitTypeFiber e p n ω.1) :=
    Finite.of_injective (fun I ↦ (⟨I.1.1, by
      change idealIndex I.1.1 = (qK K) ^ k
      rw [split_idealIndex_eq e hp I.1.1 I.1.2, (I.2 : splitIdealType e I.1.1 I.1.2 = ω.1),
        Finset.mem_antidiagonal.mp ω.2]⟩ : {I : R2 K L p n | idealIndex I = (qK K) ^ k}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (fun x : {I : R2 K L p n | idealIndex I = (qK K) ^ k} ↦ x.1) h))
  have eSigma : {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k} ≃
      Sigma (fun ω : Finset.antidiagonal k ↦ splitTypeFiber e p n ω.1) :=
    { toFun := fun ⟨I, hpr, hI⟩ ↦ ⟨⟨splitIdealType e I hpr, Finset.mem_antidiagonal.mpr
          (Nat.pow_right_injective hq ((split_idealIndex_eq e hp I hpr).symm.trans hI))⟩,
        ⟨⟨I, hpr⟩, rfl⟩⟩
      invFun := fun ⟨ω, I, hI⟩ ↦ ⟨I.1, ⟨I.2, by rw [split_idealIndex_eq e hp I.1 I.2,
        (hI : splitIdealType e I.1 I.2 = ω.1), Finset.mem_antidiagonal.mp ω.2]⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, hI⟩⟩ ↦ by simp only at hI ⊢; subst hI; rfl }
  rw [Nat.card_congr eSigma, Nat.card_sigma]; push_cast
  exact Finset.sum_attach (Finset.antidiagonal k) fun ω ↦ (Nat.card (splitTypeFiber e p n ω) : ℚ)
end TypeGrouping

section ZetaFunctions
section ZetaDefs
/-- The complex ideal zeta series `ζ_{𝒪_n}(s) = ∑_I [𝒪_n : I]^{-s}` (`L885`). -/
def orderZeta (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) (s : ℂ) : ℂ :=
  ∑' I : RankTwoIdeal K L p n, (idealIndex I : ℂ) ^ (-s)
/-- The complex principal ideal zeta series `ζ_{𝒪_n}^P(s) = ∑_{I principal} [𝒪_n : I]^{-s}`
(`Def. 10`). -/
def principalOrderZeta (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) (s : ℂ) : ℂ :=
  ∑' I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}, (idealIndex I.1 : ℂ) ^ (-s)
variable {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
theorem orderZeta_def (p : 𝒪[K]) (n : ℕ) (s : ℂ) :
    orderZeta K L p n s = ∑' I : RankTwoIdeal K L p n, (idealIndex I : ℂ) ^ (-s) := by rfl
theorem principalOrderZeta_def (p : 𝒪[K]) (n : ℕ) (s : ℂ) : principalOrderZeta K L p n s =
    ∑' I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}, (idealIndex I.1 : ℂ) ^ (-s) := by
  rfl
end ZetaDefs

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
private lemma isPrincipal_of_ideal_mainOrder_zero (hdim : Module.finrank K L = 2) (p : 𝒪[K])
    (I : Ideal (MO K L p 0)) : I.IsPrincipal := by
  have : IsPrincipalIdealRing (IC K L) := by
    rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
    · let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      exact IsPrincipalIdealRing.of_surjective (iRing K L).toRingHom (iRing K L).surjective
    · have : IsPrincipalIdealRing (𝒪[K] × 𝒪[K]) :=
        isPrincipalIdealRing_prod_iff.mpr ⟨inferInstance, inferInstance⟩
      exact IsPrincipalIdealRing.of_surjective (spEquiv e).symm.toRingHom
        (spEquiv e).symm.surjective
  exact (IsPrincipalIdealRing.of_surjective (Subalgebra.equivOfEq (IC K L) (MO K L p 0)
    (mainOrder_zero p).symm).toRingHom
    (Subalgebra.equivOfEq _ _ (mainOrder_zero p).symm).surjective).principal I
private lemma coeff_principalOrderZetaSeries_le (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) : Nat.card {I : R2 K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k} ≤
      (k + 1) * (orderUnitRng K L p n).index := by
  rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
  · let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have hcoeff := coeff_principalOrderZetaSeries_nonsplit_ite hdim hp n k
    rw [coeff_principalOrderZetaSeries] at hcoeff; split_ifs at hcoeff with hdvd
    · rw [Nat.cast_injective (R := ℚ) hcoeff]; set ω := k / inertiaDegree K L
      refine (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans' ?_
      by_cases hH : (QuadType.nonsplit ω).IsHigh (ramificationIndex K L) n
      · exact (nonsplitTypeFiber_high hdim hp hH).2.le
      · have hL' : (QuadType.nonsplit ω).IsLow (ramificationIndex K L) n := lt_of_not_ge hH
        by_cases he : ramificationIndex K L ∣ ω
        · rcases he with ⟨d, hωd⟩
          have hd : d < n := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm _ n, ← hωd])
          rw [hωd, mul_comm, (nonsplitTypeFiber_low_of_eq_mul hdim hp hd).2,
            ← orderUnits_relIndex_mul_index (K := K) (L := L) p d n]
          exact Nat.le_mul_of_pos_right _ (orderUnits_index_pos hdim hp (n - d))
        · simp [nonsplitTypeFiber_low_eq_empty hdim hp hL' he]
    · rw [Nat.cast_injective (R := ℚ) hcoeff]; exact Nat.zero_le _
  · have hcard : Nat.card {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k} =
        ∑ ω ∈ Finset.antidiagonal k, Nat.card (splitTypeFiber e p n ω) := by
      exact_mod_cast (coeff_principalOrderZetaSeries p n k).symm.trans
        (coeff_principalOrderZetaSeries_split (L := L) e hp n k)
    rw [hcard]; refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans (by
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul])
    by_cases hH : (QuadType.split ω.1 ω.2).IsHigh 1 n
    · exact (splitTypeFiber_high e hp hH).2.le
    · have hL' : (QuadType.split ω.1 ω.2).IsLow 1 n := by simp at hH; simp; omega
      by_cases heq : ω.1 = ω.2
      · have hd : ω.1 < n := by rw [QuadType.isLow_split_iff] at hL'; omega
        rw [show ω = (ω.1, ω.1) from Prod.ext rfl heq.symm,
          (splitTypeFiber_low_of_eq e hp hd).2,
          ← orderUnits_relIndex_mul_index (K := K) (L := L) p ω.1 n]
        exact Nat.le_mul_of_pos_right _ (orderUnits_index_pos hdim hp (n - ω.1))
      · simp [splitTypeFiber_low_eq_empty e hp hL' heq]
private lemma exists_coeff_orderZetaSeries_le (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) : ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ,
      Nat.card {I : R2 K L p n | idealIndex I = (qK K) ^ k} ≤ (k + 1) * B
  | 0 => ⟨(orderUnitRng K L p 0).index, fun k ↦ by
      rw [show {I : R2 K L p 0 | idealIndex I = (qK K) ^ k} =
          {I : R2 K L p 0 | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k} from Set.ext fun I ↦
          ⟨fun h ↦ ⟨isPrincipal_of_ideal_mainOrder_zero hdim p I.ideal, h⟩, And.right⟩]
      exact coeff_principalOrderZetaSeries_le hdim hp 0 k⟩
  | n + 1 => by
    obtain ⟨B₀, hB₀⟩ := exists_coeff_orderZetaSeries_le hdim hp n
    refine ⟨(orderUnitRng K L p (n + 1)).index + B₀, fun k ↦ ?_⟩
    have hrec := congrArg (PowerSeries.coeff k) (orderZetaSeries_succ hdim hp n)
    rw [map_add, coeff_orderZetaSeries, coeff_principalOrderZetaSeries,
      ← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul'] at hrec
    rcases k with _ | k
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), add_zero] at hrec
      rw [Nat.cast_injective (R := ℚ) hrec]; exact (coeff_principalOrderZetaSeries_le hdim hp
        (n + 1) 0).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        coeff_orderZetaSeries] at hrec
      have h1 := coeff_principalOrderZetaSeries_le hdim hp (n + 1) (k + 1); have h2 := hB₀ k
      rw [Nat.cast_injective (R := ℚ) (by simpa using hrec : (Nat.card {I : R2 K L p (n + 1) |
        idealIndex I = (qK K) ^ (k + 1)} : ℚ) = ((Nat.card {I : R2 K L p (n + 1) |
        I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ (k + 1)} +
        Nat.card {I : R2 K L p n | idealIndex I = (qK K) ^ k} : ℕ) : ℚ))]; nlinarith
private def rankTwoSigmaEquiv (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (P : R2 K L p n → Prop) :
    (Σ k : ℕ, {I : R2 K L p n | P I ∧ idealIndex I = (qK K) ^ k}) ≃ {I : R2 K L p n // P I} :=
  Equiv.ofBijective (fun x ↦ ⟨x.2.1, x.2.2.1⟩)
    ⟨fun ⟨_, I₁, h₁⟩ ⟨_, I₂, h₂⟩ hI ↦ by
      have hII : I₁ = I₂ := congrArg Subtype.val hI
      have hk := Nat.pow_right_injective (one_lt_natCard_residueField K)
        ((h₁.2 : _ = _).symm.trans (hII ▸ h₂.2)); subst hk; subst hII; rfl,
    fun ⟨I, hP⟩ ↦ let ⟨k, hk⟩ := exists_idealIndex_eq_pow hdim hp I; ⟨⟨k, I, hP, hk⟩, rfl⟩⟩
/-- Absolute convergence of `ζ_{𝒪_n}(s)` for `0 < s.re`. -/
theorem summable_orderZeta (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun I : RankTwoIdeal K L p n ↦ (idealIndex I : ℂ) ^ (-s) := by
  let q := qK K; have hq : 1 < q := one_lt_natCard_residueField K
  let f : (Σ k : ℕ, {I : R2 K L p n | idealIndex I = q ^ k}) → R2 K L p n := fun x ↦ x.2.1
  have hbij : Function.Bijective f := ⟨fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ hI ↦ by
      subst hI; have hk := Nat.pow_right_injective hq ((h₁ : _ = _).symm.trans h₂); subst hk; rfl,
    fun I ↦ let ⟨k, hk⟩ := exists_idealIndex_eq_pow hdim hp I; ⟨⟨k, I, hk⟩, rfl⟩⟩
  let e := Equiv.ofBijective f hbij; rw [← e.summable_iff]; apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun k ↦ have _ := finite_setOf_idealIndex_eq hdim hp n k; Summable.of_finite, ?_⟩
  let r : ℝ := (q : ℝ) ^ (-s.re); have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hnr : ‖r‖ < 1 := (Real.norm_of_nonneg hr0).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by linarith))
  have hnorm_eq (k : ℕ) (I : {I : R2 K L p n | idealIndex I = q ^ k}) :
      ‖(idealIndex I.1 : ℂ) ^ (-s)‖ = r ^ k := by
    rw [show idealIndex I.1 = q ^ k from I.2, Complex.norm_natCast_cpow_of_pos
      (pow_pos (by omega) k), Complex.neg_re, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) k,
      ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (by positivity)]
  obtain ⟨B, hB⟩ := exists_coeff_orderZetaSeries_le hdim hp n
  refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one 1 hnr).add
      (summable_geometric_of_norm_lt_one hnr)).mul_left (B : ℝ))
  simp_rw [Function.comp_apply, e, Equiv.ofBijective_apply, f, hnorm_eq k, tsum_const,
    nsmul_eq_mul]
  have hkB : (Nat.card {I : R2 K L p n | idealIndex I = q ^ k} : ℝ) ≤
      (B : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast (hB k).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right hkB (pow_nonneg hr0 k)).trans_eq (by ring)
/-- Absolute convergence of `ζ_{𝒪_n}^P(s)` for `0 < s.re`. -/
theorem summable_principalOrderZeta (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} ↦
      (idealIndex I.1 : ℂ) ^ (-s) := (summable_orderZeta hdim hp n hs).subtype _
/-- **Theorem 4 (`thm: recurrencestatement`, analytic form)**:
for `0 < s.re`, `ζ_{𝒪_{n+1}}(s) = ζ_{𝒪_{n+1}}^P(s) + q^{-s} ζ_{𝒪_n}(s)`. -/
theorem orderZeta_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) : orderZeta K L p (n + 1) s =
      principalOrderZeta K L p (n + 1) s + (Nat.card 𝓀[K] : ℂ) ^ (-s) * orderZeta K L p n s := by
  have hsplit := (summable_orderZeta hdim hp (n + 1) hs).tsum_subtype_add_tsum_subtype_compl
    {I | I.ideal.IsPrincipal}
  change principalOrderZeta K L p (n + 1) s + ∑' I : {I : R2 K L p (n + 1) //
    ¬ I.ideal.IsPrincipal}, (idealIndex I.1 : ℂ) ^ (-s) = orderZeta K L p (n + 1) s at hsplit
  let eNP : R2 K L p n ≃ {I : R2 K L p (n + 1) // ¬ I.ideal.IsPrincipal} := Equiv.ofBijective
    (fun J ↦ ⟨travelingMap hdim hp.ne_zero n J, not_isPrincipal_of_mem_range_travelingMap hdim hp
      n J⟩) ⟨fun _ _ h ↦ travelingMap_injective hdim hp.ne_zero n (congrArg Subtype.val h),
    fun ⟨I, hnp⟩ ↦ let ⟨J, hJ⟩ := (mem_range_travelingMap_iff_not_isPrincipal hdim hp n I).mpr hnp
      ⟨J, Subtype.ext hJ⟩⟩
  rw [← hsplit, ← eNP.tsum_eq fun I : {I : R2 K L p (n + 1) // ¬ I.ideal.IsPrincipal} ↦
    (idealIndex I.1 : ℂ) ^ (-s)]
  change _ + ∑' J : R2 K L p n, (idealIndex (travelingMap hdim hp.ne_zero n J) : ℂ) ^ (-s) = _
  simp_rw [travelingMap_idealIndex hdim hp n, Nat.cast_mul,
    show ∀ a b : ℕ, ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) from
      fun a b ↦ Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-s)]
  rw [(summable_orderZeta hdim hp n hs).tsum_mul_left ((qK K : ℂ) ^ (-s)), ← orderZeta_def]
/-- Expansion of `principalOrderZeta K L p n s` as a `tsum` in `q^{-s}` matching
`principalOrderZetaSeries`. -/
theorem principalOrderZeta_eq_tsum_coeff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) : principalOrderZeta K L p n s =
      ∑' k : ℕ, ((PowerSeries.coeff k (principalOrderZetaSeries K L p n) : ℚ) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  let e := rankTwoSigmaEquiv hdim hp n (·.ideal.IsPrincipal)
  have hsumF : Summable fun x : (Σ k : ℕ, {I : R2 K L p n | I.ideal.IsPrincipal ∧
      idealIndex I = (qK K) ^ k}) ↦ (idealIndex x.2.1 : ℂ) ^ (-s) :=
    e.summable_iff.mpr (summable_principalOrderZeta hdim hp n hs)
  rw [principalOrderZeta_def, ← e.tsum_eq]
  change ∑' x : (Σ k : ℕ, {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k}),
      (idealIndex x.2.1 : ℂ) ^ (-s) = _
  rw [hsumF.tsum_sigma' (fun k ↦
    have _ := finite_prop_idealIndex_eq hdim hp n k (·.ideal.IsPrincipal); Summable.of_finite)]
  refine tsum_congr fun k ↦ ?_
  have hterm (I : {I : R2 K L p n | I.ideal.IsPrincipal ∧ idealIndex I = (qK K) ^ k}) :
      (idealIndex I.1 : ℂ) ^ (-s) = ((qK K : ℂ) ^ (-s)) ^ k := by
    rw [I.2.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [hterm, tsum_const, nsmul_eq_mul, coeff_principalOrderZetaSeries, Rat.cast_natCast]
end ZetaFunctions
end AnalyticZeta
end Papers.arxiv_2601_08365

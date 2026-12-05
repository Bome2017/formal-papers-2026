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

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2601_08365.QuadraticOrders

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Unit Filtration, Slope Maps, and Multi-Index Representatives

Formalizes Proposition 7 (`valuesindices`) and Section 5.1 (`dfn: slopmap`, Proposition 8,
Corollary 2, Proposition 9, Definitions 13–14, Remark on ramified `R_0(p)`, Theorem 6, and the
totally ramified depth-0 step `1 + t π`) of Malors Espinosa and Zander Karaganis, *Impacted
Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard Lean axioms.

* **Unit filtration** (`orderUnits`, `mem_orderUnits_iff`, `mem_orderUnits_iff_of_pos`,
  `orderUnits_zero`, `orderUnits_antitone`, `orderUnitsEquiv`, `orderUnits_eq_of_irreducible`).
* **Slope map & step representatives** (`residueRep`, `slopeMap`, `slopeMap_surjective`,
  `ker_slopeMap`, `unitStepPos`, `bijective_quotient_unitStepPos`, `relIndex_orderUnits_succ`).
* **Base & higher indices** (`two_le_natCard_residueField`,
  `orderUnits_one_index_of_isUnramified`, `orderUnits_one_index_of_isTotallyRamified`,
  `orderUnits_one_index_of_split`, `ramifiedStepZeroRep`,
  `bijective_quotient_ramifiedStepZeroRep`, `orderUnits_index_of_pos`,
  `relIndex_orderUnits_sub_of_lt`).
* **Multi-indices & Theorem 6** (`StepSet`, `UnitIndex`, `stepRep`, `unitOfIndex`,
  `unitOfIndex_snoc`, `unitOfIndex_cons`, `bijective_quotient_unitOfIndex`, `unitOfIndexEquiv`,
  `DefaultStepZero`, `defaultStepZeroRep`).
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace Papers.arxiv_2601_08365

private lemma isUnit_one_add_mem_max {R : Type*} [CommRing R] [IsLocalRing R] {m : R}
    (hm : m ∈ maximalIdeal R) : IsUnit (1 + m) :=
  notMem_maximalIdeal.mp fun h ↦ Ideal.IsPrime.ne_top inferInstance
    (Ideal.eq_top_of_isUnit_mem _ (by simpa using (maximalIdeal R).sub_mem h hm : (1 : R) ∈
      maximalIdeal R) isUnit_one)

private lemma coe_algMap_int {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : ((algebraMap 𝒪[K] (integralClosure 𝒪[K] L) r : integralClosure 𝒪[K] L) : L) =
      algebraMap 𝒪[K] L r := by rfl

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := by rfl

/-! ### 1. Order unit filtration subgroup `orderUnits` -/

section OrderUnits

/-- The `n`-th unit subgroup `𝒪_n^*` of the main sequence of orders, embedded as a subgroup of
`(integralClosure 𝒪[K] L)ˣ`. -/
def orderUnits (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] (p : 𝒪[K])
    (n : ℕ) : Subgroup (integralClosure 𝒪[K] L)ˣ where
  carrier := {u | (u.1 : L) ∈ mainOrder K L p n ∧
    ((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) ∈ mainOrder K L p n}
  one_mem' := ⟨(mainOrder K L p n).one_mem, (mainOrder K L p n).one_mem⟩
  mul_mem' {u v} hu hv :=
    ⟨(mainOrder K L p n).mul_mem hu.1 hv.1,
      by simpa only [mul_inv_rev, Units.val_mul, Subalgebra.coe_mul] using
        (mainOrder K L p n).mul_mem hv.2 hu.2⟩
  inv_mem' {u} hu := ⟨hu.2, by simpa using hu.1⟩

/-- Equivalence between `orderUnits K L p n` and the unit group `(mainOrder K L p n)ˣ`. -/
def orderUnitsEquiv (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) : orderUnits K L p n ≃* (mainOrder K L p n)ˣ where
  toFun u :=
    { val := ⟨(u.1.1 : L), u.2.1⟩
      inv := ⟨((u.1⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L), u.2.2⟩
      val_inv := Subtype.ext (by
        change (u.1.1 : L) * ((u.1⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) = 1
        rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Subalgebra.coe_one])
      inv_val := Subtype.ext (by
        change ((u.1⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) * (u.1.1 : L) = 1
        rw [← Subalgebra.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Subalgebra.coe_one]) }
  invFun w :=
    ⟨{ val := ⟨(w.1 : L), mainOrder_le_integralClosure p n w.1.2⟩
       inv := ⟨((w⁻¹ : (mainOrder K L p n)ˣ).1 : L),
         mainOrder_le_integralClosure p n (w⁻¹).1.2⟩
       val_inv := Subtype.ext (by
         change (w.1 : L) * ((w⁻¹ : (mainOrder K L p n)ˣ).1 : L) = 1
         rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
           Subalgebra.coe_one])
       inv_val := Subtype.ext (by
         change ((w⁻¹ : (mainOrder K L p n)ˣ).1 : L) * (w.1 : L) = 1
         rw [← Subalgebra.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
           Subalgebra.coe_one]) },
      w.1.2, (w⁻¹).1.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]

@[simp] theorem mem_orderUnits_iff {p : 𝒪[K]} {n : ℕ} {u : (integralClosure 𝒪[K] L)ˣ} :
    u ∈ orderUnits K L p n ↔ (u.1 : L) ∈ mainOrder K L p n ∧
      ((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) ∈ mainOrder K L p n := Iff.rfl

@[simp] theorem orderUnits_zero (p : 𝒪[K]) : orderUnits K L p 0 = ⊤ := by
  ext u; simp [mainOrder_zero]

theorem orderUnits_succ_le (p : 𝒪[K]) (n : ℕ) :
    orderUnits K L p (n + 1) ≤ orderUnits K L p n := fun _ hu ↦
  ⟨mainOrder_succ_le p n hu.1, mainOrder_succ_le p n hu.2⟩

theorem orderUnits_antitone (p : 𝒪[K]) : Antitone (orderUnits K L p) :=
  antitone_nat_of_succ_le (orderUnits_succ_le p)

theorem orderUnits_le_of_le (p : 𝒪[K]) {m n : ℕ} (hmn : m ≤ n) :
    orderUnits K L p n ≤ orderUnits K L p m := orderUnits_antitone p hmn

theorem orderUnits_eq_of_associated {p q : 𝒪[K]} (hpq : Associated p q) (n : ℕ) :
    orderUnits K L p n = orderUnits K L q n := by
  ext u; simp [mainOrder_eq_of_associated hpq n]

theorem orderUnits_eq_of_irreducible [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p q : 𝒪[K]} (hp : Irreducible p) (hq : Irreducible q) (n : ℕ) :
    orderUnits K L p n = orderUnits K L q n := by
  ext u; simp [mainOrder_eq_of_irreducible hp hq n]

@[simp] theorem coe_orderUnitsEquiv_apply (p : 𝒪[K]) (n : ℕ) (u : orderUnits K L p n) :
    ((orderUnitsEquiv K L p n u : mainOrder K L p n) : L) = (u.1.1 : L) := by rfl

@[simp] theorem coe_orderUnitsEquiv_symm_apply (p : 𝒪[K]) (n : ℕ) (w : (mainOrder K L p n)ˣ) :
    (((orderUnitsEquiv K L p n).symm w : (integralClosure 𝒪[K] L)ˣ).1 : L) = (w.1 : L) := by rfl

/-- **Proposition 7 (`valuesindices`), `n = 0`**: `[𝒪_0^* : 𝒪_0^*] = 1`. -/
theorem orderUnits_zero_index (p : 𝒪[K]) : (orderUnits K L p 0).index = 1 := by
  rw [orderUnits_zero, Subgroup.index_top]

theorem relIndex_orderUnits_zero (p : 𝒪[K]) (n : ℕ) :
    (orderUnits K L p n).relIndex (orderUnits K L p 0) = (orderUnits K L p n).index := by
  rw [orderUnits_zero, Subgroup.relIndex_top_right]

theorem algebraMap_units_mem_orderUnits (p : 𝒪[K]) (n : ℕ) (a : 𝒪[K]ˣ) :
    Units.map (algebraMap 𝒪[K] (integralClosure 𝒪[K] L)).toMonoidHom a ∈
      orderUnits K L p n :=
  ⟨(mainOrder K L p n).algebraMap_mem (a : 𝒪[K]),
    (mainOrder K L p n).algebraMap_mem ((a⁻¹ : 𝒪[K]ˣ) : 𝒪[K])⟩

private lemma isUnit_of_mem_mainOrder_unit [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [IsReduced L] [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {u : (integralClosure 𝒪[K] L)ˣ} {a : 𝒪[K]}
    {y : L} (hy : y ∈ integralClosure 𝒪[K] L)
    (hx : (u.1 : L) = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ n * y) : IsUnit a := by
  by_contra hnu
  rw [← notMem_maximalIdeal, not_not, hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hnu
  obtain ⟨a₀, ha₀⟩ := hnu
  have hpn : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  let v : integralClosure 𝒪[K] L :=
    algebraMap 𝒪[K] _ a₀ + algebraMap 𝒪[K] _ (p ^ (n - 1)) * ⟨y, hy⟩
  have huv : u.1 = algebraMap 𝒪[K] _ p * v := Subtype.ext (by
    rw [hx, ha₀, ← map_pow, hpn]
    simp only [v, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_algMap_int,
      map_mul, map_pow]
    ring)
  have hp_unit : IsUnit (algebraMap 𝒪[K] (integralClosure 𝒪[K] L) p) :=
    isUnit_iff_exists_inv.mpr ⟨v * (u⁻¹).1, by rw [← mul_assoc, ← huv, Units.mul_inv]⟩
  obtain ⟨q, hq⟩ := hp_unit
  have hnorm : ((p : K) ^ 2) * Algebra.norm K ((q⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) = 1 := by
    have hmul := congrArg (fun z : integralClosure 𝒪[K] L ↦ Algebra.norm K (z : L)) q.mul_inv
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, map_mul, map_one, hq, coe_algMap_int,
      algMap_int_eq, Algebra.norm_algebraMap, hdim] at hmul
    exact hmul
  let nq : 𝒪[K] :=
    ⟨Algebra.norm K ((q⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L),
      norm_mem_integerRing_of_mem_integralClosure hdim (q⁻¹).1.2⟩
  have hp2_unit : IsUnit (p ^ 2) := isUnit_iff_exists_inv.mpr ⟨nq, Subtype.ext hnorm⟩
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr (dvd_trans (dvd_pow_self p two_ne_zero)
    hp2_unit.dvd))

/-- For `n ≥ 1`, an ambient unit `u ∈ 𝒪_L^*` lies in `𝒪_n^*` iff `u ∈ 𝒪_n`. -/
theorem mem_orderUnits_iff_of_pos [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [IsReduced L] [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {u : (integralClosure 𝒪[K] L)ˣ} :
    u ∈ orderUnits K L p n ↔ (u.1 : L) ∈ mainOrder K L p n := by
  refine ⟨And.left, fun hu ↦ ⟨hu, ?_⟩⟩
  obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hu
  have ha : IsUnit a := isUnit_of_mem_mainOrder_unit hdim hp hn hy hxy
  obtain ⟨w, hw⟩ :=
    (isUnit_mainOrder_iff hdim hp hn hy (x := ⟨(u.1 : L), hu⟩) hxy).mpr ha
  have hw_inv : ((w⁻¹ : (mainOrder K L p n)ˣ).1 : L) = ((u⁻¹ : _).1 : L) := by
    have hmul : ((w⁻¹ : (mainOrder K L p n)ˣ).1 : L) * (u.1 : L) = 1 := by
      have h0 := congrArg (fun t : mainOrder K L p n ↦ (t : L))
        (show (w⁻¹ * w : (mainOrder K L p n)ˣ).1 = 1 by rw [inv_mul_cancel, Units.val_one])
      rw [Units.val_mul, hw, Subalgebra.coe_mul, Subalgebra.coe_one] at h0
      exact h0
    have hin : (⟨((w⁻¹ : _).1 : L), mainOrder_le_integralClosure p n (w⁻¹).1.2⟩ :
        integralClosure 𝒪[K] L) * u.1 = 1 := Subtype.ext hmul
    calc ((w⁻¹ : _).1 : L) = (((⟨((w⁻¹ : _).1 : L), mainOrder_le_integralClosure p n
          (w⁻¹).1.2⟩ : integralClosure 𝒪[K] L) * (u.1 * (u⁻¹).1) :
          integralClosure 𝒪[K] L) : L) := by rw [Units.mul_inv, mul_one]
      _ = ((u⁻¹ : _).1 : L) := by rw [← mul_assoc, hin, one_mul]
  exact hw_inv ▸ (w⁻¹).1.2

end OrderUnits

/-! ### 2. The slope map `M_n`, Proposition 8, and Corollary 2 -/

section SlopeMap

/-- A chosen lift `𝓀[K] → 𝒪[K]` sending `0` to `0` and satisfying `residue 𝒪[K] (residueRep K t) =
t` for all `t : 𝓀[K]`. -/
def residueRep (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (t : 𝓀[K]) : 𝒪[K] := by
  classical
  exact if t = 0 then 0 else Function.surjInv residue_surjective t

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

@[simp] theorem residueRep_zero : residueRep K 0 = 0 := by
  classical simp [residueRep]

@[simp] theorem residue_residueRep (t : 𝓀[K]) : residue 𝒪[K] (residueRep K t) = t := by
  classical
  by_cases ht : t = 0
  · subst ht; simp
  · simp [residueRep, ht, Function.surjInv_eq residue_surjective]

@[simp] theorem residueRep_eq_zero_iff {t : 𝓀[K]} : residueRep K t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by simpa [h] using (residue_residueRep t).symm, fun h ↦ h ▸ residueRep_zero⟩

variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private lemma isUnit_mainOrderBasis_repr_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (u : orderUnits K L p n) :
    IsUnit ((mainOrderBasis hdim hp.ne_zero n hΔ).repr (orderUnitsEquiv K L p n u).1 0) := by
  let B := mainOrderBasis hdim hp.ne_zero n hΔ
  let x := (orderUnitsEquiv K L p n u).1
  have hsum := congrArg Subtype.val (B.sum_repr x)
  rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
    coe_mainOrderBasis_zero, coe_mainOrderBasis_one] at hsum
  have hx : (x : L) = algebraMap 𝒪[K] L (B.repr x 0) +
      algebraMap 𝒪[K] L p ^ n * (algebraMap 𝒪[K] L (B.repr x 1) * (Δ : L)) := by
    rw [← hsum]; simp only [Algebra.smul_def]; ring
  exact (isUnit_mainOrder_iff hdim hp hn (mul_mem (algebraMap_mem _ _) Δ.2) hx).mp
    (orderUnitsEquiv K L p n u).isUnit

private lemma mainOrderBasis_repr_mul (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (x₁ x₂ : mainOrder K L p n) :
    let B := mainOrderBasis hdim hp.ne_zero n hΔ
    let τ := integralTrace hdim Δ
    let δ := integralNorm hdim Δ
    B.repr (x₁ * x₂) 0 = B.repr x₁ 0 * B.repr x₂ 0 -
        B.repr x₁ 1 * B.repr x₂ 1 * p ^ (2 * n) * δ ∧
      B.repr (x₁ * x₂) 1 = B.repr x₁ 0 * B.repr x₂ 1 + B.repr x₁ 1 * B.repr x₂ 0 +
        B.repr x₁ 1 * B.repr x₂ 1 * p ^ n * τ := by
  intro B τ δ
  let w₁ := B.repr x₁ 0; let z₁ := B.repr x₁ 1
  let w₂ := B.repr x₂ 0; let z₂ := B.repr x₂ 1
  have hx₁ : (x₁ : L) = algebraMap 𝒪[K] L w₁ +
      algebraMap 𝒪[K] L z₁ * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) := by
    have h := congrArg Subtype.val (B.sum_repr x₁)
    rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      coe_mainOrderBasis_zero, coe_mainOrderBasis_one] at h
    rw [← h]; simp only [Algebra.smul_def]; ring
  have hx₂ : (x₂ : L) = algebraMap 𝒪[K] L w₂ +
      algebraMap 𝒪[K] L z₂ * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) := by
    have h := congrArg Subtype.val (B.sum_repr x₂)
    rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      coe_mainOrderBasis_zero, coe_mainOrderBasis_one] at h
    rw [← h]; simp only [Algebra.smul_def]; ring
  have hsq : (Δ : L) ^ 2 = algebraMap 𝒪[K] L τ * (Δ : L) - algebraMap 𝒪[K] L δ := by
    have h := congrArg Subtype.val (sq_sub_integralTrace_mul_add_integralNorm_eq_zero hdim Δ)
    push_cast at h; linear_combination h
  have hprod : x₁ * x₂ = (w₁ * w₂ - z₁ * z₂ * p ^ (2 * n) * δ) • B 0 +
      (w₁ * z₂ + z₁ * w₂ + z₁ * z₂ * p ^ n * τ) • B 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      coe_mainOrderBasis_zero, coe_mainOrderBasis_one, hx₁, hx₂]
    simp only [Algebra.smul_def, map_sub, map_add, map_mul, map_pow, mul_one]
    have hpn2 : (algebraMap 𝒪[K] L p) ^ (2 * n) = (algebraMap 𝒪[K] L p ^ n) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpn2]
    linear_combination (algebraMap 𝒪[K] L z₁ * algebraMap 𝒪[K] L z₂ *
      (algebraMap 𝒪[K] L p ^ n) ^ 2) * hsq)
  rw [hprod]; simp only [LinearEquiv.map_add, LinearEquiv.map_smul, Finsupp.coe_add,
    Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, B.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- **Definition 12 (`dfn: slopmap`)**: the `n`-th slope map
`M_n : 𝒪_n^* → 𝓀[K]` (`n ≥ 1`), sending `w + z p^n Δ` to `z w⁻¹ (mod p)`. -/
def slopeMap (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    orderUnits K L p n →* Multiplicative 𝓀[K] where
  toFun u :=
    let B := mainOrderBasis hdim hp.ne_zero n hΔ
    let x := (orderUnitsEquiv K L p n u).1
    Multiplicative.ofAdd (residue 𝒪[K] (B.repr x 1 * Ring.inverse (B.repr x 0)))
  map_one' := by
    let B := mainOrderBasis hdim hp.ne_zero n hΔ
    have h1 : (orderUnitsEquiv K L p n 1).1 = B 0 := by
      rw [map_one, Units.val_one, mainOrderBasis_zero]
    change Multiplicative.ofAdd (residue 𝒪[K] (B.repr (orderUnitsEquiv K L p n 1).1 1 *
      Ring.inverse (B.repr (orderUnitsEquiv K L p n 1).1 0))) = 1
    rw [h1, B.repr_self]; simp
  map_mul' u₁ u₂ := by
    let B := mainOrderBasis hdim hp.ne_zero n hΔ
    let x₁ := (orderUnitsEquiv K L p n u₁).1
    let x₂ := (orderUnitsEquiv K L p n u₂).1
    have hmul := mainOrderBasis_repr_mul hdim hp n hΔ x₁ x₂
    have hx12 : (orderUnitsEquiv K L p n (u₁ * u₂)).1 = x₁ * x₂ := by
      rw [map_mul]; rfl
    have hw₁ : IsUnit (B.repr x₁ 0) := isUnit_mainOrderBasis_repr_zero hdim hp hn hΔ u₁
    have hw₂ : IsUnit (B.repr x₂ 0) := isUnit_mainOrderBasis_repr_zero hdim hp hn hΔ u₂
    have hw12 : IsUnit (B.repr (x₁ * x₂) 0) := by
      rw [← hx12]; exact isUnit_mainOrderBasis_repr_zero hdim hp hn hΔ (u₁ * u₂)
    have hres_p : residue 𝒪[K] p = 0 :=
      (residue_eq_zero_iff p).mpr (hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p)
    have hres_pn : residue 𝒪[K] (p ^ n) = 0 := by
      rw [map_pow, hres_p, zero_pow (by omega)]
    have hres_p2n : residue 𝒪[K] (p ^ (2 * n)) = 0 := by
      rw [map_pow, hres_p, zero_pow (by omega)]
    have hinv {a : 𝒪[K]} (ha : IsUnit a) :
        residue 𝒪[K] (Ring.inverse a) = (residue 𝒪[K] a)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, Ring.mul_inverse_cancel a ha, map_one])
    have hw₁_ne : residue 𝒪[K] (B.repr x₁ 0) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hw₁
    have hw₂_ne : residue 𝒪[K] (B.repr x₂ 0) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hw₂
    have hw12_res : residue 𝒪[K] (B.repr (x₁ * x₂) 0) =
        residue 𝒪[K] (B.repr x₁ 0) * residue 𝒪[K] (B.repr x₂ 0) := by
      dsimp only [B, x₁, x₂] at hmul ⊢
      rw [hmul.1]; simp [hres_p2n]
    have hz12_res : residue 𝒪[K] (B.repr (x₁ * x₂) 1) =
        residue 𝒪[K] (B.repr x₁ 0) * residue 𝒪[K] (B.repr x₂ 1) +
          residue 𝒪[K] (B.repr x₁ 1) * residue 𝒪[K] (B.repr x₂ 0) := by
      dsimp only [B, x₁, x₂] at hmul ⊢
      rw [hmul.2]; simp [hres_pn]
    change Multiplicative.ofAdd (residue 𝒪[K] (B.repr (orderUnitsEquiv K L p n (u₁ * u₂)).1 1 *
        Ring.inverse (B.repr (orderUnitsEquiv K L p n (u₁ * u₂)).1 0))) =
      Multiplicative.ofAdd (residue 𝒪[K] (B.repr x₁ 1 * Ring.inverse (B.repr x₁ 0))) *
      Multiplicative.ofAdd (residue 𝒪[K] (B.repr x₂ 1 * Ring.inverse (B.repr x₂ 0)))
    rw [hx12, ← ofAdd_add]
    congr 1
    simp only [map_mul, hinv hw12, hinv hw₁, hinv hw₂, hw12_res, hz12_res]
    field_simp; ring

@[simp] theorem slopeMap_apply (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (u : orderUnits K L p n) :
    slopeMap hdim hp hn hΔ u = Multiplicative.ofAdd (residue 𝒪[K]
      ((mainOrderBasis hdim hp.ne_zero n hΔ).repr (orderUnitsEquiv K L p n u).1 1 *
        Ring.inverse ((mainOrderBasis hdim hp.ne_zero n hΔ).repr
          (orderUnitsEquiv K L p n u).1 0))) := by rfl

theorem toAdd_slopeMap_mul (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (u₁ u₂ : orderUnits K L p n) :
    (slopeMap hdim hp hn hΔ (u₁ * u₂)).toAdd =
      (slopeMap hdim hp hn hΔ u₁).toAdd + (slopeMap hdim hp hn hΔ u₂).toAdd := by
  rw [map_mul, toAdd_mul]

theorem slopeMap_eq_of_eq (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    {u : orderUnits K L p n} {w z : 𝒪[K]}
    (hu : (u.1.1 : L) = algebraMap 𝒪[K] L w +
      algebraMap 𝒪[K] L z * (algebraMap 𝒪[K] L p ^ n * (Δ : L))) :
    slopeMap hdim hp hn hΔ u = Multiplicative.ofAdd (residue 𝒪[K] (z * Ring.inverse w)) := by
  let B := mainOrderBasis hdim hp.ne_zero n hΔ
  have hrepr : (orderUnitsEquiv K L p n u).1 = w • B 0 + z • B 1 := Subtype.ext (by
    rw [coe_orderUnitsEquiv_apply, hu, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_smul, coe_mainOrderBasis_zero, coe_mainOrderBasis_one]
    simp only [Algebra.smul_def, mul_one])
  rw [slopeMap_apply]
  change Multiplicative.ofAdd (residue 𝒪[K] (B.repr (orderUnitsEquiv K L p n u).1 1 *
    Ring.inverse (B.repr (orderUnitsEquiv K L p n u).1 0))) = _
  rw [hrepr]
  simp only [LinearEquiv.map_add, LinearEquiv.map_smul, Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, B.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]

/-- **Proposition 8 (`prop: the slopes map`), part 1**: `M_n` is surjective for `n ≥ 1`. -/
theorem slopeMap_surjective (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    Function.Surjective (slopeMap hdim hp hn hΔ) := fun y ↦ by
  obtain ⟨r, hr⟩ := residue_surjective y.toAdd
  let x : mainOrder K L p n :=
    ⟨1 + algebraMap 𝒪[K] L r * (algebraMap 𝒪[K] L p ^ n * (Δ : L)),
      (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨1, r, by simp⟩⟩
  have hx_unit : IsUnit x := (isUnit_mainOrder_iff hdim hp hn (mul_mem (algebraMap_mem _ r) Δ.2)
    (a := 1) (by simp only [x, map_one]; ring)).mpr isUnit_one
  refine ⟨(orderUnitsEquiv K L p n).symm hx_unit.unit, ?_⟩
  rw [slopeMap_eq_of_eq hdim hp hn hΔ (w := 1) (z := r) (by
    rw [coe_orderUnitsEquiv_symm_apply]; simp [x])]
  simp [Ring.inverse_one, hr]

/-- **Proposition 8 (`prop: the slopes map`), part 2**: `ker(M_n) = 𝒪_{n+1}^*` inside `𝒪_n^*`. -/
theorem ker_slopeMap (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    (slopeMap hdim hp hn hΔ).ker =
      (orderUnits K L p (n + 1)).subgroupOf (orderUnits K L p n) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    mem_orderUnits_iff_of_pos hdim hp (by omega)]
  let B := mainOrderBasis hdim hp.ne_zero n hΔ
  let w := B.repr (orderUnitsEquiv K L p n u).1 0
  let z := B.repr (orderUnitsEquiv K L p n u).1 1
  have hu_eq : (u.1.1 : L) = algebraMap 𝒪[K] L w +
      algebraMap 𝒪[K] L z * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) := by
    have h := congrArg Subtype.val (B.sum_repr (orderUnitsEquiv K L p n u).1)
    rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      coe_mainOrderBasis_zero, coe_mainOrderBasis_one, coe_orderUnitsEquiv_apply] at h
    rw [← h]; simp only [Algebra.smul_def]; ring
  have hw : IsUnit w := isUnit_mainOrderBasis_repr_zero hdim hp hn hΔ u
  have hinv_ne : residue 𝒪[K] (Ring.inverse w) ≠ 0 :=
    (residue_ne_zero_iff_isUnit _).mpr
      (isUnit_iff_exists_inv.mpr ⟨w, Ring.inverse_mul_cancel w hw⟩)
  rw [slopeMap_apply, ofAdd_eq_one, map_mul, mul_eq_zero, or_iff_left hinv_ne,
    residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hu1 ↦ ?_⟩
  · refine (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨w, c, ?_⟩
    have hz : z = p * c := hc
    rw [hu_eq, hz, pow_succ']; simp only [map_mul]; ring
  · obtain ⟨a, b, hab⟩ := (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mp hu1
    have hrepr : (orderUnitsEquiv K L p n u).1 = a • B 0 + (p * b) • B 1 := Subtype.ext (by
      rw [coe_orderUnitsEquiv_apply, hab, Subalgebra.coe_add, Subalgebra.coe_smul,
        Subalgebra.coe_smul, coe_mainOrderBasis_zero, coe_mainOrderBasis_one, pow_succ']
      simp only [Algebra.smul_def, map_mul, mul_one]; ring)
    refine ⟨b, ?_⟩
    change B.repr (orderUnitsEquiv K L p n u).1 1 = p * b
    rw [hrepr]; simp [B.repr_self]

/-- The canonical step-`n` unit representative `u_t^{(n)} = 1 + residueRep(t) p^n Δ ∈ 𝒪_n^*`
for `n ≥ 1` (`cor: units base step`). -/
def unitStepPos (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (t : 𝓀[K]) :
    orderUnits K L p n :=
  let x : mainOrder K L p n :=
    ⟨1 + algebraMap 𝒪[K] L (residueRep K t) * (algebraMap 𝒪[K] L p ^ n * (Δ : L)),
      (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨1, residueRep K t, by simp⟩⟩
  let hx : IsUnit x := (isUnit_mainOrder_iff hdim hp hn
    (mul_mem (algebraMap_mem _ (residueRep K t)) Δ.2) (a := 1)
    (by simp only [x, map_one]; ring)).mpr isUnit_one
  (orderUnitsEquiv K L p n).symm hx.unit

@[simp] theorem coe_unitStepPos (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (t : 𝓀[K]) :
    ((unitStepPos hdim hp hn hΔ t : (integralClosure 𝒪[K] L)ˣ).1 : L) =
      1 + algebraMap 𝒪[K] L (residueRep K t) * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) := by
  simp [unitStepPos]

@[simp] theorem unitStepPos_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    unitStepPos hdim hp hn hΔ 0 = 1 :=
  Subtype.ext (Units.ext (Subtype.ext (by simp)))

theorem slopeMap_unitStepPos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (t : 𝓀[K]) :
    slopeMap hdim hp hn hΔ (unitStepPos hdim hp hn hΔ t) = Multiplicative.ofAdd t := by
  rw [slopeMap_eq_of_eq hdim hp hn hΔ (w := 1) (z := residueRep K t) (by simp)]
  simp [Ring.inverse_one]

/-- First Isomorphism Theorem identification `𝒪_n^* / 𝒪_{n+1}^* ≃* Multiplicative 𝓀[K]`
for `n ≥ 1`. -/
def orderUnitsQuotSuccEquivResidueField (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    orderUnits K L p n ⧸ (orderUnits K L p (n + 1)).subgroupOf (orderUnits K L p n) ≃*
      Multiplicative 𝓀[K] :=
  (QuotientGroup.quotientMulEquivOfEq (ker_slopeMap hdim hp hn hΔ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (slopeMap hdim hp hn hΔ)
      (slopeMap_surjective hdim hp hn hΔ))

@[simp] theorem orderUnitsQuotSuccEquivResidueField_mk (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (u : orderUnits K L p n) :
    orderUnitsQuotSuccEquivResidueField hdim hp hn hΔ (QuotientGroup.mk u) =
      slopeMap hdim hp hn hΔ u := by rfl

theorem orderUnitsQuotSuccEquivResidueField_mk_unitStepPos (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (t : 𝓀[K]) :
    orderUnitsQuotSuccEquivResidueField hdim hp hn hΔ
        (QuotientGroup.mk (unitStepPos hdim hp hn hΔ t)) =
      Multiplicative.ofAdd t := by
  rw [orderUnitsQuotSuccEquivResidueField_mk, slopeMap_unitStepPos]

/-- **Corollary 2 (`cor: units base step`), part 1**: `{u_t^{(n)} | t ∈ 𝓀[K]}` is a complete
set of coset representatives for `𝒪_n^* / 𝒪_{n+1}^*` when `n ≥ 1`. -/
theorem bijective_quotient_unitStepPos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    Function.Bijective (fun t : 𝓀[K] ↦ (QuotientGroup.mk (unitStepPos hdim hp hn hΔ t) :
      orderUnits K L p n ⧸ (orderUnits K L p (n + 1)).subgroupOf (orderUnits K L p n))) := by
  let e := orderUnitsQuotSuccEquivResidueField hdim hp hn hΔ
  have hcomp : e ∘ (fun t : 𝓀[K] ↦ QuotientGroup.mk (unitStepPos hdim hp hn hΔ t)) =
      Multiplicative.ofAdd :=
    funext fun t ↦ orderUnitsQuotSuccEquivResidueField_mk_unitStepPos hdim hp hn hΔ t
  exact Function.Bijective.of_comp_left (hcomp ▸ Multiplicative.ofAdd.bijective) e.injective

theorem finite_orderUnits_quot_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    Finite (orderUnits K L p n ⧸ (orderUnits K L p (n + 1)).subgroupOf (orderUnits K L p n)) :=
  let ⟨_, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  Finite.of_equiv (Multiplicative 𝓀[K])
    (orderUnitsQuotSuccEquivResidueField hdim hp hn hΔ).symm.toEquiv

/-- **Corollary 2 (`cor: units base step`), part 2**: `[𝒪_n^* : 𝒪_{n+1}^*] = q` for `n ≥ 1`. -/
theorem relIndex_orderUnits_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    (orderUnits K L p (n + 1)).relIndex (orderUnits K L p n) = Nat.card 𝓀[K] := by
  obtain ⟨_, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  rw [Subgroup.relIndex, Subgroup.index]
  exact Nat.card_congr
    ((orderUnitsQuotSuccEquivResidueField hdim hp hn hΔ).toEquiv.trans Multiplicative.toAdd)

end SlopeMap

/-! ### 3. Base index `[𝒪_0^* : 𝒪_1^*]` (Prop 9) and unit index formulas (Prop 7) -/

section UnitIndices

section ResidueCard

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem two_le_natCard_residueField : 2 ≤ Nat.card 𝓀[K] := by
  have : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem natCard_residueField_pos : 0 < Nat.card 𝓀[K] :=
  lt_of_lt_of_le (by decide) (two_le_natCard_residueField K)

theorem natCard_residueField_sub_one_pos : 0 < Nat.card 𝓀[K] - 1 := by
  have := two_le_natCard_residueField K; omega

end ResidueCard

section FieldBaseIndex

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- **Proposition 9 (`prop: indices n = 0`), unramified case**: `[𝒪_0^* : 𝒪_1^*] = q + 1`. -/
theorem orderUnits_one_index_of_isUnramified (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) :
    (orderUnits K L p 1).index = Nat.card 𝓀[K] + 1 := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  let e := TauCeti.integerRingEquivIntegralClosure K L
  let φ : (integralClosure 𝒪[K] L)ˣ →* 𝓀[L]ˣ :=
    (Units.map (residue 𝒪[L]).toMonoidHom).comp (Units.map e.symm.toMonoidHom)
  let H : Subgroup 𝓀[L]ˣ := (Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L])).range
  let ψ : (integralClosure 𝒪[K] L)ˣ →* (𝓀[L]ˣ ⧸ H) := (QuotientGroup.mk' H).comp φ
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨r, hr⟩ := residue_surjective (z : 𝓀[L])
    have hr_unit : IsUnit r := (residue_ne_zero_iff_isUnit _).mp (hr.symm ▸ z.ne_zero)
    refine ⟨Units.map e.toMonoidHom hr_unit.unit, Units.ext ?_⟩
    change residue 𝒪[L] (e.symm (e (hr_unit.unit : 𝒪[L]))) = (z : 𝓀[L])
    rw [e.symm_apply_apply, IsUnit.unit_spec, hr]
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective H).comp hφ_surj
  have hker : ψ.ker = orderUnits K L p 1 := by
    ext u
    rw [MonoidHom.mem_ker, mem_orderUnits_iff_of_pos hdim hp le_rfl]
    dsimp [ψ]
    rw [QuotientGroup.eq_one_iff]
    change φ u ∈ H ↔ (u.1 : L) ∈ mainOrder K L p 1
    have h_iff : φ u ∈ H ↔ ∃ a : 𝒪[K], residue 𝒪[L] (e.symm u.1) =
        algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] a) := by
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
      · obtain ⟨a, ha⟩ := residue_surjective (k : 𝓀[K])
        refine ⟨a, ?_⟩
        change (φ u : 𝓀[L]) = algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] a)
        rw [← hk, Units.coe_map, MonoidHom.coe_ofClass, ha]
      · have ha_ne : residue 𝒪[K] a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at ha
          exact (φ u).ne_zero ha
        refine ⟨Units.mk0 _ ha_ne, Units.ext ?_⟩
        simpa [φ] using ha.symm
    rw [h_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        ← TauCeti.IsUnramified.map_maximalIdeal (K := K) (L := L), hp.maximalIdeal_eq,
        Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at ha
      obtain ⟨y, hy⟩ := ha
      refine mem_mainOrder_iff.mpr ⟨a, ((e y : integralClosure 𝒪[K] L) : L), (e y).2, ?_⟩
      have heq := congrArg (fun t : 𝒪[L] ↦ ((e t : integralClosure 𝒪[K] L) : L))
        (show e.symm u.1 = algebraMap 𝒪[K] 𝒪[L] a + algebraMap 𝒪[K] 𝒪[L] p * y by
          linear_combination hy)
      simpa only [map_add, map_mul, AlgEquiv.commutes, e.apply_symm_apply, Subalgebra.coe_add,
        Subalgebra.coe_mul, coe_algMap_int, pow_one] using heq
    · obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hu
      refine ⟨a, ?_⟩
      rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        ← TauCeti.IsUnramified.map_maximalIdeal (K := K) (L := L), hp.maximalIdeal_eq,
        Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      refine ⟨e.symm ⟨y, hy⟩, e.injective (Subtype.ext ?_)⟩
      change (e (e.symm u.1 - algebraMap 𝒪[K] 𝒪[L] a) : L) =
        (e (algebraMap 𝒪[K] 𝒪[L] p * e.symm ⟨y, hy⟩) : L)
      simp only [map_sub, map_mul, AlgEquiv.commutes, e.apply_symm_apply, Subalgebra.coe_sub,
        Subalgebra.coe_mul, coe_algMap_int, hxy, pow_one, add_sub_cancel_left]
  have hidx_eq : (orderUnits K L p 1).index = H.index := by
    rw [← hker, Subgroup.index]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
  have hH_card : Nat.card H = Nat.card 𝓀[K] - 1 := by
    have hinj : Function.Injective (Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L])) :=
      Units.map_injective (algebraMap 𝓀[K] 𝓀[L]).injective
    rw [← Nat.card_units]
    exact Nat.card_congr (Equiv.ofBijective
      (fun k : 𝓀[K]ˣ ↦ (⟨Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L]) k, k, rfl⟩ : H))
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩).symm
  have hL_card : Nat.card 𝓀[L]ˣ = Nat.card 𝓀[K] ^ 2 - 1 := by
    rw [Nat.card_units, TauCeti.natCard_residueField K L,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, hdim]
  have hmul : H.index * (Nat.card 𝓀[K] - 1) = (Nat.card 𝓀[K] + 1) * (Nat.card 𝓀[K] - 1) := by
    have h1 := Subgroup.index_mul_card H
    rw [hH_card, hL_card] at h1
    have hq2 := two_le_natCard_residueField K
    have hsq : Nat.card 𝓀[K] ^ 2 - 1 = (Nat.card 𝓀[K] + 1) * (Nat.card 𝓀[K] - 1) := by
      zify [show 1 ≤ Nat.card 𝓀[K] ^ 2 by nlinarith, show 1 ≤ Nat.card 𝓀[K] by omega]; ring
    rw [h1, hsq]
  exact hidx_eq.trans (Nat.eq_of_mul_eq_mul_right (natCard_residueField_sub_one_pos K) hmul)

/-- In a totally ramified quadratic extension `L/K`, `u_t^{(0)} = 1 + t * π ∈ 𝒪_0^*`
(L1299) for a uniformizer `π : 𝒪[L]`. -/
def ramifiedStepZeroRep (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π) (t : 𝓀[K]) :
    orderUnits K L p 0 :=
  let _ : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  let _ := hdim; let _ := hram; let _ := hp
  let hmem : algebraMap 𝒪[K] 𝒪[L] (residueRep K t) * π ∈ 𝓂[L] :=
    𝓂[L].mul_mem_left _ (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
  let hu : IsUnit (1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t) * π) :=
    isUnit_one_add_mem_max hmem
  ⟨Units.map (TauCeti.integerRingEquivIntegralClosure K L).toMonoidHom hu.unit,
    by rw [orderUnits_zero]; trivial⟩

@[simp] theorem coe_ramifiedStepZeroRep (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) (t : 𝓀[K]) :
    ((ramifiedStepZeroRep hdim hram hp hπ t : (integralClosure 𝒪[K] L)ˣ).1 : L) =
      1 + algebraMap 𝒪[K] L (residueRep K t) * (π : L) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  change (TauCeti.integerRingEquivIntegralClosure K L
    (1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t) * π) : L) = _
  rw [TauCeti.coe_integerRingEquivIntegralClosure_apply]
  push_cast; rfl

@[simp] theorem ramifiedStepZeroRep_zero (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) :
    ramifiedStepZeroRep hdim hram hp hπ 0 = 1 :=
  Subtype.ext (Units.ext (Subtype.ext (by simp)))

/-- **Remark (L1233) & L1299**: in the totally ramified case, `{1 + t * π | t ∈ 𝓀[K]}` is a
complete set of coset representatives of `𝒪_0^* / 𝒪_1^*`. -/
theorem bijective_quotient_ramifiedStepZeroRep (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) :
    Function.Bijective (fun t : 𝓀[K] ↦ (QuotientGroup.mk (ramifiedStepZeroRep hdim hram hp hπ t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  let e := TauCeti.integerRingEquivIntegralClosure K L
  have he2 : TauCeti.ramificationIndex K L = 2 :=
    ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram).trans hdim
  have hmax2 : 𝓂[L] ^ 2 = Ideal.span {algebraMap 𝒪[K] 𝒪[L] p} := by
    rw [← he2, ← TauCeti.map_maximalIdeal_eq_maximalIdeal_pow K L, hp.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  have hres_surj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) :=
    (TauCeti.isTotallyRamified_iff_surjective_algebraMap_residueField K L).mp hram
  have hdecomp (x : 𝒪[L]) : ∃ a : 𝒪[K], ∃ y : 𝒪[L], x = algebraMap 𝒪[K] 𝒪[L] a + y * π := by
    obtain ⟨k, hk⟩ := hres_surj (residue 𝒪[L] x)
    obtain ⟨a, rfl⟩ := residue_surjective k
    rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hk
    obtain ⟨y, hy⟩ := hk
    exact ⟨a, -y, by linear_combination -hy⟩
  constructor
  · intro t₁ t₂ h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      mem_orderUnits_iff_of_pos hdim hp le_rfl] at h
    obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp h
    let v₁ := ramifiedStepZeroRep hdim hram hp hπ t₁
    let v₂ := ramifiedStepZeroRep hdim hram hp hπ t₂
    let w₁ : 𝒪[L] := 1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t₁) * π
    let w₂ : 𝒪[L] := 1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t₂) * π
    have hw₁ : (v₁.1.1 : L) = (w₁ : L) := by simp [v₁, w₁, algMap_int_eq]
    have hw₂ : (v₂.1.1 : L) = (w₂ : L) := by simp [v₂, w₂, algMap_int_eq]
    have he_inv : e.symm (v₁.1⁻¹ * v₂.1).1 =
        algebraMap 𝒪[K] 𝒪[L] a + algebraMap 𝒪[K] 𝒪[L] p * e.symm ⟨y, hy⟩ :=
      e.injective (Subtype.ext (by
        simp only [map_add, map_mul, e.apply_symm_apply]
        simpa [v₁, v₂, pow_one] using hxy))
    have hmul : w₂ = w₁ * (algebraMap 𝒪[K] 𝒪[L] a + algebraMap 𝒪[K] 𝒪[L] p * e.symm ⟨y, hy⟩) := by
      rw [← he_inv]
      apply Subtype.ext
      have h1 : ((e.symm (v₁.1⁻¹ * v₂.1).1 : 𝒪[L]) : L) =
          ((v₁.1⁻¹ * v₂.1 : (integralClosure 𝒪[K] L)ˣ).1 : L) := by
        rw [← TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L),
          e.apply_symm_apply]
      rw [Subring.coe_mul, h1, ← hw₁, ← hw₂, Units.val_mul, Subalgebra.coe_mul, ← mul_assoc,
        ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        OneMemClass.coe_one, one_mul]
    have hw12_mod : w₂ - w₁ ∈ 𝓂[L] ^ 2 := by
      have ha1 : residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] a) = 1 := by
        have hr := congrArg (residue 𝒪[L]) hmul
        have hrw (t : 𝓀[K]) :
            residue 𝒪[L] (1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t) * π) = 1 := by
          rw [map_add, map_one, map_mul, (residue_eq_zero_iff π).mpr
            (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π), mul_zero, add_zero]
        have hrp : residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] p) = 0 :=
          (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (by decide)
            (hmax2 ▸ Ideal.subset_span rfl))
        rw [hrw t₂, map_mul, hrw t₁, one_mul, map_add, map_mul, hrp, zero_mul, add_zero] at hr
        exact hr.symm
      rw [← ResidueField.algebraMap_residue, ← map_one (algebraMap 𝓀[K] 𝓀[L])] at ha1
      have ha_sub : a - 1 ∈ 𝓂[K] := (residue_eq_zero_iff _).mp (by
        rw [map_sub, map_one, sub_eq_zero]
        exact (algebraMap 𝓀[K] 𝓀[L]).injective ha1)
      rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at ha_sub
      obtain ⟨c, hc⟩ := ha_sub
      have ha_eq : a = 1 + p * c := by linear_combination hc
      have hdiff : w₂ - w₁ = w₁ * (algebraMap 𝒪[K] 𝒪[L] p *
          (algebraMap 𝒪[K] 𝒪[L] c + e.symm ⟨y, hy⟩)) := by
        rw [hmul, ha_eq]; simp only [map_add, map_mul, map_one]; ring
      rw [hdiff]
      exact (𝓂[L] ^ 2).mul_mem_left _
        ((𝓂[L] ^ 2).mul_mem_right _ (hmax2 ▸ Ideal.subset_span rfl))
    have hmul_mem : algebraMap 𝒪[K] 𝒪[L] (residueRep K t₂ - residueRep K t₁) * π ∈ 𝓂[L] ^ 2 := by
      simpa only [w₁, w₂, map_sub, sub_mul, add_sub_add_left_eq_sub] using hw12_mod
    have hmem_L : algebraMap 𝒪[K] 𝒪[L] (residueRep K t₂ - residueRep K t₁) ∈ 𝓂[L] :=
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ
        hπ (n := 1) (by simpa [pow_one] using hmul_mem)
    have h0 : residue 𝒪[K] (residueRep K t₂ - residueRep K t₁) = 0 :=
      (algebraMap 𝓀[K] 𝓀[L]).injective (by
        rw [map_zero, ResidueField.algebraMap_residue]; exact (residue_eq_zero_iff _).mpr hmem_L)
    rw [map_sub, residue_residueRep, residue_residueRep, sub_eq_zero] at h0
    exact h0.symm
  · intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let u₀ : 𝒪[L]ˣ := Units.map e.symm.toMonoidHom u.1
    obtain ⟨a₀, b₀, hu₀⟩ := hdecomp u₀.1
    obtain ⟨b₁, c, hb₀⟩ := hdecomp b₀
    have ha₀_unit : IsUnit a₀ := by
      rw [← residue_ne_zero_iff_isUnit]
      intro ha0
      have hres : residue 𝒪[L] u₀.1 = 0 := by
        rw [hu₀, map_add, ← ResidueField.algebraMap_residue, ha0, map_zero, zero_add, map_mul,
          (residue_eq_zero_iff π).mpr (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π),
          mul_zero]
      exact ((residue_ne_zero_iff_isUnit _).mpr u₀.isUnit) hres
    obtain ⟨a₀u, ha₀u⟩ := ha₀_unit
    have hcpi : c * π ^ 2 ∈ Ideal.span {algebraMap 𝒪[K] 𝒪[L] p} :=
      hmax2 ▸ Ideal.mul_mem_left _ c (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸
        Ideal.mem_span_singleton_self π) 2)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hcpi
    let t : 𝓀[K] := residue 𝒪[K] (b₁ * (a₀u⁻¹ : 𝒪[K]ˣ))
    have hrep_sub : residueRep K t - b₁ * (a₀u⁻¹ : 𝒪[K]ˣ) ∈ 𝓂[K] :=
      (residue_eq_zero_iff _).mp (by simp [t])
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hp.maximalIdeal_eq ▸ hrep_sub)
    refine ⟨t, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      mem_orderUnits_iff_of_pos hdim hp le_rfl]
    let v := ramifiedStepZeroRep hdim hram hp hπ t
    let w : 𝒪[L]ˣ :=
      (isUnit_one_add_mem_max (𝓂[L].mul_mem_left (algebraMap 𝒪[K] 𝒪[L] (residueRep K t))
        (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π))).unit
    have hwu : u₀.1 - (w : 𝒪[L]) * algebraMap 𝒪[K] 𝒪[L] a₀ =
        algebraMap 𝒪[K] 𝒪[L] p * (y - algebraMap 𝒪[K] 𝒪[L] (s * a₀) * π) := by
      have h1 : residueRep K t * a₀ - b₁ = p * (s * a₀) := by
        have := congrArg (· * (a₀u : 𝒪[K])) hs
        rw [sub_mul, mul_assoc, Units.inv_mul, mul_one, ha₀u] at this
        linear_combination this
      have h1L := congrArg (algebraMap 𝒪[K] 𝒪[L]) h1
      simp only [map_sub, map_mul] at h1L
      have hu₀' : u₀.1 = algebraMap 𝒪[K] 𝒪[L] a₀ + algebraMap 𝒪[K] 𝒪[L] b₁ * π +
          algebraMap 𝒪[K] 𝒪[L] p * y := by
        rw [hu₀, hb₀]; linear_combination hy
      have hw' : (w : 𝒪[L]) = 1 + algebraMap 𝒪[K] 𝒪[L] (residueRep K t) * π := rfl
      rw [hu₀', hw', map_mul]
      linear_combination -(π * h1L)
    have hinv_u : ((w⁻¹ : 𝒪[L]ˣ) * u₀ : 𝒪[L]) =
        algebraMap 𝒪[K] 𝒪[L] a₀ + algebraMap 𝒪[K] 𝒪[L] p *
          ((w⁻¹ : 𝒪[L]ˣ) * (y - algebraMap 𝒪[K] 𝒪[L] (s * a₀) * π)) := by
      have h := congrArg (fun z : 𝒪[L] ↦ ((w⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) * z) hwu
      rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul] at h
      linear_combination h
    have hvw : v.1 = Units.map e.toMonoidHom w := by
      apply Units.ext; apply Subtype.ext
      rw [coe_ramifiedStepZeroRep]
      change _ = ((e (w : 𝒪[L]) : integralClosure 𝒪[K] L) : L)
      rw [TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L)]
      simp [w, algMap_int_eq]
    have heu : e (u₀ : 𝒪[L]) = u.1.1 := by
      change e (e.symm u.1.1) = u.1.1
      exact e.apply_symm_apply _
    have hew_inv :
        (e (w⁻¹ : 𝒪[L]ˣ) : integralClosure 𝒪[K] L) =
          (v.1⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 := by
      rw [hvw, ← map_inv, Units.coe_map]; rfl
    refine mem_mainOrder_iff.mpr ⟨a₀,
      ((e ((w⁻¹ : 𝒪[L]ˣ) * (y - algebraMap 𝒪[K] 𝒪[L] (s * a₀) * π)) :
        integralClosure 𝒪[K] L) : L), (e _).2, ?_⟩
    have hL := congrArg (fun z : 𝒪[L] ↦ ((e z : integralClosure 𝒪[K] L) : L)) hinv_u
    simpa only [Units.val_mul, Subalgebra.coe_mul, map_mul, map_add, AlgEquiv.commutes,
      Subalgebra.coe_add, coe_algMap_int, pow_one, heu, hew_inv] using hL

/-- **Proposition 9 (`prop: indices n = 0`), totally ramified case**: `[𝒪_0^* : 𝒪_1^*] = q`. -/
theorem orderUnits_one_index_of_isTotallyRamified (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) :
    (orderUnits K L p 1).index = Nat.card 𝓀[K] := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [← relIndex_orderUnits_zero (K := K) (L := L) p 1, Subgroup.relIndex, Subgroup.index]
  exact (Nat.card_congr (Equiv.ofBijective _
    (bijective_quotient_ramifiedStepZeroRep hdim hram hp hπ))).symm

end FieldBaseIndex

section GeneralBaseAndHigher

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- **Proposition 9 (`prop: indices n = 0`), split case**: `[𝒪_0^* : 𝒪_1^*] = q - 1`. -/
theorem orderUnits_one_index_of_split (hdim : Module.finrank K L = 2)
    (hsplit : Nonempty (L ≃ₐ[K] K × K)) {p : 𝒪[K]} (hp : Irreducible p) :
    (orderUnits K L p 1).index = Nat.card 𝓀[K] - 1 := by
  obtain ⟨e⟩ := hsplit
  let φAlg : integralClosure 𝒪[K] L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
    ((e.restrictScalars 𝒪[K]).mapIntegralClosure).trans (integralClosureProdEquiv K)
  let φU : (integralClosure 𝒪[K] L)ˣ ≃* 𝒪[K]ˣ × 𝒪[K]ˣ :=
    (Units.mapEquiv φAlg.toMulEquiv).trans MulEquiv.prodUnits
  let red : 𝒪[K]ˣ →* 𝓀[K]ˣ := Units.map (residue 𝒪[K]).toMonoidHom
  let diff : 𝒪[K]ˣ × 𝒪[K]ˣ →* 𝓀[K]ˣ :=
    { toFun := fun q ↦ red q.1 * (red q.2)⁻¹
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]; rw [mul_mul_mul_comm] }
  let ψ : (integralClosure 𝒪[K] L)ˣ →* 𝓀[K]ˣ := diff.comp φU.toMonoidHom
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨a, ha⟩ := residue_surjective (z : 𝓀[K])
    have ha_unit : IsUnit a := (residue_ne_zero_iff_isUnit _).mp (ha.symm ▸ z.ne_zero)
    refine ⟨φU.symm (ha_unit.unit, 1), Units.ext ?_⟩
    simp [ψ, diff, red, ha]
  have hker : ψ.ker = orderUnits K L p 1 := by
    ext u
    rw [MonoidHom.mem_ker, mem_orderUnits_iff_of_pos hdim hp le_rfl]
    change red (φU u).1 * (red (φU u).2)⁻¹ = 1 ↔ (u.1 : L) ∈ mainOrder K L p 1
    rw [mul_inv_eq_one, Units.ext_iff]
    change residue 𝒪[K] (φAlg u.1).1 = residue 𝒪[K] (φAlg u.1).2 ↔ (u.1 : L) ∈ mainOrder K L p 1
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hp.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have hprod : φAlg u.1 = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (φAlg u.1).1 +
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) p * (0, -c) := Prod.ext (by simp) (by
        change (φAlg u.1).2 = (φAlg u.1).1 + p * (-c); linear_combination -hc)
      have hpre := congrArg (fun t : integralClosure 𝒪[K] L ↦ (t : L)) (φAlg.injective (by
        simpa only [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using hprod :
          φAlg u.1 = φAlg (algebraMap 𝒪[K] _ (φAlg u.1).1 +
            algebraMap 𝒪[K] _ p * φAlg.symm (0, -c))))
      refine mem_mainOrder_iff.mpr ⟨(φAlg u.1).1, (φAlg.symm (0, -c) : L),
        (φAlg.symm (0, -c)).2, ?_⟩
      simpa only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_algMap_int, pow_one] using hpre
    · obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hu
      have hu1 : u.1 = algebraMap 𝒪[K] _ a + algebraMap 𝒪[K] _ p * ⟨y, hy⟩ :=
        Subtype.ext (by simpa [pow_one] using hxy)
      have hφ := congrArg φAlg hu1
      simp only [map_add, map_mul, AlgEquiv.commutes] at hφ
      have h1 : (φAlg u.1).1 = a + p * (φAlg ⟨y, hy⟩).1 := congrArg Prod.fst hφ
      have h2 : (φAlg u.1).2 = a + p * (φAlg ⟨y, hy⟩).2 := congrArg Prod.snd hφ
      exact ⟨(φAlg ⟨y, hy⟩).1 - (φAlg ⟨y, hy⟩).2, by rw [h1, h2]; ring⟩
  rw [← hker, ← Nat.card_units]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv).trans
    rfl

omit [IsReduced L] in
theorem orderUnits_one_index_of_isField_isUnramified (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hunr : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsUnramified K L) :
    (orderUnits K L p 1).index = Nat.card 𝓀[K] + 1 := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  have _ := hunr
  exact orderUnits_one_index_of_isUnramified hdim hp

omit [IsReduced L] in
theorem orderUnits_one_index_of_isField_isTotallyRamified (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) :
    (orderUnits K L p 1).index = Nat.card 𝓀[K] := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  exact orderUnits_one_index_of_isTotallyRamified hdim hram hp

theorem orderUnits_one_index_pos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) : 0 < (orderUnits K L p 1).index := by
  rcases quadraticAlgebra_trichotomy (K := K) (L := L) hdim with
      ⟨hL, hfr⟩ | hsplit
  · rcases hfr with ⟨hunr, -⟩ | ⟨hram, -⟩
    · rw [orderUnits_one_index_of_isField_isUnramified hdim hL hp hunr]; omega
    · rw [orderUnits_one_index_of_isField_isTotallyRamified hdim hL hp hram]
      exact natCard_residueField_pos K
  · rw [orderUnits_one_index_of_split hdim hsplit hp]
    exact natCard_residueField_sub_one_pos K

theorem orderUnits_index_succ_of_pos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    (orderUnits K L p (n + 1)).index = Nat.card 𝓀[K] * (orderUnits K L p n).index := by
  rw [← Subgroup.relIndex_mul_index (orderUnits_succ_le p n),
    relIndex_orderUnits_succ hdim hp hn]

/-- **Proposition 7 (`valuesindices`), general positive step**:
`[𝒪_0^* : 𝒪_n^*] = [𝒪_0^* : 𝒪_1^*] * q^{n-1}` for `n ≥ 1`. -/
theorem orderUnits_index_of_pos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    (orderUnits K L p n).index = (orderUnits K L p 1).index * Nat.card 𝓀[K] ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk
    · simp
    · rw [orderUnits_index_succ_of_pos hdim hp hk, ih hk,
        show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      ring

theorem finiteIndex_orderUnits (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) : (orderUnits K L p n).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [orderUnits_index_of_pos hdim hp hn]
    exact mul_ne_zero (orderUnits_one_index_pos hdim hp).ne'
      (pow_ne_zero _ (natCard_residueField_pos K).ne')

theorem finite_quotient_orderUnits (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (m n : ℕ) :
    Finite (orderUnits K L p m ⧸ (orderUnits K L p n).subgroupOf (orderUnits K L p m)) := by
  have hfin : (orderUnits K L p n).FiniteIndex := finiteIndex_orderUnits hdim hp n
  have hsub : ((orderUnits K L p n).subgroupOf (orderUnits K L p m)).FiniteIndex :=
    inferInstance
  exact Subgroup.finiteIndex_iff_finite_quotient.mp hsub

/-- **Proposition 7 (`valuesindices`), split case**: `[𝒪_0^* : 𝒪_n^*] = (q - 1) q^{n - 1}`
for `n ≥ 1`. -/
theorem orderUnits_index_of_split (hdim : Module.finrank K L = 2)
    (hsplit : Nonempty (L ≃ₐ[K] K × K)) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) :
    (orderUnits K L p n).index = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
  rw [orderUnits_index_of_pos hdim hp hn, orderUnits_one_index_of_split hdim hsplit hp]

/-- For `1 ≤ m ≤ n`, `[𝒪_m^* : 𝒪_n^*] = q^{n - m}`. -/
theorem relIndex_orderUnits_of_pos (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (orderUnits K L p n).relIndex (orderUnits K L p m) = Nat.card 𝓀[K] ^ (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  clear hmn
  induction d with
  | zero => simp [Subgroup.relIndex_self]
  | succ k ih =>
    rw [← add_assoc, ← Subgroup.relIndex_mul_relIndex (orderUnits K L p (m + k + 1))
      (orderUnits K L p (m + k)) (orderUnits K L p m) (orderUnits_succ_le p (m + k))
      (orderUnits_le_of_le p (by omega)), relIndex_orderUnits_succ hdim hp (by omega), ih,
      pow_succ']

/-- For `d < n`, `[𝒪_{n-d}^* : 𝒪_n^*] = q^d`. -/
theorem relIndex_orderUnits_sub_of_lt (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {d n : ℕ} (hdn : d < n) :
    (orderUnits K L p n).relIndex (orderUnits K L p (n - d)) = Nat.card 𝓀[K] ^ d := by
  rw [relIndex_orderUnits_of_pos hdim hp (by omega) (Nat.sub_le n d),
    show n - (n - d) = d by omega]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsReduced L] [Module.Finite K L] in
theorem relIndex_orderUnits_sub_self (p : 𝒪[K]) (n : ℕ) :
    (orderUnits K L p n).relIndex (orderUnits K L p (n - n)) = (orderUnits K L p n).index := by
  rw [Nat.sub_self, relIndex_orderUnits_zero]

end GeneralBaseAndHigher

section FieldHigherIndex

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- **Proposition 7 (`valuesindices`), unramified case**: `[𝒪_0^* : 𝒪_n^*] = (q + 1) q^{n - 1}`
for `n ≥ 1`. -/
theorem orderUnits_index_of_isUnramified (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    (orderUnits K L p n).index = (Nat.card 𝓀[K] + 1) * Nat.card 𝓀[K] ^ (n - 1) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  rw [orderUnits_index_of_pos hdim hp hn, orderUnits_one_index_of_isUnramified hdim hp]

/-- **Proposition 7 (`valuesindices`), totally ramified case**: `[𝒪_0^* : 𝒪_n^*] = q^n`
for `n ≥ 1`. -/
theorem orderUnits_index_of_isTotallyRamified (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) :
    (orderUnits K L p n).index = Nat.card 𝓀[K] ^ n := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  rw [orderUnits_index_of_pos hdim hp hn, orderUnits_one_index_of_isTotallyRamified hdim hram hp,
    ← pow_succ', Nat.sub_add_cancel hn]

end FieldHigherIndex

end UnitIndices

/-! ### 4. Multi-indices `I_d(n)`, unit products `u_α`, and Theorem 6 -/

universe u v

section MultiIndices

/-- Step index type at depth `k`: `ι₀` (`R_0(p)`) when `k = 0`, and `𝓀[K]` (`R(p)`) when
`k ≥ 1` (`dfn: def unit` / Definition 13). -/
@[expose] def StepSet (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ι₀ : Type u) : ℕ → Type u
  | 0 => ι₀
  | _ + 1 => 𝓀[K]

/-- **Definition 14 (`def: general multi index`)**: the set `I_d(n)` of unit multi-indices of
length `d` terminating at depth `n` (whose `i`-th entry has depth `i + (n - d) = (n - d) + i`). -/
abbrev UnitIndex (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ι₀ : Type u) (d n : ℕ) : Type u :=
  (i : Fin d) → StepSet K ι₀ ((i : ℕ) + (n - d))

private def stepSetCast {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ι₀ : Type u} {a b : ℕ} (h : a = b) :
    StepSet K ι₀ a ≃ StepSet K ι₀ b :=
  Equiv.cast (congrArg (StepSet K ι₀) h)

@[simp] private lemma stepSetCast_symm {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι₀ : Type u} {a b : ℕ} (h : a = b) :
    (stepSetCast (K := K) (ι₀ := ι₀) h).symm = stepSetCast h.symm := by
  subst h; rfl

@[simp] private lemma stepSetCast_stepSetCast {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι₀ : Type u} {a b c : ℕ} (h₁ : a = b)
    (h₂ : b = c) (x : StepSet K ι₀ a) :
    stepSetCast h₂ (stepSetCast h₁ x) = stepSetCast (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

@[simp] private lemma stepSetCast_rfl {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι₀ : Type u} {a : ℕ} (h : a = a)
    (x : StepSet K ι₀ a) :
    stepSetCast h x = x := by rfl

private lemma snoc_castSucc_eq {d n : ℕ} (hdn : d + 1 ≤ n) (i : Fin d) :
    (i.castSucc : ℕ) + (n - (d + 1)) = (i : ℕ) + (n - 1 - d) := by
  simp only [Fin.val_castSucc]; omega

private lemma snoc_last_eq {d n : ℕ} (hdn : d + 1 ≤ n) :
    (Fin.last d : ℕ) + (n - (d + 1)) = n - 1 := by
  simp only [Fin.val_last]; omega

private lemma cons_zero_eq (d n : ℕ) :
    ((0 : Fin (d + 1)) : ℕ) + (n - (d + 1)) = n - (d + 1) := by simp

private lemma cons_succ_eq {d n : ℕ} (hdn : d + 1 ≤ n) (j : Fin d) :
    (j.succ : ℕ) + (n - (d + 1)) = (j : ℕ) + (n - d) := by
  simp only [Fin.val_succ]; omega

private lemma lt_succ_eq {d n : ℕ} (hdn : d < n) (i : Fin d) :
    (i : ℕ) + (n - d) = (i : ℕ) + (n - d - 1) + 1 := by omega

private def stepSetToResidue {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ι₀ : Type u} {a b : ℕ} (h : a = b + 1) :
    StepSet K ι₀ a ≃ 𝓀[K] :=
  stepSetCast h

/-- Split a multi-index `α ∈ I_{d+1}(n)` (`d + 1 ≤ n`) into its prefix `α' ∈ I_d(n - 1)` and
final coordinate `α_{n-1} ∈ StepSet (n - 1)`. -/
def unitIndexSnocEquiv (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ι₀ : Type u) {d n : ℕ} (hdn : d + 1 ≤ n) :
    UnitIndex K ι₀ (d + 1) n ≃ UnitIndex K ι₀ d (n - 1) × StepSet K ι₀ (n - 1) where
  toFun α :=
    (fun i ↦ stepSetCast (snoc_castSucc_eq hdn i) (α i.castSucc),
      stepSetCast (snoc_last_eq hdn) (α (Fin.last d)))
  invFun p i := Fin.lastCases
    (stepSetCast (snoc_last_eq hdn).symm p.2)
    (fun j ↦ stepSetCast (snoc_castSucc_eq hdn j).symm (p.1 j)) i
  left_inv α := funext fun i ↦ by cases i using Fin.lastCases <;> simp
  right_inv p := Prod.ext (funext fun j ↦ by simp) (by simp)

/-- Split a multi-index `α ∈ I_{d+1}(n)` (`d + 1 ≤ n`) into its initial coordinate
`α_{n-(d+1)} ∈ StepSet (n - (d + 1))` and suffix `α_tail ∈ I_d(n)`. -/
def unitIndexConsEquiv (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ι₀ : Type u) {d n : ℕ} (hdn : d + 1 ≤ n) :
    UnitIndex K ι₀ (d + 1) n ≃ StepSet K ι₀ (n - (d + 1)) × UnitIndex K ι₀ d n where
  toFun α :=
    (stepSetCast (cons_zero_eq d n) (α 0),
      fun j ↦ stepSetCast (cons_succ_eq hdn j) (α j.succ))
  invFun p i := Fin.cases
    (stepSetCast (cons_zero_eq d n).symm p.1)
    (fun j ↦ stepSetCast (cons_succ_eq hdn j).symm (p.2 j)) i
  left_inv α := funext fun i ↦ by
    cases i using Fin.cases with
    | zero =>
      change stepSetCast (cons_zero_eq d n).symm (stepSetCast (cons_zero_eq d n) (α 0)) = α 0
      simp only [stepSetCast_stepSetCast, stepSetCast_rfl]
    | succ j =>
      change stepSetCast (cons_succ_eq hdn j).symm
        (stepSetCast (cons_succ_eq hdn j) (α j.succ)) = α j.succ
      simp only [stepSetCast_stepSetCast, stepSetCast_rfl]
  right_inv p := Prod.ext
    (by
      change stepSetCast (cons_zero_eq d n) (stepSetCast (cons_zero_eq d n).symm p.1) = p.1
      simp only [stepSetCast_stepSetCast, stepSetCast_rfl])
    (funext fun j ↦ by
      change stepSetCast (cons_succ_eq hdn j)
        (stepSetCast (cons_succ_eq hdn j).symm (p.2 j)) = p.2 j
      simp only [stepSetCast_stepSetCast, stepSetCast_rfl])

/-- For `d < n`, every index `i + (n - d)` is positive, so `UnitIndex K ι₀ d n ≃ (Fin d → 𝓀[K])`.
-/
def unitIndexEquivOfLt (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ι₀ : Type u) {d n : ℕ} (hdn : d < n) :
    UnitIndex K ι₀ d n ≃ (Fin d → 𝓀[K]) where
  toFun α i := stepSetToResidue (lt_succ_eq hdn i) (α i)
  invFun f i := (stepSetToResidue (lt_succ_eq hdn i)).symm (f i)
  left_inv α := funext fun i ↦ (stepSetToResidue (lt_succ_eq hdn i)).symm_apply_apply (α i)
  right_inv f := funext fun i ↦ (stepSetToResidue (lt_succ_eq hdn i)).apply_symm_apply (f i)

/-- When `ι₀ = 𝓀[K]` (e.g. the totally ramified case), `StepSet K 𝓀[K] k ≃ 𝓀[K]` at every
depth `k`. -/
def stepSetResidueFieldEquiv (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : (k : ℕ) → StepSet K 𝓀[K] k ≃ 𝓀[K]
  | 0 => Equiv.refl _
  | _ + 1 => Equiv.refl _

@[simp] theorem stepSetResidueFieldEquiv_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (t : 𝓀[K]) :
    stepSetResidueFieldEquiv K 0 t = t := by rfl

@[simp] theorem stepSetResidueFieldEquiv_succ (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (k : ℕ) (t : 𝓀[K]) :
    stepSetResidueFieldEquiv K (k + 1) t = t := by rfl

section StepAndProduct

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type v} [CommRing L] [IsReduced L] [Algebra K L]
  [Module.Finite K L]

/-- The single-step unit representative `u_t^{(k)} ∈ 𝒪_k^*`, equal to `rep0 t` at `k = 0` and
`unitStepPos` (`1 + residueRep(t) p^k Δ`) at `k ≥ 1`. -/
def stepRep (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) : (k : ℕ) → StepSet K ι₀ k → orderUnits K L p k
  | 0, t => rep0 t
  | k + 1, t => unitStepPos hdim hp (Nat.succ_pos k) hΔ t

@[simp] theorem stepRep_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (t : ι₀) :
    stepRep hdim hp hΔ rep0 0 t = rep0 t := by rfl

@[simp] theorem stepRep_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (k : ℕ) (t : 𝓀[K]) :
    stepRep hdim hp hΔ rep0 (k + 1) t = unitStepPos hdim hp (Nat.succ_pos k) hΔ t := by rfl

private lemma coe_stepRep_cast (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {a b : ℕ} (h : a = b) (t : StepSet K ι₀ a) :
    ((stepRep hdim hp hΔ rep0 b (stepSetCast h t) : orderUnits K L p b) :
        (integralClosure 𝒪[K] L)ˣ) =
      ((stepRep hdim hp hΔ rep0 a t : orderUnits K L p a) : (integralClosure 𝒪[K] L)ˣ) := by
  subst h; rfl

/-- **Equation (`eq: def unit`)**: the product `u_α = u_{α_{n-d}}^{(n-d)} ⋯ u_{α_{n-1}}^{(n-1)}`
associated to a multi-index `α ∈ I_d(n)`, valued in `𝒪_{n-d}^*`. -/
def unitOfIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (d n : ℕ) (α : UnitIndex K ι₀ d n) :
    orderUnits K L p (n - d) :=
  ∏ i : Fin d, Subgroup.inclusion (orderUnits_le_of_le p (Nat.le_add_left (n - d) (i : ℕ)))
    (stepRep hdim hp hΔ rep0 ((i : ℕ) + (n - d)) (α i))

@[simp] theorem unitOfIndex_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (n : ℕ) (α : UnitIndex K ι₀ 0 n) :
    unitOfIndex hdim hp hΔ rep0 0 n α = 1 := by
  simp [unitOfIndex]

theorem coe_unitOfIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (d n : ℕ) (α : UnitIndex K ι₀ d n) :
    ((unitOfIndex hdim hp hΔ rep0 d n α : orderUnits K L p (n - d)) :
        (integralClosure 𝒪[K] L)ˣ) =
      ∏ i : Fin d, ((stepRep hdim hp hΔ rep0 ((i : ℕ) + (n - d)) (α i) :
        orderUnits K L p ((i : ℕ) + (n - d))) : (integralClosure 𝒪[K] L)ˣ) := by
  change (orderUnits K L p (n - d)).subtype (unitOfIndex hdim hp hΔ rep0 d n α) = _
  dsimp only [unitOfIndex]
  rw [map_prod]
  simp [Subgroup.coe_inclusion]

/-- Prefix factorization `u_α = u_{α'} * u_{α_{n-1}}^{(n-1)}` in `𝒪_{n - (d + 1)}^*`. -/
theorem unitOfIndex_snoc (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {d n : ℕ} (hdn : d + 1 ≤ n)
    (α : UnitIndex K ι₀ (d + 1) n) :
    unitOfIndex hdim hp hΔ rep0 (d + 1) n α =
      Subgroup.inclusion (orderUnits_le_of_le p (by omega))
          (unitOfIndex hdim hp hΔ rep0 d (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).1) *
        Subgroup.inclusion (orderUnits_le_of_le p (by omega))
          (stepRep hdim hp hΔ rep0 (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).2) := by
  apply Subtype.ext
  change ((unitOfIndex hdim hp hΔ rep0 (d + 1) n α : orderUnits K L p (n - (d + 1))) :
      (integralClosure 𝒪[K] L)ˣ) =
    ((Subgroup.inclusion (orderUnits_le_of_le p (by omega))
        (unitOfIndex hdim hp hΔ rep0 d (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).1) *
      Subgroup.inclusion (orderUnits_le_of_le p (by omega))
        (stepRep hdim hp hΔ rep0 (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).2) :
      orderUnits K L p (n - (d + 1))) : (integralClosure 𝒪[K] L)ˣ)
  rw [Subgroup.coe_mul, Subgroup.coe_inclusion, Subgroup.coe_inclusion, coe_unitOfIndex,
    coe_unitOfIndex, Fin.prod_univ_castSucc]
  dsimp only [unitIndexSnocEquiv]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (coe_stepRep_cast hdim hp hΔ rep0 _ (α j.castSucc)).symm
  · exact (coe_stepRep_cast hdim hp hΔ rep0 _ (α (Fin.last d))).symm

/-- Suffix factorization `u_α = u_{α_{n-(d+1)}}^{(n-(d+1))} * u_{α_tail}` in
`𝒪_{n - (d + 1)}^*`. -/
theorem unitOfIndex_cons (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {d n : ℕ} (hdn : d + 1 ≤ n)
    (α : UnitIndex K ι₀ (d + 1) n) :
    unitOfIndex hdim hp hΔ rep0 (d + 1) n α =
      stepRep hdim hp hΔ rep0 (n - (d + 1)) (unitIndexConsEquiv K ι₀ hdn α).1 *
        Subgroup.inclusion (orderUnits_le_of_le p (by omega))
          (unitOfIndex hdim hp hΔ rep0 d n (unitIndexConsEquiv K ι₀ hdn α).2) := by
  apply Subtype.ext
  change ((unitOfIndex hdim hp hΔ rep0 (d + 1) n α : orderUnits K L p (n - (d + 1))) :
      (integralClosure 𝒪[K] L)ˣ) =
    ((stepRep hdim hp hΔ rep0 (n - (d + 1)) (unitIndexConsEquiv K ι₀ hdn α).1 *
      Subgroup.inclusion (orderUnits_le_of_le p (by omega))
        (unitOfIndex hdim hp hΔ rep0 d n (unitIndexConsEquiv K ι₀ hdn α).2) :
      orderUnits K L p (n - (d + 1))) : (integralClosure 𝒪[K] L)ˣ)
  rw [Subgroup.coe_mul, Subgroup.coe_inclusion, coe_unitOfIndex, coe_unitOfIndex,
    Fin.prod_univ_succ]
  dsimp only [unitIndexConsEquiv]
  congr 1
  · exact (coe_stepRep_cast hdim hp hΔ rep0 _ (α 0)).symm
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (coe_stepRep_cast hdim hp hΔ rep0 _ (α j.succ)).symm

theorem coe_unitOfIndex_of_lt (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {d n : ℕ} (hdn : d < n)
    (α : UnitIndex K ι₀ d n) :
    ((unitOfIndex hdim hp hΔ rep0 d n α : orderUnits K L p (n - d)) :
        (integralClosure 𝒪[K] L)ˣ) =
      ∏ i : Fin d, ((unitStepPos hdim hp (by omega : 1 ≤ (i : ℕ) + (n - d)) hΔ
        (unitIndexEquivOfLt K ι₀ hdn α i) : orderUnits K L p ((i : ℕ) + (n - d))) :
        (integralClosure 𝒪[K] L)ˣ) := by
  rw [coe_unitOfIndex]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast := (coe_stepRep_cast hdim hp hΔ rep0 (lt_succ_eq hdn i) (α i)).symm
  rw [hcast]
  change ((stepRep hdim hp hΔ rep0 ((i : ℕ) + (n - d - 1) + 1)
      (unitIndexEquivOfLt K ι₀ hdn α i) : orderUnits K L p _) : (integralClosure 𝒪[K] L)ˣ) = _
  rw [stepRep_succ]
  apply Units.ext; apply Subtype.ext
  simp [show (i : ℕ) + (n - d - 1) + 1 = (i : ℕ) + (n - d) by omega]

/-- **Theorem 6 (`thm: unit representatives low`)**: for `0 ≤ d ≤ n` and any bijection `rep0` onto
`𝒪_0^* / 𝒪_1^*`, `{u_α | α ∈ I_d(n)}` is a complete set of coset representatives of
`𝒪_{n-d}^* / 𝒪_n^*`. -/
theorem bijective_quotient_unitOfIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)))) :
    ∀ {d n : ℕ}, d ≤ n → Function.Bijective (fun α : UnitIndex K ι₀ d n ↦
      (QuotientGroup.mk (unitOfIndex hdim hp hΔ rep0 d n α) :
        orderUnits K L p (n - d) ⧸ (orderUnits K L p n).subgroupOf (orderUnits K L p (n - d))))
  | 0, n, _ => by
    refine ⟨fun α β _ ↦ funext fun i ↦ Fin.elim0 i, fun q ↦ ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    dsimp only
    rw [unitOfIndex_zero, QuotientGroup.eq, Subgroup.mem_subgroupOf, inv_one, one_mul]
    simp [Nat.sub_zero]
  | d + 1, n, hdn => by
    have ih := bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 (d := d) (n := n - 1)
      (by omega)
    have hstep : Function.Bijective (fun t : StepSet K ι₀ (n - 1) ↦
        (QuotientGroup.mk (stepRep hdim hp hΔ rep0 (n - 1) t) :
          orderUnits K L p (n - 1) ⧸
            (orderUnits K L p n).subgroupOf (orderUnits K L p (n - 1)))) := by
      cases hn1 : n - 1 with
      | zero =>
        rw [show n = 1 by omega]
        exact hrep0
      | succ k =>
        rw [show n = (k + 1) + 1 by omega]
        exact bijective_quotient_unitStepPos hdim hp (Nat.succ_pos k) hΔ
    constructor
    · intro α β h
      have h' : (unitOfIndex hdim hp hΔ rep0 (d + 1) n α)⁻¹ *
          unitOfIndex hdim hp hΔ rep0 (d + 1) n β ∈
          (orderUnits K L p n).subgroupOf (orderUnits K L p (n - (d + 1))) :=
        QuotientGroup.eq.mp h
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h'
      have h_mod_n1 : (unitOfIndex hdim hp hΔ rep0 d (n - 1)
            (unitIndexSnocEquiv K ι₀ hdn α).1)⁻¹ *
          unitOfIndex hdim hp hΔ rep0 d (n - 1) (unitIndexSnocEquiv K ι₀ hdn β).1 ∈
          (orderUnits K L p (n - 1)).subgroupOf (orderUnits K L p (n - 1 - d)) := by
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        let uα' := unitOfIndex hdim hp hΔ rep0 d (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).1
        let uβ' := unitOfIndex hdim hp hΔ rep0 d (n - 1) (unitIndexSnocEquiv K ι₀ hdn β).1
        let sα := stepRep hdim hp hΔ rep0 (n - 1) (unitIndexSnocEquiv K ι₀ hdn α).2
        let sβ := stepRep hdim hp hΔ rep0 (n - 1) (unitIndexSnocEquiv K ι₀ hdn β).2
        have hsnocα := congrArg (fun z : orderUnits K L p (n - (d + 1)) ↦
          (z : (integralClosure 𝒪[K] L)ˣ)) (unitOfIndex_snoc hdim hp hΔ rep0 hdn α)
        have hsnocβ := congrArg (fun z : orderUnits K L p (n - (d + 1)) ↦
          (z : (integralClosure 𝒪[K] L)ˣ)) (unitOfIndex_snoc hdim hp hΔ rep0 hdn β)
        simp only [Subgroup.coe_mul, Subgroup.coe_inclusion] at hsnocα hsnocβ
        have h'n1 : ((unitOfIndex hdim hp hΔ rep0 (d + 1) n α : orderUnits K L p _) :
              (integralClosure 𝒪[K] L)ˣ)⁻¹ *
            ((unitOfIndex hdim hp hΔ rep0 (d + 1) n β : orderUnits K L p _) :
              (integralClosure 𝒪[K] L)ˣ) ∈ orderUnits K L p (n - 1) :=
          orderUnits_le_of_le p (Nat.sub_le n 1) h'
        rw [hsnocα, hsnocβ] at h'n1
        have hprod : ((uα' : orderUnits K L p (n - 1 - d)) : (integralClosure 𝒪[K] L)ˣ)⁻¹ *
            (uβ' : (integralClosure 𝒪[K] L)ˣ) =
          (sα : (integralClosure 𝒪[K] L)ˣ) *
            (((((uα' : (integralClosure 𝒪[K] L)ˣ) * (sα : (integralClosure 𝒪[K] L)ˣ))⁻¹ *
                ((uβ' : (integralClosure 𝒪[K] L)ˣ) * (sβ : (integralClosure 𝒪[K] L)ˣ)))) *
              (sβ : (integralClosure 𝒪[K] L)ˣ)⁻¹) := by
          simp only [mul_inv_rev]; group
        rw [hprod]
        exact (orderUnits K L p (n - 1)).mul_mem sα.2
          ((orderUnits K L p (n - 1)).mul_mem h'n1 ((orderUnits K L p (n - 1)).inv_mem sβ.2))
      have hpref : (unitIndexSnocEquiv K ι₀ hdn α).1 = (unitIndexSnocEquiv K ι₀ hdn β).1 :=
        ih.1 (QuotientGroup.eq.mpr h_mod_n1)
      have hlast_mod : (stepRep hdim hp hΔ rep0 (n - 1)
            (unitIndexSnocEquiv K ι₀ hdn α).2)⁻¹ *
          stepRep hdim hp hΔ rep0 (n - 1) (unitIndexSnocEquiv K ι₀ hdn β).2 ∈
          (orderUnits K L p n).subgroupOf (orderUnits K L p (n - 1)) := by
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        have hsnocα := congrArg (fun z : orderUnits K L p (n - (d + 1)) ↦
          (z : (integralClosure 𝒪[K] L)ˣ)) (unitOfIndex_snoc hdim hp hΔ rep0 hdn α)
        have hsnocβ := congrArg (fun z : orderUnits K L p (n - (d + 1)) ↦
          (z : (integralClosure 𝒪[K] L)ˣ)) (unitOfIndex_snoc hdim hp hΔ rep0 hdn β)
        simp only [Subgroup.coe_mul, Subgroup.coe_inclusion] at hsnocα hsnocβ
        rw [hsnocα, hsnocβ, hpref] at h'
        simpa only [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] using h'
      have hlast : (unitIndexSnocEquiv K ι₀ hdn α).2 = (unitIndexSnocEquiv K ι₀ hdn β).2 :=
        hstep.1 (QuotientGroup.eq.mpr hlast_mod)
      exact (unitIndexSnocEquiv K ι₀ hdn).injective (Prod.ext hpref hlast)
    · intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨α', hα'⟩ := ih.2 (QuotientGroup.mk ⟨x.1, orderUnits_le_of_le p (by omega) x.2⟩)
      have hrem_mem : ((unitOfIndex hdim hp hΔ rep0 d (n - 1) α' : orderUnits K L p _).1)⁻¹ *
          x.1 ∈ orderUnits K L p (n - 1) := by
        have hq' := QuotientGroup.eq.mp hα'
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq'
        exact hq'
      let r : orderUnits K L p (n - 1) :=
        ⟨((unitOfIndex hdim hp hΔ rep0 d (n - 1) α' : orderUnits K L p _).1)⁻¹ * x.1, hrem_mem⟩
      obtain ⟨t, ht⟩ := hstep.2 (QuotientGroup.mk r)
      refine ⟨(unitIndexSnocEquiv K ι₀ hdn).symm (α', t), QuotientGroup.eq.mpr ?_⟩
      rw [unitOfIndex_snoc hdim hp hΔ rep0 hdn, Equiv.apply_symm_apply,
        Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul,
        Subgroup.coe_inclusion, Subgroup.coe_inclusion]
      have hqt := QuotientGroup.eq.mp ht
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hqt
      simpa only [r, mul_inv_rev, mul_assoc] using hqt

/-- Equivalence `UnitIndex K ι₀ d n ≃ 𝒪_{n-d}^* / 𝒪_n^*` from Theorem 6. -/
def unitOfIndexEquiv (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {d n : ℕ} (hdn : d ≤ n) :
    UnitIndex K ι₀ d n ≃
      (orderUnits K L p (n - d) ⧸ (orderUnits K L p n).subgroupOf (orderUnits K L p (n - d))) :=
  Equiv.ofBijective _ (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hdn)

theorem natCard_unitIndex (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {d n : ℕ} (hdn : d ≤ n) :
    Nat.card (UnitIndex K ι₀ d n) = (orderUnits K L p n).relIndex (orderUnits K L p (n - d)) :=
  Nat.card_congr (unitOfIndexEquiv hdim hp hΔ rep0 hrep0 hdn)

end StepAndProduct

section DefaultStepZero

/-- Default step-0 index set `R_0(p)` of size `[𝒪_0^* : 𝒪_1^*]` (lifted to `K`'s universe). -/
abbrev DefaultStepZero (K : Type u) (L : Type v) [Field K] [ValuativeRel K]
    [CommRing L] [Algebra K L] (p : 𝒪[K]) :=
  ULift.{u} (Fin (orderUnits K L p 1).index)

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type v} [CommRing L] [IsReduced L] [Algebra K L]
  [Module.Finite K L]

/-- A fixed choice of coset representatives `u_t^{(0)}` of `𝒪_0^* / 𝒪_1^*` indexed by
`DefaultStepZero K L p`. -/
def defaultStepZeroRep (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) :
    DefaultStepZero K L p → orderUnits K L p 0 :=
  have : Finite (orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)) :=
    finite_quotient_orderUnits hdim hp 0 1
  let hcard : Nat.card (orderUnits K L p 0 ⧸
      (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)) = (orderUnits K L p 1).index := by
    rw [← relIndex_orderUnits_zero p 1, Subgroup.relIndex, Subgroup.index]
  let e := Equiv.ulift.trans (Finite.equivFinOfCardEq hcard).symm
  fun t ↦ Quotient.out (e t)

theorem bijective_quotient_defaultStepZeroRep (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) :
    Function.Bijective (fun t : DefaultStepZero K L p ↦
      (QuotientGroup.mk (defaultStepZeroRep hdim hp t) :
        orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))) := by
  have : Finite (orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)) :=
    finite_quotient_orderUnits hdim hp 0 1
  let hcard : Nat.card (orderUnits K L p 0 ⧸
      (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)) = (orderUnits K L p 1).index := by
    rw [← relIndex_orderUnits_zero p 1, Subgroup.relIndex, Subgroup.index]
  let e := Equiv.ulift.trans (Finite.equivFinOfCardEq hcard).symm
  have hfun : (fun t : DefaultStepZero K L p ↦
      (QuotientGroup.mk (defaultStepZeroRep hdim hp t) :
        orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))) = e :=
    funext fun t ↦ Quotient.out_eq' (e t)
  rw [hfun]
  exact e.bijective

end DefaultStepZero

end MultiIndices

end Papers.arxiv_2601_08365

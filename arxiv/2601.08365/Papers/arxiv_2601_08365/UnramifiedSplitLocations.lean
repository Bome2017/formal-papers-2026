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

public import Papers.arxiv_2601_08365.BuildingDictionary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Unramified and Split Ideal Locations in the Bruhat–Tits Tree

Formalizes Sections 5.3 and 5.4 (`L1533–1726`) of Malors Espinosa and Zander Karaganis,
*Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard Lean axioms.

* **General unit-action equivalence (Theorem 10 core)**: `mulLeftGL_unit_mainOrderVertex_eq_iff`
  and `unramified_orderUnits_vertex_bij` hold for any 2-dimensional reduced `K`-algebra `L` and
  arbitrary monogenic generator `Δ` (including residue characteristic `2`), together with the
  regular-tree branch-sphere complement formula `branchSphere_compl_ncard`.
* **Unramified case (Section 5.3)**: `unramified_stepPos_matrix_of_sq`,
  `unramified_unit_fixes_zero`, `unramified_unitOfIndex_fixes_zero`,
  `unramified_high_list_unit_vertices` (Proposition 15),
  `unramified_unit_vertices_pairwise_distinct` (Theorem 10),
  `unramified_low_ideal_vertices_eq_branch` (Theorem 11, together with `d = 0` and `d = n` layer
  completeness), and `unramified_idealVertex_mem_layer_iff` (Theorem 12), all valid for
  arbitrary `Δ` without assuming `Δ^2 ∈ 𝒪[K]` or `IsUnit (2 : 𝒪[K])`.
* **Split case (Section 5.4)**: `split_unit_fixes_orders_and_apt` (all 4 parts),
  `split_ideal_eq_unit_mul_apt` (Proposition 17, high and low forms),
  `split_high_and_low_locations` (fiber-by-fiber and total bijection from
  `UnitIndex K ι₀ n n × ℤ` onto `(splitBuildingBT e hp).layer n` plus low-ideal branch
  characterization), and `split_idealVertex_mem_layer_iff`.

## Source correspondence

Corresponds to Proposition `\label{prop: unramhigh list of unit vertices}`, equation
`\eqref{matrixActionUnramified}`, Proposition `\label{prop: unramunit action in the building}`,
Theorem `\label{thm: unramvertices at distance n}`, Theorem `\label{thm: low ideals UNRAM}`,
Theorem `\label{thm: Ideals Unram Case}`, Proposition `\label{prop: unit action split case}`,
Proposition 19 (`L1676`), Theorem `\label{thm: location of ideals split case}`, and Theorem
`\label{thm: Ideals split Case}` of `arXiv:2601.08365v1`.

## Formalization Notes

None (the unramified theorems are proved for arbitrary monogenic generators `Δ` rather than
assuming `Δ = √ε`, avoiding the dyadic failure of Proposition 14).
-/

public section
noncomputable section

open Matrix SimpleGraph ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace Papers.arxiv_2601_08365

universe u v

/-! ### 1. General unit-action equivalence and branch-sphere counting -/

section GeneralUnitAction

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma scalar_smul_latticeVertex {K : Type*} [Field K] [ValuativeRel K] (c : Kˣ)
    (v : BruhatTits.LatticeVertex 𝒪[K] K 2) : GeneralLinearGroup.scalar (Fin 2) c • v = v := by
  obtain ⟨L₀, rfl⟩ := BruhatTits.LatticeVertex.mk_surjective v
  rw [BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.mk_scalar_smul]

private lemma isUnit_of_ideal_eq_span {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) {α : mainOrder K L p n} (hα : I.ideal = Ideal.span {α}) :
    IsUnit (α : L) := by
  obtain ⟨a, haI, ha⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp
    I.finite_quotient
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα ▸ haI)
  rw [hc, Subalgebra.coe_mul] at ha; exact isUnit_of_mul_isUnit_left ha

private lemma idealVertex_eq_pow_mul_unit {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α₀ : mainOrder K L p n}
    (hα₀ : I.ideal = Ideal.span {α₀}) (d : ℕ) (g : Lˣ)
    (hfac : (α₀ : L) = algebraMap 𝒪[K] L (p ^ d) * (g : L)) :
    idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ g • mainOrderVertex hp n := by
  have hα₀u := isUnit_of_ideal_eq_span hdim hp I hα₀
  let c : Kˣ := (isUnit_coe_of_irreducible hp).unit ^ d
  have hc : (c : K) = (p : K) ^ d :=
    (Units.val_pow_eq_pow_val _ d).trans (congrArg (· ^ d) (IsUnit.unit_spec _))
  have hunit_eq : hα₀u.unit = Units.map (algebraMap K L : K →* L) c * g := Units.ext <| by
    rw [IsUnit.unit_spec, hfac, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, hc,
      algMap_int_eq, SubmonoidClass.coe_pow, map_pow]
  rw [idealVertex_eq_smul hdim hΔ hp I hpr hα₀ hα₀u, hunit_eq, map_mul, mul_smul,
    mulLeftGL_algebraMap, scalar_smul_latticeVertex]

private lemma exists_principal_pow_mul_unit {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n d : ℕ} (g : Lˣ)
    (hz_mem : algebraMap 𝒪[K] L (p ^ d) * (g : L) ∈ mainOrder K L p n) :
    ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) (z₀ : mainOrder K L p n),
      I.ideal = Ideal.span {z₀} ∧ (z₀ : L) = algebraMap 𝒪[K] L (p ^ d) * (g : L) ∧
        idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ g • mainOrderVertex hp n := by
  let z₀ : mainOrder K L p n := ⟨algebraMap 𝒪[K] L (p ^ d) * (g : L), hz_mem⟩
  have hz_unit : IsUnit (z₀ : L) :=
    ((Ne.isUnit (coe_ne_zero (pow_ne_zero d hp.ne_zero))).map (algebraMap K L)).mul g.isUnit
  let I : RankTwoIdeal K L p n :=
    ⟨Ideal.span {z₀}, (finite_quotient_iff_exists_isUnit hdim hp.ne_zero _).mpr
      ⟨z₀, Ideal.subset_span rfl, hz_unit⟩⟩
  have hpr : I.ideal.IsPrincipal := ⟨⟨z₀, rfl⟩⟩
  exact ⟨I, hpr, z₀, rfl, rfl, idealVertex_eq_pow_mul_unit hdim hΔ hp I hpr rfl d g rfl⟩

private lemma unit_mem_mainOrder_sub_of_pow_mul_mem {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {d n : ℕ}
    (hdn : d < n) (u : (integralClosure 𝒪[K] L)ˣ)
    (hmem : algebraMap 𝒪[K] L (p ^ d) * (u.1 : L) ∈ mainOrder K L p n) :
    u ∈ orderUnits K L p (n - d) := by
  have hp' : (algebraMap 𝒪[K] L p) ^ n =
      algebraMap 𝒪[K] L (p ^ d) * algebraMap 𝒪[K] L (p ^ (n - d)) := by
    rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_of_le hdn.le]
  obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp hmem
  let w : integralClosure 𝒪[K] L :=
    u.1 - algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ (n - d)) * ⟨y, hy⟩
  have haw : algebraMap 𝒪[K] L a = algebraMap 𝒪[K] L (p ^ d) * (w : L) := by
    change algebraMap 𝒪[K] L a =
      algebraMap 𝒪[K] L (p ^ d) * ((u.1 : L) - algebraMap 𝒪[K] L (p ^ (n - d)) * y)
    rw [mul_sub, hxy, show algebraMap 𝒪[K] L (p ^ d) * (algebraMap 𝒪[K] L (p ^ (n - d)) * y) =
      algebraMap 𝒪[K] L p ^ n * y by rw [← mul_assoc, hp']]
    ring
  have hnorm : a ^ 2 = p ^ (2 * d) * integralNorm hdim w := Subtype.ext (by
    have hn := congrArg (Algebra.norm K) haw
    rw [algMap_int_eq, algMap_int_eq, Algebra.norm_algebraMap, map_mul,
      Algebra.norm_algebraMap, hdim, ← coe_integralNorm hdim w] at hn
    push_cast; rw [hn, SubmonoidClass.coe_pow, ← pow_mul, mul_comm d 2])
  have hdvd : p ^ d ∣ a := by
    by_cases ha0 : a = 0
    · exact ha0 ▸ dvd_zero _
    · obtain ⟨r, v, ha_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hp
      have hdr := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
        ((v.isUnit.pow 2).dvd_mul_left.mp ⟨integralNorm hdim w, (by
          rw [ha_eq, mul_pow, ← pow_mul, mul_comm r 2] :
          (v : 𝒪[K]) ^ 2 * p ^ (2 * r) = a ^ 2).trans hnorm⟩)
      exact ⟨v * p ^ (r - d), by
        rw [ha_eq, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
  obtain ⟨b, rfl⟩ := hdvd
  have hu_mem : (u.1 : L) ∈ mainOrder K L p (n - d) := by
    refine mem_mainOrder_iff.mpr ⟨b, y, hy, ((Ne.isUnit (coe_ne_zero (pow_ne_zero d
      hp.ne_zero))).map (algebraMap K L)).mul_left_cancel ?_⟩
    rw [← algMap_int_eq (p ^ d), hxy, mul_add, hp', map_mul (algebraMap 𝒪[K] L) (p ^ d) b,
      mul_assoc]
    simp only [map_pow]
  exact (mem_orderUnits_iff_of_pos hdim hp (by omega)).mpr hu_mem

private lemma mem_mainOrder_of_mulLeftGL_smul_eq {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (g : Lˣ)
    (hg : mulLeftGL hdim hΔ g • latticeOrderFullRank hp (n : ℤ) =
      latticeOrderFullRank hp (n : ℤ)) : (g : L) ∈ mainOrder K L p n := by
  have hv : (ambientBasis hdim hΔ).equivFun (g : L) ∈
      mulLeftGL hdim hΔ g • latticeOrderFullRank hp (n : ℤ) := by
    rw [mulLeftGL_smul_latticeOrderFullRank hdim hΔ hp, LinearEquiv.symm_apply_apply,
      Submodule.mem_map]
    refine ⟨1, ?_, by change (g : L) * 1 = (g : L); rw [mul_one]⟩
    rw [latticeOrder_natCast_eq_mainOrder hdim p hΔ n]; exact (mainOrder K L p n).one_mem
  rw [hg, mem_latticeOrderFullRank_iff hdim hΔ hp, LinearEquiv.symm_apply_apply,
    latticeOrder_natCast_eq_mainOrder hdim p hΔ n] at hv
  exact hv

private lemma mem_integerRing_of_algMap_mem_integralClosure {K L : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L]
    [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2) {k : K}
    (hk : algebraMap K L k ∈ integralClosure 𝒪[K] L) : k ∈ 𝒪[K] := by
  have hk2 : k ^ 2 ∈ 𝒪[K] := by
    have hn := norm_mem_integerRing_of_mem_integralClosure hdim hk
    rwa [Algebra.norm_algebraMap, hdim] at hn
  exact (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K)) k).mp
    ⟨Polynomial.X ^ 2 - Polynomial.C ⟨k ^ 2, hk2⟩, by monicity!, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self _⟩

section EqIff

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- A unit `u ∈ 𝒪_L^*` fixes `[𝒪_n]` under `mulLeftGL` if and only if `u ∈ 𝒪_n^*`. -/
theorem mulLeftGL_unit_mainOrderVertex_eq_self_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (u : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp n =
      mainOrderVertex hp n ↔ u ∈ orderUnits K L p n := by
  refine ⟨fun h ↦ ?_, fun hu ↦ mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl hu⟩
  rw [mainOrderVertex_def, latticeOrderVertex_def, BruhatTits.LatticeVertex.smul_mk,
    BruhatTits.LatticeVertex.mk_eq_mk_iff, BruhatTits.homothetic_def] at h
  obtain ⟨c, hc⟩ := h
  let cL : Lˣ := Units.map (algebraMap K L : K →* L) c
  let g : Lˣ := cL * integralClosureUnitHom K L u
  have hg_fix : mulLeftGL hdim hΔ g • latticeOrderFullRank hp (n : ℤ) =
      latticeOrderFullRank hp (n : ℤ) := by
    rw [show g = cL * integralClosureUnitHom K L u from rfl, map_mul, mul_smul,
      mulLeftGL_algebraMap]; exact hc
  have hg_mem := mem_mainOrder_of_mulLeftGL_smul_eq hdim hΔ hp n g hg_fix
  have hg_inv_mem := mem_mainOrder_of_mulLeftGL_smul_eq hdim hΔ hp n g⁻¹
    (by rw [map_inv, inv_smul_eq_iff]; exact hg_fix.symm)
  have hcL : (cL : L) = algebraMap K L (c : K) := rfl
  have hcL_inv : ((cL⁻¹ : Lˣ) : L) = algebraMap K L ((c⁻¹ : Kˣ) : K) := rfl
  have hg_val : (g : L) = algebraMap K L (c : K) * (u.1 : L) := by
    change ((cL * integralClosureUnitHom K L u : Lˣ) : L) = _
    rw [Units.val_mul, hcL, coe_integralClosureUnitHom]
  have hg_inv_val : ((g⁻¹ : Lˣ) : L) =
      ((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) * algebraMap K L ((c⁻¹ : Kˣ) : K) := by
    change (((cL * integralClosureUnitHom K L u)⁻¹ : Lˣ) : L) = _
    rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv (integralClosureUnitHom K L) u,
      coe_integralClosureUnitHom, hcL_inv]
  have hc_mem : (c : K) ∈ 𝒪[K] := by
    refine mem_integerRing_of_algMap_mem_integralClosure hdim ?_
    have h1 : algebraMap K L (c : K) =
        (g : L) * (((u⁻¹ : (integralClosure 𝒪[K] L)ˣ) : integralClosure 𝒪[K] L) : L) := by
      rw [hg_val, mul_assoc, ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Subalgebra.coe_one, mul_one]
    exact h1 ▸ (integralClosure 𝒪[K] L).mul_mem
      (mainOrder_le_integralClosure p n hg_mem) (u⁻¹).1.2
  have hcinv_mem : ((c⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
    refine mem_integerRing_of_algMap_mem_integralClosure hdim ?_
    have h1 : algebraMap K L ((c⁻¹ : Kˣ) : K) =
        ((g⁻¹ : Lˣ) : L) * ((u : integralClosure 𝒪[K] L) : L) := by
      rw [hg_inv_val, mul_right_comm, ← Subalgebra.coe_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Subalgebra.coe_one, one_mul]
    exact h1 ▸ (integralClosure 𝒪[K] L).mul_mem
      (mainOrder_le_integralClosure p n hg_inv_mem) u.1.2
  let cO : 𝒪[K]ˣ := ⟨⟨(c : K), hc_mem⟩, ⟨((c⁻¹ : Kˣ) : K), hcinv_mem⟩,
    Subtype.ext c.mul_inv, Subtype.ext c.inv_mul⟩
  refine mem_orderUnits_iff.mpr ⟨?_, ?_⟩
  · have hu_eq : (u.1 : L) = algebraMap 𝒪[K] L (cO⁻¹ : 𝒪[K]ˣ) * (g : L) := by
      have hcinv : ((cO⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = ⟨((c⁻¹ : Kˣ) : K), hcinv_mem⟩ := rfl
      rw [hcinv, hg_val, ← mul_assoc, algMap_int_eq, ← map_mul,
        show ((c⁻¹ : Kˣ) : K) * (c : K) = 1 from c.inv_mul, map_one, one_mul]
    exact hu_eq ▸ (mainOrder K L p n).mul_mem ((mainOrder K L p n).algebraMap_mem _) hg_mem
  · have huinv_eq : ((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) =
        algebraMap 𝒪[K] L (cO : 𝒪[K]ˣ) * ((g⁻¹ : Lˣ) : L) := by
      have hcval : (cO : 𝒪[K]) = ⟨(c : K), hc_mem⟩ := rfl
      rw [hcval, hg_inv_val, mul_comm ((u⁻¹ : _).1 : L), ← mul_assoc, algMap_int_eq, ← map_mul,
        show (c : K) * ((c⁻¹ : Kˣ) : K) = 1 from c.mul_inv, map_one, one_mul]
    exact huinv_eq ▸ (mainOrder K L p n).mul_mem ((mainOrder K L p n).algebraMap_mem _) hg_inv_mem

/-- **Theorem 10 core**: for any 2-dimensional
reduced `K`-algebra `L` and arbitrary monogenic generator `Δ`, two units `u₁, u₂ ∈ 𝒪_L^*` send
`[𝒪_n]` to the same vertex if and only if `u₁⁻¹ * u₂ ∈ 𝒪_n^*`. -/
theorem mulLeftGL_unit_mainOrderVertex_eq_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (u₁ u₂ : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
      u₁⁻¹ * u₂ ∈ orderUnits K L p n := by
  have h : mulLeftGL hdim hΔ (integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (u₁⁻¹ * u₂)) • mainOrderVertex hp n =
        mainOrderVertex hp n := by
    rw [map_mul, map_inv, map_mul, map_inv, mul_smul, eq_comm, inv_smul_eq_iff, eq_comm]
  exact h.trans (mulLeftGL_unit_mainOrderVertex_eq_self_iff hdim hΔ hp n (u₁⁻¹ * u₂))

/-- For `d ≤ n` and any complete set of coset representatives `rep0` of `𝒪_0^* / 𝒪_1^*`, the
map `α ↦ mulLeftGL ... (u_α) • [𝒪_n]` on `UnitIndex K ι₀ d n` is injective. -/
theorem unramified_orderUnits_vertex_bij (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {d n : ℕ} (hdn : d ≤ n) :
    Function.Injective (fun α : UnitIndex K ι₀ d n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n) := by
  intro α β h
  rw [mulLeftGL_unit_mainOrderVertex_eq_iff] at h
  exact (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hdn).1
    (by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      exact h)

end EqIff

section BranchHelpers

private lemma branchSphere_compl_ncard {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : 𝒪[K]} (hp : Irreducible p)
    {r₀ r₁ : BruhatTits.LatticeVertex 𝒪[K] K 2} (hadj : BruhatTits.IsAdjacent p r₀ r₁)
    {k : ℕ} (hk : 1 ≤ k) :
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
        {x | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k ∧
      {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
        {x | G.dist r₀ x = k ∧ ∀ w : G.Walk r₀ x, w.IsPath → r₁ ∉ w.support} ∧
      {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1}.Finite ∧
      {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1}.ncard = (Nat.card 𝓀[K]) ^ k := by
  classical
  let _ := btLocallyFinite hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hTree := btVertexGraph_isTree hp
  have hReg := btVertexGraph_isRegularOfDegree hp
  have hadjG : G.Adj r₀ r₁ := (BruhatTits.vertexGraph_adj_iff _).mpr hadj
  have hdist_cases : ∀ x : BruhatTits.LatticeVertex 𝒪[K] K 2,
      G.dist r₀ x = G.dist r₁ x + 1 ∨ G.dist r₁ x = G.dist r₀ x + 1 := fun x ↦ by
    simpa only [SimpleGraph.dist_comm] using hTree.dist_eq_dist_add_one_of_adj x hadjG
  have hset1 : {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
      {x | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_branchSphere_iff, not_and]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, fun _ h ↦ by omega⟩, fun ⟨hx0, hnot⟩ ↦ ⟨hx0, ?_⟩⟩
    rcases hdist_cases x with h | h
    · have := hnot hx0; omega
    · rw [← hx0]; exact h
  have hset2 : {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
      {x | G.dist r₀ x = k ∧ ∀ w : G.Walk r₀ x, w.IsPath → r₁ ∉ w.support} := by
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hx1⟩; refine ⟨hx0, fun w hw hmem ↦ ?_⟩
      have hsp := isTree_dist_eq_add_of_mem_support hTree hw hmem
      change G.dist r₀ x = G.dist r₀ r₁ + G.dist r₁ x at hsp
      rw [dist_eq_one_iff_adj.mpr hadjG] at hsp; omega
    · rintro ⟨hx0, hfor⟩; refine ⟨hx0, ?_⟩
      rcases hdist_cases x with h | h
      · exfalso; obtain ⟨w, hw, _⟩ := hTree.connected.exists_path_of_dist r₀ x
        apply hfor w hw
        change r₁ ∈ w.support
        rw [isTree_mem_support_iff_dist_eq_add hTree hw]
        change G.dist r₀ x = G.dist r₀ r₁ + G.dist r₁ x
        rw [dist_eq_one_iff_adj.mpr hadjG]; omega
      · rw [← hx0]; exact h
  have hSph_fin : {x | G.dist r₀ x = k}.Finite :=
    ((unramifiedBuildingBT hp).finite_dist_le r₀ k).subset fun _ hx ↦ le_of_eq hx
  have hsub : branchSphere G r₀ r₁ k ⊆ {x | G.dist r₀ x = k} :=
    fun _ hx ↦ (mem_branchSphere_iff G r₀ r₁ k _).mp hx |>.1
  have hncard : {x | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1}.ncard = (Nat.card 𝓀[K]) ^ k := by
    rw [hset1, Set.ncard_sdiff hsub (hSph_fin.subset hsub), sphere_ncard hTree hReg r₀ hk,
      branchSphere_ncard hTree hReg hadjG hk]
    have hpow : (Nat.card 𝓀[K] + 1) * Nat.card 𝓀[K] ^ (k - 1) - Nat.card 𝓀[K] ^ (k - 1) =
        Nat.card 𝓀[K] * Nat.card 𝓀[K] ^ (k - 1) := by rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [hpow, ← pow_succ', Nat.sub_add_cancel hk]
  exact ⟨hset1, hset2, hSph_fin.subset fun _ hx ↦ hx.1, hncard⟩

end BranchHelpers

end GeneralUnitAction

/-! ### 2. The unramified case (Section 5.3) -/

section UnramifiedCase

section GeneralReducedUnramified

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- Matrix representation `\eqref{matrixActionUnramified}` of `u_t^{(m)} = 1 + t p^m Δ` under
`(Δ : L)^2 = algebraMap 𝒪[K] L ε`. Isolated from Theorems 10–12 so that all building-location
results remain valid for arbitrary monogenic `Δ` including residue characteristic `2`. -/
theorem unramified_stepPos_matrix_of_sq (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ε : 𝒪[K]}
    (hΔsq : (Δ : L) ^ 2 = algebraMap 𝒪[K] L ε) {p : 𝒪[K]} (hp : Irreducible p) {m : ℕ}
    (hm : 1 ≤ m) (t : 𝓀[K]) :
    (mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitStepPos hdim hp hm hΔ t).1) :
        Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![(1 : K), (residueRep K t : K) * (p : K) ^ m * (ε : K)],
        ![(residueRep K t : K) * (p : K) ^ m, 1]] := by
  let g := integralClosureUnitHom K L (unitStepPos hdim hp hm hΔ t).1
  have hg_coe : (g : L) = 1 + algebraMap K L ((residueRep K t : K) * (p : K) ^ m) * (Δ : L) := by
    dsimp [g]; rw [coe_integralClosureUnitHom, coe_unitStepPos, algMap_int_eq, algMap_int_eq,
      map_mul, map_pow, mul_assoc]
  have he0 : (ambientBasis hdim hΔ).equivFun (1 : L) = ![1, 0] := by
    simpa using equivFun_ambientBasis_pair hdim hΔ 1 0
  have he1 : (ambientBasis hdim hΔ).equivFun (Δ : L) = ![0, 1] := by
    simpa using equivFun_ambientBasis_pair hdim hΔ 0 1
  have hcol0 : (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] =
      ![1, (residueRep K t : K) * (p : K) ^ m] := by
    have hm0 := mulLeftGL_mulVec hdim hΔ g 1; rw [he0] at hm0
    rw [hm0, mul_one, hg_coe, show (1 : L) + algebraMap K L ((residueRep K t : K) *
        (p : K) ^ m) * (Δ : L) = algebraMap K L 1 + algebraMap K L ((residueRep K t : K) *
        (p : K) ^ m) * (Δ : L) by rw [map_one], equivFun_ambientBasis_pair]
  have hcol1 : (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K) *ᵥ ![0, 1] =
      ![(residueRep K t : K) * (p : K) ^ m * (ε : K), 1] := by
    have hm1 := mulLeftGL_mulVec hdim hΔ g (Δ : L); rw [he1] at hm1
    rw [hm1, hg_coe, add_mul, one_mul, mul_assoc, ← sq, hΔsq, algMap_int_eq, ← map_mul,
      add_comm (Δ : L), show (algebraMap K L ((residueRep K t : K) * (p : K) ^ m * (ε : K)) +
        (Δ : L)) = algebraMap K L ((residueRep K t : K) * (p : K) ^ m * (ε : K)) +
          algebraMap K L 1 * (Δ : L) by simp, equivFun_ambientBasis_pair]
  ext i j; rw [Matrix.of_apply]; fin_cases i <;> fin_cases j
  · simpa [Matrix.mulVec, dotProduct] using congrFun hcol0 0
  · simpa [Matrix.mulVec, dotProduct] using congrFun hcol1 0
  · simpa [Matrix.mulVec, dotProduct] using congrFun hcol0 1
  · simpa [Matrix.mulVec, dotProduct] using congrFun hcol1 1

/-- **Proposition (`\label{prop: unramunit action in the building}`, general unit)**: every
unit `u : (integralClosure 𝒪[K] L)ˣ` stabilizes `mainOrderVertex hp 0`. -/
theorem unramified_unit_fixes_zero (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p)
    (u : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp 0 =
      mainOrderVertex hp 0 :=
  mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl
    (orderUnits_zero (K := K) (L := L) p ▸ Subgroup.mem_top u)

/-- **Proposition (`\label{prop: unramunit action in the building}`, multi-index form)**: every
multi-index unit `u_α` fixes `mainOrderVertex hp 0`. -/
theorem unramified_unitOfIndex_fixes_zero (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) (d n : ℕ)
    (α : UnitIndex K ι₀ d n) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp 0 =
      mainOrderVertex hp 0 :=
  unramified_unit_fixes_zero hdim hΔ hp (unitOfIndex hdim hp hΔ rep0 d n α).1

theorem unramified_unitOfIndex_fixes_mainOrderVertex (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) {d n k : ℕ}
    (hk : k ≤ n - d) (α : UnitIndex K ι₀ d n) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp k =
      mainOrderVertex hp k :=
  mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp hk (unitOfIndex hdim hp hΔ rep0 d n α).2

/-- **Proposition 15**: any family of coset
representatives of `𝒪_0^* / 𝒪_n^*` maps to pairwise distinct vertices under `u ↦ u • [𝒪_n]`. -/
theorem unramified_high_list_unit_vertices (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {ι : Type*} (u : ι → (integralClosure 𝒪[K] L)ˣ)
    (hu : Function.Injective (fun i ↦
      (QuotientGroup.mk (u i) : (integralClosure 𝒪[K] L)ˣ ⧸ orderUnits K L p n))) :
    Function.Injective (fun i ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (u i)) • mainOrderVertex hp n) := fun _ _ h ↦
  hu (QuotientGroup.eq.mpr ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mp h))

/-- **Theorem 10, equivalence form**: for
`u₁, u₂ ∈ 𝒪_{n-d}^*`, `u₁ • [𝒪_n] = u₂ • [𝒪_n]` iff `u₁⁻¹ * u₂ ∈ 𝒪_n^*`. -/
theorem unramified_unit_mainOrderVertex_eq_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (d n : ℕ) (u₁ u₂ : orderUnits K L p (n - d)) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u₁.1) • mainOrderVertex hp n =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂.1) • mainOrderVertex hp n ↔
      u₁.1⁻¹ * u₂.1 ∈ orderUnits K L p n :=
  mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n u₁.1 u₂.1

/-- **Theorem 10, pairwise distinctness**:
any set of coset representatives of `𝒪_{n-d}^* / 𝒪_n^*` maps injectively to
Bruhat–Tits vertices via `u ↦ u • [𝒪_n]`. -/
theorem unramified_unit_vertices_pairwise_distinct (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (d n : ℕ) {ι : Type*} (u : ι → orderUnits K L p (n - d))
    (hu : Function.Injective (fun i ↦ (QuotientGroup.mk (u i) :
      orderUnits K L p (n - d) ⧸ (orderUnits K L p n).subgroupOf (orderUnits K L p (n - d))))) :
    Function.Injective (fun i ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (u i).1) •
        mainOrderVertex hp n) := fun _ _ h ↦
  hu (QuotientGroup.eq.mpr ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mp h))

/-- **Theorem 11**: for `1 ≤ d < n` and any complete set of
coset representatives `rep0` of `𝒪_0^* / 𝒪_1^*`, `{u_α • [𝒪_n] | α ∈ I_d(n)}` equals the set
of vertices at distance `d` from `[𝒪_{n-d}]` avoiding `[𝒪_{n-d-1}]`. -/
theorem unramified_low_ideal_vertices_eq_branch (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {d n : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let S := Set.range (fun α : UnitIndex K ι₀ d n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n)
    S = {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
        G.dist (mainOrderVertex hp (n - d - 1)) v = d + 1} ∧
      S = {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
        ∀ w : G.Walk (mainOrderVertex hp (n - d)) v, w.IsPath →
          mainOrderVertex hp (n - d - 1) ∉ w.support} := by
  intro G S
  have hadj : BruhatTits.IsAdjacent p (mainOrderVertex hp (n - d))
      (mainOrderVertex hp (n - d - 1)) := by
    have hsucc := isAdjacent_mainOrderVertex_succ hp (n - d - 1)
    rw [Nat.sub_add_cancel (by omega)] at hsucc
    exact BruhatTits.IsAdjacent.symm (isUnit_coe_of_irreducible hp) hsucc
  obtain ⟨-, hset2, hfin, hncard⟩ := branchSphere_compl_ncard hp hadj hd1
  have hsub : S ⊆ {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
      G.dist (mainOrderVertex hp (n - d - 1)) v = d + 1} := by
    rintro v ⟨α, rfl⟩
    let g := mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1)
    have hfix0 : g • mainOrderVertex hp (n - d) = mainOrderVertex hp (n - d) :=
      mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl (unitOfIndex hdim hp hΔ rep0 d n α).2
    have hfix1 : g • mainOrderVertex hp (n - d - 1) = mainOrderVertex hp (n - d - 1) :=
      mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp (Nat.sub_le _ _)
        (unitOfIndex hdim hp hΔ rep0 d n α).2
    refine ⟨?_, ?_⟩
    · nth_rw 1 [← hfix0]; rw [BruhatTits.dist_smul, dist_mainOrderVertex,
        Nat.dist_eq_sub_of_le (Nat.sub_le n d)]; omega
    · nth_rw 1 [← hfix1]; rw [BruhatTits.dist_smul, dist_mainOrderVertex,
        Nat.dist_eq_sub_of_le (by omega)]; omega
  let f : UnitIndex K ι₀ d n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
      mainOrderVertex hp n
  have hinj : Function.Injective f :=
    unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 hdn.le
  have _ : Finite (UnitIndex K ι₀ d n) :=
    Finite.of_equiv (Fin d → 𝓀[K]) (unitIndexEquivOfLt K ι₀ hdn).symm
  have hS_card : S.ncard = (Nat.card 𝓀[K]) ^ d := by
    change (Set.range f).ncard = _
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective f hinj),
      natCard_unitIndex hdim hp hΔ rep0 hrep0 hdn.le, relIndex_orderUnits_sub_of_lt hdim hp hdn]
  have hEq : S = {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
      G.dist (mainOrderVertex hp (n - d - 1)) v = d + 1} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hS_card, hncard]) hfin
  exact ⟨hEq, hEq.trans hset2⟩

/-- Degenerate `d = 0` case of Theorem 11: `{u_α • [𝒪_n] | α ∈ I_0(n)} = {[𝒪_n]}`. -/
theorem unramified_unitOfIndex_range_zero (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) (n : ℕ) :
    Set.range (fun α : UnitIndex K ι₀ 0 n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 0 n α).1) •
        mainOrderVertex hp n) = {mainOrderVertex hp n} := by
  ext v; simp only [Set.mem_range, Set.mem_singleton_iff, unitOfIndex_zero, Subgroup.coe_one,
    map_one, one_smul]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩

end GeneralReducedUnramified

section UnramifiedFieldLocations

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [TauCeti.IsUnramified K L]

private lemma unramified_ideal_generator_decomp {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α₀ : mainOrder K L p n}
    (hα₀ : I.ideal = Ideal.span {α₀}) :
    ∃ (u : (integralClosure 𝒪[K] L)ˣ),
      (α₀ : L) = algebraMap 𝒪[K] L (p ^ nonsplitIdealType I hpr) * (u.1 : L) := by
  let eL := TauCeti.integerRingEquivIntegralClosure K L
  obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hα₀
  let α_ic : integralClosure 𝒪[K] L := ⟨(α₀ : L), mainOrder_le_integralClosure p n α₀.2⟩
  have hneL : (eL.symm α_ic : 𝒪[L]) ≠ 0 := fun h ↦
    hα0 (eL.symm.injective (Subtype.ext (by simpa using h)))
  have hpL : Irreducible (algebraMap 𝒪[K] 𝒪[L] p) :=
    TauCeti.IsUnramified.irreducible_algebraMap hp
  obtain ⟨k, uL, hpow⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hneL hpL
  have hk : k = nonsplitIdealType I hpr := Nat.cast_injective (R := ℕ∞) (by
    rw [htype, nonsplitElemType_coe_eq_addVal]
    exact (IsDiscreteValuationRing.addVal_def (eL.symm α_ic) uL hpL k hpow).symm)
  let u : (integralClosure 𝒪[K] L)ˣ := Units.map eL.toMonoidHom uL
  refine ⟨u, ?_⟩
  have hpow' := congrArg (fun t : 𝒪[L] ↦ ((eL t : integralClosure 𝒪[K] L) : L)) hpow
  have huL_coe : ((eL (uL : 𝒪[L]) : integralClosure 𝒪[K] L) : L) = (u.1 : L) := rfl
  have hp_coe : ((eL (algebraMap 𝒪[K] 𝒪[L] p ^ k) : integralClosure 𝒪[K] L) : L) =
      algebraMap 𝒪[K] L (p ^ k) := by rw [← map_pow (algebraMap 𝒪[K] 𝒪[L]), eL.commutes]; rfl
  rw [eL.apply_symm_apply, map_mul eL, Subalgebra.coe_mul, huL_coe, hp_coe, hk] at hpow'
  rw [hpow', mul_comm]

/-- Every principal rank-2 ideal `I` of `𝒪_n` (in particular, every high ideal) in an
unramified quadratic extension is represented by `u_α • [𝒪_n]` for a unique `α ∈ I_n(n)`. -/
theorem unramified_high_ideal_eq_unitOfIndex (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    ∃! α : UnitIndex K ι₀ n n,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n := by
  obtain ⟨α₀, hα₀⟩ := hpr.principal
  obtain ⟨u, hu⟩ := unramified_ideal_generator_decomp hp I hpr hα₀
  let u₀ : orderUnits K L p (n - n) :=
    ⟨u, by rw [Nat.sub_self, orderUnits_zero]; exact Subgroup.mem_top u⟩
  obtain ⟨α, hα⟩ := (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 le_rfl).2
    (QuotientGroup.mk u₀)
  have hu_coset : (unitOfIndex hdim hp hΔ rep0 n n α).1⁻¹ * u ∈ orderUnits K L p n := by
    have hq := QuotientGroup.eq.mp hα
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  have hvert : idealVertex hdim hΔ hp I hpr =
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n := by
    rw [idealVertex_eq_pow_mul_unit hdim hΔ hp I hpr hα₀ _ (integralClosureUnitHom K L u)
      (by rw [coe_integralClosureUnitHom]; exact hu)]
    exact ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hu_coset).symm
  exact ⟨α, hvert, fun β hβ ↦
    (unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 le_rfl) (hβ.symm.trans hvert)⟩

/-- Every principal rank-2 ideal `I` of `𝒪_n` of low type `d = nonsplitIdealType I hpr < n`
in an unramified quadratic extension is represented by `u_α • [𝒪_n]` for a unique
`α ∈ I_d(n)`. -/
theorem unramified_low_ideal_eq_unitOfIndex (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {d n : ℕ} (hdn : d < n) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal)
    (htype : nonsplitIdealType I hpr = d) :
    ∃! α : UnitIndex K ι₀ d n,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          mainOrderVertex hp n := by
  obtain ⟨α₀, hα₀⟩ := hpr.principal
  obtain ⟨u, hu⟩ := unramified_ideal_generator_decomp hp I hpr hα₀
  rw [htype] at hu
  have hu_ord := unit_mem_mainOrder_sub_of_pow_mul_mem hdim hp hdn u (hu ▸ α₀.2)
  obtain ⟨α, hα⟩ := (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hdn.le).2
    (QuotientGroup.mk ⟨u, hu_ord⟩)
  have hu_coset : (unitOfIndex hdim hp hΔ rep0 d n α).1⁻¹ * u ∈ orderUnits K L p n := by
    have hq := QuotientGroup.eq.mp hα
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  have hvert : idealVertex hdim hΔ hp I hpr =
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n := by
    rw [idealVertex_eq_pow_mul_unit hdim hΔ hp I hpr hα₀ d (integralClosureUnitHom K L u)
      (by rw [coe_integralClosureUnitHom]; exact hu)]
    exact ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hu_coset).symm
  exact ⟨α, hvert, fun β hβ ↦
    (unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 hdn.le) (hβ.symm.trans hvert)⟩

/-- Conversely, for `d < n` and any `α ∈ I_d(n)`, the vertex `u_α • [𝒪_n]` is realized by a
principal rank-2 ideal `I` of `𝒪_n` of low type `d`. -/
theorem unramified_exists_low_ideal_of_unitOfIndex (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) {d n : ℕ} (hdn : d < n)
    (α : UnitIndex K ι₀ d n) :
    ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      nonsplitIdealType I hpr = d ∧
        idealVertex hdim hΔ hp I hpr =
          mulLeftGL hdim hΔ
              (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
            mainOrderVertex hp n := by
  let u := unitOfIndex hdim hp hΔ rep0 d n α
  obtain ⟨a, y, hy, hu_eq⟩ := mem_mainOrder_iff.mp (mem_orderUnits_iff.mp u.2).1
  have hu_eq' : (u.1.1 : L) = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ (n - d) * y := hu_eq
  have hz_mem : algebraMap 𝒪[K] L (p ^ d) * (integralClosureUnitHom K L u.1 : L) ∈
      mainOrder K L p n := by
    refine mem_mainOrder_iff.mpr ⟨p ^ d * a, y, hy, ?_⟩
    have hpn : p ^ n = p ^ d * p ^ (n - d) := by rw [← pow_add, Nat.add_sub_of_le hdn.le]
    rw [coe_integralClosureUnitHom, hu_eq', ← map_pow (algebraMap 𝒪[K] L) p (n - d),
      ← map_pow (algebraMap 𝒪[K] L) p n, hpn, map_mul, mul_add, ← mul_assoc, ← map_mul,
      ← map_mul]
  obtain ⟨I, hpr, z₀, hz₀_span, hz₀_coe, hvert⟩ :=
    exists_principal_pow_mul_unit hdim hΔ hp (integralClosureUnitHom K L u.1) hz_mem
  refine ⟨I, hpr, ?_, hvert⟩
  obtain ⟨hz₀0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hz₀_span
  have hz_ic : (⟨(z₀ : L), mainOrder_le_integralClosure p n z₀.2⟩ : integralClosure 𝒪[K] L) =
      u.1.1 * algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ d) := Subtype.ext <| by
    rw [hz₀_coe, coe_integralClosureUnitHom, Subalgebra.coe_mul, mul_comm]; rfl
  have hpd0 : p ^ d ≠ 0 := pow_ne_zero d hp.ne_zero
  have hpd_ic0 : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ d) ≠ 0 := fun h ↦
    hpd0 (Subtype.ext ((algebraMap K L).injective (by
      simpa [algMap_int_eq] using congrArg Subtype.val h)))
  have hadd : WithTop.untop (IsDiscreteValuationRing.addVal 𝒪[K] (p ^ d))
      (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hpd0) = d := Nat.cast_injective
    (R := ℕ∞) ((WithTop.coe_untop _ _).trans (IsDiscreteValuationRing.addVal_def (p ^ d) 1 hp d
      (by simp)))
  refine htype.trans ((nonsplitElemType_congr hz_ic hz₀0
    (mul_ne_zero u.1.isUnit.ne_zero hpd_ic0)).trans ?_)
  rw [nonsplitElemType_unit_mul u.1 hpd_ic0, nonsplitElemType_algebraMap hpd0 hpd_ic0,
    TauCeti.IsUnramified.ramificationIndex_eq_one, one_mul, hadd]

/-- **Proposition 15 / Theorem 11 at `d = n`**: `{u_α • [𝒪_n] | α ∈ I_n(n)}` equals the entire
layer `(unramifiedBuildingBT hp).layer n`, and `α ↦ u_α • [𝒪_n]` is a bijection onto it. -/
theorem unramified_unitOfIndex_range_eq_layer (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)))) (n : ℕ) :
    Set.BijOn (fun α : UnitIndex K ι₀ n n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n) Set.univ ((unramifiedBuildingBT hp).layer n) ∧
      Set.range (fun α : UnitIndex K ι₀ n n ↦
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n) = (unramifiedBuildingBT hp).layer n := by
  let B := unramifiedBuildingBT hp
  let f : UnitIndex K ι₀ n n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
      mainOrderVertex hp n
  have hinj : Function.Injective f :=
    unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 le_rfl
  have hrange : Set.range f = B.layer n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show B.layer 0 = {mainOrderVertex hp 0} by
          simp [B, ImpactedBuilding.layer_zero, unramifiedBuildingBT_basin]]
      exact unramified_unitOfIndex_range_zero hdim hΔ hp rep0 0
    · let _ := btLocallyFinite hp
      have hsub : Set.range f ⊆ B.layer n := by
        rintro _ ⟨α, rfl⟩
        rw [ImpactedBuilding.mem_layer_iff_height_eq, B.height_eq_dist_basinProj]
        have hproj : B.basinProj (f α) = mainOrderVertex hp 0 := by
          have hmem := B.basinProj_mem (f α)
          rwa [show B.basin = {mainOrderVertex hp 0} from unramifiedBuildingBT_basin hp,
            Set.mem_singleton_iff] at hmem
        rw [hproj, show f α = mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n from rfl]
        nth_rw 1 [← unramified_unitOfIndex_fixes_zero hdim hΔ hp rep0 n n α]
        rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_zero_right]
      have hLfin : (B.layer n).Finite :=
        B.finite_layer (by rw [unramifiedBuildingBT_basin]; exact Set.finite_singleton _) n
      have hLcard : (B.layer n).ncard = (Nat.card 𝓀[K] + 1) * Nat.card 𝓀[K] ^ (n - 1) := by
        have hh : B.height (mainOrderVertex hp n) = n := by
          rw [show mainOrderVertex hp n = (unramifiedWayOutBT hp).vertex n by simp,
            (unramifiedWayOutBT hp).height_vertex n]
        have hne : mainOrderVertex hp n ≠ mainOrderVertex hp 0 := fun h ↦ by
          have := mainOrderVertex_injective hp h; omega
        have hc := unramified_ncard_layer (btVertexGraph_isTree hp)
          (btVertexGraph_isRegularOfDegree hp)
          (le_trans (by decide) (two_le_natCard_residueField K)) hne
        rw [← unramifiedBuildingBT_eq hp] at hc
        change (B.layer (B.height (mainOrderVertex hp n))).ncard = _ at hc; rwa [hh] at hc
      have _ : Finite (UnitIndex K ι₀ n n) :=
        (unitOfIndexEquiv hdim hp hΔ rep0 hrep0 le_rfl).finite_iff.mpr
          (finite_quotient_orderUnits hdim hp (n - n) n)
      have hScard : (Set.range f).ncard = (Nat.card 𝓀[K] + 1) * Nat.card 𝓀[K] ^ (n - 1) := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective f hinj),
          natCard_unitIndex hdim hp hΔ rep0 hrep0 le_rfl, relIndex_orderUnits_sub_self,
          orderUnits_index_of_isUnramified hdim hp hn]
      exact Set.eq_of_subset_of_ncard_le hsub (by rw [hScard, hLcard]) hLfin
  refine ⟨⟨fun α _ ↦ hrange ▸ Set.mem_range_self α, fun _ _ _ _ h ↦ hinj h, fun v hv ↦ ?_⟩,
    hrange⟩
  rw [← hrange] at hv; obtain ⟨α, rfl⟩ := hv; exact ⟨α, Set.mem_univ α, rfl⟩

/-- **Theorem 12**: in an unramified quadratic extension
`L/K` (for any monogenic generator `Δ`, including residue characteristic `2`), a vertex `v` lies
in `(unramifiedBuildingBT hp).layer n` if and only if `v = idealVertex hdim hΔ hp I hpr` for some
principal rank-2 ideal `I` of `mainOrder K L p n`. -/
theorem unramified_idealVertex_mem_layer_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (unramifiedBuildingBT hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v := by
  let B := unramifiedBuildingBT hp
  constructor
  · intro hv
    let rep0 := defaultStepZeroRep hdim hp
    let hrep0 := bijective_quotient_defaultStepZeroRep hdim hp
    obtain ⟨-, hrange⟩ := unramified_unitOfIndex_range_eq_layer hdim hΔ hp rep0 hrep0 n
    rw [← hrange] at hv; obtain ⟨α, rfl⟩ := hv
    let u := (unitOfIndex hdim hp hΔ rep0 n n α).1
    have hz_mem : algebraMap 𝒪[K] L (p ^ n) * (integralClosureUnitHom K L u : L) ∈
        mainOrder K L p n := mem_mainOrder_iff.mpr ⟨0, (u.1 : L), u.1.2, by simp [map_pow]⟩
    obtain ⟨I, hpr, -, -, -, hvert⟩ :=
      exists_principal_pow_mul_unit hdim hΔ hp (integralClosureUnitHom K L u) hz_mem
    exact ⟨I, hpr, hvert⟩
  · rintro ⟨I, hpr, rfl⟩
    obtain ⟨α₀, hα₀⟩ := hpr.principal
    obtain ⟨u, hu⟩ := unramified_ideal_generator_decomp hp I hpr hα₀
    rw [idealVertex_eq_pow_mul_unit hdim hΔ hp I hpr hα₀ _ (integralClosureUnitHom K L u)
        (by rw [coe_integralClosureUnitHom]; exact hu),
      ImpactedBuilding.mem_layer_iff_height_eq, B.height_eq_dist_basinProj]
    have hproj : B.basinProj (mulLeftGL hdim hΔ (integralClosureUnitHom K L u) •
        mainOrderVertex hp n) = mainOrderVertex hp 0 := by
      have hmem := B.basinProj_mem (mulLeftGL hdim hΔ (integralClosureUnitHom K L u) •
        mainOrderVertex hp n)
      rwa [show B.basin = {mainOrderVertex hp 0} from unramifiedBuildingBT_basin hp,
        Set.mem_singleton_iff] at hmem
    rw [hproj]; nth_rw 1 [← unramified_unit_fixes_zero hdim hΔ hp u]
    rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_zero_right]

end UnramifiedFieldLocations

end UnramifiedCase

/-! ### 3. The split case (Section 5.4) -/

section SplitCase

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private abbrev spEquiv (e : L ≃ₐ[K] K × K) :
    integralClosure 𝒪[K] L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
  (e.restrictScalars 𝒪[K]).mapIntegralClosure.trans (integralClosureProdEquiv K)

omit [IsReduced L] [Module.Finite K L] in
private lemma spEquiv_eq (e : L ≃ₐ[K] K × K) (x : integralClosure 𝒪[K] L) :
    e (x : L) = (((spEquiv e x).1 : K), ((spEquiv e x).2 : K)) := by
  have hc := coe_integralClosureProdEquiv_apply ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)
  rw [AlgEquiv.coe_mapIntegralClosure] at hc
  exact Prod.ext hc.1.symm hc.2.symm

omit [IsReduced L] [Module.Finite K L] in
private lemma coe_spEquiv_symm (e : L ≃ₐ[K] K × K) (a b : 𝒪[K]) :
    (((spEquiv e).symm (a, b) : integralClosure 𝒪[K] L) : L) = e.symm ((a : K), (b : K)) := by
  apply e.injective
  rw [e.apply_symm_apply, spEquiv_eq, (spEquiv e).apply_symm_apply]

/-- **Proposition, part 1**: every `u : 𝒪_L^*` fixes
`mainOrderVertex hp 0`. -/
theorem split_unit_fixes_mainOrderVertex_zero (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (u : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u) •
        mainOrderVertex hp 0 =
      mainOrderVertex hp 0 :=
  mulLeftGL_unit_fixes_mainOrderVertex hdim (splitDelta_adjoin_eq_top e hp) hp le_rfl
    (orderUnits_zero (K := K) (L := L) p ▸ Subgroup.mem_top u)

/-- **Proposition, `stepRep` specialization**: every
`stepRep ... n t` fixes `mainOrderVertex hp 0`. -/
theorem split_stepRep_fixes_mainOrderVertex_zero (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (n : ℕ) (t : StepSet K ι₀ n) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L
        (stepRep hdim hp (splitDelta_adjoin_eq_top e hp) rep0 n t).1) •
        mainOrderVertex hp 0 =
      mainOrderVertex hp 0 :=
  split_unit_fixes_mainOrderVertex_zero hdim e hp _

/-- **Proposition, part 2**: every `u_α`
(`α ∈ I_d(n)`, `d ≤ n`) fixes `mainOrderVertex hp k` for all `k ≤ n - d` (in particular
`k = n - d`). -/
theorem split_unitOfIndex_fixes_mainOrderVertex (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {d n k : ℕ} (hk : k ≤ n - d) (α : UnitIndex K ι₀ d n) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
        (integralClosureUnitHom K L
          (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).1) •
        mainOrderVertex hp k =
      mainOrderVertex hp k :=
  mulLeftGL_unit_fixes_mainOrderVertex hdim (splitDelta_adjoin_eq_top e hp) hp hk
    (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).2

/-- **Proposition, part 3**: every `u : 𝒪_L^*` fixes
every split apartment vertex `splitApt e hp m` (`m : ℤ`). -/
theorem split_unit_fixes_splitApt (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (u : (integralClosure 𝒪[K] L)ˣ) (m : ℤ) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u) •
        splitApt e hp m =
      splitApt e hp m := by
  rw [splitApt_def e hp m hdim, ← mul_smul, ← map_mul,
    mul_comm (integralClosureUnitHom K L u) (splitAptUnit e hp m), map_mul, mul_smul,
    split_unit_fixes_mainOrderVertex_zero hdim e hp u]

/-- **Proposition, part 4**: every `u_α`
(`α ∈ I_d(n)`) fixes every split apartment vertex `splitApt e hp m` (`m : ℤ`). -/
theorem split_unitOfIndex_fixes_splitApt (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) (d n : ℕ)
    (α : UnitIndex K ι₀ d n) (m : ℤ) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
        (integralClosureUnitHom K L
          (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).1) •
        splitApt e hp m =
      splitApt e hp m :=
  split_unit_fixes_splitApt hdim e hp
    (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).1 m

/-- **Proposition** (bundled 4-part statement):
`(1)` every `u : 𝒪_L^*` (in particular `stepRep`) fixes `[𝒪_0]`; `(2)` `u_α` (`α ∈ I_d(n)`) fixes
`[𝒪_k]` for `k ≤ n - d`; `(3)` every `u : 𝒪_L^*` fixes `[𝒪̃_m]` for all `m : ℤ`; `(4)` `u_α` fixes
`[𝒪̃_m]` for all `m : ℤ`. -/
theorem split_unit_fixes_orders_and_apt (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) :
    (∀ u : (integralClosure 𝒪[K] L)ˣ,
        mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u) •
          mainOrderVertex hp 0 = mainOrderVertex hp 0) ∧
      (∀ (d n k : ℕ) (_ : k ≤ n - d) (α : UnitIndex K ι₀ d n),
        mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
            (integralClosureUnitHom K L
              (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).1) •
          mainOrderVertex hp k = mainOrderVertex hp k) ∧
      (∀ (u : (integralClosure 𝒪[K] L)ˣ) (m : ℤ),
        mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u) •
          splitApt e hp m = splitApt e hp m) ∧
      (∀ (d n : ℕ) (α : UnitIndex K ι₀ d n) (m : ℤ),
        mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
            (integralClosureUnitHom K L
              (unitOfIndex hdim hp (splitDelta_adjoin_eq_top e hp) rep0 d n α).1) •
          splitApt e hp m = splitApt e hp m) :=
  ⟨split_unit_fixes_mainOrderVertex_zero hdim e hp,
    fun _ _ _ hk α ↦ split_unitOfIndex_fixes_mainOrderVertex hdim e hp rep0 hk α,
    split_unit_fixes_splitApt hdim e hp,
    fun d n α m ↦ split_unitOfIndex_fixes_splitApt hdim e hp rep0 d n α m⟩

private lemma splitBuildingBT_basinProj_unit_mul_apt (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (u : (integralClosure 𝒪[K] L)ˣ)
    (m : ℤ) (n : ℕ) :
    (splitBuildingBT e hp).basinProj
        (mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
          (integralClosureUnitHom K L u * splitAptUnit e hp m) • mainOrderVertex hp n) =
        splitApt e hp m ∧
      (splitBuildingBT e hp).height
        (mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
          (integralClosureUnitHom K L u * splitAptUnit e hp m) • mainOrderVertex hp n) = n ∧
      mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
          (integralClosureUnitHom K L u * splitAptUnit e hp m) • mainOrderVertex hp n ∈
        (splitBuildingBT e hp).layer n := by
  let B := splitBuildingBT e hp; let hΔ := splitDelta_adjoin_eq_top e hp
  let g := mulLeftGL hdim hΔ (integralClosureUnitHom K L u * splitAptUnit e hp m)
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hdist_apt : ∀ k : ℤ, G.dist (g • mainOrderVertex hp n) (splitApt e hp k) =
      n + (k - m).natAbs := fun k ↦ by
    have hk_eq : splitApt e hp k = g • splitApt e hp (k - m) := by
      dsimp [g]
      rw [splitApt_def e hp (k - m) hdim, ← mul_smul, ← map_mul,
        mul_assoc (integralClosureUnitHom K L u), ← splitAptUnit_add,
        show m + (k - m) = k by omega, map_mul, mul_smul, ← splitApt_def e hp k hdim,
        split_unit_fixes_splitApt hdim e hp u k]
    rw [hk_eq, BruhatTits.dist_smul]
    have hgate := B.dist_eq_dist_basinProj_add_dist (v := mainOrderVertex hp n)
      (u := splitApt e hp (k - m)) (by rw [splitBuildingBT_basin]; exact ⟨k - m, rfl⟩)
    have hproj0 : B.basinProj (mainOrderVertex hp n) = mainOrderVertex hp 0 := by
      simpa using (splitWayOutBT e hp).basinProj_vertex n
    have hh0 : B.height (mainOrderVertex hp n) = n := by
      simpa using (splitWayOutBT e hp).height_vertex n
    rw [← B.height_eq_dist_basinProj, hh0, hproj0, ← splitApt_zero e hp, dist_splitApt] at hgate
    rw [hgate, zero_sub, Int.natAbs_neg]
  have hproj : B.basinProj (g • mainOrderVertex hp n) = splitApt e hp m := by
    rw [B.basinProj_eq_iff]
    refine ⟨by rw [splitBuildingBT_basin]; exact ⟨m, rfl⟩, fun w hw ↦ ?_⟩
    rw [splitBuildingBT_basin] at hw; obtain ⟨k, rfl⟩ := hw
    rw [hdist_apt m, hdist_apt k]; omega
  have hh : B.height (g • mainOrderVertex hp n) = n := by
    rw [B.height_eq_dist_basinProj, hproj, hdist_apt m, sub_self, Int.natAbs_zero, add_zero]
  exact ⟨hproj, hh, B.mem_layer_iff_height_eq.mpr hh⟩

private lemma split_apt_mul_unit_inj_aux (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (u₁ u₂ : (integralClosure 𝒪[K] L)ˣ) (m : ℤ) (n : ℕ)
    (heq : mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
        (integralClosureUnitHom K L u₁ * splitAptUnit e hp m) • mainOrderVertex hp n =
      mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
        (integralClosureUnitHom K L u₂ * splitAptUnit e hp m) • mainOrderVertex hp n) :
    mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u₁) •
        mainOrderVertex hp n =
      mulLeftGL hdim (splitDelta_adjoin_eq_top e hp) (integralClosureUnitHom K L u₂) •
        mainOrderVertex hp n := by
  let hΔ := splitDelta_adjoin_eq_top e hp
  apply (MulAction.toPerm (mulLeftGL hdim hΔ (splitAptUnit e hp m))).injective
  simpa only [MulAction.toPerm_apply, ← mul_smul, ← map_mul, mul_comm (splitAptUnit e hp m)]
    using heq

/-- **Proposition 19 (`L1676`)**: in the split case, every principal rank-2 ideal `I` of `𝒪_n`
represents `u_α • (1, p^m) • [𝒪_n]` for a unique `(α, m) ∈ I_n(n) × ℤ` (with
`m = ω.2 - ω.1` where `ω = splitIdealType e I hpr`); furthermore, if `I` is a low ideal
(`ω.1 = ω.2 = d < n`), then `m = 0` and `idealVertex = u_β • [𝒪_n]` for a unique
`β ∈ I_d(n)`. -/
theorem split_ideal_eq_unit_mul_apt (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    let hΔ := splitDelta_adjoin_eq_top e hp
    (∃! am : UnitIndex K ι₀ n n × ℤ,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n am.1).1 *
              splitAptUnit e hp am.2) •
          mainOrderVertex hp n) ∧
      ((QuadType.split (splitIdealType e I hpr).1 (splitIdealType e I hpr).2).IsLow 1 n →
        let d := (splitIdealType e I hpr).1
        (splitIdealType e I hpr).2 = d ∧ d < n ∧
          ∃! β : UnitIndex K ι₀ d n,
            idealVertex hdim hΔ hp I hpr =
              mulLeftGL hdim hΔ
                  (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n β).1) •
                mainOrderVertex hp n) := by
  intro hΔ
  obtain ⟨α₀, hα₀⟩ := hpr.principal
  have hα₀u := isUnit_of_ideal_eq_span hdim hp I hα₀
  obtain ⟨_, htype⟩ := splitIdealType_eq_splitElemType e I hpr hα₀
  let x := spEquiv e ⟨(α₀ : L), mainOrder_le_integralClosure p n α₀.2⟩
  have hx_e : e (α₀ : L) = ((x.1 : K), (x.2 : K)) :=
    spEquiv_eq e ⟨(α₀ : L), mainOrder_le_integralClosure p n α₀.2⟩
  have hx1_ne : x.1 ≠ 0 := fun h ↦ (Prod.isUnit_iff.mp (hα₀u.map e.toRingHom)).1.ne_zero
    (by have h' := congrArg Prod.fst hx_e; rw [h, ZeroMemClass.coe_zero] at h'; exact h')
  have hx2_ne : x.2 ≠ 0 := fun h ↦ (Prod.isUnit_iff.mp (hα₀u.map e.toRingHom)).2.ne_zero
    (by have h' := congrArg Prod.snd hx_e; rw [h, ZeroMemClass.coe_zero] at h'; exact h')
  obtain ⟨m₁, u₁, hx₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx1_ne hp
  obtain ⟨m₂, u₂, hx₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx2_ne hp
  have hm₁ : m₁ = (splitIdealType e I hpr).1 := Nat.cast_injective (R := ℕ∞) (by
    rw [htype, splitElemType_fst_coe]
    exact (IsDiscreteValuationRing.addVal_def x.1 u₁ hp m₁ hx₁).symm)
  have hm₂ : m₂ = (splitIdealType e I hpr).2 := Nat.cast_injective (R := ℕ∞) (by
    rw [htype, splitElemType_snd_coe]
    exact (IsDiscreteValuationRing.addVal_def x.2 u₂ hp m₂ hx₂).symm)
  let m : ℤ := (m₂ : ℤ) - (m₁ : ℤ)
  let w₀ : (integralClosure 𝒪[K] L)ˣ :=
    Units.map (spEquiv e).symm.toMonoidHom (MulEquiv.prodUnits.symm (1, u₂ * u₁⁻¹))
  have hw₀_coe : (w₀ : L) = e.symm (1, ((u₂ * u₁⁻¹ : 𝒪[K]ˣ) : K)) :=
    coe_spEquiv_symm e 1 (u₂ * u₁⁻¹).1
  let c : Kˣ := (isUnit_coe_of_irreducible hp).unit ^ m₁ *
    Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u₁
  have hc : (c : K) = (p : K) ^ m₁ * (u₁ : K) :=
    (Units.val_mul _ _).trans (congrArg₂ (· * ·)
      ((Units.val_pow_eq_pow_val _ m₁).trans (congrArg (· ^ m₁) (IsUnit.unit_spec _))) rfl)
  have hα₀_fac : hα₀u.unit = Units.map (algebraMap K L : K →* L) c *
      (integralClosureUnitHom K L w₀ * splitAptUnit e hp m) := by
    apply Units.ext
    rw [IsUnit.unit_spec, Units.val_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, hc,
      coe_integralClosureUnitHom, hw₀_coe, coe_splitAptUnit]
    apply e.injective
    rw [map_mul, AlgEquiv.commutes, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply,
      hx_e, hx₁, hx₂]
    have hp0 : (p : K) ^ m₁ ≠ 0 := pow_ne_zero m₁ (coe_ne_zero hp.ne_zero)
    have hu10 : (u₁ : K) ≠ 0 := (u₁.isUnit.map (algebraMap 𝒪[K] K)).ne_zero
    push_cast; ext <;> dsimp [m]
    · simp; ring
    · have hu1_inv : (((u₁⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = (u₁ : K)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          change algebraMap 𝒪[K] K (u₁⁻¹ : 𝒪[K]ˣ) * algebraMap 𝒪[K] K u₁ = 1
          rw [← map_mul, u₁.inv_mul, map_one])
      simp only [zpow_sub₀ (coe_ne_zero hp.ne_zero), zpow_natCast, hu1_inv]
      field_simp
  have huniq : ∀ {α₁ α₂ : UnitIndex K ι₀ n n} {k₁ k₂ : ℤ},
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α₁).1 *
            splitAptUnit e hp k₁) • mainOrderVertex hp n =
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α₂).1 *
              splitAptUnit e hp k₂) • mainOrderVertex hp n →
      (α₁, k₁) = (α₂, k₂) := fun {α₁ α₂ k₁ k₂} heq ↦ by
    have hk : k₁ = k₂ := by
      have hb := congrArg (splitBuildingBT e hp).basinProj heq
      rw [(splitBuildingBT_basinProj_unit_mul_apt hdim e hp _ k₁ n).1,
        (splitBuildingBT_basinProj_unit_mul_apt hdim e hp _ k₂ n).1] at hb
      exact splitApt_injective e hp hb
    subst hk
    exact Prod.ext (unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 le_rfl
      (split_apt_mul_unit_inj_aux hdim e hp _ _ k₁ n heq)) rfl
  refine ⟨?_, fun hlow ↦ ?_⟩
  · let w₀' : orderUnits K L p (n - n) :=
      ⟨w₀, by rw [Nat.sub_self, orderUnits_zero]; exact Subgroup.mem_top w₀⟩
    obtain ⟨α, hα⟩ := (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 le_rfl).2
      (QuotientGroup.mk w₀')
    have hw_coset : (unitOfIndex hdim hp hΔ rep0 n n α).1⁻¹ * w₀ ∈ orderUnits K L p n := by
      have hq := QuotientGroup.eq.mp hα
      rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
    have hcomm : ∀ v : (integralClosure 𝒪[K] L)ˣ,
        mulLeftGL hdim hΔ (integralClosureUnitHom K L v * splitAptUnit e hp m) •
          mainOrderVertex hp n =
        mulLeftGL hdim hΔ (splitAptUnit e hp m) •
          mulLeftGL hdim hΔ (integralClosureUnitHom K L v) • mainOrderVertex hp n := fun v ↦ by
      rw [mul_comm, map_mul, mul_smul]
    have hvert : idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
              splitAptUnit e hp m) •
          mainOrderVertex hp n := by
      rw [idealVertex_eq_smul hdim hΔ hp I hpr hα₀ hα₀u, hα₀_fac, map_mul, mul_smul,
        mulLeftGL_algebraMap, scalar_smul_latticeVertex, hcomm w₀, hcomm _]
      congr 1; exact ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hw_coset).symm
    exact ⟨(α, m), hvert, fun _ ham' ↦ huniq (ham'.symm.trans hvert)⟩
  · have heq_d : (splitIdealType e I hpr).1 = (splitIdealType e I hpr).2 :=
      (splitTypeFiber_low_nonempty_iff e hp hlow).mp
        ⟨⟨I, hpr⟩, (mem_splitTypeFiber e p n _ ⟨I, hpr⟩).mpr rfl⟩
    set d := (splitIdealType e I hpr).1
    have hd_lt : d < n := by rw [QuadType.isLow_split_iff] at hlow; omega
    have hm_zero : m = 0 := by dsimp [m]; rw [hm₁, hm₂, ← heq_d, sub_self]
    let u_a : (integralClosure 𝒪[K] L)ˣ :=
      Units.map (algebraMap 𝒪[K] (integralClosure 𝒪[K] L)).toMonoidHom u₁ * w₀
    have hα_prod : (α₀ : L) = algebraMap 𝒪[K] L (p ^ d) * (u_a.1 : L) := by
      have h' := congrArg (fun g : Lˣ ↦ (g : L)) hα₀_fac
      rw [IsUnit.unit_spec, hm_zero, splitAptUnit_zero, mul_one, Units.val_mul,
        Units.coe_map, MonoidHom.coe_ofClass, hc, hm₁, coe_integralClosureUnitHom] at h'
      change (α₀ : L) = algebraMap K L ((p : K) ^ d * (u₁ : K)) * (w₀.1 : L) at h'
      rw [h', map_mul, mul_assoc]
      change algebraMap K L ((p : K) ^ d) * (algebraMap K L (u₁ : K) * (w₀.1 : L)) =
        algebraMap 𝒪[K] L (p ^ d) * (u_a.1 : L)
      rw [algMap_int_eq, SubmonoidClass.coe_pow]; rfl
    have hua_ord := unit_mem_mainOrder_sub_of_pow_mul_mem hdim hp hd_lt u_a (hα_prod ▸ α₀.2)
    obtain ⟨β, hβ⟩ := (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hd_lt.le).2
      (QuotientGroup.mk ⟨u_a, hua_ord⟩)
    have hua_coset : (unitOfIndex hdim hp hΔ rep0 d n β).1⁻¹ * u_a ∈ orderUnits K L p n := by
      have hq := QuotientGroup.eq.mp hβ
      rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
    have hvert : idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n β).1) •
          mainOrderVertex hp n := by
      rw [idealVertex_eq_pow_mul_unit hdim hΔ hp I hpr hα₀ d
        (integralClosureUnitHom K L u_a)
        (by rw [coe_integralClosureUnitHom]; exact hα_prod)]
      exact ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hua_coset).symm
    exact ⟨heq_d.symm, hd_lt, ⟨β, hvert, fun _ hβ' ↦
      (unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 hd_lt.le) (hβ'.symm.trans hvert)⟩⟩

/-- Fiber-by-fiber bijection in the split case: for each `m : ℤ`, `α ↦ (u_α * (1, p^m)) • [𝒪_n]`
is a bijection from `UnitIndex K ι₀ n n` onto `{v ∈ (splitBuildingBT e hp).layer n |
(splitBuildingBT e hp).basinProj v = splitApt e hp m}`. -/
theorem split_unitOfIndex_mul_apt_bijOn_fiber (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    (n : ℕ) (m : ℤ) :
    let B := splitBuildingBT e hp
    let hΔ := splitDelta_adjoin_eq_top e hp
    Set.BijOn (fun α : UnitIndex K ι₀ n n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
            splitAptUnit e hp m) •
        mainOrderVertex hp n)
      Set.univ {v ∈ B.layer n | B.basinProj v = splitApt e hp m} := by
  intro B hΔ
  let f : UnitIndex K ι₀ n n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
          splitAptUnit e hp m) •
      mainOrderVertex hp n
  have hmaps : Set.MapsTo f Set.univ {v ∈ B.layer n | B.basinProj v = splitApt e hp m} := by
    intro α _; have hpv := splitBuildingBT_basinProj_unit_mul_apt hdim e hp
      (unitOfIndex hdim hp hΔ rep0 n n α).1 m n; exact ⟨hpv.2.2, hpv.1⟩
  have hinj : Function.Injective f := fun _ _ heq ↦
    (unramified_orderUnits_vertex_bij hdim hΔ hp rep0 hrep0 le_rfl)
      (split_apt_mul_unit_inj_aux hdim e hp _ _ m n heq)
  have hrange : Set.range f = {v ∈ B.layer n | B.basinProj v = splitApt e hp m} := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨α, h⟩ ↦ h ▸ hmaps (Set.mem_univ α), fun ⟨hv, hproj⟩ ↦ ?_⟩
      have hv0 : v ∈ B.basin := by simpa [ImpactedBuilding.layer_zero] using hv
      rw [B.basinProj_eq_self_of_mem hv0] at hproj
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      dsimp [f]; rw [unitOfIndex_zero, Subgroup.coe_one, map_one, one_mul,
        ← splitApt_def e hp m hdim, hproj]
    · let _ := btLocallyFinite hp
      have hsub : Set.range f ⊆ {v ∈ B.layer n | B.basinProj v = splitApt e hp m} := by
        rintro _ ⟨α, rfl⟩; exact hmaps (Set.mem_univ α)
      have hFfin : {v ∈ B.layer n | B.basinProj v = splitApt e hp m}.Finite := by
        refine (B.finite_dist_le (splitApt e hp m) n).subset fun v ⟨hv, hproj⟩ ↦ ?_
        change (BruhatTits.vertexGraph (K := K) (n := 2) p
          (isUnit_coe_of_irreducible hp)).dist (splitApt e hp m) v ≤ n
        rw [SimpleGraph.dist_comm, ← hproj, ← B.height_eq_dist_basinProj,
          B.mem_layer_iff_height_eq.mp hv]
      have hFcard : {v ∈ B.layer n | B.basinProj v = splitApt e hp m}.ncard =
          (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
        have hc := split_ncard_layer_basinProj_eq (btVertexGraph_isTree hp)
          (btVertexGraph_isRegularOfDegree hp) (two_le_natCard_residueField K)
          (dist_splitApt e hp) m hn
        rwa [← splitBuildingBT_eq e hp] at hc
      have _ : Finite (UnitIndex K ι₀ n n) :=
        (unitOfIndexEquiv hdim hp hΔ rep0 hrep0 le_rfl).finite_iff.mpr
          (finite_quotient_orderUnits hdim hp (n - n) n)
      have hScard : (Set.range f).ncard = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective f hinj),
          natCard_unitIndex hdim hp hΔ rep0 hrep0 le_rfl, relIndex_orderUnits_sub_self,
          orderUnits_index_of_split hdim ⟨e⟩ hp hn]
      exact Set.eq_of_subset_of_ncard_le hsub (by rw [hScard, hFcard]) hFfin
  refine ⟨hmaps, fun _ _ _ _ h ↦ hinj h, fun v hv ↦ ?_⟩
  rw [← hrange] at hv; obtain ⟨α, rfl⟩ := hv; exact ⟨α, Set.mem_univ α, rfl⟩

/-- **Theorem, part 1**: total bijection from
`UnitIndex K ι₀ n n × ℤ` onto `(splitBuildingBT e hp).layer n`. -/
theorem split_unitOfIndex_mul_apt_bijOn_layer (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    (n : ℕ) :
    let B := splitBuildingBT e hp
    let hΔ := splitDelta_adjoin_eq_top e hp
    Set.BijOn (fun p' : UnitIndex K ι₀ n n × ℤ ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n p'.1).1 *
            splitAptUnit e hp p'.2) •
        mainOrderVertex hp n)
      Set.univ (B.layer n) := by
  intro B hΔ
  refine ⟨fun ⟨α, m⟩ _ ↦ (splitBuildingBT_basinProj_unit_mul_apt hdim e hp
      (unitOfIndex hdim hp hΔ rep0 n n α).1 m n).2.2, ?_, fun v hv ↦ ?_⟩
  · rintro ⟨α₁, m₁⟩ _ ⟨α₂, m₂⟩ _ heq
    have hm : m₁ = m₂ := by
      have hb := congrArg B.basinProj heq
      rw [(splitBuildingBT_basinProj_unit_mul_apt hdim e hp _ m₁ n).1,
        (splitBuildingBT_basinProj_unit_mul_apt hdim e hp _ m₂ n).1] at hb
      exact splitApt_injective e hp hb
    subst hm
    exact Prod.ext ((split_unitOfIndex_mul_apt_bijOn_fiber hdim e hp rep0 hrep0 n m₁).injOn
      (Set.mem_univ α₁) (Set.mem_univ α₂) heq) rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, B.basinProj v = splitApt e hp m := by
      have hmem := B.basinProj_mem v
      rw [splitBuildingBT_basin] at hmem; obtain ⟨m, hm⟩ := hmem; exact ⟨m, hm.symm⟩
    obtain ⟨α, -, hα⟩ := (split_unitOfIndex_mul_apt_bijOn_fiber hdim e hp rep0 hrep0 n m).surjOn
      ⟨hv, hm⟩
    exact ⟨(α, m), Set.mem_univ _, hα⟩

/-- Low-ideal realization in the split case: for `d < n` and any `α ∈ I_d(n)`, the vertex
`u_α • [𝒪_n]` lies in `(splitBuildingBT e hp).layer n`, projects onto `[𝒪_0]`, and represents a
low ideal `I` of type `(d, d)`. -/
theorem split_low_ideal_witness_of_unitOfIndex (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) {d n : ℕ} (hdn : d < n) (α : UnitIndex K ι₀ d n) :
    let B := splitBuildingBT e hp
    let hΔ := splitDelta_adjoin_eq_top e hp
    let v := mulLeftGL hdim hΔ
      (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) • mainOrderVertex hp n
    v ∈ B.layer n ∧ B.basinProj v = mainOrderVertex hp 0 ∧
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        splitIdealType e I hpr = (d, d) ∧ idealVertex hdim hΔ hp I hpr = v := by
  intro B hΔ v
  let u := unitOfIndex hdim hp hΔ rep0 d n α
  have hpv := splitBuildingBT_basinProj_unit_mul_apt hdim e hp u.1 0 n
  have hv_eq : mulLeftGL hdim hΔ (integralClosureUnitHom K L u.1 * splitAptUnit e hp 0) •
      mainOrderVertex hp n = v := by simp [v, u]
  rw [hv_eq, splitApt_zero e hp] at hpv
  refine ⟨hpv.2.2, hpv.1, ?_⟩
  obtain ⟨a, y, hy, hu_eq⟩ := mem_mainOrder_iff.mp (mem_orderUnits_iff.mp u.2).1
  have hu_eq' : (u.1.1 : L) = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ (n - d) * y := hu_eq
  have hz_mem : algebraMap 𝒪[K] L (p ^ d) * (integralClosureUnitHom K L u.1 : L) ∈
      mainOrder K L p n := by
    refine mem_mainOrder_iff.mpr ⟨p ^ d * a, y, hy, ?_⟩
    have hpn : p ^ n = p ^ d * p ^ (n - d) := by rw [← pow_add, Nat.add_sub_of_le hdn.le]
    rw [coe_integralClosureUnitHom, hu_eq', ← map_pow (algebraMap 𝒪[K] L) p (n - d),
      ← map_pow (algebraMap 𝒪[K] L) p n, hpn, map_mul, mul_add, ← mul_assoc, ← map_mul,
      ← map_mul]
  obtain ⟨I, hpr, z₀, hz₀_span, hz₀_coe, hvert⟩ :=
    exists_principal_pow_mul_unit hdim hΔ hp (integralClosureUnitHom K L u.1) hz_mem
  refine ⟨I, hpr, ?_, hvert⟩
  obtain ⟨hz₀u, htype⟩ := splitIdealType_eq_splitElemType e I hpr hz₀_span
  have hz_ic : (⟨(z₀ : L), mainOrder_le_integralClosure p n z₀.2⟩ : integralClosure 𝒪[K] L) =
      u.1.1 * algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ d) := Subtype.ext <| by
    rw [hz₀_coe, coe_integralClosureUnitHom, Subalgebra.coe_mul, mul_comm]; rfl
  have hpd0 : p ^ d ≠ 0 := pow_ne_zero d hp.ne_zero
  have hpd_unit : IsUnit ((algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ d) :
      integralClosure 𝒪[K] L) : L) := (Ne.isUnit (coe_ne_zero hpd0)).map (algebraMap K L)
  have hadd : WithTop.untop (IsDiscreteValuationRing.addVal 𝒪[K] (p ^ d))
      (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hpd0) = d := Nat.cast_injective
    (R := ℕ∞) ((WithTop.coe_untop _ _).trans (IsDiscreteValuationRing.addVal_def (p ^ d) 1 hp d
      (by simp)))
  have hu_ic : IsUnit ((u.1 : integralClosure 𝒪[K] L) : L) :=
    u.1.isUnit.map (integralClosure 𝒪[K] L).subtype
  have hux : IsUnit ((u.1.1 * algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ d) :
      integralClosure 𝒪[K] L) : L) := by
    rw [Subalgebra.coe_mul]; exact hu_ic.mul hpd_unit
  refine htype.trans ((splitElemType_congr e hz_ic hz₀u hux).trans
    ((splitElemType_unit_mul e u.1 hpd_unit hux).trans ?_))
  rw [splitElemType_algebraMap e hpd0 hpd_unit, hadd]

/-- **Theorem** (complete statement):
`(1)` `(α, m) ↦ (u_α * (1, p^m)) • [𝒪_n]` gives both a fiber-by-fiber bijection onto
`{v ∈ B.layer n | B.basinProj v = splitApt e hp m}` for each `m : ℤ` and a total bijection from
`UnitIndex K ι₀ n n × ℤ` onto `B.layer n`;
`(2)` for `1 ≤ d < n`, `{u_α • [𝒪_n] | α ∈ I_d(n)}` equals the branch sphere at distance `d`
from `[𝒪_{n-d}]` avoiding `[𝒪_{n-d-1}]` (and `{[𝒪_n]}` when `d = 0`), every vertex in it lies
in `B.layer n` with `basinProj = [𝒪_0]` and represents a low ideal of type `(d, d)`, and only
these vertices represent low ideals of `𝒪_n`. -/
theorem split_high_and_low_locations (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    (n : ℕ) :
    let B := splitBuildingBT e hp
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let hΔ := splitDelta_adjoin_eq_top e hp
    (∀ m : ℤ, Set.BijOn (fun α : UnitIndex K ι₀ n n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
            splitAptUnit e hp m) •
        mainOrderVertex hp n)
      Set.univ {v ∈ B.layer n | B.basinProj v = splitApt e hp m}) ∧
    Set.BijOn (fun p' : UnitIndex K ι₀ n n × ℤ ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n p'.1).1 *
            splitAptUnit e hp p'.2) •
        mainOrderVertex hp n)
      Set.univ (B.layer n) ∧
    (Set.range (fun α : UnitIndex K ι₀ 0 n ↦
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 0 n α).1) •
        mainOrderVertex hp n) = {mainOrderVertex hp n}) ∧
    (∀ d : ℕ, 1 ≤ d → d < n →
      let S := Set.range (fun α : UnitIndex K ι₀ d n ↦
        mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          mainOrderVertex hp n)
      S = {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
          G.dist (mainOrderVertex hp (n - d - 1)) v = d + 1} ∧
        S = {v | G.dist (mainOrderVertex hp (n - d)) v = d ∧
          ∀ w : G.Walk (mainOrderVertex hp (n - d)) v, w.IsPath →
            mainOrderVertex hp (n - d - 1) ∉ w.support}) ∧
    (∀ d : ℕ, d < n → ∀ α : UnitIndex K ι₀ d n,
      let v := mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) • mainOrderVertex hp n
      v ∈ B.layer n ∧ B.basinProj v = mainOrderVertex hp 0 ∧
        ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
          splitIdealType e I hpr = (d, d) ∧ idealVertex hdim hΔ hp I hpr = v) ∧
    (∀ v : BruhatTits.LatticeVertex 𝒪[K] K 2,
      (∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        (QuadType.split (splitIdealType e I hpr).1 (splitIdealType e I hpr).2).IsLow 1 n ∧
          idealVertex hdim hΔ hp I hpr = v) ↔
        ∃ (d : ℕ) (_ : d < n) (α : UnitIndex K ι₀ d n),
          mulLeftGL hdim hΔ
            (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
              mainOrderVertex hp n = v) := by
  refine ⟨fun m ↦ split_unitOfIndex_mul_apt_bijOn_fiber hdim e hp rep0 hrep0 n m,
    split_unitOfIndex_mul_apt_bijOn_layer hdim e hp rep0 hrep0 n,
    unramified_unitOfIndex_range_zero hdim (splitDelta_adjoin_eq_top e hp) hp rep0 n,
    fun _ hd1 hdn ↦ unramified_low_ideal_vertices_eq_branch hdim (splitDelta_adjoin_eq_top e hp)
      hp rep0 hrep0 hd1 hdn,
    fun _ hdn α ↦ split_low_ideal_witness_of_unitOfIndex hdim e hp rep0 hdn α, fun v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨I, hpr, hlow, rfl⟩
    obtain ⟨-, hd, β, hβ, -⟩ := (split_ideal_eq_unit_mul_apt hdim e hp rep0 hrep0 I hpr).2 hlow
    exact ⟨_, hd, β, hβ.symm⟩
  · rintro ⟨d, hdn, α, rfl⟩
    obtain ⟨-, -, I, hpr, htype, hvert⟩ :=
      split_low_ideal_witness_of_unitOfIndex hdim e hp rep0 hdn α
    exact ⟨I, hpr, by rw [htype, QuadType.isLow_split_iff]; left; exact hdn, hvert⟩

/-- **Theorem**: in the split case, a vertex `v` lies in
`(splitBuildingBT e hp).layer n` if and only if
`v = idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr` for some principal rank-2 ideal
`I` of `mainOrder K L p n`. -/
theorem split_idealVertex_mem_layer_iff (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (splitBuildingBT e hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = v := by
  let hΔ := splitDelta_adjoin_eq_top e hp
  let rep0 := defaultStepZeroRep hdim hp
  let hrep0 := bijective_quotient_defaultStepZeroRep hdim hp
  constructor
  · intro hv
    obtain ⟨⟨α, m⟩, -, hαm⟩ :=
      (split_unitOfIndex_mul_apt_bijOn_layer hdim e hp rep0 hrep0 n).surjOn hv
    let u := (unitOfIndex hdim hp hΔ rep0 n n α).1
    let r : ℕ := ((n + m.natAbs : ℤ) + m).toNat
    have hr_add : (r : ℤ) = (n + m.natAbs : ℤ) + m :=
      Int.toNat_of_nonneg (by have := neg_le_abs m; omega)
    have hrn : n ≤ r := by have := neg_le_abs m; omega
    let x_ic : integralClosure 𝒪[K] L := (spEquiv e).symm (p ^ m.natAbs, p ^ (r - n))
    have hx_e : (x_ic : L) = e.symm ((p : K) ^ m.natAbs, (p : K) ^ (r - n)) :=
      coe_spEquiv_symm e (p ^ m.natAbs) (p ^ (r - n))
    have hpow_fac : algebraMap 𝒪[K] L (p ^ n) * ((u.1 : L) * (x_ic : L)) =
        algebraMap 𝒪[K] L (p ^ (n + m.natAbs)) *
          ((integralClosureUnitHom K L u * splitAptUnit e hp m : Lˣ) : L) := by
      have hp0 : (p : K) ≠ 0 := coe_ne_zero hp.ne_zero
      have hprod : algebraMap 𝒪[K] L (p ^ n) * (x_ic : L) =
          algebraMap 𝒪[K] L (p ^ (n + m.natAbs)) * (splitAptUnit e hp m : L) := by
        rw [hx_e, coe_splitAptUnit, algMap_int_eq, algMap_int_eq, SubmonoidClass.coe_pow,
          SubmonoidClass.coe_pow]
        apply e.injective
        rw [map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, e.apply_symm_apply,
          e.apply_symm_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Prod.smul_mk, Prod.smul_mk, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ext <;> dsimp
        · simp only [mul_one, ← pow_add]
        · rw [mul_one, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0,
            ← zpow_add₀ hp0]
          congr 1; omega
      rw [Units.val_mul, coe_integralClosureUnitHom, mul_left_comm (algebraMap 𝒪[K] L (p ^ n)),
        hprod, mul_left_comm (u.1 : L)]
    have hz_mem : algebraMap 𝒪[K] L (p ^ (n + m.natAbs)) *
        ((integralClosureUnitHom K L u * splitAptUnit e hp m : Lˣ) : L) ∈ mainOrder K L p n :=
      hpow_fac ▸ mem_mainOrder_iff.mpr ⟨0, (u.1 : L) * (x_ic : L), mul_mem u.1.2 x_ic.2, by
        simp [map_pow]⟩
    obtain ⟨I, hpr, -, -, -, hvert⟩ := exists_principal_pow_mul_unit hdim hΔ hp
      (integralClosureUnitHom K L u * splitAptUnit e hp m) hz_mem
    exact ⟨I, hpr, hvert.trans hαm⟩
  · rintro ⟨I, hpr, rfl⟩
    obtain ⟨⟨α, m⟩, hvert, -⟩ := (split_ideal_eq_unit_mul_apt hdim e hp rep0 hrep0 I hpr).1
    rw [hvert]
    exact (splitBuildingBT_basinProj_unit_mul_apt hdim e hp
      (unitOfIndex hdim hp hΔ rep0 n n α).1 m n).2.2

end SplitCase

end Papers.arxiv_2601_08365

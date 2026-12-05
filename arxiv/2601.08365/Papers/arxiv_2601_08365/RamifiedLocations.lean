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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Locations of Ideals in the Ramified Impacted Building

Formalizes Section 5.2 of Malors Espinosa and Zander Karaganis, *Impacted Buildings for
$\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), covering L1297–1530 under standard Lean axioms:

* **Explicit unit matrices and Proposition 13** (`mulLeftGL_ramifiedStepZeroRep`,
  `mulLeftGL_unitStepPos`, `mulLeftGL_stepRep_succ`, `ramified_unit_fixes_zero_and_pi`,
  `ramified_unitOfIndex_fixes_zero_and_pi`): explicit `2 × 2` matrices of `1 + t p^m π` in the
  basis `{1, π}` (`L1425–1430`) and stabilization of `[𝒪_0]` and `[π 𝒪_0]`.
* **High ideal orbits and Theorem 7** (`ramified_unit_and_pi_vertices_pairwise_distinct`,
  `ramified_high_ideal_mem_even_or_odd_orbits`, `ramified_high_even_vertices_eq_layer_side`,
  `ramified_high_odd_vertices_eq_layer_side`, `ramified_even_odd_high_ideal_land`):
  Proposition `\label{prop: high list of unit vertices}` (`L1320`), Corollary 3 (`L1372`),
  Theorem 7 (`L1458`), and Corollary 4 (`L1477`).
* **Low ideal orbits, Theorem 8, and repaired Theorem 9** (`ramified_low_ideal_mem_orbit`,
  `ramified_low_ideal_vertices_eq_branch`, `ramified_low_ideal_vertices_zero`,
  `ramified_low_ideal_vertices_mem_layer_and_realized`, `ramified_idealVertex_mem_layer_iff`):
  Theorem 8 (`L1505`) and the repaired form of Theorem `\label{thm: Ideals Ram Case}` (`L1525`).
* **Source Discrepancy 5** (`ramified_ideals_source_discrepancy`,
  `thm_ideals_ram_source_discrepancy`): refutation of the source distance-from-`{𝒪_0, π 𝒪_n}`
  formulation both in general and on `K = ℚ_[3]`, `L = TauCeti.TriadicSqrtThree` at `n = 1`.
-/

public section
noncomputable section

open Matrix SimpleGraph ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDiscreteValuationRing (addVal addVal_def eq_unit_mul_pow_irreducible)

namespace Papers.arxiv_2601_08365

universe u v

/-! ### 1. Internal tree-branch and lattice-stabilizer helpers -/

section InternalHelpers

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma ramificationIndex_eq_two {K L : Type*} [Field K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) :
    TauCeti.ramificationIndex K L = 2 :=
  ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram).trans hdim

private lemma nonsplitElemType_algMap_pow {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsAlgebraic K L] {p : 𝒪[K]} (hp : Irreducible p) (d : ℕ) :
    let x₀ : integralClosure 𝒪[K] L := algebraMap 𝒪[K] _ (p ^ d)
    ∃ hx₀ : x₀ ≠ 0, nonsplitElemType x₀ hx₀ = TauCeti.ramificationIndex K L * d := by
  intro x₀
  have hx₀ : x₀ ≠ 0 := fun h ↦ coe_ne_zero (pow_ne_zero d hp.ne_zero)
    ((algebraMap K L).injective (by simpa [x₀, algMap_int_eq] using congrArg Subtype.val h))
  refine ⟨hx₀, ?_⟩
  rw [nonsplitElemType_algebraMap (pow_ne_zero d hp.ne_zero) hx₀]
  congr 1
  exact Nat.cast_injective (R := ℕ∞)
    ((WithTop.coe_untop _ _).trans (addVal_def (p ^ d) 1 hp d (by simp)))

private lemma idealVertex_smul_algMap_pow {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) (d : ℕ) {g : Lˣ}
    (hg : (α : L) = algebraMap 𝒪[K] L (p ^ d) * (g : L)) :
    idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ g • mainOrderVertex hp n := by
  let c : Kˣ := (isUnit_coe_of_irreducible hp).unit ^ d
  have hc : (c : K) = (p : K) ^ d := by
    simp only [c, Units.val_pow_eq_pow_val, IsUnit.unit_spec]; rfl
  let g' : Lˣ := Units.map (algebraMap K L : K →* L) c * g
  have hg' : (g' : L) = (α : L) := by
    rw [hg, Units.val_mul]
    change algebraMap K L (c : K) * (g : L) = _
    rw [hc, algMap_int_eq, Subring.coe_pow]
  rw [idealVertex_eq_smul_unit hdim hΔ hp I hpr hα hg', map_mul, mul_smul, mulLeftGL_algebraMap,
    mainOrderVertex_def, latticeOrderVertex_def, BruhatTits.LatticeVertex.smul_mk,
    BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.mk_scalar_smul,
    ← BruhatTits.LatticeVertex.smul_mk, ← latticeOrderVertex_def, ← mainOrderVertex_def]

private lemma exists_ideal_of_pow_mul {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (d : ℕ)
    (β : mainOrder K L p n) (g : Lˣ) (hg : (β : L) = algebraMap 𝒪[K] L (p ^ d) * (g : L)) :
    ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      I.ideal = Ideal.span {β} ∧
        idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ g • mainOrderVertex hp n := by
  have hβu : IsUnit (β : L) := by
    have hpL : IsUnit (algebraMap 𝒪[K] L (p ^ d)) := by
      rw [algMap_int_eq, Subring.coe_pow]
      exact ((isUnit_coe_of_irreducible hp).pow d).map (algebraMap K L)
    exact hg ▸ hpL.mul g.isUnit
  let I : RankTwoIdeal K L p n :=
    ⟨Ideal.span {β}, (finite_quotient_iff_exists_isUnit hdim hp.ne_zero _).mpr
      ⟨β, Ideal.subset_span rfl, hβu⟩⟩
  exact ⟨I, ⟨⟨β, rfl⟩⟩, rfl, idealVertex_smul_algMap_pow hdim hΔ hp I ⟨⟨β, rfl⟩⟩ rfl d hg⟩

private lemma unit_mulLeftGL_mainOrderVertex_eq_iff {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (u₁ u₂ : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
      u₁⁻¹ * u₂ ∈ orderUnits K L p n := by
  constructor
  · intro h
    let mkβ (u : (integralClosure 𝒪[K] L)ˣ) : mainOrder K L p n :=
      ⟨algebraMap 𝒪[K] L (p ^ n) * (u.1 : L), mem_mainOrder_iff.mpr
        ⟨0, u.1, u.1.2, by rw [map_zero, zero_add, map_pow]⟩⟩
    obtain ⟨I₁, hpr₁, hsp₁, hv₁⟩ :=
      exists_ideal_of_pow_mul hdim hΔ hp n (mkβ u₁) (integralClosureUnitHom K L u₁) (by simp [mkβ])
    obtain ⟨I₂, hpr₂, hsp₂, hv₂⟩ :=
      exists_ideal_of_pow_mul hdim hΔ hp n (mkβ u₂) (integralClosureUnitHom K L u₂) (by simp [mkβ])
    obtain ⟨c, v, hcv⟩ := (idealVertex_eq_iff_exists_orderUnits hdim hΔ hp I₁ I₂ hpr₁ hpr₂
      hsp₁ hsp₂).mp (by rw [hv₁, hv₂, h])
    have hpn_u : IsUnit (algebraMap 𝒪[K] L (p ^ n)) := by
      rw [algMap_int_eq, Subring.coe_pow]
      exact ((isUnit_coe_of_irreducible hp).pow n).map (algebraMap K L)
    have hwu : (u₂.1 : L) = algebraMap K L (c : K) * ((v.1.1 : L) * (u₁.1 : L)) :=
      hpn_u.mul_left_cancel (by
        change (mkβ u₂ : L) = algebraMap 𝒪[K] L (p ^ n) * _
        rw [hcv, Algebra.smul_def]
        dsimp [mkβ]
        ring)
    let w : (integralClosure 𝒪[K] L)ˣ := u₁⁻¹ * u₂
    have hwc : (w.1 : L) = algebraMap K L (c : K) * (v.1.1 : L) := by
      change ((u₁⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) * (u₂.1 : L) = _
      rw [hwu]
      calc ((u₁⁻¹ : _).1 : L) * (algebraMap K L (c : K) * ((v.1.1 : L) * (u₁.1 : L)))
          = algebraMap K L (c : K) * (v.1.1 : L) *
              (((u₁⁻¹ : _).1 : L) * (u₁.1 : L)) := by ring
        _ = algebraMap K L (c : K) * (v.1.1 : L) := by
          rw [← Subalgebra.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Subalgebra.coe_one, mul_one]
    have hc_ic : algebraMap K L (c : K) ∈ integralClosure 𝒪[K] L := by
      have hm : algebraMap K L (c : K) = (w.1 : L) * ((v.1⁻¹ : _).1 : L) := by
        rw [hwc, mul_assoc, ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Subalgebra.coe_one, mul_one]
      exact hm ▸ (integralClosure 𝒪[K] L).mul_mem w.1.2 (v.1⁻¹).1.2
    have hcinv_ic : algebraMap K L ((c⁻¹ : Kˣ) : K) ∈ integralClosure 𝒪[K] L := by
      have hm : algebraMap K L ((c⁻¹ : Kˣ) : K) = (v.1.1 : L) * ((w⁻¹ : _).1 : L) := by
        have h1 : (w.1 : L) * ((w⁻¹ : _).1 : L) = 1 := by
          rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Subalgebra.coe_one]
        calc algebraMap K L ((c⁻¹ : Kˣ) : K)
            = algebraMap K L ((c⁻¹ : Kˣ) : K) * ((w.1 : L) * ((w⁻¹ : _).1 : L)) := by
              rw [h1, mul_one]
          _ = (algebraMap K L ((c⁻¹ : Kˣ) : K) * algebraMap K L (c : K)) *
                (v.1.1 : L) * ((w⁻¹ : _).1 : L) := by rw [hwc]; ring
          _ = (v.1.1 : L) * ((w⁻¹ : _).1 : L) := by
              rw [← map_mul, Units.inv_mul, map_one, one_mul]
      exact hm ▸ (integralClosure 𝒪[K] L).mul_mem v.1.1.2 (w⁻¹).1.2
    have hval_le_one : ∀ x : K, algebraMap K L x ∈ integralClosure 𝒪[K] L → x ∈ 𝒪[K] :=
        fun x hx ↦ by
      have hsq : x ^ 2 ∈ 𝒪[K] := by
        have hn := norm_mem_integerRing_of_mem_integralClosure hdim hx
        rwa [Algebra.norm_algebraMap, hdim] at hn
      rw [Valuation.mem_integer_iff] at hsq ⊢
      by_contra hlt
      rw [not_le] at hlt
      exact not_le_of_gt (by rw [map_pow]; exact one_lt_pow₀ hlt two_ne_zero) hsq
    let c₀ : 𝒪[K]ˣ :=
      { val := ⟨(c : K), hval_le_one _ hc_ic⟩
        inv := ⟨((c⁻¹ : Kˣ) : K), hval_le_one _ hcinv_ic⟩
        val_inv := Subtype.ext (by simp)
        inv_val := Subtype.ext (by simp) }
    have hw_eq : w = Units.map (algebraMap 𝒪[K] (integralClosure 𝒪[K] L)).toMonoidHom c₀ * v.1 :=
      Units.ext (Subtype.ext (by
        rw [hwc, Units.val_mul, Subalgebra.coe_mul]
        change _ = algebraMap 𝒪[K] L (c₀ : 𝒪[K]) * (v.1.1 : L)
        rw [algMap_int_eq]))
    rw [show u₁⁻¹ * u₂ = w from rfl, hw_eq]
    exact Subgroup.mul_mem _ (algebraMap_units_mem_orderUnits p n c₀) v.2
  · intro hw
    rw [show u₂ = u₁ * (u₁⁻¹ * u₂) from (mul_inv_cancel_left u₁ u₂).symm, map_mul, map_mul,
      mul_smul, mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl hw]

private lemma isTree_dist_adj_add_one_iff_avoid {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree)
    {r₀ r₁ : V} (hadj : G.Adj r₀ r₁) (k : ℕ) (x : V) :
    (G.dist r₀ x = k ∧ G.dist r₁ x = k + 1) ↔
      (G.dist r₀ x = k ∧ ∀ p : G.Walk r₀ x, p.IsPath → r₁ ∉ p.support) := by
  have hwalk : ∀ hx : G.dist r₀ x = k,
      (G.dist r₁ x = k + 1) ↔ (∀ p : G.Walk r₀ x, p.IsPath → r₁ ∉ p.support) := fun hx ↦ by
    obtain ⟨p₀, hp₀, _⟩ := hTree.connected.exists_path_of_dist r₀ x
    have hd_cases := hTree.dist_eq_dist_add_one_of_adj x hadj
    rw [G.dist_comm (u := x) (v := r₀), G.dist_comm (u := x) (v := r₁)] at hd_cases
    have hd01 : G.dist r₀ r₁ = 1 := dist_eq_one_iff_adj.mpr hadj
    constructor
    · intro h1 p hp hr1
      have hadd := isTree_dist_eq_add_of_mem_support hTree hp hr1
      omega
    · intro hnot
      have hnot0 : r₁ ∉ p₀.support := hnot p₀ hp₀
      rw [isTree_mem_support_iff_dist_eq_add hTree hp₀, hd01] at hnot0
      omega
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, (hwalk h0).mp h1⟩, fun ⟨h0, h2⟩ ↦ ⟨h0, (hwalk h0).mpr h2⟩⟩

private lemma mem_branchSphere_ncard_compl {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hTree : G.IsTree) {m : ℕ} (hReg : G.IsRegularOfDegree (m + 1)) {r₀ r₁ : V}
    (hadj : G.Adj r₀ r₁) {k : ℕ} (hk : 1 ≤ k) :
    {x : V | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
        {x : V | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k ∧
      {x : V | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1}.Finite ∧
      {x : V | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1}.ncard = m ^ k := by
  have hset : {x : V | G.dist r₀ x = k ∧ G.dist r₁ x = k + 1} =
      {x : V | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_branchSphere_iff]
    have hd_cases := hTree.dist_eq_dist_add_one_of_adj x hadj
    rw [G.dist_comm (u := x) (v := r₀), G.dist_comm (u := x) (v := r₁)] at hd_cases
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, fun ⟨_, hc⟩ ↦ by omega⟩, fun ⟨h0, hnot⟩ ↦ ⟨h0, ?_⟩⟩
    rcases hd_cases with h | h
    · exact absurd ⟨h0, h.symm⟩ hnot
    · omega
  have hfin_sph : ({x : V | G.dist r₀ x = k}).Finite := by
    rw [sphere_eq_biUnion_branchSphere hTree r₀ hk]
    exact (G.neighborFinset r₀).finite_toSet.biUnion fun c hc ↦
      finite_branchSphere hTree hReg ((G.mem_neighborFinset _ _).mp hc) hk
  have hsub : branchSphere G r₀ r₁ k ⊆ {x : V | G.dist r₀ x = k} := fun _ hx ↦
    (mem_branchSphere_iff G r₀ r₁ k _).mp hx |>.1
  have hfin_diff : ({x : V | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k).Finite :=
    hfin_sph.sdiff
  have hcard : ({x : V | G.dist r₀ x = k} \ branchSphere G r₀ r₁ k).ncard = m ^ k := by
    rw [Set.ncard_sdiff hsub (hfin_sph.subset hsub), sphere_ncard hTree hReg r₀ hk,
      branchSphere_ncard hTree hReg hadj hk]
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc (m + 1) * m ^ (k - 1) - m ^ (k - 1)
        = m * m ^ (k - 1) := by rw [add_mul, one_mul, Nat.add_sub_cancel]
      _ = m ^ ((k - 1) + 1) := (pow_succ' m (k - 1)).symm
      _ = m ^ k := by rw [← hk1]
  exact ⟨hset, hset ▸ hfin_diff, hset ▸ hcard⟩

private lemma ramified_layer_side_iff_dist {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : 𝒪[K]} (hp : Irreducible p)
    {r₀ r₁ : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hr : r₀ = mainOrderVertex hp 0 ∧ r₁ = latticeOrderVertex hp (-1) ∨
      r₀ = latticeOrderVertex hp (-1) ∧ r₁ = mainOrderVertex hp 0) (n : ℕ)
    (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    (v ∈ (ramifiedBuildingBT hp).layer n ∧ (ramifiedBuildingBT hp).basinProj v = r₀) ↔
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist r₀ v = n ∧
        (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist r₁ v =
          n + 1 := by
  let B := ramifiedBuildingBT hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hadj01 : G.Adj (mainOrderVertex hp 0) (latticeOrderVertex hp (-1)) :=
    (BruhatTits.vertexGraph_adj_iff _).mpr (isAdjacent_mainOrderVertex_zero_neg_one hp)
  have hadj : G.Adj r₀ r₁ := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj01;
    exact hadj01.symm]
  have hd01 : G.dist r₀ r₁ = 1 := dist_eq_one_iff_adj.mpr hadj
  have hr₀_mem : r₀ ∈ B.basin := by
    rw [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hr₁_mem : r₁ ∈ B.basin := by
    rw [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  constructor
  · rintro ⟨hv, hproj⟩
    have hn : G.dist r₀ v = n := by
      rw [G.dist_comm, ← hproj, ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv]
    have hgate := B.dist_eq_dist_basinProj_add_dist (v := v) hr₁_mem
    rw [hproj, G.dist_comm (u := v) (v := r₁), G.dist_comm (u := v) (v := r₀), hn, hd01] at hgate
    exact ⟨hn, hgate⟩
  · rintro ⟨h0, h1⟩
    have hproj : B.basinProj v = r₀ := by
      have hmem := B.basinProj_mem v
      rw [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hcases : B.basinProj v = r₀ ∨ B.basinProj v = r₁ := by
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      rcases hcases with hp0 | hp1
      · exact hp0
      · exfalso
        have hgate := B.dist_eq_dist_basinProj_add_dist (v := v) hr₀_mem
        rw [hp1, G.dist_comm (u := v) (v := r₀), G.dist_comm (u := v) (v := r₁),
          G.dist_comm (u := r₁) (v := r₀), h0, h1, hd01] at hgate
        omega
    refine ⟨B.mem_layer_iff_height_eq.mpr ?_, hproj⟩
    rw [B.height_eq_dist_basinProj, hproj, G.dist_comm, h0]

private lemma ramified_layer_side_ncard {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : 𝒪[K]} (hp : Irreducible p)
    {r₀ r₁ : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hr : r₀ = mainOrderVertex hp 0 ∧ r₁ = latticeOrderVertex hp (-1) ∨
      r₀ = latticeOrderVertex hp (-1) ∧ r₁ = mainOrderVertex hp 0) (n : ℕ) :
    {v ∈ (ramifiedBuildingBT hp).layer n | (ramifiedBuildingBT hp).basinProj v = r₀}.Finite ∧
      {v ∈ (ramifiedBuildingBT hp).layer n | (ramifiedBuildingBT hp).basinProj v = r₀}.ncard =
        (Nat.card 𝓀[K]) ^ n := by
  let _ := btLocallyFinite hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hset : {v ∈ (ramifiedBuildingBT hp).layer n | (ramifiedBuildingBT hp).basinProj v = r₀} =
      {v : BruhatTits.LatticeVertex 𝒪[K] K 2 | G.dist r₀ v = n ∧ G.dist r₁ v = n + 1} := by
    ext v; exact ramified_layer_side_iff_dist hp hr n v
  have hadj01 : G.Adj (mainOrderVertex hp 0) (latticeOrderVertex hp (-1)) :=
    (BruhatTits.vertexGraph_adj_iff _).mpr (isAdjacent_mainOrderVertex_zero_neg_one hp)
  have hadj : G.Adj r₀ r₁ := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj01;
    exact hadj01.symm]
  rw [hset]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsing : {v : BruhatTits.LatticeVertex 𝒪[K] K 2 |
        G.dist r₀ v = 0 ∧ G.dist r₁ v = 1} = {r₀} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨h0, _⟩ ↦ ((btVertexGraph_isTree hp).connected.dist_eq_zero_iff.mp h0).symm, ?_⟩
      rintro rfl
      exact ⟨SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hadj.symm⟩
    rw [hsing]; exact ⟨Set.finite_singleton r₀, by simp⟩
  · have hc := mem_branchSphere_ncard_compl (btVertexGraph_isTree hp)
      (btVertexGraph_isRegularOfDegree hp) hadj hn
    exact ⟨hc.2.1, hc.2.2⟩

end InternalHelpers

/-! ### 2. Explicit matrix of `1 + t p^m π` and Proposition 12 (`L1412–1454`) -/

section ExplicitMatrixAndProp12

private lemma mulLeftGL_one_add_mul_pi {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {π : 𝒪[L]} (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (hΔ_coe : (Δ : L) = (π : L))
    (c : K) {g : Lˣ} (hg : (g : L) = 1 + algebraMap K L c * (π : L)) :
    (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K) =
      ![![1, -(Algebra.norm 𝒪[K] π : K) * c],
        ![c, 1 + c * (Algebra.trace 𝒪[K] 𝒪[L] π : K)]] := by
  obtain ⟨-, -, hsq, -, -, -, -⟩ := ramified_uniformizer_generator hdim hram hπ
  let τ : 𝒪[K] := Algebra.trace 𝒪[K] 𝒪[L] π
  let δ : 𝒪[K] := Algebra.norm 𝒪[K] π
  have hpi_sq : (π : L) ^ 2 = algebraMap K L (τ : K) * (π : L) - algebraMap K L (δ : K) := by
    have h := congrArg (fun t : 𝒪[L] ↦ (t : L)) hsq
    push_cast at h
    linear_combination h
  let M : Matrix (Fin 2) (Fin 2) K := (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K)
  have hcol0 : M *ᵥ ![1, 0] = ![1, c] := by
    have hv := mulLeftGL_mulVec hdim hΔ g 1
    have hev : (ambientBasis hdim hΔ).equivFun 1 = ![1, 0] := by
      rw [← equivFun_ambientBasis_pair hdim hΔ 1 0]; simp
    rw [hev] at hv
    rw [hv, mul_one, hg, ← map_one (algebraMap K L), ← hΔ_coe,
      equivFun_ambientBasis_pair hdim hΔ 1 c]
  have hcol1 : M *ᵥ ![0, 1] = ![-(δ : K) * c, 1 + c * (τ : K)] := by
    have hv := mulLeftGL_mulVec hdim hΔ g (Δ : L)
    have hev : (ambientBasis hdim hΔ).equivFun (Δ : L) = ![0, 1] := by
      rw [← equivFun_ambientBasis_pair hdim hΔ 0 1]; simp
    rw [hev] at hv
    have hprod : (g : L) * (Δ : L) =
        algebraMap K L (-(δ : K) * c) + algebraMap K L (1 + c * (τ : K)) * (Δ : L) := by
      rw [hg, hΔ_coe, add_mul, one_mul, mul_assoc, ← sq, hpi_sq]
      simp only [map_neg, map_mul, map_add, map_one]
      ring
    rw [hv, hprod, equivFun_ambientBasis_pair hdim hΔ (-(δ : K) * c) (1 + c * (τ : K))]
  ext i j
  have h00 : M 0 0 = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hcol0 0
  have h10 : M 1 0 = c := by simpa [Matrix.mulVec, dotProduct] using congrFun hcol0 1
  have h01 : M 0 1 = -(δ : K) * c := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hcol1 0
  have h11 : M 1 1 = 1 + c * (τ : K) := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hcol1 1
  fin_cases i <;> fin_cases j <;> simp [M, h00, h10, h01, h11, τ, δ]

/-- Explicit `2 × 2` matrix of the depth-`0` ramified unit representative
`1 + t π ∈ 𝒪_0^*` (`L1425–1430` at `m = 0`). -/
theorem mulLeftGL_ramifiedStepZeroRep {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) (t : 𝓀[K]) :
    (mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (ramifiedStepZeroRep hdim hram hp hπ t).1) :
        Matrix (Fin 2) (Fin 2) K) =
      ![![1, -(Algebra.norm 𝒪[K] π : K) * (residueRep K t : K)],
        ![(residueRep K t : K), 1 + (residueRep K t : K) * (Algebra.trace 𝒪[K] 𝒪[L] π : K)]] :=
  mulLeftGL_one_add_mul_pi hdim hram hπ hΔ hΔ_coe (residueRep K t : K) (by
    rw [coe_integralClosureUnitHom, coe_ramifiedStepZeroRep, algMap_int_eq])

/-- Explicit `2 × 2` matrix of the depth-`m` (`m ≥ 1`) unit representative
`1 + t p^m π ∈ 𝒪_m^*` (`L1425–1430`). -/
theorem mulLeftGL_unitStepPos {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]}
    (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (hΔ_coe : (Δ : L) = (π : L)) {m : ℕ} (hm : 1 ≤ m)
    (t : 𝓀[K]) :
    (mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (unitStepPos hdim hp hm hΔ t).1) :
        Matrix (Fin 2) (Fin 2) K) =
      ![![1, -(Algebra.norm 𝒪[K] π : K) * ((residueRep K t : K) * (p : K) ^ m)],
        ![(residueRep K t : K) * (p : K) ^ m,
          1 + ((residueRep K t : K) * (p : K) ^ m) * (Algebra.trace 𝒪[K] 𝒪[L] π : K)]] :=
  mulLeftGL_one_add_mul_pi hdim hram hπ hΔ hΔ_coe ((residueRep K t : K) * (p : K) ^ m) (by
    rw [coe_integralClosureUnitHom, coe_unitStepPos, hΔ_coe, algMap_int_eq, algMap_int_eq,
      map_mul, map_pow, mul_assoc])

/-- Explicit `2 × 2` matrix of `stepRep` at depth `k + 1` (`L1425–1430`). -/
theorem mulLeftGL_stepRep_succ {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0) (k : ℕ)
    (t : 𝓀[K]) :
    (mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (stepRep hdim hp hΔ rep0 (k + 1) t).1) :
        Matrix (Fin 2) (Fin 2) K) =
      ![![1, -(Algebra.norm 𝒪[K] π : K) * ((residueRep K t : K) * (p : K) ^ (k + 1))],
        ![(residueRep K t : K) * (p : K) ^ (k + 1),
          1 + ((residueRep K t : K) * (p : K) ^ (k + 1)) *
            (Algebra.trace 𝒪[K] 𝒪[L] π : K)]] := by
  rw [stepRep_succ]
  exact mulLeftGL_unitStepPos hdim hram hp hπ hΔ hΔ_coe (Nat.succ_pos k) t

/-- **Proposition 13** (`\label{prop: unit action in the building}`, general unit form):
every unit `u : (integralClosure 𝒪[K] L)ˣ` fixes both `[𝒪_0]` and `[π 𝒪_0] = [𝒪_{-1}]`. -/
theorem ramified_unit_fixes_zero_and_pi {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L))
    (u : (integralClosure 𝒪[K] L)ˣ) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp 0 =
        mainOrderVertex hp 0 ∧
      mulLeftGL hdim hΔ (integralClosureUnitHom K L u) •
          (mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0) =
        mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0 ∧
      mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • latticeOrderVertex hp (-1) =
        latticeOrderVertex hp (-1) := by
  have hfix0 : mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp 0 =
      mainOrderVertex hp 0 :=
    mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl (by simp : u ∈ orderUnits K L p 0)
  have hcomm : integralClosureUnitHom K L u * uπ = uπ * integralClosureUnitHom K L u :=
    Units.ext (mul_comm _ _)
  have hfix_pi : mulLeftGL hdim hΔ (integralClosureUnitHom K L u) •
      (mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0) =
      mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0 := by
    rw [← mul_smul, ← map_mul, hcomm, map_mul, mul_smul, hfix0]
  have hpi0 : mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0 = latticeOrderVertex hp (-1) := by
    have h := ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ 0
    rwa [Nat.cast_zero, zero_add] at h
  exact ⟨hfix0, hfix_pi, hpi0 ▸ hfix_pi⟩

/-- **Proposition 13** (`\label{prop: unit action in the building}`, multi-index form):
every `u_α` for `α : UnitIndex K ι₀ d n` fixes both `[𝒪_0]` and `[π 𝒪_0] = [𝒪_{-1}]`. -/
theorem ramified_unitOfIndex_fixes_zero_and_pi {K : Type u} {L : Type v} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (d n : ℕ) (α : UnitIndex K ι₀ d n) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          mainOrderVertex hp 0 =
        mainOrderVertex hp 0 ∧
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          (mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0) =
        mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0 ∧
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          latticeOrderVertex hp (-1) =
        latticeOrderVertex hp (-1) :=
  ramified_unit_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ
    (unitOfIndex hdim hp hΔ rep0 d n α).1

end ExplicitMatrixAndProp12

/-! ### 3. High ideal vertices: Proposition, Corollary 3, Theorem 7, and Corollary 4 -/

section HighIdealVertices

/-- **Proposition (`prop: high list of unit vertices`)**: for any `u₁, u₂ ∈ 𝒪_0^*`,
`[u₁ 𝒪_n] = [u₂ 𝒪_n] ↔ u₁⁻¹ * u₂ ∈ 𝒪_n^*`, `[π u₁ 𝒪_n] = [π u₂ 𝒪_n] ↔ u₁⁻¹ * u₂ ∈ 𝒪_n^*`,
and `[π u₁ 𝒪_n] ≠ [u₂ 𝒪_n]`. -/
theorem ramified_unit_and_pi_vertices_pairwise_distinct {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) (n : ℕ)
    (u₁ u₂ : (integralClosure 𝒪[K] L)ˣ) :
    (mulLeftGL hdim hΔ (integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
          mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
        u₁⁻¹ * u₂ ∈ orderUnits K L p n) ∧
      (mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
          mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
        u₁⁻¹ * u₂ ∈ orderUnits K L p n) ∧
      mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₁) • mainOrderVertex hp n ≠
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n := by
  have h1 := unit_mulLeftGL_mainOrderVertex_eq_iff hdim hΔ hp n u₁ u₂
  have h2 : mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₁) • mainOrderVertex hp n =
      mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₂) • mainOrderVertex hp n ↔
      u₁⁻¹ * u₂ ∈ orderUnits K L p n := by
    rw [map_mul, map_mul, mul_smul, mul_smul, smul_left_cancel_iff]
    exact h1
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hfix₁ := (ramified_unit_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ u₁).1
  have hfix₂ := (ramified_unit_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ u₂).1
  have hcomm : uπ * integralClosureUnitHom K L u₁ = integralClosureUnitHom K L u₁ * uπ :=
    Units.ext (mul_comm _ _)
  have hd_lhs : G.dist (mainOrderVertex hp 0)
      (mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u₁) • mainOrderVertex hp n) =
      n + 1 := by
    rw [hcomm, map_mul, mul_smul]
    conv_lhs => rw [← hfix₁]
    rw [BruhatTits.dist_smul,
      ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ n,
      mainOrderVertex_def, dist_latticeOrderVertex]
    omega
  have hd_rhs : G.dist (mainOrderVertex hp 0)
      (mulLeftGL hdim hΔ (integralClosureUnitHom K L u₂) • mainOrderVertex hp n) = n := by
    conv_lhs => rw [← hfix₂]
    rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_zero_left]
  rw [heq] at hd_lhs
  omega

private lemma idealVertex_smul_integralClosure_of_even_odd {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {uπ : Lˣ}
    (huπ : (uπ : L) = (π : L)) {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    let ω := nonsplitIdealType I hpr
    ∃ u : (integralClosure 𝒪[K] L)ˣ,
      (Even ω → idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp n) ∧
      (Odd ω → idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u) • mainOrderVertex hp n) := by
  intro ω
  let e := TauCeti.integerRingEquivIntegralClosure K L
  obtain ⟨α, hα⟩ := hpr.principal
  obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hα
  let y : 𝒪[L] := e.symm ⟨(α : L), mainOrder_le_integralClosure p n α.2⟩
  have hy0 : y ≠ 0 := fun hy ↦ hα0 (Subtype.ext (by
    simpa [y] using congrArg (fun z : 𝒪[L] ↦ (e z : L)) hy))
  obtain ⟨k, u₀, hy_eq⟩ := eq_unit_mul_pow_irreducible hy0 hπ
  have hk : k = ω := Nat.cast_injective (R := ℕ∞) (by
    dsimp only [ω]
    rw [htype, nonsplitElemType_coe_eq_addVal _ hα0]
    exact (addVal_def y u₀ hπ k hy_eq).symm)
  subst hk
  have hval_p : addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] p) = addVal 𝒪[L] (π ^ 2) := by
    rw [TauCeti.addVal_algebraMap, ramificationIndex_eq_two hdim hram, nsmul_eq_mul,
      addVal_def (π ^ 2) 1 hπ 2 (by simp), addVal_def p 1 hp 1 (by simp)]
    simp
  have hp_nz : algebraMap 𝒪[K] 𝒪[L] p ≠ 0 := fun h0 ↦
    coe_ne_zero hp.ne_zero ((algebraMap K L).injective
      (by simpa [algMap_int_eq] using congrArg Subtype.val h0))
  obtain ⟨v, hv⟩ : ∃ v : 𝒪[L]ˣ, π ^ 2 = (v : 𝒪[L]) * algebraMap 𝒪[K] 𝒪[L] p := by
    obtain ⟨π', hπ'⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
    obtain ⟨k₁, w₁, h₁⟩ := eq_unit_mul_pow_irreducible hp_nz hπ'
    obtain ⟨k₂, w₂, h₂⟩ := eq_unit_mul_pow_irreducible (pow_ne_zero 2 hπ.ne_zero) hπ'
    have hk12 : k₁ = k₂ := Nat.cast_injective (R := ℕ∞)
      (by rw [← addVal_def _ w₁ hπ' k₁ h₁, hval_p, addVal_def _ w₂ hπ' k₂ h₂])
    exact ⟨w₂ * w₁⁻¹, by rw [h₂, h₁, hk12, Units.val_mul, mul_assoc (w₂ : 𝒪[L]),
      Units.inv_mul_cancel_left]⟩
  let x : ℕ := ω / 2
  let u_x : 𝒪[L]ˣ := u₀ * v ^ x
  let u : (integralClosure 𝒪[K] L)ˣ := Units.map e.toMonoidHom u_x
  have h_even_odd (δ : ℕ) (hω_eq : ω = 2 * x + δ) :
      (α : L) = algebraMap 𝒪[K] L (p ^ x) * (((π : L) ^ δ) * (u.1 : L)) := by
    have hα_L : (α : L) = (y : L) := by
      have h := congrArg (fun z : integralClosure 𝒪[K] L ↦ (z : L))
        (e.apply_symm_apply ⟨(α : L), mainOrder_le_integralClosure p n α.2⟩)
      exact h.symm.trans (TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) y)
    have hy_pow : y = algebraMap 𝒪[K] 𝒪[L] (p ^ x) * (π ^ δ * (u_x : 𝒪[L])) := by
      rw [hy_eq, hω_eq, pow_add, pow_mul, hv, mul_pow, ← map_pow]
      have hu_x : (u_x : 𝒪[L]) = (u₀ : 𝒪[L]) * (v : 𝒪[L]) ^ x := by simp [u_x]
      rw [hu_x]; ring
    have huL : (u.1 : L) = ((u_x : 𝒪[L]) : L) := by
      change (e (u_x : 𝒪[L]) : L) = _
      exact TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) (u_x : 𝒪[L])
    rw [hα_L, hy_pow]
    simp only [Subring.coe_mul, Subring.coe_pow, huL, map_pow]
    rfl
  refine ⟨u, fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hev
    have hω_eq : ω = 2 * x + 0 := by omega
    exact idealVertex_smul_algMap_pow hdim hΔ hp I hpr hα x
      (by simpa [pow_zero, one_mul] using h_even_odd 0 hω_eq)
  · obtain ⟨k, hk⟩ := hodd
    have hω_eq : ω = 2 * x + 1 := by omega
    exact idealVertex_smul_algMap_pow hdim hΔ hp I hpr hα x
      (by simpa [pow_one, Units.val_mul, huπ] using h_even_odd 1 hω_eq)

/-- **Corollary 3 (`cor: ideals and vertices`)**: every principal rank-2 ideal `I` of `𝒪_n` of
high type `2 * n ≤ nonsplitIdealType I hpr` lands at `[u_α 𝒪_n]` (when `ε(I)` is even) or
`[π u_α 𝒪_n]` (when `ε(I)` is odd) for a unique `α : UnitIndex K ι₀ n n`. -/
theorem ramified_high_ideal_mem_even_or_odd_orbits {K : Type u} {L : Type v} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    (Even (nonsplitIdealType I hpr) → ∃! α : UnitIndex K ι₀ n n,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n) ∧
    (Odd (nonsplitIdealType I hpr) → ∃! α : UnitIndex K ι₀ n n,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
          (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n) := by
  obtain ⟨u, hev, hodd⟩ :=
    idealVertex_smul_integralClosure_of_even_odd hdim hram hp hπ hΔ huπ I hpr
  have hbij := bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 (d := n) (n := n) le_rfl
  let u₀ : orderUnits K L p (n - n) := ⟨u, by rw [Nat.sub_self, orderUnits_zero]; trivial⟩
  obtain ⟨α, hα⟩ := hbij.2 (QuotientGroup.mk u₀)
  have hu_mem : (unitOfIndex hdim hp hΔ rep0 n n α).1⁻¹ * u ∈ orderUnits K L p n := by
    have hq := QuotientGroup.eq.mp hα
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  have hdist := ramified_unit_and_pi_vertices_pairwise_distinct hdim hram hp hπ hΔ hΔ_coe huπ n
  have huniq : ∀ (β : UnitIndex K ι₀ n n),
      (unitOfIndex hdim hp hΔ rep0 n n β).1⁻¹ * (unitOfIndex hdim hp hΔ rep0 n n α).1 ∈
        orderUnits K L p n → β = α := fun β hmem ↦ by
    apply hbij.1; apply QuotientGroup.eq.mpr
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  constructor
  · intro he
    have hI : idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n :=
      (hev he).trans ((hdist (unitOfIndex hdim hp hΔ rep0 n n α).1 u).1.mpr hu_mem).symm
    exact ⟨α, hI, fun β hβ ↦ huniq β ((hdist _ _).1.mp (hβ.symm.trans hI))⟩
  · intro ho
    have hI : idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ
        (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n :=
      (hodd ho).trans ((hdist (unitOfIndex hdim hp hΔ rep0 n n α).1 u).2.1.mpr hu_mem).symm
    exact ⟨α, hI, fun β hβ ↦ huniq β ((hdist _ _).2.1.mp (hβ.symm.trans hI))⟩

private lemma unitOfIndex_full_card {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)))) (n : ℕ) :
    Finite (UnitIndex K ι₀ n n) ∧ Nat.card (UnitIndex K ι₀ n n) = (Nat.card 𝓀[K]) ^ n := by
  have _ := finite_quotient_orderUnits (K := K) (L := L) hdim hp (n - n) n
  have hfin : Finite (UnitIndex K ι₀ n n) :=
    Finite.of_equiv _ (unitOfIndexEquiv hdim hp hΔ rep0 hrep0 (d := n) (n := n) le_rfl).symm
  have hcard : Nat.card (UnitIndex K ι₀ n n) = (Nat.card 𝓀[K]) ^ n := by
    rw [natCard_unitIndex hdim hp hΔ rep0 hrep0 (d := n) (n := n) le_rfl,
      relIndex_orderUnits_sub_self]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [orderUnits_zero_index, pow_zero]
    · exact orderUnits_index_of_isTotallyRamified hdim hram hp hn
  exact ⟨hfin, hcard⟩

/-- **Theorem 7 (`thm: vertices at distance n1`, even side)**: the orbit
`{[u_α 𝒪_n] | α ∈ I(n)}` coincides with `{v ∈ B_R.layer n | B_R.basinProj v = [𝒪_0]}` (and
with the vertices at distance `n` from `[𝒪_0]` whose geodesic to `[𝒪_0]` avoids `[𝒪_{-1}]`). -/
theorem ramified_high_even_vertices_eq_layer_side {K : Type u} {L : Type v} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)))) (n : ℕ) :
    let B := ramifiedBuildingBT hp
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let o₀ := mainOrderVertex hp 0
    let o₁ := latticeOrderVertex hp (-1)
    let S := Set.range (fun α : UnitIndex K ι₀ n n ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n)
    S = {v ∈ B.layer n | B.basinProj v = o₀} ∧
      S = {v | G.dist o₀ v = n ∧ G.dist o₁ v = n + 1} ∧
      S = {v | G.dist o₀ v = n ∧ ∀ w : G.Walk o₀ v, w.IsPath → o₁ ∉ w.support} := by
  intro B G o₀ o₁ S
  have hside_dist : {v ∈ B.layer n | B.basinProj v = o₀} =
      {v | G.dist o₀ v = n ∧ G.dist o₁ v = n + 1} := by
    ext v; exact ramified_layer_side_iff_dist hp (.inl ⟨rfl, rfl⟩) n v
  have hadj01 : G.Adj o₀ o₁ :=
    (BruhatTits.vertexGraph_adj_iff _).mpr (isAdjacent_mainOrderVertex_zero_neg_one hp)
  have hdist_walk : {v | G.dist o₀ v = n ∧ G.dist o₁ v = n + 1} =
      {v | G.dist o₀ v = n ∧ ∀ w : G.Walk o₀ v, w.IsPath → o₁ ∉ w.support} := by
    ext v; exact isTree_dist_adj_add_one_iff_avoid (btVertexGraph_isTree hp) hadj01 n v
  have hsub : S ⊆ {v ∈ B.layer n | B.basinProj v = o₀} := by
    rintro _ ⟨α, rfl⟩
    rw [hside_dist]
    have hfix := ramified_unitOfIndex_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ rep0 n n α
    refine ⟨?_, ?_⟩
    · dsimp only [o₀]; conv_lhs => rw [← hfix.1]
      rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_zero_left]
    · dsimp only [o₁]; conv_lhs => rw [← hfix.2.2]
      rw [BruhatTits.dist_smul, mainOrderVertex_def, dist_latticeOrderVertex]; omega
  let f : UnitIndex K ι₀ n n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
      mainOrderVertex hp n
  have hinj : Function.Injective f := fun α β h ↦ by
    apply (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 (d := n) (n := n) le_rfl).1
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (ramified_unit_and_pi_vertices_pairwise_distinct hdim hram hp hπ hΔ hΔ_coe huπ
      n _ _).1.mp h
  obtain ⟨hfin_idx, hcard_idx⟩ := unitOfIndex_full_card hdim hram hp hΔ rep0 hrep0 n
  obtain ⟨hfin_side, hcard_side⟩ := ramified_layer_side_ncard hp (.inl ⟨rfl, rfl⟩) n
  have hS_eq : S = {v ∈ B.layer n | B.basinProj v = o₀} :=
    Set.eq_of_subset_of_ncard_le hsub (by
      change (Set.range f).ncard ≥ _
      rw [Set.ncard_range_of_injective hinj, hcard_idx, hcard_side]) hfin_side
  exact ⟨hS_eq, hS_eq.trans hside_dist, hS_eq.trans (hside_dist.trans hdist_walk)⟩

/-- **Theorem 7 (`thm: vertices at distance n1`, odd side)**: the orbit
`{[π u_α 𝒪_n] | α ∈ I(n)}` coincides with `{v ∈ B_R.layer n | B_R.basinProj v = [π 𝒪_0]}` (and
with the vertices at distance `n` from `[π 𝒪_0]` whose geodesic to `[π 𝒪_0]` avoids `[𝒪_0]`). -/
theorem ramified_high_odd_vertices_eq_layer_side {K : Type u} {L : Type v} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0)))) (n : ℕ) :
    let B := ramifiedBuildingBT hp
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let o₀ := mainOrderVertex hp 0
    let o₁ := latticeOrderVertex hp (-1)
    let S := Set.range (fun α : UnitIndex K ι₀ n n ↦
      mulLeftGL hdim hΔ
          (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
        mainOrderVertex hp n)
    S = {v ∈ B.layer n | B.basinProj v = o₁} ∧
      S = {v | G.dist o₁ v = n ∧ G.dist o₀ v = n + 1} ∧
      S = {v | G.dist o₁ v = n ∧ ∀ w : G.Walk o₁ v, w.IsPath → o₀ ∉ w.support} := by
  intro B G o₀ o₁ S
  have hside_dist : {v ∈ B.layer n | B.basinProj v = o₁} =
      {v | G.dist o₁ v = n ∧ G.dist o₀ v = n + 1} := by
    ext v; exact ramified_layer_side_iff_dist hp (.inr ⟨rfl, rfl⟩) n v
  have hadj10 : G.Adj o₁ o₀ :=
    ((BruhatTits.vertexGraph_adj_iff _).mpr (isAdjacent_mainOrderVertex_zero_neg_one hp)).symm
  have hdist_walk : {v | G.dist o₁ v = n ∧ G.dist o₀ v = n + 1} =
      {v | G.dist o₁ v = n ∧ ∀ w : G.Walk o₁ v, w.IsPath → o₀ ∉ w.support} := by
    ext v; exact isTree_dist_adj_add_one_iff_avoid (btVertexGraph_isTree hp) hadj10 n v
  have hsub : S ⊆ {v ∈ B.layer n | B.basinProj v = o₁} := by
    rintro _ ⟨α, rfl⟩
    rw [hside_dist]
    have hfix := ramified_unitOfIndex_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ rep0 n n α
    have hcomm : uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 =
        integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 * uπ :=
      Units.ext (mul_comm _ _)
    have hpi_n := ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ n
    refine ⟨?_, ?_⟩
    · dsimp only [o₁]; rw [hcomm, map_mul, mul_smul]
      conv_lhs => rw [← hfix.2.2]
      rw [BruhatTits.dist_smul, hpi_n, dist_latticeOrderVertex]; omega
    · dsimp only [o₀]; rw [hcomm, map_mul, mul_smul]
      conv_lhs => rw [← hfix.1]
      rw [BruhatTits.dist_smul, hpi_n, mainOrderVertex_def, dist_latticeOrderVertex]; omega
  let f : UnitIndex K ι₀ n n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ
        (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
      mainOrderVertex hp n
  have hinj : Function.Injective f := fun α β h ↦ by
    apply (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 (d := n) (n := n) le_rfl).1
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (ramified_unit_and_pi_vertices_pairwise_distinct hdim hram hp hπ hΔ hΔ_coe huπ
      n _ _).2.1.mp h
  obtain ⟨hfin_idx, hcard_idx⟩ := unitOfIndex_full_card hdim hram hp hΔ rep0 hrep0 n
  obtain ⟨hfin_side, hcard_side⟩ := ramified_layer_side_ncard hp (.inr ⟨rfl, rfl⟩) n
  have hS_eq : S = {v ∈ B.layer n | B.basinProj v = o₁} :=
    Set.eq_of_subset_of_ncard_le hsub (by
      change (Set.range f).ncard ≥ _
      rw [Set.ncard_range_of_injective hinj, hcard_idx, hcard_side]) hfin_side
  exact ⟨hS_eq, hS_eq.trans hside_dist, hS_eq.trans (hside_dist.trans hdist_walk)⟩

/-- **Corollary 4 (`cor: even and odd type land here`)**: high even ideals land on the `[𝒪_0]`
branch of `ramifiedBuildingBT hp` at height `n`, while high odd ideals land on the `[𝒪_{-1}]`
branch at height `n`. -/
theorem ramified_even_odd_high_ideal_land {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    (Even (nonsplitIdealType I hpr) →
      idealVertex hdim hΔ hp I hpr ∈
        {v ∈ (ramifiedBuildingBT hp).layer n |
          (ramifiedBuildingBT hp).basinProj v = mainOrderVertex hp 0}) ∧
    (Odd (nonsplitIdealType I hpr) →
      idealVertex hdim hΔ hp I hpr ∈
        {v ∈ (ramifiedBuildingBT hp).layer n |
          (ramifiedBuildingBT hp).basinProj v = latticeOrderVertex hp (-1)}) := by
  let uπ : Lˣ := (isUnit_coe_of_irreducible hπ).unit
  have huπ : (uπ : L) = (π : L) := (isUnit_coe_of_irreducible hπ).unit_spec
  let rep0 := ramifiedStepZeroRep hdim hram hp hπ
  have hrep0 := bijective_quotient_ramifiedStepZeroRep hdim hram hp hπ
  obtain ⟨hev, hodd⟩ := ramified_high_ideal_mem_even_or_odd_orbits hdim hram hp hπ hΔ hΔ_coe huπ
    rep0 hrep0 I hpr
  have hev_eq := (ramified_high_even_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ
    rep0 hrep0 n).1
  have hodd_eq := (ramified_high_odd_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ
    rep0 hrep0 n).1
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · obtain ⟨α, hα, -⟩ := hev he; rw [← hev_eq]; exact ⟨α, hα.symm⟩
  · obtain ⟨α, hα, -⟩ := hodd ho; rw [← hodd_eq]; exact ⟨α, hα.symm⟩

end HighIdealVertices

/-! ### 4. Low ideal vertices (Theorem 8), repaired Theorem 9, and Discrepancy 5 -/

section LowIdealsAndTheorem9

private lemma low_ideal_exists_orderUnit_gen {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {n d : ℕ} (hdn : d < n) (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) (hω : nonsplitIdealType I hpr = 2 * d) :
    ∃ (α : mainOrder K L p n) (w : orderUnits K L p (n - d)),
      I.ideal = Ideal.span {α} ∧ (α : L) = algebraMap 𝒪[K] L (p ^ d) * (w.1.1 : L) := by
  obtain ⟨α, hα⟩ := hpr.principal
  obtain ⟨hα0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hα
  obtain ⟨a, y, hy, hxy⟩ := mem_mainOrder_iff.mp α.2
  have he2 : TauCeti.ramificationIndex K L = 2 := ramificationIndex_eq_two hdim hram
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hy_nz : (⟨y, hy⟩ : integralClosure 𝒪[K] L) ≠ 0 := fun hy0 ↦ by
      have hy_eq0 : y = 0 := congrArg Subtype.val hy0
      exact hα0 (Subtype.ext (by simp [hxy, hy_eq0]))
    obtain ⟨hpnz, hpn_t⟩ := nonsplitElemType_algMap_pow (L := L) hp n
    have hmul := (nonsplitElemType_congr (Subtype.ext (by simpa using hxy) :
        ⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ =
        algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ n) * ⟨y, hy⟩) hα0
      (mul_ne_zero hpnz hy_nz)).trans (nonsplitElemType_mul hpnz hy_nz (mul_ne_zero hpnz hy_nz))
    rw [← htype, hω, hpn_t, he2] at hmul; omega
  obtain ⟨k, v, ha_eq⟩ := eq_unit_mul_pow_irreducible ha0 hp
  have hkn : k < n := by
    by_contra hle
    have hnk : n ≤ k := not_lt.mp hle
    let z : integralClosure 𝒪[K] L :=
      algebraMap 𝒪[K] _ ((v : 𝒪[K]) * p ^ (k - n)) + ⟨y, hy⟩
    have hz_eq : (⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ : integralClosure 𝒪[K] L) =
        algebraMap 𝒪[K] _ (p ^ n) * z := Subtype.ext (by
      change (α : L) = algebraMap 𝒪[K] L (p ^ n) * (z : L)
      have hzL : (z : L) = algebraMap 𝒪[K] L ((v : 𝒪[K]) * p ^ (k - n)) + y := rfl
      rw [hzL, hxy, ha_eq, show (p ^ k : 𝒪[K]) = p ^ n * p ^ (k - n) from by
        rw [← pow_add, Nat.add_sub_of_le hnk]]
      simp only [map_mul, map_pow]; ring)
    obtain ⟨hpnz, hpn_t⟩ := nonsplitElemType_algMap_pow (L := L) hp n
    have hz0 : z ≠ 0 := fun hz ↦ hα0 (hz_eq.trans (by simp [hz]))
    have hmul := (nonsplitElemType_congr hz_eq hα0 (mul_ne_zero hpnz hz0)).trans
      (nonsplitElemType_mul hpnz hz0 (mul_ne_zero hpnz hz0))
    rw [← htype, hω, hpn_t, he2] at hmul; omega
  let w₀ : mainOrder K L p (n - k) :=
    ⟨algebraMap 𝒪[K] L (v : 𝒪[K]) + algebraMap 𝒪[K] L p ^ (n - k) * y,
      mem_mainOrder_iff.mpr ⟨v, y, hy, rfl⟩⟩
  have hw₀_unit : IsUnit w₀ := (isUnit_mainOrder_iff hdim hp (by omega) hy rfl).mpr v.isUnit
  let w : orderUnits K L p (n - k) := (orderUnitsEquiv K L p (n - k)).symm hw₀_unit.unit
  have hα_mul : (α : L) = algebraMap 𝒪[K] L (p ^ k) * (w.1.1 : L) := by
    rw [coe_orderUnitsEquiv_symm_apply, IsUnit.unit_spec, hxy, ha_eq,
      ← map_pow (algebraMap 𝒪[K] L) p n,
      show (p ^ n : 𝒪[K]) = p ^ k * p ^ (n - k) from by rw [← pow_add, Nat.add_sub_of_le hkn.le]]
    simp only [w₀, map_mul, map_pow]; ring
  have hkd : k = d := by
    obtain ⟨hpkz, hpk_t⟩ := nonsplitElemType_algMap_pow (L := L) hp k
    have hα_ic : (⟨(α : L), mainOrder_le_integralClosure p n α.2⟩ : integralClosure 𝒪[K] L) =
        w.1.1 * algebraMap 𝒪[K] _ (p ^ k) := Subtype.ext (by
      change (α : L) = (w.1.1 : L) * algebraMap 𝒪[K] L (p ^ k)
      rw [hα_mul, mul_comm])
    have hmul := (nonsplitElemType_congr hα_ic hα0 (mul_ne_zero w.1.isUnit.ne_zero hpkz)).trans
      ((nonsplitElemType_unit_mul w.1 hpkz _).trans hpk_t)
    rw [← htype, hω, he2] at hmul; omega
  subst hkd
  exact ⟨α, w, hα, hα_mul⟩

/-- **Theorem 8 (`thm: vertices at distance n`, ideal-to-orbit part)**: for `d < n`, every
principal rank-2 ideal `I` of `𝒪_n` of low type `2 * d` maps to `[u_α 𝒪_n]` for a unique
`α : UnitIndex K ι₀ d n`. -/
theorem ramified_low_ideal_mem_orbit {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {n d : ℕ} (hdn : d < n) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal)
    (hω : nonsplitIdealType I hpr = 2 * d) :
    ∃! α : UnitIndex K ι₀ d n,
      idealVertex hdim hΔ hp I hpr =
        mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
          mainOrderVertex hp n := by
  obtain ⟨α₀, w, hα₀, hmul⟩ := low_ideal_exists_orderUnit_gen hdim hram hp hdn I hpr hω
  have hI_eq := idealVertex_smul_algMap_pow hdim hΔ hp I hpr hα₀ d
    (g := integralClosureUnitHom K L w.1) (by rw [hmul, coe_integralClosureUnitHom])
  have hbij := bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hdn.le
  obtain ⟨α, hα⟩ := hbij.2 (QuotientGroup.mk w)
  have hw_mem : (unitOfIndex hdim hp hΔ rep0 d n α).1⁻¹ * w.1 ∈ orderUnits K L p n := by
    have hq := QuotientGroup.eq.mp hα
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  have hI_tgt : idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ
      (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
      mainOrderVertex hp n :=
    hI_eq.trans ((unit_mulLeftGL_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hw_mem).symm
  refine ⟨α, hI_tgt, fun β hβ ↦ ?_⟩
  apply hbij.1; apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact (unit_mulLeftGL_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mp (hβ.symm.trans hI_tgt)

/-- **Theorem 8 (`thm: vertices at distance n`, `1 ≤ d < n`)**: the orbit
`{[u_α 𝒪_n] | α ∈ I_d(n)}` equals the vertices at distance `d` from `[𝒪_{n-d}]` whose
geodesic from `[𝒪_{n-d}]` avoids `[𝒪_{n-d-1}]`. -/
theorem ramified_low_ideal_vertices_eq_branch {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0)
    (hrep0 : Function.Bijective (fun t : ι₀ ↦ (QuotientGroup.mk (rep0 t) :
      orderUnits K L p 0 ⧸ (orderUnits K L p 1).subgroupOf (orderUnits K L p 0))))
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let r₀ := mainOrderVertex hp (n - d)
    let r₁ := mainOrderVertex hp (n - d - 1)
    let S := Set.range (fun α : UnitIndex K ι₀ d n ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n)
    S = {v | G.dist r₀ v = d ∧ G.dist r₁ v = d + 1} ∧
      S = {v | G.dist r₀ v = d ∧ ∀ w : G.Walk r₀ v, w.IsPath → r₁ ∉ w.support} := by
  intro G r₀ r₁ S
  have hadj : G.Adj r₀ r₁ := by
    have hadj' := isAdjacent_mainOrderVertex_succ hp (n - d - 1)
    rw [show n - d - 1 + 1 = n - d by omega] at hadj'
    exact ((BruhatTits.vertexGraph_adj_iff _).mpr hadj').symm
  have hsub : S ⊆ {v | G.dist r₀ v = d ∧ G.dist r₁ v = d + 1} := by
    rintro _ ⟨α, rfl⟩
    have hu := (unitOfIndex hdim hp hΔ rep0 d n α).2
    have hfix0 := mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp (k := n - d) le_rfl hu
    have hfix1 :=
      mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp (k := n - d - 1) (Nat.sub_le _ 1) hu
    refine ⟨?_, ?_⟩
    · dsimp only [r₀]; conv_lhs => rw [← hfix0]
      rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_eq_sub_of_le (Nat.sub_le n d)]
      omega
    · dsimp only [r₁]; conv_lhs => rw [← hfix1]
      rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_eq_sub_of_le (by omega)]
      omega
  let f : UnitIndex K ι₀ d n → BruhatTits.LatticeVertex 𝒪[K] K 2 := fun α ↦
    mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
      mainOrderVertex hp n
  have hinj : Function.Injective f := fun α β h ↦ by
    apply (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 hdn.le).1
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (unit_mulLeftGL_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mp h
  let _ := btLocallyFinite hp
  have _ := finite_quotient_orderUnits (K := K) (L := L) hdim hp (n - d) n
  have _ : Finite (UnitIndex K ι₀ d n) :=
    Finite.of_equiv _ (unitOfIndexEquiv hdim hp hΔ rep0 hrep0 hdn.le).symm
  obtain ⟨-, hfin_tgt, hcard_tgt⟩ := mem_branchSphere_ncard_compl (btVertexGraph_isTree hp)
    (btVertexGraph_isRegularOfDegree hp) hadj hd1
  have hS_eq : S = {v | G.dist r₀ v = d ∧ G.dist r₁ v = d + 1} :=
    Set.eq_of_subset_of_ncard_le hsub (by
      change (Set.range f).ncard ≥ _
      rw [Set.ncard_range_of_injective hinj, natCard_unitIndex hdim hp hΔ rep0 hrep0 hdn.le,
        relIndex_orderUnits_sub_of_lt hdim hp hdn, hcard_tgt]) hfin_tgt
  have hwalk : {v | G.dist r₀ v = d ∧ G.dist r₁ v = d + 1} =
      {v | G.dist r₀ v = d ∧ ∀ w : G.Walk r₀ v, w.IsPath → r₁ ∉ w.support} := by
    ext v; exact isTree_dist_adj_add_one_iff_avoid (btVertexGraph_isTree hp) hadj d v
  exact ⟨hS_eq, hS_eq.trans hwalk⟩

/-- **Theorem 8 (`thm: vertices at distance n`, `d = 0`)**: at `d = 0`, the orbit
`{[u_α 𝒪_n] | α ∈ I_0(n)}` is the singleton `{[𝒪_n]}` (distance `0` from `[𝒪_n]`). -/
theorem ramified_low_ideal_vertices_zero {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {ι₀ : Type u}
    (rep0 : ι₀ → orderUnits K L p 0) (n : ℕ) :
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let S := Set.range (fun α : UnitIndex K ι₀ 0 n ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 0 n α).1) •
        mainOrderVertex hp n)
    S = {mainOrderVertex hp n} ∧ S = {v | G.dist (mainOrderVertex hp n) v = 0} := by
  intro G S
  have hsing : S = {mainOrderVertex hp n} := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨α, rfl⟩; simp [unitOfIndex_zero]
    · rintro rfl; refine ⟨fun i ↦ Fin.elim0 i, ?_⟩; simp [unitOfIndex_zero]
  have hdist : {mainOrderVertex hp n} = {v | G.dist (mainOrderVertex hp n) v = 0} := by
    ext v
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq,
      (btVertexGraph_isTree hp).connected.dist_eq_zero_iff, eq_comm]
  exact ⟨hsing, hsing.trans hdist⟩

/-- **Theorem 8 (`thm: vertices at distance n`, layer & realizability)**: for `d < n`, every
vertex in `{[u_α 𝒪_n] | α ∈ I_d(n)}` lies in `(ramifiedBuildingBT hp).layer n` with basin
projection `[𝒪_0]`, and represents a principal rank-2 ideal of `𝒪_n` of low type `2 * d`. -/
theorem ramified_low_ideal_vertices_mem_layer_and_realized {K : Type u} {L : Type v} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {ι₀ : Type u} (rep0 : ι₀ → orderUnits K L p 0)
    {n d : ℕ} (hdn : d < n) {v : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hv : v ∈ Set.range (fun α : UnitIndex K ι₀ d n ↦
      mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n)) :
    v ∈ (ramifiedBuildingBT hp).layer n ∧
      (ramifiedBuildingBT hp).basinProj v = mainOrderVertex hp 0 ∧
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        nonsplitIdealType I hpr = 2 * d ∧ idealVertex hdim hΔ hp I hpr = v := by
  obtain ⟨α, rfl⟩ := hv
  let uπ : Lˣ := (isUnit_coe_of_irreducible hπ).unit
  have huπ : (uπ : L) = (π : L) := (isUnit_coe_of_irreducible hπ).unit_spec
  have hfix := ramified_unitOfIndex_fixes_zero_and_pi hdim hram hp hπ hΔ hΔ_coe huπ rep0 d n α
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hd0 : G.dist (mainOrderVertex hp 0)
      (mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n) = n := by
    conv_lhs => rw [← hfix.1]
    rw [BruhatTits.dist_smul, dist_mainOrderVertex, Nat.dist_zero_left]
  have hd1 : G.dist (latticeOrderVertex hp (-1))
      (mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 d n α).1) •
        mainOrderVertex hp n) = n + 1 := by
    conv_lhs => rw [← hfix.2.2]
    rw [BruhatTits.dist_smul, mainOrderVertex_def, dist_latticeOrderVertex]; omega
  obtain ⟨hmem, hproj⟩ := (ramified_layer_side_iff_dist hp (.inl ⟨rfl, rfl⟩) n _).mpr ⟨hd0, hd1⟩
  let u := unitOfIndex hdim hp hΔ rep0 d n α
  obtain ⟨a, y, hy, hu_eq⟩ := mem_mainOrder_iff.mp (mem_orderUnits_iff.mp u.2).1
  have hpn : d + (n - d) = n := Nat.add_sub_of_le hdn.le
  let β : mainOrder K L p n :=
    ⟨algebraMap 𝒪[K] L (p ^ d) * (u.1.1 : L), mem_mainOrder_iff.mpr ⟨p ^ d * a, y, hy, by
      rw [hu_eq]
      simp only [map_mul, map_pow, mul_add, ← mul_assoc, ← pow_add, hpn]⟩⟩
  obtain ⟨I, hpr, hsp, hIv⟩ :=
    exists_ideal_of_pow_mul hdim hΔ hp d β (integralClosureUnitHom K L u.1) (by simp [β, u])
  obtain ⟨hβ0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hsp
  have hβ_ic : (⟨(β : L), mainOrder_le_integralClosure p n β.2⟩ : integralClosure 𝒪[K] L) =
      u.1 * algebraMap 𝒪[K] _ (p ^ d) := Subtype.ext (by
    change algebraMap 𝒪[K] L (p ^ d) * (u.1.1 : L) = (u.1.1 : L) * algebraMap 𝒪[K] L (p ^ d)
    ring)
  obtain ⟨hpdz, hpd_t⟩ := nonsplitElemType_algMap_pow (L := L) hp d
  have hω : nonsplitIdealType I hpr = 2 * d := by
    rw [htype, nonsplitElemType_congr hβ_ic hβ0 (mul_ne_zero u.1.isUnit.ne_zero hpdz),
      nonsplitElemType_unit_mul u.1 hpdz _, hpd_t, ramificationIndex_eq_two hdim hram]
  exact ⟨hmem, hproj, I, hpr, hω, hIv⟩

/-- **Repaired Theorem 9 (`thm: Ideals Ram Case`)**: a vertex `v` lies in
`(ramifiedBuildingBT hp).layer n` (i.e., at distance `n` from `{[𝒪_0], [π 𝒪_0]}`) iff `v` is
represented by a principal rank-2 ideal `I` of `𝒪_n`. -/
theorem ramified_idealVertex_mem_layer_iff {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (ramifiedBuildingBT hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v := by
  let uπ : Lˣ := (isUnit_coe_of_irreducible hπ).unit
  have huπ : (uπ : L) = (π : L) := (isUnit_coe_of_irreducible hπ).unit_spec
  let rep0 := ramifiedStepZeroRep hdim hram hp hπ
  have hrep0 := bijective_quotient_ramifiedStepZeroRep hdim hram hp hπ
  constructor
  · intro hv
    have hbasin : (ramifiedBuildingBT hp).basinProj v = mainOrderVertex hp 0 ∨
        (ramifiedBuildingBT hp).basinProj v = latticeOrderVertex hp (-1) := by
      have hm := (ramifiedBuildingBT hp).basinProj_mem v
      rwa [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hbasin with hp0 | hp1
    · have hev := (ramified_high_even_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ rep0
        hrep0 n).1
      have hv' : v ∈ Set.range (fun α : UnitIndex K 𝓀[K] n n ↦
          mulLeftGL hdim hΔ (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
            mainOrderVertex hp n) := hev.symm ▸ ⟨hv, hp0⟩
      obtain ⟨α, rfl⟩ := hv'
      let u := unitOfIndex hdim hp hΔ rep0 n n α
      let β : mainOrder K L p n :=
        ⟨algebraMap 𝒪[K] L (p ^ n) * (u.1.1 : L), mem_mainOrder_iff.mpr ⟨0, (u.1.1 : L), u.1.1.2,
          by rw [map_zero, zero_add, map_pow]⟩⟩
      obtain ⟨I, hpr, -, hIv⟩ :=
        exists_ideal_of_pow_mul hdim hΔ hp n β (integralClosureUnitHom K L u.1) (by simp [β, u])
      exact ⟨I, hpr, hIv⟩
    · have hodd := (ramified_high_odd_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ rep0
        hrep0 n).1
      have hv' : v ∈ Set.range (fun α : UnitIndex K 𝓀[K] n n ↦
          mulLeftGL hdim hΔ
              (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
            mainOrderVertex hp n) := hodd.symm ▸ ⟨hv, hp1⟩
      obtain ⟨α, rfl⟩ := hv'
      let u := unitOfIndex hdim hp hΔ rep0 n n α
      have hpi_ic : (π : L) ∈ integralClosure 𝒪[K] L := by
        rw [← TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π]
        exact (TauCeti.integerRingEquivIntegralClosure K L π).2
      let β : mainOrder K L p n :=
        ⟨algebraMap 𝒪[K] L (p ^ n) * ((uπ : L) * (u.1.1 : L)), mem_mainOrder_iff.mpr
          ⟨0, (uπ : L) * (u.1.1 : L), (integralClosure 𝒪[K] L).mul_mem (huπ ▸ hpi_ic) u.1.1.2,
            by rw [map_zero, zero_add, map_pow]⟩⟩
      obtain ⟨I, hpr, -, hIv⟩ := exists_ideal_of_pow_mul hdim hΔ hp n β
        (uπ * integralClosureUnitHom K L u.1) (by simp [β, u])
      exact ⟨I, hpr, hIv⟩
  · rintro ⟨I, hpr, rfl⟩
    by_cases hhigh : 2 * n ≤ nonsplitIdealType I hpr
    · obtain ⟨hev, hodd⟩ := ramified_even_odd_high_ideal_land hdim hram hp hπ hΔ hΔ_coe I hpr
      rcases Nat.even_or_odd (nonsplitIdealType I hpr) with he | ho
      · exact (hev he).1
      · exact (hodd ho).1
    · have hlow : (QuadType.nonsplit (nonsplitIdealType I hpr)).IsLow
          (TauCeti.ramificationIndex K L) n := by
        rw [QuadType.isLow_nonsplit_iff, ramificationIndex_eq_two hdim hram]; omega
      obtain ⟨d, hd, hωeq⟩ := (nonsplitTypeFiber_low_nonempty_iff hdim hp hlow).mp
        ⟨⟨I, hpr⟩, (mem_nonsplitTypeFiber p n _ ⟨I, hpr⟩).mpr rfl⟩
      rw [ramificationIndex_eq_two hdim hram] at hωeq
      obtain ⟨α, hα, -⟩ :=
        ramified_low_ideal_mem_orbit hdim hram hp hΔ rep0 hrep0 hd I hpr (by omega)
      exact (ramified_low_ideal_vertices_mem_layer_and_realized hdim hram hp hπ hΔ hΔ_coe rep0
        hd ⟨α, hα.symm⟩).1

/-- **Discrepancy 5 (general ramified local field)**: for any `n ≥ 1`, the source theorem
`\label{thm: Ideals Ram Case}` (`L1526`), which prints `{𝒪_0, π 𝒪_n}` in place of `{𝒪_0, π 𝒪_0}`,
fails in both directions:
1. `v_bad := [π 𝒪_n] = [𝒪_{-(n+1)}]` lies in `(ramifiedBuildingBT hp).layer n`, yet its distance
   to `{[𝒪_0], [π 𝒪_n]}` is `0 ≠ n` (and its distance to `[𝒪_0]` is `n + 1 ≠ n`).
2. `[π 𝒪_0] = [𝒪_{-1}]` has distance `1` to `[𝒪_0]` (and at `n = 1`, distance `1` to BOTH
   `[𝒪_0]` and `[π 𝒪_1]`), yet `[π 𝒪_0] ∉ (ramifiedBuildingBT hp).layer 1` and represents no
   principal rank-2 ideal of `𝒪_1`. -/
theorem ramified_ideals_source_discrepancy {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {uπ : Lˣ} (huπ : (uπ : L) = (π : L)) {n : ℕ} (hn : 1 ≤ n) :
    let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
    let v_bad := mulLeftGL hdim hΔ uπ • mainOrderVertex hp n
    let v_pi0 := mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0
    (v_bad ∈ (ramifiedBuildingBT hp).layer n ∧
      (∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v_bad) ∧
      ∀ w ∈ ({mainOrderVertex hp 0, v_bad} : Set (BruhatTits.LatticeVertex 𝒪[K] K 2)),
        G.dist w v_bad ≠ n) ∧
    (G.dist (mainOrderVertex hp 0) v_pi0 = 1 ∧
      G.dist (mulLeftGL hdim hΔ uπ • mainOrderVertex hp 1) v_pi0 = 1 ∧
      v_pi0 ∉ (ramifiedBuildingBT hp).layer 1 ∧
      ¬ ∃ (I : RankTwoIdeal K L p 1) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v_pi0) := by
  intro G v_bad v_pi0
  have hv_bad_eq : v_bad = latticeOrderVertex hp (-(n + 1 : ℤ)) :=
    ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ n
  have hv_pi0_eq : v_pi0 = latticeOrderVertex hp (-1) := by
    have h := ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ 0
    rwa [Nat.cast_zero, zero_add] at h
  have hv_bad_layer : v_bad ∈ (ramifiedBuildingBT hp).layer n := by
    rw [hv_bad_eq]
    have h0 : G.dist (latticeOrderVertex hp (-1)) (latticeOrderVertex hp (-(n + 1 : ℤ))) = n := by
      rw [dist_latticeOrderVertex]; omega
    have h1 : G.dist (mainOrderVertex hp 0) (latticeOrderVertex hp (-(n + 1 : ℤ))) = n + 1 := by
      rw [mainOrderVertex_def, dist_latticeOrderVertex]; omega
    exact ((ramified_layer_side_iff_dist hp (.inr ⟨rfl, rfl⟩) n _).mpr ⟨h0, h1⟩).1
  have hv_bad_ideal : ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      idealVertex hdim hΔ hp I hpr = v_bad :=
    (ramified_idealVertex_mem_layer_iff hdim hram hp hπ hΔ hΔ_coe n v_bad).mp hv_bad_layer
  have hv_bad_dist : ∀ w ∈ ({mainOrderVertex hp 0, v_bad} : Set _), G.dist w v_bad ≠ n := by
    rintro w (rfl | rfl)
    · rw [hv_bad_eq, mainOrderVertex_def, dist_latticeOrderVertex]; omega
    · rw [SimpleGraph.dist_self]; omega
  have hd0_pi0 : G.dist (mainOrderVertex hp 0) v_pi0 = 1 := by
    rw [hv_pi0_eq, mainOrderVertex_def, dist_latticeOrderVertex]; decide
  have hd1_pi0 : G.dist (mulLeftGL hdim hΔ uπ • mainOrderVertex hp 1) v_pi0 = 1 := by
    rw [ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe huπ 1, hv_pi0_eq,
      dist_latticeOrderVertex]
    decide
  have hnot_layer : v_pi0 ∉ (ramifiedBuildingBT hp).layer 1 := fun hmem ↦ by
    have h0 : (ramifiedBuildingBT hp).height v_pi0 = 0 :=
      (ramifiedBuildingBT hp).height_eq_zero_iff.mpr (by
        rw [ramifiedBuildingBT_basin, hv_pi0_eq]; exact .inr rfl)
    have h1 : (ramifiedBuildingBT hp).height v_pi0 = 1 :=
      (ramifiedBuildingBT hp).mem_layer_iff_height_eq.mp hmem
    omega
  have hnot_ideal : ¬ ∃ (I : RankTwoIdeal K L p 1) (hpr : I.ideal.IsPrincipal),
      idealVertex hdim hΔ hp I hpr = v_pi0 := fun ⟨I, hpr, hI⟩ ↦
    hnot_layer ((ramified_idealVertex_mem_layer_iff hdim hram hp hπ hΔ hΔ_coe 1 v_pi0).mpr
      ⟨I, hpr, hI⟩)
  exact ⟨⟨hv_bad_layer, hv_bad_ideal, hv_bad_dist⟩,
    ⟨hd0_pi0, hd1_pi0, hnot_layer, hnot_ideal⟩⟩

/-- **Discrepancy 5 witness (`thm: Ideals Ram Case`)**: explicit counterexample over
`K = ℚ_[3]`, `L = TauCeti.TriadicSqrtThree`, `p = (3 : 𝒪[ℚ_[3]])`, `π = integerSqrtThree`,
and `n = 1`. -/
theorem thm_ideals_ram_source_discrepancy :
    let hp : Irreducible (3 : 𝒪[ℚ_[3]]) := @TauCeti.Padic.irreducible_natCast_self 3 ⟨by decide⟩
    let hdim : Module.finrank ℚ_[3] TauCeti.TriadicSqrtThree = 2 :=
      TauCeti.TriadicSqrtThree.finrank_eq_two
    let hram : TauCeti.IsTotallyRamified ℚ_[3] TauCeti.TriadicSqrtThree :=
      TauCeti.TriadicSqrtThree.isTotallyRamified
    let π := TauCeti.TriadicSqrtThree.integerSqrtThree
    let hπ : Irreducible π := TauCeti.TriadicSqrtThree.irreducible_integerSqrtThree
    let Δ := TauCeti.integerRingEquivIntegralClosure ℚ_[3] TauCeti.TriadicSqrtThree π
    let hΔ : Algebra.adjoin 𝒪[ℚ_[3]] {Δ} = ⊤ :=
      ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ
    let uπ : TauCeti.TriadicSqrtThreeˣ := (isUnit_coe_of_irreducible hπ).unit
    let G := BruhatTits.vertexGraph (K := ℚ_[3]) (n := 2) (3 : 𝒪[ℚ_[3]])
      (isUnit_coe_of_irreducible hp)
    let v_bad := mulLeftGL hdim hΔ uπ • mainOrderVertex hp 1
    let v_pi0 := mulLeftGL hdim hΔ uπ • mainOrderVertex hp 0
    (v_bad ∈ (ramifiedBuildingBT hp).layer 1 ∧
      (∃ (I : RankTwoIdeal ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) 1)
          (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v_bad) ∧
      ∀ w ∈ ({mainOrderVertex hp 0, v_bad} :
          Set (BruhatTits.LatticeVertex 𝒪[ℚ_[3]] ℚ_[3] 2)),
        G.dist w v_bad ≠ 1) ∧
    (G.dist (mainOrderVertex hp 0) v_pi0 = 1 ∧
      G.dist v_bad v_pi0 = 1 ∧
      v_pi0 ∉ (ramifiedBuildingBT hp).layer 1 ∧
      ¬ ∃ (I : RankTwoIdeal ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) 1)
          (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v_pi0) := by
  intro hp hdim hram π hπ Δ hΔ uπ
  have hΔ_coe : (Δ : TauCeti.TriadicSqrtThree) = (π : TauCeti.TriadicSqrtThree) :=
    TauCeti.coe_integerRingEquivIntegralClosure_apply
      (K := ℚ_[3]) (M := TauCeti.TriadicSqrtThree) π
  have huπ : (uπ : TauCeti.TriadicSqrtThree) = (π : TauCeti.TriadicSqrtThree) :=
    (isUnit_coe_of_irreducible hπ).unit_spec
  exact ramified_ideals_source_discrepancy hdim hram hp hπ hΔ hΔ_coe huπ le_rfl

end LowIdealsAndTheorem9

end Papers.arxiv_2601_08365

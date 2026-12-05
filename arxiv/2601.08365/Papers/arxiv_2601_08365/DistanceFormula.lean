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

public import Papers.arxiv_2601_08365.VertexTypes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Source-Type Distance Formula (Lemma 6)

Formalizes Lemma 6 (`\label{lem: contribution is distance}`, L1914–1997) of Malors Espinosa and
Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard
Lean axioms:

* `unramified_dist_eq_contrib_sourceType`: in an unramified quadratic extension,
  `G.dist v [𝒪_n] = f * ω(v) = 2 * ω(v)` for all `v ∈ (unramifiedBuildingBT hp).layer n`.
* `ramified_dist_eq_contrib_sourceType`: in a totally ramified quadratic extension,
  `G.dist v [𝒪_n] = ω(v)` for all `v ∈ (ramifiedBuildingBT hp).layer n`.
* `split_dist_eq_contrib_sourceType`: in a split algebra `L ≃ₐ[K] K × K`,
  `G.dist v [𝒪_n] = ω₁(v) + ω₂(v)` for all `v ∈ (splitBuildingBT e hp).layer n`.
* `quad_dist_eq_contrib_sourceType`: unified `QuadType` statement for any reduced 2-dimensional
  `K`-algebra `L`.

## Source correspondence

Corresponds to Lemma `\label{lem: contribution is distance}` of Section 6.2 of
`arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix SimpleGraph ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDiscreteValuationRing (addVal addVal_def addVal_eq_top_iff)

namespace Papers.arxiv_2601_08365

universe u v

/-! ### 1. Tree distance helpers and Lemma 6 -/

section Lemma6

section TreeHelpers

private lemma isTree_dist_eq_add_of_adj_dist_add_one {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) {r s v x : V} (hadj : G.Adj r s) (hsv : G.dist s v = G.dist r v + 1)
    (hrx : G.dist r x = G.dist s x + 1) : G.dist v x = G.dist v r + G.dist r x := by
  obtain ⟨p₁, hp₁, hlen₁⟩ := hTree.connected.exists_path_of_dist v r
  obtain ⟨p₂, hp₂, hlen₂⟩ := hTree.connected.exists_path_of_dist s x
  have hr_nmem : r ∉ p₂.support := by
    intro hr_mem
    have hsp := isTree_dist_eq_add_of_mem_support hTree hp₂ hr_mem
    rw [dist_eq_one_iff_adj.mpr hadj.symm] at hsp
    omega
  have hq : (Walk.cons hadj p₂).IsPath := Walk.IsPath.cons hp₂ hr_nmem
  have happ : (p₁.append (Walk.cons hadj p₂)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp₁, hq.tail, fun z hz₁ hz₂ ↦ ?_⟩
    have hz₂' : z ∈ p₂.support := by simpa using hz₂
    have hsp₁ := isTree_dist_eq_add_of_mem_support hTree hp₁ hz₁
    have hsp₂ := isTree_dist_eq_add_of_mem_support hTree hp₂ hz₂'
    rcases hTree.dist_eq_dist_add_one_of_adj z hadj with hzr | hzs
    · have htri := hTree.connected.dist_triangle (u := s) (v := z) (w := v)
      rw [G.dist_comm (u := v) (v := r), G.dist_comm (u := z) (v := r)] at hsp₁
      rw [G.dist_comm (u := z) (v := r)] at hzr
      rw [G.dist_comm (u := s) (v := z), G.dist_comm (u := z) (v := v)] at htri
      omega
    · have htri := hTree.connected.dist_triangle (u := r) (v := z) (w := x)
      rw [G.dist_comm (u := s) (v := z)] at hsp₂
      rw [G.dist_comm (u := r) (v := z)] at htri
      omega
  have hlen := isTree_length_eq_dist hTree happ
  rw [Walk.length_append, Walk.length_cons, hlen₁, hlen₂] at hlen
  omega

private lemma isTree_ray_gate_of_dist {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree)
    {o : ℕ → V} (hdist : ∀ i j : ℕ, G.dist (o i) (o j) = Nat.dist i j) {v : V} {n : ℕ}
    (hv0 : G.dist (o 0) v = n) :
    ∃ k ≤ n,
      G.dist (o k) v = n - k ∧
        (1 ≤ k → G.dist (o (k - 1)) v = n - k + 1) ∧
        G.dist v (o n) = 2 * (n - k) := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ G.dist (o k) v + k = n
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by simpa⟩
  let k := S.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_eq : G.dist (o k) v = n - k := by
    have h := (Finset.mem_filter.mp hk_mem).2; omega
  have hpred : 1 ≤ k → G.dist (o (k - 1)) v = n - k + 1 := fun hk1 ↦ by
    have htri₁ := hTree.connected.dist_triangle (u := o 0) (v := o (k - 1)) (w := v)
    have htri₂ := hTree.connected.dist_triangle (u := o (k - 1)) (v := o k) (w := v)
    rw [hdist 0 (k - 1), Nat.dist_zero_left] at htri₁
    rw [hdist (k - 1) k, Nat.dist_eq_sub_of_le (Nat.sub_le k 1)] at htri₂
    omega
  have hvn : G.dist v (o n) = 2 * (n - k) := by
    rcases eq_or_lt_of_le hk_le with hkn | hk_lt
    · have hk0 : n - k = 0 := by omega
      rw [hk0, mul_zero]; rw [hkn, Nat.sub_self] at hk_eq; rw [G.dist_comm, hk_eq]
    · have hadj : G.Adj (o k) (o (k + 1)) := by
        rw [← dist_eq_one_iff_adj, hdist k (k + 1), Nat.dist_eq_sub_of_le (Nat.le_succ k)]; omega
      have hk1_nmem : k + 1 ∉ S := fun h ↦ by
        have := Finset.le_max' S (k + 1) h; omega
      have hk1_ne : G.dist (o (k + 1)) v + (k + 1) ≠ n := fun heq ↦
        hk1_nmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      have hsv : G.dist (o (k + 1)) v = G.dist (o k) v + 1 := by
        rcases hTree.dist_eq_dist_add_one_of_adj v hadj with h | h
        · rw [G.dist_comm (u := v) (v := o k), G.dist_comm (u := v) (v := o (k + 1))] at h
          omega
        · rw [G.dist_comm (u := v) (v := o (k + 1)), G.dist_comm (u := v) (v := o k)] at h
          exact h
      have hrx : G.dist (o k) (o n) = G.dist (o (k + 1)) (o n) + 1 := by
        rw [hdist k n, hdist (k + 1) n, Nat.dist_eq_sub_of_le hk_le,
          Nat.dist_eq_sub_of_le hk_lt]
        omega
      have hgate := isTree_dist_eq_add_of_adj_dist_add_one hTree hadj hsv hrx
      rw [G.dist_comm (u := v) (v := o k), hk_eq, hdist k n, Nat.dist_eq_sub_of_le hk_le] at hgate
      omega
  exact ⟨k, hk_le, hk_eq, hpred, hvn⟩

end TreeHelpers

section IdealHelpers

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma scalar_smul_latticeVertex {K : Type*} [Field K] [ValuativeRel K] (c : Kˣ)
    (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c • v = v := by
  obtain ⟨L₀, rfl⟩ := BruhatTits.LatticeVertex.mk_surjective v
  rw [BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.mk_scalar_smul]

private def topRankTwoIdeal {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) : RankTwoIdeal K L p n where
  ideal := ⊤
  finite_quotient :=
    have : Subsingleton (mainOrder K L p n ⧸ (⊤ : Ideal _)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    Finite.of_subsingleton

private lemma topRankTwoIdeal_isPrincipal {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] (p : 𝒪[K]) (n : ℕ) :
    (topRankTwoIdeal (K := K) (L := L) p n).ideal.IsPrincipal :=
  ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩

private lemma idealVertex_top {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    idealVertex hdim hΔ hp (topRankTwoIdeal p n) (topRankTwoIdeal_isPrincipal p n) =
      mainOrderVertex hp n := by
  rw [idealVertex_eq_smul hdim hΔ hp _ _ Ideal.span_singleton_one.symm (by simp)]
  have hu : (isUnit_one (M := L)).unit = 1 := Units.ext rfl
  rw [hu, map_one, one_smul]

private lemma nonsplitIdealType_top {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L]
    (p : 𝒪[K]) (n : ℕ) :
    nonsplitIdealType (topRankTwoIdeal (K := K) (L := L) p n)
      (topRankTwoIdeal_isPrincipal p n) = 0 := by
  obtain ⟨h1, ht⟩ := nonsplitIdealType_eq_nonsplitElemType (topRankTwoIdeal (K := K) (L := L) p n)
    (topRankTwoIdeal_isPrincipal p n) Ideal.span_singleton_one.symm
  exact ht.trans ((nonsplitElemType_congr rfl h1 one_ne_zero).trans nonsplitElemType_one)

private lemma splitIdealType_top {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) (p : 𝒪[K])
    (n : ℕ) :
    splitIdealType e (topRankTwoIdeal (K := K) (L := L) p n)
      (topRankTwoIdeal_isPrincipal p n) = (0, 0) := by
  obtain ⟨h1, ht⟩ := splitIdealType_eq_splitElemType e (topRankTwoIdeal (K := K) (L := L) p n)
    (topRankTwoIdeal_isPrincipal p n) Ideal.span_singleton_one.symm
  exact ht.trans ((splitElemType_congr e rfl h1 isUnit_one).trans (splitElemType_one e))

private lemma idealVertex_of_pow_mul_unit {K L : Type*} [Field K] [ValuativeRel K]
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
  let c : Kˣ := (isUnit_coe_of_irreducible hp).unit ^ d
  have hc : (c : K) = (p : K) ^ d :=
    (Units.val_pow_eq_pow_val _ d).trans (congrArg (· ^ d) (IsUnit.unit_spec _))
  have hunit_eq : hz_unit.unit = Units.map (algebraMap K L : K →* L) c * g := Units.ext <| by
    rw [IsUnit.unit_spec, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, hc]
    change algebraMap 𝒪[K] L (p ^ d) * (g : L) = algebraMap K L ((p : K) ^ d) * (g : L)
    rw [algMap_int_eq, SubmonoidClass.coe_pow]
  refine ⟨I, hpr, z₀, rfl, rfl, ?_⟩
  rw [idealVertex_eq_smul hdim hΔ hp I hpr rfl hz_unit, hunit_eq, map_mul, mul_smul,
    mulLeftGL_algebraMap, scalar_smul_latticeVertex]

private lemma untop_addVal_pow {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {p : R} (hp : Irreducible p) (d : ℕ) :
    WithTop.untop (addVal R (p ^ d)) (mt addVal_eq_top_iff.mp (pow_ne_zero d hp.ne_zero)) = d :=
  Nat.cast_injective (R := ℕ∞)
    ((WithTop.coe_untop _ _).trans (addVal_def (p ^ d) 1 hp d (by simp)))

private lemma nonsplit_exists_high_ideal_of_unit {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (u : (integralClosure 𝒪[K] L)ˣ) :
    ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      nonsplitIdealType I hpr = n * TauCeti.ramificationIndex K L ∧
        idealVertex hdim hΔ hp I hpr =
          mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp n := by
  have hz_mem : algebraMap 𝒪[K] L (p ^ n) * (integralClosureUnitHom K L u : L) ∈
      mainOrder K L p n := mem_mainOrder_iff.mpr ⟨0, (u.1 : L), u.1.2, by simp [map_pow]⟩
  obtain ⟨I, hpr, z₀, hsp, hz₀, hvert⟩ :=
    idealVertex_of_pow_mul_unit hdim hΔ hp (integralClosureUnitHom K L u) hz_mem
  obtain ⟨hz₀0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hsp
  have hz_ic : (⟨(z₀ : L), mainOrder_le_integralClosure p n z₀.2⟩ : integralClosure 𝒪[K] L) =
      u.1 * algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ n) := Subtype.ext <| by
    rw [hz₀, coe_integralClosureUnitHom, Subalgebra.coe_mul, mul_comm]; rfl
  have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have hpn_ic0 : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ n) ≠ 0 := fun h ↦
    coe_ne_zero hpn0 ((algebraMap K L).injective
      (by simpa [algMap_int_eq] using congrArg Subtype.val h))
  refine ⟨I, hpr, ?_, hvert⟩
  rw [htype, nonsplitElemType_congr hz_ic hz₀0 (mul_ne_zero u.isUnit.ne_zero hpn_ic0),
    nonsplitElemType_unit_mul u hpn_ic0 _, nonsplitElemType_algebraMap hpn0 hpn_ic0,
    untop_addVal_pow hp n, mul_comm]

private lemma dist_le_two_mul_of_dist_sub {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : 𝒪[K]} (hp : Irreducible p)
    {n d' : ℕ} {v : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hv : (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        (mainOrderVertex hp (n - d')) v = d') :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        v (mainOrderVertex hp n) ≤ 2 * d' := by
  have htri := (btVertexGraph_isTree hp).connected.dist_triangle
    (u := v) (v := mainOrderVertex hp (n - d')) (w := mainOrderVertex hp n)
  rw [SimpleGraph.dist_comm (u := v) (v := mainOrderVertex hp (n - d')), hv,
    dist_mainOrderVertex, Nat.dist_eq_sub_of_le (Nat.sub_le n d')] at htri
  omega

end IdealHelpers

/-! #### Lemma 6: Unramified case -/

/-- **Lemma 6 (`\label{lem: contribution is distance}`, unramified case)**: for every vertex
`v ∈ (unramifiedBuildingBT hp).layer n`, `G.dist v [𝒪_n] = f * ω(v) = 2 * ω(v)`. -/
theorem unramified_dist_eq_contrib_sourceType {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) [TauCeti.IsUnramified K L]
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} {v : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hv : v ∈ (unramifiedBuildingBT hp).layer n) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        v (mainOrderVertex hp n) =
      TauCeti.inertiaDegree K L * nonsplitSourceType hdim hΔ hp n v := by
  let _ := btLocallyFinite hp
  let B := unramifiedBuildingBT hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hf : TauCeti.inertiaDegree K L = 2 :=
    TauCeti.IsUnramified.inertiaDegree_eq_finrank.trans hdim
  have he : TauCeti.ramificationIndex K L = 1 := TauCeti.IsUnramified.ramificationIndex_eq_one
  have hv0 : G.dist (mainOrderVertex hp 0) v = n := by
    have hproj : B.basinProj v = mainOrderVertex hp 0 := by
      have hmem := B.basinProj_mem v
      rwa [show B.basin = {mainOrderVertex hp 0} from unramifiedBuildingBT_basin hp,
        Set.mem_singleton_iff] at hmem
    rw [G.dist_comm, ← hproj, ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv]
  obtain ⟨k, hk_le, hkv, hkpred, hdist⟩ :=
    isTree_ray_gate_of_dist (btVertexGraph_isTree hp) (dist_mainOrderVertex hp) hv0
  let d := n - k
  have hlow_dist : ∀ {d' : ℕ} (hd' : d' < n) (I : RankTwoIdeal K L p n)
      (hpr : I.ideal.IsPrincipal),
      idealVertex hdim hΔ hp I hpr = v → nonsplitIdealType I hpr = d' →
        G.dist v (mainOrderVertex hp n) ≤ 2 * d' := by
    intro d' hd' I hpr hIv hIt
    rcases Nat.eq_zero_or_pos d' with rfl | hd'pos
    · have hsing := unramified_unitOfIndex_range_zero hdim hΔ hp (defaultStepZeroRep hdim hp) n
      obtain ⟨α, hα, -⟩ := unramified_low_ideal_eq_unitOfIndex hdim hΔ hp
        (defaultStepZeroRep hdim hp) (bijective_quotient_defaultStepZeroRep hdim hp) hd' I hpr hIt
      have hv_eq : v = mainOrderVertex hp n := by
        have hmem : v ∈ ({mainOrderVertex hp n} : Set _) :=
          hsing ▸ ⟨α, (hIv.symm.trans hα).symm⟩
        exact Set.mem_singleton_iff.mp hmem
      simp [hv_eq]
    · obtain ⟨α, hα, -⟩ := unramified_low_ideal_eq_unitOfIndex hdim hΔ hp
        (defaultStepZeroRep hdim hp) (bijective_quotient_defaultStepZeroRep hdim hp) hd' I hpr hIt
      have hbr := (unramified_low_ideal_vertices_eq_branch hdim hΔ hp (defaultStepZeroRep hdim hp)
        (bijective_quotient_defaultStepZeroRep hdim hp) hd'pos hd').1
      have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d')) w = d' ∧
          G.dist (mainOrderVertex hp (n - d' - 1)) w = d' + 1} :=
        hbr ▸ ⟨α, (hIv.symm.trans hα).symm⟩
      exact dist_le_two_mul_of_dist_sub hp hv_mem.1
  have hω_min : ∀ {ω' : ℕ}, ω' = d → (∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      idealVertex hdim hΔ hp I hpr = v ∧ nonsplitIdealType I hpr = ω') →
      nonsplitSourceType hdim hΔ hp n v = d := by
    intro ω' hω' ⟨I, hpr, hIv, hIt⟩
    subst hω'
    have hne : (nonsplitVertexTypeSet hdim hΔ hp n v).Nonempty :=
      ⟨d, (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v d).mpr ⟨I, hpr, hIv, hIt⟩⟩
    have hle : nonsplitSourceType hdim hΔ hp n v ≤ d :=
      nonsplitSourceType_le hdim hΔ hp n v
        ((mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v d).mpr ⟨I, hpr, hIv, hIt⟩)
    by_contra hneq
    have hlt : nonsplitSourceType hdim hΔ hp n v < d := Nat.lt_of_le_of_ne hle hneq
    obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
      (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v _).mp
        (nonsplitSourceType_mem hdim hΔ hp n v hne)
    have hbound := hlow_dist (lt_of_lt_of_le hlt (Nat.sub_le n k)) I₀ hpr₀ hI₀v hI₀t
    change G.dist v (mainOrderVertex hp n) = 2 * d at hdist
    omega
  have hsrc : nonsplitSourceType hdim hΔ hp n v = d := by
    rcases eq_or_lt_of_le hk_le with hkn | hk_lt
    · have hd0 : d = 0 := by omega
      have hv_eq : v = mainOrderVertex hp n :=
        ((btVertexGraph_isTree hp).connected.dist_eq_zero_iff.mp
          (by rw [hkn, Nat.sub_self] at hkv; exact hkv)).symm
      subst hv_eq
      exact hω_min hd0.symm ⟨topRankTwoIdeal p n, topRankTwoIdeal_isPrincipal p n,
        idealVertex_top hdim hΔ hp n, nonsplitIdealType_top p n⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hdn : d = n := Nat.sub_zero n
        let rep0 := defaultStepZeroRep hdim hp
        let hrep0 := bijective_quotient_defaultStepZeroRep hdim hp
        obtain ⟨-, hrange⟩ := unramified_unitOfIndex_range_eq_layer hdim hΔ hp rep0 hrep0 n
        have hv_mem : v ∈ Set.range (fun α : UnitIndex K (DefaultStepZero K L p) n n ↦
            mulLeftGL hdim hΔ
                (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
              mainOrderVertex hp n) := hrange.symm ▸ hv
        obtain ⟨α, rfl⟩ := hv_mem
        obtain ⟨I, hpr, hIt, hIv⟩ := nonsplit_exists_high_ideal_of_unit hdim hΔ hp n
          (unitOfIndex hdim hp hΔ rep0 n n α).1
        rw [he, mul_one] at hIt
        exact hω_min hdn.symm ⟨I, hpr, hIv, hIt⟩
      · have hd1 : 1 ≤ d := by omega
        have hdn : d < n := by omega
        have hk_sub : n - d = k := by omega
        have hbr := (unramified_low_ideal_vertices_eq_branch hdim hΔ hp (defaultStepZeroRep hdim hp)
          (bijective_quotient_defaultStepZeroRep hdim hp) hd1 hdn).1
        have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d)) w = d ∧
            G.dist (mainOrderVertex hp (n - d - 1)) w = d + 1} := by
          rw [hk_sub]; exact ⟨hkv, hkpred hk_pos⟩
        rw [← hbr] at hv_mem
        obtain ⟨α, hα⟩ := hv_mem
        obtain ⟨I, hpr, hIt, hIv⟩ := unramified_exists_low_ideal_of_unitOfIndex hdim hΔ hp
          (defaultStepZeroRep hdim hp) hdn α
        exact hω_min rfl ⟨I, hpr, hIv.trans hα, hIt⟩
  rw [hf, hsrc, hdist]

/-! #### Lemma 6: Ramified case -/

/-- **Lemma 6 (`\label{lem: contribution is distance}`, ramified case)**: for every vertex
`v ∈ (ramifiedBuildingBT hp).layer n`, `G.dist v [𝒪_n] = ω(v) = f * ω(v)`. -/
theorem ramified_dist_eq_contrib_sourceType {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {n : ℕ} {v : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hv : v ∈ (ramifiedBuildingBT hp).layer n) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        v (mainOrderVertex hp n) = nonsplitSourceType hdim hΔ hp n v := by
  let _ := btLocallyFinite hp
  let B := ramifiedBuildingBT hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  let rep0 := ramifiedStepZeroRep hdim hram hp hπ
  have hrep0 := bijective_quotient_ramifiedStepZeroRep hdim hram hp hπ
  have he2 : TauCeti.ramificationIndex K L = 2 :=
    ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram).trans hdim
  let uπ : Lˣ := (isUnit_coe_of_irreducible hπ).unit
  have huπ : (uπ : L) = (π : L) := (isUnit_coe_of_irreducible hπ).unit_spec
  have hbasin : B.basinProj v = mainOrderVertex hp 0 ∨
      B.basinProj v = latticeOrderVertex hp (-1) := by
    have hm := B.basinProj_mem v
    rwa [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hbasin with hproj0 | hproj1
  · have hv0 : G.dist (mainOrderVertex hp 0) v = n := by
      rw [G.dist_comm, ← hproj0, ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv]
    obtain ⟨k, hk_le, hkv, hkpred, hdist⟩ :=
      isTree_ray_gate_of_dist (btVertexGraph_isTree hp) (dist_mainOrderVertex hp) hv0
    let d := n - k
    have hlow_dist : ∀ {d' : ℕ} (hd' : d' < n) (I : RankTwoIdeal K L p n)
        (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v → nonsplitIdealType I hpr = 2 * d' →
          G.dist v (mainOrderVertex hp n) ≤ 2 * d' := by
      intro d' hd' I hpr hIv hIt
      obtain ⟨α, hα, -⟩ :=
        ramified_low_ideal_mem_orbit hdim hram hp hΔ rep0 hrep0 hd' I hpr hIt
      rcases Nat.eq_zero_or_pos d' with rfl | hd'pos
      · have hsing := (ramified_low_ideal_vertices_zero hdim hp hΔ rep0 n).1
        have hv_eq : v = mainOrderVertex hp n :=
          Set.mem_singleton_iff.mp (hsing ▸ ⟨α, (hIv.symm.trans hα).symm⟩)
        simp [hv_eq]
      · have hbr := (ramified_low_ideal_vertices_eq_branch hdim hp hΔ rep0 hrep0 hd'pos hd').1
        have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d')) w = d' ∧
            G.dist (mainOrderVertex hp (n - d' - 1)) w = d' + 1} :=
          hbr ▸ ⟨α, (hIv.symm.trans hα).symm⟩
        exact dist_le_two_mul_of_dist_sub hp hv_mem.1
    have hω_min : ∀ {ω' : ℕ}, ω' = 2 * d →
        (∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
          idealVertex hdim hΔ hp I hpr = v ∧ nonsplitIdealType I hpr = ω') →
        nonsplitSourceType hdim hΔ hp n v = 2 * d := by
      intro ω' hω' ⟨I, hpr, hIv, hIt⟩
      subst hω'
      have hne : (nonsplitVertexTypeSet hdim hΔ hp n v).Nonempty :=
        ⟨2 * d, (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v (2 * d)).mpr ⟨I, hpr, hIv, hIt⟩⟩
      have hle : nonsplitSourceType hdim hΔ hp n v ≤ 2 * d :=
        nonsplitSourceType_le hdim hΔ hp n v
          ((mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v (2 * d)).mpr ⟨I, hpr, hIv, hIt⟩)
      by_contra hneq
      have hlt : nonsplitSourceType hdim hΔ hp n v < 2 * d := Nat.lt_of_le_of_ne hle hneq
      obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
        (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v _).mp
          (nonsplitSourceType_mem hdim hΔ hp n v hne)
      have hlow : (QuadType.nonsplit (nonsplitIdealType I₀ hpr₀)).IsLow
          (TauCeti.ramificationIndex K L) n := by
        rw [QuadType.isLow_nonsplit_iff, he2]; omega
      obtain ⟨d', hd', hωeq⟩ := (nonsplitTypeFiber_low_nonempty_iff hdim hp hlow).mp
        ⟨⟨I₀, hpr₀⟩, (mem_nonsplitTypeFiber p n _ ⟨I₀, hpr₀⟩).mpr rfl⟩
      rw [he2] at hωeq
      have hbound := hlow_dist hd' I₀ hpr₀ hI₀v (hωeq.trans (mul_comm d' 2))
      change G.dist v (mainOrderVertex hp n) = 2 * d at hdist
      omega
    have hsrc : nonsplitSourceType hdim hΔ hp n v = 2 * d := by
      rcases eq_or_lt_of_le hk_le with hkn | hk_lt
      · have hd0 : 2 * d = 0 := by omega
        have hv_eq : v = mainOrderVertex hp n :=
          ((btVertexGraph_isTree hp).connected.dist_eq_zero_iff.mp
            (by rw [hkn, Nat.sub_self] at hkv; exact hkv)).symm
        subst hv_eq
        exact hω_min hd0.symm ⟨topRankTwoIdeal p n, topRankTwoIdeal_isPrincipal p n,
          idealVertex_top hdim hΔ hp n, nonsplitIdealType_top p n⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hdn : 2 * d = 2 * n := by simp [d]
          have hev := (ramified_high_even_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ
            rep0 hrep0 n).1
          have hv_mem : v ∈ Set.range (fun α : UnitIndex K 𝓀[K] n n ↦
              mulLeftGL hdim hΔ
                (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
                mainOrderVertex hp n) := hev.symm ▸ ⟨hv, hproj0⟩
          obtain ⟨α, rfl⟩ := hv_mem
          obtain ⟨I, hpr, hIt, hIv⟩ := nonsplit_exists_high_ideal_of_unit hdim hΔ hp n
            (unitOfIndex hdim hp hΔ rep0 n n α).1
          rw [he2, mul_comm] at hIt
          exact hω_min hdn.symm ⟨I, hpr, hIv, hIt⟩
        · have hd1 : 1 ≤ d := by omega
          have hdn : d < n := by omega
          have hk_sub : n - d = k := by omega
          have hbr := (ramified_low_ideal_vertices_eq_branch hdim hp hΔ rep0 hrep0 hd1 hdn).1
          have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d)) w = d ∧
              G.dist (mainOrderVertex hp (n - d - 1)) w = d + 1} := by
            rw [hk_sub]; exact ⟨hkv, hkpred hk_pos⟩
          rw [← hbr] at hv_mem
          obtain ⟨I, hpr, hIt, hIv⟩ := (ramified_low_ideal_vertices_mem_layer_and_realized
            hdim hram hp hπ hΔ hΔ_coe rep0 hdn hv_mem).2.2
          exact hω_min rfl ⟨I, hpr, hIv, hIt⟩
    rw [hsrc, hdist]
  · have hproj_n : B.basinProj (mainOrderVertex hp n) = mainOrderVertex hp 0 := by
      simpa using (ramifiedWayOutBT hp).basinProj_vertex n
    have hne_proj : B.basinProj v ≠ B.basinProj (mainOrderVertex hp n) := by
      rw [hproj1, hproj_n, mainOrderVertex_def]
      exact fun h ↦ absurd (latticeOrderVertex_injective hp h) (by decide)
    have hdist : G.dist v (mainOrderVertex hp n) = 2 * n + 1 := by
      have hgate := B.dist_eq_of_basinProj_ne hne_proj
      have hhn : B.height (mainOrderVertex hp n) = n := by
        simpa using (ramifiedWayOutBT hp).height_vertex n
      rw [G.dist_comm (u := B.basinProj (mainOrderVertex hp n)), ← B.height_eq_dist_basinProj,
        ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv, hhn, hproj1,
        hproj_n] at hgate
      simp only [mainOrderVertex_def] at hgate
      rw [dist_latticeOrderVertex, ← mainOrderVertex_def] at hgate
      change G.dist v (mainOrderVertex hp n) = _ at hgate
      change G.dist v (mainOrderVertex hp n) = 2 * n + 1
      omega
    have hodd_side := (ramified_high_odd_vertices_eq_layer_side hdim hram hp hπ hΔ hΔ_coe huπ
      rep0 hrep0 n).1
    have hv_mem : v ∈ Set.range (fun α : UnitIndex K 𝓀[K] n n ↦
        mulLeftGL hdim hΔ
          (uπ * integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1) •
          mainOrderVertex hp n) := hodd_side.symm ▸ ⟨hv, hproj1⟩
    obtain ⟨α, rfl⟩ := hv_mem
    let u := (unitOfIndex hdim hp hΔ rep0 n n α).1
    let v₀ := mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L u) • mainOrderVertex hp n
    have hpi_ic : (π : L) ∈ integralClosure 𝒪[K] L := by
      rw [← TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π]
      exact (TauCeti.integerRingEquivIntegralClosure K L π).2
    let π_ic : integralClosure 𝒪[K] L := ⟨(π : L), hpi_ic⟩
    have hz_mem : algebraMap 𝒪[K] L (p ^ n) * ((uπ * integralClosureUnitHom K L u : Lˣ) : L) ∈
        mainOrder K L p n := mem_mainOrder_iff.mpr ⟨0, (π : L) * (u.1 : L),
      (integralClosure 𝒪[K] L).mul_mem hpi_ic u.1.2, by
      rw [map_zero, zero_add, map_pow, Units.val_mul, huπ, coe_integralClosureUnitHom]⟩
    obtain ⟨I, hpr, z₀, hsp, hz₀, hIv⟩ :=
      idealVertex_of_pow_mul_unit hdim hΔ hp (uπ * integralClosureUnitHom K L u) hz_mem
    obtain ⟨hz₀0, htype⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hsp
    have hπ0 : π_ic ≠ 0 := fun h ↦
      hπ.ne_zero (Subtype.ext (by simpa [π_ic] using congrArg Subtype.val h))
    have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
    have hpn_ic0 : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ n) ≠ 0 := fun h ↦
      coe_ne_zero hpn0 ((algebraMap K L).injective
        (by simpa [algMap_int_eq] using congrArg Subtype.val h))
    have hz_ic : (⟨(z₀ : L), mainOrder_le_integralClosure p n z₀.2⟩ : integralClosure 𝒪[K] L) =
        u.1 * (π_ic * algebraMap 𝒪[K] _ (p ^ n)) := Subtype.ext <| by
      rw [hz₀, Units.val_mul, huπ, coe_integralClosureUnitHom, Subalgebra.coe_mul,
        Subalgebra.coe_mul]
      change _ = (u.1 : L) * ((π : L) * algebraMap 𝒪[K] L (p ^ n)); ring
    have hπ_type : nonsplitElemType π_ic hπ0 = 1 := Nat.cast_injective (R := ℕ∞) <| by
      rw [nonsplitElemType_coe_eq_addVal, Nat.cast_one]
      have hsub : (TauCeti.integerRingEquivIntegralClosure K L).symm π_ic = π :=
        (TauCeti.integerRingEquivIntegralClosure K L).symm_apply_eq.mpr
          (Subtype.ext (TauCeti.coe_integerRingEquivIntegralClosure_apply π).symm)
      rw [hsub]
      exact addVal_def π 1 hπ 1 (by simp)
    have hIt : nonsplitIdealType I hpr = 2 * n + 1 := by
      rw [htype, nonsplitElemType_congr hz_ic hz₀0
          (mul_ne_zero u.isUnit.ne_zero (mul_ne_zero hπ0 hpn_ic0)),
        nonsplitElemType_unit_mul u (mul_ne_zero hπ0 hpn_ic0) _,
        nonsplitElemType_mul hπ0 hpn_ic0 _, hπ_type,
        nonsplitElemType_algebraMap hpn0 hpn_ic0, untop_addVal_pow hp n, he2]
      omega
    have hne : (nonsplitVertexTypeSet hdim hΔ hp n v₀).Nonempty :=
      ⟨2 * n + 1, (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v₀ (2 * n + 1)).mpr
        ⟨I, hpr, hIv, hIt⟩⟩
    have hle : nonsplitSourceType hdim hΔ hp n v₀ ≤ 2 * n + 1 :=
      nonsplitSourceType_le hdim hΔ hp n v₀
        ((mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v₀ (2 * n + 1)).mpr ⟨I, hpr, hIv, hIt⟩)
    have hge : 2 * n + 1 ≤ nonsplitSourceType hdim hΔ hp n v₀ := by
      obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
        (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n v₀ _).mp
          (nonsplitSourceType_mem hdim hΔ hp n v₀ hne)
      by_contra hlt
      rw [not_le, ← hI₀t] at hlt
      by_cases hhigh : 2 * n ≤ nonsplitIdealType I₀ hpr₀
      · have heven : Even (nonsplitIdealType I₀ hpr₀) := by rw [Nat.even_iff]; omega
        have hp0 := (ramified_even_odd_high_ideal_land hdim hram hp hπ hΔ hΔ_coe I₀ hpr₀).1 heven
        have hbp : B.basinProj v₀ = mainOrderVertex hp 0 := hI₀v ▸ hp0.2
        change B.basinProj ((mulLeftGL hdim hΔ (uπ * integralClosureUnitHom K L
          (unitOfIndex hdim hp hΔ rep0 n n α).1)) • mainOrderVertex hp n) = _ at hbp
        rw [hproj1, mainOrderVertex_def] at hbp
        exact absurd (latticeOrderVertex_injective hp hbp.symm) (by decide)
      · have hlow : (QuadType.nonsplit (nonsplitIdealType I₀ hpr₀)).IsLow
            (TauCeti.ramificationIndex K L) n := by
          rw [QuadType.isLow_nonsplit_iff, he2]; omega
        obtain ⟨d, hd, hωeq⟩ := (nonsplitTypeFiber_low_nonempty_iff hdim hp hlow).mp
          ⟨⟨I₀, hpr₀⟩, (mem_nonsplitTypeFiber p n _ ⟨I₀, hpr₀⟩).mpr rfl⟩
        rw [he2] at hωeq
        obtain ⟨α₀, hα₀, -⟩ := ramified_low_ideal_mem_orbit hdim hram hp hΔ rep0 hrep0 hd I₀ hpr₀
          (hωeq.trans (mul_comm d 2))
        have hp0 := (ramified_low_ideal_vertices_mem_layer_and_realized hdim hram hp hπ hΔ
          hΔ_coe rep0 hd ⟨α₀, hα₀.symm⟩).2.1
        rw [hI₀v, hproj1, mainOrderVertex_def] at hp0
        exact absurd (latticeOrderVertex_injective hp hp0.symm) (by decide)
    rw [hdist, le_antisymm hle hge]

/-! #### Lemma 6: Split case -/

private abbrev spEquiv {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) :
    integralClosure 𝒪[K] L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
  (e.restrictScalars 𝒪[K]).mapIntegralClosure.trans (integralClosureProdEquiv K)

private lemma spEquiv_eq {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K)
    (x : integralClosure 𝒪[K] L) :
    e (x : L) = (((spEquiv e x).1 : K), ((spEquiv e x).2 : K)) := by
  have hc := coe_integralClosureProdEquiv_apply ((e.restrictScalars 𝒪[K]).mapIntegralClosure x)
  rw [AlgEquiv.coe_mapIntegralClosure] at hc
  exact Prod.ext hc.1.symm hc.2.symm

private lemma coe_spEquiv_symm {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) (a b : 𝒪[K]) :
    (((spEquiv e).symm (a, b) : integralClosure 𝒪[K] L) : L) = e.symm ((a : K), (b : K)) := by
  apply e.injective
  rw [e.apply_symm_apply, spEquiv_eq, (spEquiv e).apply_symm_apply]

private lemma split_basinProj_idealVertex {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    (splitBuildingBT e hp).basinProj
        (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr) =
      splitApt e hp
        (((splitIdealType e I hpr).2 : ℤ) - ((splitIdealType e I hpr).1 : ℤ)) := by
  let hΔ := splitDelta_adjoin_eq_top e hp
  obtain ⟨α₀, hα₀⟩ := hpr.principal
  have hα₀u : IsUnit (α₀ : L) := by
    obtain ⟨a, haI, ha⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp
      I.finite_quotient
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα₀ ▸ haI)
    rw [hc, Subalgebra.coe_mul] at ha
    exact isUnit_of_mul_isUnit_left ha
  obtain ⟨hα₀u', htype⟩ := splitIdealType_eq_splitElemType e I hpr hα₀
  let α_ic : integralClosure 𝒪[K] L := ⟨(α₀ : L), mainOrder_le_integralClosure p n α₀.2⟩
  let x := spEquiv e α_ic
  have hx_e : e (α₀ : L) = ((x.1 : K), (x.2 : K)) := spEquiv_eq e α_ic
  have hx1_ne : x.1 ≠ 0 := fun h ↦ (Prod.isUnit_iff.mp (hα₀u.map e.toRingHom)).1.ne_zero
    (by have h' := congrArg Prod.fst hx_e; rw [h, ZeroMemClass.coe_zero] at h'; exact h')
  have hx2_ne : x.2 ≠ 0 := fun h ↦ (Prod.isUnit_iff.mp (hα₀u.map e.toRingHom)).2.ne_zero
    (by have h' := congrArg Prod.snd hx_e; rw [h, ZeroMemClass.coe_zero] at h'; exact h')
  obtain ⟨m₁, u₁, hx₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx1_ne hp
  obtain ⟨m₂, u₂, hx₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx2_ne hp
  have hm₁ : m₁ = (splitIdealType e I hpr).1 := Nat.cast_injective (R := ℕ∞) <| by
    rw [htype, splitElemType_fst_coe]
    exact (IsDiscreteValuationRing.addVal_def x.1 u₁ hp m₁ hx₁).symm
  have hm₂ : m₂ = (splitIdealType e I hpr).2 := Nat.cast_injective (R := ℕ∞) <| by
    rw [htype, splitElemType_snd_coe]
    exact (IsDiscreteValuationRing.addVal_def x.2 u₂ hp m₂ hx₂).symm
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
      (integralClosureUnitHom K L w₀ * splitAptUnit e hp m) := Units.ext <| by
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
  let rep0 := defaultStepZeroRep hdim hp
  have hrep0 := bijective_quotient_defaultStepZeroRep hdim hp
  let w₀' : orderUnits K L p (n - n) :=
    ⟨w₀, by rw [Nat.sub_self, orderUnits_zero]; exact Subgroup.mem_top w₀⟩
  obtain ⟨α, hα⟩ := (bijective_quotient_unitOfIndex hdim hp hΔ rep0 hrep0 le_rfl).2
    (QuotientGroup.mk w₀')
  have hw_coset : (unitOfIndex hdim hp hΔ rep0 n n α).1⁻¹ * w₀ ∈ orderUnits K L p n := by
    have hq := QuotientGroup.eq.mp hα
    rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  have hvert : idealVertex hdim hΔ hp I hpr =
      mulLeftGL hdim hΔ
          (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
            splitAptUnit e hp m) • mainOrderVertex hp n := by
    rw [idealVertex_eq_smul hdim hΔ hp I hpr hα₀ hα₀u, hα₀_fac, map_mul, mul_smul,
      mulLeftGL_algebraMap, scalar_smul_latticeVertex, mul_comm (integralClosureUnitHom K L w₀),
      map_mul, mul_smul,
      ((mulLeftGL_unit_mainOrderVertex_eq_iff hdim hΔ hp n _ _).mpr hw_coset).symm,
      ← mul_smul, ← map_mul, mul_comm (splitAptUnit e hp m)]
  rw [hvert]
  dsimp only [m]
  rw [hm₁, hm₂]
  exact ((split_unitOfIndex_mul_apt_bijOn_fiber hdim e hp rep0 hrep0 n _).mapsTo
    (Set.mem_univ α)).2

private lemma split_exists_ideal_of_unit_apt {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (u : (integralClosure 𝒪[K] L)ˣ) (m : ℤ) :
    ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      splitIdealType e I hpr = (n + (-m).toNat, n + m.toNat) ∧
        idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr =
          mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
            (integralClosureUnitHom K L u * splitAptUnit e hp m) • mainOrderVertex hp n := by
  let hΔ := splitDelta_adjoin_eq_top e hp
  let k₁ : ℕ := (-m).toNat
  let k₂ : ℕ := m.toNat
  let x_ic : integralClosure 𝒪[K] L := (spEquiv e).symm (p ^ k₁, p ^ k₂)
  have hsp_x : spEquiv e x_ic = (p ^ k₁, p ^ k₂) := (spEquiv e).apply_symm_apply _
  have hx_e : (x_ic : L) = e.symm ((p : K) ^ k₁, (p : K) ^ k₂) :=
    coe_spEquiv_symm e (p ^ k₁) (p ^ k₂)
  have hp0 : (p : K) ≠ 0 := coe_ne_zero hp.ne_zero
  have hprod : algebraMap 𝒪[K] L (p ^ n) * (x_ic : L) =
      algebraMap 𝒪[K] L (p ^ (n + k₁)) * (splitAptUnit e hp m : L) := by
    rw [hx_e, coe_splitAptUnit, algMap_int_eq, algMap_int_eq, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow]
    apply e.injective
    rw [map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, e.apply_symm_apply,
      e.apply_symm_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Prod.smul_mk, Prod.smul_mk, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ext <;> dsimp
    · rw [mul_one, ← pow_add]; ring
    · rw [mul_one, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0,
        ← zpow_add₀ hp0]
      congr 1; dsimp [k₁, k₂]; omega
  have hz_mem : algebraMap 𝒪[K] L (p ^ (n + k₁)) *
      ((integralClosureUnitHom K L u * splitAptUnit e hp m : Lˣ) : L) ∈ mainOrder K L p n := by
    rw [Units.val_mul, coe_integralClosureUnitHom, mul_left_comm (algebraMap 𝒪[K] L (p ^ (n + k₁))),
      ← hprod, mul_left_comm (u.1 : L)]
    exact mem_mainOrder_iff.mpr ⟨0, (u.1 : L) * (x_ic : L), mul_mem u.1.2 x_ic.2, by
      simp [map_pow]⟩
  obtain ⟨I, hpr, z₀, hsp, hz₀, hvert⟩ := idealVertex_of_pow_mul_unit hdim hΔ hp
    (integralClosureUnitHom K L u * splitAptUnit e hp m) hz_mem
  refine ⟨I, hpr, ?_, hvert⟩
  obtain ⟨hz₀u, htype⟩ := splitIdealType_eq_splitElemType e I hpr hsp
  let pn_ic : integralClosure 𝒪[K] L := algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ n)
  have hpn_u : IsUnit (pn_ic : L) := by
    change IsUnit (algebraMap 𝒪[K] L (p ^ n))
    rw [algMap_int_eq, Subring.coe_pow]
    exact ((isUnit_coe_of_irreducible hp).pow n).map (algebraMap K L)
  have hx_u : IsUnit (x_ic : L) := by
    have hu : IsUnit (e (x_ic : L)) := by
      rw [hx_e, e.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨(Ne.isUnit hp0).pow k₁, (Ne.isUnit hp0).pow k₂⟩
    simpa using hu.map e.symm.toRingHom
  have hpx_u : IsUnit ((pn_ic * x_ic : integralClosure 𝒪[K] L) : L) := by
    rw [Subalgebra.coe_mul]; exact hpn_u.mul hx_u
  have hz_ic : (⟨(z₀ : L), mainOrder_le_integralClosure p n z₀.2⟩ : integralClosure 𝒪[K] L) =
      u.1 * (pn_ic * x_ic) := Subtype.ext <| by
    rw [hz₀, Units.val_mul, coe_integralClosureUnitHom, Subalgebra.coe_mul, Subalgebra.coe_mul,
      mul_left_comm (algebraMap 𝒪[K] L (p ^ (n + k₁))), ← hprod]
    change _ = (u.1 : L) * (algebraMap 𝒪[K] L (p ^ n) * (x_ic : L)); ring
  have hux_u : IsUnit ((u.1 * (pn_ic * x_ic) : integralClosure 𝒪[K] L) : L) := by
    rw [Subalgebra.coe_mul]; exact (u.isUnit.map (integralClosure 𝒪[K] L).subtype).mul hpx_u
  have hx_type : splitElemType e x_ic hx_u = (k₁, k₂) := by
    ext <;> apply Nat.cast_injective (R := ℕ∞)
    · rw [splitElemType_fst_coe]; change addVal 𝒪[K] (spEquiv e x_ic).1 = _
      rw [hsp_x]; exact addVal_def (p ^ k₁) 1 hp k₁ (by simp)
    · rw [splitElemType_snd_coe]; change addVal 𝒪[K] (spEquiv e x_ic).2 = _
      rw [hsp_x]; exact addVal_def (p ^ k₂) 1 hp k₂ (by simp)
  rw [htype, splitElemType_congr e hz_ic hz₀u hux_u, splitElemType_unit_mul e u hpx_u hux_u,
    splitElemType_mul e hpn_u hx_u hpx_u,
    splitElemType_algebraMap e (pow_ne_zero n hp.ne_zero) hpn_u, untop_addVal_pow hp n, hx_type]

/-- **Lemma 6 (`\label{lem: contribution is distance}`, split case)**: for every vertex
`v ∈ (splitBuildingBT e hp).layer n`, `G.dist v [𝒪_n] = ω₁(v) + ω₂(v)`. -/
theorem split_dist_eq_contrib_sourceType {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} {v : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hv : v ∈ (splitBuildingBT e hp).layer n) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        v (mainOrderVertex hp n) =
      (splitSourceType hdim e hp n v).1 + (splitSourceType hdim e hp n v).2 := by
  let _ := btLocallyFinite hp
  let B := splitBuildingBT e hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  let hΔ := splitDelta_adjoin_eq_top e hp
  let rep0 := defaultStepZeroRep hdim hp
  have hrep0 := bijective_quotient_defaultStepZeroRep hdim hp
  have hloc := split_high_and_low_locations hdim e hp rep0 hrep0 n
  have hmem_b := B.basinProj_mem v
  rw [splitBuildingBT_basin] at hmem_b
  obtain ⟨m, hm⟩ := hmem_b
  have hlow_dist : ∀ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
      idealVertex hdim hΔ hp I hpr = v →
      (QuadType.split (splitIdealType e I hpr).1 (splitIdealType e I hpr).2).IsLow 1 n →
      G.dist v (mainOrderVertex hp n) ≤
        (splitIdealType e I hpr).1 + (splitIdealType e I hpr).2 := by
    intro I hpr hIv hlow
    obtain ⟨heq_d, hd_lt, β, hβ, -⟩ :=
      (split_ideal_eq_unit_mul_apt hdim e hp rep0 hrep0 I hpr).2 hlow
    have hsum_eq : 2 * (splitIdealType e I hpr).1 =
        (splitIdealType e I hpr).1 + (splitIdealType e I hpr).2 := by omega
    rw [← hsum_eq]
    have hv_eq : mulLeftGL hdim hΔ
        (integralClosureUnitHom K L
          (unitOfIndex hdim hp hΔ rep0 (splitIdealType e I hpr).1 n β).1) •
        mainOrderVertex hp n = v := hβ.symm.trans hIv
    clear hβ heq_d hlow hIv
    revert hd_lt β hv_eq
    generalize (splitIdealType e I hpr).1 = d'
    intro hd_lt β hv_eq
    rcases Nat.eq_zero_or_pos d' with rfl | hd1
    · have hsing := hloc.2.2.1
      have hv_on : v = mainOrderVertex hp n :=
        Set.mem_singleton_iff.mp (hsing ▸ ⟨β, hv_eq⟩)
      simp [hv_on]
    · have hbr := (hloc.2.2.2.1 d' hd1 hd_lt).1
      have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d')) w = d' ∧
          G.dist (mainOrderVertex hp (n - d' - 1)) w = d' + 1} := hbr ▸ ⟨β, hv_eq⟩
      exact dist_le_two_mul_of_dist_sub hp hv_mem.1
  rcases eq_or_ne m 0 with rfl | hm0
  · have hproj0 : B.basinProj v = mainOrderVertex hp 0 := by rw [← hm, splitApt_zero]
    have hv0 : G.dist (mainOrderVertex hp 0) v = n := by
      rw [G.dist_comm, ← hproj0, ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv]
    obtain ⟨k, hk_le, hkv, hkpred, hdist⟩ :=
      isTree_ray_gate_of_dist (btVertexGraph_isTree hp) (dist_mainOrderVertex hp) hv0
    let d := n - k
    have hsrc : (splitSourceType hdim e hp n v).1 + (splitSourceType hdim e hp n v).2 =
        2 * d := by
      rcases eq_or_lt_of_le hk_le with hkn | hk_lt
      · have hv_eq : v = mainOrderVertex hp n :=
          ((btVertexGraph_isTree hp).connected.dist_eq_zero_iff.mp
            (by rw [hkn, Nat.sub_self] at hkv; exact hkv)).symm
        subst hv_eq
        have hmem : (0, 0) ∈ splitVertexTypeSet hdim e hp n (mainOrderVertex hp n) :=
          (mem_splitVertexTypeSet_iff hdim e hp n _ (0, 0)).mpr ⟨topRankTwoIdeal p n,
            topRankTwoIdeal_isPrincipal p n, idealVertex_top hdim hΔ hp n,
            splitIdealType_top e p n⟩
        have hle := splitSourceType_le hdim e hp n (mainOrderVertex hp n) hmem
        omega
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hdn : d = n := Nat.sub_zero n
          obtain ⟨α, -, hα⟩ := (hloc.1 0).surjOn ⟨hv, hm.symm⟩
          have hα' : mulLeftGL hdim hΔ
              (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
                splitAptUnit e hp 0) • mainOrderVertex hp n = v := hα
          obtain ⟨I, hpr, hIt, hIv⟩ := split_exists_ideal_of_unit_apt hdim e hp n
            (unitOfIndex hdim hp hΔ rep0 n n α).1 0
          have hmem : (n, n) ∈ splitVertexTypeSet hdim e hp n v :=
            (mem_splitVertexTypeSet_iff hdim e hp n v (n, n)).mpr
              ⟨I, hpr, hIv.trans hα', by simpa using hIt⟩
          have hle := splitSourceType_le hdim e hp n v hmem
          have hne : (splitVertexTypeSet hdim e hp n v).Nonempty := ⟨(n, n), hmem⟩
          obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
            (mem_splitVertexTypeSet_iff hdim e hp n v _).mp (splitSourceType_mem hdim e hp n v hne)
          by_cases hlow : (QuadType.split (splitIdealType e I₀ hpr₀).1
              (splitIdealType e I₀ hpr₀).2).IsLow 1 n
          · have hbound := hlow_dist I₀ hpr₀ hI₀v hlow
            rw [hI₀t] at hbound
            change G.dist v (mainOrderVertex hp n) = 2 * d at hdist
            omega
          · rw [QuadType.isLow_split_iff, not_or, not_lt, not_lt, hI₀t] at hlow
            omega
        · have hd1 : 1 ≤ d := by omega
          have hdn : d < n := by omega
          have hk_sub : n - d = k := by omega
          have hbr := (hloc.2.2.2.1 d hd1 hdn).1
          have hv_mem : v ∈ {w | G.dist (mainOrderVertex hp (n - d)) w = d ∧
              G.dist (mainOrderVertex hp (n - d - 1)) w = d + 1} := by
            rw [hk_sub]; exact ⟨hkv, hkpred hk_pos⟩
          rw [← hbr] at hv_mem
          obtain ⟨α, hα⟩ := hv_mem
          obtain ⟨-, -, I, hpr, hIt, hIv⟩ := hloc.2.2.2.2.1 d hdn α
          have hmem : (d, d) ∈ splitVertexTypeSet hdim e hp n v :=
            (mem_splitVertexTypeSet_iff hdim e hp n v (d, d)).mpr ⟨I, hpr, hIv.trans hα, hIt⟩
          have hle := splitSourceType_le hdim e hp n v hmem
          have hne : (splitVertexTypeSet hdim e hp n v).Nonempty := ⟨(d, d), hmem⟩
          obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
            (mem_splitVertexTypeSet_iff hdim e hp n v _).mp (splitSourceType_mem hdim e hp n v hne)
          have hlow : (QuadType.split (splitIdealType e I₀ hpr₀).1
              (splitIdealType e I₀ hpr₀).2).IsLow 1 n := by
            rw [QuadType.isLow_split_iff, hI₀t]; left; omega
          have hbound := hlow_dist I₀ hpr₀ hI₀v hlow
          rw [hI₀t] at hbound
          change G.dist v (mainOrderVertex hp n) = 2 * d at hdist
          omega
    rw [hdist, hsrc]
  · have hproj_n : B.basinProj (mainOrderVertex hp n) = splitApt e hp 0 := by
      simpa [splitApt_zero] using (splitWayOutBT e hp).basinProj_vertex n
    have hne_proj : B.basinProj v ≠ B.basinProj (mainOrderVertex hp n) := by
      rw [← hm, hproj_n]; exact fun h ↦ hm0 (splitApt_injective e hp h)
    have hdist : G.dist v (mainOrderVertex hp n) = 2 * n + m.natAbs := by
      have hgate := B.dist_eq_of_basinProj_ne hne_proj
      have hhn : B.height (mainOrderVertex hp n) = n := by
        simpa using (splitWayOutBT e hp).height_vertex n
      rw [G.dist_comm (u := B.basinProj (mainOrderVertex hp n)), ← B.height_eq_dist_basinProj,
        ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hv, hhn, ← hm, hproj_n,
        dist_splitApt] at hgate
      change G.dist v (mainOrderVertex hp n) = n + (m - 0).natAbs + n at hgate
      rw [sub_zero] at hgate
      omega
    obtain ⟨α, -, hα⟩ := (hloc.1 m).surjOn ⟨hv, hm.symm⟩
    have hα' : mulLeftGL hdim hΔ
        (integralClosureUnitHom K L (unitOfIndex hdim hp hΔ rep0 n n α).1 *
          splitAptUnit e hp m) • mainOrderVertex hp n = v := hα
    obtain ⟨I, hpr, hIt, hIv⟩ := split_exists_ideal_of_unit_apt hdim e hp n
      (unitOfIndex hdim hp hΔ rep0 n n α).1 m
    have hmem : (n + (-m).toNat, n + m.toNat) ∈ splitVertexTypeSet hdim e hp n v :=
      (mem_splitVertexTypeSet_iff hdim e hp n v _).mpr ⟨I, hpr, hIv.trans hα', hIt⟩
    have hle := splitSourceType_le hdim e hp n v hmem
    have hne : (splitVertexTypeSet hdim e hp n v).Nonempty := ⟨_, hmem⟩
    obtain ⟨I₀, hpr₀, hI₀v, hI₀t⟩ :=
      (mem_splitVertexTypeSet_iff hdim e hp n v _).mp (splitSourceType_mem hdim e hp n v hne)
    have hdiff : ((splitIdealType e I₀ hpr₀).2 : ℤ) - ((splitIdealType e I₀ hpr₀).1 : ℤ) = m := by
      have hb := split_basinProj_idealVertex hdim e hp I₀ hpr₀
      rw [hI₀v, ← hm] at hb
      exact splitApt_injective e hp hb.symm
    have hnot_low : ¬ (QuadType.split (splitIdealType e I₀ hpr₀).1
        (splitIdealType e I₀ hpr₀).2).IsLow 1 n := by
      intro hlow
      have heq_d := ((split_ideal_eq_unit_mul_apt hdim e hp rep0 hrep0 I₀ hpr₀).2 hlow).1
      omega
    rw [QuadType.isLow_split_iff, not_or, not_lt, not_lt] at hnot_low
    rw [hI₀t] at hnot_low hdiff
    change G.dist v (mainOrderVertex hp n) = 2 * n + m.natAbs at hdist
    change G.dist v (mainOrderVertex hp n) = _
    rw [hdist]
    omega

/-! #### Lemma 6: Unified `QuadType` statement -/

private def basisChangeGL {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤) :
    GL (Fin 2) K :=
  let T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    (ambientBasis hdim hΔ₁).equivFun.symm.trans (ambientBasis hdim hΔ₂).equivFun
  { val := LinearMap.toMatrix' T.toLinearMap
    inv := LinearMap.toMatrix' T.symm.toLinearMap
    val_inv := by
      rw [← LinearMap.toMatrix'_comp,
        show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ T.apply_symm_apply x,
        LinearMap.toMatrix'_id]
    inv_val := by
      rw [← LinearMap.toMatrix'_comp,
        show T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ T.symm_apply_apply x,
        LinearMap.toMatrix'_id] }

private lemma basisChangeGL_mulVec {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤) (w : Fin 2 → K) :
    (basisChangeGL hdim hΔ₁ hΔ₂ : Matrix (Fin 2) (Fin 2) K) *ᵥ w =
      (ambientBasis hdim hΔ₂).equivFun ((ambientBasis hdim hΔ₁).equivFun.symm w) :=
  LinearMap.toMatrix'_mulVec _ w

private lemma basisChangeGL_inv_mulVec {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤) (w : Fin 2 → K) :
    ((basisChangeGL hdim hΔ₁ hΔ₂)⁻¹).1 *ᵥ w =
      (ambientBasis hdim hΔ₁).equivFun ((ambientBasis hdim hΔ₂).equivFun.symm w) :=
  LinearMap.toMatrix'_mulVec _ w

private lemma basisChangeGL_smul_mainOrderVertex {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    basisChangeGL hdim hΔ₁ hΔ₂ • mainOrderVertex hp n = mainOrderVertex hp n := by
  rw [mainOrderVertex_def, latticeOrderVertex_def, BruhatTits.LatticeVertex.smul_mk]
  congr 1
  apply BruhatTits.FullRankLattice.ext
  intro w
  rw [BruhatTits.mem_smul_fullRankLattice_iff, basisChangeGL_inv_mulVec,
    mem_latticeOrderFullRank_iff hdim hΔ₁ hp, mem_latticeOrderFullRank_iff hdim hΔ₂ hp,
    LinearEquiv.symm_apply_apply, latticeOrder_natCast_eq_mainOrder hdim p hΔ₁ n,
    latticeOrder_natCast_eq_mainOrder hdim p hΔ₂ n]

private lemma basisChangeGL_mul_mulLeftGL {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤) (g : Lˣ) :
    basisChangeGL hdim hΔ₁ hΔ₂ * mulLeftGL hdim hΔ₁ g =
      mulLeftGL hdim hΔ₂ g * basisChangeGL hdim hΔ₁ hΔ₂ := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  have hcol :
      ((basisChangeGL hdim hΔ₁ hΔ₂ : Matrix (Fin 2) (Fin 2) K) *
        (mulLeftGL hdim hΔ₁ g : Matrix (Fin 2) (Fin 2) K)) *ᵥ Pi.single j 1 =
      ((mulLeftGL hdim hΔ₂ g : Matrix (Fin 2) (Fin 2) K) *
        (basisChangeGL hdim hΔ₁ hΔ₂ : Matrix (Fin 2) (Fin 2) K)) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 := mulLeftGL_mulVec hdim hΔ₁ g ((ambientBasis hdim hΔ₁).equivFun.symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1, basisChangeGL_mulVec, LinearEquiv.symm_apply_apply, basisChangeGL_mulVec,
      mulLeftGL_mulVec]
  have hcol_i := congrFun hcol i
  simp only [Matrix.mulVec_single_one] at hcol_i
  exact hcol_i

private lemma basisChangeGL_smul_idealVertex {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ₁ Δ₂ : integralClosure 𝒪[K] L}
    (hΔ₁ : Algebra.adjoin 𝒪[K] {Δ₁} = ⊤) (hΔ₂ : Algebra.adjoin 𝒪[K] {Δ₂} = ⊤)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) :
    basisChangeGL hdim hΔ₁ hΔ₂ • idealVertex hdim hΔ₁ hp I hpr =
      idealVertex hdim hΔ₂ hp I hpr := by
  obtain ⟨α, hα⟩ := hpr.principal
  have hαu : IsUnit (α : L) := by
    obtain ⟨a, haI, ha⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp
      I.finite_quotient
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα ▸ haI)
    rw [hc, Subalgebra.coe_mul] at ha
    exact isUnit_of_mul_isUnit_left ha
  rw [idealVertex_eq_smul hdim hΔ₁ hp I hpr hα hαu,
    idealVertex_eq_smul hdim hΔ₂ hp I hpr hα hαu, ← mul_smul,
    basisChangeGL_mul_mulLeftGL, mul_smul, basisChangeGL_smul_mainOrderVertex]

/-- **Unified Lemma 6**: for every 2-dimensional reduced
`K`-algebra `L`, monogenic generator `Δ` of `integralClosure 𝒪[K] L`, and vertex
`x : LatticeVertex 𝒪[K] K 2` realized by at least one principal rank-2 ideal of `mainOrder K L p n`
(`(quadVertexTypeSet hdim hΔ hp n x).Nonempty`), `G.dist x [𝒪_n] = (quadSourceType ... x).contrib f`
(where `f = TauCeti.inertiaDegree K L` in the field case and `f = 1` in the split case). -/
theorem quad_dist_eq_contrib_sourceType {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hx : (quadVertexTypeSet hdim hΔ hp n x).Nonempty) :
    let f : ℕ := by
      classical
      exact if hL : IsField L then
        let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
        let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
        have _ := TauCeti.algebraicExtension_valuativeExtension K L
        have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
        TauCeti.inertiaDegree K L
      else 1
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
        x (mainOrderVertex hp n) =
      (quadSourceType hdim hΔ hp n x).contrib f := by
  classical
  intro f
  by_cases hL : IsField L
  · have hf : f =
        let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
        let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
        have _ := TauCeti.algebraicExtension_valuativeExtension K L
        have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
        TauCeti.inertiaDegree K L := by
      dsimp only [f]; split_ifs; rfl
    let _ := hL.toField
    let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    rw [hf, quadSourceType_of_isField hdim hL hΔ hp n x, QuadType.contrib_nonsplit]
    obtain ⟨w, hw⟩ := hx
    obtain ⟨I, hpr, hIx, _⟩ := (mem_quadVertexTypeSet_iff hdim hΔ hp n x w).mp hw
    rcases localField_quadratic_dichotomy (K := K) (L := L) hdim with
      ⟨hunr, _, _⟩ | ⟨hram, _, hf1⟩
    · have _ := hunr
      have hlay : x ∈ (unramifiedBuildingBT hp).layer n :=
        (unramified_idealVertex_mem_layer_iff hdim hΔ hp n x).mpr ⟨I, hpr, hIx⟩
      exact unramified_dist_eq_contrib_sourceType hdim hΔ hp hlay
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
      let Δ₀ := TauCeti.integerRingEquivIntegralClosure K L π
      have hΔ₀ : Algebra.adjoin 𝒪[K] {Δ₀} = ⊤ :=
        ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ
      have hΔ₀_coe : (Δ₀ : L) = (π : L) :=
        TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π
      let C := basisChangeGL hdim hΔ hΔ₀
      have hCx : C • x ∈ (ramifiedBuildingBT hp).layer n := by
        refine (ramified_idealVertex_mem_layer_iff hdim hram hp hπ hΔ₀ hΔ₀_coe n _).mpr
          ⟨I, hpr, ?_⟩
        rw [← hIx, basisChangeGL_smul_idealVertex]
      have hset : nonsplitVertexTypeSet hdim hΔ₀ hp n (C • x) =
          nonsplitVertexTypeSet hdim hΔ hp n x := by
        ext ω
        simp only [mem_nonsplitVertexTypeSet_iff]
        refine ⟨fun ⟨J, hJpr, hJv, hJt⟩ ↦ ⟨J, hJpr, ?_, hJt⟩,
            fun ⟨J, hJpr, hJv, hJt⟩ ↦ ⟨J, hJpr, ?_, hJt⟩⟩
        · apply (MulAction.toPerm C).injective
          change C • idealVertex hdim hΔ hp J hJpr = C • x
          rw [basisChangeGL_smul_idealVertex, hJv]
        · rw [← hJv, basisChangeGL_smul_idealVertex]
      have hsrc : nonsplitSourceType hdim hΔ₀ hp n (C • x) =
          nonsplitSourceType hdim hΔ hp n x := by
        rw [nonsplitSourceType_def, nonsplitSourceType_def, hset]
      have hdist := ramified_dist_eq_contrib_sourceType hdim hram hp hπ hΔ₀ hΔ₀_coe hCx
      rw [← basisChangeGL_smul_mainOrderVertex hdim hΔ hΔ₀ hp n, BruhatTits.dist_smul,
        hsrc] at hdist
      rw [hdist, hf1, one_mul]
  · have hf : f = 1 := by dsimp only [f]; split_ifs; rfl
    let e₀ := (algEquiv_prod_of_not_isField hdim hL).some
    let Δ₀ := splitDelta e₀ p
    let hΔ₀ := splitDelta_adjoin_eq_top e₀ hp
    let C := basisChangeGL hdim hΔ hΔ₀
    obtain ⟨w, hw⟩ := id hx
    obtain ⟨I, hpr, hIx, _⟩ := (mem_quadVertexTypeSet_iff hdim hΔ hp n x w).mp hw
    have hCx : C • x ∈ (splitBuildingBT e₀ hp).layer n := by
      refine (split_idealVertex_mem_layer_iff hdim e₀ hp n _).mpr ⟨I, hpr, ?_⟩
      rw [← hIx, basisChangeGL_smul_idealVertex]
    have hq_mem := quadSourceType_mem hdim hΔ hp n x hx
    obtain ⟨I₁, hpr₁, hI₁x, hI₁t⟩ := (mem_quadVertexTypeSet_iff hdim hΔ hp n x _).mp hq_mem
    have hI₁_sp : splitIdealType e₀ I₁ hpr₁ ∈ splitVertexTypeSet hdim e₀ hp n (C • x) :=
      (mem_splitVertexTypeSet_iff hdim e₀ hp n (C • x) _).mpr
        ⟨I₁, hpr₁, by rw [← hI₁x, basisChangeGL_smul_idealVertex], rfl⟩
    have hle₁ := splitSourceType_le hdim e₀ hp n (C • x) hI₁_sp
    have hsp_ne : (splitVertexTypeSet hdim e₀ hp n (C • x)).Nonempty := ⟨_, hI₁_sp⟩
    obtain ⟨I₂, hpr₂, hI₂x, hI₂t⟩ := (mem_splitVertexTypeSet_iff hdim e₀ hp n (C • x) _).mp
      (splitSourceType_mem hdim e₀ hp n (C • x) hsp_ne)
    have hI₂x' : idealVertex hdim hΔ hp I₂ hpr₂ = x := by
      apply (MulAction.toPerm C).injective
      change C • idealVertex hdim hΔ hp I₂ hpr₂ = C • x
      rw [basisChangeGL_smul_idealVertex, hI₂x]
    have hI₂_q : quadIdealType hdim I₂ hpr₂ ∈ quadVertexTypeSet hdim hΔ hp n x :=
      (mem_quadVertexTypeSet_iff hdim hΔ hp n x _).mpr ⟨I₂, hpr₂, hI₂x', rfl⟩
    have hle₂ := quadSourceType_le hdim hΔ hp n x hI₂_q
    rw [← hI₁t, quadIdealType_of_not_isField hdim hL] at hle₂ ⊢
    rw [quadIdealType_of_not_isField hdim hL, QuadType.split_le_split, hI₂t] at hle₂
    have heq₁ : (splitSourceType hdim e₀ hp n (C • x)).1 = (splitIdealType e₀ I₁ hpr₁).1 :=
      le_antisymm hle₁.1 hle₂.1
    have heq₂ : (splitSourceType hdim e₀ hp n (C • x)).2 = (splitIdealType e₀ I₁ hpr₁).2 :=
      le_antisymm hle₁.2 hle₂.2
    have hdist := split_dist_eq_contrib_sourceType hdim e₀ hp hCx
    rw [← basisChangeGL_smul_mainOrderVertex hdim hΔ hΔ₀ hp n, BruhatTits.dist_smul] at hdist
    rw [hf, QuadType.contrib_split, ← heq₁, ← heq₂, ← hdist]

end Lemma6

end Papers.arxiv_2601_08365

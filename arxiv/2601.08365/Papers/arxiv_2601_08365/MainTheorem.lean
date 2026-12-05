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

public import Papers.arxiv_2601_08365.DistanceFormula
public import Papers.arxiv_2601_08365.OrderZetaPolynomials

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Theorem B: Principal Order Zeta Equals Vertex Zeta

Formalizes Theorem B / Theorem 17 (`\label{thm: principal zeta = vertex zeta}`, L2001–2071) of
Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$*
(`arXiv:2601.08365v1`), under standard Lean axioms:

1. **Formal `PowerSeries ℚ` identities**:
   `unramified_principalOrderZetaSeries_eq_layerGenFun`,
   `ramified_principalOrderZetaSeries_eq_layerGenFun`,
   `split_principalOrderZetaSeries_eq_layerGenFun`, and via the way-out recurrence (Theorem 1 +
   Theorem 4) `unramified_orderZetaSeries_eq_basinGenFun`,
   `ramified_orderZetaSeries_eq_basinGenFun`, `split_orderZetaSeries_eq_basinGenFun`.
2. **Vertex-fiber iterated sums**:
   `unramified_principalOrderZeta_eq_tsum_layer_tsum`,
   `ramified_principalOrderZeta_eq_tsum_layer_tsum`, and
   `split_principalOrderZeta_eq_tsum_layer_tsum`.
3. **Analytic `ℂ` identities (`0 < s.re`) and unified trichotomy**:
   `summable_*_layerWalkCoeff`, `summable_*_basinWalkCoeff`,
   `*_principalOrderZeta_eq_tsum_layerWalkCoeff`, `*_orderZeta_eq_tsum_basinWalkCoeff`, and
   `principal_zeta_eq_vertex_zeta_trichotomy`.

## Source correspondence

Corresponds to Theorem `\label{thm: principal zeta = vertex zeta}` and equation
`\label{eq: integrating first vertex}` of Section 6.2 of `arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open SimpleGraph ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace Papers.arxiv_2601_08365

universe u v

/-! ### 1. Formal `PowerSeries ℚ` Theorem B -/

section FormalTheoremB

private lemma nonsplit_principalOrderZetaSeries_eq_layerGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (W : B.WayOut) (n : ℕ) (hW : W.vertex n = mainOrderVertex hp n)
    (hlayer : ∀ x : BruhatTits.LatticeVertex 𝒪[K] K 2,
      x ∈ B.layer n ↔
        ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal), idealVertex hdim hΔ hp I hpr = x)
    (hdist : ∀ x : BruhatTits.LatticeVertex 𝒪[K] K 2, x ∈ B.layer n →
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x (mainOrderVertex hp n) =
        TauCeti.inertiaDegree K L * nonsplitSourceType hdim hΔ hp n x) :
    principalOrderZetaSeries K L p n = B.layerGenFun (mainOrderVertex hp n) := by
  classical
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hf : 0 < TauCeti.inertiaDegree K L := TauCeti.inertiaDegree_pos (K := K) (L := L)
  have hfe : TauCeti.inertiaDegree K L * TauCeti.ramificationIndex K L = 2 := by
    rw [mul_comm]; exact (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdim
  have hh : B.height (mainOrderVertex hp n) = n := by rw [← hW, W.height_vertex n]
  ext k
  rw [coeff_principalOrderZetaSeries, B.coeff_layerGenFun, B.layerWalkCoeff_def]
  have hbij : Function.Bijective (fun I : {I : RankTwoIdeal K L p n |
        I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k} ↦
      (⟨idealVertex hdim hΔ hp I.1 I.2.1, by
        have hx : idealVertex hdim hΔ hp I.1 I.2.1 ∈ B.layer n :=
          (hlayer _).mpr ⟨I.1, I.2.1, rfl⟩
        have hmem : nonsplitIdealType I.1 I.2.1 ∈
            nonsplitVertexTypeSet hdim hΔ hp n (idealVertex hdim hΔ hp I.1 I.2.1) :=
          (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n _ _).mpr ⟨I.1, I.2.1, rfl, rfl⟩
        have hne : (nonsplitVertexTypeSet hdim hΔ hp n
            (idealVertex hdim hΔ hp I.1 I.2.1)).Nonempty := ⟨_, hmem⟩
        rw [nonsplit_vertexTypeSet_eq hdim hΔ hp n _ hne] at hmem
        obtain ⟨m, hm⟩ := hmem
        have hk_eq : TauCeti.inertiaDegree K L * nonsplitIdealType I.1 I.2.1 = k :=
          Nat.pow_right_injective hq ((nonsplit_idealIndex_eq hdim hp I.1 I.2.1).symm.trans I.2.2)
        have hkd :
            (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
                (mainOrderVertex hp n) (idealVertex hdim hΔ hp I.1 I.2.1) + 2 * m = k := by
          have h2m : 2 * m =
              TauCeti.inertiaDegree K L * (m * TauCeti.ramificationIndex K L) := by
            rw [← hfe]; ring
          rw [SimpleGraph.dist_comm, hdist _ hx, h2m, ← mul_add, ← hm, hk_eq]
        rw [B.mem_layerWalkSet_iff, hh]
        refine ⟨hx, B.exists_walk_length_eq_iff.mpr ⟨by omega, by omega⟩⟩⟩ :
        B.layerWalkSet k (mainOrderVertex hp n))) := by
    constructor
    · intro I₁ I₂ h
      have hv : idealVertex hdim hΔ hp I₁.1 I₁.2.1 = idealVertex hdim hΔ hp I₂.1 I₂.2.1 :=
        congrArg Subtype.val h
      have hk₁ : TauCeti.inertiaDegree K L * nonsplitIdealType I₁.1 I₁.2.1 = k :=
        Nat.pow_right_injective hq ((nonsplit_idealIndex_eq hdim hp I₁.1 I₁.2.1).symm.trans I₁.2.2)
      have hk₂ : TauCeti.inertiaDegree K L * nonsplitIdealType I₂.1 I₂.2.1 = k :=
        Nat.pow_right_injective hq ((nonsplit_idealIndex_eq hdim hp I₂.1 I₂.2.1).symm.trans I₂.2.2)
      have ht : nonsplitIdealType I₁.1 I₁.2.1 = nonsplitIdealType I₂.1 I₂.2.1 :=
        mul_left_cancel₀ hf.ne' (hk₁.trans hk₂.symm)
      exact Subtype.ext ((nonsplit_eq_of_idealVertex_eq_of_type_eq hdim hΔ hp I₁.1 I₂.1
        I₁.2.1 I₂.2.1 hv).mpr ht)
    · rintro ⟨x, hx⟩
      rw [B.mem_layerWalkSet_iff, hh] at hx
      obtain ⟨hx_lay, hw⟩ := hx
      obtain ⟨hle, hmod⟩ := B.exists_walk_length_eq_iff.mp hw
      rw [G.dist_comm, hdist x hx_lay] at hle hmod
      let s := nonsplitSourceType hdim hΔ hp n x
      let m := (k - TauCeti.inertiaDegree K L * s) / 2
      have hle' : TauCeti.inertiaDegree K L * s ≤ k := hle
      have hmod' : (TauCeti.inertiaDegree K L * s) % 2 = k % 2 := hmod
      have h2m : TauCeti.inertiaDegree K L * s + 2 * m = k := by dsimp [m]; omega
      have hkm : TauCeti.inertiaDegree K L * (s + m * TauCeti.ramificationIndex K L) = k := by
        rw [← h2m, ← hfe]; ring
      have hne : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty := by
        obtain ⟨I, hpr, hIx⟩ := (hlayer x).mp hx_lay
        exact ⟨_, (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n x _).mpr ⟨I, hpr, hIx, rfl⟩⟩
      have hmem : s + m * TauCeti.ramificationIndex K L ∈
          nonsplitVertexTypeSet hdim hΔ hp n x := by
        rw [nonsplit_vertexTypeSet_eq hdim hΔ hp n x hne]
        exact ⟨m, rfl⟩
      obtain ⟨I, hpr, hIx, hIt⟩ := (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n x _).mp hmem
      have hIdx : idealIndex I = Nat.card 𝓀[K] ^ k := by
        rw [nonsplit_idealIndex_eq hdim hp I hpr, hIt, hkm]
      exact ⟨⟨I, hpr, hIdx⟩, Subtype.ext hIx⟩
  congr 1
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, formal unramified principal case)**:
`ζ_{𝒪_n}^P(X) = ζ_{\mathscr{B}_U, [𝒪_n]}(X)`. -/
theorem unramified_principalOrderZetaSeries_eq_layerGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    principalOrderZetaSeries K L p n =
      (unramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) :=
  nonsplit_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp (unramifiedBuildingBT hp)
    (unramifiedWayOutBT hp) n (unramifiedWayOutBT_vertex hp n)
    (unramified_ideals_in_the_building hdim hΔ hp n)
    fun _ hx ↦ unramified_dist_eq_contrib_sourceType hdim hΔ hp hx

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, formal ramified principal case)**:
`ζ_{𝒪_n}^P(X) = ζ_{\mathscr{B}_R, [𝒪_n]}(X)`. -/
theorem ramified_principalOrderZetaSeries_eq_layerGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) (n : ℕ) :
    principalOrderZetaSeries K L p n = (ramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) :=
  nonsplit_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp (ramifiedBuildingBT hp)
    (ramifiedWayOutBT hp) n (ramifiedWayOutBT_vertex hp n)
    (ramified_ideals_in_the_building hdim hram hp hπ hΔ hΔ_coe n)
    fun _ hx ↦ by
      rw [hram.inertiaDegree_eq_one, one_mul]
      exact ramified_dist_eq_contrib_sourceType hdim hram hp hπ hΔ hΔ_coe hx

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, formal split principal case)**:
`ζ_{𝒪_n}^P(X) = ζ_{\mathscr{B}_S, [𝒪_n]}(X)`. -/
theorem split_principalOrderZetaSeries_eq_layerGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    principalOrderZetaSeries K L p n =
      (splitBuildingBT e hp).layerGenFun (mainOrderVertex hp n) := by
  classical
  let B := splitBuildingBT e hp
  let G := BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hh : B.height (mainOrderVertex hp n) = n := by
    rw [← splitWayOutBT_vertex e hp n, (splitWayOutBT e hp).height_vertex n]
  ext k
  rw [coeff_principalOrderZetaSeries, B.coeff_layerGenFun, B.layerWalkCoeff_def]
  have hbij : Function.Bijective (fun I : {I : RankTwoIdeal K L p n |
        I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k} ↦
      (⟨idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1, by
        have hx : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1 ∈ B.layer n :=
          (split_ideals_in_the_building hdim e hp n _).mpr ⟨I.1, I.2.1, rfl⟩
        have hmem : splitIdealType e I.1 I.2.1 ∈ splitVertexTypeSet hdim e hp n
            (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1) :=
          (mem_splitVertexTypeSet_iff hdim e hp n _ _).mpr ⟨I.1, I.2.1, rfl, rfl⟩
        have hne : (splitVertexTypeSet hdim e hp n
            (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1)).Nonempty :=
          ⟨_, hmem⟩
        rw [split_vertexTypeSet_eq hdim e hp n _ hne] at hmem
        obtain ⟨m, hm⟩ := hmem
        have hk_eq : (splitIdealType e I.1 I.2.1).1 + (splitIdealType e I.1 I.2.1).2 = k :=
          Nat.pow_right_injective hq ((split_idealIndex_eq e hp I.1 I.2.1).symm.trans I.2.2)
        have hsum_m : (splitIdealType e I.1 I.2.1).1 + (splitIdealType e I.1 I.2.1).2 =
            ((splitSourceType hdim e hp n
              (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1)).1 +
            (splitSourceType hdim e hp n
              (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1)).2) + 2 * m := by
          rw [hm]; dsimp; omega
        have hkd :
            (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
                (mainOrderVertex hp n)
                (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2.1) + 2 * m = k := by
          rw [SimpleGraph.dist_comm, split_dist_eq_contrib_sourceType hdim e hp hx,
            ← hsum_m, hk_eq]
        rw [B.mem_layerWalkSet_iff, hh]
        refine ⟨hx, B.exists_walk_length_eq_iff.mpr ⟨by omega, by omega⟩⟩⟩ :
        B.layerWalkSet k (mainOrderVertex hp n))) := by
    constructor
    · intro I₁ I₂ h
      have hv : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₁.1 I₁.2.1 =
          idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₂.1 I₂.2.1 := congrArg Subtype.val h
      let x := idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₁.1 I₁.2.1
      have hm₁ : splitIdealType e I₁.1 I₁.2.1 ∈ splitVertexTypeSet hdim e hp n x :=
        (mem_splitVertexTypeSet_iff hdim e hp n x _).mpr ⟨I₁.1, I₁.2.1, rfl, rfl⟩
      have hne : (splitVertexTypeSet hdim e hp n x).Nonempty := ⟨_, hm₁⟩
      have hm₂ : splitIdealType e I₂.1 I₂.2.1 ∈ splitVertexTypeSet hdim e hp n x :=
        (mem_splitVertexTypeSet_iff hdim e hp n x _).mpr ⟨I₂.1, I₂.2.1, hv.symm, rfl⟩
      rw [split_vertexTypeSet_eq hdim e hp n x hne] at hm₁ hm₂
      obtain ⟨m₁, hm₁⟩ := hm₁
      obtain ⟨m₂, hm₂⟩ := hm₂
      have hk₁ : (splitIdealType e I₁.1 I₁.2.1).1 + (splitIdealType e I₁.1 I₁.2.1).2 = k :=
        Nat.pow_right_injective hq ((split_idealIndex_eq e hp I₁.1 I₁.2.1).symm.trans I₁.2.2)
      have hk₂ : (splitIdealType e I₂.1 I₂.2.1).1 + (splitIdealType e I₂.1 I₂.2.1).2 = k :=
        Nat.pow_right_injective hq ((split_idealIndex_eq e hp I₂.1 I₂.2.1).symm.trans I₂.2.2)
      rw [hm₁] at hk₁
      rw [hm₂] at hk₂
      have hm_eq : m₁ = m₂ := by dsimp at hk₁ hk₂; omega
      exact Subtype.ext ((split_eq_of_idealVertex_eq_of_type_eq hdim e hp I₁.1 I₂.1
        I₁.2.1 I₂.2.1 hv).mpr (by rw [hm₁, hm₂, hm_eq]))
    · rintro ⟨x, hx⟩
      rw [B.mem_layerWalkSet_iff, hh] at hx
      obtain ⟨hx_lay, hw⟩ := hx
      obtain ⟨hle, hmod⟩ := B.exists_walk_length_eq_iff.mp hw
      rw [G.dist_comm, split_dist_eq_contrib_sourceType hdim e hp hx_lay] at hle hmod
      let m := (k - ((splitSourceType hdim e hp n x).1 +
        (splitSourceType hdim e hp n x).2)) / 2
      have hkm : ((splitSourceType hdim e hp n x).1 + m) +
          ((splitSourceType hdim e hp n x).2 + m) = k := by dsimp [m]; omega
      have hne : (splitVertexTypeSet hdim e hp n x).Nonempty := by
        obtain ⟨I, hpr, hIx⟩ := (split_ideals_in_the_building hdim e hp n x).mp hx_lay
        exact ⟨_, (mem_splitVertexTypeSet_iff hdim e hp n x _).mpr ⟨I, hpr, hIx, rfl⟩⟩
      have hmem : ((splitSourceType hdim e hp n x).1 + m,
            (splitSourceType hdim e hp n x).2 + m) ∈
          splitVertexTypeSet hdim e hp n x := by
        rw [split_vertexTypeSet_eq hdim e hp n x hne]
        exact ⟨m, rfl⟩
      obtain ⟨I, hpr, hIx, hIt⟩ := (mem_splitVertexTypeSet_iff hdim e hp n x _).mp hmem
      have hIdx : idealIndex I = Nat.card 𝓀[K] ^ k := by
        rw [split_idealIndex_eq e hp I hpr, hIt]; dsimp; rw [hkm]
      exact ⟨⟨I, hpr, hIdx⟩, Subtype.ext hIx⟩
  congr 1
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

private lemma orderZetaSeries_eq_basinGenFun_of_principal {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (W : B.WayOut) (hW : ∀ m : ℕ, W.vertex m = mainOrderVertex hp m)
    (hP : ∀ m : ℕ, principalOrderZetaSeries K L p m = B.layerGenFun (mainOrderVertex hp m))
    (n : ℕ) :
    orderZetaSeries K L p n = B.basinGenFun (mainOrderVertex hp n) := by
  let _ := btLocallyFinite hp
  induction n with
  | zero =>
    rw [orderZetaSeries_zero hdim p, hP 0, ← hW 0,
      B.basinGenFun_eq_layerGenFun_of_mem W.vertex_zero_mem]
  | succ n ih =>
    rw [orderZetaSeries_succ hdim hp n, hP (n + 1), ih, ← hW (n + 1), ← hW n,
      W.basinGenFun_vertex_succ n]

/-- **Theorem B (formal unramified full order zeta)**:
`ζ_{𝒪_n}(X) = ζ_{\mathscr{B}_U, [𝒪_n]}^{\mathscr{P}}(X)`. -/
theorem unramified_orderZetaSeries_eq_basinGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    orderZetaSeries K L p n = (unramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  exact orderZetaSeries_eq_basinGenFun_of_principal hdim hp (unramifiedBuildingBT hp)
    (unramifiedWayOutBT hp) (unramifiedWayOutBT_vertex hp)
    (unramified_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp) n

/-- **Theorem B (formal ramified full order zeta)**:
`ζ_{𝒪_n}(X) = ζ_{\mathscr{B}_R, [𝒪_n]}^{\mathscr{P}}(X)`. -/
theorem ramified_orderZetaSeries_eq_basinGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    orderZetaSeries K L p n = (ramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let Δ := TauCeti.integerRingEquivIntegralClosure K L π
  have hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤ := ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ
  have hΔ_coe : (Δ : L) = (π : L) :=
    TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π
  exact orderZetaSeries_eq_basinGenFun_of_principal hdim hp (ramifiedBuildingBT hp)
    (ramifiedWayOutBT hp) (ramifiedWayOutBT_vertex hp)
    (ramified_principalOrderZetaSeries_eq_layerGenFun hdim hram hp hπ hΔ hΔ_coe) n

/-- **Theorem B (formal split full order zeta)**:
`ζ_{𝒪_n}(X) = ζ_{\mathscr{B}_S, [𝒪_n]}^{\mathscr{P}}(X)`. -/
theorem split_orderZetaSeries_eq_basinGenFun {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    orderZetaSeries K L p n = (splitBuildingBT e hp).basinGenFun (mainOrderVertex hp n) :=
  orderZetaSeries_eq_basinGenFun_of_principal hdim hp (splitBuildingBT e hp)
    (splitWayOutBT e hp) (splitWayOutBT_vertex e hp)
    (split_principalOrderZetaSeries_eq_layerGenFun hdim e hp) n

end FormalTheoremB

/-! ### 2. Iterated vertex-fiber sums and analytic `ℂ` Theorem B (`0 < s.re`) -/

section AnalyticTheoremB

private lemma summable_cpow_add_two_mul {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {s : ℂ} (hs : 0 < s.re) (d : ℕ) :
    Summable fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (d + 2 * k) := by
  have hq : 1 < (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hnorm_x : ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (lt_trans zero_lt_one (Finite.one_lt_card :
      1 < Nat.card 𝓀[K])), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hnorm_sq : ‖((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm_x two_ne_zero
  have hgeom : Summable fun k : ℕ ↦ (((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2) ^ k :=
    summable_geometric_of_norm_lt_one hnorm_sq
  have hfn : (fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (d + 2 * k)) =
      fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d * (((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2) ^ k := by
    ext k; rw [pow_add, pow_mul]
  rw [hfn]
  exact hgeom.mul_left _

private lemma tsum_eq_tsum_sigma_of_bijective {α β : Type*} {f : α → ℂ} {g : β → ℕ → ℂ}
    (Φ : α → (Σ _ : β, ℕ)) (hΦ : Function.Bijective Φ) (hf : Summable f)
    (hfg : ∀ a, f a = g (Φ a).1 (Φ a).2) (hrow : ∀ b, Summable (g b)) :
    ∑' a, f a = ∑' b, ∑' k, g b k := by
  let e := Equiv.ofBijective Φ hΦ
  have hg : Summable fun z : (Σ _ : β, ℕ) ↦ g z.1 z.2 := e.summable_iff.mp (hf.congr hfg)
  rw [tsum_congr hfg]
  exact (e.tsum_eq fun z : (Σ _ : β, ℕ) ↦ g z.1 z.2).trans (hg.tsum_sigma' hrow)

private lemma nonsplit_principalOrderZeta_eq_tsum_layer_tsum {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (n : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hlayer : ∀ x : BruhatTits.LatticeVertex 𝒪[K] K 2,
      x ∈ B.layer n ↔
        ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal), idealVertex hdim hΔ hp I hpr = x)
    (hdist : ∀ x : BruhatTits.LatticeVertex 𝒪[K] K 2, x ∈ B.layer n →
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x (mainOrderVertex hp n) =
        TauCeti.inertiaDegree K L * nonsplitSourceType hdim hΔ hp n x) :
    principalOrderZeta K L p n s =
      ∑' x : B.layer n, ∑' k : ℕ, ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
        ((BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x.1 (mainOrderVertex hp n) + 2 * k) := by
  classical
  have hfe : TauCeti.inertiaDegree K L * TauCeti.ramificationIndex K L = 2 := by
    rw [mul_comm]; exact (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdim
  let Φ : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} → (Σ _ : B.layer n, ℕ) := fun I ↦
    let x := idealVertex hdim hΔ hp I.1 I.2
    let hx : x ∈ B.layer n := (hlayer x).mpr ⟨I.1, I.2, rfl⟩
    let src := nonsplitSourceType hdim hΔ hp n x
    let k := (nonsplitIdealType I.1 I.2 - src) / TauCeti.ramificationIndex K L
    ⟨⟨x, hx⟩, k⟩
  have hΦ_type : ∀ I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      nonsplitIdealType I.1 I.2 =
        nonsplitSourceType hdim hΔ hp n (Φ I).1.1 +
          (Φ I).2 * TauCeti.ramificationIndex K L := fun I ↦ by
    change nonsplitIdealType I.1 I.2 =
      nonsplitSourceType hdim hΔ hp n (idealVertex hdim hΔ hp I.1 I.2) +
        ((nonsplitIdealType I.1 I.2 -
          nonsplitSourceType hdim hΔ hp n (idealVertex hdim hΔ hp I.1 I.2)) /
            TauCeti.ramificationIndex K L) * TauCeti.ramificationIndex K L
    have hmem : nonsplitIdealType I.1 I.2 ∈
        nonsplitVertexTypeSet hdim hΔ hp n (idealVertex hdim hΔ hp I.1 I.2) :=
      (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n _ _).mpr ⟨I.1, I.2, rfl, rfl⟩
    have hne : (nonsplitVertexTypeSet hdim hΔ hp n
        (idealVertex hdim hΔ hp I.1 I.2)).Nonempty := ⟨_, hmem⟩
    rw [nonsplit_vertexTypeSet_eq hdim hΔ hp n _ hne] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hepos : 0 < TauCeti.ramificationIndex K L := TauCeti.ramificationIndex_pos
    have hm_eq : (nonsplitIdealType I.1 I.2 -
        nonsplitSourceType hdim hΔ hp n (idealVertex hdim hΔ hp I.1 I.2)) /
          TauCeti.ramificationIndex K L = m := by
      rw [hm, Nat.add_sub_cancel_left, Nat.mul_div_cancel m hepos]
    rw [hm_eq, ← hm]
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro I₁ I₂ h
      have hv : idealVertex hdim hΔ hp I₁.1 I₁.2 = idealVertex hdim hΔ hp I₂.1 I₂.2 :=
        congrArg (fun z : (Σ _ : B.layer n, ℕ) ↦ z.1.1) h
      have hv1 : (Φ I₁).1.1 = (Φ I₂).1.1 := hv
      have hk : (Φ I₁).2 = (Φ I₂).2 := congrArg Sigma.snd h
      have ht : nonsplitIdealType I₁.1 I₁.2 = nonsplitIdealType I₂.1 I₂.2 := by
        rw [hΦ_type I₁, hΦ_type I₂, hv1, hk]
      exact Subtype.ext ((nonsplit_eq_of_idealVertex_eq_of_type_eq hdim hΔ hp I₁.1 I₂.1
        I₁.2 I₂.2 hv).mpr ht)
    · rintro ⟨⟨x, hx⟩, k⟩
      have hne : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty := by
        obtain ⟨I, hpr, hIx⟩ := (hlayer x).mp hx
        exact ⟨_, (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n x _).mpr ⟨I, hpr, hIx, rfl⟩⟩
      have hmem : nonsplitSourceType hdim hΔ hp n x + k * TauCeti.ramificationIndex K L ∈
          nonsplitVertexTypeSet hdim hΔ hp n x := by
        rw [nonsplit_vertexTypeSet_eq hdim hΔ hp n x hne]
        exact ⟨k, rfl⟩
      obtain ⟨I, hpr, hIx, hIt⟩ := (mem_nonsplitVertexTypeSet_iff hdim hΔ hp n x _).mp hmem
      refine ⟨⟨I, hpr⟩, ?_⟩
      have hfst : (Φ ⟨I, hpr⟩).1 = ⟨x, hx⟩ := Subtype.ext hIx
      have hsnd : (Φ ⟨I, hpr⟩).2 = k := by
        change (nonsplitIdealType I hpr -
          nonsplitSourceType hdim hΔ hp n (idealVertex hdim hΔ hp I hpr)) /
            TauCeti.ramificationIndex K L = k
        rw [hIx, hIt, Nat.add_sub_cancel_left, Nat.mul_div_cancel k TauCeti.ramificationIndex_pos]
      exact Sigma.ext hfst (heq_of_eq hsnd)
  have hterm : ∀ I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      (idealIndex I.1 : ℂ) ^ (-s) =
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
          ((BruhatTits.vertexGraph (K := K) (n := 2) p
              (isUnit_coe_of_irreducible hp)).dist (Φ I).1.1 (mainOrderVertex hp n) +
            2 * (Φ I).2) := fun I ↦ by
    rw [nonsplit_idealIndex_eq hdim hp I.1 I.2, hΦ_type I, mul_add,
      mul_left_comm (TauCeti.inertiaDegree K L) (Φ I).2, hfe, mul_comm (Φ I).2 2,
      ← hdist _ (Φ I).1.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul]
  rw [principalOrderZeta_def]
  exact tsum_eq_tsum_sigma_of_bijective Φ hΦ_bij (summable_principalOrderZeta hdim hp n hs)
    hterm fun x ↦ summable_cpow_add_two_mul hs _

/-- **Iterated vertex sum (`\label{eq: integrating first vertex}`, unramified case)**. -/
theorem unramified_principalOrderZeta_eq_tsum_layer_tsum {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' x : (unramifiedBuildingBT hp).layer n, ∑' k : ℕ, ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
        ((BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x.1 (mainOrderVertex hp n) + 2 * k) := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  exact nonsplit_principalOrderZeta_eq_tsum_layer_tsum hdim hΔ hp (unramifiedBuildingBT hp) n hs
    (unramified_ideals_in_the_building hdim hΔ hp n)
    fun _ hx ↦ unramified_dist_eq_contrib_sourceType hdim hΔ hp hx

/-- **Iterated vertex sum (`\label{eq: integrating first vertex}`, ramified case)**. -/
theorem ramified_principalOrderZeta_eq_tsum_layer_tsum {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' x : (ramifiedBuildingBT hp).layer n, ∑' k : ℕ, ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
        ((BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x.1 (mainOrderVertex hp n) + 2 * k) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let Δ := TauCeti.integerRingEquivIntegralClosure K L π
  have hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤ := ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ
  have hΔ_coe : (Δ : L) = (π : L) :=
    TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π
  exact nonsplit_principalOrderZeta_eq_tsum_layer_tsum hdim hΔ hp (ramifiedBuildingBT hp) n hs
    (ramified_ideals_in_the_building hdim hram hp hπ hΔ hΔ_coe n)
    fun _ hx ↦ by
      rw [hram.inertiaDegree_eq_one, one_mul]
      exact ramified_dist_eq_contrib_sourceType hdim hram hp hπ hΔ hΔ_coe hx

/-- **Iterated vertex sum (`\label{eq: integrating first vertex}`, split case)**. -/
theorem split_principalOrderZeta_eq_tsum_layer_tsum {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' x : (splitBuildingBT e hp).layer n, ∑' k : ℕ, ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
        ((BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          x.1 (mainOrderVertex hp n) + 2 * k) := by
  classical
  let B := splitBuildingBT e hp
  let hΔ := splitDelta_adjoin_eq_top e hp
  let Φ : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} → (Σ _ : B.layer n, ℕ) := fun I ↦
    let x := idealVertex hdim hΔ hp I.1 I.2
    let hx : x ∈ B.layer n := (split_ideals_in_the_building hdim e hp n x).mpr ⟨I.1, I.2, rfl⟩
    let k := (splitIdealType e I.1 I.2).1 - (splitSourceType hdim e hp n x).1
    ⟨⟨x, hx⟩, k⟩
  have hΦ_type : ∀ I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      splitIdealType e I.1 I.2 =
        ((splitSourceType hdim e hp n (Φ I).1.1).1 + (Φ I).2,
          (splitSourceType hdim e hp n (Φ I).1.1).2 + (Φ I).2) := fun I ↦ by
    change splitIdealType e I.1 I.2 =
      ((splitSourceType hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).1 +
          ((splitIdealType e I.1 I.2).1 -
            (splitSourceType hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).1),
        (splitSourceType hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).2 +
          ((splitIdealType e I.1 I.2).1 -
            (splitSourceType hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).1))
    have hmem : splitIdealType e I.1 I.2 ∈
        splitVertexTypeSet hdim e hp n (idealVertex hdim hΔ hp I.1 I.2) :=
      (mem_splitVertexTypeSet_iff hdim e hp n _ _).mpr ⟨I.1, I.2, rfl, rfl⟩
    have hne : (splitVertexTypeSet hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).Nonempty :=
      ⟨_, hmem⟩
    rw [split_vertexTypeSet_eq hdim e hp n _ hne] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hm_eq : (splitIdealType e I.1 I.2).1 -
        (splitSourceType hdim e hp n (idealVertex hdim hΔ hp I.1 I.2)).1 = m := by
      rw [hm]; dsimp; omega
    rw [hm_eq, ← hm]
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro I₁ I₂ h
      have hv : idealVertex hdim hΔ hp I₁.1 I₁.2 = idealVertex hdim hΔ hp I₂.1 I₂.2 :=
        congrArg (fun z : (Σ _ : B.layer n, ℕ) ↦ z.1.1) h
      have hv1 : (Φ I₁).1.1 = (Φ I₂).1.1 := hv
      have hk : (Φ I₁).2 = (Φ I₂).2 := congrArg Sigma.snd h
      have ht : splitIdealType e I₁.1 I₁.2 = splitIdealType e I₂.1 I₂.2 := by
        rw [hΦ_type I₁, hΦ_type I₂, hv1, hk]
      exact Subtype.ext ((split_eq_of_idealVertex_eq_of_type_eq hdim e hp I₁.1 I₂.1
        I₁.2 I₂.2 hv).mpr ht)
    · rintro ⟨⟨x, hx⟩, k⟩
      have hne : (splitVertexTypeSet hdim e hp n x).Nonempty := by
        obtain ⟨I, hpr, hIx⟩ := (split_ideals_in_the_building hdim e hp n x).mp hx
        exact ⟨_, (mem_splitVertexTypeSet_iff hdim e hp n x _).mpr ⟨I, hpr, hIx, rfl⟩⟩
      have hmem : ((splitSourceType hdim e hp n x).1 + k,
            (splitSourceType hdim e hp n x).2 + k) ∈
          splitVertexTypeSet hdim e hp n x := by
        rw [split_vertexTypeSet_eq hdim e hp n x hne]
        exact ⟨k, rfl⟩
      obtain ⟨I, hpr, hIx, hIt⟩ := (mem_splitVertexTypeSet_iff hdim e hp n x _).mp hmem
      refine ⟨⟨I, hpr⟩, ?_⟩
      have hfst : (Φ ⟨I, hpr⟩).1 = ⟨x, hx⟩ := Subtype.ext hIx
      have hsnd : (Φ ⟨I, hpr⟩).2 = k := by
        change (splitIdealType e I hpr).1 -
          (splitSourceType hdim e hp n (idealVertex hdim hΔ hp I hpr)).1 = k
        rw [hIx, hIt]; dsimp; omega
      exact Sigma.ext hfst (heq_of_eq hsnd)
  have hterm : ∀ I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      (idealIndex I.1 : ℂ) ^ (-s) =
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
          ((BruhatTits.vertexGraph (K := K) (n := 2) p
              (isUnit_coe_of_irreducible hp)).dist (Φ I).1.1 (mainOrderVertex hp n) +
            2 * (Φ I).2) := fun I ↦ by
    rw [split_idealIndex_eq e hp I.1 I.2, hΦ_type I]
    have hpow : ((splitSourceType hdim e hp n (Φ I).1.1).1 + (Φ I).2) +
        ((splitSourceType hdim e hp n (Φ I).1.1).2 + (Φ I).2) =
        (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
          (Φ I).1.1 (mainOrderVertex hp n) + 2 * (Φ I).2 := by
      rw [split_dist_eq_contrib_sourceType hdim e hp (Φ I).1.2]; omega
    rw [hpow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [principalOrderZeta_def]
  exact tsum_eq_tsum_sigma_of_bijective Φ hΦ_bij (summable_principalOrderZeta hdim hp n hs)
    hterm fun x ↦ summable_cpow_add_two_mul hs _

private lemma summable_layerWalkCoeff_of_eq {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (n : ℕ) (hP : principalOrderZetaSeries K L p n = B.layerGenFun (mainOrderVertex hp n))
    {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ (B.layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  have h := summable_principalOrderZeta_coeff hdim hp n hs
  rw [hP] at h
  simpa only [ImpactedBuilding.coeff_layerGenFun, Rat.cast_natCast] using h

private lemma summable_basinWalkCoeff_of_eq {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (n : ℕ) (hO : orderZetaSeries K L p n = B.basinGenFun (mainOrderVertex hp n))
    {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ (B.basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  have h := summable_orderZeta_coeff hdim hp n hs
  rw [hO] at h
  simpa only [ImpactedBuilding.coeff_basinGenFun, Rat.cast_natCast] using h

private lemma principalOrderZeta_eq_tsum_layerWalkCoeff_of_eq {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (n : ℕ) (hP : principalOrderZetaSeries K L p n = B.layerGenFun (mainOrderVertex hp n))
    {s : ℂ} (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' d : ℕ, (B.layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  have h := principalOrderZeta_eq_tsum_coeff hdim hp n hs
  rw [hP] at h
  simpa only [ImpactedBuilding.coeff_layerGenFun, Rat.cast_natCast] using h

private lemma orderZeta_eq_tsum_basinWalkCoeff_of_eq {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p)
    (B : ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)))
    (n : ℕ) (hO : orderZetaSeries K L p n = B.basinGenFun (mainOrderVertex hp n))
    {s : ℂ} (hs : 0 < s.re) :
    orderZeta K L p n s =
      ∑' d : ℕ, (B.basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  have h := orderZeta_eq_tsum_coeff hdim hp n hs
  rw [hO] at h
  simpa only [ImpactedBuilding.coeff_basinGenFun, Rat.cast_natCast] using h

section AnalyticUnramifiedRamifiedSplit

theorem summable_unramified_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((unramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  exact summable_layerWalkCoeff_of_eq hdim hp (unramifiedBuildingBT hp) n
    (unramified_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp n) hs

theorem summable_unramified_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((unramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  summable_basinWalkCoeff_of_eq hdim hp (unramifiedBuildingBT hp) n
    (unramified_orderZetaSeries_eq_basinGenFun hdim hp n) hs

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, analytic unramified principal case)**:
for all `0 < s.re`, `ζ_{𝒪_n}^P(s) = ζ_{\mathscr{B}_U, [𝒪_n]}(q^{-s})`. -/
theorem unramified_principalOrderZeta_eq_tsum_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' d : ℕ, ((unramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  exact principalOrderZeta_eq_tsum_layerWalkCoeff_of_eq hdim hp (unramifiedBuildingBT hp) n
    (unramified_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp n) hs

/-- **Theorem B (analytic unramified full order zeta)**:
for all `0 < s.re`, `ζ_{𝒪_n}(s) = ζ_{\mathscr{B}_U, [𝒪_n]}^{\mathscr{P}}(q^{-s})`. -/
theorem unramified_orderZeta_eq_tsum_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    orderZeta K L p n s =
      ∑' d : ℕ, ((unramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  orderZeta_eq_tsum_basinWalkCoeff_of_eq hdim hp (unramifiedBuildingBT hp) n
    (unramified_orderZetaSeries_eq_basinGenFun hdim hp n) hs

theorem summable_ramified_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((ramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let Δ := TauCeti.integerRingEquivIntegralClosure K L π
  exact summable_layerWalkCoeff_of_eq hdim hp (ramifiedBuildingBT hp) n
    (ramified_principalOrderZetaSeries_eq_layerGenFun hdim hram hp hπ
      (ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ)
      (TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π) n) hs

theorem summable_ramified_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((ramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  summable_basinWalkCoeff_of_eq hdim hp (ramifiedBuildingBT hp) n
    (ramified_orderZetaSeries_eq_basinGenFun hdim hram hp n) hs

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, analytic ramified principal case)**:
for all `0 < s.re`, `ζ_{𝒪_n}^P(s) = ζ_{\mathscr{B}_R, [𝒪_n]}(q^{-s})`. -/
theorem ramified_principalOrderZeta_eq_tsum_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' d : ℕ, ((ramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let Δ := TauCeti.integerRingEquivIntegralClosure K L π
  exact principalOrderZeta_eq_tsum_layerWalkCoeff_of_eq hdim hp (ramifiedBuildingBT hp) n
    (ramified_principalOrderZetaSeries_eq_layerGenFun hdim hram hp hπ
      (ramified_adjoin_integerRingEquiv_eq_top hdim hram hπ)
      (TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π) n) hs

/-- **Theorem B (analytic ramified full order zeta)**:
for all `0 < s.re`, `ζ_{𝒪_n}(s) = ζ_{\mathscr{B}_R, [𝒪_n]}^{\mathscr{P}}(q^{-s})`. -/
theorem ramified_orderZeta_eq_tsum_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    orderZeta K L p n s =
      ∑' d : ℕ, ((ramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  orderZeta_eq_tsum_basinWalkCoeff_of_eq hdim hp (ramifiedBuildingBT hp) n
    (ramified_orderZetaSeries_eq_basinGenFun hdim hram hp n) hs

theorem summable_split_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((splitBuildingBT e hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  summable_layerWalkCoeff_of_eq hdim hp (splitBuildingBT e hp) n
    (split_principalOrderZetaSeries_eq_layerGenFun hdim e hp n) hs

theorem summable_split_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun d : ℕ ↦ ((splitBuildingBT e hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  summable_basinWalkCoeff_of_eq hdim hp (splitBuildingBT e hp) n
    (split_orderZetaSeries_eq_basinGenFun hdim e hp n) hs

/-- **Theorem B (`\label{thm: principal zeta = vertex zeta}`, analytic split principal case)**:
for all `0 < s.re`, `ζ_{𝒪_n}^P(s) = ζ_{\mathscr{B}_S, [𝒪_n]}(q^{-s})`. -/
theorem split_principalOrderZeta_eq_tsum_layerWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    principalOrderZeta K L p n s =
      ∑' d : ℕ, ((splitBuildingBT e hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  principalOrderZeta_eq_tsum_layerWalkCoeff_of_eq hdim hp (splitBuildingBT e hp) n
    (split_principalOrderZetaSeries_eq_layerGenFun hdim e hp n) hs

/-- **Theorem B (analytic split full order zeta)**:
for all `0 < s.re`, `ζ_{𝒪_n}(s) = ζ_{\mathscr{B}_S, [𝒪_n]}^{\mathscr{P}}(q^{-s})`. -/
theorem split_orderZeta_eq_tsum_basinWalkCoeff {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    orderZeta K L p n s =
      ∑' d : ℕ, ((splitBuildingBT e hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d :=
  orderZeta_eq_tsum_basinWalkCoeff_of_eq hdim hp (splitBuildingBT e hp) n
    (split_orderZetaSeries_eq_basinGenFun hdim e hp n) hs

end AnalyticUnramifiedRamifiedSplit

/-- **Unified Theorem B (`\label{thm: principal zeta = vertex zeta}`, full trichotomy)**:
for any 2-dimensional reduced `K`-algebra `L`, uniformizer `p`, and `n : ℕ`, either:
* `L` is an unramified quadratic field extension (`B = unramifiedBuildingBT hp`), or
* `L` is a totally ramified quadratic field extension (`B = ramifiedBuildingBT hp`), or
* `L ≃ₐ[K] K × K` (`B = splitBuildingBT e hp`),
and in each case both the formal `PowerSeries ℚ` and analytic `ℂ` (`0 < s.re`) identities hold for
both `principalOrderZeta` (`layerGenFun`) and `orderZeta` (`basinGenFun`). -/
theorem principal_zeta_eq_vertex_zeta_trichotomy {K : Type u} {L : Type v}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (∃ hL : IsField L,
        let _ := hL.toField
        let _ := TauCeti.algebraicExtensionValuativeRel K L
        let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
        have _ := TauCeti.algebraicExtension_valuativeExtension K L
        have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
        (TauCeti.IsUnramified K L ∧
          principalOrderZetaSeries K L p n =
            (unramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) ∧
          orderZetaSeries K L p n =
            (unramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) ∧
          ∀ {s : ℂ}, 0 < s.re →
            principalOrderZeta K L p n s =
              (∑' d : ℕ, ((unramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
                ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d) ∧
            orderZeta K L p n s =
              (∑' d : ℕ, ((unramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
                ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d)) ∨
        (TauCeti.IsTotallyRamified K L ∧
          principalOrderZetaSeries K L p n =
            (ramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) ∧
          orderZetaSeries K L p n =
            (ramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) ∧
          ∀ {s : ℂ}, 0 < s.re →
            principalOrderZeta K L p n s =
              (∑' d : ℕ, ((ramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
                ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d) ∧
            orderZeta K L p n s =
              (∑' d : ℕ, ((ramifiedBuildingBT hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
                ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d))) ∨
      ∃ e : L ≃ₐ[K] K × K,
        principalOrderZetaSeries K L p n =
          (splitBuildingBT e hp).layerGenFun (mainOrderVertex hp n) ∧
        orderZetaSeries K L p n =
          (splitBuildingBT e hp).basinGenFun (mainOrderVertex hp n) ∧
        ∀ {s : ℂ}, 0 < s.re →
          principalOrderZeta K L p n s =
            (∑' d : ℕ, ((splitBuildingBT e hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
              ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d) ∧
          orderZeta K L p n s =
            (∑' d : ℕ, ((splitBuildingBT e hp).basinWalkCoeff d (mainOrderVertex hp n) : ℂ) *
              ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ d) := by
  rcases quadraticAlgebra_trichotomy (K := K) (L := L) hdim with ⟨hL, hfield⟩ | he
  · left; refine ⟨hL, ?_⟩
    let _ := hL.toField
    let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    rcases hfield with hunr | hram
    · have _ := hunr.1
      obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
      exact .inl ⟨hunr.1, unramified_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp n,
        unramified_orderZetaSeries_eq_basinGenFun hdim hp n, fun hs ↦
          ⟨unramified_principalOrderZeta_eq_tsum_layerWalkCoeff hdim hp n hs,
            unramified_orderZeta_eq_tsum_basinWalkCoeff hdim hp n hs⟩⟩
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
      let Δ := TauCeti.integerRingEquivIntegralClosure K L π
      exact .inr ⟨hram.1,
        ramified_principalOrderZetaSeries_eq_layerGenFun hdim hram.1 hp hπ
          (ramified_adjoin_integerRingEquiv_eq_top hdim hram.1 hπ)
          (TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π) n,
        ramified_orderZetaSeries_eq_basinGenFun hdim hram.1 hp n, fun hs ↦
          ⟨ramified_principalOrderZeta_eq_tsum_layerWalkCoeff hdim hram.1 hp n hs,
            ramified_orderZeta_eq_tsum_basinWalkCoeff hdim hram.1 hp n hs⟩⟩
  · obtain ⟨e⟩ := he
    exact .inr ⟨e,
      split_principalOrderZetaSeries_eq_layerGenFun hdim e hp n,
      split_orderZetaSeries_eq_basinGenFun hdim e hp n, fun hs ↦
        ⟨split_principalOrderZeta_eq_tsum_layerWalkCoeff hdim e hp n hs,
          split_orderZeta_eq_tsum_basinWalkCoeff hdim e hp n hs⟩⟩

end AnalyticTheoremB

/-! ### 4. Concrete `p`-adic non-vacuity witnesses for Theorems A and B -/

section NonVacuityWitnesses

/-- Concrete unramified witness (`K = ℚ_[2]`, `L = ℚ₂(ζ₃)`) jointly satisfying all hypotheses of
Theorems A and B (including residue characteristic `2`, where Proposition 14's `√ε` fails). -/
theorem unramified_mainTheorems_witness (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    let hp : Irreducible (2 : 𝒪[ℚ_[2]]) := @TauCeti.Padic.irreducible_natCast_self 2 ⟨by decide⟩
    let hdim : Module.finrank ℚ_[2] TauCeti.UnramifiedQuadratic = 2 :=
      TauCeti.UnramifiedQuadratic.finrank_eq_two
    (∃ Δ : integralClosure 𝒪[ℚ_[2]] TauCeti.UnramifiedQuadratic,
      ∃ hΔ : Algebra.adjoin 𝒪[ℚ_[2]] {Δ} = ⊤,
      ∀ x : BruhatTits.LatticeVertex 𝒪[ℚ_[2]] ℚ_[2] 2,
        x ∈ (unramifiedBuildingBT hp).layer n ↔
          ∃ (I : RankTwoIdeal ℚ_[2] TauCeti.UnramifiedQuadratic (2 : 𝒪[ℚ_[2]]) n)
            (hpr : I.ideal.IsPrincipal), idealVertex hdim hΔ hp I hpr = x) ∧
    principalOrderZetaSeries ℚ_[2] TauCeti.UnramifiedQuadratic (2 : 𝒪[ℚ_[2]]) n =
      (unramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) ∧
    orderZetaSeries ℚ_[2] TauCeti.UnramifiedQuadratic (2 : 𝒪[ℚ_[2]]) n =
      (unramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) ∧
    principalOrderZeta ℚ_[2] TauCeti.UnramifiedQuadratic (2 : 𝒪[ℚ_[2]]) n s =
      ∑' d : ℕ, ((unramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-s)) ^ d := by
  intro hp hdim
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top
    (K := ℚ_[2]) (L := TauCeti.UnramifiedQuadratic) hdim
  exact ⟨⟨Δ, hΔ, unramified_ideals_in_the_building hdim hΔ hp n⟩,
    unramified_principalOrderZetaSeries_eq_layerGenFun hdim hΔ hp n,
    unramified_orderZetaSeries_eq_basinGenFun hdim hp n,
    unramified_principalOrderZeta_eq_tsum_layerWalkCoeff hdim hp n hs⟩

/-- Concrete totally ramified witness (`K = ℚ_[3]`, `L = ℚ₃(√3)`) jointly satisfying all hypotheses
of Theorems A and B. -/
theorem ramified_mainTheorems_witness (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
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
    (∀ x : BruhatTits.LatticeVertex 𝒪[ℚ_[3]] ℚ_[3] 2,
      x ∈ (ramifiedBuildingBT hp).layer n ↔
        ∃ (I : RankTwoIdeal ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) n)
          (hpr : I.ideal.IsPrincipal), idealVertex hdim hΔ hp I hpr = x) ∧
    principalOrderZetaSeries ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) n =
      (ramifiedBuildingBT hp).layerGenFun (mainOrderVertex hp n) ∧
    orderZetaSeries ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) n =
      (ramifiedBuildingBT hp).basinGenFun (mainOrderVertex hp n) ∧
    principalOrderZeta ℚ_[3] TauCeti.TriadicSqrtThree (3 : 𝒪[ℚ_[3]]) n s =
      ∑' d : ℕ, ((ramifiedBuildingBT hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[ℚ_[3]] : ℂ) ^ (-s)) ^ d := by
  intro hp hdim hram π hπ Δ hΔ
  have hΔ_coe : (Δ : TauCeti.TriadicSqrtThree) = (π : TauCeti.TriadicSqrtThree) :=
    TauCeti.coe_integerRingEquivIntegralClosure_apply
      (K := ℚ_[3]) (M := TauCeti.TriadicSqrtThree) π
  exact ⟨ramified_ideals_in_the_building hdim hram hp hπ hΔ hΔ_coe n,
    ramified_principalOrderZetaSeries_eq_layerGenFun hdim hram hp hπ hΔ hΔ_coe n,
    ramified_orderZetaSeries_eq_basinGenFun hdim hram hp n,
    ramified_principalOrderZeta_eq_tsum_layerWalkCoeff hdim hram hp n hs⟩

/-- Concrete split witness (`K = ℚ_[2]`, `L = ℚ_[2] × ℚ_[2]`) jointly satisfying all hypotheses of
Theorems A and B. -/
theorem split_mainTheorems_witness (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    let hp : Irreducible (2 : 𝒪[ℚ_[2]]) := @TauCeti.Padic.irreducible_natCast_self 2 ⟨by decide⟩
    let e : (ℚ_[2] × ℚ_[2]) ≃ₐ[ℚ_[2]] (ℚ_[2] × ℚ_[2]) := AlgEquiv.refl
    let hdim : Module.finrank ℚ_[2] (ℚ_[2] × ℚ_[2]) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    (∀ x : BruhatTits.LatticeVertex 𝒪[ℚ_[2]] ℚ_[2] 2,
      x ∈ (splitBuildingBT e hp).layer n ↔
        ∃ (I : RankTwoIdeal ℚ_[2] (ℚ_[2] × ℚ_[2]) (2 : 𝒪[ℚ_[2]]) n)
          (hpr : I.ideal.IsPrincipal),
          idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = x) ∧
    principalOrderZetaSeries ℚ_[2] (ℚ_[2] × ℚ_[2]) (2 : 𝒪[ℚ_[2]]) n =
      (splitBuildingBT e hp).layerGenFun (mainOrderVertex hp n) ∧
    orderZetaSeries ℚ_[2] (ℚ_[2] × ℚ_[2]) (2 : 𝒪[ℚ_[2]]) n =
      (splitBuildingBT e hp).basinGenFun (mainOrderVertex hp n) ∧
    principalOrderZeta ℚ_[2] (ℚ_[2] × ℚ_[2]) (2 : 𝒪[ℚ_[2]]) n s =
      ∑' d : ℕ, ((splitBuildingBT e hp).layerWalkCoeff d (mainOrderVertex hp n) : ℂ) *
        ((Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-s)) ^ d := by
  intro hp e hdim
  exact ⟨split_ideals_in_the_building hdim e hp n,
    split_principalOrderZetaSeries_eq_layerGenFun hdim e hp n,
    split_orderZetaSeries_eq_basinGenFun hdim e hp n,
    split_principalOrderZeta_eq_tsum_layerWalkCoeff hdim e hp n hs⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_08365

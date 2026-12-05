module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarGirth
public import Papers.arxiv_2608_15257.LocalDischarging
public import Papers.arxiv_2608_15257.ReplacementPotential

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Main Results: Local Reducibility, the Chen--Raspaud Theorem, and Planar Girth Corollary

This module combines Choi's replacements, the triangle--star extension, the constant-weight quota
theorem, and the global discharging argument to prove the main theorems of Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`), together with non-degenerate
intended-domain and hypothesis-sharpness witnesses. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Local reducibility**: `not_isDeficientThreadList_of_choi_minimal`.
- **Chen--Raspaud conjecture / main theorem**:
  `nonempty_hom_kneserGraph_of_eoddGirth_of_maxAverageDegree_lt`, `chen_raspaud_theorem`,
  `le_eoddGirth_iff_isBipartite_or_le_oddGirth`, `chen_raspaud_theorem_of_oddGirth`.
- **Planar girth corollary**:
  `le_egirth_iff_isAcyclic_or_le_girth`,
  `nonempty_hom_kneserGraph_of_isTopologicallyPlanar_of_le_egirth`,
  `chen_raspaud_planar_corollary`, `chen_raspaud_planar_corollary_of_girth`.
- **Intended-domain and sharpness witnesses**: `chen_raspaud_nonbipartite_witness_cycleGraph`,
  `chen_raspaud_planar_witness_cycleGraph`, `chen_raspaud_eoddGirth_sharpness_cycleGraph`,
  `chen_raspaud_planar_girth_sharpness_completeGraph_fin_four`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 1 (, , lines 104--108, 162--165) and Section 5
  (, lines 754--780): proof of the Chen--Raspaud conjecture.
- Section 4 (Corollary 4.2 , lines 700--750):
  `not_isDeficientThreadList_of_choi_minimal`.
- Section 5 (Corollary 5.1 , lines 784--797):
  `nonempty_hom_kneserGraph_of_isTopologicallyPlanar_of_le_egirth`,
  `chen_raspaud_planar_corollary`, and `chen_raspaud_planar_corollary_of_girth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Local Reducibility -/

section LocalReducibility

/-- **Local reducibility**: in a connected four-stage optimal counterexample
`G₀` with minimum degree at least `2`, at least one `3⁺`-vertex, and no pendent cycle (`1 ≤ k`),
no `3⁺`-vertex `v` has a deficient list of incident maximal thread lengths. -/
theorem not_isDeficientThreadList_of_choi_minimal {V : Type*} [Fintype V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) :
    ¬ IsDeficientThreadList k (incidentLen hconn hmin hthree hnocyc hv) := by
  classical
  intro hdef
  have hnothr : ¬ ∃ (a b : V) (p : G₀.Walk a b), IsThread G₀ p (2 * k) :=
    (choi_structural_reduction hk hopt hconn hmin hthree).2
  let tOrig : G₀.neighborFinset v → ℕ := incidentLen hconn hmin hthree hnocyc hv
  have htOrig_bounds : ∀ u : G₀.neighborFinset v, 1 ≤ tOrig u ∧ tOrig u ≤ 2 * k - 1 :=
    fun u ↦
      ⟨one_le_incidentLen hconn hmin hthree hnocyc hv u,
        by
          simpa only [tOrig, incidentLen_def] using isStrongThread_length_le_of_no_two_mul_thread
            hnothr (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u)⟩
  let d : ℕ := Fintype.card (G₀.neighborFinset v)
  let idx : Fin d ≃ G₀.neighborFinset v := (Fintype.equivFin (G₀.neighborFinset v)).symm
  let t : Fin d → ℕ := fun i ↦ tOrig (idx i)
  let q : Fin d → ℕ := fun i ↦ k - t i / 2
  have ht_bounds : ∀ i : Fin d, 1 ≤ t i ∧ t i ≤ 2 * k - 1 := fun i ↦ htOrig_bounds (idx i)
  have hdef_idx : IsDeficientThreadList k t := by
    rw [isDeficientThreadList_iff] at hdef ⊢
    have hcard_eq : Fintype.card (Fin d) = Fintype.card (G₀.neighborFinset v) :=
      Fintype.card_congr idx
    have hsum_eq : (∑ i : Fin d, t i) = ∑ u : G₀.neighborFinset v, tOrig u :=
      Fintype.sum_equiv idx t tOrig fun _ ↦ rfl
    rwa [hcard_eq, hsum_eq]
  have hq_sum : (∑ i : Fin d, q i) ≤ 2 * k :=
    (card_le_sum_quota_and_le_two_mul ht_bounds hdef_idx).2
  let J : SimpleGraph (Fin d) := quotaConstraintGraph k q
  have hcol_of_compat : ∀ (c_old : G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv}
      →g kneserGraph (Fin (2 * k + 1)) k),
      (∀ i j : Fin d, J.Adj i j →
        IsThreadCompatible k (t i + t j)
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx i))
          (c_old (oldEnd hconn hmin hthree hnocyc hv idx j))) →
      False := by
    intro c_old hcompat
    have hcompat_u : ∀ u₁ u₂ : G₀.neighborFinset v,
        (quotaConstraintGraph k (fun u ↦ k - tOrig u / 2)).Adj u₁ u₂ →
        IsThreadCompatible k (tOrig u₁ + tOrig u₂)
          (c_old ⟨incidentEnd hconn hmin hthree hnocyc hv u₁,
            incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₁⟩)
          (c_old ⟨incidentEnd hconn hmin hthree hnocyc hv u₂,
            incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₂⟩) := by
      intro u₁ u₂ hadj
      rw [quotaConstraintGraph_adj] at hadj
      have hadjJ : J.Adj (idx.symm u₁) (idx.symm u₂) :=
        quotaConstraintGraph_adj.mpr ⟨fun h ↦ hadj.1 (idx.symm.injective h), by
          simpa only [q, t, idx.apply_symm_apply] using hadj.2⟩
      have hc := hcompat (idx.symm u₁) (idx.symm u₂) hadjJ
      have h1 : oldEnd hconn hmin hthree hnocyc hv idx (idx.symm u₁) =
          ⟨incidentEnd hconn hmin hthree hnocyc hv u₁,
            incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₁⟩ :=
        Subtype.ext (by simp [oldEnd_val])
      have h2 : oldEnd hconn hmin hthree hnocyc hv idx (idx.symm u₂) =
          ⟨incidentEnd hconn hmin hthree hnocyc hv u₂,
            incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₂⟩ :=
        Subtype.ext (by simp [oldEnd_val])
      simpa only [t, tOrig, idx.apply_symm_apply, h1, h2] using hc
    have hG₀_col := nonempty_hom_kneserGraph_of_deficient_oldVerts_coloring hconn hmin hthree hnocyc
      hv hk (fun u ↦ (htOrig_bounds u).2) hdef c_old hcompat_u
    exact (isCRCounterexample_iff.mp (isFourStageOptimalCounterexample_iff.mp hopt).1).2.2.false
      (Classical.choice hG₀_col)
  rcases quotaConstraintGraph_empty_or_star_or_triangle hq_sum with hemp | hstar | htri
  · obtain ⟨c_old⟩ :=
      induce_compl_removedVerts_colorable_of_minimal hopt hconn hmin hthree hnocyc hv
    exact hcol_of_compat c_old fun i j hij ↦ False.elim (hemp i j hij)
  · obtain ⟨c_old, hc_old⟩ :=
      nonempty_hom_kneserGraph_induce_compl_removedVerts_of_star hk hopt hconn hmin hthree hnocyc
        hv idx J hstar
    exact hcol_of_compat c_old hc_old
  · obtain ⟨a, b, c, hab, hac, hbc, hJ⟩ := htri
    have hJ_ts : ∀ u w : Fin d, J.Adj u w → u = a ∨ w = a ∨ s(u, w) = s(b, c) := by
      intro u w huw
      rcases (hJ u w).mp huw with h | h | h
      · have ha_mem : a ∈ s(u, w) := h ▸ Sym2.mem_mk_left a b
        rw [Sym2.mem_iff] at ha_mem
        exact ha_mem.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (Or.inl h2.symm))
      · have ha_mem : a ∈ s(u, w) := h ▸ Sym2.mem_mk_left a c
        rw [Sym2.mem_iff] at ha_mem
        exact ha_mem.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (Or.inl h2.symm))
      · exact Or.inr (Or.inr h)
    have ht_sum : 2 * k + 1 < t a + t b + t c := by
      have h2 :=
        two_mul_add_two_le_add_three_of_isDeficientThreadList ht_bounds hdef_idx hab hac hbc
      omega
    obtain ⟨c_old, hc_old⟩ :=
      nonempty_hom_kneserGraph_induce_compl_removedVerts_of_triangle_star hk hopt hconn hmin hthree
        hnocyc hv idx J hab hac hbc hJ_ts ht_sum
    exact hcol_of_compat c_old hc_old

end LocalReducibility

/-! ### 2. The Chen--Raspaud Theorem -/

section MainTheorem

/-- **Main theorem in general `1 ≤ k`, extended odd-girth form**: every
finite simple graph `G` with `((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth` and
`G.maxAverageDegree < 2 + 1 / (k : ℝ)` admits a `(2k + 1 : k)`-coloring. -/
theorem nonempty_hom_kneserGraph_of_eoddGirth_of_maxAverageDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  by_contra hnot
  have hce : IsCRCounterexample k G :=
    isCRCounterexample_iff.mpr ⟨hog, hmad, not_nonempty_iff.mp hnot⟩
  obtain ⟨_, G₀, _, hopt, hconn, hmin, hthree, _⟩ :=
    exists_choi_minimal_counterexample.{_, 0} hk hce
  have hnocyc : ¬ HasPendentCycle G₀ :=
    (choi_structural_reduction hk hopt hconn hmin hthree).1
  have hno_def : ∀ (v : _) (hv : 3 ≤ G₀.degree v),
      ¬ IsDeficientThreadList k (incidentLen hconn hmin hthree hnocyc hv) :=
    fun _ hv ↦ not_isDeficientThreadList_of_choi_minimal hk hopt hconn hmin hthree hnocyc hv
  have hmad_ge : 2 + 1 / (k : ℝ) ≤ G₀.maxAverageDegree :=
    two_add_inv_le_maxAverageDegree_of_no_deficient hconn hmin hthree hnocyc hk hno_def
  exact not_lt_of_ge hmad_ge
    (isCRCounterexample_iff.mp (isFourStageOptimalCounterexample_iff.mp hopt).1).2.1

/-- **The Chen--Raspaud Theorem**: for every `2 ≤ k`,
every finite simple graph `G` with extended odd girth at least `2k + 1` and maximum average degree
strictly less than `2 + 1 / k` has a `(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  nonempty_hom_kneserGraph_of_eoddGirth_of_maxAverageDegree_lt (by omega) hog hmad

/-- Equivalence between the `ℕ∞`-valued extended odd-girth bound `(m : ℕ∞) ≤ G.eoddGirth` and the
`ℕ`-valued disjunction `G.IsBipartite ∨ m ≤ G.oddGirth` (guarding `oddGirth = 0` on bipartite
graphs). -/
theorem le_eoddGirth_iff_isBipartite_or_le_oddGirth {V : Type*} {G : SimpleGraph V} (m : ℕ) :
    (m : ℕ∞) ≤ G.eoddGirth ↔ G.IsBipartite ∨ m ≤ G.oddGirth := by
  constructor
  · intro hm
    by_cases hb : G.IsBipartite
    · exact Or.inl hb
    · right
      rw [← natCast_oddGirth_eq_eoddGirth hb] at hm
      exact ENat.natCast_le_natCast.mp hm
  · rintro (hb | hm)
    · rw [hb.eoddGirth_eq_top]
      exact le_top
    · exact (ENat.natCast_le_natCast.mpr hm).trans natCast_oddGirth_le_eoddGirth

/-- `oddGirth` formulation of the Chen--Raspaud theorem: for `2 ≤ k`, any finite simple graph `G`
that is bipartite or satisfies `2 * k + 1 ≤ G.oddGirth`, and satisfies
`G.maxAverageDegree < 2 + 1 / k`, admits a `(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_theorem_of_oddGirth {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hog : G.IsBipartite ∨ 2 * k + 1 ≤ G.oddGirth)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  chen_raspaud_theorem hk ((le_eoddGirth_iff_isBipartite_or_le_oddGirth (2 * k + 1)).mpr hog) hmad

end MainTheorem

/-! ### 3. Planar Girth Corollary -/

section PlanarCorollary

/-- Equivalence between the `ℕ∞`-valued extended girth bound `(m : ℕ∞) ≤ G.egirth` and the
`ℕ`-valued disjunction `G.IsAcyclic ∨ m ≤ G.girth` (guarding Mathlib's totalized `girth = 0` on
forests). -/
theorem le_egirth_iff_isAcyclic_or_le_girth {V : Type*} {G : SimpleGraph V} (m : ℕ) :
    (m : ℕ∞) ≤ G.egirth ↔ G.IsAcyclic ∨ m ≤ G.girth := by
  constructor
  · intro hm
    by_cases ha : G.IsAcyclic
    · exact Or.inl ha
    · right
      obtain ⟨_, c, hc, hlen⟩ := exists_girth_eq_length.mpr ha
      have hle_e : G.egirth ≤ (G.girth : ℕ∞) := hlen ▸ hc.egirth_le_length
      exact ENat.natCast_le_natCast.mp (hm.trans hle_e)
  · rintro (ha | hm)
    · rw [egirth_eq_top.mpr ha]
      exact le_top
    · exact (ENat.natCast_le_natCast.mpr hm).trans natCast_girth_le_egirth

/-- General `1 ≤ k` planar-girth corollary in extended-girth form: every finite topologically
planar simple graph with `((4 * k + 2 : ℕ) : ℕ∞) ≤ G.egirth` admits a `(2k + 1 : k)`-coloring. -/
theorem nonempty_hom_kneserGraph_of_isTopologicallyPlanar_of_le_egirth {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hG : G.IsTopologicallyPlanar)
    (hgirth : ((4 * k + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  have := Fintype.ofFinite V
  have hmad_g : G.maxAverageDegree < (2 * ((4 * k + 2 : ℕ) : ℝ)) / (((4 * k + 2 : ℕ) : ℝ) - 2) :=
    hG.maxAverageDegree_lt_of_le_egirth (g := 4 * k + 2) (by omega) hgirth
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmad_eq :
      (2 * ((4 * k + 2 : ℕ) : ℝ)) / (((4 * k + 2 : ℕ) : ℝ) - 2) = 2 + 1 / (k : ℝ) := by
    push_cast
    field_simp [hk_ne]
    ring
  have hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ) := hmad_eq ▸ hmad_g
  have hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
    have hle : ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((4 * k + 2 : ℕ) : ℕ∞) :=
      ENat.natCast_le_natCast.mpr (by omega)
    exact hle.trans (hgirth.trans egirth_le_eoddGirth)
  exact nonempty_hom_kneserGraph_of_eoddGirth_of_maxAverageDegree_lt hk hog hmad

/-- **Planar girth corollary**: for every `2 ≤ k`, every finite
topologically planar simple graph of extended girth at least `4k + 2` has a
`(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_planar_corollary {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.IsTopologicallyPlanar)
    (hgirth : ((4 * k + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  nonempty_hom_kneserGraph_of_isTopologicallyPlanar_of_le_egirth (by omega) hG hgirth

/-- `ℕ`-valued `girth` form of : for every `2 ≤ k`, every finite topologically
planar simple graph that is acyclic (`IsAcyclic`) or satisfies `4 * k + 2 ≤ G.girth` has a
`(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_planar_corollary_of_girth {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.IsTopologicallyPlanar)
    (hgirth : G.IsAcyclic ∨ 4 * k + 2 ≤ G.girth) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  chen_raspaud_planar_corollary hk hG ((le_egirth_iff_isAcyclic_or_le_girth (4 * k + 2)).mpr hgirth)

end PlanarCorollary

/-! ### 4. Intended-Domain Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Positive non-bipartite intended-domain witness for : for every `2 ≤ k`, the
odd cycle `cycleGraph (2 * k + 1)` is non-bipartite with `eoddGirth = 2 * k + 1`,
`oddGirth = 2 * k + 1`, `maxAverageDegree = 2 < 2 + 1 / k`, and admits a `(2k + 1 : k)`-coloring.
-/
theorem chen_raspaud_nonbipartite_witness_cycleGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ (cycleGraph (2 * k + 1)).IsBipartite ∧
      (cycleGraph (2 * k + 1)).eoddGirth = ((2 * k + 1 : ℕ) : ℕ∞) ∧
      (cycleGraph (2 * k + 1)).oddGirth = 2 * k + 1 ∧
      (cycleGraph (2 * k + 1)).maxAverageDegree = 2 ∧
      (cycleGraph (2 * k + 1)).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      Nonempty (cycleGraph (2 * k + 1) →g kneserGraph (Fin (2 * k + 1)) k) := by
  have hk1 : 1 ≤ k := by omega
  have hcol : Nonempty (cycleGraph (2 * k + 1) →g kneserGraph (Fin (2 * k + 1)) k) :=
    nonempty_hom_kneserGraph_cycleGraph hk1 (Or.inr le_rfl)
  have ⟨f⟩ := hcol
  have hog_ge : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (cycleGraph (2 * k + 1)).eoddGirth := by
    have heq : (kneserGraph (Fin (2 * k + 1)) k).eoddGirth = ((2 * k + 1 : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_mul] using eoddGirth_kneserGraph_two_mul_add_one hk1
    exact heq ▸ hom_eoddGirth_le f
  have hog_le : (cycleGraph (2 * k + 1)).eoddGirth ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
    have hc : (cycleGraph.cycle (2 * k - 2)).IsCycle := cycleGraph.isCycle_cycle
    have hlen : (cycleGraph.cycle (2 * k - 2)).length = 2 * k + 1 := by
      rw [cycleGraph.length_cycle]; omega
    have hodd : Odd (cycleGraph.cycle (2 * k - 2)).length := hlen ▸ ⟨k, rfl⟩
    have hm : 2 * k + 1 = (2 * k - 2) + 3 := by omega
    rw [hm]
    simpa [hlen, ← hm] using hc.eoddGirth_le_length hodd
  have hog_eq : (cycleGraph (2 * k + 1)).eoddGirth = ((2 * k + 1 : ℕ) : ℕ∞) :=
    le_antisymm hog_le hog_ge
  have hnb : ¬ (cycleGraph (2 * k + 1)).IsBipartite := by
    rw [← eoddGirth_ne_top, hog_eq]
    exact ENat.natCast_ne_top _
  have hodd_nat : (cycleGraph (2 * k + 1)).oddGirth = 2 * k + 1 := by
    rw [oddGirth_def, hog_eq, ENat.toNat_natCast]
  have hmad : (cycleGraph (2 * k + 1)).maxAverageDegree = 2 :=
    maxAverageDegree_cycleGraph (by omega)
  have hmad_lt : (cycleGraph (2 * k + 1)).maxAverageDegree < 2 + 1 / (k : ℝ) := by
    rw [hmad]
    have : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  exact ⟨hnb, hog_eq, hodd_nat, hmad, hmad_lt, hcol⟩

/-- Positive non-acyclic intended-domain witness for : for every `2 ≤ k`,
`cycleGraph (4 * k + 2)` is straight-line (hence topologically) planar, non-acyclic, has
`egirth = 4 * k + 2`, `girth = 4 * k + 2`, `maxAverageDegree = 2 < 2 + 1 / k`, and admits a
`(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_planar_witness_cycleGraph {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (4 * k + 2)).IsTopologicallyPlanar ∧
      ¬ (cycleGraph (4 * k + 2)).IsAcyclic ∧
      (cycleGraph (4 * k + 2)).egirth = ((4 * k + 2 : ℕ) : ℕ∞) ∧
      (cycleGraph (4 * k + 2)).girth = 4 * k + 2 ∧
      (cycleGraph (4 * k + 2)).maxAverageDegree = 2 ∧
      (cycleGraph (4 * k + 2)).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      Nonempty (cycleGraph (4 * k + 2) →g kneserGraph (Fin (2 * k + 1)) k) := by
  have hplan : (cycleGraph (4 * k + 2)).IsTopologicallyPlanar :=
    (isStraightLinePlanar_cycleGraph (4 * k + 2)).isTopologicallyPlanar
  have heg : (cycleGraph (4 * k + 2)).egirth = ((4 * k + 2 : ℕ) : ℕ∞) :=
    egirth_cycleGraph_of_three_le (by omega)
  have hna : ¬ (cycleGraph (4 * k + 2)).IsAcyclic := by
    rw [← egirth_eq_top, heg]
    exact ENat.natCast_ne_top _
  have hg : (cycleGraph (4 * k + 2)).girth = 4 * k + 2 := by
    change (cycleGraph (4 * k + 2)).egirth.toNat = 4 * k + 2
    rw [heg, ENat.toNat_natCast]
  have hmad : (cycleGraph (4 * k + 2)).maxAverageDegree = 2 :=
    maxAverageDegree_cycleGraph (by omega)
  have hmad_lt : (cycleGraph (4 * k + 2)).maxAverageDegree < 2 + 1 / (k : ℝ) := by
    rw [hmad]
    have : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have hcol : Nonempty (cycleGraph (4 * k + 2) →g kneserGraph (Fin (2 * k + 1)) k) :=
    chen_raspaud_planar_corollary hk hplan (by rw [heg])
  exact ⟨hplan, hna, heg, hg, hmad, hmad_lt, hcol⟩

/-- Odd-girth sharpness witness for : for every `2 ≤ k`, the odd cycle
`cycleGraph (2 * k - 1)` satisfies `maxAverageDegree = 2 < 2 + 1 / k`, yet has
`eoddGirth = 2 * k - 1 < 2 * k + 1` and admits no `(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_eoddGirth_sharpness_cycleGraph {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k - 1)).maxAverageDegree < 2 + 1 / (k : ℝ) ∧
      (cycleGraph (2 * k - 1)).eoddGirth = ((2 * k - 1 : ℕ) : ℕ∞) ∧
      (cycleGraph (2 * k - 1)).eoddGirth < ((2 * k + 1 : ℕ) : ℕ∞) ∧
      IsEmpty (cycleGraph (2 * k - 1) →g kneserGraph (Fin (2 * k + 1)) k) := by
  have hmad : (cycleGraph (2 * k - 1)).maxAverageDegree < 2 + 1 / (k : ℝ) := by
    rw [maxAverageDegree_cycleGraph (by omega)]
    have : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have hog_le : (cycleGraph (2 * k - 1)).eoddGirth ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
    have hm : 2 * k - 1 = (2 * k - 4) + 3 := by omega
    have hc : (cycleGraph.cycle (2 * k - 4)).IsCycle := cycleGraph.isCycle_cycle
    have hlen : (cycleGraph.cycle (2 * k - 4)).length = 2 * k - 1 := by
      rw [cycleGraph.length_cycle]; omega
    have hodd : Odd (cycleGraph.cycle (2 * k - 4)).length := hlen ▸ ⟨k - 1, by omega⟩
    rw [hm]
    simpa [hlen, ← hm] using hc.eoddGirth_le_length hodd
  have hog_ge : ((2 * k - 1 : ℕ) : ℕ∞) ≤ (cycleGraph (2 * k - 1)).eoddGirth := by
    have hk1 : 1 ≤ k - 1 := by omega
    obtain ⟨g⟩ := nonempty_hom_kneserGraph_cycleGraph hk1
      (Or.inr (by omega : 2 * (k - 1) + 1 ≤ 2 * k - 1))
    have hden := eoddGirth_kneserGraph_two_mul_add_one hk1
    have hcast : (2 * ((k - 1 : ℕ) : ℕ∞) + 1) = ((2 * k - 1 : ℕ) : ℕ∞) := by
      have hnat : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
      rw [← hnat]
      push_cast
      rfl
    rw [hcast] at hden
    exact hden ▸ hom_eoddGirth_le g
  have hog_eq : (cycleGraph (2 * k - 1)).eoddGirth = ((2 * k - 1 : ℕ) : ℕ∞) :=
    le_antisymm hog_le hog_ge
  have hog_lt : (cycleGraph (2 * k - 1)).eoddGirth < ((2 * k + 1 : ℕ) : ℕ∞) := by
    rw [hog_eq]
    exact_mod_cast (by omega : 2 * k - 1 < 2 * k + 1)
  have hemp : IsEmpty (cycleGraph (2 * k - 1) →g kneserGraph (Fin (2 * k + 1)) k) := by
    refine ⟨fun f ↦ ?_⟩
    have hle := hom_eoddGirth_le f
    have hden := eoddGirth_kneserGraph_two_mul_add_one (k := k) (by omega)
    have hcast : (2 * (k : ℕ∞) + 1) = ((2 * k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hcast] at hden
    rw [hden, hog_eq] at hle
    have hnat := ENat.natCast_le_natCast.mp hle
    omega
  exact ⟨hmad, hog_eq, hog_lt, hemp⟩

/-- Planar-girth sharpness witness for  (and `mad < 3` at `k = 1`): for every
`1 ≤ k`, `completeGraph (Fin 4)` is topologically planar with `egirth = 3`, `eoddGirth = 3`,
`maxAverageDegree = 3`, and admits no `(2k + 1 : k)`-coloring. -/
theorem chen_raspaud_planar_girth_sharpness_completeGraph_fin_four {k : ℕ} (hk : 1 ≤ k) :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧
      (completeGraph (Fin 4)).egirth = 3 ∧
      (completeGraph (Fin 4)).eoddGirth = 3 ∧
      (completeGraph (Fin 4)).maxAverageDegree = 3 ∧
      IsEmpty (completeGraph (Fin 4) →g kneserGraph (Fin (2 * k + 1)) k) := by
  have hplan := planar_girth_sharpness_completeGraph_fin_four
  have hmad : (completeGraph (Fin 4)).maxAverageDegree = 3 :=
    maxAverageDegree_completeGraph_fin_four
  have hog : (completeGraph (Fin 4)).eoddGirth = 3 := by
    simpa [completeGraph] using eoddGirth_top (α := Fin 4)
      (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide)
  have hemp : IsEmpty (completeGraph (Fin 4) →g kneserGraph (Fin (2 * k + 1)) k) := by
    refine ⟨fun f ↦ ?_⟩
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)),
        i ≠ j → Disjoint (f i).1 (f j).1 := fun i _ j _ hij ↦
      (kneserGraph_adj_iff_disjoint hk (f i) (f j)).mp (f.map_rel hij)
    have hcard_u : (Finset.univ.biUnion fun i : Fin 4 ↦ (f i).1).card = 4 * k := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i _ ↦ (f i).2]
      simp [Finset.sum_const, mul_comm]
    have hle : (Finset.univ.biUnion fun i : Fin 4 ↦ (f i).1).card ≤ 2 * k + 1 := by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.biUnion fun i : Fin 4 ↦ (f i).1)
    omega
  exact ⟨hplan.1, hplan.2.1, hog, hmad, hemp⟩

end Witnesses

end Papers.arxiv_2608_15257

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.FarthestExtraction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Tactic.Zify

/-!
# Rebuilt Diameter Estimate and Main Theorem (`arXiv:2610.09648`)

Formalizes Lemma 5.4 (`\label{lem:rebuilt-estimate}`, `lem_rebuilt_estimate`) and Theorem 1.1
(`\label{thm:main}`, `thm_main`, `thm_main_orientation`) from Section 1 and Section 5 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

Given a `CoreState G p` whose saving `δ` lies in the deficit range `δ + 9 ≤ r + t`,
`rebuiltCoreState` packages the rebuilt central subgraph from Lemma 5.2, `lem_rebuilt_estimate`
combines the rebuilt core distance bounds of
Lemma 5.3 with `odd_core_pair_bound` and `even_core_diam_le` to
show that any rebuilding with `δ' ≥ δ` yields diameter at most `⌈d^2 / 2⌉ + d + 18`, and `thm_main`
closes the well-ordering over finitely many rebuildings alongside the small-diameter,
minimum-radius, and edge-cover regimes.

## Main declarations

* `Papers.arxiv_2610_09648.rebuiltCoreState`: bundled `CoreState G p` for the rebuilt core.
* `Papers.arxiv_2610_09648.lem_rebuilt_estimate`: Lemma 5.4.
* `Papers.arxiv_2610_09648.thm_main`, `Papers.arxiv_2610_09648.thm_main_orientation`:
  Theorem 1.1, proving
  `G.orientedDiam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18`.
* `Papers.arxiv_2610_09648.thm_main_nonvacuous`: unconditional non-degenerate witness on `K₃`.

## Source correspondence

* `new.tex`, Section 1 (`\label{thm:main}`, lines 51–56) and
  Section 5 (`\label{lem:rebuilt-estimate}`, lines 548–572; proof of Theorem 1.1, lines 574–582).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

section RebuiltCoreStateSection

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Bundled `CoreState G p` constructed from the rebuilt central subgraph along
`Q_pξ.append Q_ξw` (`Lemma 5.2`). -/
noncomputable def rebuiltCoreState
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (U : Set V) {ξ w : V}
    (Q_pξ : G.Walk p ξ) (Q_ξw : G.Walk ξ w)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hw_dist : G.dist p w = radNat G)
    (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam)
    (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    {K : ℕ}
    (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ →
      ∀ R_we : G.Walk w e, R_we.IsPath →
      (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
      2 * rebuiltBranchLen G.diam - K ≤ R_we.length) :
    CoreState G p :=
  let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
    Q_ξw hQ_ξw_len
  have hc := rebuilt_core hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
    Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
  { q := w
    hpq := hw_dist
    Q := Q_pξ.append Q_ξw
    hQ := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    H := T.coreGraph
    hHG := hc.1
    hHconn := hc.2.1
    hHbr := hc.2.2.1
    hcross := fun x hx y hy hadj ↦
      ⟨(hc.2.2.2.1 x hx y hy hadj).left_mem, (hc.2.2.2.1 x hx y hy hadj).right_mem⟩
    oH := T.coreOrient
    hoH := hc.2.2.2.2.1 }

end RebuiltCoreStateSection

section RebuiltEstimateSection

/-- Lemma 5.4 (`\label{lem:rebuilt-estimate}`, `new.tex` lines 548–572): in the deficit range
`β ≤ δ ≤ r + t - 9`, rebuilding at `(U, ξ, w)` with new saving `δ' ≥ δ` produces a global strong
orientation of diameter at most `quadBound G.diam + G.diam + 18`. -/
theorem lem_rebuilt_estimate {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (hd3 : 3 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) {δ : ℕ}
    (hδ_lo : paramBeta (excessRad G.diam (radNat G)) ≤ δ)
    (hδ_hi : δ + 9 ≤ halfDiam G.diam + excessRad G.diam (radNat G))
    (U : Set V) {ξ w : V} (Q_pξ : G.Walk p ξ) (Q_ξw : G.Walk ξ w)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hw_dist : G.dist p w = radNat G)
    (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam)
    (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ →
      ∀ R_we : G.Walk w e, R_we.IsPath →
      (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
      2 * rebuiltBranchLen G.diam - (δ / 2 + 2) ≤ R_we.length)
    (hδ : δ ≤ coreSaving hG hbridge heven hp
      (rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
        hQ_ξw_len hwU hξw_dist hU_paths hfar)) :
    (coreGlobalOrientation hG hbridge heven
      (rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
        hQ_ξw_len hwU hξw_dist hU_paths hfar)).diam ≤
      quadBound G.diam + G.diam + 18 := by
  let S' := rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
    hQ_ξw_len hwU hξw_dist hU_paths hfar
  let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
    Q_ξw hQ_ξw_len
  let oG := coreGlobalOrientation hG hbridge heven S'
  let r := halfDiam G.diam
  let t := excessRad G.diam (radNat G)
  let P := rebuiltPrefixLen G.diam (radNat G)
  let K := δ / 2 + 2
  let δ' := coreSaving hG hbridge heven hp S'
  have hP_eq : P = t + 2 := rebuiltPrefixLen_def G.diam (radNat G)
  have htr : t ≤ r := excessRad_le_halfDiam hG
  have h2r : δ + 9 ≤ 2 * r := by dsimp only [r, t] at *; omega
  have hS'_q : S'.q = w := rfl
  have hS'_Q : S'.Q = Q_pξ.append Q_ξw := rfl
  have hS'_H : S'.H = T.coreGraph := rfl
  have hS'_oH : HEq S'.oH T.coreOrient := HEq.rfl
  have hdist_congr : ∀ u v : V(S'.H),
      S'.oH.dist u v = T.coreOrient.dist ⟨u.1, hS'_H ▸ u.2⟩ ⟨v.1, hS'_H ▸ v.2⟩ :=
    fun u v ↦ graphOrient_dist_congr hS'_H hS'_oH u v
  rcases diamParity_eq_zero_or_one G.diam with heven0 | hodd
  · have ht1 : 1 ≤ t := heven heven0
    have hd_eq : G.diam = 2 * r := by
      have := eq_two_mul_halfDiam_add_diamParity G.diam; dsimp only [r]; omega
    have hL : quadBound G.diam = quadBound (2 * r) := by rw [hd_eq]
    let T_even := 2 * P + K
    let M : ℤ := max (2 * (r : ℤ) + T_even + 2 - paramGamma t - δ)
      (2 * (r : ℤ) + 2 + T_even + K - 2 * (δ : ℤ))
    have htbl := even_rebuilt_table_le (r := r) (t := t) (T := T_even) (δ := δ) (δ' := δ') h2r hδ
    have hbnd := even_rebuilt_bound_le (r := r) (t := t) (δ := δ) hδ_lo
    dsimp only at htbl hbnd
    have hdist := even_core_diam_le hG hbridge heven heven0 ht1 hd3 hp S' T_even K M
      (fun u v ↦ by
        have hle := rebuiltCore_dist_le hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
          Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar ⟨u.1, hS'_H ▸ u.2⟩ ⟨v.1, hS'_H ▸ v.2⟩
        dsimp only at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_even, P, K, T, r] at hle ⊢
        omega)
      (fun {u} huX hbu v ↦ by
        rw [hS'_q] at huX hbu
        have hle := rebuiltCore_dist_of_source_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
          (u := ⟨u.1, hS'_H ▸ u.2⟩) huX hbu ⟨v.1, hS'_H ▸ v.2⟩
        dsimp only at hle
        rw [heven0] at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_even, P, K, T] at hle ⊢
        omega)
      (fun u {v} hvY hdp ↦ by
        rw [hS'_q] at hvY
        have hle := rebuiltCore_dist_of_target_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
          ⟨u.1, hS'_H ▸ u.2⟩ (v := ⟨v.1, hS'_H ▸ v.2⟩) hvY hdp
        dsimp only at hle
        rw [heven0] at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_even, P, K, T] at hle ⊢
        omega)
      ⟨htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2.1, htbl.2.2.2.2.1,
       htbl.2.2.2.2.2.2.1, htbl.2.2.2.2.2.2.2.1, htbl.2.2.2.2.2.2.2.2⟩
      (fun {u v} huX hbu hvY hdp {lSrc lTgt} _ _ hzeroX hzeroY ↦ by
        rw [hS'_q] at huX hbu hvY
        have hH_tgt := rebuiltCore_dist_of_target_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
          ⟨u.1, hS'_H ▸ u.2⟩ (v := ⟨v.1, hS'_H ▸ v.2⟩) hvY hdp
        dsimp only at hH_tgt
        rw [heven0] at hH_tgt
        have hH_le : (S'.oH.dist u v : ℤ) ≤
            potential G p S'.q v.1 - potential G p S'.q u.1 + ((T_even : ℤ) + 1) := by
          rw [hdist_congr u v, hS'_q]
          dsimp only [T_even, P, K, T] at hH_tgt ⊢
          omega
        have h00 := even_cost_zeroX_zeroY (r := r) (t := t) (T := T_even) (b₀ := δ')
          hzeroX hzeroY hH_le
        have h6 := htbl.2.2.2.2.2.1
        rw [← hL] at h00
        exact h00.trans (add_le_add le_rfl h6))
    have hM_le : M ≤ (G.diam : ℤ) + 18 := by
      have hb1 : 2 * (r : ℤ) + T_even + 2 - paramGamma t - δ ≤ 2 * r + 17 := by
        dsimp only [T_even, P, K] at *; rw [hP_eq]; exact hbnd.1
      have hb2 : 2 * (r : ℤ) + 2 + T_even + K - 2 * (δ : ℤ) ≤ 2 * r + 18 := by
        dsimp only [T_even, P, K] at *; rw [hP_eq]; exact hbnd.2
      dsimp only [M]
      omega
    refine coreGlobalOrientation_diam_le_of_int_le hG hbridge heven S' fun x y ↦ ?_
    exact (hdist x y).trans (by omega)
  · have hd_eq : G.diam = 2 * r + 1 := by
      have := eq_two_mul_halfDiam_add_diamParity G.diam; dsimp only [r]; omega
    have hL : quadBound G.diam = quadBound (2 * r + 1) := by rw [hd_eq]
    have hc_eq : critIdx G.diam (radNat G) = t := by
      rw [critIdx_def, hodd]; dsimp only [t]; omega
    let T_odd := 2 * P + 2 * K
    have hpair := odd_core_pair_bound hG hbridge heven hodd hp S' T_odd
      (fun u v ↦ by
        have hle := rebuiltCore_dist_le hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
          Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar ⟨u.1, hS'_H ▸ u.2⟩ ⟨v.1, hS'_H ▸ v.2⟩
        dsimp only at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_odd, P, K, T] at hle ⊢
        omega)
      (fun {u} huX hbu v ↦ by
        rw [hS'_q] at huX hbu
        have hle := rebuiltCore_dist_of_source_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
          (u := ⟨u.1, hS'_H ▸ u.2⟩) huX hbu ⟨v.1, hS'_H ▸ v.2⟩
        dsimp only at hle
        rw [hodd] at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_odd, P, K, T] at hle ⊢
        omega)
      (fun u {v} hvY hdp ↦ by
        rw [hS'_q] at hvY
        have hdp' : G.dist p v.1 = critIdx G.diam (radNat G) + 1 := by
          rw [hc_eq]; exact hdp
        have hle := rebuiltCore_dist_of_target_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
          ⟨u.1, hS'_H ▸ u.2⟩ (v := ⟨v.1, hS'_H ▸ v.2⟩) hvY hdp'
        dsimp only at hle
        rw [hodd] at hle
        rw [hdist_congr u v, hS'_q]
        dsimp only [T_odd, P, K, T] at hle ⊢
        omega)
      (fun {u v} huX hbu hvY hdp hne ↦ by
        rw [hS'_q] at huX hbu hvY
        rw [hS'_Q] at hne
        have hdp' : G.dist p v.1 = critIdx G.diam (radNat G) + 1 := by
          rw [hc_eq]; exact hdp
        have hle := rebuiltCore_dist_of_odd_both_shallow hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar hodd
          (u := ⟨u.1, hS'_H ▸ u.2⟩) huX hbu (v := ⟨v.1, hS'_H ▸ v.2⟩) hvY hdp' hne
        rw [hdist_congr u v]
        dsimp only [T_odd, P, K, T] at hle ⊢
        omega)
    refine coreGlobalOrientation_diam_le_of_int_le hG hbridge heven S' fun x y ↦ ?_
    rcases hpair x y with hnc | ⟨u, v, lSrc, lTgt, hu_eq, hv_eq, hjn, hsrcA, htgtA⟩
    · have hex := odd_rebuilt_noncrit_excess_le (r := r) (t := t) (δ := δ) h2r
      have hT_eq : (T_odd : ℤ) = 2 * ((t : ℤ) + 2) + 2 * ((δ / 2 : ℤ) + 2) := by
        dsimp only [T_odd, K]; rw [hP_eq]; push_cast; ring
      exact hnc.trans (by dsimp only [r, t] at hex ⊢; omega)
    · rw [hS'_Q] at hu_eq hv_eq
      have hu_mem : (Q_pξ.append Q_ξw).getVert t ∈ V(T.coreGraph) := hS'_H ▸ hu_eq ▸ u.2
      have hv_mem : (Q_pξ.append Q_ξw).getVert (t + 1) ∈ V(T.coreGraph) := hS'_H ▸ hv_eq ▸ v.2
      have hcrit := rebuiltCore_dist_of_odd_critPair hG hbridge heven hp hξ_dist hw_dist
        Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar hodd hu_mem hv_mem
      dsimp only at hcrit
      have hu' : (⟨u.1, hS'_H ▸ u.2⟩ : V(T.coreGraph)) =
          ⟨(Q_pξ.append Q_ξw).getVert t, hu_mem⟩ := Subtype.ext hu_eq
      have hv' : (⟨v.1, hS'_H ▸ v.2⟩ : V(T.coreGraph)) =
          ⟨(Q_pξ.append Q_ξw).getVert (t + 1), hv_mem⟩ := Subtype.ext hv_eq
      have hH_le : S'.oH.dist u v ≤ (2 * r + 1) + (2 * (t + 2) + (δ / 2 + 2)) - 1 := by
        rw [hdist_congr u v, hu', hv']
        dsimp only [T, r, t] at hcrit ⊢
        omega
      have hcp := odd_rebuilt_critPair_le (r := r) (t := t) (δ := δ) (δ' := δ')
        hδ_lo hδ hsrcA htgtA hH_le
      have hj_le : (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
          (lSrc : ℤ) + S'.oH.dist u v + lTgt := by
        dsimp only [oG] at *; exact_mod_cast hjn
      rw [← hL] at hcp
      dsimp only [oG, r, t, δ'] at *
      omega

end RebuiltEstimateSection

section MainTheoremSection

private lemma orientedDiam_le_of_coreGlobalOrientation {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (S : CoreState G p) {D : ℕ}
    (hdiam : (coreGlobalOrientation hG hbridge heven S).diam ≤ D) :
    G.orientedDiam ≤ D := by
  have h2 : G.IsEdgeConnected 2 :=
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mpr hbridge
  exact (h2.orientedDiam_le_graphOrientation_diam
    (coreGlobalOrientation hG hbridge heven S)
    (coreGlobalOrientation_isStronglyConnected hG hbridge heven S)).trans hdiam

private lemma orientedDiam_le_two_mul_radNat_mul_succ {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) :
    G.orientedDiam ≤ 2 * radNat G * (radNat G + 1) := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨p, hp⟩ := SimpleGraph.center_nonempty (G := G)
  let J := Graph.ofSimpleGraph G
  have : Finite V(J) := Set.finite_coe_iff.mpr Set.finite_univ
  have : Finite E(J) := Set.toFinite E(J)
  have hJconn : J.Connected :=
    Graph.connected_iff_forall_reachable.mpr
      ⟨⟨hne.some, Set.mem_univ _⟩, fun x y _ _ ↦
        (SimpleGraph.reachable_ofSimpleGraph_iff G x y).mpr (hG x y)⟩
  have hJbr : ∀ e, ¬ J.IsBridge e := fun e he ↦
    hbridge e ((Graph.isBridge_ofSimpleGraph_iff).mp he).2
  have hR : ∀ x ∈ V(J), J.dist p x ≤ radNat G := fun x _ ↦ by
    rw [Graph.dist_ofSimpleGraph]
    exact dist_le_radNat_of_mem_center hG hp x
  obtain ⟨o, hsc, ho_dist⟩ := thm_radius J hJconn hJbr (Set.mem_univ p) (radNat G) hR
  have hdiam : o.diam ≤ 2 * radNat G * (radNat G + 1) := by
    rw [Graph.Orientation.diam_le_iff_of_isStronglyConnected hsc]
    intro x y
    have h1 := (ho_dist x).2
    have h2 := (ho_dist y).1
    have htri := o.dist_triangle_of_isStronglyConnected hsc x ⟨p, Set.mem_univ p⟩ y
    calc o.dist x y
        ≤ o.dist x ⟨p, Set.mem_univ p⟩ + o.dist ⟨p, Set.mem_univ p⟩ y := htri
      _ ≤ radNat G * (radNat G + 1) + radNat G * (radNat G + 1) := add_le_add h1 h2
      _ = 2 * radNat G * (radNat G + 1) := by ring
  have h2 : G.IsEdgeConnected 2 :=
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mpr hbridge
  exact (h2.orientedDiam_le_graphOrientation_diam o hsc).trans hdiam

private def ReachableCoreState {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (S₀ S : CoreState G p) : Prop :=
  ∀ P : CoreState G p → Prop,
    P S₀ →
    (∀ {S' : CoreState G p}, P S' →
      ∀ (_hδ_hi : coreSaving hG hbridge heven hp S' + 9 ≤
          halfDiam G.diam + excessRad G.diam (radNat G))
        (U : Set V) {ξ w : V} (Q_pξ : G.Walk p ξ) (Q_ξw : G.Walk ξ w)
        (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
        (hw_dist : G.dist p w = radNat G)
        (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
        (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam)
        (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
        (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
          rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
            R_ξv.length ≤ rebuiltBranchLen G.diam)
        (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ →
          ∀ R_we : G.Walk w e, R_we.IsPath →
          (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
          2 * rebuiltBranchLen G.diam - (coreSaving hG hbridge heven hp S' / 2 + 2) ≤ R_we.length),
      P (rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
        hQ_ξw_len hwU hξw_dist hU_paths hfar)) →
    P S

private lemma reachableCoreState_base {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (S₀ : CoreState G p) :
    ReachableCoreState hG hbridge heven hp S₀ S₀ :=
  fun _ hbase _ ↦ hbase

private lemma reachableCoreState_rebuild {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) {S₀ S : CoreState G p}
    (hS : ReachableCoreState hG hbridge heven hp S₀ S)
    (hδ_hi : coreSaving hG hbridge heven hp S + 9 ≤
      halfDiam G.diam + excessRad G.diam (radNat G))
    (U : Set V) {ξ w : V} (Q_pξ : G.Walk p ξ) (Q_ξw : G.Walk ξ w)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hw_dist : G.dist p w = radNat G)
    (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam)
    (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ →
      ∀ R_we : G.Walk w e, R_we.IsPath →
      (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
      2 * rebuiltBranchLen G.diam - (coreSaving hG hbridge heven hp S / 2 + 2) ≤ R_we.length) :
    ReachableCoreState hG hbridge heven hp S₀
      (rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
        hQ_ξw_len hwU hξw_dist hU_paths hfar) :=
  fun P hbase hstep ↦
    hstep (hS P hbase hstep) hδ_hi U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len hQ_ξw_len
      hwU hξw_dist hU_paths hfar

private lemma thm_main_from_initial_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (hd3 : 3 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G)
    (Q : G.Walk p q) (hQ : Q.length = radNat G)
    (hm_noncrit : ∃ x y : V,
      (initialAlignedTrees G hG hbridge (by omega) heven hpq Q hQ).IsNoncritCross x y ∧
      G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam) :
    G.orientedDiam ≤ quadBound G.diam + G.diam + 18 := by
  let S₀ := initialCoreState hG hbridge (by omega) heven hp hpq Q hQ
  let δ₀ := coreSaving hG hbridge heven hp S₀
  by_cases hδ₀ : halfDiam G.diam + excessRad G.diam (radNat G) ≤ δ₀ + 8
  · have hinit := (lem_initial_estimate hG hbridge hd3 heven hp hpq Q hQ hm_noncrit).2.2
      (by dsimp only [δ₀, S₀] at hδ₀ ⊢; omega)
    exact orientedDiam_le_of_coreGlobalOrientation hG hbridge heven S₀ hinit
  · push Not at hδ₀
    have hδ₀_hi : δ₀ + 9 ≤ halfDiam G.diam + excessRad G.diam (radNat G) := by omega
    let savings : Set ℕ :=
      {d : ℕ | ∃ S, ReachableCoreState hG hbridge heven hp S₀ S ∧
        d = coreSaving hG hbridge heven hp S}
    have hsav_ne : savings.Nonempty :=
      ⟨δ₀, S₀, reachableCoreState_base hG hbridge heven hp S₀, rfl⟩
    obtain ⟨S, hS, hS_sav⟩ := Nat.sInf_mem hsav_ne
    let δ := sInf savings
    have hδ_le_δ₀ : δ ≤ δ₀ :=
      Nat.sInf_le ⟨S₀, reachableCoreState_base hG hbridge heven hp S₀, rfl⟩
    have hδ_hi : coreSaving hG hbridge heven hp S + 9 ≤
        halfDiam G.diam + excessRad G.diam (radNat G) := by
      rw [← hS_sav]; omega
    have hδ_lo : paramBeta (excessRad G.diam (radNat G)) ≤ coreSaving hG hbridge heven hp S :=
      coreSaving_ge_paramBeta hG hbridge heven hp S
    obtain ⟨U, ξ, w, Q_pξ, Q_ξw, -, -, -, -, hξ_dist, hw_dist, _, hQ_pξ_len, hQ_ξw_len,
        hQ_ξw_sup, hU_paths, hfar⟩ :=
      lem_farthest_extraction hG hbridge hd3 heven hp S hδ_hi
    have hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam := by
      have h1 : G.dist ξ w ≤ rebuiltBranchLen G.diam :=
        (SimpleGraph.dist_le Q_ξw).trans_eq hQ_ξw_len
      have h2 : G.dist p w ≤ G.dist p ξ + G.dist ξ w := hG.dist_triangle
      have hsum := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
      omega
    have hwU : w ∈ U := by
      simpa using (hQ_ξw_sup w Q_ξw.end_mem_support).resolve_left
        (by
          rintro rfl
          have hsum := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
          have htr := excessRad_le_halfDiam hG
          obtain ⟨_, _, _, _, _, hℓ3, _⟩ :=
            deficit_range_params (ε := diamParity G.diam) htr hδ_hi
          rw [rebuiltBranchLen_def] at hsum
          omega)
    let S' := rebuiltCoreState hG hbridge heven hp U Q_pξ Q_ξw hξ_dist hw_dist hQ_pξ_len
      hQ_ξw_len hwU hξw_dist hU_paths hfar
    have hS' : ReachableCoreState hG hbridge heven hp S₀ S' :=
      reachableCoreState_rebuild hG hbridge heven hp hS hδ_hi U Q_pξ Q_ξw hξ_dist hw_dist
        hQ_pξ_len hQ_ξw_len hwU hξw_dist hU_paths hfar
    have hδ_le_S' : coreSaving hG hbridge heven hp S ≤ coreSaving hG hbridge heven hp S' := by
      rw [← hS_sav]
      exact Nat.sInf_le ⟨S', hS', rfl⟩
    have hreb := lem_rebuilt_estimate hG hbridge hd3 heven hp hδ_lo hδ_hi U Q_pξ Q_ξw
      hξ_dist hw_dist hQ_pξ_len hQ_ξw_len hwU hξw_dist hU_paths hfar hδ_le_S'
    exact orientedDiam_le_of_coreGlobalOrientation hG hbridge heven S' hreb

/-- Theorem 1.1 (`\label{thm:main}`, `new.tex` lines 51–56): every finite connected bridgeless
simple graph `G` satisfies `G.orientedDiam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18`. -/
theorem thm_main {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) :
    G.orientedDiam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18 := by
  rw [← quadBound_eq_ceil G.diam]
  by_cases hd3 : 3 ≤ G.diam
  · by_cases hmin_even : diamParity G.diam = 0 ∧ excessRad G.diam (radNat G) = 0
    · have hrad_bd := orientedDiam_le_two_mul_radNat_mul_succ hG hbridge
      have hrad_eq : radNat G = halfDiam G.diam := by
        have := radNat_eq hG; omega
      have hd_eq : G.diam = 2 * halfDiam G.diam := by
        have := eq_two_mul_halfDiam_add_diamParity G.diam; omega
      have hq_eq : quadBound G.diam = 2 * halfDiam G.diam * halfDiam G.diam := by
        rw [quadBound_eq, hmin_even.1, add_zero, add_zero]
      nlinarith
    · have heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G) := fun h0 ↦ by
        by_contra hlt
        exact hmin_even ⟨h0, by omega⟩
      by_cases hodd_zero : diamParity G.diam = 1 ∧ excessRad G.diam (radNat G) = 0
      · rcases axis_choice_of_odd hG hbridge (by omega) hodd_zero.1 hodd_zero.2 with
          ⟨u, v, hadj, hcov⟩ | ⟨p, q, hp, hpq, Q, hQ, hex, -⟩
        · have hec := lem_edge_cover hG hbridge hadj hcov
          have hd_eq : G.diam = 2 * halfDiam G.diam + 1 := by
            have := eq_two_mul_halfDiam_add_diamParity G.diam; omega
          have hq_eq : quadBound G.diam =
              2 * halfDiam G.diam * (halfDiam G.diam + 1) + 1 := by
            rw [quadBound_eq, hodd_zero.1]
          nlinarith
        · exact thm_main_from_initial_core hG hbridge hd3 heven hp hpq Q hQ hex
      · have ht1 : 1 ≤ excessRad G.diam (radNat G) := by
          rcases diamParity_eq_zero_or_one G.diam with h0 | h1
          · exact heven h0
          · by_contra hlt
            exact hodd_zero ⟨h1, by omega⟩
        obtain ⟨p, q, hp, hpq, Q, hQ, hex, -⟩ :=
          axis_choice_of_one_le_excessRad hG hbridge (by omega) ht1
        exact thm_main_from_initial_core hG hbridge hd3 heven hp hpq Q hQ hex
  · have hrad_bd := orientedDiam_le_two_mul_radNat_mul_succ hG hbridge
    have hrad_le : radNat G ≤ G.diam := radNat_le_diam hG
    have hrad2 : radNat G ≤ 2 := by omega
    have h12 : 2 * radNat G * (radNat G + 1) ≤ 12 := by nlinarith
    omega

/-- Orientation-existence formulation of Theorem 1.1: every finite connected
bridgeless simple graph `G` admits a strongly connected orientation `D` with
`D.diam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18`. -/
theorem thm_main_orientation {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.diam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18 := by
  have h2 : G.IsEdgeConnected 2 :=
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mpr hbridge
  obtain ⟨D, hD_or, hD_sc, hD_diam⟩ := h2.exists_isOrientationOf_diam_eq_orientedDiam
  exact ⟨D, hD_or, hD_sc, hD_diam.1 ▸ thm_main hG hbridge⟩

/-- Unconditional non-degenerate witness verifying that the joint hypotheses of `thm_main` hold on
the complete graph `K₃` (`SimpleGraph (Fin 3)`), which is finite, connected, bridgeless, and
non-trivial. -/
theorem thm_main_nonvacuous :
    ∃ G : SimpleGraph (Fin 3),
      G.Connected ∧ (∀ e, ¬ G.IsBridge e) ∧
      G.orientedDiam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18 := by
  have hbr : ∀ e : Sym2 (Fin 3), ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff] at he
      obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> decide
      have h1 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj u w :=
        ⟨by simp [hwu.symm], fun h ↦ by simp [hwu, hwv] at h⟩
      have h2 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj w v :=
        ⟨by simp [hwv], fun h ↦ by simp [hwu, hwv] at h⟩
      exact he (h1.reachable.trans h2.reachable)
  exact ⟨⊤, SimpleGraph.connected_top, hbr, thm_main SimpleGraph.connected_top hbr⟩

end MainTheoremSection

end Papers.arxiv_2610_09648

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.LongestPath
public import Papers.arxiv_2606_11992.PosaRotation
public import Papers.arxiv_2606_11992.TwoFactors

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Booster Counting in Good Bipartite Expanders

This module formalizes Lemma 3.18 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

There exists a universal constant `c > 0` such that for every `ε > 0` (generalizing `ε ∈ (0, 1)`)
and `ξ > 0`, there exists `N₀ : ℕ` such that for every `n ≥ N₀`, balanced bipartite graph `G` on
`(A, B)` of part size `n` with minimum degree `δ(G) ≥ (1/2 + ε) n`, and good `(n/10, 2)`-expander
`R ≤ G`, there exists a finset `ℬ_R` of unordered booster pairs for `R` in `G` satisfying
`|ℬ_R| ≥ c ε n^3` and every edge `e ∈ E(G)` lies in at most `2n` pairs of `ℬ_R`.

## Main declarations

* `Papers.«arxiv-2606.11992».many_boosters`: Lemma 3.18.

## Source correspondence

* `arxiv__1_.tex` (Section 3.4, Lemma 3.18, lines 720–762).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset Real SimpleGraph

/-! ### 1. Optimal Almost-Two-Factor Paths and Booster Pair Criteria -/

section BoosterSurgery

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In an almost 2-factor `H ≤ R₀`, any strongly maximal path `Q₀` of length `≥ 1` has
endpoint degree `< 2` and spans its connected component in `H`. -/
private lemma almostTwoFactor_stronglyMaximal_path_props {H R₀ : SimpleGraph V}
    (hHR₀ : H ≤ R₀) (hH_almost : IsAlmostTwoFactor H) {a b : V} (Q₀ : H.Walk a b)
    (hQ₀ : Q₀.IsPath) (hQ₀_pos : 1 ≤ Q₀.length)
    (hQ₀_max : IsStronglyMaximalPath R₀ (Q₀.map (SimpleGraph.Hom.ofLE hHR₀))) :
    deg H b < 2 ∧
      ∀ y : V, y ∈ Q₀.support ↔ H.connectedComponentMk y = H.connectedComponentMk b := by
  classical
  have hQ₀_ne : ¬ Q₀.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hdeg_end : ∀ {u v : V} (W : H.Walk u v), W.IsPath → 1 ≤ W.length →
      IsStronglyMaximalPath R₀ (W.map (SimpleGraph.Hom.ofLE hHR₀)) → deg H v < 2 := by
    intro u v W hW hWpos hWmax
    have hWne : ¬ W.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    by_contra hnot
    have hv_deg : H.degree v = 2 := by
      have := hH_almost.1 v; change H.degree v ≤ 2 at this; change ¬ H.degree v < 2 at hnot; omega
    let w := W.penultimate
    have hadj_wv : H.Adj w v := W.adj_penultimate hWne
    have hcard_sdiff := Finset.le_card_sdiff ({w} : Finset V) (H.neighborFinset v)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv_deg, Finset.card_singleton] at hcard_sdiff
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(H.neighborFinset v \ {w}))
    obtain ⟨hzN, hzne⟩ := Finset.mem_sdiff.mp hz
    have hadj_vz : H.Adj v z := (SimpleGraph.mem_neighborFinset H v z).mp hzN
    have hzw : z ≠ w := Finset.notMem_singleton.mp hzne
    by_cases hz_supp : z ∈ W.support
    · by_cases hzu : z = u
      · subst hzu
        have hWlen2 : 2 ≤ W.length := by
          by_contra hlt; have h1 : W.length = 1 := by omega
          have hw_eq : w = z := by change W.getVert (W.length - 1) = z; rw [h1]; simp
          exact hzw hw_eq.symm
        let WR := W.mapLe hHR₀
        have hWR_path : WR.IsPath := hW.mapLe hHR₀
        have hvz_not : s(v, z) ∉ WR.edges := by
          intro hmem; obtain ⟨k, hk, hpair⟩ := WR.mk_mem_edges_iff_exists.mp hmem
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
          · have := hWR_path.getVert_injOn (show k ≤ WR.length by omega)
              (le_rfl : WR.length ≤ WR.length) (hk0.trans WR.getVert_length.symm)
            omega
          · have hk_eq := hWR_path.getVert_injOn (show k ≤ WR.length by omega) (Nat.zero_le _)
              (hk0.trans WR.getVert_zero.symm)
            have hk1_eq := hWR_path.getVert_injOn (show k + 1 ≤ WR.length by omega)
              (le_rfl : WR.length ≤ WR.length) (hk1.trans WR.getVert_length.symm)
            have hWRlen : WR.length = W.length := W.length_mapLe hHR₀
            omega
        let C : R₀.Walk v v := Walk.cons (hHR₀ hadj_vz) WR
        have hC_cyc : C.IsCycle := (Walk.cons_isCycle_iff WR (hHR₀ hadj_vz)).mpr ⟨hWR_path, hvz_not⟩
        have hC_supp : C.support.toFinset =
            (W.map (SimpleGraph.Hom.ofLE hHR₀)).support.toFinset := by
          ext y; simp [C, WR]
        exact hWmax.2.1 v C hC_cyc hC_supp
      · have hzv : z ≠ v := H.ne_of_adj hadj_vz.symm
        let W₁ := W.takeUntil z hz_supp; let W₂ := W.dropUntil z hz_supp
        have hspec : W₁.append W₂ = W := W.take_spec hz_supp
        have hW₁_ne : ¬ W₁.Nil := fun hnil ↦ hzu hnil.eq.symm
        have hW₂_ne : ¬ W₂.Nil := fun hnil ↦ hzv hnil.eq
        have hW_nd : (W₁.support ++ W₂.support.tail).Nodup := by
          rw [← Walk.support_append, hspec]; exact hW.support_nodup
        have h1 : W₁.penultimate ∈ W₁.support :=
          List.dropLast_subset _ (W₁.penultimate_mem_dropLast_support hW₁_ne)
        have h2 : W₂.snd ∈ W₂.support.tail := W₂.snd_mem_tail_support hW₂_ne
        have ha₁_ne_a₂ : W₁.penultimate ≠ W₂.snd := (List.nodup_append.mp hW_nd).2.2 _ h1 _ h2
        have ha₁_ne_v : W₁.penultimate ≠ v := fun heq ↦
          (List.nodup_append.mp hW_nd).2.2 _ h1 _ (W₂.end_mem_tail_support hW₂_ne) heq
        have ha₂_ne_v : W₂.snd ≠ v := by
          intro hsnd_v
          have hW₂_len : W₂.length = 1 :=
            ((hW.dropUntil hz_supp).getVert_injOn (Walk.not_nil_iff_lt_length.mp hW₂_ne)
              (le_rfl : W₂.length ≤ W₂.length) (hsnd_v.trans W₂.getVert_length.symm)).symm
          have hWlen_eq : W.length = W₁.length + 1 := by
            have := congrArg Walk.length hspec
            rw [Walk.length_append, hW₂_len] at this; exact this.symm
          have hpen_eq : W.penultimate = z := by
            change W.getVert (W.length - 1) = z
            rw [hWlen_eq, Nat.add_sub_cancel, ← hspec, Walk.getVert_append,
              ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
          exact hzw hpen_eq.symm
        have hsub3 : ({W₁.penultimate, W₂.snd, v} : Finset V) ⊆ H.neighborFinset z := by
          intro y hy; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact (W₁.adj_penultimate hW₁_ne).symm
          · exact W₂.adj_snd hW₂_ne
          · exact hadj_vz.symm
        have hcard3 : #({W₁.penultimate, W₂.snd, v} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair ha₂_ne_v]; simp [ha₁_ne_a₂, ha₁_ne_v]
        have hdeg3 : 3 ≤ H.degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hcard3 ▸ Finset.card_le_card hsub3
        have := hH_almost.1 z; change H.degree z ≤ 2 at this; omega
    · exact hWmax.2.2 u v (W.map (SimpleGraph.Hom.ofLE hHR₀)) (.refl _ hWmax.1) z
        (by simpa using hz_supp) (hHR₀ hadj_vz)
  have hb_deg : deg H b < 2 := hdeg_end Q₀ hQ₀ hQ₀_pos hQ₀_max
  have hrev_max : IsStronglyMaximalPath R₀ (Q₀.reverse.map (SimpleGraph.Hom.ofLE hHR₀)) := by
    rw [← Walk.reverse_map]
    exact hQ₀_max.reverse
  have ha_deg : deg H a < 2 :=
    hdeg_end Q₀.reverse hQ₀.reverse (by simpa using hQ₀_pos) hrev_max
  have hclosed : ∀ x ∈ Q₀.support, ∀ y : V, H.Adj x y → y ∈ Q₀.support := by
    intro x hx y hadj_xy
    by_cases hxb : x = b
    · subst hxb
      have hsub1 : ({Q₀.penultimate} : Finset V) ⊆ H.neighborFinset x := by
        intro z hz; rw [Finset.mem_singleton.mp hz, SimpleGraph.mem_neighborFinset]
        exact (Q₀.adj_penultimate hQ₀_ne).symm
      have hdeg1 : H.degree x = 1 := by
        have hge1 : 1 ≤ H.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_singleton Q₀.penultimate ▸ Finset.card_le_card hsub1
        change H.degree x < 2 at hb_deg; omega
      have heq1 : H.neighborFinset x = {Q₀.penultimate} :=
        (Finset.eq_of_subset_of_card_le hsub1 (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1, Finset.card_singleton])).symm
      have hy_eq : y = Q₀.penultimate := Finset.mem_singleton.mp
        (heq1 ▸ (SimpleGraph.mem_neighborFinset H x y).mpr hadj_xy)
      rw [hy_eq]
      exact List.dropLast_subset _ (Q₀.penultimate_mem_dropLast_support hQ₀_ne)
    · by_cases hxa : x = a
      · subst hxa
        have hsub1 : ({Q₀.snd} : Finset V) ⊆ H.neighborFinset x := by
          intro z hz; rw [Finset.mem_singleton.mp hz, SimpleGraph.mem_neighborFinset]
          exact Q₀.adj_snd hQ₀_ne
        have hdeg1 : H.degree x = 1 := by
          have hge1 : 1 ≤ H.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_singleton Q₀.snd ▸ Finset.card_le_card hsub1
          change H.degree x < 2 at ha_deg; omega
        have heq1 : H.neighborFinset x = {Q₀.snd} :=
          (Finset.eq_of_subset_of_card_le hsub1 (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1, Finset.card_singleton])).symm
        have hy_eq : y = Q₀.snd := Finset.mem_singleton.mp
          (heq1 ▸ (SimpleGraph.mem_neighborFinset H x y).mpr hadj_xy)
        rw [hy_eq]
        exact Q₀.getVert_mem_support 1
      · let Q₁ := Q₀.takeUntil x hx; let Q₂ := Q₀.dropUntil x hx
        have hspec : Q₁.append Q₂ = Q₀ := Q₀.take_spec hx
        have hQ₁_ne : ¬ Q₁.Nil := fun hnil ↦ hxa hnil.eq.symm
        have hQ₂_ne : ¬ Q₂.Nil := fun hnil ↦ hxb hnil.eq
        have hQ_nd : (Q₁.support ++ Q₂.support.tail).Nodup := by
          rw [← Walk.support_append, hspec]; exact hQ₀.support_nodup
        have h1 : Q₁.penultimate ∈ Q₁.support :=
          List.dropLast_subset _ (Q₁.penultimate_mem_dropLast_support hQ₁_ne)
        have h2 : Q₂.snd ∈ Q₂.support.tail := Q₂.snd_mem_tail_support hQ₂_ne
        have hsub2 : ({Q₁.penultimate, Q₂.snd} : Finset V) ⊆ H.neighborFinset x := by
          intro z hz; rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (Q₁.adj_penultimate hQ₁_ne).symm
          · rw [Finset.mem_singleton.mp hz']; exact Q₂.adj_snd hQ₂_ne
        have hcard2 : #({Q₁.penultimate, Q₂.snd} : Finset V) = 2 :=
          Finset.card_pair ((List.nodup_append.mp hQ_nd).2.2 _ h1 _ h2)
        have hdeg2 : H.degree x = 2 := by
          have hge2 : 2 ≤ H.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact hcard2 ▸ Finset.card_le_card hsub2
          have hle2 := hH_almost.1 x; change H.degree x ≤ 2 at hle2; omega
        have heq2 : H.neighborFinset x = {Q₁.penultimate, Q₂.snd} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hcard2])).symm
        have hy_mem : y ∈ ({Q₁.penultimate, Q₂.snd} : Finset V) :=
          heq2 ▸ (SimpleGraph.mem_neighborFinset H x y).mpr hadj_xy
        rw [← hspec, Walk.support_append]
        rcases Finset.mem_insert.mp hy_mem with rfl | hy'
        · exact List.mem_append_left _ h1
        · rw [Finset.mem_singleton.mp hy']; exact List.mem_append_right _ h2
  refine ⟨hb_deg, fun y ↦ ⟨fun hy ↦ ConnectedComponent.eq.mpr (Q₀.dropUntil y hy).reachable,
    fun hyC ↦ ?_⟩⟩
  obtain ⟨W⟩ := ConnectedComponent.eq.mp hyC.symm
  have hreach_in : ∀ {x y' : V} (W : H.Walk x y'), x ∈ Q₀.support → y' ∈ Q₀.support := by
    intro x y' W; induction W with
    | nil => exact id
    | cons hadj _ ih => intro hx; exact ih (hclosed _ hx _ hadj)
  exact hreach_in W (Walk.end_mem_support Q₀)

/-- Extracts an optimal almost 2-factor `H ≤ R` and its balanced strongly maximal path `P` of
length `L(R)`. -/
private lemma exists_max_almostTwoFactor_path {R : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite R A B n) (hn : 2 ≤ n) (hconn : R.Connected)
    (hnotHam : ¬ R.IsHamiltonian) (hL_pos : 0 < maxAlmostTwoFactorPotential R) :
    ∃ (H : SimpleGraph V) (hHR : H ≤ R) (u v : V) (P : H.Walk u v),
      IsAlmostTwoFactor H ∧ almostTwoFactorPotential H = maxAlmostTwoFactorPotential R ∧
      P.IsPath ∧ P.length = maxAlmostTwoFactorPotential R ∧
      #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B) ∧
      IsStronglyMaximalPath R (P.map (SimpleGraph.Hom.ofLE hHR)) := by
  classical
  have hex_max : ∀ (s : Finset (SimpleGraph V)), 0 < s.sup almostTwoFactorPotential →
      ∃ H ∈ s, almostTwoFactorPotential H = s.sup almostTwoFactorPotential := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' _ ih =>
      intro hpos
      rw [Finset.sup_insert] at hpos ⊢
      rcases le_total (almostTwoFactorPotential a) (s'.sup almostTwoFactorPotential) with hle | hge
      · rw [sup_of_le_right hle] at hpos ⊢
        obtain ⟨H, hH, hHeq⟩ := ih hpos
        exact ⟨H, Finset.mem_insert_of_mem hH, hHeq⟩
      · rw [sup_of_le_left hge]
        exact ⟨a, Finset.mem_insert_self a s', rfl⟩
  have hmax_def : maxAlmostTwoFactorPotential R =
      ((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ R ∧ IsAlmostTwoFactor H).sup
        almostTwoFactorPotential := by
    refine congrArg (Finset.sup · almostTwoFactorPotential) ?_; ext H; simp
  rw [hmax_def] at hL_pos
  obtain ⟨H, hH_mem, hH_max⟩ := hex_max _ hL_pos
  rw [← hmax_def] at hL_pos hH_max
  obtain ⟨_, hHR, hH_almost⟩ := Finset.mem_filter.mp hH_mem
  obtain ⟨u, v, P, hP, hPlen, hPbal, hPR_max⟩ := longest_path_of_max_almostTwoFactor
    hbal hn hconn hHR hH_almost (fun hHam ↦ hnotHam (hHam.mono hHR)) hH_max hL_pos
  exact ⟨H, hHR, u, v, P, hH_almost, hH_max, hP, hPlen, hPbal, hPR_max⟩

/-- **Booster Criterion A (Case 1)**: Any edge `e₁ = s(s, z) ∈ E(G)` from an endpoint `s` of a
strongly maximal path `Q` on `V(P)` to a vertex `z ∉ V(P)` avoids `E(R)` and forms a booster pair
with every other edge `e₂ ∈ E(G) \ E(R)`. -/
private lemma booster_of_path_extension {G R H : SimpleGraph V}
    (hHR : H ≤ R) (hH_almost : IsAlmostTwoFactor H)
    {u v s t z : V} {P : H.Walk u v} (hP : P.IsPath)
    (hPlen : P.length = maxAlmostTwoFactorPotential R)
    (hv_deg : deg H v < 2)
    (hP_spans : ∀ y : V, y ∈ P.support ↔ H.connectedComponentMk y = H.connectedComponentMk v)
    {Q : R.Walk s t} (hQ_supp : Q.support.toFinset = P.support.toFinset)
    (hQ_max : IsStronglyMaximalPath R Q)
    (hz_not : z ∉ P.support.toFinset) (hadj_sz : G.Adj s z) :
    s(s, z) ∉ edgeFin R ∧
      ∀ e₂ ∈ edgeFin G \ edgeFin R, s(s, z) ≠ e₂ → IsBoosterPair G R s(s, z) e₂ := by
  have hnot_R : s(s, z) ∉ edgeFin R := by
    rw [mem_edgeFin_iff]
    exact hQ_max.2.2 t s Q.reverse (.rev (.refl Q hQ_max.1)) z (hQ_supp.symm ▸ hz_not)
  refine ⟨hnot_R, fun e₂ he₂ hne ↦ ?_⟩
  obtain ⟨he₂G, he₂R⟩ := Finset.mem_sdiff.mp he₂
  refine ⟨mem_edgeFin_iff.mpr hadj_sz, he₂G, hnot_R, he₂R, hne, ?_⟩
  dsimp only
  let R' := addEdges R {s(s, z), e₂}; have hRR' : R ≤ R' := le_sup_left
  by_cases hHam : R'.IsHamiltonian
  · exact Or.inl hHam
  · right
    let Q' : R'.Walk t s := Q.reverse.mapLe hRR'
    have hQ'_path : Q'.IsPath := hQ_max.1.reverse.mapLe hRR'
    have hQ'_supp : Q'.support.toFinset = P.support.toFinset := by
      simpa [Q'] using hQ_supp
    have hQ'_spans : ∀ y : V, y ∈ Q'.support ↔
        H.connectedComponentMk y = H.connectedComponentMk v := fun y ↦ by
      rw [← List.mem_toFinset, hQ'_supp, List.mem_toFinset, hP_spans]
    have hz_notQ' : z ∉ Q'.support := fun hzQ' ↦
      hz_not (hQ'_supp ▸ List.mem_toFinset.mpr hzQ')
    have hlt := length_lt_maxAlmostTwoFactorPotential_of_path_extension
      (hHR.trans hRR') hH_almost hv_deg Q' hQ'_path hQ'_spans hz_notQ'
      (Or.inr ⟨by simp, G.ne_of_adj hadj_sz⟩)
    have hcardQ : #Q.support.toFinset = #P.support.toFinset := by rw [hQ_supp]
    rw [List.toFinset_card_of_nodup hQ_max.1.support_nodup,
      List.toFinset_card_of_nodup hP.support_nodup,
      Walk.length_support, Walk.length_support] at hcardQ
    have hQ'_len : Q'.length = P.length := by simp [Q']; omega
    dsimp only [R'] at hlt; omega

omit [Fintype V] in
/-- Closing a simple path `Q : R.Walk s t` of length `≥ 2` into a cycle on `V(Q)` using cross edges
`s — Q.getVert (i + 1)` and `t — Q.getVert i` in `R' ≥ R`. -/
private lemma cycle_of_path_cross_edges {R R' : SimpleGraph V} (hRR' : R ≤ R') {s t : V}
    {Q : R.Walk s t} (hQ : Q.IsPath) (hQ_len : 2 ≤ Q.length) {i : ℕ} (hi : i < Q.length)
    (hadj_sy : R'.Adj s (Q.getVert (i + 1))) (hadj_tx : R'.Adj t (Q.getVert i)) :
    ∃ (w : V) (C : R'.Walk w w), C.IsCycle ∧ C.support.toFinset = Q.support.toFinset := by
  have hcons_cyc : ∀ {a b : V} (W : R'.Walk a b), W.IsPath → 2 ≤ W.length → R'.Adj b a →
      ∃ C : R'.Walk b b, C.IsCycle ∧ C.support.toFinset = W.support.toFinset := by
    intro a b W hW hWlen hadj_ba
    have hnot_ed : s(b, a) ∉ W.edges := by
      intro hmem; obtain ⟨k, hk, hpair⟩ := W.mk_mem_edges_iff_exists.mp hmem
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
      · have := hW.getVert_injOn (show k ≤ W.length by omega) (le_rfl : W.length ≤ W.length)
          (hk0.trans W.getVert_length.symm)
        omega
      · have hk_eq := hW.getVert_injOn (show k ≤ W.length by omega) (Nat.zero_le _)
          (hk0.trans W.getVert_zero.symm)
        have hk1_eq := hW.getVert_injOn (show k + 1 ≤ W.length by omega)
          (le_rfl : W.length ≤ W.length) (hk1.trans W.getVert_length.symm)
        omega
    refine ⟨Walk.cons hadj_ba W, (Walk.cons_isCycle_iff W hadj_ba).mpr ⟨hW, hnot_ed⟩, ?_⟩
    ext z; simp [Walk.end_mem_support W]
  by_cases hi0 : i = 0
  · subst hi0; rw [Walk.getVert_zero] at hadj_tx
    obtain ⟨C, hC_cyc, hC_supp⟩ :=
      hcons_cyc (Q.mapLe hRR') (hQ.mapLe hRR') (by simpa using hQ_len) hadj_tx
    exact ⟨t, C, hC_cyc, by simpa using hC_supp⟩
  · by_cases hi_end : i + 1 = Q.length
    · rw [hi_end, Walk.getVert_length] at hadj_sy
      obtain ⟨C, hC_cyc, hC_supp⟩ :=
        hcons_cyc (Q.mapLe hRR') (hQ.mapLe hRR') (by simpa using hQ_len) hadj_sy.symm
      exact ⟨t, C, hC_cyc, by simpa using hC_supp⟩
    · set x := Q.getVert i; set y := Q.getVert (i + 1)
      have hx : x ∈ Q.support := Q.getVert_mem_support i
      let Q₁ := Q.takeUntil x hx; let Q₂ := Q.dropUntil x hx
      have hspec : Q₁.append Q₂ = Q := Q.take_spec hx
      have hQ₁_len : Q₁.length = i := hQ.getVert_injOn (Q.length_takeUntil_le_length hx)
        (by omega : i ≤ Q.length) (Walk.getVert_length_takeUntil hx)
      have hQ₂_eq_get : ∀ k ≤ Q₂.length, Q₂.getVert k = Q.getVert (i + k) := by
        intro k hk
        have P_eq : (Q₁.append Q₂).getVert (i + k) = Q.getVert (i + k) := by rw [hspec]
        rw [Walk.getVert_append, ite_eq_right (by omega), hQ₁_len, Nat.add_sub_cancel_left] at P_eq
        exact P_eq
      have hsplit_case : ∀ {x₀ : V} (W₁ : R.Walk s x₀) (W₂ : R.Walk x₀ t),
          W₁.append W₂ = Q → W₁.length = i →
          (∀ k ≤ W₂.length, W₂.getVert k = Q.getVert (i + k)) → R'.Adj t x₀ →
          ∃ (w : V) (C : R'.Walk w w), C.IsCycle ∧ C.support.toFinset = Q.support.toFinset := by
        intro x₀ W₁ W₂ hsp hW₁len hW₂get hadj_tx₀
        cases W₂ with
        | nil =>
          have := congrArg Walk.length hsp; rw [Walk.length_append, Walk.length_nil] at this; omega
        | @cons _ y' _ hadj_xy' Q₃ =>
          have hy'_eq : y' = y :=
            (by simp : (Walk.cons hadj_xy' Q₃).getVert 1 = y').symm.trans
              (hW₂get 1 (by rw [Walk.length_cons]; omega))
          subst hy'_eq
          let P_cyc : R'.Walk s y :=
            (W₁.mapLe hRR').append (Walk.cons hadj_tx₀.symm (Q₃.reverse.mapLe hRR'))
          have hQ_supp_split : Q.support = W₁.support ++ Q₃.support := by
            rw [← hsp, Walk.support_append, Walk.support_cons]; rfl
          have hP_cyc_supp : P_cyc.support = W₁.support ++ Q₃.support.reverse := by
            simp [P_cyc, Walk.support_append, Walk.support_cons, Walk.support_reverse]
          have hnd_split := List.nodup_append.mp (hQ_supp_split ▸ hQ.support_nodup)
          have hP_cyc_path : P_cyc.IsPath := by
            rw [Walk.isPath_def P_cyc, hP_cyc_supp, List.nodup_append]
            refine ⟨hnd_split.1, List.nodup_reverse.mpr hnd_split.2.1, ?_⟩
            exact fun a ha b hb ↦ hnd_split.2.2 a ha b (List.mem_reverse.mp hb)
          have hP_cyc_len : 2 ≤ P_cyc.length := by
            have := congrArg Walk.length hsp; rw [Walk.length_append, Walk.length_cons] at this
            simp only [P_cyc, Walk.length_append, Walk.length_mapLe, Walk.length_cons,
              Walk.length_reverse]; omega
          obtain ⟨C, hC_cyc, hC_supp⟩ := hcons_cyc P_cyc hP_cyc_path hP_cyc_len hadj_sy.symm
          refine ⟨y, C, hC_cyc, hC_supp.trans ?_⟩
          ext z; simp [hP_cyc_supp, hQ_supp_split]
      exact hsplit_case Q₁ Q₂ hspec hQ₁_len hQ₂_eq_get hadj_tx

/-- **Booster Criterion B (Case 2)**: Cross edges `e₁ = s(s, Q.getVert (i + 1))` and
`e₂ = s(t, Q.getVert i)` in `E(G) \ E(R)` along a simple path `Q : R.Walk s t` spanning `V(P)`
form a booster pair `{e₁, e₂}` for `R`. -/
private lemma booster_of_path_cross_edges {G R H : SimpleGraph V}
    (hHR : H ≤ R) (hH_almost : IsAlmostTwoFactor H)
    {u v s t : V} {P : H.Walk u v} (hP : P.IsPath)
    (hPlen : P.length = maxAlmostTwoFactorPotential R)
    (hv_deg : deg H v < 2)
    (hP_spans : ∀ y : V, y ∈ P.support ↔ H.connectedComponentMk y = H.connectedComponentMk v)
    {Q : R.Walk s t} (hQ : Q.IsPath) (hQ_len : 2 ≤ Q.length)
    (hQ_supp : Q.support.toFinset = P.support.toFinset) {i : ℕ} (hi : i < Q.length)
    (he₁G : s(s, Q.getVert (i + 1)) ∈ edgeFin G) (he₂G : s(t, Q.getVert i) ∈ edgeFin G)
    (he₁R : s(s, Q.getVert (i + 1)) ∉ edgeFin R) (he₂R : s(t, Q.getVert i) ∉ edgeFin R)
    (hne : s(s, Q.getVert (i + 1)) ≠ s(t, Q.getVert i)) :
    IsBoosterPair G R s(s, Q.getVert (i + 1)) s(t, Q.getVert i) := by
  refine ⟨he₁G, he₂G, he₁R, he₂R, hne, ?_⟩
  dsimp only
  let R' := addEdges R {s(s, Q.getVert (i + 1)), s(t, Q.getVert i)}
  have hRR' : R ≤ R' := le_sup_left
  by_cases hHam : R'.IsHamiltonian
  · exact Or.inl hHam
  · right
    obtain ⟨w, C, hC_cyc, hC_supp⟩ := cycle_of_path_cross_edges hRR' hQ hQ_len hi
      (Or.inr ⟨by simp, G.ne_of_adj (mem_edgeFin_iff.mp he₁G)⟩)
      (Or.inr ⟨by simp, G.ne_of_adj (mem_edgeFin_iff.mp he₂G)⟩)
    have hC_len : C.length = P.length + 1 := by
      have hcardC : #C.support.toFinset = C.length := by
        have hsp : C.support = w :: C.support.tail := by
          rw [← Walk.support_tail_of_not_nil C hC_cyc.not_nil]
          exact (Walk.cons_support_tail hC_cyc.not_nil).symm
        have hsub_t : C.support.toFinset = C.support.tail.toFinset := by
          ext z; rw [hsp, List.mem_toFinset, List.mem_toFinset, List.mem_cons]
          exact ⟨fun hz ↦ hz.elim (fun h ↦ h ▸ Walk.end_mem_tail_support hC_cyc.not_nil) id, Or.inr⟩
        have ht_len : C.support.tail.length = C.length := by
          have := congrArg List.length hsp; rw [Walk.length_support, List.length_cons] at this
          omega
        rw [hsub_t, List.toFinset_card_of_nodup hC_cyc.support_nodup, ht_len]
      have hcardP : #P.support.toFinset = P.length + 1 := by
        rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
      rw [← hcardC, hC_supp, hQ_supp, hcardP]
    have hC_spans : ∀ y : V, y ∈ C.support ↔
        H.connectedComponentMk y = H.connectedComponentMk v := fun y ↦ by
      rw [← List.mem_toFinset, hC_supp, hQ_supp, List.mem_toFinset, hP_spans]
    have hle := le_maxAlmostTwoFactorPotential_of_cycle (hHR.trans hRR') hH_almost hv_deg C
      hC_cyc hC_spans
    dsimp only [R'] at hle; omega

end BoosterSurgery

/-! ### 2. Bipartite Edge and Degree Counting Helpers -/

section CountingHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma deg_eq_card_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    deg G v = #(G.neighborFinset v) := by
  refine congrArg Finset.card ?_; ext u; simp

/-- In a balanced bipartite graph with parts `(A, B)`, an unordered edge between `A` and `B`
uniquely determines both its `A`-endpoint and its `B`-endpoint. -/
private lemma bipartite_edge_uniqueness {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ A) (hb₂ : b₂ ∈ B) (heq : s(a₁, b₁) = s(a₂, b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2⟩
  · exact (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbal.1.disjoint) ha₁ (h1 ▸ hb₂)).elim

/-- Every balanced bipartite graph on `(A, B)` of part size `n` with `δ(G) ≥ (1/2 + ε) n` has at
least `(1/2 + ε) n^2` edges. -/
private lemma bipartite_edgeFin_card_ge {G : SimpleGraph V} {A B : Finset V} {n : ℕ} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε) :
    (1 / 2 + ε) * (n : ℝ) ^ 2 ≤ (#(edgeFin G) : ℝ) := by
  classical
  let f : (Σ a : A, G.neighborFinset a.1) → edgeFin G := fun p ↦
    ⟨s(p.1.1, p.2.1), mem_edgeFin_iff.mpr ((SimpleGraph.mem_neighborFinset G p.1.1 p.2.1).mp p.2.2)⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hfeq
    have heq : s(p₁.1.1, p₁.2.1) = s(p₂.1.1, p₂.2.1) := congrArg Subtype.val hfeq
    have hb₂ : p₂.2.1 ∈ B := hbal.mem_right_of_adj_left p₂.1.2
      ((SimpleGraph.mem_neighborFinset G p₂.1.1 p₂.2.1).mp p₂.2.2)
    obtain ⟨ha_eq, hb_eq⟩ := bipartite_edge_uniqueness hbal p₁.1.2 hb₂ heq
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
    have ha_sub : a₁ = a₂ := Subtype.ext ha_eq
    subst ha_sub
    have hb_sub : b₁ = b₂ := Subtype.ext hb_eq
    subst hb_sub; rfl
  have hcard_le : ∑ a ∈ A, #(G.neighborFinset a) ≤ #(edgeFin G) := by
    have h1 := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_sigma, Fintype.card_coe] at h1
    rwa [Finset.sum_coe_sort A (fun a ↦ #(G.neighborFinset a))] at h1
  have hsum_real : (1 / 2 + ε) * (n : ℝ) ^ 2 ≤ (∑ a ∈ A, #(G.neighborFinset a) : ℝ) := by
    calc (1 / 2 + ε) * (n : ℝ) ^ 2 = ∑ _a ∈ A, (1 / 2 + ε) * (n : ℝ) := by
          simp [hbal.2.2.1, sq]; ring
      _ ≤ ∑ a ∈ A, (#(G.neighborFinset a) : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          have hd := hdirac a; rw [deg_eq_card_neighborFinset] at hd; exact hd
  exact hsum_real.trans (by exact_mod_cast hcard_le)

/-- At most `#D * n` edges of `G` are incident to a subset `D ⊆ A`. -/
private lemma incident_edges_card_le {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) {D : Finset V} (hDA : D ⊆ A) :
    #((edgeFin G).filter fun e ↦ ∃ u ∈ D, u ∈ e) ≤ #D * n := by
  classical
  have hsub : ((edgeFin G).filter fun e ↦ ∃ u ∈ D, u ∈ e) ⊆
      D.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ s(u, v) := by
    intro e he; obtain ⟨heG, u, huD, hue⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFin_iff] at heG; rw [Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_image.mpr
          ⟨y, (SimpleGraph.mem_neighborFinset G u y).mpr heG, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_image.mpr
          ⟨x, (SimpleGraph.mem_neighborFinset G u x).mpr heG.symm, Sym2.eq_swap⟩⟩
  calc #((edgeFin G).filter fun e ↦ ∃ u ∈ D, u ∈ e)
      ≤ #(D.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ s(u, v)) := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ D, #((G.neighborFinset u).image fun v ↦ s(u, v)) := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ D, n := Finset.sum_le_sum fun u huD ↦ Finset.card_image_le.trans
          ((Finset.card_le_card fun v hv ↦ hbal.mem_right_of_adj_left (hDA huD)
            ((SimpleGraph.mem_neighborFinset G u v).mp hv)).trans hbal.2.2.2.le)
    _ = #D * n := by simp

/-- For any `ξ, δ > 0`, there is an explicit `N_log` such that `5 ξ n log n ≤ δ n^2` for all
`n ≥ N_log`. -/
private lemma five_xi_mul_log_le {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    ∃ N_log : ℕ, ∀ n : ℕ, N_log ≤ n →
      5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
  let c : ℝ := δ / (10 * ξ); have hc : 0 < c := by positivity
  refine ⟨max 1 (Nat.ceil ((2 / c) ^ 2) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : Nat.ceil ((2 / c) ^ 2) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
  have hsqrt_ge : 2 / c ≤ Real.sqrt (n : ℝ) := by
    have h2 := Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast h1 : _ ≤ (n : ℝ)))
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      calc Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ (2 : ℕ)) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
    have h3 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
    linarith
  have h2sqrt_le : 2 * Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
    have hmul : (2 / c) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hc] at hmul; linarith
  calc 5 * ξ * (n : ℝ) * Real.log (n : ℝ)
      ≤ 5 * ξ * (n : ℝ) * (c * (n : ℝ)) := by gcongr; exact hlog_le.trans h2sqrt_le
    _ = (δ / 2) * (n : ℝ) ^ 2 := by dsimp only [c]; field_simp; ring
    _ ≤ δ * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]

end CountingHelpers

/-! ### 3. Case 1: Many Bad Pairs Construction -/

section CaseOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cyclic pairing of `F` with `2 * n` copies of `E_pool` when `Disjoint F E_pool`,
`2 * n ≤ #E_pool`, and `#F ≤ #E_pool`. -/
private lemma cyclic_pairing_exists {G R : SimpleGraph V} {F E_pool : Finset (Sym2 V)} {n : ℕ}
    (hn : 1 ≤ n) (hdisj : Disjoint F E_pool) (hE_ge : 2 * n ≤ #E_pool) (hF_le : #F ≤ #E_pool)
    (hboost : ∀ e ∈ F, ∀ f ∈ E_pool, IsBoosterPair G R e f) :
    ∃ B_R : Finset (Sym2 (Sym2 V)),
      (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 V, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
      #B_R = #F * (2 * n) ∧
      ∀ g : Sym2 V, #(B_R.filter fun p ↦ g ∈ p) ≤ 2 * n := by
  classical
  have hE_pos : 0 < #E_pool := by omega
  let φF : Fin (#F) ≃ F := F.equivFin.symm; let φE : Fin (#E_pool) ≃ E_pool := E_pool.equivFin.symm
  let idxE : Fin (#F) → Fin (2 * n) → Fin (#E_pool) := fun a b ↦
    ⟨(a.val * (2 * n) + b.val) % #E_pool, Nat.mod_lt _ hE_pos⟩
  let pair : Fin (#F) × Fin (2 * n) → Sym2 (Sym2 V) := fun q ↦
    s((φF q.1 : Sym2 V), (φE (idxE q.1 q.2) : Sym2 V))
  have hdisj_ne : ∀ (a : Fin (#F)) (c : Fin (#E_pool)), (φF a : Sym2 V) ≠ (φE c : Sym2 V) :=
    fun a c h ↦ Finset.disjoint_left.mp hdisj (φF a).2 (h ▸ (φE c).2)
  have hpair_inj : Function.Injective pair := by
    intro q₁ q₂ hpeq; dsimp only [pair] at hpeq; rw [Sym2.eq_iff] at hpeq
    rcases hpeq with ⟨he, hf⟩ | ⟨he, _⟩
    · have ha : q₁.1 = q₂.1 := φF.injective (Subtype.ext he)
      have hc : idxE q₁.1 q₁.2 = idxE q₂.1 q₂.2 := φE.injective (Subtype.ext hf)
      have hmod : (q₁.1.val * (2 * n) + q₁.2.val) % #E_pool =
          (q₁.1.val * (2 * n) + q₂.2.val) % #E_pool := by
        simpa [idxE, ha] using congrArg Fin.val hc
      have hdiv1 := Nat.div_add_mod (q₁.1.val * (2 * n) + q₁.2.val) #E_pool
      have hdiv2 := Nat.div_add_mod (q₁.1.val * (2 * n) + q₂.2.val) #E_pool
      set d₁ := (q₁.1.val * (2 * n) + q₁.2.val) / #E_pool
      set d₂ := (q₁.1.val * (2 * n) + q₂.2.val) / #E_pool
      have hb1_lt : q₁.2.val < #E_pool := lt_of_lt_of_le q₁.2.isLt hE_ge
      have hb2_lt : q₂.2.val < #E_pool := lt_of_lt_of_le q₂.2.isLt hE_ge
      have hd_eq : d₁ = d₂ := by nlinarith
      rw [hd_eq, hmod] at hdiv1
      exact Prod.ext ha (Fin.ext (by omega))
    · exact (hdisj_ne q₁.1 (idxE q₂.1 q₂.2) he).elim
  let B_R : Finset (Sym2 (Sym2 V)) := (Finset.univ : Finset (Fin (#F) × Fin (2 * n))).image pair
  refine ⟨B_R, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(φF q.1 : Sym2 V), (φE (idxE q.1 q.2) : Sym2 V), rfl,
      hboost _ (φF q.1).2 _ (φE (idxE q.1 q.2)).2⟩
  · rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · intro g
    have hfilt_sub : B_R.filter (fun p ↦ g ∈ p) ⊆
        ((Finset.univ : Finset (Fin (#F) × Fin (2 * n))).filter fun q ↦ g ∈ pair q).image pair := by
      intro p hp; obtain ⟨hpB, hgp⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hpB
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hgp⟩, rfl⟩
    refine (Finset.card_le_card hfilt_sub).trans (Finset.card_image_le.trans ?_)
    by_cases hgF : g ∈ F
    · let a₀ : Fin (#F) := φF.symm ⟨g, hgF⟩
      have hsub_a₀ : ((Finset.univ : Finset (Fin (#F) × Fin (2 * n))).filter fun q ↦ g ∈ pair q) ⊆
          (Finset.univ : Finset (Fin (2 * n))).image fun b ↦ (a₀, b) := by
        intro q hq; have hmem := (Finset.mem_filter.mp hq).2
        dsimp only [pair] at hmem; rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | hge
        · exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ q.2, Prod.ext (by simp [a₀]) rfl⟩
        · exact (Finset.disjoint_left.mp hdisj hgF (hge ▸ (φE (idxE q.1 q.2)).2)).elim
      exact (Finset.card_le_card hsub_a₀).trans
        (Finset.card_image_le.trans (by simp [Fintype.card_fin]))
    · by_cases hgE : g ∈ E_pool
      · let c₀ : Fin (#E_pool) := φE.symm ⟨g, hgE⟩
        let quotOf : Fin (#F) × Fin (2 * n) → ℕ := fun q ↦
          (q.1.val * (2 * n) + q.2.val) / #E_pool
        have hquot_maps : ∀ q ∈ (Finset.univ : Finset (Fin (#F) × Fin (2 * n))).filter
            (fun q ↦ g ∈ pair q), quotOf q ∈ Finset.range (2 * n) := by
          intro q _; rw [Finset.mem_range]
          have h1 := q.1.isLt; have h2 := q.2.isLt
          exact Nat.div_lt_of_lt_mul (by nlinarith)
        have hquot_inj : Set.InjOn quotOf
            ↑((Finset.univ : Finset (Fin (#F) × Fin (2 * n))).filter fun q ↦ g ∈ pair q) := by
          intro q₁ hq₁ q₂ hq₂ hqeq
          have hm₁ := (Finset.mem_filter.mp hq₁).2; have hm₂ := (Finset.mem_filter.mp hq₂).2
          dsimp only [pair] at hm₁ hm₂; rw [Sym2.mem_iff] at hm₁ hm₂
          have hc₁ : (q₁.1.val * (2 * n) + q₁.2.val) % #E_pool = c₀.val := by
            rcases hm₁ with hgf | hge
            · exact (hgF (hgf ▸ (φF q₁.1).2)).elim
            · have hsub_eq : φE (idxE q₁.1 q₁.2) = ⟨g, hgE⟩ := Subtype.ext hge.symm
              exact congrArg Fin.val (φE.eq_symm_apply.mpr hsub_eq)
          have hc₂ : (q₂.1.val * (2 * n) + q₂.2.val) % #E_pool = c₀.val := by
            rcases hm₂ with hgf | hge
            · exact (hgF (hgf ▸ (φF q₂.1).2)).elim
            · have hsub_eq : φE (idxE q₂.1 q₂.2) = ⟨g, hgE⟩ := Subtype.ext hge.symm
              exact congrArg Fin.val (φE.eq_symm_apply.mpr hsub_eq)
          have hdiv1 := Nat.div_add_mod (q₁.1.val * (2 * n) + q₁.2.val) #E_pool
          have hdiv2 := Nat.div_add_mod (q₂.1.val * (2 * n) + q₂.2.val) #E_pool
          have hqval : (q₁.1.val * (2 * n) + q₁.2.val) / #E_pool =
              (q₂.1.val * (2 * n) + q₂.2.val) / #E_pool := hqeq
          rw [hqval, hc₁] at hdiv1; rw [hc₂] at hdiv2
          have hlin : q₁.1.val * (2 * n) + q₁.2.val = q₂.1.val * (2 * n) + q₂.2.val := by omega
          have hb1_lt := q₁.2.isLt; have hb2_lt := q₂.2.isLt
          have ha_eq : q₁.1.val = q₂.1.val := by nlinarith
          rw [ha_eq] at hlin
          exact Prod.ext (Fin.ext ha_eq) (Fin.ext (by omega))
        exact (Finset.card_le_card_of_injOn (f := quotOf) hquot_maps hquot_inj).trans (by simp)
      · have hemp :
            ((Finset.univ : Finset (Fin (#F) × Fin (2 * n))).filter fun q ↦ g ∈ pair q) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun q _ hmem ↦ ?_
          dsimp only [pair] at hmem; rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact hgF (φF q.1).2
          · exact hgE (φE (idxE q.1 q.2)).2
        simp [hemp]

/-- One-sided Case 1 construction when at least `⌈m / 4⌉` vertices on side `A₁` have more than
`(ε / 100) n` `G`-neighbors in `B₁ \ V(P)` and serve as endpoints of paths on `V(P)`. -/
private lemma case1_bad_one_side {G R H : SimpleGraph V} [DecidableRel G.Adj]
    {A₁ B₁ : Finset V} {n : ℕ} {ε ξ : ℝ}
    (hε0 : 0 < ε) (hbal₁ : IsBalancedBipartite G A₁ B₁ n) (hdirac : HasBipartiteDiracMargin G n ε)
    (hR_edges : (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ))
    (hHR : H ≤ R) (hH_almost : IsAlmostTwoFactor H)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = maxAlmostTwoFactorPotential R)
    (hv_deg : deg H v < 2)
    (hP_spans : ∀ y : V, y ∈ P.support ↔ H.connectedComponentMk y = H.connectedComponentMk v)
    (hn100 : 100 ≤ n) (hlog : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 100) * (n : ℝ) ^ 2)
    {Bad₁ : Finset V} (hBad_sub : Bad₁ ⊆ A₁) (hBad_card : n / 10 + 1 ≤ 4 * #Bad₁)
    (hBad_spec : ∀ s ∈ Bad₁,
      (ε / 100) * (n : ℝ) < (#(G.neighborFinset s ∩ (B₁ \ P.support.toFinset)) : ℝ) ∧
      ∃ (t : V) (Q : R.Walk s t),
        Q.support.toFinset = P.support.toFinset ∧ IsStronglyMaximalPath R Q) :
    ∃ B_R : Finset (Sym2 (Sym2 V)),
      (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 V, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
      (ε / 2000) * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧
      ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n := by
  classical
  let m : ℕ := n / 10 + 1; let k : ℕ := (m + 3) / 4
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ #Bad₁)
  have hDA₁ : D ⊆ A₁ := hD_sub.trans hBad_sub
  let η : ℝ := ε / 100; have hη_pos : 0 < η := by positivity
  let r : ℕ := ⌊η * (n : ℝ)⌋₊ + 1
  have hr_ge_eta : η * (n : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one (η * (n : ℝ))).le
  have hex_Ns : ∀ s : D, ∃ Ns : Finset V,
      Ns ⊆ G.neighborFinset s.1 ∩ (B₁ \ P.support.toFinset) ∧ #Ns = r := by
    intro s; have hgt := (hBad_spec s.1 (hD_sub s.2)).1
    have hfl := (Nat.floor_lt (by positivity)).mpr hgt
    dsimp only [r, η] at hfl ⊢; exact Finset.exists_subset_card_eq (by omega)
  let Ns : D → Finset V := fun s ↦ (hex_Ns s).choose
  have hNs_sub : ∀ s : D, Ns s ⊆ G.neighborFinset s.1 ∩ (B₁ \ P.support.toFinset) :=
    fun s ↦ (hex_Ns s).choose_spec.1
  have hNs_card : ∀ s : D, #(Ns s) = r := fun s ↦ (hex_Ns s).choose_spec.2
  have hr_le_n : r ≤ n := by
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < #D)
    rw [← hNs_card ⟨s₀, hs₀⟩, ← hbal₁.2.2.2]
    exact Finset.card_le_card fun z hz ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hNs_sub ⟨s₀, hs₀⟩ hz)).2).1
  let F : Finset (Sym2 V) := D.attach.biUnion fun s ↦ (Ns s).image fun z ↦ s(s.1, z)
  have hF_card : #F = k * r := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ s ∈ D.attach, #((Ns s).image fun z ↦ s(s.1, z)) = r := fun s _ ↦ by
        rw [Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1), hNs_card s]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hD_card, smul_eq_mul]
    · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he₁ he₂; obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp he₂
      obtain ⟨hs_eq, _⟩ := bipartite_edge_uniqueness hbal₁ (hDA₁ s₁.2)
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hNs_sub s₂ hz₂)).2).1 heq.symm
      exact hne (Subtype.ext hs_eq)
  let E_pool : Finset (Sym2 V) := (edgeFin G \ edgeFin R).filter fun e ↦ ∀ x ∈ D, x ∉ e
  have hFE_disj : Disjoint F E_pool := by
    rw [Finset.disjoint_left]; intro e heF heE
    rw [Finset.mem_biUnion] at heF; obtain ⟨s, _, he_im⟩ := heF
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he_im
    exact (Finset.mem_filter.mp heE).2 s.1 s.2 (Sym2.mem_mk_left s.1 z)
  have hE_real_ge : (44 / 100) * (n : ℝ) ^ 2 ≤ (#E_pool : ℝ) := by
    have hG_ge := bipartite_edgeFin_card_ge hbal₁ hdirac
    have hinc_le := incident_edges_card_le hbal₁ hDA₁
    have hdiff_ge : #(edgeFin G) - #(edgeFin R) ≤ #(edgeFin G \ edgeFin R) :=
      Finset.le_card_sdiff _ _
    have hpool_ge : #(edgeFin G \ edgeFin R) - #((edgeFin G).filter fun e ↦ ∃ x ∈ D, x ∈ e) ≤
        #E_pool := by
      refine (Finset.le_card_sdiff _ _).trans (Finset.card_le_card fun e he ↦ ?_)
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_filter.mpr ⟨he1, fun x hxD hxe ↦
        he2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he1).1, x, hxD, hxe⟩)⟩
    have hR_le : (#(edgeFin R) : ℝ) ≤ (1 / 100) * (n : ℝ) ^ 2 :=
      (by simpa [edgeCount] using hR_edges : (#(edgeFin R) : ℝ) ≤ _).trans hlog
    have hinc_real : (#((edgeFin G).filter fun e ↦ ∃ x ∈ D, x ∈ e) : ℝ) ≤
        (1 / 20) * (n : ℝ) ^ 2 := by
      have h1 : (#((edgeFin G).filter fun e ↦ ∃ x ∈ D, x ∈ e) : ℝ) ≤ (#D : ℝ) * (n : ℝ) := by
        exact_mod_cast hinc_le
      have hk_real : (#D : ℝ) ≤ (1 / 20) * (n : ℝ) := by
        rw [hD_card]
        have : (20 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 * k ≤ n)
        linarith
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 0 ≤ n)]
    have hreal_combine : (#(edgeFin G) : ℝ) ≤ (#E_pool : ℝ) + (#(edgeFin R) : ℝ) +
        (#((edgeFin G).filter fun e ↦ ∃ x ∈ D, x ∈ e) : ℝ) := by
      exact_mod_cast (by omega : #(edgeFin G) ≤ #E_pool + #(edgeFin R) +
        #((edgeFin G).filter fun e ↦ ∃ x ∈ D, x ∈ e))
    have hεn : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith
  have hE_ge_2n : 2 * n ≤ #E_pool := by
    have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : ((2 * n : ℕ) : ℝ) ≤ (#E_pool : ℝ) := by push_cast; nlinarith
    exact_mod_cast h2
  have hF_le_E : #F ≤ #E_pool := by
    have hF_real : (#F : ℝ) ≤ (44 / 100) * (n : ℝ) ^ 2 := by
      rw [hF_card]
      have h2 : ((k * r : ℕ) : ℝ) ≤ ((n / 20 : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (by omega : k ≤ n / 20) hr_le_n
      have h3 : ((n / 20 : ℕ) : ℝ) ≤ (1 / 20) * (n : ℝ) := by
        have : (20 : ℝ) * ((n / 20 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 20
        linarith
      nlinarith [sq_nonneg (n : ℝ)]
    exact_mod_cast (hF_real.trans hE_real_ge)
  have hboost : ∀ e ∈ F, ∀ f ∈ E_pool, IsBoosterPair G R e f := by
    intro e heF f hfE
    have heF' := heF; rw [Finset.mem_biUnion] at heF'
    obtain ⟨s, _, he_im⟩ := heF'; obtain ⟨z, hzNs, rfl⟩ := Finset.mem_image.mp he_im
    have hz_mem := hNs_sub s hzNs
    obtain ⟨t, Q, hQ_supp, hQ_max⟩ := (hBad_spec s.1 (hD_sub s.2)).2
    have hne : s(s.1, z) ≠ f := fun h ↦ Finset.disjoint_left.mp hFE_disj heF (h ▸ hfE)
    exact (booster_of_path_extension hHR hH_almost hP hPlen hv_deg hP_spans hQ_supp hQ_max
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz_mem).2).2
      ((SimpleGraph.mem_neighborFinset G s.1 z).mp (Finset.mem_inter.mp hz_mem).1)).2
      f ((Finset.mem_filter.mp hfE).1) hne
  obtain ⟨B_R, hB_boost, hB_card, hB_deg⟩ :=
    cyclic_pairing_exists (by omega : 1 ≤ n) hFE_disj hE_ge_2n hF_le_E hboost
  refine ⟨B_R, hB_boost, ?_, fun e _ ↦ hB_deg e⟩
  have hk_ge : (n : ℝ) / 40 ≤ (k : ℝ) := by
    have : (n : ℝ) < 40 * (k : ℝ) := by exact_mod_cast (by omega : n < 40 * k)
    linarith
  calc (ε / 2000) * (n : ℝ) ^ 3 = ((n : ℝ) / 40) * (η * (n : ℝ)) * (2 * (n : ℝ)) := by
        dsimp only [η]; ring
    _ ≤ (k : ℝ) * (r : ℝ) * ((2 * n : ℕ) : ℝ) := by push_cast; gcongr
    _ = (#B_R : ℝ) := by rw [hB_card, hF_card]; push_cast; ring

/-- Case 1 (`m^2 ≤ 2 * #BadPairs`): reduces by `A ↔ B` symmetry to `case1_bad_one_side`. -/
private lemma case1_many_bad_pairs {G R H : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {n : ℕ} {ε ξ : ℝ}
    (hε0 : 0 < ε) (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε)
    (hR_edges : (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ))
    (hHR : H ≤ R) (hH_almost : IsAlmostTwoFactor H)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = maxAlmostTwoFactorPotential R)
    (hv_deg : deg H v < 2)
    (hP_spans : ∀ y : V, y ∈ P.support ↔ H.connectedComponentMk y = H.connectedComponentMk v)
    (hn100 : 100 ≤ n) (hlog : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 100) * (n : ℝ) ^ 2)
    {S : Finset V} {T : V → Finset V}
    (hSA : S ⊆ A) (hS_card : #S = n / 10 + 1)
    (hT_spec : ∀ s ∈ S, T s ⊆ B ∧ #(T s) = n / 10 + 1 ∧
      ∀ t ∈ T s, ∃ (Q : R.Walk s t),
        Q.support.toFinset = P.support.toFinset ∧ IsStronglyMaximalPath R Q)
    (hbad_maj : (n / 10 + 1) ^ 2 ≤ 2 *
      #((S.biUnion fun s ↦ (T s).image fun t ↦ (s, t)).filter fun p ↦
        (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ) ∨
        (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ))) :
    ∃ B_R : Finset (Sym2 (Sym2 V)),
      (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 V, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
      (ε / 2000) * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧
      ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n := by
  classical
  let m : ℕ := n / 10 + 1
  let Pairs := S.biUnion fun s ↦ (T s).image fun t ↦ (s, t)
  let BadS := S.filter fun s ↦
    (ε / 100) * (n : ℝ) < (#(G.neighborFinset s ∩ (B \ P.support.toFinset)) : ℝ)
  let BadPairsR := Pairs.filter fun p ↦
    (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ)
  let BadT := BadPairsR.image Prod.snd
  have hBad_bound : m ^ 2 ≤ 2 * (#BadS * m + m * #BadT) := by
    have hsub : (Pairs.filter fun p ↦
        (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ) ∨
        (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ)) ⊆
        (BadS.biUnion fun s ↦ (T s).image fun t ↦ (s, t)) ∪
        (S.biUnion fun s ↦ BadT.image fun t ↦ (s, t)) := by
      intro p hp; obtain ⟨hpP, hbad⟩ := Finset.mem_filter.mp hp
      have hpP' := hpP; rw [Finset.mem_biUnion] at hpP'
      obtain ⟨s, hsS, hp_im⟩ := hpP'; obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hp_im
      rcases hbad with hbad1 | hbad2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hsS, hbad1⟩, Finset.mem_image.mpr ⟨t, htT, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr
          ⟨t, Finset.mem_image.mpr ⟨(s, t), Finset.mem_filter.mpr ⟨hpP, hbad2⟩, rfl⟩, rfl⟩⟩)
    have hleft_le : #(BadS.biUnion fun s ↦ (T s).image fun t ↦ (s, t)) ≤ #BadS * m := by
      calc #(BadS.biUnion fun s ↦ (T s).image fun t ↦ (s, t))
          ≤ ∑ s ∈ BadS, #((T s).image fun t ↦ (s, t)) := Finset.card_biUnion_le
        _ ≤ ∑ s ∈ BadS, m := Finset.sum_le_sum fun s hs ↦
              Finset.card_image_le.trans (hT_spec s (Finset.mem_filter.mp hs).1).2.1.le
        _ = #BadS * m := by dsimp only [m]; simp
    have hright_le : #(S.biUnion fun s ↦ BadT.image fun t ↦ (s, t)) ≤ m * #BadT := by
      calc #(S.biUnion fun s ↦ BadT.image fun t ↦ (s, t))
          ≤ ∑ _s ∈ S, #(BadT.image fun t ↦ (_s, t)) := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, #BadT := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = m * #BadT := by simp [hS_card, m]
    have hunion_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    dsimp only [m, Pairs] at hbad_maj hunion_le hleft_le hright_le ⊢
    omega
  have hor_sides : m ≤ 4 * #BadS ∨ m ≤ 4 * #BadT := by
    by_contra hboth; push Not at hboth
    have h1 : 2 * (#BadS * m + m * #BadT) < m * m := by nlinarith
    have h2 : m ^ 2 = m * m := sq m; omega
  rcases hor_sides with hleft | hright
  · refine case1_bad_one_side (Bad₁ := BadS) hε0 hbal hdirac hR_edges hHR hH_almost hP hPlen
      hv_deg hP_spans hn100 hlog (fun x hx ↦ hSA (Finset.mem_filter.mp hx).1) hleft fun s hs ↦ ?_
    obtain ⟨hsS, hgt⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, htT⟩ := Finset.card_pos.mp (by rw [(hT_spec s hsS).2.1]; omega : 0 < #(T s))
    exact ⟨hgt, t, (hT_spec s hsS).2.2 t htT⟩
  · have hBadT_sub : BadT ⊆ B := by
      intro t ht; obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp ht
      have hpP := (Finset.mem_filter.mp hpR).1; rw [Finset.mem_biUnion] at hpP
      obtain ⟨s, hsS, hp_im⟩ := hpP; obtain ⟨t', ht'T, hp_eq⟩ := Finset.mem_image.mp hp_im
      rw [← hp_eq]; exact (hT_spec s hsS).1 ht'T
    refine case1_bad_one_side (Bad₁ := BadT) hε0 hbal.symm hdirac hR_edges hHR hH_almost hP
      hPlen hv_deg hP_spans hn100 hlog hBadT_sub hright fun t ht ↦ ?_
    obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hpR
    rw [Finset.mem_biUnion] at hpP
    obtain ⟨s, hsS, hp_im⟩ := hpP; obtain ⟨t', ht'T, hp_eq⟩ := Finset.mem_image.mp hp_im
    rw [← hp_eq] at hgt ⊢
    obtain ⟨Q, hQ_supp, hQ_max⟩ := (hT_spec s hsS).2.2 t' ht'T
    refine ⟨hgt, s, Q.reverse, ?_, hQ_max.reverse⟩
    rw [Walk.support_reverse, List.toFinset_reverse, hQ_supp]

end CaseOne

/-! ### 4. Case 2: Many Good Pairs Construction -/

section CaseTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pigeonhole lower bound on cross-edge indices for a good pair `(s, t) ∈ A × B`. -/
private lemma good_pair_cross_indices_card {G R : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {n : ℕ} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε) (hRG : R ≤ G)
    {VP : Finset V} (hVP_bal : #(VP ∩ A) = #(VP ∩ B))
    {s t : V} (hsA : s ∈ A)
    {Q : R.Walk s t} (hQ : Q.IsPath) (hQ_supp : Q.support.toFinset = VP)
    (hs_good : (#(G.neighborFinset s ∩ (B \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ))
    (ht_good : (#(G.neighborFinset t ∩ (A \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ)) :
    2 * (ε - ε / 100) * (n : ℝ) ≤
      (#((Finset.range #(VP ∩ A)).filter fun j ↦
        G.Adj s (Q.getVert (2 * j + 1)) ∧ G.Adj t (Q.getVert (2 * j))) : ℝ) ∧
    ∀ j ∈ Finset.range #(VP ∩ A), 2 * j < Q.length ∧
      Q.getVert (2 * j) ∈ VP ∩ A ∧ Q.getVert (2 * j + 1) ∈ VP ∩ B := by
  classical
  have hbalR : IsBalancedBipartite R A B n :=
    ⟨⟨hbal.1.disjoint, fun {_ _} hadj ↦ hbal.1.mem_of_adj (hRG hadj)⟩, hbal.2⟩
  let r : ℕ := #(VP ∩ A)
  have hVP_part : VP ∩ A ∪ VP ∩ B = VP := by
    rw [← Finset.inter_union_distrib_left, hbal.2.1, Finset.inter_univ]
  have hVP_disj : Disjoint (VP ∩ A) (VP ∩ B) :=
    (Finset.disjoint_coe.mp hbal.1.disjoint).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hQ_len_eq : Q.length + 1 = 2 * r := by
    conv_lhs =>
      rw [← Walk.length_support, ← List.toFinset_card_of_nodup hQ.support_nodup, hQ_supp,
        ← hVP_part, Finset.card_union_of_disjoint hVP_disj, ← hVP_bal]
    omega
  have hr_le_n : r ≤ n := hbal.2.2.1 ▸ Finset.card_le_card Finset.inter_subset_right
  have hpar : ∀ j ∈ Finset.range r, 2 * j < Q.length ∧
      Q.getVert (2 * j) ∈ VP ∩ A ∧ Q.getVert (2 * j + 1) ∈ VP ∩ B := by
    intro j hj; have hjr : j < r := Finset.mem_range.mp hj
    refine ⟨by omega,
      Finset.mem_inter.mpr ⟨hQ_supp ▸ List.mem_toFinset.mpr (Q.getVert_mem_support _),
        (walk_getVert_bipartite_parity hbalR.symm Q hsA (2 * j) (by omega)).1 ⟨j, by omega⟩⟩,
      Finset.mem_inter.mpr ⟨hQ_supp ▸ List.mem_toFinset.mpr (Q.getVert_mem_support _),
        (walk_getVert_bipartite_parity hbalR.symm Q hsA (2 * j + 1) (by omega)).2 ⟨j, rfl⟩⟩⟩
  have hinj_even : ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
      Q.getVert (2 * j₁) = Q.getVert (2 * j₂) → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ h ↦ by
    have := hQ.getVert_injOn (show 2 * j₁ ≤ Q.length by have := (hpar j₁ hj₁).1; omega)
      (show 2 * j₂ ≤ Q.length by have := (hpar j₂ hj₂).1; omega) h
    omega
  have hinj_odd : ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
      Q.getVert (2 * j₁ + 1) = Q.getVert (2 * j₂ + 1) → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ h ↦ by
    have := hQ.getVert_injOn (show 2 * j₁ + 1 ≤ Q.length by have := (hpar j₁ hj₁).1; omega)
      (show 2 * j₂ + 1 ≤ Q.length by have := (hpar j₂ hj₂).1; omega) h
    omega
  have him_A : (Finset.range r).image (fun j ↦ Q.getVert (2 * j)) = VP ∩ A := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j hj ↦ (hpar j hj).2.1) ?_
    rw [Finset.card_image_of_injOn hinj_even, Finset.card_range]
  have him_B : (Finset.range r).image (fun j ↦ Q.getVert (2 * j + 1)) = VP ∩ B := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j hj ↦ (hpar j hj).2.2) ?_
    rw [Finset.card_image_of_injOn hinj_odd, Finset.card_range, ← hVP_bal]
  let J₁ := (Finset.range r).filter fun j ↦ G.Adj s (Q.getVert (2 * j + 1))
  let J₂ := (Finset.range r).filter fun j ↦ G.Adj t (Q.getVert (2 * j))
  have hJ₁_card : #J₁ = #(G.neighborFinset s ∩ (VP ∩ B)) := by
    have heq : J₁.image (fun j ↦ Q.getVert (2 * j + 1)) = G.neighborFinset s ∩ (VP ∩ B) := by
      ext z; simp only [J₁, Finset.mem_image, Finset.mem_filter, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      refine ⟨?_, fun ⟨hadj, hzVP, hzB⟩ ↦ ?_⟩
      · rintro ⟨j, ⟨hj, hadj⟩, rfl⟩
        exact ⟨hadj, Finset.mem_inter.mp (hpar j hj).2.2⟩
      · have hz_mem : z ∈ VP ∩ B := Finset.mem_inter.mpr ⟨hzVP, hzB⟩
        rw [← him_B] at hz_mem; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz_mem
        exact ⟨j, ⟨hj, hadj⟩, rfl⟩
    rw [← heq, Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ ↦
      hinj_odd j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1]
  have hJ₂_card : #J₂ = #(G.neighborFinset t ∩ (VP ∩ A)) := by
    have heq : J₂.image (fun j ↦ Q.getVert (2 * j)) = G.neighborFinset t ∩ (VP ∩ A) := by
      ext z; simp only [J₂, Finset.mem_image, Finset.mem_filter, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      refine ⟨?_, fun ⟨hadj, hzVP, hzA⟩ ↦ ?_⟩
      · rintro ⟨j, ⟨hj, hadj⟩, rfl⟩
        exact ⟨hadj, Finset.mem_inter.mp (hpar j hj).2.1⟩
      · have hz_mem : z ∈ VP ∩ A := Finset.mem_inter.mpr ⟨hzVP, hzA⟩
        rw [← him_A] at hz_mem; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz_mem
        exact ⟨j, ⟨hj, hadj⟩, rfl⟩
    rw [← heq, Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ ↦
      hinj_even j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1]
  have hJ₁_ge : (1 / 2 + ε - ε / 100) * (n : ℝ) ≤ (#J₁ : ℝ) := by
    have hsplit : G.neighborFinset s =
        G.neighborFinset s ∩ (VP ∩ B) ∪ G.neighborFinset s ∩ (B \ VP) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hzB := hbal.mem_right_of_adj_left hsA hadj
      by_cases hzVP : z ∈ VP
      · exact Or.inl ⟨hadj, hzVP, hzB⟩
      · exact Or.inr ⟨hadj, hzB, hzVP⟩
    have hdisj_s : Disjoint (G.neighborFinset s ∩ (VP ∩ B)) (G.neighborFinset s ∩ (B \ VP)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
    have hdeg_s := hdirac s
    rw [deg_eq_card_neighborFinset, hsplit, Finset.card_union_of_disjoint hdisj_s,
      ← hJ₁_card] at hdeg_s
    have hcast : ((#J₁ + #(G.neighborFinset s ∩ (B \ VP)) : ℕ) : ℝ) =
        (#J₁ : ℝ) + (#(G.neighborFinset s ∩ (B \ VP)) : ℝ) := by push_cast; rfl
    rw [hcast] at hdeg_s; linarith
  have hJ₂_ge : (1 / 2 + ε - ε / 100) * (n : ℝ) ≤ (#J₂ : ℝ) := by
    have htB : t ∈ B := by
      have htVP : t ∈ VP := hQ_supp ▸ List.mem_toFinset.mpr (Walk.end_mem_support Q)
      rcases Finset.mem_union.mp (hVP_part ▸ htVP) with htA | htB
      · exfalso
        have htB' : t ∈ B := by
          rw [← Q.getVert_length]
          exact (walk_getVert_bipartite_parity hbalR.symm Q hsA Q.length le_rfl).2 ⟨r - 1, by omega⟩
        exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbal.1.disjoint)
          (Finset.mem_inter.mp htA).2 htB'
      · exact (Finset.mem_inter.mp htB).2
    have hsplit : G.neighborFinset t =
        G.neighborFinset t ∩ (VP ∩ A) ∪ G.neighborFinset t ∩ (A \ VP) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hzA := hbal.mem_left_of_adj_right htB hadj.symm
      by_cases hzVP : z ∈ VP
      · exact Or.inl ⟨hadj, hzVP, hzA⟩
      · exact Or.inr ⟨hadj, hzA, hzVP⟩
    have hdisj_t : Disjoint (G.neighborFinset t ∩ (VP ∩ A)) (G.neighborFinset t ∩ (A \ VP)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
    have hdeg_t := hdirac t
    rw [deg_eq_card_neighborFinset, hsplit, Finset.card_union_of_disjoint hdisj_t,
      ← hJ₂_card] at hdeg_t
    have hcast : ((#J₂ + #(G.neighborFinset t ∩ (A \ VP)) : ℕ) : ℝ) =
        (#J₂ : ℝ) + (#(G.neighborFinset t ∩ (A \ VP)) : ℝ) := by push_cast; rfl
    rw [hcast] at hdeg_t; linarith
  have hinter_eq : J₁ ∩ J₂ = (Finset.range r).filter fun j ↦
      G.Adj s (Q.getVert (2 * j + 1)) ∧ G.Adj t (Q.getVert (2 * j)) := by
    ext j; simp only [J₁, J₂, Finset.mem_inter, Finset.mem_filter]; tauto
  have hreal_ui : (#(J₁ ∪ J₂) : ℝ) + (#(J₁ ∩ J₂) : ℝ) = (#J₁ : ℝ) + (#J₂ : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter J₁ J₂
  rw [hinter_eq] at hreal_ui
  have hunion_real : (#(J₁ ∪ J₂) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans ((Finset.card_range r).le.trans hr_le_n)
  exact ⟨by linarith, hpar⟩

/-- Case 2 (`m^2 ≤ 2 * #GoodPairs`): builds `Ω(ε n^3)` booster pairs from cross edges along
`P_{s, t}` for good endpoint pairs `(s, t)`. -/
private lemma case2_many_good_pairs {G R H : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {n : ℕ} {ε ξ : ℝ} (hε0 : 0 < ε)
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε)
    (hRG : R ≤ G) (hexp : IsBipartiteExpander R A B (1 / 10) n)
    (hR_edges : (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ))
    (hHR : H ≤ R) (hH_almost : IsAlmostTwoFactor H)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = maxAlmostTwoFactorPotential R)
    (hPbal : #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B))
    (hv_deg : deg H v < 2)
    (hP_spans : ∀ y : V, y ∈ P.support ↔ H.connectedComponentMk y = H.connectedComponentMk v)
    (hPR_max : IsStronglyMaximalPath R (P.map (SimpleGraph.Hom.ofLE hHR)))
    (hn100 : 100 ≤ n)
    (hlog : 10 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 2)
    {S : Finset V} {T : V → Finset V} (hSA : S ⊆ A)
    (hT_spec : ∀ s ∈ S, T s ⊆ B ∧
      ∀ t ∈ T s, ∃ (Q : R.Walk s t), Q.IsPath ∧ Q.support.toFinset = P.support.toFinset)
    (hgood_maj : (n / 10 + 1) ^ 2 ≤ 2 *
      #((S.biUnion fun s ↦ (T s).image fun t ↦ (s, t)).filter fun p ↦
        (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ) ≤ (ε / 100) * (n : ℝ) ∧
        (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ) ≤ (ε / 100) * (n : ℝ))) :
    ∃ B_R : Finset (Sym2 (Sym2 V)),
      (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 V, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
      (ε / 2000) * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧
      ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n := by
  classical
  have hP_len_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have hpart : P.support.toFinset ∩ A ∪ P.support.toFinset ∩ B = P.support.toFinset := by
      rw [← Finset.inter_union_distrib_left, hbal.2.1, Finset.inter_univ]
    have hdisj : Disjoint (P.support.toFinset ∩ A) (P.support.toFinset ∩ B) :=
      (Finset.disjoint_coe.mp hbal.1.disjoint).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hP_ne0 : P.length ≠ 0 := by
      intro h0
      have h1 : #P.support.toFinset = 1 := by
        rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support, h0]
      have h2 : #(P.support.toFinset ∩ A) + #(P.support.toFinset ∩ B) = 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart, h1]
      omega
    have hP_eq1 : P.length = 1 := by omega
    have hcard_P : #P.support.toFinset = 2 := by
      rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]; omega
    have hcard_A : #(P.support.toFinset ∩ A) = 1 := by
      have : #(P.support.toFinset ∩ A) + #(P.support.toFinset ∩ B) = 2 := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart, hcard_P]
      omega
    have hexp_A := hexp.1 (P.support.toFinset ∩ A) Finset.inter_subset_right (by
      rw [hcard_A]; push_cast; linarith [show (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn100])
    have hnot_sub : ¬ extNeighbors R (P.support.toFinset ∩ A) ⊆ P.support.toFinset := by
      intro hsub
      have hsubB : extNeighbors R (P.support.toFinset ∩ A) ⊆ P.support.toFinset ∩ B := fun y hy ↦ by
        obtain ⟨_, x, hx, hadj⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_inter.mpr
          ⟨hsub hy, hbal.mem_right_of_adj_left (Finset.mem_inter.mp hx).2 (hRG hadj)⟩
      have := Finset.card_le_card hsubB; omega
    obtain ⟨z, hz_ext, hz_notP⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨_, x, hx, hadj_xz⟩ := Finset.mem_filter.mp hz_ext
    have hx_supp : x ∈ P.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
    have hz_notPR : z ∉ (P.map (SimpleGraph.Hom.ofLE hHR)).support.toFinset := by
      simpa using hz_notP
    have hadj_R : R.Adj x z := hadj_xz
    cases hP_eq : P with
    | nil => simp [hP_eq] at hP_eq1
    | @cons _ w _ hadj_uw P' =>
      cases hP'_eq : P' with
      | nil =>
        have hx_uv : x = u ∨ x = v := by simpa [hP_eq, hP'_eq] using hx_supp
        rcases hx_uv with rfl | rfl
        · exact hPR_max.2.2 v x (P.map (SimpleGraph.Hom.ofLE hHR)).reverse
            (.rev (.refl _ hPR_max.1)) z hz_notPR hadj_R
        · exact hPR_max.2.2 u x (P.map (SimpleGraph.Hom.ofLE hHR))
            (.refl _ hPR_max.1) z hz_notPR hadj_R
      | cons _ _ => rw [hP_eq, hP'_eq, Walk.length_cons, Walk.length_cons] at hP_eq1; omega
  let VP := P.support.toFinset
  let GoodPairs := (S.biUnion fun s ↦ (T s).image fun t ↦ (s, t)).filter fun p ↦
    (#(G.neighborFinset p.1 ∩ (B \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ) ∧
    (#(G.neighborFinset p.2 ∩ (A \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ)
  have hGood_prop : ∀ p : GoodPairs, p.1.1 ∈ A ∧ p.1.2 ∈ B ∧
      (#(G.neighborFinset p.1.1 ∩ (B \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ) ∧
      (#(G.neighborFinset p.1.2 ∩ (A \ VP)) : ℝ) ≤ (ε / 100) * (n : ℝ) ∧
      ∃ (Q : R.Walk p.1.1 p.1.2), Q.IsPath ∧ Q.support.toFinset = VP := by
    intro p; obtain ⟨hpP, hgl, hgr⟩ := Finset.mem_filter.mp p.2
    rw [Finset.mem_biUnion] at hpP
    obtain ⟨s, hsS, hp_im⟩ := hpP
    obtain ⟨t, htT, hp_eq⟩ := Finset.mem_image.mp hp_im
    have hs_eq : p.1.1 = s := congrArg Prod.fst hp_eq.symm
    have ht_eq : p.1.2 = t := congrArg Prod.snd hp_eq.symm
    obtain ⟨Q, hQ, hQ_supp⟩ := (hT_spec s hsS).2 t htT
    exact ⟨hs_eq ▸ hSA hsS, ht_eq ▸ (hT_spec s hsS).1 htT, hgl, hgr,
      hs_eq.symm ▸ ht_eq.symm ▸ Q, by subst hs_eq ht_eq; exact hQ,
      by subst hs_eq ht_eq; exact hQ_supp⟩
  let Qof : ∀ p : GoodPairs, R.Walk p.1.1 p.1.2 := fun p ↦ (hGood_prop p).2.2.2.2.choose
  have hQ_path : ∀ p : GoodPairs, (Qof p).IsPath := fun p ↦ (hGood_prop p).2.2.2.2.choose_spec.1
  have hQ_supp : ∀ p : GoodPairs, (Qof p).support.toFinset = VP :=
    fun p ↦ (hGood_prop p).2.2.2.2.choose_spec.2
  have hQ_len : ∀ p : GoodPairs, 2 ≤ (Qof p).length := by
    intro p
    have h1 : #(Qof p).support.toFinset = (Qof p).length + 1 := by
      rw [List.toFinset_card_of_nodup (hQ_path p).support_nodup, Walk.length_support]
    have h2 : #VP = P.length + 1 := by
      rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
    rw [hQ_supp p, h2] at h1; omega
  let r : ℕ := #(VP ∩ A)
  let J_good : GoodPairs → Finset ℕ := fun p ↦
    (Finset.range r).filter fun j ↦
      G.Adj p.1.1 ((Qof p).getVert (2 * j + 1)) ∧ G.Adj p.1.2 ((Qof p).getVert (2 * j))
  have hJ_spec : ∀ p : GoodPairs,
      2 * (ε - ε / 100) * (n : ℝ) ≤ (#(J_good p) : ℝ) ∧
      ∀ j ∈ J_good p, 2 * j < (Qof p).length ∧
        (Qof p).getVert (2 * j) ∈ VP ∩ A ∧ (Qof p).getVert (2 * j + 1) ∈ VP ∩ B := by
    intro p; obtain ⟨hsA, _, hgl, hgr, _⟩ := hGood_prop p
    obtain ⟨hcard_ge, hpar⟩ := good_pair_cross_indices_card hbal hdirac hRG hPbal hsA
      (hQ_path p) (hQ_supp p) hgl hgr
    exact ⟨hcard_ge, fun j hj ↦ hpar j (Finset.mem_filter.mp hj).1⟩
  let CandTuples : Finset (GoodPairs × ℕ) :=
    (Finset.univ : Finset GoodPairs).biUnion fun p ↦ (J_good p).image fun j ↦ (p, j)
  let e₁ : GoodPairs × ℕ → Sym2 V := fun x ↦ s(x.1.1.1, (Qof x.1).getVert (2 * x.2 + 1))
  let e₂ : GoodPairs × ℕ → Sym2 V := fun x ↦ s(x.1.1.2, (Qof x.1).getVert (2 * x.2))
  let pairOf : GoodPairs × ℕ → Sym2 (Sym2 V) := fun x ↦ s(e₁ x, e₂ x)
  have he₁_fiber_le : ∀ e : Sym2 V, #(CandTuples.filter fun x ↦ e₁ x = e) ≤ n := by
    intro e
    refine (Finset.card_le_card_of_injOn (f := fun x : GoodPairs × ℕ ↦ x.1.1.2)
      (fun x _ ↦ (hGood_prop x.1).2.1) ?_).trans hbal.2.2.2.le
    intro x₁ hx₁ x₂ hx₂ hBeq
    obtain ⟨hx₁C, he₁_1⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂C, he₁_2⟩ := Finset.mem_filter.mp hx₂
    rw [Finset.mem_biUnion] at hx₁C hx₂C
    obtain ⟨p₁, _, hx₁_im⟩ := hx₁C
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁_im
    obtain ⟨p₂, _, hx₂_im⟩ := hx₂C
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂_im
    obtain ⟨hAeq, _⟩ := bipartite_edge_uniqueness hbal (hGood_prop p₁).1
      (Finset.mem_inter.mp ((hJ_spec p₂).2 j₂ hj₂).2.2).2 (he₁_1.trans he₁_2.symm)
    have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hAeq hBeq)
    subst hp_eq
    have hget_eq : (Qof p₁).getVert (2 * j₁ + 1) = (Qof p₁).getVert (2 * j₂ + 1) := by
      have h1 := he₁_1.trans he₁_2.symm; dsimp only [e₁] at h1; rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hj_eq : 2 * j₁ + 1 = 2 * j₂ + 1 := (hQ_path p₁).getVert_injOn
      (show 2 * j₁ + 1 ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₁ hj₁).1; omega)
      (show 2 * j₂ + 1 ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₂ hj₂).1; omega) hget_eq
    exact Prod.ext rfl (by omega)
  have he₂_fiber_le : ∀ e : Sym2 V, #(CandTuples.filter fun x ↦ e₂ x = e) ≤ n := by
    intro e
    refine (Finset.card_le_card_of_injOn (f := fun x : GoodPairs × ℕ ↦ x.1.1.1)
      (fun x _ ↦ (hGood_prop x.1).1) ?_).trans hbal.2.2.1.le
    intro x₁ hx₁ x₂ hx₂ hAeq
    obtain ⟨hx₁C, he₂_1⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂C, he₂_2⟩ := Finset.mem_filter.mp hx₂
    rw [Finset.mem_biUnion] at hx₁C hx₂C
    obtain ⟨p₁, _, hx₁_im⟩ := hx₁C
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁_im
    obtain ⟨p₂, _, hx₂_im⟩ := hx₂C
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂_im
    obtain ⟨_, hBeq⟩ := bipartite_edge_uniqueness hbal
      (Finset.mem_inter.mp ((hJ_spec p₁).2 j₁ hj₁).2.1).2 (hGood_prop p₂).2.1
      ((Sym2.eq_swap.trans he₂_1).trans (he₂_2.symm.trans Sym2.eq_swap))
    have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hAeq hBeq)
    subst hp_eq
    have hget_eq : (Qof p₁).getVert (2 * j₁) = (Qof p₁).getVert (2 * j₂) := by
      have h1 := he₂_1.trans he₂_2.symm; dsimp only [e₂] at h1; rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hj_eq : 2 * j₁ = 2 * j₂ := (hQ_path p₁).getVert_injOn
      (show 2 * j₁ ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₁ hj₁).1; omega)
      (show 2 * j₂ ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₂ hj₂).1; omega) hget_eq
    exact Prod.ext rfl (by omega)
  let ValidTuples := CandTuples.filter fun x ↦ e₁ x ∉ edgeFin R ∧ e₂ x ∉ edgeFin R
  have hValid_real_ge : (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 3 ≤ (#ValidTuples : ℝ) := by
    have hCand_card : #CandTuples = ∑ p : GoodPairs, #(J_good p) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun p _ ↦
          Finset.card_image_of_injective _ fun j₁ j₂ h ↦ (Prod.mk.inj h).2
      · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx₂
        exact hne (Prod.mk.inj h).1.symm
    have hCand_real : (1 / 100) * (ε - ε / 100) * (n : ℝ) ^ 3 ≤ (#CandTuples : ℝ) := by
      rw [hCand_card]
      have hsum : (#GoodPairs : ℝ) * (2 * (ε - ε / 100) * (n : ℝ)) ≤
          ((∑ p : GoodPairs, #(J_good p) : ℕ) : ℝ) := by
        calc (#GoodPairs : ℝ) * (2 * (ε - ε / 100) * (n : ℝ))
            = ∑ _p : GoodPairs, 2 * (ε - ε / 100) * (n : ℝ) := by simp
          _ ≤ ∑ p : GoodPairs, (#(J_good p) : ℝ) := Finset.sum_le_sum fun p _ ↦ (hJ_spec p).1
          _ ≤ ((∑ p : GoodPairs, #(J_good p) : ℕ) : ℝ) := by exact_mod_cast le_rfl
      have hm_ge : (n : ℝ) / 10 ≤ ((n / 10 + 1 : ℕ) : ℝ) := by
        have h2 : (n : ℝ) < 10 * ((n / 10 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n < 10 * (n / 10 + 1))
        linarith
      have hGood_ge : ((n / 10 + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ (#GoodPairs : ℝ) := by
        have h1 : (((n / 10 + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * (#GoodPairs : ℝ) := by exact_mod_cast hgood_maj
        rw [Nat.cast_pow] at h1; linarith
      have hε_sub : 0 < ε - ε / 100 := by linarith
      calc (1 / 100) * (ε - ε / 100) * (n : ℝ) ^ 3
          = (((n : ℝ) / 10) ^ 2 / 2) * (2 * (ε - ε / 100) * (n : ℝ)) := by ring
        _ ≤ (#GoodPairs : ℝ) * (2 * (ε - ε / 100) * (n : ℝ)) := by
              gcongr
              exact (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hm_ge) (by norm_num)).trans
                hGood_ge
        _ ≤ ((∑ p : GoodPairs, #(J_good p) : ℕ) : ℝ) := hsum
    have hbad1_le : #(CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) ≤ edgeCount R * n := by
      have hsub : (CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) ⊆
          (edgeFin R).biUnion fun e ↦ CandTuples.filter fun x ↦ e₁ x = e := fun x hx ↦ by
        obtain ⟨hxC, heR⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_biUnion.mpr ⟨e₁ x, heR, Finset.mem_filter.mpr ⟨hxC, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun e _ ↦ he₁_fiber_le e).trans (by simp [edgeCount])))
    have hbad2_le : #(CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) ≤ edgeCount R * n := by
      have hsub : (CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) ⊆
          (edgeFin R).biUnion fun e ↦ CandTuples.filter fun x ↦ e₂ x = e := fun x hx ↦ by
        obtain ⟨hxC, heR⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_biUnion.mpr ⟨e₂ x, heR, Finset.mem_filter.mpr ⟨hxC, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun e _ ↦ he₂_fiber_le e).trans (by simp [edgeCount])))
    have hCand_split : #CandTuples ≤ #ValidTuples +
        #(CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) +
        #(CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) := by
      have hsub : CandTuples ⊆ ValidTuples ∪
          (CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) ∪
          (CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) := fun x hx ↦ by
        by_cases h1 : e₁ x ∈ edgeFin R
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1⟩))
        · by_cases h2 : e₂ x ∈ edgeFin R
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, h1, h2⟩))
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hlog3 : 10 * ξ * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 3 := by
      calc 10 * ξ * (n : ℝ) ^ 2 * Real.log (n : ℝ)
          = (10 * ξ * (n : ℝ) * Real.log (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ ((1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 2) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 3 := by ring
    have hR2_le : 2 * ((edgeCount R : ℝ) * (n : ℝ)) ≤
        (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 3 := by
      calc 2 * ((edgeCount R : ℝ) * (n : ℝ))
          ≤ 2 * ((5 * ξ * (n : ℝ) * Real.log (n : ℝ)) * (n : ℝ)) := by gcongr
        _ = 10 * ξ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
        _ ≤ _ := hlog3
    have hsplit_real : (#CandTuples : ℝ) ≤ (#ValidTuples : ℝ) +
        ((edgeCount R : ℝ) * (n : ℝ)) + ((edgeCount R : ℝ) * (n : ℝ)) := by
      have h1 : (#CandTuples : ℝ) ≤ (#ValidTuples : ℝ) +
          (#(CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) : ℝ) +
          (#(CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) : ℝ) := by exact_mod_cast hCand_split
      have h2 : (#(CandTuples.filter fun x ↦ e₁ x ∈ edgeFin R) : ℝ) ≤
          (edgeCount R : ℝ) * (n : ℝ) := by exact_mod_cast hbad1_le
      have h3 : (#(CandTuples.filter fun x ↦ e₂ x ∈ edgeFin R) : ℝ) ≤
          (edgeCount R : ℝ) * (n : ℝ) := by exact_mod_cast hbad2_le
      linarith
    linarith
  let B_R := ValidTuples.image pairOf
  refine ⟨B_R, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨q, j⟩, hxV, rfl⟩ := Finset.mem_image.mp (hp : p ∈ ValidTuples.image pairOf)
    obtain ⟨hxC, he₁R, he₂R⟩ := Finset.mem_filter.mp hxV
    rw [Finset.mem_biUnion] at hxC
    obtain ⟨q', _, hq'_im⟩ := hxC
    obtain ⟨j', hj', heq_qj⟩ := Finset.mem_image.mp hq'_im
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_qj.symm
    obtain ⟨hadj1, hadj2⟩ := (Finset.mem_filter.mp hj').2
    obtain ⟨hi_lt, _⟩ := (hJ_spec q).2 j hj'
    have hne : e₁ (q, j) ≠ e₂ (q, j) := by
      intro heq
      obtain ⟨hsq, hget1⟩ := bipartite_edge_uniqueness hbal (hGood_prop q).1 (hGood_prop q).2.1
        (heq.trans Sym2.eq_swap :
          s(q.1.1, (Qof q).getVert (2 * j + 1)) = s((Qof q).getVert (2 * j), q.1.2))
      have hj0 : 2 * j = 0 := (hQ_path q).getVert_injOn (show 2 * j ≤ (Qof q).length by omega)
        (Nat.zero_le _) (hsq.symm.trans (Qof q).getVert_zero.symm)
      have hlen1 : 1 = (Qof q).length := (hQ_path q).getVert_injOn
        (show 1 ≤ (Qof q).length by have := hQ_len q; omega) (le_rfl : (Qof q).length ≤ _)
        ((by simpa [hj0] using hget1 : (Qof q).getVert 1 = q.1.2).trans (Qof q).getVert_length.symm)
      have := hQ_len q; omega
    exact ⟨e₁ (q, j), e₂ (q, j), rfl, booster_of_path_cross_edges hHR hH_almost hP hPlen
      hv_deg hP_spans (hQ_path q) (hQ_len q) (hQ_supp q) hi_lt
      (mem_edgeFin_iff.mpr hadj1) (mem_edgeFin_iff.mpr hadj2) he₁R he₂R hne⟩
  · have hpair_fiber : ∀ p : Sym2 (Sym2 V), #(ValidTuples.filter fun x ↦ pairOf x = p) ≤ 2 := by
      intro p; induction p using Sym2.ind with
      | _ f₁ f₂ =>
        have hsub : (ValidTuples.filter fun x ↦ pairOf x = s(f₁, f₂)) ⊆
            (ValidTuples.filter fun x ↦ e₁ x = f₁ ∧ e₂ x = f₂) ∪
            (ValidTuples.filter fun x ↦ e₁ x = f₂ ∧ e₂ x = f₁) := fun x hx ↦ by
          obtain ⟨hxV, hpeq⟩ := Finset.mem_filter.mp hx
          dsimp only [pairOf] at hpeq; rw [Sym2.eq_iff] at hpeq
          rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxV, h1, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxV, h1, h2⟩)
        have hle1 : ∀ g₁ g₂ : Sym2 V, #(ValidTuples.filter fun x ↦ e₁ x = g₁ ∧ e₂ x = g₂) ≤ 1 := by
          intro g₁ g₂; refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
          obtain ⟨hx₁V, he₁_1, he₂_1⟩ := Finset.mem_filter.mp hx₁
          obtain ⟨hx₂V, he₁_2, he₂_2⟩ := Finset.mem_filter.mp hx₂
          have hx₁C := (Finset.mem_filter.mp hx₁V).1; have hx₂C := (Finset.mem_filter.mp hx₂V).1
          rw [Finset.mem_biUnion] at hx₁C hx₂C
          obtain ⟨p₁, _, hx₁_im⟩ := hx₁C; obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁_im
          obtain ⟨p₂, _, hx₂_im⟩ := hx₂C; obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂_im
          obtain ⟨hAeq, _⟩ := bipartite_edge_uniqueness hbal (hGood_prop p₁).1
            (Finset.mem_inter.mp ((hJ_spec p₂).2 j₂ hj₂).2.2).2 (he₁_1.trans he₁_2.symm)
          obtain ⟨_, hBeq⟩ := bipartite_edge_uniqueness hbal
            (Finset.mem_inter.mp ((hJ_spec p₁).2 j₁ hj₁).2.1).2 (hGood_prop p₂).2.1
            ((Sym2.eq_swap.trans he₂_1).trans (he₂_2.symm.trans Sym2.eq_swap))
          have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hAeq hBeq)
          subst hp_eq
          have hget_eq : (Qof p₁).getVert (2 * j₁) = (Qof p₁).getVert (2 * j₂) := by
            have h1 := he₂_1.trans he₂_2.symm; dsimp only [e₂] at h1; rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
          have hj_eq : 2 * j₁ = 2 * j₂ := (hQ_path p₁).getVert_injOn
            (show 2 * j₁ ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₁ hj₁).1; omega)
            (show 2 * j₂ ≤ (Qof p₁).length by have := ((hJ_spec p₁).2 j₂ hj₂).1; omega) hget_eq
          exact Prod.ext rfl (by omega)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (hle1 f₁ f₂) (hle1 f₂ f₁)))
    have hValid_le_2B : #ValidTuples ≤ 2 * #B_R := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := pairOf) (s := ValidTuples) (t := B_R)
        (fun x hx ↦ Finset.mem_image_of_mem pairOf hx)
      calc #ValidTuples = ∑ p ∈ B_R, #(ValidTuples.filter fun x ↦ pairOf x = p) := hfib
        _ ≤ ∑ _p ∈ B_R, 2 := Finset.sum_le_sum fun p _ ↦ hpair_fiber p
        _ = 2 * #B_R := by simp [mul_comm]
    have hValid_real_le : (#ValidTuples : ℝ) ≤ 2 * (#B_R : ℝ) := by exact_mod_cast hValid_le_2B
    have hconst_le : (ε / 2000) * (n : ℝ) ^ 3 ≤ ((1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 3) / 2 := by
      nlinarith [pow_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) 3]
    linarith
  · intro e _
    have hsub : B_R.filter (fun p ↦ e ∈ p) ⊆ ((CandTuples.filter fun x ↦ e₁ x = e) ∪
        (CandTuples.filter fun x ↦ e₂ x = e)).image pairOf := fun p hp ↦ by
      obtain ⟨hpB, hep⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hpB
      dsimp only [pairOf] at hep; rw [Sym2.mem_iff] at hep
      rcases hep with rfl | rfl
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxV).1, rfl⟩), rfl⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxV).1, rfl⟩), rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add (he₁_fiber_le e)
        (he₂_fiber_le e)).trans (by omega))))

end CaseTwo

/-! ### 5. Main Theorem: Lemma 3.18 -/

section MainTheorem

/-- **Lemma 3.18**:
There exists a universal constant `c > 0` such that for any `ε > 0` (generalizing `ε ∈ (0, 1)`)
and `ξ > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, every balanced bipartite graph `G`
on `(A, B)` of part size `n` with `δ(G) ≥ (1/2 + ε) n` and every good `(n/10, 2)`-expander
`R ≤ G` admits a family `ℬ_R` of at least `c ε n^3` unordered booster pairs in which every edge
`e ∈ E(G)` participates in at most `2n` pairs. -/
theorem many_boosters :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε ξ : ℝ}, 0 < ε → 0 < ξ →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
        {G R : SimpleGraph V} {A B : Finset V} {n : ℕ},
        N₀ ≤ n → IsBalancedBipartite G A B n → HasBipartiteDiracMargin G n ε →
        IsGoodExpander G R A B (1 / 10) ξ n →
        ∃ B_R : Finset (Sym2 (Sym2 V)),
          (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 V, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
          (c * ε) * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧
          ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n := by
  refine ⟨1 / 2000, by norm_num, fun {ε ξ} hε0 hξ ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := five_xi_mul_log_le hξ (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨N₂, hN₂⟩ := five_xi_mul_log_le hξ (by linarith : (0 : ℝ) < (1 / 400) * (ε - ε / 100))
  refine ⟨max 100 (max N₁ N₂), fun {V} _ _ {G R A B n} hn hbal hdirac hexp_good ↦ ?_⟩
  classical
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hlog₁ : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 100) * (n : ℝ) ^ 2 :=
    hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hlog₂ : 10 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 200) * (ε - ε / 100) * (n : ℝ) ^ 2 := by
    have h := hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)); linarith
  obtain ⟨hRG, hR_conn, hR_notHam, hR_exp, hL_pos, hR_edges⟩ := hexp_good
  have hbalR : IsBalancedBipartite R A B n :=
    ⟨⟨hbal.1.disjoint, fun {_ _} hadj ↦ hbal.1.mem_of_adj (hRG hadj)⟩, hbal.2⟩
  obtain ⟨H, hHR, u, v, P, hH_almost, _, hP, hPlen, hPbal, hPR_max⟩ :=
    exists_max_almostTwoFactor_path hbalR (by omega) hR_conn hR_notHam hL_pos
  obtain ⟨hv_deg, hP_spans⟩ := almostTwoFactor_stronglyMaximal_path_props hHR hH_almost P hP
    (hPlen ▸ hL_pos) hPR_max
  obtain ⟨S₀, T₀, hS₀A, hS₀_gt, hT₀_spec⟩ := bipartite_posa_rotation_left
    hRG hR_conn hbal hR_exp (by norm_num) (by omega) (by simpa using hPbal) hPR_max
  let m : ℕ := n / 10 + 1
  have hm_le_S₀ : m ≤ #S₀ := by
    have : n < 10 * #S₀ := by exact_mod_cast (by linarith : (n : ℝ) < 10 * (#S₀ : ℝ))
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le_S₀
  have hSA : S ⊆ A := hS_sub.trans hS₀A
  have hex_T : ∀ s : S, ∃ Ts : Finset V, Ts ⊆ T₀ s.1 ∧ #Ts = m := fun s ↦ by
    have hTs_gt := (hT₀_spec s.1 (hS_sub s.2)).2.1
    have : n < 10 * #(T₀ s.1) := by exact_mod_cast (by linarith : (n : ℝ) < 10 * (#(T₀ s.1) : ℝ))
    exact Finset.exists_subset_card_eq (by omega)
  let T : V → Finset V := fun s ↦ if hs : s ∈ S then (hex_T ⟨s, hs⟩).choose else ∅
  have hT_spec : ∀ s ∈ S, T s ⊆ B ∧ #(T s) = m ∧
      ∀ t ∈ T s, ∃ (Q : R.Walk s t),
        Q.support.toFinset = P.support.toFinset ∧ IsStronglyMaximalPath R Q := by
    intro s hsS
    have hTs_sub : T s ⊆ T₀ s := by
      simp only [T, dite_eq_left hsS]; exact (hex_T ⟨s, hsS⟩).choose_spec.1
    have hTs_card : #(T s) = m := by
      simp only [T, dite_eq_left hsS]; exact (hex_T ⟨s, hsS⟩).choose_spec.2
    refine ⟨hTs_sub.trans (hT₀_spec s (hS_sub hsS)).1, hTs_card, fun t htT ↦ ?_⟩
    obtain ⟨_, Q, hQ_supp, hQ_max⟩ := (hT₀_spec s (hS_sub hsS)).2.2 t (hTs_sub htT)
    exact ⟨Q, by simpa using hQ_supp, hQ_max⟩
  let Pairs := S.biUnion fun s ↦ (T s).image fun t ↦ (s, t)
  have hPairs_card : #Pairs = m ^ 2 := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ s ∈ S, #((T s).image fun t ↦ (s, t)) = m := fun s hsS ↦ by
        rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ (Prod.mk.inj h).2), (hT_spec s hsS).2.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS_card, smul_eq_mul, sq]
    · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp₂; exact hne (Prod.mk.inj h).1.symm
  let BadPairs := Pairs.filter fun p ↦
    (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ) ∨
    (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ)
  let GoodPairs := Pairs.filter fun p ↦
    (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ) ≤ (ε / 100) * (n : ℝ) ∧
    (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ) ≤ (ε / 100) * (n : ℝ)
  have hBG_sum : #BadPairs + #GoodPairs = m ^ 2 := by
    rw [← hPairs_card, ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro p hb hg
      have h1 := (Finset.mem_filter.mp hb).2; have h2 := (Finset.mem_filter.mp hg).2
      rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2])]
    congr 1; ext p; simp only [BadPairs, GoodPairs, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    by_cases h1 : (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.1 ∩ (B \ P.support.toFinset)) : ℝ)
    · exact Or.inl ⟨hp, Or.inl h1⟩
    · by_cases h2 : (ε / 100) * (n : ℝ) < (#(G.neighborFinset p.2 ∩ (A \ P.support.toFinset)) : ℝ)
      · exact Or.inl ⟨hp, Or.inr h2⟩
      · push Not at h1 h2; exact Or.inr ⟨hp, h1, h2⟩
  by_cases hbad_case : m ^ 2 ≤ 2 * #BadPairs
  · obtain ⟨B_R, hB1, hB2, hB3⟩ := case1_many_bad_pairs hε0 hbal hdirac hR_edges hHR hH_almost
      hP hPlen hv_deg hP_spans hn100 hlog₁ hSA hS_card hT_spec hbad_case
    exact ⟨B_R, hB1, le_of_eq_of_le (by ring) hB2, hB3⟩
  · obtain ⟨B_R, hB1, hB2, hB3⟩ := case2_many_good_pairs hε0 hbal hdirac hRG hR_exp hR_edges
      hHR hH_almost hP hPlen hPbal hv_deg hP_spans hPR_max hn100 hlog₂ hSA
      (fun s hsS ↦ ⟨(hT_spec s hsS).1, fun t htT ↦
        let ⟨Q, hQs, hQm⟩ := (hT_spec s hsS).2.2 t htT; ⟨Q, hQm.1, hQs⟩⟩)
      (by dsimp only [m, GoodPairs, Pairs] at hBG_sum hbad_case; omega)
    exact ⟨B_R, hB1, le_of_eq_of_le (by ring) hB2, hB3⟩

end MainTheorem

end Papers.arxiv_2606_11992

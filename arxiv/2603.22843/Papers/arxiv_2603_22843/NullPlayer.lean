module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22843.Defs
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null Players in MCST-Saving Games and 0–1 Shapley Lower Bounds

This module formalizes Section 3 (`main.tex:619-833`) of Jimbo–Matsui (`arXiv:2603.22843`).

## Main results

* `Papers.arxiv_2603_22843.theorem_null_player`: **Theorem 3.1** (`Theorem:Null-Player`,
  `main.tex:629-643`) — four-way equivalence characterizing null players in an MCST-saving game.
* `Papers.arxiv_2603_22843.coopShapleyValue_deleteNullPlayer`: deleting a null player preserves
  the Shapley values of all remaining players (`main.tex:750-759`).
* `Papers.arxiv_2603_22843.cor_shapley_lb`: **Corollary 3.2** (`Cor:ShapleyLB`,
  `main.tex:787-802`) — four-way characterization of non-null players in simple MCST-saving games
  including the explicit `1 / (n * (n - 1))` Shapley value lower bound.
-/

public section

namespace Papers.arxiv_2603_22843

open Cslib.GameTheory SimpleGraph

/-! ### Theorem 3.1: Characterization of null players in MCST-saving games -/

private theorem null_player_of_weight_cond {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {i : N}
    (hw : ∀ j : N, j ≠ i →
      w s(none, some i) ≤ w s(some i, some j) ∧ w s(none, some j) ≤ w s(some i, some j)) :
    IsNullPlayer (mcstSavingGame w) i := by
  intro S hi
  rw [mcstSavingGame_val_eq, mcstSavingGame_val_eq, Finset.sum_insert hi]
  suffices hcost : mcstCost w (insert i S) = mcstCost w S + w s(none, some i) by linarith
  obtain ⟨T_S, hMST_S, hEq_S⟩ := exists_isMST_coalition w S
  let T_ext := extendTreeWithLeaf i T_S
  obtain ⟨hTree_ext, hSum_ext⟩ := extendTreeWithLeaf_isTree_and_weight w hi hMST_S.1.2
  suffices hMST_ext : IsMST (⊤ : SimpleGraph (CoalitionVert (insert i S)))
      (coalitionWeight w (insert i S)) T_ext by
    rw [mcstCost_eq_of_isMST hMST_ext, hSum_ext, hEq_S]
  refine isMST_of_cycle_property ⟨le_top, hTree_ext⟩ ?_
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  let vi : CoalitionVert (insert i S) := some ⟨i, Finset.mem_insert_self i S⟩
  let embHom : T_S →g T_ext := extendTreeWithLeafHom i T_S
  have hembHom_apply : ∀ x : CoalitionVert S, embHom x = emb x := fun x =>
    extendTreeWithLeafHom_apply i T_S x
  have hne_vi : ∀ x : CoalitionVert S, emb x ≠ vi := by
    rintro (_ | ⟨k, hk⟩) h
    · exact absurd h (by simp [emb, vi])
    · rw [coalitionSubsetEmb_some] at h
      have hki : k = i := congrArg Subtype.val (Option.some.inj h)
      exact hi (hki ▸ hk)
  have hextract : ∀ x : CoalitionVert (insert i S), x ≠ vi →
      ∃ x₀ : CoalitionVert S, emb x₀ = x := by
    rintro (_ | ⟨k, hk⟩) hne'
    · exact ⟨none, coalitionSubsetEmb_none _⟩
    · rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact absurd rfl hne'
      · exact ⟨some ⟨k, hkS⟩, coalitionSubsetEmb_some _ _⟩
  have hadj_vi_none : T_ext.Adj vi none := extendTreeWithLeaf_adj_root_leaf i T_S
  have hvi_case : ∀ (v : CoalitionVert (insert i S)), vi ≠ v → s(vi, v) ∉ T_ext.edgeSet →
      ∀ {p : T_ext.Walk vi v}, p.IsPath → ∀ {f : Sym2 (CoalitionVert (insert i S))},
        f ∈ p.edges →
          coalitionWeight w (insert i S) f ≤ coalitionWeight w (insert i S) s(vi, v) := by
    intro v hne hnotMem p hp f hf
    have hv_ne_none : v ≠ none := by
      rintro rfl
      exact hnotMem (T_ext.mem_edgeSet.mpr hadj_vi_none)
    obtain ⟨v₀, rfl⟩ := hextract v hne.symm
    cases v₀ with
    | none => exact absurd (coalitionSubsetEmb_none _) hv_ne_none
    | some jx =>
      have hji : jx.1 ≠ i := fun h => hi (h ▸ jx.2)
      obtain ⟨hwi, hwj⟩ := hw jx.1 hji
      obtain ⟨p₀, hp₀⟩ := hMST_S.1.2.connected.exists_isPath none (some jx)
      let p_tail : T_ext.Walk none (emb (some jx)) :=
        (p₀.map embHom).copy (by rw [hembHom_apply, coalitionSubsetEmb_none]) (hembHom_apply _)
      have hp_tail_path : p_tail.IsPath :=
        Walk.IsPath.mk' (by
          rw [Walk.support_copy]
          exact (hp₀.map (by
            intro a b hab
            rw [hembHom_apply, hembHom_apply] at hab
            exact emb.injective hab)).support_nodup)
      have hvi_not_supp : vi ∉ p_tail.support := by
        intro hm
        have hsupp : p_tail.support = p₀.support.map emb := by
          rw [Walk.support_copy, Walk.support_map]
          exact List.map_congr_left fun x _ => hembHom_apply x
        rw [hsupp] at hm
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
        exact hne_vi x hx
      let p' : T_ext.Walk vi (emb (some jx)) := Walk.cons hadj_vi_none p_tail
      have hp'_path : p'.IsPath := Walk.IsPath.cons hp_tail_path hvi_not_supp
      have hp_eq : p = p' := by
        obtain ⟨_, _, huniq⟩ := (isTree_iff_existsUnique_path.mp hTree_ext).2 vi (emb (some jx))
        exact (huniq p hp).trans (huniq p' hp'_path).symm
      rw [hp_eq, Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf_tail
      · simp only [coalitionWeight_mk, coalitionEmb_none, coalitionEmb_some, vi, emb,
          coalitionSubsetEmb_some]
        rw [Sym2.eq_swap (a := some i)]
        exact hwi
      · have htail_edges : p_tail.edges = p₀.edges.map (Sym2.map emb) := by
          rw [Walk.edges_copy, Walk.edges_map]
          refine List.map_congr_left fun e _ => ?_
          induction e using Sym2.ind with | _ a b => simp [hembHom_apply]
        rw [htail_edges] at hf_tail
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf_tail
        have hwf₀ : coalitionWeight w S f₀ ≤ w s(none, some jx.1) := by
          by_cases hmem : s(none, some jx) ∈ T_S.edgeSet
          · have hadj_rj : T_S.Adj none (some jx) := T_S.mem_edgeSet.mp hmem
            let p_edge : T_S.Walk none (some jx) := Walk.cons hadj_rj Walk.nil
            have hp_edge : p_edge.IsPath :=
              Walk.IsPath.cons Walk.IsPath.nil (by simp)
            have hp₀_eq : p₀ = p_edge := by
              obtain ⟨_, _, huniq⟩ :=
                (isTree_iff_existsUnique_path.mp hMST_S.1.2).2 none (some jx)
              exact (huniq p₀ hp₀).trans (huniq p_edge hp_edge).symm
            rw [hp₀_eq] at hf₀
            simp only [p_edge, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf₀
            rw [hf₀, coalitionWeight_mk, coalitionEmb_none, coalitionEmb_some]
          · have hcyc := isMST_cycle_property hMST_S (by simp : (none : CoalitionVert S) ≠ some jx)
              hmem hp₀ hf₀
            simpa [coalitionWeight_mk] using hcyc
        have hwf_eq :
            coalitionWeight w (insert i S) (Sym2.map emb f₀) = coalitionWeight w S f₀ := by
          induction f₀ using Sym2.ind with
          | _ a b => cases a <;> cases b <;> simp [coalitionWeight_mk, emb]
        rw [hwf_eq]
        simpa [coalitionWeight_mk, vi, emb] using hwf₀.trans hwj
  intro u v huv hnotMem p hp f hf
  by_cases hu : u = vi
  · subst hu
    exact hvi_case v huv hnotMem hp hf
  · by_cases hv : v = vi
    · subst hv
      have hnotMem' : s(vi, u) ∉ T_ext.edgeSet := by rwa [Sym2.eq_swap]
      have hf' : f ∈ p.reverse.edges := by
        rw [Walk.edges_reverse]
        exact List.mem_reverse.mpr hf
      have hres := hvi_case u huv.symm hnotMem' hp.reverse hf'
      simpa [coalitionWeight_mk, Sym2.eq_swap] using hres
    · obtain ⟨u₀, rfl⟩ := hextract u hu
      obtain ⟨v₀, rfl⟩ := hextract v hv
      have huv₀ : u₀ ≠ v₀ := fun h => huv (h ▸ rfl)
      have hnot_S : s(u₀, v₀) ∉ T_S.edgeSet := fun hm =>
        hnotMem (T_ext.mem_edgeSet.mpr (by
          rw [← hembHom_apply u₀, ← hembHom_apply v₀]
          exact embHom.map_rel (T_S.mem_edgeSet.mp hm)))
      obtain ⟨p₀, hp₀⟩ := hMST_S.1.2.connected.exists_isPath u₀ v₀
      let p' : T_ext.Walk (emb u₀) (emb v₀) :=
        (p₀.map embHom).copy (hembHom_apply u₀) (hembHom_apply v₀)
      have hp'_path : p'.IsPath :=
        Walk.IsPath.mk' (by
          rw [Walk.support_copy]
          exact (hp₀.map fun _ _ h => by
            rw [hembHom_apply, hembHom_apply] at h; exact emb.injective h).support_nodup)
      have hp_eq : p = p' := by
        obtain ⟨_, _, huniq⟩ := (isTree_iff_existsUnique_path.mp hTree_ext).2 (emb u₀) (emb v₀)
        exact (huniq p hp).trans (huniq p' hp'_path).symm
      have hp'_edges : p'.edges = p₀.edges.map (Sym2.map emb) := by
        rw [Walk.edges_copy, Walk.edges_map]
        refine List.map_congr_left fun e _ => ?_
        induction e using Sym2.ind with | _ a b => simp [hembHom_apply]
      rw [hp_eq, hp'_edges] at hf
      obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
      have hcyc := isMST_cycle_property hMST_S huv₀ hnot_S hp₀ hf₀
      have hwf_eq : coalitionWeight w (insert i S) (Sym2.map emb f₀) = coalitionWeight w S f₀ := by
        induction f₀ using Sym2.ind with
        | _ a b => cases a <;> cases b <;> simp [coalitionWeight_mk, emb]
      have hwe_eq : coalitionWeight w (insert i S) s(emb u₀, emb v₀) =
          coalitionWeight w S s(u₀, v₀) := by
        cases u₀ <;> cases v₀ <;> simp [coalitionWeight_mk, emb]
      rwa [hwf_eq, hwe_eq]

private theorem weight_cond_of_pair_null {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {i : N}
    (hpair : ∀ j : N, j ≠ i → (mcstSavingGame w).val {i, j} = (mcstSavingGame w).val {j}) :
    ∀ j : N, j ≠ i →
      w s(none, some i) ≤ w s(some i, some j) ∧ w s(none, some j) ≤ w s(some i, some j) := by
  intro j hji
  have hij : i ≠ j := hji.symm
  have hval := hpair j hji
  rw [mcstSavingGame_val_singleton, mcstSavingGame_val_eq, Finset.sum_pair hij,
    mcstCost_pair w hij] at hval
  have hmin_eq : min (w s(none, some i) + w s(none, some j))
      (min (w s(none, some i) + w s(some i, some j))
        (w s(none, some j) + w s(some i, some j))) =
      w s(none, some i) + w s(none, some j) := by linarith
  have hle1 : w s(none, some i) + w s(none, some j) ≤
      w s(none, some i) + w s(some i, some j) := by
    rw [← hmin_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hle2 : w s(none, some i) + w s(none, some j) ≤
      w s(none, some j) + w s(some i, some j) := by
    rw [← hmin_eq]
    exact (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.1** (`Theorem:Null-Player`, `main.tex:629-643`): for any player `i ∈ N` in the
MCST-saving game defined by `⟨K[N_r], w⟩`, the following four statements are equivalent:
(0) the Shapley value `ϕ_i` is `0`;
(1) `i` is a null player in `(N, v)`;
(2) `∀ j ∈ N \ {i}, v({i, j}) = v({j})`;
(3) `∀ j ∈ N \ {i}, w(r, i) ≤ w(i, j) ∧ w(r, j) ≤ w(i, j)`. -/
theorem theorem_null_player {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    [ coopShapleyValue (mcstSavingGame w) i = 0,
      IsNullPlayer (mcstSavingGame w) i,
      ∀ j : N, j ≠ i → (mcstSavingGame w).val {i, j} = (mcstSavingGame w).val {j},
      ∀ j : N, j ≠ i →
        w s(none, some i) ≤ w s(some i, some j) ∧ w s(none, some j) ≤ w s(some i, some j)
    ].TFAE := by
  tfae_have 1 ↔ 2 := (lemma_null_iff_shapley_eq_zero w i).symm
  tfae_have 2 → 3 := fun hnull j hji =>
    hnull {j} (by simp [hji.symm])
  tfae_have 3 → 4 := weight_cond_of_pair_null w
  tfae_have 4 → 2 := null_player_of_weight_cond w
  tfae_finish

/-- Edge-weight characterization of null players in an MCST-saving game
(Theorem 3.1, (1) ↔ (3)). -/
theorem isNullPlayer_mcstSavingGame_iff {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    IsNullPlayer (mcstSavingGame w) i ↔
      ∀ j : N, j ≠ i →
        w s(none, some i) ≤ w s(some i, some j) ∧ w s(none, some j) ≤ w s(some i, some j) :=
  ⟨fun hnull => weight_cond_of_pair_null w (fun j hji => hnull {j} (by simp [hji.symm])),
    null_player_of_weight_cond w⟩

/-- Non-null player characterization in an MCST-saving game: `i` is non-null iff there exists
`j ≠ i` with `w(i, j) < w(r, i)` or `w(i, j) < w(r, j)`. -/
theorem not_isNullPlayer_mcstSavingGame_iff {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    ¬ IsNullPlayer (mcstSavingGame w) i ↔
      ∃ j : N, j ≠ i ∧
        (w s(some i, some j) < w s(none, some i) ∨ w s(some i, some j) < w s(none, some j)) := by
  rw [isNullPlayer_mcstSavingGame_iff]
  push Not
  refine exists_congr fun j => and_congr_right fun _ => ?_
  by_cases h1 : w s(none, some i) ≤ w s(some i, some j)
  · simp [h1]
  · simp [h1, not_le.mp h1]

/-- Any MCST-saving game possessing at least one non-null player has at least `2` players. -/
theorem two_le_card_of_not_isNullPlayer {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} {i : N} (h : ¬ IsNullPlayer (mcstSavingGame w) i) :
    2 ≤ Fintype.card N := by
  obtain ⟨j, hji, _⟩ := (not_isNullPlayer_mcstSavingGame_iff w i).mp h
  exact Fintype.one_lt_card_iff.mpr ⟨j, i, hji⟩

/-! ### Deleting a null player preserves remaining Shapley values (`main.tex:750-759`) -/

/-- Restricted edge weights after deleting player `i₀` from `N`. -/
def deletePlayerWeight {N : Type*} (w : Sym2 (Option N) → ℝ) (i₀ : N) :
    Sym2 (Option {k : N // k ≠ i₀}) → ℝ :=
  fun e => w (e.map (Option.map Subtype.val))

private theorem mcstCost_deletePlayerWeight {N : Type*} (w : Sym2 (Option N) → ℝ) (i₀ : N)
    (S : Finset {k : N // k ≠ i₀}) :
    mcstCost (deletePlayerWeight w i₀) S =
      mcstCost w (S.map (Function.Embedding.subtype _)) := by
  classical
  let eV : CoalitionVert S ≃ CoalitionVert (S.map (Function.Embedding.subtype _)) :=
    Equiv.optionCongr
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          ⟨Classical.choose (Finset.mem_map.mp y.2),
            (Classical.choose_spec (Finset.mem_map.mp y.2)).1⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          exact (Classical.choose_spec (Finset.mem_map.mp
            (Finset.mem_map.mpr (show ∃ a ∈ S, Function.Embedding.subtype _ a = x.1.1 from
              ⟨x.1, x.2, rfl⟩)))).2
        right_inv := fun y => Subtype.ext
          (Classical.choose_spec (Finset.mem_map.mp y.2)).2 }
  have hw_eq : ∀ e : Sym2 (CoalitionVert S),
      coalitionWeight (deletePlayerWeight w i₀) S e =
        coalitionWeight w (S.map (Function.Embedding.subtype _)) (e.map eV) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b <;>
        simp [coalitionWeight_mk, deletePlayerWeight, eV]
  obtain ⟨T₁, hT₁, hEq₁⟩ := exists_isMST_coalition (deletePlayerWeight w i₀) S
  obtain ⟨T₂, hT₂, hEq₂⟩ := exists_isMST_coalition w (S.map (Function.Embedding.subtype _))
  have hle₁ : mcstCost w (S.map (Function.Embedding.subtype _)) ≤
      mcstCost (deletePlayerWeight w i₀) S := by
    have htree : (T₁.map eV.toEmbedding).IsTree :=
      (Iso.map eV T₁).isTree_iff.mp hT₁.1.2
    have hsum : edgeWeightSum (T₁.map eV.toEmbedding)
        (coalitionWeight w (S.map (Function.Embedding.subtype _))) =
        edgeWeightSum T₁ (coalitionWeight (deletePlayerWeight w i₀) S) := by
      rw [edgeWeightSum_map]
      congr 1; funext e; exact (hw_eq e).symm
    rw [← hEq₁, ← hsum]
    exact mcstCost_le_of_isTree htree
  have hle₂ : mcstCost (deletePlayerWeight w i₀) S ≤
      mcstCost w (S.map (Function.Embedding.subtype _)) := by
    have htree : (T₂.map eV.symm.toEmbedding).IsTree :=
      (Iso.map eV.symm T₂).isTree_iff.mp hT₂.1.2
    have hsum : edgeWeightSum (T₂.map eV.symm.toEmbedding)
        (coalitionWeight (deletePlayerWeight w i₀) S) =
        edgeWeightSum T₂ (coalitionWeight w (S.map (Function.Embedding.subtype _))) := by
      rw [edgeWeightSum_map]
      congr 1; funext e
      rw [hw_eq]
      induction e using Sym2.ind with | _ a b => simp
    rw [← hEq₂, ← hsum]
    exact mcstCost_le_of_isTree htree
  exact le_antisymm hle₂ hle₁

/-- Weight identity `shapleyWeight n s + shapleyWeight n (s + 1) = shapleyWeight (n - 1) s`
for `s + 2 ≤ n`. -/
private theorem shapleyWeight_add_succ {n s : ℕ} (hs : s + 2 ≤ n) :
    shapleyWeight n s + shapleyWeight n (s + 1) = shapleyWeight (n - 1) s := by
  simp only [shapleyWeight_eq]
  have hn : 1 ≤ n := by omega
  have hsub1 : n - 1 - s = (n - 2 - s) + 1 := by omega
  have hsub2 : n - 1 - (s + 1) = n - 2 - s := by omega
  have hsub3 : n - 1 - 1 - s = n - 2 - s := by omega
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [hsub1, hsub2, hsub3]
  have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [hn_eq]
    rw [Nat.factorial_succ, Nat.cast_mul, ← hn_eq]
  have hf1 : (((n - 2 - s) + 1).factorial : ℝ) =
      ((n - 2 - s + 1 : ℕ) : ℝ) * ((n - 2 - s).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfs : ((s + 1).factorial : ℝ) = ((s + 1 : ℕ) : ℝ) * (s.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hpos_n : (n : ℝ) ≠ 0 := by positivity
  have hpos_f : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hadd_nat : ((n - 2 - s + 1 : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show (n - 2 - s + 1) + (s + 1) = n by omega)
  push_cast
  rw [hfn, hf1, hfs]
  field_simp [hpos_n, hpos_f]
  have hadd' : (↑(n - 2 - s) + 1 : ℝ) + (↑s + 1) = (n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hadd_nat
  nlinarith [hadd']

/-- **Null-player deletion invariance** (`main.tex:750-759`): if `i₀` is a null player in
`mcstSavingGame w`, deleting `i₀` preserves the Shapley value of every remaining player. -/
theorem coopShapleyValue_deleteNullPlayer {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {i₀ : N} (hnull : IsNullPlayer (mcstSavingGame w) i₀)
    (k : {k : N // k ≠ i₀}) :
    coopShapleyValue (mcstSavingGame (deletePlayerWeight w i₀)) k =
      coopShapleyValue (mcstSavingGame w) k.1 := by
  let emb : {k : N // k ≠ i₀} ↪ N := Function.Embedding.subtype _
  have hval_map : ∀ S : Finset {k : N // k ≠ i₀},
      (mcstSavingGame (deletePlayerWeight w i₀)).val S =
        (mcstSavingGame w).val (S.map emb) := by
    intro S
    rw [mcstSavingGame_val_eq, mcstSavingGame_val_eq, mcstCost_deletePlayerWeight, Finset.sum_map]
    rfl
  have hcardN : Fintype.card {k : N // k ≠ i₀} = Fintype.card N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let P₀ : Finset (Finset N) := ((Finset.univ.erase k.1).erase i₀).powerset
  let P₁ : Finset (Finset N) := P₀.image (insert i₀)
  have hdisj : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]
    intro S hS₀ hS₁
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₁
    have hnot : i₀ ∉ insert i₀ T := fun h =>
      (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₀ h)).1 rfl
    exact hnot (Finset.mem_insert_self i₀ T)
  have hunion : (Finset.univ.erase k.1).powerset = P₀ ∪ P₁ := by
    ext S
    simp only [P₀, P₁, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hS
      by_cases hi₀ : i₀ ∈ S
      · right
        refine ⟨S.erase i₀, ?_, Finset.insert_erase hi₀⟩
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hx'.1, hS hx'.2⟩
      · left
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), hS hx⟩
    · rintro (hS | ⟨T, hT, rfl⟩)
      · exact hS.trans (Finset.erase_subset _ _)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Finset.mem_erase.mpr ⟨k.2.symm, Finset.mem_univ _⟩
        · exact Finset.erase_subset _ _ (hT hxT)
  have hinj : Set.InjOn (insert i₀) (P₀ : Set (Finset N)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : i₀ ∉ S₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₁ h)).1 rfl
    have h2 : i₀ ∉ S₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₂ h)).1 rfl
    have := congrArg (fun S => S.erase i₀) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have hP₀_eq :
      P₀ = ((Finset.univ.erase k).powerset).map (Finset.mapEmbedding emb).toEmbedding := by
    ext S
    simp only [P₀, Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · intro hS
      refine ⟨S.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h), ?_, ?_⟩
      · intro x hx
        have hxS : x.1 ∈ S := Finset.mem_preimage.mp hx
        have hxk : x.1 ≠ k.1 := (Finset.mem_erase.mp (Finset.erase_subset _ _ (hS hxS))).1
        exact Finset.mem_erase.mpr ⟨fun h => hxk (congrArg Subtype.val h), Finset.mem_univ x⟩
      · ext y
        simp only [Finset.mem_map, emb, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx
        · intro hy
          have hyi : y ≠ i₀ := (Finset.mem_erase.mp (hS hy)).1
          exact ⟨⟨y, hyi⟩, Finset.mem_preimage.mpr hy, rfl⟩
    · rintro ⟨T, hT, rfl⟩ y hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy
      have hxk : x ≠ k := (Finset.mem_erase.mp (hT hxT)).1
      exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_erase.mpr
        ⟨fun h => hxk (Subtype.ext h), Finset.mem_univ _⟩⟩
  rw [coopShapleyValue_eq_sum_powerset, coopShapleyValue_eq_sum_powerset, hunion,
    Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib, hP₀_eq,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
  have hk_map : k.1 ∉ T.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coe_subtype, not_exists, not_and]
    intro x hx hxk
    exact hkT (Subtype.ext hxk ▸ hx)
  have hi₀_map : i₀ ∉ T.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coe_subtype, not_exists, not_and]
    intro x _ hxi
    exact x.2 hxi
  have hi₀_ins : i₀ ∉ insert k.1 (T.map emb) := by
    simp [k.2.symm, hi₀_map]
  have hmarg_eq :
      (mcstSavingGame w).val (insert k.1 (insert i₀ (T.map emb))) -
        (mcstSavingGame w).val (insert i₀ (T.map emb)) =
      (mcstSavingGame w).val (insert k.1 (T.map emb)) - (mcstSavingGame w).val (T.map emb) := by
    rw [Finset.insert_comm k.1 i₀, hnull (insert k.1 (T.map emb)) hi₀_ins,
      hnull (T.map emb) hi₀_map]
  have hins_map : (insert k T).map emb = insert k.1 (T.map emb) := by
    simp [Finset.map_insert, emb]
  have hcard_le : T.card + 2 ≤ Fintype.card N := by
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hcardN] at hle
    have h2 : 2 ≤ Fintype.card N := Fintype.one_lt_card_iff.mpr ⟨k.1, i₀, k.2⟩
    omega
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  rw [hmarg_eq, Finset.card_insert_of_notMem hi₀_map, Finset.card_map, ← add_mul,
    shapleyWeight_add_succ hcard_le, ← hcardN, hval_map (insert k T), hval_map T, hins_map]

/-! ### Corollary 3.2: 0–1 non-null characterization and Shapley lower bound -/

/-- The set of three active weight triples `{(1,0,0), (1,0,1), (0,0,1)}` from Corollary 3.2
(`main.tex:798-799`). -/
def activeZeroOneTriples : Set (ℝ × ℝ × ℝ) :=
  {(1, 0, 0), (1, 0, 1), (0, 0, 1)}

/-- For a 0–1 weighted complete graph, `i` is not a null player iff there exists `j ≠ i` with
`(w(r, i), w(i, j), w(r, j)) ∈ {(1, 0, 0), (1, 0, 1), (0, 0, 1)}`. -/
theorem not_isNullPlayer_zeroOne_iff {N : Type*} [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) (i : N) :
    ¬ IsNullPlayer (mcstSavingGame w) i ↔
      ∃ j : N, j ≠ i ∧
        (w s(none, some i), w s(some i, some j), w s(none, some j)) ∈ activeZeroOneTriples := by
  rw [not_isNullPlayer_mcstSavingGame_iff]
  refine exists_congr fun j => and_congr_right fun hji => ?_
  have hi := hw.root i
  have hj := hw.root j
  have hij := hw.pair hji.symm
  simp only [activeZeroOneTriples, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rcases hi with h1 | h1 <;> rcases hij with h2 | h2 <;> rcases hj with h3 | h3 <;>
    simp [h1, h2, h3]

/-- Direct Shapley lower bound from an active 0–1 triple (`main.tex:805-832`):
if `j ≠ i` satisfies `(w(r, i), w(i, j), w(r, j)) ∈ {(1,0,0), (1,0,1), (0,0,1)}`, then
`ϕ_i ≥ 1 / (n * (n - 1))`. -/
theorem shapley_ge_inv_of_active_triple {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} {i j : N} (hji : j ≠ i)
    (htriple : (w s(none, some i), w s(some i, some j), w s(none, some j)) ∈
      activeZeroOneTriples) :
    1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) ≤
      coopShapleyValue (mcstSavingGame w) i := by
  have hij : i ≠ j := hji.symm
  have hv_pair : (mcstSavingGame w).val {i, j} = 1 := by
    rw [mcstSavingGame_val_eq, Finset.sum_pair hij, mcstCost_pair w hij]
    simp only [activeZeroOneTriples, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at htriple
    rcases htriple with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h1, h2, h3] <;> norm_num
  have hcard2 : 2 ≤ Fintype.card N := Fintype.one_lt_card_iff.mpr ⟨j, i, hji⟩
  have hw1 : shapleyWeight (Fintype.card N) 1 =
      1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) := by
    rw [shapleyWeight_eq]
    set n := Fintype.card N
    have hn_eq : n = (n - 2) + 2 := by omega
    have hfact : (n.factorial : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
      have hnat : n.factorial = n * (n - 1) * (n - 2).factorial := by
        conv_lhs => rw [hn_eq]
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have h1 : n - 2 + 2 = n := by omega
        have h2 : n - 2 + 1 = n - 1 := by omega
        rw [h1, h2, mul_assoc]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hnat, Nat.cast_mul, Nat.cast_mul, hcast]
    have hpos_f : ((n - 2).factorial : ℝ) ≠ 0 := by positivity
    have hpos_n : (n : ℝ) ≠ 0 := by positivity
    have hpos_n1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hcard2
      linarith
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, hfact]
    simp only [Nat.factorial_one, one_mul]
    field_simp [hpos_f, hpos_n, hpos_n1]
  rw [coopShapleyValue_eq_sum_powerset]
  have hj_mem : ({j} : Finset N) ∈ (Finset.univ.erase i).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hsingle : shapleyWeight (Fintype.card N) ({j} : Finset N).card *
      ((mcstSavingGame w).val (insert i {j}) - (mcstSavingGame w).val {j}) ≤
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card N) S.card *
          ((mcstSavingGame w).val (insert i S) - (mcstSavingGame w).val S) :=
    Finset.single_le_sum
      (fun S _ => mul_nonneg (shapleyWeight_nonneg _ _) (mcstSavingGame_marginal_nonneg w S i))
      hj_mem
  rw [Finset.card_singleton, hw1, mcstSavingGame_val_singleton, sub_zero] at hsingle
  have hins : insert i ({j} : Finset N) = {i, j} := rfl
  rw [hins, hv_pair, mul_one] at hsingle
  exact hsingle

/-- Standalone Shapley lower bound for any non-null player in a simple MCST-saving game
(without needing an explicit `2 ≤ Fintype.card N` hypothesis). -/
theorem cor_shapley_lb_of_not_null {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i) :
    1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) ≤
      coopShapleyValue (mcstSavingGame w) i := by
  obtain ⟨j, hji, htriple⟩ := (not_isNullPlayer_zeroOne_iff hw i).mp hnonnull
  exact shapley_ge_inv_of_active_triple hji htriple

/-- **Corollary 3.2** (`Cor:ShapleyLB`, `main.tex:787-802`): for a simple MCST-saving game
defined by a 0–1 weighted complete graph on `n ≥ 2` players and any player `i ∈ N`, the following
four statements are equivalent:
(0) `ϕ_i ≠ 0`;
(1) `i` is not a null player;
(2) `∃ j ∈ N \ {i}, (w(r, i), w(i, j), w(r, j)) ∈ {(1, 0, 0), (1, 0, 1), (0, 0, 1)}`;
(3) `ϕ_i ≥ 1 / (n * (n - 1))`.

Note: the guard `2 ≤ Fintype.card N` ensures `n * (n - 1) > 0` so `1 / (n * (n - 1))` is
well-defined and positive (preventing Lean's totalized `1 / 0 = 0`). -/
theorem cor_shapley_lb {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) (hn : 2 ≤ Fintype.card N) (i : N) :
    [ coopShapleyValue (mcstSavingGame w) i ≠ 0,
      ¬ IsNullPlayer (mcstSavingGame w) i,
      ∃ j : N, j ≠ i ∧
        (w s(none, some i), w s(some i, some j), w s(none, some j)) ∈ activeZeroOneTriples,
      1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) ≤
        coopShapleyValue (mcstSavingGame w) i
    ].TFAE := by
  tfae_have 1 ↔ 2 := (not_congr (lemma_null_iff_shapley_eq_zero w i)).symm
  tfae_have 2 ↔ 3 := not_isNullPlayer_zeroOne_iff hw i
  tfae_have 3 → 4 := fun ⟨_, hji, htriple⟩ => shapley_ge_inv_of_active_triple hji htriple
  tfae_have 4 → 1 := by
    intro hlb
    have hnR : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by exact_mod_cast hn
    have hpos : 0 < 1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) := by
      have h1 : (0 : ℝ) < (Fintype.card N : ℝ) := by linarith
      have h2 : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by linarith
      positivity
    linarith
  tfae_finish

end Papers.arxiv_2603_22843

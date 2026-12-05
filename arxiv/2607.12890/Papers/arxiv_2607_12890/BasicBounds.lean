module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Basic Zero Forcing Bounds, Reduction Rules, and Family Invariants (`arXiv:2607.12890v1`)

Foundational zero forcing and independence bounds for *Claw-free cubic graphs and zero forcing*
(`arXiv:2607.12890v1`) by Jorge Lozano, Shahla Nasserasr, and Thomas Wall, proved unconditionally
under standard Lean axioms.

## Main declarations

- **Maximum nullity bound**: `maxNullity_le_zeroForcingNumber` ($M(G) \leq Z(G)$).
- **Edge deletion spread**: `zeroForcingNumber_deleteEdge_le_add_one`,
  `zeroForcingNumber_le_zeroForcingNumber_deleteEdge_add_one`, and
  `zeroForcingNumber_le_deleteEdges_add_card` ($-1 \leq Z(G) - Z(G - e) \leq 1$).
- **Disjoint union additivity**: `zeroForcingNumber_sum_eq_add` and
  `zeroForcingNumber_disjointUnion`.
- **Localized forcing rules**: `triangleRule_caseA`, `triangleRule_caseB`, and `diamondRule`.
- **Base-family invariants**: `prismC3K2_zeroForcingNumber_eq_three`, `prismC3K2_indepNum_eq_two`,
  `diamondNecklace_zeroForcingNumber`, and `diamondNecklace_indepNum`.

## Source correspondence

Corresponds to Section 1 of *Claw-free cubic graphs and zero forcing*:
- Theorem `\label{mlessthanZ}`: `maxNullity_le_zeroForcingNumber`.
- Lemma `\label{Ncubic}`: `diamondNecklace_zeroForcingNumber`, `diamondNecklace_indepNum`.
- Triangle and diamond rules: `triangleRule_caseA`, `triangleRule_caseB`, `diamondRule`.
- Triangular prism invariants: `prismC3K2_zeroForcingNumber_eq_three`, `prismC3K2_indepNum_eq_two`.
- Lemma `\label{deletion}`: `zeroForcingNumber_deleteEdge_le_add_one`,
  `zeroForcingNumber_le_zeroForcingNumber_deleteEdge_add_one`,
  `zeroForcingNumber_le_deleteEdges_add_card`.

## Formalization Notes

None in this module (see `Papers/arxiv_2607_12890/README.md` for paper-level formalization notes).
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

/-! ### 1. Maximum Nullity Lower Bound ($M(G) \leq Z(G)$) -/

section MaximumNullityBound

private lemma ker_eq_zero_of_zeroForcingStep_iterate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ)
    {B : Set V} (x : LinearMap.ker A.mulVecLin) (hxB : ∀ v ∈ B, x.1 v = 0) :
    ∀ n : ℕ, ∀ v ∈ (G.zeroForcingStep)^[n] B, x.1 v = 0 := by
  classical
  intro n; induction n with
  | zero => exact hxB
  | succ n ih =>
    intro v hv; rw [Function.iterate_succ_apply'] at hv
    rcases (G.mem_zeroForcingStep ((G.zeroForcingStep)^[n] B) v).mp hv with hvC | ⟨u, hu⟩
    · exact ih v hvC
    · set C := (G.zeroForcingStep)^[n] B
      have hmul : ∑ w : V, A u w * x.1 w = 0 := congr_fun (LinearMap.mem_ker.mp x.2) u
      have hsum : ∑ w : V, A u w * x.1 w = A u v * x.1 v := by
        refine Finset.sum_eq_single v
          (fun w _ hwv ↦ ?_) (fun hv_abs ↦ absurd (Finset.mem_univ v) hv_abs)
        by_cases hwC : w ∈ C
        · simp [ih w hwC]
        · have hnotadj : ¬ G.Adj u w := fun hadj ↦ hwv (hu.2.2.2 w hadj hwC)
          have huw : u ≠ w := fun heq ↦ hwC (heq ▸ hu.1)
          simp [not_ne_iff.mp ((hA.2 u w huw).not.mpr hnotadj)]
      rw [hsum] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left ((hA.2 u v (G.ne_of_adj hu.2.2.1)).mpr hu.2.2.1)

/-- For any finite simple graph `G`, the maximum nullity over `ℝ` is at most the zero forcing
number: `maxNullity G ≤ G.zeroForcingNumber`. -/
theorem maxNullity_le_zeroForcingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxNullity G ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨B, hB_zf, hB_card⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨A, hA_mem, hA_rank⟩ := G.exists_mem_symmPattern_rank_eq ℝ
  let res : LinearMap.ker A.mulVecLin →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun x b ↦ x.1 b.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; ext v
    obtain ⟨n, hvn⟩ := (G.mem_zeroForcingClosure B v).mp (hB_zf ▸ Set.mem_univ v)
    exact ker_eq_zero_of_zeroForcingStep_iterate hA_mem x
      (fun w hw ↦ congr_fun (LinearMap.mem_ker.mp hx) ⟨w, hw⟩) n v hvn
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hinj
  have hB_fin : Module.finrank ℝ (B → ℝ) = B.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hrn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card V at hrn
  rw [maxNullity_eq, ← hA_rank, ← hB_card]; omega

end MaximumNullityBound

/-! ### 2. Edge Deletion Spread ($-1 \leq Z(G) - Z(G - e) \leq 1$) -/

section EdgeDeletion

private lemma mem_zeroForcingStep_iterate_insert {V : Type*} (G : SimpleGraph V) (x : V)
    (B : Set V) : ∀ n : ℕ, x ∈ (G.zeroForcingStep)^[n] (insert x B)
  | 0 => Set.mem_insert x B
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact G.subset_zeroForcingStep _ (mem_zeroForcingStep_iterate_insert G x B n)

private lemma forcingPrefix_subset_of_deleteEdge_of_ordered {V : Type*}
    (G : SimpleGraph V) (x y : V) {B : Set V} {L : List (V × V)}
    (hL : (G.deleteEdges {s(x, y)}).IsForcingSeq B L)
    (hxy : ∀ k ≤ L.length, y ∈ forcingPrefix B L k → x ∈ forcingPrefix B L k) :
    ∀ k ≤ L.length, forcingPrefix B L k ⊆ (G.zeroForcingStep)^[k] (insert y B) := by
  intro k hk; induction k with
  | zero => simp [Set.subset_insert]
  | succ k ih =>
    have hklt : k < L.length := hk
    intro v hv; rw [Function.iterate_succ_apply']
    set C₁ := forcingPrefix B L k
    set C₂ := (G.zeroForcingStep)^[k] (insert y B)
    have hsub : C₁ ⊆ C₂ := ih hklt.le
    have hyC₂ : y ∈ C₂ := mem_zeroForcingStep_iterate_insert G y B k
    have hv_ins : v ∈ insert L[k].2 C₁ := by
      simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt, List.map_append,
        List.map_singleton, List.mem_append, List.mem_singleton, Set.mem_insert_iff] at hv ⊢
      tauto
    rcases hv_ins with rfl | hvC₁
    · by_cases hvC₂ : L[k].2 ∈ C₂
      · exact G.subset_zeroForcingStep C₂ hvC₂
      · have hstep := hL ⟨k, hklt⟩
        refine (G.mem_zeroForcingStep C₂ L[k].2).mpr
          (Or.inr ⟨L[k].1, hsub hstep.1, hvC₂, hstep.2.2.1.1, fun w hadj hwC₂ ↦ ?_⟩)
        have hne_pair : s(L[k].1, w) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, hwy⟩ | ⟨hux, hwx⟩
          · exact hwC₂ (hwy ▸ hyC₂)
          · exact hwC₂ (hwx ▸ hsub (hxy k hklt.le (hux ▸ hstep.1)))
        exact hstep.2.2.2 w ⟨hadj, by simp [fromEdgeSet_adj, hne_pair]⟩ fun hwC₁ ↦ hwC₂ (hsub hwC₁)
    · exact G.subset_zeroForcingStep C₂ (hsub hvC₁)

private lemma forcingPrefix_ordered_dichotomy {V : Type*} (B : Set V) (L : List (V × V)) (x y : V) :
    (∀ k ≤ L.length, y ∈ forcingPrefix B L k → x ∈ forcingPrefix B L k) ∨
      (∀ k ≤ L.length, x ∈ forcingPrefix B L k → y ∈ forcingPrefix B L k) := by
  by_cases h1 : ∀ k ≤ L.length, y ∈ forcingPrefix B L k → x ∈ forcingPrefix B L k
  · exact Or.inl h1
  · right; push Not at h1; obtain ⟨k, hk, hyk, hxk⟩ := h1
    intro m hm hxm
    have hmon : ∀ a b, a ≤ b → forcingPrefix B L a ⊆ forcingPrefix B L b := by
      intro a b hab v hv
      rcases (mem_forcingPrefix B L a v).mp hv with hvB | htake
      · exact (mem_forcingPrefix B L b v).mpr (Or.inl hvB)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htake
        obtain ⟨j, hj, hpj⟩ := List.mem_take_iff_getElem.mp hp
        refine (mem_forcingPrefix B L b _).mpr (Or.inr (List.mem_map.mpr ⟨p, ?_, rfl⟩))
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, hpj⟩
    have hkm : k ≤ m := by by_contra hlt; exact hxk (hmon m k (by omega) hxm)
    exact hmon k m hkm hyk

private lemma forcingPrefix_subset_deleteEdge_of_notMem {V : Type*}
    (G : SimpleGraph V) (x y : V) {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) (hxy : (x, y) ∉ L) :
    ∀ k ≤ L.length, forcingPrefix B L k ⊆
      ((G.deleteEdges {s(x, y)}).zeroForcingStep)^[k] (insert x B) := by
  intro k hk; induction k with
  | zero => simp [Set.subset_insert]
  | succ k ih =>
    have hklt : k < L.length := hk
    intro v hv; rw [Function.iterate_succ_apply']
    set C₁ := forcingPrefix B L k
    set C₂ := ((G.deleteEdges {s(x, y)}).zeroForcingStep)^[k] (insert x B)
    have hsub : C₁ ⊆ C₂ := ih hklt.le
    have hxC₂ : x ∈ C₂ := mem_zeroForcingStep_iterate_insert (G.deleteEdges {s(x, y)}) x B k
    have hv_ins : v ∈ insert L[k].2 C₁ := by
      simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt, List.map_append,
        List.map_singleton, List.mem_append, List.mem_singleton, Set.mem_insert_iff] at hv ⊢
      tauto
    rcases hv_ins with rfl | hvC₁
    · by_cases hvC₂ : L[k].2 ∈ C₂
      · exact (G.deleteEdges {s(x, y)}).subset_zeroForcingStep C₂ hvC₂
      · have hne_x : L[k].2 ≠ x := fun h ↦ hvC₂ (h ▸ hxC₂)
        have hstep := hL ⟨k, hklt⟩
        have hne_pair : s(L[k].1, L[k].2) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact hxy ((Prod.ext h1 h2 : L[k] = (x, y)) ▸ List.getElem_mem hklt)
          · exact hne_x h2
        refine ((G.deleteEdges {s(x, y)}).mem_zeroForcingStep C₂ L[k].2).mpr
          (Or.inr ⟨L[k].1, hsub hstep.1, hvC₂, ⟨hstep.2.2.1, by simp [fromEdgeSet_adj, hne_pair]⟩,
            fun w hadj hwC₂ ↦ hstep.2.2.2 w hadj.1 fun hwC₁ ↦ hwC₂ (hsub hwC₁)⟩)
    · exact (G.deleteEdges {s(x, y)}).subset_zeroForcingStep C₂ (hsub hvC₁)

private lemma notMem_of_swap_mem_of_isForcingSeq {V : Type*} {G : SimpleGraph V}
    {B : Set V} {L : List (V × V)} (hL : G.IsForcingSeq B L) {x y : V}
    (hxy : (x, y) ∈ L) : (y, x) ∉ L := by
  intro hyx
  obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hxy
  obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hyx
  have hstep_j := hL ⟨j, hj⟩; have hstep_k := hL ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hstep_j hstep_k
  rw [hLj] at hstep_j; rw [hLk] at hstep_k
  have hy_not_B : y ∉ B := fun hyB ↦
    Set.disjoint_left.mp hL.disjoint_targets hyB (List.mem_map.mpr ⟨(x, y), hxy, rfl⟩)
  have hx_not_B : x ∉ B := fun hxB ↦
    Set.disjoint_left.mp hL.disjoint_targets hxB (List.mem_map.mpr ⟨(y, x), hyx, rfl⟩)
  have hlt1 : j < k := by
    rcases (mem_forcingPrefix B L k y).mp hstep_k.1 with hyB | htake
    · exact absurd hyB hy_not_B
    · obtain ⟨m, hm, hLm⟩ := List.mem_take_iff_getElem.mp (List.mem_map.mp htake).choose_spec.1
      have hmy : L[m].2 = y := by
        simpa [List.getElem_take, hLm] using (List.mem_map.mp htake).choose_spec.2
      have hmj : m = j := Fin.val_eq_of_eq <|
        (List.nodup_iff_injective_getElem.mp hL.nodup_map_snd)
          (a₁ := ⟨m, by simp only [List.length_map]; omega⟩)
          (a₂ := ⟨j, by simp only [List.length_map]; exact hj⟩) (by simp [hmy, hLj])
      omega
  have hlt2 : k < j := by
    rcases (mem_forcingPrefix B L j x).mp hstep_j.1 with hxB | htake
    · exact absurd hxB hx_not_B
    · obtain ⟨m, hm, hLm⟩ := List.mem_take_iff_getElem.mp (List.mem_map.mp htake).choose_spec.1
      have hmx : L[m].2 = x := by
        simpa [List.getElem_take, hLm] using (List.mem_map.mp htake).choose_spec.2
      have hmk : m = k := Fin.val_eq_of_eq <|
        (List.nodup_iff_injective_getElem.mp hL.nodup_map_snd)
          (a₁ := ⟨m, by simp only [List.length_map]; omega⟩)
          (a₂ := ⟨k, by simp only [List.length_map]; exact hk⟩) (by simp [hmx, hLk])
      omega
  omega

/-- Deleting a single edge increases the zero forcing number by at most `1`:
`(G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber + 1`. -/
theorem zeroForcingNumber_deleteEdge_le_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber + 1 := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨B, hB_zf, hB_card⟩ := G.exists_isZeroForcingSet_ncard_eq
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB_zf
    by_cases hxy : (x, y) ∈ L
    · have hyx : (y, x) ∉ L := notMem_of_swap_mem_of_isForcingSeq hL hxy
      have hsym : G.deleteEdges {s(x, y)} = G.deleteEdges {s(y, x)} := by rw [Sym2.eq_swap]
      rw [hsym]
      have hzf : (G.deleteEdges {s(y, x)}).IsZeroForcingSet (insert y B) := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        have hv_pref : v ∈ forcingPrefix B L L.length := by
          rw [forcingPrefix_of_length_le B L le_rfl, huniv]; exact Set.mem_univ v
        exact (G.deleteEdges {s(y, x)}).mem_zeroForcingClosure (insert y B) v |>.mpr
          ⟨L.length, forcingPrefix_subset_deleteEdge_of_notMem G y x hL hyx L.length le_rfl hv_pref⟩
      exact ((G.deleteEdges {s(y, x)}).zeroForcingNumber_le_of_isZeroForcingSet hzf).trans
        ((Set.ncard_insert_le y B).trans (by omega))
    · have hzf : (G.deleteEdges {s(x, y)}).IsZeroForcingSet (insert x B) := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        have hv_pref : v ∈ forcingPrefix B L L.length := by
          rw [forcingPrefix_of_length_le B L le_rfl, huniv]; exact Set.mem_univ v
        exact (G.deleteEdges {s(x, y)}).mem_zeroForcingClosure (insert x B) v |>.mpr
          ⟨L.length, forcingPrefix_subset_deleteEdge_of_notMem G x y hL hxy L.length le_rfl hv_pref⟩
      exact ((G.deleteEdges {s(x, y)}).zeroForcingNumber_le_of_isZeroForcingSet hzf).trans
        ((Set.ncard_insert_le x B).trans (by omega))

/-- Deleting a single edge decreases the zero forcing number by at most `1`:
`G.zeroForcingNumber ≤ (G.deleteEdges {e}).zeroForcingNumber + 1`. -/
theorem zeroForcingNumber_le_zeroForcingNumber_deleteEdge_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    G.zeroForcingNumber ≤ (G.deleteEdges {e}).zeroForcingNumber + 1 := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨B, hB_zf, hB_card⟩ := (G.deleteEdges {s(x, y)}).exists_isZeroForcingSet_ncard_eq
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB_zf
    rcases forcingPrefix_ordered_dichotomy B L x y with hxy | hyx
    · have hzf : G.IsZeroForcingSet (insert y B) := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        have hv_pref : v ∈ forcingPrefix B L L.length := by
          rw [forcingPrefix_of_length_le B L le_rfl, huniv]; exact Set.mem_univ v
        exact (G.mem_zeroForcingClosure (insert y B) v).mpr ⟨L.length,
          forcingPrefix_subset_of_deleteEdge_of_ordered G x y hL hxy L.length le_rfl hv_pref⟩
      exact (G.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans
        ((Set.ncard_insert_le y B).trans (by omega))
    · have hsym : G.deleteEdges {s(x, y)} = G.deleteEdges {s(y, x)} := by rw [Sym2.eq_swap]
      rw [hsym] at hL
      have hzf : G.IsZeroForcingSet (insert x B) := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        have hv_pref : v ∈ forcingPrefix B L L.length := by
          rw [forcingPrefix_of_length_le B L le_rfl, huniv]; exact Set.mem_univ v
        exact (G.mem_zeroForcingClosure (insert x B) v).mpr ⟨L.length,
          forcingPrefix_subset_of_deleteEdge_of_ordered G y x hL hyx L.length le_rfl hv_pref⟩
      exact (G.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans
        ((Set.ncard_insert_le x B).trans (by omega))

/-- Deleting a finite set `s` of edges decreases the zero forcing number by at most `s.card`:
`G.zeroForcingNumber ≤ (G.deleteEdges (s : Set (Sym2 V))).zeroForcingNumber + s.card`. -/
theorem zeroForcingNumber_le_deleteEdges_add_card {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : Finset (Sym2 V)) :
    G.zeroForcingNumber ≤ (G.deleteEdges (s : Set (Sym2 V))).zeroForcingNumber + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hdel : G.deleteEdges (insert e s : Finset (Sym2 V)) =
        (G.deleteEdges (s : Set (Sym2 V))).deleteEdges {e} := by
      ext u v
      simp only [Finset.coe_insert, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or]
      tauto
    have hstep := zeroForcingNumber_le_zeroForcingNumber_deleteEdge_add_one
      (G.deleteEdges (s : Set (Sym2 V))) e
    rw [hdel, Finset.card_insert_of_notMem he]; omega

/-- Deleting a finite set `s` of edges increases the zero forcing number by at most `s.card`
(Lemma `\label{deletion}`):
`(G.deleteEdges (s : Set (Sym2 V))).zeroForcingNumber ≤ G.zeroForcingNumber + s.card`. -/
theorem zeroForcingNumber_deleteEdges_le_add_card {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : Finset (Sym2 V)) :
    (G.deleteEdges (s : Set (Sym2 V))).zeroForcingNumber ≤ G.zeroForcingNumber + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hdel : G.deleteEdges (insert e s : Finset (Sym2 V)) =
        (G.deleteEdges (s : Set (Sym2 V))).deleteEdges {e} := by
      ext u v
      simp only [Finset.coe_insert, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or]
      tauto
    have hstep := zeroForcingNumber_deleteEdge_le_add_one (G.deleteEdges (s : Set (Sym2 V))) e
    rw [hdel, Finset.card_insert_of_notMem he]; omega

end EdgeDeletion

/-! ### 3. Disjoint Union Zero Forcing Additivity -/

section DisjointUnionAdditivity

private lemma disjointUnion_zeroForces_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) (i j : ι) (u : W i) (v : W j) :
    (SimpleGraph.disjointUnion G).ZeroForces B ⟨i, u⟩ ⟨j, v⟩ ↔
      ∃ h : i = j, (G i).ZeroForces {w | ⟨i, w⟩ ∈ B} u (h ▸ v) := by
  simp only [SimpleGraph.zeroForces_iff, SimpleGraph.disjointUnion_adj, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, hv, ⟨hij, hadj⟩, huniq⟩ ↦ ?_, fun ⟨hij, hu, hv, hadj, huniq⟩ ↦ ?_⟩
  · subst hij
    refine ⟨rfl, hu, hv, hadj, fun w haw hwB ↦ ?_⟩
    have heq := huniq ⟨i, w⟩ ⟨rfl, haw⟩ hwB; cases heq; rfl
  · subst hij
    refine ⟨hu, hv, ⟨rfl, hadj⟩, ?_⟩
    rintro ⟨k, w⟩ ⟨hik, haw⟩ hwB; dsimp only at hik haw; subst hik; rw [huniq w haw hwB]

private lemma disjointUnion_zeroForcingStep_iterate {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) (n : ℕ) (i : ι) (v : W i) :
    (⟨i, v⟩ : Σ i, W i) ∈ ((SimpleGraph.disjointUnion G).zeroForcingStep)^[n] B ↔
      v ∈ ((G i).zeroForcingStep)^[n] {w | ⟨i, w⟩ ∈ B} := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [SimpleGraph.mem_zeroForcingStep, ih]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨j, u⟩, hu⟩
      obtain ⟨hji, hu'⟩ := (disjointUnion_zeroForces_iff G _ j i u v).mp hu
      subst hji; exact ⟨u, by simpa [ih] using hu'⟩
    · rintro ⟨u, hu⟩
      exact ⟨⟨i, u⟩, (disjointUnion_zeroForces_iff G _ i i u v).mpr ⟨rfl, by simpa [ih] using hu⟩⟩

private lemma disjointUnion_isZeroForcingSet_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) :
    (SimpleGraph.disjointUnion G).IsZeroForcingSet B ↔
      ∀ i : ι, (G i).IsZeroForcingSet {w | ⟨i, w⟩ ∈ B} := by
  simp only [SimpleGraph.isZeroForcingSet_iff, Set.eq_univ_iff_forall,
    SimpleGraph.mem_zeroForcingClosure]
  exact ⟨fun h i v ↦ let ⟨n, hn⟩ := h ⟨i, v⟩; ⟨n, (disjointUnion_zeroForcingStep_iterate ..).mp hn⟩,
    fun h ⟨i, v⟩ ↦ let ⟨n, hn⟩ := h i v; ⟨n, (disjointUnion_zeroForcingStep_iterate ..).mpr hn⟩⟩

/-- The zero forcing number of a finite indexed disjoint union equals the sum of component
zero forcing numbers. -/
theorem zeroForcingNumber_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.disjointUnion G).zeroForcingNumber = ∑ i : ι, (G i).zeroForcingNumber := by
  classical
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  refine le_antisymm ?_ ?_
  · choose B hB_zf hB_card using fun i : ι ↦ (G i).exists_isZeroForcingSet_ncard_eq
    let B_all : Set (Σ i, W i) := {x | x.2 ∈ B x.1}
    have hzf : (SimpleGraph.disjointUnion G).IsZeroForcingSet B_all := by
      rw [disjointUnion_isZeroForcingSet_iff]; intro i; convert hB_zf i using 2
    have hcard : B_all.ncard = ∑ i : ι, (G i).zeroForcingNumber := by
      have hfin : B_all = ((Finset.univ.sigma fun i ↦ (B i).toFinset : Finset (Σ i, W i)) :
          Set (Σ i, W i)) := by ext ⟨i, u⟩; simp [B_all]
      rw [hfin, Set.ncard_coe_finset, Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_eq_toFinset_card', hB_card i]
    exact hcard ▸ (SimpleGraph.disjointUnion G).zeroForcingNumber_le_of_isZeroForcingSet hzf
  · obtain ⟨B, hB_zf, hB_card⟩ := (SimpleGraph.disjointUnion G).exists_isZeroForcingSet_ncard_eq
    have hfib := (disjointUnion_isZeroForcingSet_iff G B).mp hB_zf
    have hfin : B = ((Finset.univ.sigma fun i ↦ ({w | ⟨i, w⟩ ∈ B} : Set (W i)).toFinset :
        Finset (Σ i, W i)) : Set (Σ i, W i)) := by ext ⟨i, u⟩; simp
    have hcard : B.ncard = ∑ i : ι, ({w | ⟨i, w⟩ ∈ B} : Set (W i)).ncard := by
      calc B.ncard
          = ((Finset.univ.sigma fun i ↦ ({w | ⟨i, w⟩ ∈ B} : Set (W i)).toFinset :
              Finset (Σ i, W i)) : Set (Σ i, W i)).ncard := congrArg Set.ncard hfin
        _ = (Finset.univ.sigma fun i ↦ ({w | ⟨i, w⟩ ∈ B} : Set (W i)).toFinset).card :=
              Set.ncard_coe_finset _
        _ = ∑ i : ι, ({w | ⟨i, w⟩ ∈ B} : Set (W i)).toFinset.card := Finset.card_sigma _ _
        _ = ∑ i : ι, ({w | ⟨i, w⟩ ∈ B} : Set (W i)).ncard :=
              Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card' _).symm
    rw [← hB_card, hcard]
    exact Finset.sum_le_sum fun i _ ↦ (G i).zeroForcingNumber_le_of_isZeroForcingSet (hfib i)

/-- The zero forcing number of a binary disjoint sum `G ⊕g H` equals
`G.zeroForcingNumber + H.zeroForcingNumber`. -/
theorem zeroForcingNumber_sum_eq_add.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).zeroForcingNumber = G.zeroForcingNumber + H.zeroForcingNumber := by
  let fam : Bool → Type (max u v) := fun b ↦ match b with
    | false => ULift.{u} W
    | true => ULift.{v} V
  have : ∀ b, Finite (fam b) := fun b ↦ match b with
    | false => inferInstanceAs (Finite (ULift.{u} W))
    | true => inferInstanceAs (Finite (ULift.{v} V))
  let Gfam : ∀ b : Bool, SimpleGraph (fam b) := fun b ↦ match b with
    | false => SimpleGraph.comap ULift.down H
    | true => SimpleGraph.comap ULift.down G
  let e : (G ⊕g H) ≃g SimpleGraph.disjointUnion Gfam :=
    { toFun := Sum.elim (fun x ↦ ⟨true, ULift.up x⟩) (fun y ↦ ⟨false, ULift.up y⟩)
      invFun := fun ⟨b, x⟩ ↦ match b, x with
        | true, x => Sum.inl x.down
        | false, y => Sum.inr y.down
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨true | false, x⟩ <;> rfl
      map_rel_iff' := by rintro (x₁ | y₁) (x₂ | y₂) <;> simp [Gfam] }
  rw [e.zeroForcingNumber_eq, zeroForcingNumber_disjointUnion, Fintype.sum_bool]
  change (SimpleGraph.comap ULift.down G).zeroForcingNumber +
    (SimpleGraph.comap ULift.down H).zeroForcingNumber =
    G.zeroForcingNumber + H.zeroForcingNumber
  let eG : SimpleGraph.comap ULift.down G ≃g G :=
    { toFun := ULift.down, invFun := ULift.up,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let eH : SimpleGraph.comap ULift.down H ≃g H :=
    { toFun := ULift.down, invFun := ULift.up,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [eG.zeroForcingNumber_eq, eH.zeroForcingNumber_eq]

end DisjointUnionAdditivity

/-! ### 4. Triangle and Diamond Rules -/

section TriangleAndDiamondRules

private lemma neighborFinset_eq_triple_of_degree_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v x y z : V}
    (hdeg : G.degree v = 3) (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.neighborFinset v = {x, y, z} := by
  refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr ‹_›
  · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]

/-- **Triangle rule (Case B)**: in a triangle `{a, b, c}` where `c` has degree `3` with outside
neighbor `c' ∈ B` whose other neighbors all lie in `B`, `a ∈ B`, and `b, c ∉ B`, the forcing
chain `c' → c → b` forces `{b, c}` into `G.zeroForcingClosure B` without adding tokens. -/
theorem triangleRule_caseB {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Set V}
    {a b c c' : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hdegc : G.degree c = 3) (hc' : G.Adj c c') (hc'a : c' ≠ a) (hc'b : c' ≠ b)
    (haB : a ∈ B) (hbB : b ∉ B) (hcB : c ∉ B) (hc'B : c' ∈ B)
    (hc'_force : ∀ w, G.Adj c' w → w ≠ c → w ∈ B) :
    {b, c} ⊆ G.zeroForcingClosure B := by
  classical
  have hzf1 : G.ZeroForces B c' c :=
    ⟨hc'B, hcB, hc'.symm, fun w hw hwB ↦ by_contra fun hwc ↦ hwB (hc'_force w hw hwc)⟩
  have hc_step1 : c ∈ G.zeroForcingStep B :=
    (G.mem_zeroForcingStep B c).mpr (Or.inr ⟨c', hzf1⟩)
  have hc_cl : c ∈ G.zeroForcingClosure B :=
    G.zeroForcingStep_subset_zeroForcingClosure B hc_step1
  have hnb_c : G.neighborFinset c = {a, b, c'} :=
    neighborFinset_eq_triple_of_degree_three G hdegc hac.symm hbc.symm hc'
      (G.ne_of_adj hab) hc'a.symm hc'b.symm
  have hb_cl : b ∈ G.zeroForcingClosure B := by
    by_cases hb1 : b ∈ G.zeroForcingStep B
    · exact G.zeroForcingStep_subset_zeroForcingClosure B hb1
    · have hzf2 : G.ZeroForces (G.zeroForcingStep B) c b := by
        refine ⟨hc_step1, hb1, hbc.symm, fun w hw hw1 ↦ ?_⟩
        have hwmem : w ∈ ({a, b, c'} : Finset V) := hnb_c ▸ (G.mem_neighborFinset c w).mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl | rfl
        · exact absurd (G.subset_zeroForcingStep B haB) hw1
        · rfl
        · exact absurd (G.subset_zeroForcingStep B hc'B) hw1
      have hb_step2 : b ∈ (G.zeroForcingStep)^[2] B := by
        rw [Function.iterate_succ_apply']; exact (G.mem_zeroForcingStep _ b).mpr (Or.inr ⟨c, hzf2⟩)
      exact (G.mem_zeroForcingClosure B b).mpr ⟨2, hb_step2⟩
  intro x hx; rcases hx with rfl | rfl
  · exact hb_cl
  · exact hc_cl

/-- **Triangle rule (Case A)**: in a triangle `{a, b, c}` where `a` has degree `3` with outside
neighbor `a' ∈ B`, `a ∈ B`, and `b, c ∉ B`, adding `c` to `B` forces `{b, c}` into
`G.zeroForcingClosure (insert c B)`. -/
theorem triangleRule_caseA {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Set V}
    {a b c a' : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hdega : G.degree a = 3) (ha' : G.Adj a a') (ha'b : a' ≠ b) (ha'c : a' ≠ c)
    (haB : a ∈ B) (hbB : b ∉ B) (hcB : c ∉ B) (ha'B : a' ∈ B) :
    {b, c} ⊆ G.zeroForcingClosure (insert c B) := by
  classical
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hnb_a : G.neighborFinset a = {b, c, a'} :=
    neighborFinset_eq_triple_of_degree_three G hdega hab hac ha' hbc_ne ha'b.symm ha'c.symm
  have hb_not_ins : b ∉ insert c B := by simp [hbc_ne, hbB]
  have hzf : G.ZeroForces (insert c B) a b := by
    refine ⟨Set.mem_insert_of_mem c haB, hb_not_ins, hab, fun w hw hwins ↦ ?_⟩
    have hwmem : w ∈ ({b, c, a'} : Finset V) := hnb_a ▸ (G.mem_neighborFinset a w).mpr hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    rcases hwmem with rfl | rfl | rfl
    · rfl
    · exact absurd (Set.mem_insert _ B) hwins
    · exact absurd (Set.mem_insert_of_mem c ha'B) hwins
  have hb_cl : b ∈ G.zeroForcingClosure (insert c B) :=
    G.zeroForcingStep_subset_zeroForcingClosure (insert c B)
      ((G.mem_zeroForcingStep _ b).mpr (Or.inr ⟨a, hzf⟩))
  have hc_cl : c ∈ G.zeroForcingClosure (insert c B) :=
    G.subset_zeroForcingClosure (insert c B) (Set.mem_insert _ B)
  intro x hx; rcases hx with rfl | rfl
  · exact hb_cl
  · exact hc_cl

/-- **Diamond rule**: if `{a, b, c, d}` induces a diamond in `G` with missing edge `{a, b}`,
`G.degree a = 3`, `G.degree d = 3`, `a ∈ B`, `b, c, d ∉ B`, and `a`'s outside neighbor `a'` lies
in `B`, then adding `c` to `B` forces `{b, d}` into `G.zeroForcingClosure (insert c B)`. -/
theorem diamondRule {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Set V}
    {a b c d a' : V} (hab_ne : a ≠ b)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (hdega : G.degree a = 3) (hdegd : G.degree d = 3)
    (ha' : G.Adj a a') (ha'c : a' ≠ c) (ha'd : a' ≠ d)
    (haB : a ∈ B) (hbB : b ∉ B) (hcB : c ∉ B) (hdB : d ∉ B) (ha'B : a' ∈ B) :
    {b, d} ⊆ G.zeroForcingClosure (insert c B) := by
  classical
  have hnb_a : G.neighborFinset a = {c, d, a'} :=
    neighborFinset_eq_triple_of_degree_three G hdega hac had ha'
      (G.ne_of_adj hcd) ha'c.symm ha'd.symm
  have hd_not_ins : d ∉ insert c B := by simp [(G.ne_of_adj hcd).symm, hdB]
  have hzf1 : G.ZeroForces (insert c B) a d := by
    refine ⟨Set.mem_insert_of_mem c haB, hd_not_ins, had, fun w hw hwins ↦ ?_⟩
    have hwmem : w ∈ ({c, d, a'} : Finset V) := hnb_a ▸ (G.mem_neighborFinset a w).mpr hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    rcases hwmem with rfl | rfl | rfl
    · exact absurd (Set.mem_insert _ B) hwins
    · rfl
    · exact absurd (Set.mem_insert_of_mem c ha'B) hwins
  have hd_step1 : d ∈ G.zeroForcingStep (insert c B) :=
    (G.mem_zeroForcingStep _ d).mpr (Or.inr ⟨a, hzf1⟩)
  have hd_cl : d ∈ G.zeroForcingClosure (insert c B) :=
    G.zeroForcingStep_subset_zeroForcingClosure _ hd_step1
  have hnb_d : G.neighborFinset d = {a, b, c} :=
    neighborFinset_eq_triple_of_degree_three G hdegd had.symm hbd.symm hcd.symm
      hab_ne (G.ne_of_adj hac) (G.ne_of_adj hbc)
  have hb_cl : b ∈ G.zeroForcingClosure (insert c B) := by
    by_cases hb1 : b ∈ G.zeroForcingStep (insert c B)
    · exact G.zeroForcingStep_subset_zeroForcingClosure _ hb1
    · have hzf2 : G.ZeroForces (G.zeroForcingStep (insert c B)) d b := by
        refine ⟨hd_step1, hb1, hbd.symm, fun w hw hw1 ↦ ?_⟩
        have hwmem : w ∈ ({a, b, c} : Finset V) := hnb_d ▸ (G.mem_neighborFinset d w).mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl | rfl
        · exact absurd (G.subset_zeroForcingStep _ (Set.mem_insert_of_mem c haB)) hw1
        · rfl
        · exact absurd (G.subset_zeroForcingStep _ (Set.mem_insert _ B)) hw1
      have hb_step2 : b ∈ (G.zeroForcingStep)^[2] (insert c B) := by
        rw [Function.iterate_succ_apply']; exact (G.mem_zeroForcingStep _ b).mpr (Or.inr ⟨d, hzf2⟩)
      exact (G.mem_zeroForcingClosure (insert c B) b).mpr ⟨2, hb_step2⟩
  intro x hx; rcases hx with rfl | rfl
  · exact hb_cl
  · exact hd_cl

end TriangleAndDiamondRules

/-! ### 5. Base Family Invariants ($C_3 \Box K_2$ and Diamond Necklaces $N_m$) -/

section BaseFamilyInvariants

private lemma degree_le_ncard_of_isZeroForcingSet_of_ne_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Set V}
    (hB : G.IsZeroForcingSet B) (hne : B ≠ Set.univ) :
    ∃ u : V, G.degree u ≤ B.ncard := by
  classical
  have hstep_ne : G.zeroForcingStep B ≠ B := by
    intro hfix
    have hiter : ∀ n : ℕ, (G.zeroForcingStep)^[n] B = B := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hcl : G.zeroForcingClosure B = B := by ext v; simp [mem_zeroForcingClosure, hiter]
    exact hne (hcl ▸ hB)
  have hdiff : (G.zeroForcingStep B \ B).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hempty
    exact hstep_ne
      (Set.Subset.antisymm (Set.sdiff_eq_empty.mp hempty) (G.subset_zeroForcingStep B))
  obtain ⟨v, hv_step, hvB⟩ := hdiff
  obtain ⟨u, hu⟩ := ((G.mem_zeroForcingStep B v).mp hv_step).resolve_left hvB
  refine ⟨u, ?_⟩
  let T : Finset V := insert u (G.neighborFinset u \ {v})
  have hT_sub : (T : Set V) ⊆ B := by
    intro w hw; dsimp only [T] at hw
    simp only [Finset.coe_insert, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | ⟨hadj, hwv⟩
    · exact hu.1
    · exact by_contra fun hwB ↦ hwv (hu.2.2.2 w ((G.mem_neighborFinset u w).mp hadj) hwB)
  have hu_not_nb : u ∉ G.neighborFinset u \ {v} := by simp
  have hv_nb : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hu.2.2.1
  have hT_card : T.card = G.degree u := by
    rw [Finset.card_insert_of_notMem hu_not_nb,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_nb),
      Finset.card_singleton, G.card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree u :=
      G.card_neighborFinset_eq_degree u ▸ Finset.card_pos.mpr ⟨v, hv_nb⟩
    omega
  rw [← hT_card, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hT_sub (Set.toFinite B)

/-- The triangular prism `prismC3K2` ($C_3 \Box K_2$) has zero forcing number `3`. -/
theorem prismC3K2_zeroForcingNumber_eq_three : prismC3K2.zeroForcingNumber = 3 := by
  classical
  refine le_antisymm ?_ ?_
  · let B : Set (Fin 3 × Fin 2) := {(0, 0), (1, 0), (0, 1)}
    let L : List ((Fin 3 × Fin 2) × (Fin 3 × Fin 2)) :=
      [((0, 0), (2, 0)), ((2, 0), (2, 1)), ((0, 1), (1, 1))]
    have hL : prismC3K2.IsForcingSeq B L := by
      intro i; fin_cases i <;>
        · refine ⟨by rw [forcingPrefix_def]; simp [B, L], by rw [forcingPrefix_def]; simp [B, L],
            by decide, fun w hw hwP ↦ ?_⟩
          rw [forcingPrefix_def] at hwP
          fin_cases w <;> simp_all [B, L]
    have huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ := by
      ext v; fin_cases v <;> simp [B, L]
    have hB_card : B.ncard = 3 := by
      have hfin : B = (({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 2)) :
          Set (Fin 3 × Fin 2)) := by ext x; simp [B]
      rw [hfin, Set.ncard_coe_finset]; decide
    exact (prismC3K2.zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_of_isForcingSeq hL huniv)).trans_eq hB_card
  · rw [le_zeroForcingNumber_iff]; intro B hB
    by_cases huniv : B = Set.univ
    · rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    · obtain ⟨u, hu⟩ := degree_le_ncard_of_isZeroForcingSet_of_ne_univ prismC3K2 hB huniv
      have hdeg : prismC3K2.degree u = 3 := by fin_cases u <;> decide
      omega

/-- The triangular prism `prismC3K2` ($C_3 \Box K_2$) has independence number `2`. -/
theorem prismC3K2_indepNum_eq_two : prismC3K2.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := prismC3K2.exists_isNIndepSet_indepNum; rw [← hs.card_eq]; by_contra hgt
    have hlt : (Finset.univ : Finset (Fin 2)).card < s.card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy, heq2⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := Prod.snd) hlt (fun _ _ ↦ Finset.mem_univ _)
    exact hs.isIndepSet hx hy hxy ((prismC3K2_adj x y).mpr
      (Or.inl ⟨fun h1 ↦ hxy (Prod.ext h1 heq2), heq2⟩))
  · let I : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1)}
    have hind : prismC3K2.IsIndepSet (I : Set (Fin 3 × Fin 2)) := by
      intro x hx y hy hxy
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · decide
      · decide
      · exact absurd rfl hxy
    exact le_trans (by decide : 2 ≤ I.card) hind.card_le_indepNum

/-! #### Forcing-Time Helpers for Forcing Sequences -/

/-- The round at which vertex `v` is forced along forcing sequence `L` starting from `B`
(`0` if `v ∈ B`, `i + 1` if `v` appears at index `i` of `L.map Prod.snd`, and `L.length + 1`
otherwise). -/
noncomputable def forcingTime {V : Type*} (B : Set V) (L : List (V × V)) (v : V) : ℕ := by
  classical
  exact if v ∈ B then 0
  else if v ∈ L.map Prod.snd then (L.map Prod.snd).idxOf v + 1
  else L.length + 1

/-- Definitional expansion of `forcingTime`. -/
lemma forcingTime_def {V : Type*} (B : Set V) (L : List (V × V)) (v : V) :
    forcingTime B L v =
      @ite _ (v ∈ B) (Classical.propDecidable _) 0
        (@ite _ (v ∈ L.map Prod.snd) (Classical.propDecidable _)
          (@List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq V)) v (L.map Prod.snd) + 1)
          (L.length + 1)) := by
  unfold forcingTime
  split_ifs <;> rfl

lemma forcingTime_lt_of_mem_forcingPrefix {V : Type*}
    {G : SimpleGraph V} {B : Set V} {L : List (V × V)} (hL : G.IsForcingSeq B L)
    {i : ℕ} (hi : i < L.length) {w : V} (hw : w ∈ forcingPrefix B L i) :
    forcingTime B L w < i + 1 := by
  unfold forcingTime; classical
  split_ifs with hwB hwL
  · exact Nat.zero_lt_succ i
  · rcases (mem_forcingPrefix B L i w).mp hw with hwB' | htake
    · exact absurd hwB' hwB
    · obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp htake
      obtain ⟨j, hj, hpj⟩ := List.mem_take_iff_getElem.mp hmem
      have hwj : (L.map Prod.snd)[j]'(by simp; omega) = p.2 := by simp [hpj]
      have hidx_eq : (L.map Prod.snd).idxOf p.2 = j := by
        rw [← hwj]; exact List.Nodup.idxOf_getElem hL.nodup_map_snd j (by simp; omega)
      omega
  · exfalso; rcases (mem_forcingPrefix B L i w).mp hw with hwB' | htake
    · exact hwB hwB'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htake
      exact hwL (List.mem_map.mpr ⟨p, List.mem_of_mem_take hp, rfl⟩)

lemma exists_forcingTime_witness {V : Type*}
    {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    {v : V} (hvB : v ∉ B) :
    ∃ u : V, G.Adj u v ∧ forcingTime B L u < forcingTime B L v ∧
      ∀ w : V, G.Adj u w → w ≠ v → forcingTime B L w < forcingTime B L v := by
  classical
  have hvL : v ∈ L.map Prod.snd := (huniv ▸ Set.mem_univ v).resolve_left hvB
  set i := (L.map Prod.snd).idxOf v
  have hi : i < L.length := by simpa [i] using (List.idxOf_lt_length_iff.mpr hvL)
  have hLv : L[i].2 = v := by
    have hget : (L.map Prod.snd)[i]'(List.idxOf_lt_length_iff.mpr hvL) = v :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvL)
    simpa [List.getElem_map] using hget
  have hτv : forcingTime B L v = i + 1 := by dsimp only [forcingTime]; split_ifs; rfl
  have hstep := hL ⟨i, hi⟩; simp only [Fin.getElem_fin] at hstep; rw [hLv] at hstep
  refine ⟨L[i].1, hstep.2.2.1, ?_, fun w hadj hwv ↦ ?_⟩
  · rw [hτv]; exact forcingTime_lt_of_mem_forcingPrefix hL hi hstep.1
  · rw [hτv]
    exact forcingTime_lt_of_mem_forcingPrefix hL hi
      (by_contra fun hw_not ↦ hwv (hstep.2.2.2 w hadj hw_not))


end BaseFamilyInvariants

end Papers.arxiv_2607_12890

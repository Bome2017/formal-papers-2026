module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCFoldSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Tsin Reverse-Preorder Loop (`tsinLoopProg`)

Implements and certifies the reverse-preorder Tsin absorb-eject vertex step `tsinVertexStep` and
loop `tsinLoopProg` simulating `tsinRun` in `≤ 20 * n + 6 * m` Word-RAM memory operations,
together with the disjoint-`cutBlock` degree potential bound `tsin_child_pot_le`.

## Main definitions

* `Papers.«arxiv-2605.13074».tsinVertexStep`, `Papers.«arxiv-2605.13074».tsinLoopProg`.

## Main results

* `Papers.«arxiv-2605.13074».tsin_child_pot_le`: uniform `≤ 2 * U.m` active-chain degree potential.
* `Papers.«arxiv-2605.13074».tsinLoop_spec`, `Papers.«arxiv-2605.13074».tsinLoopProg_realizes`:
  exact simulation of `tsinRun` with `O(n + m)` cost and `Basis.exact` realization certificate.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure degree-potential and reverse-preorder indexing helpers -/

private theorem cutDeg_le_sum_singletons (U : MultiGraph) (A : Finset (Fin U.n)) :
    U.cutDeg A ≤ ∑ x ∈ A, U.cutDeg {x} := by
  classical
  induction A using Finset.induction with
  | empty =>
    have h0 := U.cutDeg_union_disjoint (X := ∅) (Y := ∅) (Finset.disjoint_empty_left ∅)
    have hb0 : U.betweenDeg ∅ ∅ = 0 := by rw [U.betweenDeg_eq_card]; simp
    simp only [Finset.union_empty] at h0; simp; omega
  | @insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset (Fin U.n)) s := Finset.disjoint_singleton_left.mpr ha
    have hu := U.cutDeg_union_disjoint hdisj
    rw [Finset.singleton_union] at hu
    rw [Finset.sum_insert ha]
    omega

private theorem cutDeg_sum_disjoint (U : MultiGraph) {S : Finset (Fin U.n)}
    {B : Fin U.n → Finset (Fin U.n)}
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (B u) (B v)) :
    ∑ v ∈ S, U.cutDeg (B v) ≤ 2 * U.m := by
  classical
  have h1 : ∑ v ∈ S, U.cutDeg (B v) ≤ ∑ v ∈ S, ∑ x ∈ B v, U.cutDeg {x} :=
    Finset.sum_le_sum fun v _ => cutDeg_le_sum_singletons U (B v)
  have h2 : ∑ v ∈ S, ∑ x ∈ B v, U.cutDeg {x} = ∑ x ∈ S.biUnion B, U.cutDeg {x} :=
    (Finset.sum_biUnion fun u hu v hv hne => hdisj u hu v hv hne).symm
  have h3 : ∑ x ∈ S.biUnion B, U.cutDeg {x} ≤ ∑ x : Fin U.n, U.cutDeg {x} :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h4 : ∑ x : Fin U.n, U.cutDeg {x} = 2 * U.m := by
    have hsing : ∀ x : Fin U.n, U.cutDeg {x} =
        ∑ e : Fin U.m, (if U.ep1 e = x ∨ U.ep2 e = x then 1 else 0) := fun x => by
      rw [U.cutDeg_singleton x, Finset.card_filter]
    simp_rw [hsing]; rw [Finset.sum_comm]
    have he : ∀ e : Fin U.m,
        ∑ x : Fin U.n, (if U.ep1 e = x ∨ U.ep2 e = x then 1 else 0) = 2 := by
      intro e
      have hne : U.ep1 e ≠ U.ep2 e := U.no_loop e
      have hfilt : (Finset.univ.filter fun x : Fin U.n => U.ep1 e = x ∨ U.ep2 e = x) =
          {U.ep1 e, U.ep2 e} := by
        ext x; simp [eq_comm]
      rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
    simp [he, Nat.mul_comm]
  omega

private theorem cutBlock_subset_subtree {U : MultiGraph} (T : DFSTree U) (v : Fin U.n)
    (tl : List (Fin U.n)) : T.cutBlock v tl ⊆ T.subtree v := by
  cases tl with
  | nil => exact Finset.Subset.refl _
  | cons u _ => exact Finset.sdiff_subset

private theorem chainOK_cutBlock_disjoint {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)} (hch : ChainOK T st top P) :
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (T.cutBlock u (st.tail u)) (T.cutBlock v (st.tail v)) := by
  induction P generalizing top with
  | nil => intro _ h; simp at h
  | cons x rest ih =>
    obtain ⟨_, _, _, _, hx_tail, hch_x⟩ := hch
    have hhead_disj : ∀ z ∈ rest,
        Disjoint (T.cutBlock x (st.tail x)) (T.cutBlock z (st.tail z)) := by
      intro z hz
      cases hrest : rest with
      | nil => rw [hrest] at hz; simp at hz
      | cons y rest' =>
        rw [hrest] at hx_tail hch_x hz
        rw [hx_tail]
        have hz_y : z ∈ T.subtree y := by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact T.self_mem_subtree z
          · exact (chainOK_mem_props hch_x.2.2.2.2.2 z hz').1
        have hsub_z : T.cutBlock z (st.tail z) ⊆ T.subtree y :=
          Finset.Subset.trans (cutBlock_subset_subtree T z (st.tail z))
            (T.subtree_subset_of_mem hz_y)
        exact Disjoint.mono_right hsub_z Finset.sdiff_disjoint
    intro u hu v hv huv
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact absurd rfl huv
    · exact hhead_disj v hv'
    · exact (hhead_disj u hu').symm
    · exact ih hch_x u hu' v hv' huv

private theorem subChainOK_cutBlock_disjoint {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {c : Fin U.n} {P : List (Fin U.n)} (hsub : SubChainOK T st c P) :
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (T.cutBlock u (st.tail u)) (T.cutBlock v (st.tail v)) := by
  cases P with
  | nil => intro _ h; simp at h
  | cons x rest =>
    obtain ⟨_, _, _, hx_tail, hch_x⟩ := hsub
    have hhead_disj : ∀ z ∈ rest,
        Disjoint (T.cutBlock x (st.tail x)) (T.cutBlock z (st.tail z)) := by
      intro z hz
      cases hrest : rest with
      | nil => rw [hrest] at hz; simp at hz
      | cons y rest' =>
        rw [hrest] at hx_tail hch_x hz
        rw [hx_tail]
        have hz_y : z ∈ T.subtree y := by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact T.self_mem_subtree z
          · exact (chainOK_mem_props hch_x.2.2.2.2.2 z hz').1
        have hsub_z : T.cutBlock z (st.tail z) ⊆ T.subtree y :=
          Finset.Subset.trans (cutBlock_subset_subtree T z (st.tail z))
            (T.subtree_subset_of_mem hz_y)
        exact Disjoint.mono_right hsub_z Finset.sdiff_disjoint
    intro u hu v hv huv
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact absurd rfl huv
    · exact hhead_disj v hv'
    · exact (hhead_disj u hu').symm
    · exact chainOK_cutBlock_disjoint hch_x u hu' v hv' huv

private theorem tsin_child_pot_le {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    {st : TsinState U} {k : ℕ} (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k) :
    U.cutDeg {w} + ((L.children w).map fun c => ((tsinActive st c).map st.curDeg).sum).sum ≤
      2 * U.m := by
  classical
  have hcs_sub : ∀ c ∈ L.children w, c ∈ T.childrenSet w := fun c hc =>
    (L.mem_children_iff w c).mp hc
  have hsub_c : ∀ c ∈ L.children w, k + 1 ≤ T.tin c ∧ SubChainOK T st c (tsinActive st c) := by
    intro c hc
    have hcp := (T.mem_childrenSet w c).mp (hcs_sub c hc)
    have htc : k + 1 ≤ T.tin c := by
      have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
    exact ⟨htc, subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)⟩
  set flat := (L.children w).flatMap (tsinActive st)
  have hflat_nd : flat.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c hc => subChainOK_nodup (hsub_c c hc).2, ?_⟩
    exact (L.children_nodup w).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne x hx₁ hx₂ =>
      Finset.disjoint_left.mp
        (T.disjoint_subtree_children (hcs_sub c₁ hc₁) (hcs_sub c₂ hc₂) hne)
        (subChainOK_mem (hsub_c c₁ hc₁).2 x hx₁).1
        (subChainOK_mem (hsub_c c₂ hc₂).2 x hx₂).1
  have hw_not_flat : w ∉ flat := by
    intro hw_m
    obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp hw_m
    have htc := (hsub_c c hc).1
    have hw_sub := (T.mem_subtree_iff c w).mp (subChainOK_mem (hsub_c c hc).2 w hwc).1
    rw [DFSTree.inSubtree_iff] at hw_sub; omega
  let B : Fin U.n → Finset (Fin U.n) := fun u => if u = w then {w} else T.cutBlock u (st.tail u)
  let S : Finset (Fin U.n) := insert w flat.toFinset
  have hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (B u) (B v) := by
    have hw_disj : ∀ v ∈ flat, Disjoint {w} (T.cutBlock v (st.tail v)) := by
      intro v hv
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
      have htc := (hsub_c c hc).1
      rw [Finset.disjoint_singleton_left]
      intro hwm
      have hw_sub := T.subtree_subset_of_mem (subChainOK_mem (hsub_c c hc).2 v hvc).1
        (cutBlock_subset_subtree T v (st.tail v) hwm)
      have hw' := (T.mem_subtree_iff c w).mp hw_sub; rw [DFSTree.inSubtree_iff] at hw'; omega
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · have hv_f : v ∈ flat := List.mem_toFinset.mp hv'
      simp only [B, ↓reduceIte, huv.symm]; exact hw_disj v hv_f
    · have hu_f : u ∈ flat := List.mem_toFinset.mp hu'
      simp only [B, ↓reduceIte, huv]; exact (hw_disj u hu_f).symm
    · have hu_f : u ∈ flat := List.mem_toFinset.mp hu'
      have hv_f : v ∈ flat := List.mem_toFinset.mp hv'
      have huw : u ≠ w := fun h => hw_not_flat (h ▸ hu_f)
      have hvw : v ≠ w := fun h => hw_not_flat (h ▸ hv_f)
      simp only [B, huw, hvw, ↓reduceIte]
      obtain ⟨c₁, hc₁, huc₁⟩ := List.mem_flatMap.mp hu_f
      obtain ⟨c₂, hc₂, hvc₂⟩ := List.mem_flatMap.mp hv_f
      by_cases hcc : c₁ = c₂
      · subst hcc; exact subChainOK_cutBlock_disjoint (hsub_c c₁ hc₁).2 u huc₁ v hvc₂ huv
      · have hsub_u : T.cutBlock u (st.tail u) ⊆ T.subtree c₁ :=
          Finset.Subset.trans (cutBlock_subset_subtree T u (st.tail u))
            (T.subtree_subset_of_mem (subChainOK_mem (hsub_c c₁ hc₁).2 u huc₁).1)
        have hsub_v : T.cutBlock v (st.tail v) ⊆ T.subtree c₂ :=
          Finset.Subset.trans (cutBlock_subset_subtree T v (st.tail v))
            (T.subtree_subset_of_mem (subChainOK_mem (hsub_c c₂ hc₂).2 v hvc₂).1)
        exact Disjoint.mono hsub_u hsub_v
          (T.disjoint_subtree_children (hcs_sub c₁ hc₁) (hcs_sub c₂ hc₂) hcc)
  have hsum_le := cutDeg_sum_disjoint U hdisj
  have hw_not_f : w ∉ flat.toFinset := by simp [hw_not_flat]
  rw [Finset.sum_insert hw_not_f] at hsum_le
  have hBw : U.cutDeg (B w) = U.cutDeg {w} := by simp [B]
  have hsum_flat : ∑ v ∈ flat.toFinset, U.cutDeg (B v) =
      ((L.children w).map fun c => ((tsinActive st c).map st.curDeg).sum).sum := by
    have hcongr : ∑ v ∈ flat.toFinset, U.cutDeg (B v) = ∑ v ∈ flat.toFinset, st.curDeg v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvf : v ∈ flat := List.mem_toFinset.mp hv
      have hvw : v ≠ w := fun h => hw_not_flat (h ▸ hvf)
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hvf
      have htc := (hsub_c c hc).1
      have hv' := (T.mem_subtree_iff c v).mp (subChainOK_mem (hsub_c c hc).2 v hvc).1
      rw [DFSTree.inSubtree_iff] at hv'
      simp only [B, hvw, ↓reduceIte]
      exact (hinv.curDeg_eq v (by omega)).symm
    rw [hcongr, List.sum_toFinset _ hflat_nd]
    dsimp only [flat]
    rw [List.map_flatMap]
    induction (L.children w) with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [hBw, hsum_flat] at hsum_le
  exact hsum_le

private theorem sum_order_reverse_eq_csrOffset {U : MultiGraph} {T : DFSTree U}
    {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    (adj : Fin U.n → List (Fin U.n)) :
    (order.reverse.map fun w => (adj w).length).sum = csrOffset adj U.n := by
  have hnd_ord : order.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    apply Fin.ext
    have h1 := htin_ord i.val i.isLt; have h2 := htin_ord j.val j.isLt
    dsimp only at heq; rw [heq] at h1; omega
  have hmem_ord : ∀ v : Fin U.n, v ∈ order := fun v => by
    have hv_lt : T.tin v < order.length := by rw [hlen]; exact T.tin_lt v
    have heq : order[T.tin v]'hv_lt = v := T.tin_inj (htin_ord (T.tin v) hv_lt)
    exact heq ▸ List.getElem_mem hv_lt
  have hnd_rev : order.reverse.Nodup := List.nodup_reverse.mpr hnd_ord
  have hfin_rev : order.reverse.toFinset = Finset.univ := by
    ext v; simp [hmem_ord v]
  have hfin_fr : (List.finRange U.n).toFinset = Finset.univ := by
    ext v; simp
  have h1 := List.sum_toFinset (fun w => (adj w).length) hnd_rev
  have h2 := List.sum_toFinset (fun w => (adj w).length) (List.nodup_finRange U.n)
  rw [hfin_rev] at h1; rw [hfin_fr] at h2
  rw [← h1, h2]
  unfold csrOffset; rw [List.take_of_length_le (by simp)]

/-! ### Reverse-preorder Tsin vertex step and loop (`tsinLoopProg`) -/

/-- Single reverse-preorder vertex step executing Tsin's absorb-eject transitions. -/
def tsinVertexStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) × ℕ → Memory.Prog ℕ
  | (((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), n))), stp) => do
    let k := n - 1 - stp
    let w ← Memory.read (preB + k)
    let deg0 ← Memory.read (degB + w)
    let uj0 ← Memory.read (upOffB + w)
    let uj1 ← Memory.read (upOffB + w + 1)
    let (_, _, low1) ← tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, k))
    let cj0 ← Memory.read (chOffB + w)
    let cj1 ← Memory.read (chOffB + w + 1)
    let (_, _, deg2, low2, pHead2) ← tsinChildProg
      ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w, n)), (cj0, cj1, deg0, low1, n))
    let ij0 ← Memory.read (inOffB + w)
    let ij1 ← Memory.read (inOffB + w + 1)
    let (_, _, deg3, pHead3) ← tsinInBackProg
      ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w, n))), (ij0, ij1, deg2, pHead2))
    Memory.write (curDegB + w) deg3
    Memory.write (lowptB + w) low2
    Memory.write (nextB + w) pHead3
    pure (stp + 1)

/-- Realization precondition for `tsinVertexStep`. -/
@[expose] def tsinVertexSafe (wBit : ℕ)
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) × ℕ) (s : Memory.State) : Prop :=
  let (((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
    (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), n))), stp) := d
  let k := n - 1 - stp
  let w := s.mem (preB + k)
  let deg0 := s.mem (degB + w)
  let uj0 := s.mem (upOffB + w)
  let uj1 := s.mem (upOffB + w + 1)
  let pUp := tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, k))
  let low1 := ((Memory.spec 0).clientResult s pUp).2.2
  let s1 := (Memory.spec 0).clientState s pUp
  let cj0 := s1.mem (chOffB + w)
  let cj1 := s1.mem (chOffB + w + 1)
  let pCh := tsinChildProg
    ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w, n)), (cj0, cj1, deg0, low1, n))
  let rCh := (Memory.spec 0).clientResult s1 pCh
  let s2 := (Memory.spec 0).clientState s1 pCh
  let ij0 := s2.mem (inOffB + w)
  let ij1 := s2.mem (inOffB + w + 1)
  let pIn := tsinInBackProg
    ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w, n))),
      (ij0, ij1, rCh.2.2.1, rCh.2.2.2.2))
  1 ≤ n ∧ stp ≤ n - 1 ∧
  Fits wBit (preB + k) ∧ Fits wBit (degB + w) ∧ Fits wBit (upOffB + w + 1) ∧
  Fits wBit (chOffB + w + 1) ∧ Fits wBit (inOffB + w + 1) ∧
  Fits wBit (curDegB + w) ∧ Fits wBit (lowptB + w) ∧ Fits wBit (nextB + w) ∧
  Fits wBit (stp + 1) ∧
  tsinUpBackProgSafe wBit ((upEdgeB, tinB), (uj0, uj1, k)) s ∧
  tsinChildProgSafe wBit
    ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w, n)), (cj0, cj1, deg0, low1, n)) s1 ∧
  tsinInBackProgSafe wBit
    ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w, n))),
      (ij0, ij1, rCh.2.2.1, rCh.2.2.2.2)) s2 ∧
  (Memory.spec 0).clientState s2 pIn = (Memory.spec 0).clientState s2 pIn

theorem tsinVertexStep_realizes :
    Realizes .exact tsinVertexStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ)) tsinVertexSafe (fun _ _ => 0) := by
  unfold tsinVertexStep
  realize [tsinUpBackProg_realizes, tsinChildProg_realizes, tsinInBackProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨preB, degB⟩, ⟨tinB, toutB⟩⟩, ⟨⟨upOffB, upEdgeB⟩, ⟨chOffB, chEdgeB⟩⟩⟩,
      ⟨⟨⟨inOffB, inEdgeB⟩, ⟨lowptB, curDegB⟩⟩, ⟨⟨dsuParB, nextB⟩, n⟩⟩⟩, stp⟩
    dsimp only [tsinVertexSafe] at h ⊢
    obtain ⟨h1n, hst, hfpre, hfdeg, hfup, hfch, hfin, hfcd, hflp, hfnx, hfst,
      hupS, hchS, hinS, _⟩ := h
    first
    | exact h1n
    | exact hst
    | exact hfpre
    | exact hfdeg
    | exact hfup.of_le (by omega)
    | exact hfch.of_le (by omega)
    | exact hfin.of_le (by omega)
    | exact hfcd
    | exact hflp
    | exact hfnx
    | exact hfst
    | exact hupS
    | exact hchS
    | exact hinS)

/-- Main reverse-preorder Tsin loop over all DFS vertices. -/
@[expose] def tsinLoopProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) → Memory.Prog ℕ
  | env => iterate tsinVertexStep env env.2.2.2 0

theorem tsinLoopProg_realizes :
    Realizes .exact tsinLoopProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))))
      (WordEncoding.encode (α := ℕ))
      (fun wBit env s => iterationSafe tsinVertexStep tsinVertexSafe wBit env env.2.2.2 0 s)
      (fun _ _ => 0) := by
  unfold tsinLoopProg
  realize [tsinVertexStep_realizes]
  refine iterationSafe_map (step := tsinVertexStep) (safe := tsinVertexSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

private theorem tsin_child_fold_pot_le {U : MultiGraph} {T : DFSTree U}
    (L : TsinLists U T) {st : TsinState U} {rem : ℕ} {w : Fin U.n}
    (hinv : TsinInv T st (rem + 1)) (hua : UnabsorbedActive T st (rem + 1))
    (hw_tin : T.tin w = rem) (low1 : ℕ) :
    let res3 := (L.children w).foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)
    res3.1 + (res3.2.2.1.map st.curDeg).sum ≤ 2 * U.m := by
  have hpot_le : U.cutDeg {w} +
      ((L.children w).map fun c => ((tsinActive st c).map st.curDeg).sum).sum ≤ 2 * U.m :=
    tsin_child_pot_le L hinv hw_tin
  have hcs_sub : ∀ c ∈ L.children w, c ∈ T.childrenSet w := fun c hc =>
    (L.mem_children_iff w c).mp hc
  have hsum_le : ∀ Q : List (Fin U.n), (Q.map fun v => st.curDeg v - 2).sum ≤
      (Q.map st.curDeg).sum := fun Q => by
    induction Q with | nil => simp | cons _ _ ihq => simp; omega
  have hgo_pot : ∀ (cs : List (Fin U.n)), (∀ c ∈ cs, c ∈ L.children w) → cs.Nodup →
      let acc := cs.foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)
      acc.1 + (acc.2.2.1.map st.curDeg).sum ≤
        U.cutDeg {w} + (cs.map fun c => ((tsinActive st c).map st.curDeg).sum).sum := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton cs c ihc =>
      intro hsub_cs hnd_cs
      rw [List.nodup_append] at hnd_cs
      have h1 := ihc (fun x hx => hsub_cs x (List.mem_append_left _ hx)) hnd_cs.1
      have hc_in := hsub_cs c (by simp)
      have hcp := (T.mem_childrenSet w c).mp (hcs_sub c hc_in)
      have htc : rem + 1 ≤ T.tin c := by
        have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
      have hsub_c := subChainOK_of_active
        (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
      have hPc_ge : ∀ v ∈ tsinActive st c, 2 ≤ st.curDeg v := fun v hv => by
        have := (subChainOK_mem hsub_c v hv).2.1; omega
      have hs3' := step3_unabsorbed_and_card hinv hua hw_tin
        (fun x hx => hcs_sub x (hsub_cs x (List.mem_append_left _ hx))) hnd_cs.1
        low1 (U.cutDeg {w})
      generalize hacc : cs.foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent) = acc
      rcases acc with ⟨dg, lw, P, pr⟩
      rw [hacc] at h1 hs3'
      dsimp only at h1 hs3'
      have hP_ge : ∀ v ∈ P, 2 ≤ st.curDeg v := fun v hv => by
        rcases hs3'.2.2 with hnil | ⟨c', _, hsub', _⟩
        · rw [hnil] at hv; simp at hv
        · have := (subChainOK_mem hsub' v hv).2.1; omega
      rw [List.foldl_append, hacc, List.foldl_cons, List.foldl_nil,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [tsinChildStep_eq]
      split_ifs
      · dsimp only
        rw [(tsinAbsorbList_props w st.curDeg dg pr P hP_ge).1]
        have := hsum_le P; omega
      · dsimp only
        rw [(tsinAbsorbList_props w st.curDeg dg pr (tsinActive st c) hPc_ge).1]
        have := hsum_le (tsinActive st c); omega
  exact le_trans (hgo_pot (L.children w) (fun _ h => h) (L.children_nodup w)) hpot_le

private theorem tsinVertexStep_exec
    {wBit preB degB tinB toutB upOffB upEdgeB chOffB chEdgeB inOffB inEdgeB
      lowptB curDegB dsuParB nextB n rem step wv deg0 uj0 uj1 cj0 cj1 ij0 ij1
      low1 deg2 low2 pHead2 deg3 pHead3 cUp cCh cIn : ℕ}
    {t t2 t3 : Memory.State}
    (hn : 0 < n) (hk_eq : n - 1 - step = rem) (hstep_lt : step < n) (hw_lt : wv < n)
    (hpre_lt : preB + n ≤ lowptB) (hdeg_lt : degB + n ≤ lowptB)
    (huo_lt : upOffB + n + 1 ≤ lowptB) (hco_lt : chOffB + n + 1 ≤ lowptB)
    (hio_lt : inOffB + n + 1 ≤ lowptB) (hlc : lowptB + n ≤ curDegB)
    (hcd_dp : curDegB + n ≤ dsuParB) (hdp_nx : dsuParB + n ≤ nextB)
    (hfr_t : nextB + n ≤ t.frontier) (hfr2 : t2.frontier = t.frontier)
    (hfr3 : t3.frontier = t2.frontier)
    (hfit_nx : Fits wBit (nextB + n)) (hfit_deg3 : Fits wBit deg3)
    (hfit_low2 : Fits wBit low2) (hfit_ph3 : Fits wBit pHead3)
    (hw_mem : t.mem (preB + rem) = wv) (hdeg_mem : t.mem (degB + wv) = deg0)
    (huj0 : t.mem (upOffB + wv) = uj0) (huj1 : t.mem (upOffB + wv + 1) = uj1)
    (hcj0 : t.mem (chOffB + wv) = cj0) (hcj1 : t.mem (chOffB + wv + 1) = cj1)
    (hij0 : t2.mem (inOffB + wv) = ij0) (hij1 : t2.mem (inOffB + wv + 1) = ij1)
    (hup_safe : tsinUpBackProgSafe wBit ((upEdgeB, tinB), (uj0, uj1, rem)) t)
    (hup_vh : (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
      (tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, rem)))))
    (hup_mc : memoryCost (tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, rem))) t ≤ cUp)
    (hup_res : (Memory.spec 0).clientResult t
      (tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, rem))) = (uj1, uj1, low1))
    (hup_st : (Memory.spec 0).clientState t
      (tsinUpBackProg ((upEdgeB, tinB), (uj0, uj1, rem))) = t)
    (hch_safe : tsinChildProgSafe wBit
      ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, wv, n)),
        (cj0, cj1, deg0, low1, n)) t)
    (hch_vh : (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
      (tsinChildProg ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, wv, n)),
        (cj0, cj1, deg0, low1, n)))))
    (hch_mc : memoryCost
      (tsinChildProg ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, wv, n)),
        (cj0, cj1, deg0, low1, n))) t ≤ cCh)
    (hch_res : (Memory.spec 0).clientResult t
      (tsinChildProg ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, wv, n)),
        (cj0, cj1, deg0, low1, n))) = (cj1, cj1, deg2, low2, pHead2))
    (hch_st : (Memory.spec 0).clientState t
      (tsinChildProg ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, wv, n)),
        (cj0, cj1, deg0, low1, n))) = t2)
    (hin_safe : tsinInBackProgSafe wBit
      ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (wv, n))),
        (ij0, ij1, deg2, pHead2)) t2)
    (hin_vh : (Memory.spec wBit).ValidHistory t2 ((Memory.spec wBit).clientHistory t2
      (tsinInBackProg ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (wv, n))),
        (ij0, ij1, deg2, pHead2)))))
    (hin_mc : memoryCost
      (tsinInBackProg ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (wv, n))),
        (ij0, ij1, deg2, pHead2))) t2 ≤ cIn)
    (hin_res : (Memory.spec 0).clientResult t2
      (tsinInBackProg ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (wv, n))),
        (ij0, ij1, deg2, pHead2))) = (ij1, ij1, deg3, pHead3))
    (hin_st : (Memory.spec 0).clientState t2
      (tsinInBackProg ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (wv, n))),
        (ij0, ij1, deg2, pHead2))) = t3) :
    let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), n)))
    let m1 := Function.update t3.mem (curDegB + wv) deg3
    let m2 := Function.update m1 (lowptB + wv) low2
    let t4 : Memory.State := ⟨Function.update m2 (nextB + wv) pHead3, t3.frontier⟩
    tsinVertexSafe wBit (env, step) t ∧
    (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
      (tsinVertexStep (env, step))) ∧
    memoryCost (tsinVertexStep (env, step)) t ≤ 11 + cUp + cCh + cIn ∧
    (Memory.spec 0).clientResult t (tsinVertexStep (env, step)) = step + 1 ∧
    (Memory.spec 0).clientState t (tsinVertexStep (env, step)) = t4 := by
  let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
    (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), n)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tsinVertexSafe, env]; rw [hk_eq, hw_mem, hdeg_mem, huj0, huj1, hup_res, hup_st]
    dsimp only; rw [hcj0, hcj1]
    refine ⟨hn, by omega, hfit_nx.of_le (by omega), hfit_nx.of_le (by omega),
      hfit_nx.of_le (by omega), hfit_nx.of_le (by omega), hfit_nx.of_le (by omega),
      hfit_nx.of_le (by omega), hfit_nx.of_le (by omega), hfit_nx.of_le (by omega),
      hfit_nx.of_le (by omega), hup_safe, hch_safe, ?_, rfl⟩
    rw [hch_res, hch_st]; dsimp only; rw [hij0, hij1]; exact hin_safe
  · unfold tsinVertexStep; dsimp only [env]; rw [hk_eq]
    refine validHistory_read_bind (by omega) ?_; rw [hw_mem]
    refine validHistory_read_bind (by omega) ?_; rw [hdeg_mem]
    refine validHistory_read_bind (by omega) ?_; rw [huj0]
    refine validHistory_read_bind (by omega) ?_; rw [huj1]
    refine validHistory_bind_step hup_vh ?_; rw [hup_res, hup_st]; dsimp only
    refine validHistory_read_bind (by omega) ?_; rw [hcj0]
    refine validHistory_read_bind (by omega) ?_; rw [hcj1]
    refine validHistory_bind_step hch_vh ?_; rw [hch_res, hch_st]; dsimp only
    refine validHistory_read_bind (by rw [hfr2]; omega) ?_; rw [hij0]
    refine validHistory_read_bind (by rw [hfr2]; omega) ?_; rw [hij1]
    refine validHistory_bind_step hin_vh ?_; rw [hin_res, hin_st]; dsimp only
    refine validHistory_write_bind (by rw [hfr3, hfr2]; omega) hfit_deg3 ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr3, hfr2]; omega) hfit_low2 ?_
    exact validHistory_write_bind (by dsimp only; rw [hfr3, hfr2]; omega) hfit_ph3
      (validHistory_pure _ _ _)
  · unfold tsinVertexStep; dsimp only [env]; rw [hk_eq]
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hw_mem,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdeg_mem,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, huj0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, huj1,
      memoryCost_bind', hup_res, hup_st]
    dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcj0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcj1,
      memoryCost_bind', hch_res, hch_st]
    dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hij0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hij1,
      memoryCost_bind', hin_res, hin_st]
    dsimp only
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega
  · unfold tsinVertexStep; dsimp only [env]; rw [hk_eq]
    rw [clientResult_bind_read, hw_mem, clientResult_bind_read, hdeg_mem,
      clientResult_bind_read, huj0, clientResult_bind_read, huj1,
      clientResult_bind, hup_res, hup_st]
    dsimp only
    rw [clientResult_bind_read, hcj0, clientResult_bind_read, hcj1,
      clientResult_bind, hch_res, hch_st]
    dsimp only
    rw [clientResult_bind_read, hij0, clientResult_bind_read, hij1,
      clientResult_bind, hin_res, hin_st]
    dsimp only
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · unfold tsinVertexStep; dsimp only [env]; rw [hk_eq]
    rw [clientState_bind_read, hw_mem, clientState_bind_read, hdeg_mem,
      clientState_bind_read, huj0, clientState_bind_read, huj1,
      clientState_bind, hup_res, hup_st]
    dsimp only
    rw [clientState_bind_read, hcj0, clientState_bind_read, hcj1,
      clientState_bind, hch_res, hch_st]
    dsimp only
    rw [clientState_bind_read, hij0, clientState_bind_read, hij1,
      clientState_bind, hin_res, hin_st]
    dsimp only
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_pure]

private theorem tsinVertexStep_spec {U : MultiGraph} (hn : 0 < U.n) (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (hroot : T.root = ⟨0, hn⟩)
    {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {wBit preB degB tinB toutB upOffB upEdgeB chOffB chEdgeB inOffB inEdgeB
      lowptB curDegB dsuParB nextB : ℕ}
    (hpre_lt : preB + U.n ≤ lowptB) (hdeg_lt : degB + U.n ≤ lowptB)
    (htin_lt : tinB + U.n ≤ lowptB) (htout_lt : toutB + U.n ≤ lowptB)
    (huo_lt : upOffB + U.n + 1 ≤ lowptB)
    (hue_lt : upEdgeB + (upBackPairsOf T).length ≤ lowptB)
    (hco_lt : chOffB + U.n + 1 ≤ lowptB)
    (hce_lt : chEdgeB + (U.n - 1) ≤ lowptB)
    (hio_lt : inOffB + U.n + 1 ≤ lowptB)
    (hie_lt : inEdgeB + (inBackPairsOf T).length ≤ lowptB)
    (hlc : lowptB + U.n ≤ curDegB) (hcd_dp : curDegB + U.n ≤ dsuParB)
    (hdp_nx : dsuParB + U.n ≤ nextB)
    (hfit : Fits wBit (nextB + U.n + 2 * U.m + 4))
    {s t : Memory.State} (hfr : nextB + U.n ≤ s.frontier) (hfr_t : t.frontier = s.frontier)
    (hpre : FinAt order preB s.mem)
    (hdeg : ∀ v : Fin U.n, s.mem (degB + v.val) = U.cutDeg {v})
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (toutB + v.val) = T.tout v)
    (hcsr_up : CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s.mem)
    (hcsr_ch : CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s.mem)
    (hcsr_in : CSRAt (adjFromPairs U.n (inBackPairsOf T)) inOffB inEdgeB s.mem)
    {rem step : ℕ} (hsum : step + (rem + 1) = U.n)
    {st : TsinState U} (hinv : TsinInv T st (rem + 1)) (hua : UnabsorbedActive T st (rem + 1))
    (hlp_t : ∀ u : Fin U.n, rem + 1 ≤ T.tin u → t.mem (lowptB + u.val) = st.lowpt u)
    (hcd_t : ∀ u : Fin U.n, rem + 1 ≤ T.tin u → t.mem (curDegB + u.val) = st.curDeg u)
    (hnx_t : ∀ u : Fin U.n, rem + 1 ≤ T.tin u →
      t.mem (nextB + u.val) = match st.tail u with | [] => U.n | v :: _ => v.val)
    (hdsu_t : ∀ x : Fin U.n, t.mem (dsuParB + x.val) = (st.dsuParent x).val)
    (hout_t : ∀ a, a < lowptB ∨ nextB + U.n ≤ a → t.mem a = s.mem a) :
    let L := tsinListsOfTree T hroot order hlen htin_ord
    let adjUp := adjFromPairs U.n (upBackPairsOf T)
    let adjCh := adjFromPairs U.n (childPairsOf T)
    let adjIn := adjFromPairs U.n (inBackPairsOf T)
    let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
    let w : Fin U.n := order[rem]'(by omega)
    let st' := tsinProcessVertex L st w
    let t' := (Memory.spec 0).clientState t (tsinVertexStep (env, step))
    tsinVertexSafe wBit (env, step) t ∧
    (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
      (tsinVertexStep (env, step))) ∧
    memoryCost (tsinVertexStep (env, step)) t ≤
      11 + 2 * (adjUp w).length + 4 * (adjCh w).length + 4 * (adjIn w).length +
        5 * (absorbedCard st'.dsuParent - absorbedCard st.dsuParent) ∧
    absorbedCard st.dsuParent ≤ absorbedCard st'.dsuParent ∧
    (Memory.spec 0).clientResult t (tsinVertexStep (env, step)) = step + 1 ∧
    t'.frontier = s.frontier ∧
    TsinInv T st' rem ∧ UnabsorbedActive T st' rem ∧
    (∀ u : Fin U.n, rem ≤ T.tin u → t'.mem (lowptB + u.val) = st'.lowpt u) ∧
    (∀ u : Fin U.n, rem ≤ T.tin u → t'.mem (curDegB + u.val) = st'.curDeg u) ∧
    (∀ u : Fin U.n, rem ≤ T.tin u →
      t'.mem (nextB + u.val) = match st'.tail u with | [] => U.n | v :: _ => v.val) ∧
    (∀ x : Fin U.n, t'.mem (dsuParB + x.val) = (st'.dsuParent x).val) ∧
    (∀ a, a < lowptB ∨ nextB + U.n ≤ a → t'.mem a = s.mem a) := by
  let L := tsinListsOfTree T hroot order hlen htin_ord
  let adjUp : Fin U.n → List (Fin U.n) := adjFromPairs U.n (upBackPairsOf T)
  let adjCh : Fin U.n → List (Fin U.n) := adjFromPairs U.n (childPairsOf T)
  let adjIn : Fin U.n → List (Fin U.n) := adjFromPairs U.n (inBackPairsOf T)
  let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
    (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
  have hk_eq : U.n - 1 - step = rem := by omega
  have hk_lt : rem < order.length := by omega
  let w : Fin U.n := order[rem]'hk_lt
  have hw_tin : T.tin w = rem := htin_ord rem hk_lt
  set st' := tsinProcessVertex L st w
  have hinv' : TsinInv T st' rem := tsinInv_step h2 L hinv hw_tin
  have hua' : UnabsorbedActive T st' rem := unabsorbedActive_step L hinv hua hw_tin
  have hro : ∀ a < lowptB, t.mem a = s.mem a := fun a ha => hout_t a (Or.inl ha)
  have hw_mem : t.mem (preB + rem) = w.val := (hro _ (by omega)).trans (hpre rem hk_lt)
  have hdeg_mem : t.mem (degB + w.val) = U.cutDeg {w} :=
    (hro _ (by have := w.isLt; omega)).trans (hdeg w)
  have hti_t : ∀ v : Fin U.n, t.mem (tinB + v.val) = T.tin v := fun v =>
    (hro _ (by have := v.isLt; omega)).trans (htin v)
  have hto_t : ∀ v : Fin U.n, t.mem (toutB + v.val) = T.tout v := fun v =>
    (hro _ (by have := v.isLt; omega)).trans (htout v)
  have hcsr_up_t : CSRAt adjUp upOffB upEdgeB t.mem :=
    csrAt_of_eqOn hcsr_up (le_of_eq (csrOffset_adjFromPairs_full (upBackPairsOf T)))
      (fun a _ ha2 => hro a (by omega)) (fun a _ ha2 => hro a (by omega))
  have hcsr_ch_t : CSRAt adjCh chOffB chEdgeB t.mem :=
    csrAt_of_eqOn hcsr_ch (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_childPairsOf]))
      (fun a _ ha2 => hro a (by omega)) (fun a _ ha2 => hro a (by omega))
  have hcsr_in_t : CSRAt adjIn inOffB inEdgeB t.mem :=
    csrAt_of_eqOn hcsr_in (le_of_eq (csrOffset_adjFromPairs_full (inBackPairsOf T)))
      (fun a _ ha2 => hro a (by omega)) (fun a _ ha2 => hro a (by omega))
  have huj0 : t.mem (upOffB + w.val) = csrOffset adjUp w.val :=
    hcsr_up_t.1 w.val (le_of_lt w.isLt)
  have huj1 : t.mem (upOffB + w.val + 1) = csrOffset adjUp (w.val + 1) := by
    have := hcsr_up_t.1 (w.val + 1) (Nat.succ_le_of_lt w.isLt)
    simpa [Nat.add_assoc] using this
  -- Step A: tsinUpBackProg
  have hup := tsinUpBack_spec hroot hlen htin_ord
    (upOffB := upOffB) (upEdgeB := upEdgeB) (tinB := tinB)
    (hfit.of_le (by omega)) (by omega) (by omega) hcsr_up_t hti_t w rem
  set low1 := (L.upBack w).foldl (tsinUpBackStep T) rem
  have hlow1_eq : low1 = (L.upBack w).foldl (tsinUpBackStep T) (T.tin w) := by rw [hw_tin]
  have hcj0 : t.mem (chOffB + w.val) = csrOffset adjCh w.val :=
    hcsr_ch_t.1 w.val (le_of_lt w.isLt)
  have hcj1 : t.mem (chOffB + w.val + 1) = csrOffset adjCh (w.val + 1) := by
    have := hcsr_ch_t.1 (w.val + 1) (Nat.succ_le_of_lt w.isLt)
    simpa [Nat.add_assoc] using this
  -- Step B: tsinChildProg
  have hpot_le : U.cutDeg {w} +
      ((L.children w).map fun c => ((tsinActive st c).map st.curDeg).sum).sum ≤ 2 * U.m :=
    tsin_child_pot_le L hinv hw_tin
  have hch := tsinChild_spec hroot hlen htin_ord hinv hua hw_tin
    (chOffB := chOffB) (chEdgeB := chEdgeB) (lowptB := lowptB) (curDegB := curDegB)
    (dsuParB := dsuParB) (nextB := nextB)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    (hfit.of_le (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    hcsr_ch_t hlp_t hcd_t hnx_t hdsu_t (deg0 := U.cutDeg {w}) (low1 := low1)
    (hfit.of_le (by dsimp only [L] at hpot_le; omega))
  set pCh := tsinChildProg ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w.val, U.n)),
    (csrOffset adjCh w.val, csrOffset adjCh (w.val + 1), U.cutDeg {w}, low1, U.n))
  set t2 := (Memory.spec 0).clientState t pCh
  set res3 := (L.children w).foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)
  set pHead2 := match res3.2.2.1 with | [] => U.n | v :: _ => v.val
  have hch_fr : t2.frontier = t.frontier := hch.2.2.2.2.2.1
  have hch_out : ∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t2.mem a = t.mem a :=
    hch.2.2.2.2.2.2.2.2
  have hro2 : ∀ a < lowptB, t2.mem a = s.mem a := fun a ha =>
    (hch_out a (Or.inl (by omega))).trans (hro a ha)
  have hij0 : t2.mem (inOffB + w.val) = csrOffset adjIn w.val :=
    (hro2 _ (by have := w.isLt; omega)).trans (hcsr_in.1 w.val (le_of_lt w.isLt))
  have hij1 : t2.mem (inOffB + w.val + 1) = csrOffset adjIn (w.val + 1) := by
    rw [hro2 _ (by have := w.isLt; omega)]
    have := hcsr_in.1 (w.val + 1) (Nat.succ_le_of_lt w.isLt)
    simpa [Nat.add_assoc] using this
  have hcsr_in2 : CSRAt adjIn inOffB inEdgeB t2.mem :=
    csrAt_of_eqOn hcsr_in (le_of_eq (csrOffset_adjFromPairs_full (inBackPairsOf T)))
      (fun a _ ha2 => hro2 a (by omega)) (fun a _ ha2 => hro2 a (by omega))
  have hti2 : ∀ v : Fin U.n, t2.mem (tinB + v.val) = T.tin v := fun v =>
    (hro2 _ (by have := v.isLt; omega)).trans (htin v)
  have hto2 : ∀ v : Fin U.n, t2.mem (toutB + v.val) = T.tout v := fun v =>
    (hro2 _ (by have := v.isLt; omega)).trans (htout v)
  have hcs_sub : ∀ c ∈ L.children w, c ∈ T.childrenSet w := fun c hc =>
    (L.mem_children_iff w c).mp hc
  have hs3 := step3_unabsorbed_and_card hinv hua hw_tin hcs_sub (L.children_nodup w) low1
    (U.cutDeg {w})
  have hP2_nd : res3.2.2.1.Nodup := by
    rcases hs3.2.2 with hnil | ⟨_, _, hsub, _⟩
    · rw [hnil]; exact List.nodup_nil
    · exact subChainOK_nodup hsub
  have hP2_props : ∀ v ∈ res3.2.2.1, rem + 1 ≤ T.tin v ∧ 2 ≤ st.curDeg v ∧ v ≠ w := by
    intro v hv
    rcases hs3.2.2 with hnil | ⟨c, hc, hsub, _⟩
    · rw [hnil] at hv; simp at hv
    · have hcp := (T.mem_childrenSet w c).mp (hcs_sub c hc)
      have htc : rem + 1 ≤ T.tin c := by
        have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
      have hm := subChainOK_mem hsub v hv
      have hv' := (T.mem_subtree_iff c v).mp hm.1; rw [DFSTree.inSubtree_iff] at hv'
      exact ⟨by omega, by omega, fun heq => by subst heq; omega⟩
  have hcd2 : ∀ v ∈ res3.2.2.1, t2.mem (curDegB + v.val) = st.curDeg v := fun v hv => by
    rw [hch_out _ (Or.inl (by have := v.isLt; omega))]
    exact hcd_t v (hP2_props v hv).1
  have hdeg2_pot : res3.1 + (res3.2.2.1.map st.curDeg).sum ≤ 2 * U.m :=
    tsin_child_fold_pot_le L hinv hua hw_tin low1
  -- Step C: tsinInBackProg
  have hin := tsinInBack_spec hroot hlen htin_ord (st := st) (w := w)
    (inOffB := inOffB) (inEdgeB := inEdgeB) (tinB := tinB) (toutB := toutB)
    (curDegB := curDegB) (dsuParB := dsuParB) (nextB := nextB)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (hfit.of_le (by omega))
    (by rw [hch_fr]; omega) (by rw [hch_fr]; omega)
    (by rw [hch_fr]; omega) (by rw [hch_fr]; omega)
    (by rw [hch_fr]; omega) (by rw [hch_fr]; omega)
    hcsr_in2 hti2 hto2 (deg2 := res3.1) hP2_nd (fun v hv => (hP2_props v hv).2.1) hs3.1
    (fun v hv => (hP2_props v hv).2.2) hcd2 hch.2.2.2.2.2.2.1 hch.2.2.2.2.2.2.2.1
    (hfit.of_le (by omega))
  set pIn := tsinInBackProg
    ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w.val, U.n))),
      (csrOffset adjIn w.val, csrOffset adjIn (w.val + 1), res3.1, pHead2))
  set t3 := (Memory.spec 0).clientState t2 pIn
  set res4 := (L.inBack w).foldl (tsinInBackStep T st w) (res3.1, res3.2.2.1, res3.2.2.2)
  set pHead3 := match res4.2.1 with | [] => U.n | v :: _ => v.val
  have hin_fr : t3.frontier = t2.frontier := hin.2.2.2.2.2.1
  have hin_dsu : ∀ x : Fin U.n, t3.mem (dsuParB + x.val) = (res4.2.2 x).val :=
    hin.2.2.2.2.2.2.2.1
  have hin_out : ∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t3.mem a = t2.mem a :=
    hin.2.2.2.2.2.2.2.2
  have hst'_eq : st' = {
      curDeg := Function.update st.curDeg w res4.1
      lowpt := Function.update st.lowpt w res3.2.1
      tail := Function.update st.tail w res4.2.1
      dsuParent := res4.2.2 } := by
    simp only [st', tsinProcessVertex_eq, res4, res3]; rw [← hlow1_eq]
  have hdeg3_le : res4.1 ≤ 2 * U.m := by
    have h1 := hinv'.curDeg_eq w (by rw [hw_tin])
    rw [hst'_eq] at h1; dsimp only at h1; rw [Function.update_self] at h1
    rw [h1]
    simpa using cutDeg_sum_disjoint U (S := {w}) (B := fun _ => T.cutBlock w res4.2.1) (by simp)
  have hlow2_le : res3.2.1 ≤ U.n := by
    have h1 := hinv'.lowpt_eq w (by rw [hw_tin])
    rw [hst'_eq] at h1; dsimp only at h1; rw [Function.update_self] at h1
    rw [h1]; exact le_trans (T.lowSpec_le_tin w) (le_of_lt (T.tin_lt w))
  have hpHead3_le : pHead3 ≤ U.n := by
    dsimp only [pHead3]; cases res4.2.1 with
    | nil => exact le_rfl
    | cons v _ => exact le_of_lt v.isLt
  have hexec := tsinVertexStep_exec (deg3 := res4.1) (low2 := res3.2.1) (pHead3 := pHead3)
    hn hk_eq (by omega) w.isLt
    hpre_lt hdeg_lt huo_lt hco_lt hio_lt hlc hcd_dp hdp_nx (by omega) hch_fr hin_fr
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
    hw_mem hdeg_mem huj0 huj1 hcj0 hcj1 hij0 hij1
    hup.1 hup.2.1 hup.2.2.1 hup.2.2.2.1 hup.2.2.2.2
    hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.2.1 rfl
    hin.1 hin.2.1 hin.2.2.1 hin.2.2.2.2.1 rfl
  obtain ⟨hsafe_step, hvh_step, hmc_raw, hres_step, hst_step⟩ := hexec
  set m1 := Function.update t3.mem (curDegB + w.val) res4.1
  set m2 := Function.update m1 (lowptB + w.val) res3.2.1
  set t4 : Memory.State := ⟨Function.update m2 (nextB + w.val) pHead3, t3.frontier⟩
  have hfr3 : t3.frontier = s.frontier := hin_fr.trans (hch_fr.trans hfr_t)
  have hlen_up : (L.upBack w).length = (adjUp w).length := by
    dsimp only [L, adjUp]
    rw [← map_hiEp_upBack_eq T hroot order hlen htin_ord w, List.length_map]
  have hlen_ch : (L.children w).length = (adjCh w).length := rfl
  have hlen_in : (L.inBack w).length = (adjIn w).length := by
    dsimp only [L, adjIn]
    rw [← map_loEp_inBack_eq T hroot order hlen htin_ord w, List.length_map]
  have hc1 : absorbedCard st.dsuParent ≤ absorbedCard res3.2.2.2 := hch.2.2.2.1
  have hc2 : absorbedCard res3.2.2.2 ≤ absorbedCard res4.2.2 := hin.2.2.2.1
  have hdsu_eq : st'.dsuParent = res4.2.2 := by rw [hst'_eq]
  have hmc_step : memoryCost (tsinVertexStep (env, step)) t ≤
      11 + 2 * (adjUp w).length + 4 * (adjCh w).length + 4 * (adjIn w).length +
        5 * (absorbedCard st'.dsuParent - absorbedCard st.dsuParent) := by
    refine le_trans hmc_raw ?_
    rw [hdsu_eq, ← hlen_up, ← hlen_ch, ← hlen_in]
    have harith : ∀ d e f g h i : ℕ, g ≤ h → h ≤ i →
        11 + 2 * d + (4 * e + 3 * (h - g)) + (4 * f + 5 * (i - h)) ≤
          11 + 2 * d + 4 * e + 4 * f + 5 * (i - g) := fun _ _ _ _ _ _ _ _ => by omega
    exact harith _ _ _ _ _ _ hc1 hc2
  have hlp4 : ∀ u : Fin U.n, rem ≤ T.tin u → t4.mem (lowptB + u.val) = st'.lowpt u := by
    intro u hu; rw [hst'_eq]; dsimp only [t4, m2, m1]
    rw [Function.update_of_ne (by have := u.isLt; have := w.isLt; omega)]
    by_cases huw : u = w
    · subst huw; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => huw (Fin.ext (by omega))),
        Function.update_of_ne (by have := u.isLt; have := w.isLt; omega),
        Function.update_of_ne huw,
        hin_out _ (Or.inl (by have := u.isLt; omega)),
        hch_out _ (Or.inl (by have := u.isLt; omega))]
      have hne_t : T.tin u ≠ rem := fun h => huw (T.tin_inj (h.trans hw_tin.symm))
      exact hlp_t u (by omega)
  have hcd4 : ∀ u : Fin U.n, rem ≤ T.tin u → t4.mem (curDegB + u.val) = st'.curDeg u := by
    intro u hu; rw [hst'_eq]; dsimp only [t4, m2, m1]
    rw [Function.update_of_ne (by have := u.isLt; have := w.isLt; omega),
      Function.update_of_ne (by have := u.isLt; have := w.isLt; omega)]
    by_cases huw : u = w
    · subst huw; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => huw (Fin.ext (by omega))),
        Function.update_of_ne huw,
        hin_out _ (Or.inl (by have := u.isLt; omega)),
        hch_out _ (Or.inl (by have := u.isLt; omega))]
      have hne_t : T.tin u ≠ rem := fun h => huw (T.tin_inj (h.trans hw_tin.symm))
      exact hcd_t u (by omega)
  have hnx4 : ∀ u : Fin U.n, rem ≤ T.tin u →
      t4.mem (nextB + u.val) = match st'.tail u with | [] => U.n | v :: _ => v.val := by
    intro u hu; rw [hst'_eq]; dsimp only [t4, m2, m1]
    by_cases huw : u = w
    · subst huw; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => huw (Fin.ext (by omega))),
        Function.update_of_ne (by have := u.isLt; have := w.isLt; omega),
        Function.update_of_ne (by have := u.isLt; have := w.isLt; omega),
        Function.update_of_ne huw,
        hin_out _ (Or.inr (by omega)),
        hch_out _ (Or.inr (by omega))]
      have hne_t : T.tin u ≠ rem := fun h => huw (T.tin_inj (h.trans hw_tin.symm))
      exact hnx_t u (by omega)
  have hdsu4 : ∀ x : Fin U.n, t4.mem (dsuParB + x.val) = (st'.dsuParent x).val := by
    intro x; rw [hst'_eq]; dsimp only [t4, m2, m1]
    rw [Function.update_of_ne (by have := x.isLt; have := w.isLt; omega),
      Function.update_of_ne (by have := x.isLt; have := w.isLt; omega),
      Function.update_of_ne (by have := x.isLt; have := w.isLt; omega)]
    exact hin_dsu x
  have hout4 : ∀ a, a < lowptB ∨ nextB + U.n ≤ a → t4.mem a = s.mem a := fun a ha => by
    dsimp only [t4, m2, m1]
    rw [Function.update_of_ne (by have := w.isLt; rcases ha with h | h <;> omega),
      Function.update_of_ne (by have := w.isLt; rcases ha with h | h <;> omega),
      Function.update_of_ne (by have := w.isLt; rcases ha with h | h <;> omega),
      hin_out a (ha.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
      hch_out a (ha.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
    exact hout_t a ha
  have hcard_le : absorbedCard st.dsuParent ≤ absorbedCard st'.dsuParent := by
    rw [hdsu_eq]; exact le_trans hc1 hc2
  refine ⟨hsafe_step, hvh_step, hmc_step, hcard_le, hres_step, ?_, hinv', hua',
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst_step]; exact hfr3
  · intro u hu; rw [hst_step]; exact hlp4 u hu
  · intro u hu; rw [hst_step]; exact hcd4 u hu
  · intro u hu; rw [hst_step]; exact hnx4 u hu
  · intro x; rw [hst_step]; exact hdsu4 x
  · intro a ha; rw [hst_step]; exact hout4 a ha

theorem tsinLoop_spec {U : MultiGraph} (hn : 0 < U.n) (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (hroot : T.root = ⟨0, hn⟩)
    {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {wBit preB degB tinB toutB upOffB upEdgeB chOffB chEdgeB inOffB inEdgeB
      lowptB curDegB dsuParB nextB : ℕ}
    (hpre_lt : preB + U.n ≤ lowptB) (hdeg_lt : degB + U.n ≤ lowptB)
    (htin_lt : tinB + U.n ≤ lowptB) (htout_lt : toutB + U.n ≤ lowptB)
    (huo_lt : upOffB + U.n + 1 ≤ lowptB)
    (hue_lt : upEdgeB + (upBackPairsOf T).length ≤ lowptB)
    (hco_lt : chOffB + U.n + 1 ≤ lowptB)
    (hce_lt : chEdgeB + (U.n - 1) ≤ lowptB)
    (hio_lt : inOffB + U.n + 1 ≤ lowptB)
    (hie_lt : inEdgeB + (inBackPairsOf T).length ≤ lowptB)
    (hlc : lowptB + U.n ≤ curDegB) (hcd_dp : curDegB + U.n ≤ dsuParB)
    (hdp_nx : dsuParB + U.n ≤ nextB)
    (hfit : Fits wBit (nextB + U.n + 2 * U.m + 4))
    {s : Memory.State} (hfr : nextB + U.n ≤ s.frontier)
    (hpre : FinAt order preB s.mem)
    (hdeg : ∀ v : Fin U.n, s.mem (degB + v.val) = U.cutDeg {v})
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (toutB + v.val) = T.tout v)
    (hcsr_up : CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s.mem)
    (hcsr_ch : CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s.mem)
    (hcsr_in : CSRAt (adjFromPairs U.n (inBackPairsOf T)) inOffB inEdgeB s.mem)
    (hdsu0 : ∀ v : Fin U.n, s.mem (dsuParB + v.val) = v.val) :
    let L := tsinListsOfTree T hroot order hlen htin_ord
    let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
    let prog := tsinLoopProg env
    let stEnd := tsinRun L
    let tEnd := (Memory.spec 0).clientState s prog
    iterationSafe tsinVertexStep tsinVertexSafe wBit env U.n 0 s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 20 * U.n + 6 * U.m ∧
    tEnd.frontier = s.frontier ∧
    (∀ v : Fin U.n, tEnd.mem (dsuParB + v.val) = (stEnd.dsuParent v).val) ∧
    (∀ a, a < lowptB ∨ nextB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let L := tsinListsOfTree T hroot order hlen htin_ord
  let adjUp : Fin U.n → List (Fin U.n) := adjFromPairs U.n (upBackPairsOf T)
  let adjCh : Fin U.n → List (Fin U.n) := adjFromPairs U.n (childPairsOf T)
  let adjIn : Fin U.n → List (Fin U.n) := adjFromPairs U.n (inBackPairsOf T)
  let env := ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
    (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
  have hrev_len : L.order.reverse.length = U.n := by rw [List.length_reverse, L.order_length]
  have hgo : ∀ (rem stp : ℕ) (t : Memory.State),
      stp + rem = U.n → t.frontier = s.frontier →
      TsinInv T ((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)) rem →
      UnabsorbedActive T ((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)) rem →
      (∀ u : Fin U.n, rem ≤ T.tin u →
        t.mem (lowptB + u.val) =
          ((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)).lowpt u) →
      (∀ u : Fin U.n, rem ≤ T.tin u →
        t.mem (curDegB + u.val) =
          ((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)).curDeg u) →
      (∀ u : Fin U.n, rem ≤ T.tin u →
        t.mem (nextB + u.val) =
          match ((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)).tail u with
          | [] => U.n | v :: _ => v.val) →
      (∀ x : Fin U.n, t.mem (dsuParB + x.val) =
        (((L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)).dsuParent x).val) →
      (∀ a, a < lowptB ∨ nextB + U.n ≤ a → t.mem a = s.mem a) →
      let st := (L.order.reverse.take stp).foldl (tsinProcessVertex L) (tsinInit U)
      let prog := iterate tsinVertexStep env rem stp
      let stEnd := tsinRun L
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe tsinVertexStep tsinVertexSafe wBit env rem stp t ∧
      (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t prog) ∧
      memoryCost prog t ≤
        11 * rem +
        2 * ((L.order.reverse.drop stp).map fun w => (adjUp w).length).sum +
        4 * ((L.order.reverse.drop stp).map fun w => (adjCh w).length).sum +
        4 * ((L.order.reverse.drop stp).map fun w => (adjIn w).length).sum +
        5 * (absorbedCard stEnd.dsuParent - absorbedCard st.dsuParent) ∧
      absorbedCard st.dsuParent ≤ absorbedCard stEnd.dsuParent ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin U.n, tEnd.mem (dsuParB + v.val) = (stEnd.dsuParent v).val) ∧
      (∀ a, a < lowptB ∨ nextB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro step t hsum hfr_t _ _ _ _ _ hdsu_t hout_t
      have hst : step = U.n := by omega
      subst hst
      have htk : L.order.reverse.take U.n = L.order.reverse :=
        List.take_of_length_le (by rw [hrev_len])
      have hdr : L.order.reverse.drop U.n = [] := List.drop_eq_nil_iff.mpr (by rw [hrev_len])
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by simp [tsinRun_eq, htk],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun v => by unfold iterate; rw [clientState_pure]; simpa [tsinRun_eq, htk] using hdsu_t v,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout_t a ha⟩
    | succ rem ih =>
      intro step t hsum hfr_t hinv hua hlp_t hcd_t hnx_t hdsu_t hout_t
      have hst_lt : step < L.order.reverse.length := by rw [hrev_len]; omega
      have hk_lt : rem < order.length := by omega
      set st := (L.order.reverse.take step).foldl (tsinProcessVertex L) (tsinInit U)
      let w : Fin U.n := order[rem]'hk_lt
      have hrev_get : L.order.reverse[step]'hst_lt = w := by
        simp only [List.getElem_reverse, L, tsinListsOfTree_order, w]
        congr 1; omega
      have htk_s : L.order.reverse.take (step + 1) = L.order.reverse.take step ++ [w] := by
        rw [List.take_succ_eq_append_getElem hst_lt, hrev_get]
      have hdr_s : L.order.reverse.drop step = w :: L.order.reverse.drop (step + 1) := by
        rw [List.drop_eq_getElem_cons hst_lt, hrev_get]
      set st' := tsinProcessVertex L st w
      have hfold_s : (L.order.reverse.take (step + 1)).foldl (tsinProcessVertex L) (tsinInit U) =
          st' := by
        rw [htk_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep := tsinVertexStep_spec hn h2 hroot hlen htin_ord
        hpre_lt hdeg_lt htin_lt htout_lt huo_lt hue_lt hco_lt hce_lt hio_lt hie_lt
        hlc hcd_dp hdp_nx hfit hfr hfr_t hpre hdeg htin htout hcsr_up hcsr_ch hcsr_in
        hsum hinv hua hlp_t hcd_t hnx_t hdsu_t hout_t
      obtain ⟨hsafe_s, hvh_s, hmc_s, hcard_s, hres_s, hfr_s, hinv', hua',
        hlp4, hcd4, hnx4, hdsu4, hout4⟩ := hstep
      have hmc_s' : memoryCost (tsinVertexStep (env, step)) t ≤
          11 + 2 * (adjUp w).length + 4 * (adjCh w).length + 4 * (adjIn w).length +
            5 * (absorbedCard st'.dsuParent - absorbedCard st.dsuParent) := hmc_s
      have hcard_s' : absorbedCard st.dsuParent ≤ absorbedCard st'.dsuParent := hcard_s
      set t' := (Memory.spec 0).clientState t (tsinVertexStep (env, step))
      have hih := ih (step + 1) t' (by omega) hfr_s (by rwa [hfold_s]) (by rwa [hfold_s])
        (fun u hu => by rw [hfold_s]; exact hlp4 u hu)
        (fun u hu => by rw [hfold_s]; exact hcd4 u hu)
        (fun u hu => by rw [hfold_s]; exact hnx4 u hu)
        (fun x => by rw [hfold_s]; exact hdsu4 x) hout4
      rw [hfold_s] at hih
      refine ⟨⟨hsafe_s, by rw [hres_s]; exact hih.1⟩,
        validHistory_bind_step hvh_s (by rw [hres_s]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres_s, hdr_s,
             List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
             List.map_cons, List.sum_cons]
           change memoryCost (tsinVertexStep (env, step)) t +
             memoryCost (iterate tsinVertexStep env rem (step + 1)) t' ≤ _
           have := hih.2.2.1; have := hih.2.2.2.1; omega,
        le_trans hcard_s' hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres_s]; exact hih.2.2.2.2.1,
        fun v => by unfold iterate; rw [clientState_bind, hres_s]; exact hih.2.2.2.2.2.1 v,
        fun a ha => by unfold iterate; rw [clientState_bind, hres_s]; exact hih.2.2.2.2.2.2 a ha⟩
  have h0 := hgo U.n 0 s (Nat.zero_add _) rfl (tsinInv_init T) (unabsorbedActive_init T)
    (fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu))
    (fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu))
    (fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu))
    (fun x => hdsu0 x) (fun _ _ => rfl)
  have hsup : (L.order.reverse.map fun w => (adjUp w).length).sum ≤ U.m := by
    simp only [L, tsinListsOfTree_order]
    rw [sum_order_reverse_eq_csrOffset hlen htin_ord adjUp,
      csrOffset_adjFromPairs_full (upBackPairsOf T)]
    simpa [upBackPairsOf_length] using length_backEdgesOf_le T
  have hsch : (L.order.reverse.map fun w => (adjCh w).length).sum ≤ U.n := by
    simp only [L, tsinListsOfTree_order]
    rw [sum_order_reverse_eq_csrOffset hlen htin_ord adjCh,
      csrOffset_adjFromPairs_full (childPairsOf T), length_childPairsOf]; omega
  have hsin : (L.order.reverse.map fun w => (adjIn w).length).sum ≤ U.m := by
    simp only [L, tsinListsOfTree_order]
    rw [sum_order_reverse_eq_csrOffset hlen htin_ord adjIn,
      csrOffset_adjFromPairs_full (inBackPairsOf T)]
    simpa [inBackPairsOf_length] using length_backEdgesOf_le T
  have habs_le : absorbedCard (tsinRun L).dsuParent ≤ U.n := absorbedCard_le _
  refine ⟨h0.1, h0.2.1, ?_, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2⟩
  have hmc0 := h0.2.2.1
  have hcard0 : absorbedCard (tsinInit U).dsuParent = 0 := absorbedCard_id U.n
  dsimp only [tsinLoopProg, env] at hmc0 ⊢
  simp only [List.drop_zero, List.take_zero, List.foldl_nil, hcard0] at hmc0
  omega

end Papers.arxiv_2605_13074

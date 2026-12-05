module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialDPCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Length Constants and Per-Component Builder for `RadialDPCert` Completeness

Provides the explicit `O(log B_raw) + O(M_tab)` bit-length constants (`radialCertSlope`,
`radialCertConst`, `radialCertTabFactor`), orbit-enumeration helpers (`rotOrbitPeriod_eq_degree`,
`permOrbitEquiv_succ`, `spanningTD_exists_ancAtChild_of_ancestor`), and the per-component
spanning-TD and option-prefix-chain builder (`CompBuildData`, `exists_compBuildData`) used by
`RadialDPCertComplete.lean` to prove `exists_radialCert`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Explicit Bit-Length Constants and Combined Codec Bound -/

section SizeConstants

/-- Slope (coefficient of `Nat.log 2 B_node`) in `nodePayloadCodec_length_le`. -/
noncomputable def nodePayloadSlope (p : ℕ) : ℕ :=
  (colorSubsets (planarColorNum p) p).length *
    (8 + 2 * planarTreeHeight p + 4 * planarTreeHeight p * planarTreeHeight p)

/-- Additive constant in `nodePayloadCodec_length_le`. -/
noncomputable def nodePayloadConst (p : ℕ) : ℕ :=
  (2 * Nat.log 2 (planarColorNum p) + 3) +
  (colorSubsets (planarColorNum p) p).length *
    (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + 13 +
      (3 * planarTreeHeight p + 15 * planarTreeHeight p * planarTreeHeight p))

/-- Additive constant in `dartAuxRecCodec_length_le`. -/
noncomputable def dartAuxConst (p : ℕ) : ℕ :=
  (colorSubsets (planarColorNum p) p).length *
    (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + 2) +
  (colorSubsets (planarColorNum p) p).length *
    (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (1 + planarTreeHeight p + 1))

/-- Coefficient of `Nat.log 2 B_raw` in the `radialCertCodec` bit-length bound. -/
noncomputable def radialCertSlope (p : ℕ) : ℕ :=
  160 + 22 * nodePayloadSlope p

/-- Additive constant in the `radialCertCodec` bit-length bound. -/
noncomputable def radialCertConst (p : ℕ) : ℕ :=
  250 + 11 * (6 * nodePayloadSlope p + nodePayloadConst p) + 10 * dartAuxConst p

/-- Coefficient of the per-table bit bound `M_tab` in the `radialCertCodec` bit-length bound. -/
noncomputable def radialCertTabFactor (p : ℕ) : ℕ :=
  41 * (colorSubsets (planarColorNum p) p).length

/-- Simplified `nodePayloadCodec` length bound in terms of `B_raw`
(where `B_node = 2 * (B_raw + 1) ^ 2 + 1`). -/
theorem nodePayloadCodec_length_le_raw {p : ℕ} (proto : DPProto p) {B_raw M_tab : ℕ}
    {x : NodePayload proto}
    (hbd : ∀ s, match x.entries s with
      | none => True
      | some ⟨lvl, d⟩ =>
        let B_node := 2 * (B_raw + 1) ^ 2 + 1
        d.rootId ≤ B_node ∧ d.parentId ≤ B_node ∧
        d.parentDart.1.1 ≤ B_node ∧ d.parentDart.1.2 ≤ B_node ∧
        (∀ i, d.ancInfo.anc i ≤ B_node) ∧
        (∀ i j, (d.ancInfo.edgeFaces i j).length ≤ 2) ∧
        (∀ i j, ∀ y ∈ d.ancInfo.edgeFaces i j, y ≤ B_node) ∧
        ((proto.tabCodec lvl.1).enc d.tab).length ≤ M_tab) :
    ((nodePayloadCodec proto).enc x).length ≤
      2 * nodePayloadSlope p * Nat.log 2 B_raw +
        (6 * nodePayloadSlope p + nodePayloadConst p) +
        (colorSubsets (planarColorNum p) p).length * M_tab := by
  set B_node := 2 * (B_raw + 1) ^ 2 + 1
  have h1 := nodePayloadCodec_length_le proto (B := B_node) (M_tab := M_tab) hbd
  have hlog : Nat.log 2 B_node ≤ 2 * Nat.log 2 B_raw + 6 := nat_log_nodeBound_le B_raw
  have hring :
      (2 * Nat.log 2 (planarColorNum p) + 3) +
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (8 * Nat.log 2 B_node + 13) +
          ((2 * planarTreeHeight p + 4 * planarTreeHeight p * planarTreeHeight p) *
              Nat.log 2 B_node +
            (3 * planarTreeHeight p + 15 * planarTreeHeight p * planarTreeHeight p)) + M_tab) =
      nodePayloadSlope p * Nat.log 2 B_node + nodePayloadConst p +
        (colorSubsets (planarColorNum p) p).length * M_tab := by
    simp only [nodePayloadSlope, nodePayloadConst]; ring
  have hmul : nodePayloadSlope p * Nat.log 2 B_node ≤
      nodePayloadSlope p * (2 * Nat.log 2 B_raw + 6) := Nat.mul_le_mul_left _ hlog
  have hring2 : nodePayloadSlope p * (2 * Nat.log 2 B_raw + 6) =
      2 * nodePayloadSlope p * Nat.log 2 B_raw + 6 * nodePayloadSlope p := by ring
  omega

/-- Simplified `dartAuxRecCodec` length bound in terms of `dartAuxConst` and `M_tab`. -/
theorem dartAuxRecCodec_length_le_simp {p : ℕ} (proto : DPProto p) {M_tab : ℕ}
    {a : DartAuxRec proto}
    (hv : ∀ s, match a.vertSlot s with
      | none => True
      | some ⟨lvl, d⟩ =>
        (∀ T, d.pref1 = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab) ∧
        (∀ T, d.pref2 = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab))
    (hf : ∀ s, match a.faceSlot s with
      | none => True
      | some ⟨lvl, d⟩ =>
        ∀ T, d.pref = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab) :
    ((dartAuxRecCodec proto).enc a).length ≤
      dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab := by
  have h1 := dartAuxRecCodec_length_le proto (M_tab := M_tab) hv hf
  have hring :
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (2 + 2 * M_tab)) +
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (1 + planarTreeHeight p + 1 + M_tab)) =
      dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab := by
    simp only [dartAuxConst]; ring
  omega

/-- Combined `O(log B_raw) + O(M_tab)` bit-length bound for `radialCertCodec`. -/
theorem radialCertCodec_length_le_of_bounds {p : ℕ} (proto : DPProto p)
    {B_raw M_tab : ℕ} {c : RadialCert proto}
    (hnode : ((nodePayloadCodec proto).enc c.node).length ≤
      2 * nodePayloadSlope p * Nat.log 2 B_raw +
        (6 * nodePayloadSlope p + nodePayloadConst p) +
        (colorSubsets (planarColorNum p) p).length * M_tab)
    (hpmap : ((planarMapCertCodec (nodePayloadCodec proto) (dartAuxRecCodec proto)).enc
        c.pmap).length ≤
      160 * Nat.log 2 B_raw +
        10 * (2 * nodePayloadSlope p * Nat.log 2 B_raw +
          (6 * nodePayloadSlope p + nodePayloadConst p) +
          (colorSubsets (planarColorNum p) p).length * M_tab) +
        10 * (dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab) + 250) :
    ((radialCertCodec proto).enc c).length ≤
      radialCertSlope p * Nat.log 2 B_raw + radialCertConst p + radialCertTabFactor p * M_tab := by
  rw [radialCertCodec_length]
  have hring :
      (2 * nodePayloadSlope p * Nat.log 2 B_raw +
        (6 * nodePayloadSlope p + nodePayloadConst p) +
        (colorSubsets (planarColorNum p) p).length * M_tab) +
      (160 * Nat.log 2 B_raw +
        10 * (2 * nodePayloadSlope p * Nat.log 2 B_raw +
          (6 * nodePayloadSlope p + nodePayloadConst p) +
          (colorSubsets (planarColorNum p) p).length * M_tab) +
        10 * (dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab) + 250) =
      radialCertSlope p * Nat.log 2 B_raw + radialCertConst p + radialCertTabFactor p * M_tab := by
    simp only [radialCertSlope, radialCertConst, radialCertTabFactor]; ring
  omega

end SizeConstants

/-! ### 2. Orbit Enumeration Helpers and Per-Component Builder -/

section ComponentBuilder

/-- Map an optional component node to its cast DP table at level `t + 1`. -/
private def liftTabOptC {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) : Option KSet → Option (proto.Tab (t + 1))
  | none => none
  | some u =>
    if h : (nodeRec u).1.1 = t + 1 then some (proto.tabCast h (nodeRec u).2.tab) else none

/-- Length preservation of `liftTabOptC` under `List.filterMap id`. -/
private lemma filterMap_liftTabOptC_length {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) (L : List (Option KSet))
    (hL : ∀ u, some u ∈ L → (nodeRec u).1.1 = t + 1) :
    ((L.map (liftTabOptC proto nodeRec t)).filterMap id).length = (L.filterMap id).length := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [List.map_cons, liftTabOptC, List.filterMap_cons, id_eq]
      exact ih fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)
    | some u =>
      have hu1 : (nodeRec u).1.1 = t + 1 := hL u List.mem_cons_self
      simp only [List.map_cons, liftTabOptC, dite_eq_left hu1, List.filterMap_cons, id_eq,
        List.length_cons]
      exact congrArg Nat.succ (ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw))

/-- Elementwise formula for `liftTabOptC` under `List.filterMap id`. -/
private lemma filterMap_liftTabOptC_getElem {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) (L : List (Option KSet))
    (hL : ∀ u, some u ∈ L → (nodeRec u).1.1 = t + 1)
    (j : ℕ) (hj : j < (L.filterMap id).length)
    (hlev : (nodeRec ((L.filterMap id)[j]'hj)).1.1 = t + 1) :
    ((L.map (liftTabOptC proto nodeRec t)).filterMap id)[j]'
      (by rw [filterMap_liftTabOptC_length proto nodeRec t L hL]; exact hj) =
      proto.tabCast hlev (nodeRec ((L.filterMap id)[j]'hj)).2.tab := by
  induction L generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [List.map_cons, liftTabOptC, List.filterMap_cons, id_eq] at hj hlev ⊢
      exact ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) j hj hlev
    | some u =>
      have hu1 : (nodeRec u).1.1 = t + 1 := hL u List.mem_cons_self
      simp only [List.map_cons, liftTabOptC, dite_eq_left hu1, List.filterMap_cons, id_eq]
        at hj hlev ⊢
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_succ] at hlev ⊢
        exact ih (fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)) j' (by simpa using hj) hlev

/-- Helper: `filterMap id` of an option list is `Nodup` when equal `some` values occur at equal
indices. -/
private lemma filterMap_id_nodup_of_injC {α : Type*} {L : List (Option α)}
    (hinj : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (a : α),
      L[i]'hi = some a → L[j]'hj = some a → i = j) :
    (L.filterMap id).Nodup := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have htl : (tl.filterMap id).Nodup := ih fun i j hi hj a ha hb ↦
      Nat.succ.inj (hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) a ha hb)
    cases hd with
    | none => simpa using htl
    | some a =>
      simp only [List.filterMap_cons, id_eq, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, htl⟩
      obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hmem
      cases o with
      | none => simp at hoid
      | some b =>
        have hab : b = a := Option.some.inj hoid; subst hab
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
        have h0 := hinj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) b rfl hget
        omega

/-- Orbit period of `M.rot` at `rotRoot v` equals `G.degree v`. -/
theorem rotOrbitPeriod_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : PlanarMap G) (rotRoot : V → G.Dart)
    (hrotRoot : ∀ v, (rotRoot v).fst = v) (v : V) :
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    permOrbitPeriod M.rot (rotRoot v) = G.degree v := by
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hpow : ∀ (m : ℕ) (d : G.Dart), ((M.rot ^ m) d).fst = d.fst := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
  have hbij : {d : G.Dart // M.rot.SameCycle (rotRoot v) d} ≃ G.neighborFinset v :=
    { toFun := fun x ↦ ⟨x.1.snd, (G.mem_neighborFinset v x.1.snd).mpr (by
        have hfst : x.1.fst = v := by
          obtain ⟨k, hk⟩ := x.2
          rw [← hk, perm_zpow_mod_period M.rot (rotRoot v) k, hpow, hrotRoot v]
        exact Eq.mp (congrArg (fun u ↦ G.Adj u x.1.snd) hfst) x.1.adj)⟩
      invFun := fun u ↦ ⟨⟨(v, u.1), (G.mem_neighborFinset v u.1).mp u.2⟩,
        M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply SimpleGraph.Dart.ext
        have hfst : x.1.fst = v := by
          obtain ⟨k, hk⟩ := x.2
          rw [← hk, perm_zpow_mod_period M.rot (rotRoot v) k, hpow, hrotRoot v]
        exact Prod.ext hfst.symm rfl
      right_inv := fun _ ↦ rfl }
  have h1 := Fintype.card_congr ((permOrbitEquiv M.rot (rotRoot v)).trans hbij)
  rw [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree v] at h1
  exact h1

/-- Advancing `permOrbitEquiv` by `1` when `k + 1 < permOrbitPeriod σ x₀`. -/
theorem permOrbitEquiv_succ {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X)
    {k : ℕ} (hk : k + 1 < permOrbitPeriod σ x₀) :
    σ (permOrbitEquiv σ x₀ ⟨k, by omega⟩).1 = (permOrbitEquiv σ x₀ ⟨k + 1, hk⟩).1 := by
  rw [permOrbitEquiv_apply, permOrbitEquiv_apply, pow_succ', Equiv.Perm.mul_apply]

/-- Every forest ancestor `a` of `b` in a `SpanningTD` appears at some index of `S.ancAtChild b`. -/
theorem spanningTD_exists_ancAtChild_of_ancestor {W : Type*} {H : SimpleGraph W} {h : ℕ}
    (S : SpanningTD H h) {a b : W} (hanc : IsForestAncestor S.td.parent a b) :
    ∃ i : Fin ((S.td.level b : ℕ) + 1), S.ancAtChild b i = a := by
  have hind : ∀ (m : ℕ) (x : W), (S.td.level x : ℕ) = m →
      IsForestAncestor S.td.parent a x →
      ∃ i : Fin ((S.td.level x : ℕ) + 1), S.ancAtChild x i = a := by
    intro m
    induction m with
    | zero =>
      intro x hx hax
      by_cases heq : a = x
      · subst heq
        refine ⟨Fin.last (S.td.level a).1, ?_⟩
        rw [SpanningTD.ancAtChild_eq, dite_eq_right (by simp)]
      · have hlt := S.td.level_lt_of_ancestor hax heq; omega
    | succ m ih =>
      intro x hx hax
      by_cases heq : a = x
      · subst heq
        refine ⟨Fin.last (S.td.level a).1, ?_⟩
        rw [SpanningTD.ancAtChild_eq, dite_eq_right (by simp)]
      · have hx_ne : x ≠ S.root := fun hr ↦ by rw [hr, S.level_root] at hx; omega
        obtain ⟨par, hpar, _, hlev⟩ := S.parent_of_ne_root x hx_ne
        have hap : IsForestAncestor S.td.parent a par := by
          rw [isForestAncestor_iff] at hax ⊢
          rcases Relation.ReflTransGen.cases_tail hax with rfl | ⟨p', hp'a, hp'x⟩
          · exact (heq rfl).elim
          · have : p' = par := Option.some.inj (hp'x.symm.trans hpar)
            rwa [← this]
        obtain ⟨i, hi⟩ := ih par (by omega) hap
        have hi_lt : i.1 < (S.td.level x).1 := by omega
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        rw [SpanningTD.ancAtChild_eq, dite_eq_left hi_lt, S.ancAt_child_eq hpar ⟨i.1, hi_lt⟩]
        rw [SpanningTD.ancAtChild_eq] at hi
        exact hi
  exact hind (S.td.level b).1 b rfl hanc

/-- Complete per-component data built for one `(s, K)` in `exists_radialCert`. -/
structure CompBuildData {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : PlanarMap G) (vid : V → ℕ) (faceIdFn : Face M → ℕ × ℕ)
    {p : ℕ} (proto : DPProto p) (color : V ⊕ Face M → Fin (planarColorNum p))
    (rotRoot : V → G.Dart) (faceRoot : Face M → G.Dart)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph M).induce
      {x : V ⊕ Face M |
        color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    (M_tab : ℕ) where
  /-- Spanning-tree treedepth decomposition of `R(G)[KSet]`. -/
  S : SpanningTD
    ((augRadialGraph M).induce
      {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp})
    (planarTreeHeight p)
  /-- Certified `TDLevelData` at every node `x : KSet`, indexed definitionally by `S.td.level x`. -/
  nodeData : ∀ x : {x : V ⊕ Face M |
      ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2, ⟨x, hx⟩ ∈ K.supp},
    TDLevelData proto (S.td.level x).1
  /-- `rootId` is always `nodeIdOf vid faceIdFn S.root.1`. -/
  rootId_eq : ∀ x, (nodeData x).rootId = nodeIdOf vid faceIdFn S.root.1
  /-- `parentId` matches `S.td.parent` (self at root). -/
  parentId_eq : ∀ x,
    (nodeData x).parentId = match S.td.parent x with
      | none => nodeIdOf vid faceIdFn x.1
      | some par => nodeIdOf vid faceIdFn par.1
  /-- Exact `ancInfo` equality with `planarLocalAncInfo`. -/
  ancInfo_eq : ∀ x,
    (nodeData x).ancInfo =
      FinAncInfo.ofLocalAncInfo
        ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
          (nodeIdOf vid faceIdFn) isVertNat)
  /-- Characterization of `parentDart` at every non-root node `x`. -/
  parentDart_spec : ∀ x par, S.td.parent x = some par →
    match x.1, par.1 with
    | .inl v, .inl w => G.Adj v w ∧ (nodeData x).parentDart = ((vid w, vid v), true)
    | .inl v, .inr f => ∃ d : G.Dart, d.fst = v ∧ faceOf M d = f ∧
        (nodeData x).parentDart = ((vid d.fst, vid d.snd), false)
    | .inr f, .inl v => ∃ d : G.Dart, d.fst = v ∧ faceOf M d = f ∧
        (nodeData x).parentDart = ((vid d.fst, vid d.snd), false)
    | .inr _, .inr _ => False
  /-- `parentDart` coordinates are `0` at root or `vid`-values. -/
  parentDart_le : ∀ {B : ℕ}, (∀ v, vid v ≤ B) → ∀ x,
    (nodeData x).parentDart.1.1 ≤ B ∧ (nodeData x).parentDart.1.2 ≤ B
  /-- Root check passes at `S.root`. -/
  root_ok : proto.checkRoot (proto.tabCast S.level_root (nodeData S.root).tab)
  /-- Node table encoding bound `≤ M_tab`. -/
  tab_len_le : ∀ x, ((proto.tabCodec (S.td.level x).1).enc (nodeData x).tab).length ≤ M_tab
  /-- Vertex-side cyclic prefix-merge auxiliary record for each `(v, k)`. -/
  vertAux : ∀ (v : V) (hx : (Sum.inl v : V ⊕ Face M) ∈
      {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}),
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    Fin (permOrbitPeriod M.rot (rotRoot v)) → DartSlotAux proto (S.td.level ⟨.inl v, hx⟩).1
  /-- Vertex-side cyclic prefix-merge invariants matching `RadialLocalOK` (1b). -/
  vertAux_spec : ∀ (v : V) (hx : (Sum.inl v : V ⊕ Face M) ∈
      {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}),
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    let KSet := {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}
    let recV : TDNodeRec proto := ⟨S.td.level ⟨.inl v, hx⟩, nodeData ⟨.inl v, hx⟩⟩
    let slotOf (x : V ⊕ Face M) : Option (TDNodeRec proto) :=
      @dite _ (x ∈ KSet) (Classical.propDecidable _)
        (fun h ↦ some ⟨S.td.level ⟨x, h⟩, nodeData ⟨x, h⟩⟩) (fun _ ↦ none)
    ∀ (k : Fin (permOrbitPeriod M.rot (rotRoot v))),
      let d := (permOrbitEquiv M.rot (rotRoot v) k).1
      let dAux := vertAux v hx k
      OptMergeStep (proto.checkMerge (recV.1.1 + 1) recV.2.ancInfo)
        dAux.pref1
        (childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d.snd), false)
          (slotOf (.inr (faceOf M d))))
        dAux.pref2 ∧
      (k.1 = 0 → dAux.pref1 =
        childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d.snd), true)
          (slotOf (.inl d.snd))) ∧
      (∀ hk1 : k.1 + 1 < permOrbitPeriod M.rot (rotRoot v),
        let d' := (permOrbitEquiv M.rot (rotRoot v) ⟨k.1 + 1, hk1⟩).1
        let dAux' := vertAux v hx ⟨k.1 + 1, hk1⟩
        OptMergeStep (proto.checkMerge (recV.1.1 + 1) recV.2.ancInfo)
          dAux.pref2
          (childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d'.snd), true)
            (slotOf (.inl d'.snd)))
          dAux'.pref1) ∧
      (k.1 + 1 = permOrbitPeriod M.rot (rotRoot v) →
        match dAux.pref2 with
        | none => proto.checkLeaf recV.1.1 recV.2.ancInfo (vertNodeId (vid v)) recV.2.tab
        | some Tlast => proto.checkParent recV.1.1 recV.2.ancInfo Tlast recV.2.tab) ∧
      (∀ T, dAux.pref1 = some T → ((proto.tabCodec (recV.1.1 + 1)).enc T).length ≤ M_tab) ∧
      (∀ T, dAux.pref2 = some T → ((proto.tabCodec (recV.1.1 + 1)).enc T).length ≤ M_tab)
  /-- Face-side cyclic prefix-merge and prefix-OR auxiliary record for each `(f, k)`. -/
  faceAux : ∀ (f : Face M) (hx : (Sum.inr f : V ⊕ Face M) ∈
      {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}),
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    Fin (permOrbitPeriod M.facePerm (faceRoot f)) → FaceSlotAux proto (S.td.level ⟨.inr f, hx⟩).1
  /-- Face-side invariants matching `RadialLocalOK` (1c)-(1d). -/
  faceAux_spec : ∀ (f : Face M) (hx : (Sum.inr f : V ⊕ Face M) ∈
      {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}),
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    let KSet := {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}
    let recF : TDNodeRec proto := ⟨S.td.level ⟨.inr f, hx⟩, nodeData ⟨.inr f, hx⟩⟩
    let slotOf (x : V ⊕ Face M) : Option (TDNodeRec proto) :=
      @dite _ (x ∈ KSet) (Classical.propDecidable _)
        (fun h ↦ some ⟨S.td.level ⟨x, h⟩, nodeData ⟨x, h⟩⟩) (fun _ ↦ none)
    ∀ (k : Fin (permOrbitPeriod M.facePerm (faceRoot f))),
      let d := (permOrbitEquiv M.facePerm (faceRoot f) k).1
      let fAux := faceAux f hx k
      (k.1 = 0 →
        fAux.seenParent = decide (recF.2.parentDart = ((vid d.fst, vid d.snd), false)) ∧
        (∀ i : Fin recF.1.1,
          fAux.seenAnc i = decide (vertNodeId (vid d.fst) = recF.2.ancInfo.anc i.castSucc)) ∧
        fAux.pref =
          childSlotTab proto recF.1.1 (faceNodeId (faceIdFn f)) ((vid d.fst, vid d.snd), false)
            (slotOf (.inl d.fst))) ∧
      (∀ hk1 : k.1 + 1 < permOrbitPeriod M.facePerm (faceRoot f),
        let d' := (permOrbitEquiv M.facePerm (faceRoot f) ⟨k.1 + 1, hk1⟩).1
        let fAux' := faceAux f hx ⟨k.1 + 1, hk1⟩
        fAux'.seenParent =
          (fAux.seenParent || decide (recF.2.parentDart = ((vid d'.fst, vid d'.snd), false))) ∧
        (∀ i : Fin recF.1.1, fAux'.seenAnc i =
          (fAux.seenAnc i || decide (vertNodeId (vid d'.fst) = recF.2.ancInfo.anc i.castSucc))) ∧
        OptMergeStep (proto.checkMerge (recF.1.1 + 1) recF.2.ancInfo)
          fAux.pref
          (childSlotTab proto recF.1.1 (faceNodeId (faceIdFn f)) ((vid d'.fst, vid d'.snd), false)
            (slotOf (.inl d'.fst)))
          fAux'.pref) ∧
      (k.1 + 1 = permOrbitPeriod M.facePerm (faceRoot f) →
        (recF.1.1 ≠ 0 → fAux.seenParent = true) ∧
        (∀ i : Fin recF.1.1,
          recF.2.ancInfo.adjRad i.castSucc (Fin.last recF.1.1) = fAux.seenAnc i) ∧
        match fAux.pref with
        | none => proto.checkLeaf recF.1.1 recF.2.ancInfo (faceNodeId (faceIdFn f)) recF.2.tab
        | some Tlast => proto.checkParent recF.1.1 recF.2.ancInfo Tlast recF.2.tab) ∧
      (∀ T, fAux.pref = some T → ((proto.tabCodec (recF.1.1 + 1)).enc T).length ≤ M_tab)

/-- Underlying `TDNodeRec` of `CompBuildData` at node `x` (definitionally at level
`D.S.td.level x`). -/
@[expose]
def CompBuildData.nodeRec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : PlanarMap G} {vid : V → ℕ} {faceIdFn : Face M → ℕ × ℕ}
    {p : ℕ} {proto : DPProto p} {color : V ⊕ Face M → Fin (planarColorNum p)}
    {rotRoot : V → G.Dart} {faceRoot : Face M → G.Dart}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph M).induce
      {x : V ⊕ Face M |
        color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    {M_tab : ℕ} (D : CompBuildData M vid faceIdFn proto color rotRoot faceRoot s K M_tab)
    (x : {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}) : TDNodeRec proto :=
  ⟨D.S.td.level x, D.nodeData x⟩

/-- Pair expansion for `CompBuildData.nodeRec`. -/
theorem CompBuildData.nodeRec_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : PlanarMap G} {vid : V → ℕ} {faceIdFn : Face M → ℕ × ℕ}
    {p : ℕ} {proto : DPProto p} {color : V ⊕ Face M → Fin (planarColorNum p)}
    {rotRoot : V → G.Dart} {faceRoot : Face M → G.Dart}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph M).induce
      {x : V ⊕ Face M |
        color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    {M_tab : ℕ} (D : CompBuildData M vid faceIdFn proto color rotRoot faceRoot s K M_tab)
    (x : {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}) :
    D.nodeRec x = ⟨D.S.td.level x, D.nodeData x⟩ :=
  rfl

/-- Build `CompBuildData` for a single `(s, K)` from `HasTreedepthLe` and the DP oracle. -/
theorem exists_compBuildData {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : PlanarMap G) {vid : V → ℕ} (hid : Function.Injective vid)
    (faceIdFn : Face M → ℕ × ℕ) (hfid_inj : Function.Injective faceIdFn)
    {p : ℕ} (proto : DPProto p) (color : V ⊕ Face M → Fin (planarColorNum p))
    (rotRoot : V → G.Dart) (hrotRoot : ∀ v, (rotRoot v).fst = v)
    (faceRoot : Face M → G.Dart) (hfaceRoot : ∀ f, faceOf M (faceRoot f) = f)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (htd_I : HasTreedepthLe
      ((augRadialGraph M).induce
        {x : V ⊕ Face M | color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2})
      (planarTDHeight p))
    (K : ((augRadialGraph M).induce
      {x : V ⊕ Face M |
        color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    (M_tab : ℕ)
    (horacle_K :
      let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
      let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
      ∀ (S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p))
        (children : KSet → List KSet)
        (_hch_nd : ∀ x, (children x).Nodup)
        (_hch_mem : ∀ x u, u ∈ children x ↔ S.td.parent u = some x),
        ∃ (tab : ∀ x : KSet, proto.Tab (S.td.level x))
          (pref : ∀ x : KSet, Fin (children x).length → proto.Tab ((S.td.level x : ℕ) + 1)),
          (∀ x, children x = [] →
            proto.checkLeaf (S.td.level x)
              (FinAncInfo.ofLocalAncInfo
                ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                  (nodeIdOf vid faceIdFn) isVertNat))
              (nodeIdOf vid faceIdFn x.1) (tab x)) ∧
          (∀ (x : KSet) (hpos : 0 < (children x).length)
              (hlev : (S.td.level ((children x)[0]'hpos) : ℕ) = (S.td.level x : ℕ) + 1),
            pref x ⟨0, hpos⟩ = proto.tabCast hlev (tab ((children x)[0]'hpos))) ∧
          (∀ (x : KSet) (j : ℕ) (hj : j + 1 < (children x).length)
              (hlev : (S.td.level ((children x)[j + 1]'hj) : ℕ) = (S.td.level x : ℕ) + 1),
            proto.checkMerge ((S.td.level x : ℕ) + 1)
              (FinAncInfo.ofLocalAncInfo
                ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                  (nodeIdOf vid faceIdFn) isVertNat))
              (pref x ⟨j, by omega⟩) (proto.tabCast hlev (tab ((children x)[j + 1]'hj)))
              (pref x ⟨j + 1, hj⟩)) ∧
          (∀ (x : KSet) (hpos : 0 < (children x).length),
            proto.checkParent (S.td.level x)
              (FinAncInfo.ofLocalAncInfo
                ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                  (nodeIdOf vid faceIdFn) isVertNat))
              (pref x ⟨(children x).length - 1, Nat.sub_lt hpos (by omega)⟩) (tab x)) ∧
          proto.checkRoot (proto.tabCast S.level_root (tab S.root)) ∧
          (∀ x, ((proto.tabCodec (S.td.level x)).enc (tab x)).length ≤ M_tab) ∧
          (∀ x j, ((proto.tabCodec ((S.td.level x : ℕ) + 1)).enc (pref x j)).length ≤ M_tab)) :
    Nonempty (CompBuildData M vid faceIdFn proto color rotRoot faceRoot s K M_tab) := by
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have _ : Finite (Face M) := finite_face M
  let _ : DecidableEq (Face M) := Classical.decEq _
  let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
  let H_I := (augRadialGraph M).induce {x : V ⊕ Face M | color x ∈ I}
  let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
  let _ : DecidableEq KSet := Classical.decEq _
  let nodeId := nodeIdOf vid faceIdFn
  have hnode_inj : Function.Injective nodeId := nodeIdOf_injective hid hfid_inj
  -- Step 1: Build `S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p)`.
  let isoK : ((augRadialGraph M).induce KSet) ≃g (H_I.induce K.supp) :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have htd_K : HasTreedepthLe ((augRadialGraph M).induce KSet) (planarTDHeight p) :=
    (htd_I.induce K.supp).of_iso isoK
  obtain ⟨r0_I, hr0_I⟩ := K.nonempty_supp
  let r0 : KSet := ⟨r0_I.1, r0_I.2, hr0_I⟩
  have hconn_K : ((augRadialGraph M).induce KSet).Connected := by
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨r0⟩
    have hreach : H_I.Reachable ⟨x.1, x.2.choose⟩ ⟨y.1, y.2.choose⟩ :=
      ConnectedComponent.exact (x.2.choose_spec.trans y.2.choose_spec.symm)
    obtain ⟨w⟩ := hreach
    have hlift : ∀ {a b : {z : V ⊕ Face M | color z ∈ I}} (q : H_I.Walk a b) (ha : a ∈ K.supp),
        ((augRadialGraph M).induce KSet).Reachable ⟨a.1, a.2, ha⟩
          ⟨b.1, b.2, by
            rw [ConnectedComponent.mem_supp_iff] at ha ⊢
            exact (ConnectedComponent.sound ⟨q⟩).symm.trans ha⟩ := by
      intro a b q ha
      induction q with
      | nil => exact Reachable.refl _
      | @cons u v _ huv q' ih =>
        have hv : v ∈ K.supp := by
          rw [ConnectedComponent.mem_supp_iff] at ha ⊢
          exact (ConnectedComponent.sound (Adj.reachable huv)).symm.trans ha
        have hadj_K : ((augRadialGraph M).induce KSet).Adj ⟨u.1, u.2, ha⟩ ⟨v.1, v.2, hv⟩ := huv
        exact (Adj.reachable hadj_K).trans (ih hv)
    exact hlift w x.2.choose_spec
  obtain ⟨TD, hTD_r, hTD_l, hTD_par⟩ := exists_spanning_treedepthDecomp hconn_K htd_K r0
  let S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p) :=
    ⟨TD, r0, hTD_r, hTD_l, hTD_par⟩
  -- Step 2: Canonical `parentDart : KSet → (ℕ × ℕ) × Bool` for every `x : KSet`.
  have hpar_dart_ex : ∀ x : KSet,
      ∃ pd : (ℕ × ℕ) × Bool,
        (∀ par, S.td.parent x = some par →
          match x.1, par.1 with
          | .inl v, .inl w => G.Adj v w ∧ pd = ((vid w, vid v), true)
          | .inl v, .inr f => ∃ d : G.Dart, d.fst = v ∧ faceOf M d = f ∧
              pd = ((vid d.fst, vid d.snd), false)
          | .inr f, .inl v => ∃ d : G.Dart, d.fst = v ∧ faceOf M d = f ∧
              pd = ((vid d.fst, vid d.snd), false)
          | .inr _, .inr _ => False) ∧
        (∀ {B : ℕ}, (∀ v, vid v ≤ B) → pd.1.1 ≤ B ∧ pd.1.2 ≤ B) := by
    intro x
    by_cases hxr : x = S.root
    · refine ⟨((0, 0), false), fun par hp ↦ ?_, fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
      rw [hxr, S.parent_root] at hp; simp at hp
    · obtain ⟨par, hpar, hadj, _⟩ := S.parent_of_ne_root x hxr
      have hpar_uniq : ∀ par', S.td.parent x = some par' → par' = par := fun par' hp' ↦
        Option.some.inj (hp'.symm.trans hpar)
      rcases x with ⟨x, hx⟩; rcases par with ⟨par, hparK⟩
      cases x with
      | inl v =>
        cases par with
        | inl w =>
          refine ⟨((vid w, vid v), true), fun par' hp' ↦ ?_, fun hB ↦ ⟨hB w, hB v⟩⟩
          obtain rfl := hpar_uniq par' hp'
          exact ⟨hadj, rfl⟩
        | inr f =>
          obtain ⟨d, hdf, hdv⟩ := (vertexIncidentFace_iff M).mp hadj
          refine ⟨((vid d.fst, vid d.snd), false), fun par' hp' ↦ ?_,
            fun hB ↦ ⟨hB d.fst, hB d.snd⟩⟩
          obtain rfl := hpar_uniq par' hp'
          exact ⟨d, hdv, hdf, rfl⟩
      | inr f =>
        cases par with
        | inl v =>
          obtain ⟨d, hdf, hdv⟩ := (vertexIncidentFace_iff M).mp hadj
          refine ⟨((vid d.fst, vid d.snd), false), fun par' hp' ↦ ?_,
            fun hB ↦ ⟨hB d.fst, hB d.snd⟩⟩
          obtain rfl := hpar_uniq par' hp'
          exact ⟨d, hdv, hdf, rfl⟩
        | inr g => exact (augRadialGraph_adj_inr_inr M f g hadj).elim
  let parentDart : KSet → (ℕ × ℕ) × Bool := fun x ↦ (hpar_dart_ex x).choose
  have hpd_spec := fun x ↦ (hpar_dart_ex x).choose_spec.1
  have hpd_le : ∀ {B : ℕ}, (∀ v, vid v ≤ B) →
      ∀ x, (parentDart x).1.1 ≤ B ∧ (parentDart x).1.2 ≤ B :=
    fun hB x ↦ (hpar_dart_ex x).choose_spec.2 hB
  -- Step 3: Canonical `slotK` and `children : KSet → List KSet` matching `RadialLocalOK`.
  let vSlotK (v : V) (hx : (Sum.inl v : V ⊕ Face M) ∈ KSet)
      (idx : Fin (2 * permOrbitPeriod M.rot (rotRoot v))) : Option KSet :=
    let d := (permOrbitEquiv M.rot (rotRoot v) ⟨idx.1 / 2, by omega⟩).1
    if idx.1 % 2 = 0 then
      @dite _ (∃ y : KSet, y.1 = .inl d.snd ∧ S.td.parent y = some ⟨.inl v, hx⟩ ∧
          parentDart y = ((vid v, vid d.snd), true))
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
    else
      @dite _ (∃ y : KSet, y.1 = .inr (faceOf M d) ∧ S.td.parent y = some ⟨.inl v, hx⟩ ∧
          parentDart y = ((vid v, vid d.snd), false))
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let fSlotK (f : Face M) (hx : (Sum.inr f : V ⊕ Face M) ∈ KSet)
      (idx : Fin (permOrbitPeriod M.facePerm (faceRoot f))) : Option KSet :=
    let d := (permOrbitEquiv M.facePerm (faceRoot f) idx).1
    @dite _ (∃ y : KSet, y.1 = .inl d.fst ∧ S.td.parent y = some ⟨.inr f, hx⟩ ∧
        parentDart y = ((vid d.fst, vid d.snd), false))
      (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let optListOf (x : KSet) : List (Option KSet) :=
    match x with
    | ⟨.inl v, hx⟩ => (List.finRange (2 * permOrbitPeriod M.rot (rotRoot v))).map (vSlotK v hx)
    | ⟨.inr f, hx⟩ => (List.finRange (permOrbitPeriod M.facePerm (faceRoot f))).map (fSlotK f hx)
  let children (x : KSet) : List KSet := (optListOf x).filterMap id
  have hrot_fst_k : ∀ (v : V) (k : Fin (permOrbitPeriod M.rot (rotRoot v))),
      (permOrbitEquiv M.rot (rotRoot v) k).1.fst = v := by
    intro v k
    rw [permOrbitEquiv_apply]
    have hpow : ∀ (m : ℕ) (d : G.Dart), ((M.rot ^ m) d).fst = d.fst := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
    rw [hpow, hrotRoot v]
  have hface_of_k : ∀ (f : Face M) (k : Fin (permOrbitPeriod M.facePerm (faceRoot f))),
      faceOf M (permOrbitEquiv M.facePerm (faceRoot f) k).1 = f := by
    intro f k
    rw [permOrbitEquiv_apply]
    have hpow : ∀ (m : ℕ) (d : G.Dart), faceOf M ((M.facePerm ^ m) d) = faceOf M d := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, faceOf_facePerm, ih]
    rw [hpow, hfaceRoot f]
  have hch_mem : ∀ x u, u ∈ children x ↔ S.td.parent u = some x := by
    intro x u
    rcases x with ⟨x, hx⟩
    cases x with
    | inl v =>
      simp only [children, optListOf, List.mem_filterMap, List.mem_map, List.mem_finRange,
        true_and, id_eq]
      constructor
      · rintro ⟨o, ⟨idx, rfl⟩, hu⟩
        dsimp only [vSlotK] at hu
        by_cases hpar : idx.1 % 2 = 0
        · rw [ite_eq_left hpar] at hu; split_ifs at hu with h1
          have hEq : h1.choose = u := Option.some.inj hu; rw [← hEq]; exact h1.choose_spec.2.1
        · rw [ite_eq_right hpar] at hu; split_ifs at hu with h2
          have hEq : h2.choose = u := Option.some.inj hu; rw [← hEq]; exact h2.choose_spec.2.1
      · intro hpar
        have htag := hpd_spec u ⟨.inl v, hx⟩ hpar
        rcases u with ⟨u, hu⟩
        cases u with
        | inl w =>
          obtain ⟨hadj, hpd⟩ := htag
          let d : G.Dart := ⟨(v, w), hadj.symm⟩
          let eRot := permOrbitEquiv M.rot (rotRoot v)
          let k := eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩
          have hdk : (eRot k).1 = d := congrArg Subtype.val (eRot.apply_symm_apply _)
          refine ⟨some ⟨.inl w, hu⟩, ⟨⟨2 * k.1, by omega⟩, ?_⟩, rfl⟩
          have hdiv : (2 * k.1) / 2 = k.1 := by omega
          have hmod : (2 * k.1) % 2 = 0 := by omega
          have hfin : (⟨(2 * k.1) / 2, by omega⟩ : Fin (permOrbitPeriod M.rot (rotRoot v))) = k :=
            Fin.ext hdiv
          have hd_snd : (permOrbitEquiv M.rot (rotRoot v) ⟨(2 * k.1) / 2, by omega⟩).1.snd = w := by
            rw [hfin]; exact congrArg (fun e : G.Dart ↦ e.snd) hdk
          have hex : ∃ y : KSet,
              y.1 = .inl (permOrbitEquiv M.rot (rotRoot v) ⟨(2 * k.1) / 2, by omega⟩).1.snd ∧
              S.td.parent y = some ⟨.inl v, hx⟩ ∧
              parentDart y =
                ((vid v, vid (permOrbitEquiv M.rot (rotRoot v) ⟨(2 * k.1) / 2, by omega⟩).1.snd),
                  true) :=
            ⟨⟨.inl w, hu⟩, by rw [hd_snd], hpar, by rw [hd_snd]; exact hpd⟩
          dsimp only [vSlotK]
          rw [ite_eq_left hmod, dite_eq_left hex]
          congr 1; apply Subtype.ext
          exact hex.choose_spec.1.trans (congrArg Sum.inl hd_snd)
        | inr f =>
          obtain ⟨d, hdv, hdf, hpd⟩ := htag
          let eRot := permOrbitEquiv M.rot (rotRoot v)
          let k := eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (by rw [hrotRoot v, hdv])⟩
          have hdk : (eRot k).1 = d := congrArg Subtype.val (eRot.apply_symm_apply _)
          refine ⟨some ⟨.inr f, hu⟩, ⟨⟨2 * k.1 + 1, by omega⟩, ?_⟩, rfl⟩
          have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
          have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          have hfin : (⟨(2 * k.1 + 1) / 2, by omega⟩ :
              Fin (permOrbitPeriod M.rot (rotRoot v))) = k := Fin.ext hdiv
          have hd_eq : (permOrbitEquiv M.rot (rotRoot v) ⟨(2 * k.1 + 1) / 2, by omega⟩).1 = d := by
            rw [hfin]; exact hdk
          have hex : ∃ y : KSet,
              y.1 = .inr (faceOf M (permOrbitEquiv M.rot (rotRoot v)
                ⟨(2 * k.1 + 1) / 2, by omega⟩).1) ∧
              S.td.parent y = some ⟨.inl v, hx⟩ ∧
              parentDart y =
                ((vid v, vid (permOrbitEquiv M.rot (rotRoot v)
                  ⟨(2 * k.1 + 1) / 2, by omega⟩).1.snd), false) :=
            ⟨⟨.inr f, hu⟩, by rw [hd_eq, hdf], hpar, by rw [hd_eq, ← hdv]; exact hpd⟩
          dsimp only [vSlotK]
          rw [ite_eq_right hmod, dite_eq_left hex]
          congr 1; apply Subtype.ext
          exact hex.choose_spec.1.trans (congrArg Sum.inr (by rw [hd_eq, hdf]))
    | inr f =>
      simp only [children, optListOf, List.mem_filterMap, List.mem_map, List.mem_finRange,
        true_and, id_eq]
      constructor
      · rintro ⟨o, ⟨idx, rfl⟩, hu⟩
        dsimp only [fSlotK] at hu; split_ifs at hu with h1
        have hEq : h1.choose = u := Option.some.inj hu; rw [← hEq]; exact h1.choose_spec.2.1
      · intro hpar
        have htag := hpd_spec u ⟨.inr f, hx⟩ hpar
        rcases u with ⟨u, hu⟩
        cases u with
        | inr g => exact htag.elim
        | inl v =>
          obtain ⟨d, hdv, hdf, hpd⟩ := htag
          let eFace := permOrbitEquiv M.facePerm (faceRoot f)
          let k := eFace.symm ⟨d, (faceOf_eq_iff M).mp ((hfaceRoot f).trans hdf.symm)⟩
          have hdk : (permOrbitEquiv M.facePerm (faceRoot f) k).1 = d :=
            congrArg Subtype.val (eFace.apply_symm_apply _)
          refine ⟨some ⟨.inl v, hu⟩, ⟨k, ?_⟩, rfl⟩
          have hex : ∃ y : KSet, y.1 = .inl (permOrbitEquiv M.facePerm (faceRoot f) k).1.fst ∧
              S.td.parent y = some ⟨.inr f, hx⟩ ∧
              parentDart y = ((vid (permOrbitEquiv M.facePerm (faceRoot f) k).1.fst,
                vid (permOrbitEquiv M.facePerm (faceRoot f) k).1.snd), false) :=
            ⟨⟨.inl v, hu⟩, by rw [hdk, hdv], hpar, by rw [hdk]; exact hpd⟩
          dsimp only [fSlotK]
          rw [dite_eq_left hex]
          congr 1; apply Subtype.ext
          exact hex.choose_spec.1.trans (congrArg Sum.inl (by rw [hdk, hdv]))
  have hch_nd : ∀ x, (children x).Nodup := by
    rintro ⟨x, hx⟩
    cases x with
    | inl v =>
      apply filterMap_id_nodup_of_injC
      intro i j hi hj a ha hb
      simp only [optListOf, List.length_map, List.length_finRange] at hi hj
      simp only [optListOf, List.getElem_map, List.getElem_finRange] at ha hb
      dsimp only [vSlotK, Fin.cast] at ha hb
      by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
      · rw [ite_eq_left hpi] at ha; rw [ite_eq_left hpj] at hb
        split_ifs at ha with h1a; split_ifs at hb with h1b
        have heqa : h1a.choose = a := Option.some.inj ha
        have heqb : h1b.choose = a := Option.some.inj hb
        have hsnd := Sum.inl.inj ((heqa ▸ h1a.choose_spec.1).symm.trans (heqb ▸ h1b.choose_spec.1))
        have hdeq : (permOrbitEquiv M.rot (rotRoot v) ⟨i / 2, by omega⟩).1 =
            (permOrbitEquiv M.rot (rotRoot v) ⟨j / 2, by omega⟩).1 := SimpleGraph.Dart.ext _ _
          (Prod.ext ((hrot_fst_k v _).trans (hrot_fst_k v _).symm) hsnd)
        have hk : i / 2 = j / 2 := congrArg Fin.val
          ((permOrbitEquiv M.rot (rotRoot v)).injective (Subtype.ext hdeq))
        omega
      · rw [ite_eq_left hpi] at ha; rw [ite_eq_right hpj] at hb
        split_ifs at ha with h1a; split_ifs at hb with h2b
        have heqa : h1a.choose = a := Option.some.inj ha
        have heqb : h2b.choose = a := Option.some.inj hb
        exact (Sum.inl_ne_inr
          ((heqa ▸ h1a.choose_spec.1).symm.trans (heqb ▸ h2b.choose_spec.1))).elim
      · rw [ite_eq_right hpi] at ha; rw [ite_eq_left hpj] at hb
        split_ifs at ha with h2a; split_ifs at hb with h1b
        have heqa : h2a.choose = a := Option.some.inj ha
        have heqb : h1b.choose = a := Option.some.inj hb
        exact (Sum.inl_ne_inr
          ((heqb ▸ h1b.choose_spec.1).symm.trans (heqa ▸ h2a.choose_spec.1))).elim
      · rw [ite_eq_right hpi] at ha; rw [ite_eq_right hpj] at hb
        split_ifs at ha with h2a; split_ifs at hb with h2b
        have heqa : h2a.choose = a := Option.some.inj ha
        have heqb : h2b.choose = a := Option.some.inj hb
        have hpd_eq := (heqa ▸ h2a.choose_spec.2.2).symm.trans (heqb ▸ h2b.choose_spec.2.2)
        have hsnd : (permOrbitEquiv M.rot (rotRoot v) ⟨i / 2, by omega⟩).1.snd =
            (permOrbitEquiv M.rot (rotRoot v) ⟨j / 2, by omega⟩).1.snd :=
          hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.2) hpd_eq)
        have hdeq : (permOrbitEquiv M.rot (rotRoot v) ⟨i / 2, by omega⟩).1 =
            (permOrbitEquiv M.rot (rotRoot v) ⟨j / 2, by omega⟩).1 := SimpleGraph.Dart.ext _ _
          (Prod.ext ((hrot_fst_k v _).trans (hrot_fst_k v _).symm) hsnd)
        have hk : i / 2 = j / 2 := congrArg Fin.val
          ((permOrbitEquiv M.rot (rotRoot v)).injective (Subtype.ext hdeq))
        omega
    | inr f =>
      apply filterMap_id_nodup_of_injC
      intro i j hi hj a ha hb
      simp only [optListOf, List.length_map, List.length_finRange] at hi hj
      simp only [optListOf, List.getElem_map, List.getElem_finRange] at ha hb
      dsimp only [fSlotK, Fin.cast] at ha hb
      split_ifs at ha with h1a; split_ifs at hb with h1b
      have heqa : h1a.choose = a := Option.some.inj ha
      have heqb : h1b.choose = a := Option.some.inj hb
      have hpd_eq := (heqa ▸ h1a.choose_spec.2.2).symm.trans (heqb ▸ h1b.choose_spec.2.2)
      have hfst := hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.1) hpd_eq)
      have hsnd := hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.2) hpd_eq)
      have hdeq : (permOrbitEquiv M.facePerm (faceRoot f) ⟨i, hi⟩).1 =
          (permOrbitEquiv M.facePerm (faceRoot f) ⟨j, hj⟩).1 :=
        SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
      exact congrArg Fin.val ((permOrbitEquiv M.facePerm (faceRoot f)).injective (Subtype.ext hdeq))
  -- Step 4: Call `horacle_K` to obtain `(tab, pref)` and build `nodeData` / `nodeRec`.
  obtain ⟨tab, pref, hleaf, hpref0, hprefS, hpar_chk, hroot_ok, htab_bd, hpref_bd⟩ :=
    horacle_K S children hch_nd hch_mem
  let nodeData (x : KSet) : TDLevelData proto (S.td.level x).1 :=
    { rootId := nodeId S.root.1
      parentId := match S.td.parent x with
        | none => nodeId x.1
        | some par => nodeId par.1
      parentDart := parentDart x
      ancInfo := FinAncInfo.ofLocalAncInfo
        ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map nodeId isVertNat)
      tab := tab x }
  let nodeRec (x : KSet) : TDNodeRec proto := ⟨S.td.level x, nodeData x⟩
  have hslotOf_spec : ∀ (x : KSet),
      let slotOf (z : V ⊕ Face M) : Option (TDNodeRec proto) :=
        @dite _ (z ∈ KSet) (Classical.propDecidable _)
          (fun h ↦ some ⟨S.td.level ⟨z, h⟩, nodeData ⟨z, h⟩⟩) (fun _ ↦ none)
      ∀ (y : V ⊕ Face M) (tag : (ℕ × ℕ) × Bool),
        childSlotTab proto (S.td.level x).1 (nodeId x.1) tag (slotOf y) =
          liftTabOptC proto nodeRec (S.td.level x).1
            (@dite _ (∃ u : KSet, u.1 = y ∧ S.td.parent u = some x ∧ parentDart u = tag)
              (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)) := by
    intro x slotOf y tag
    dsimp only [slotOf]
    by_cases hy : y ∈ KSet
    · rw [dite_eq_left hy, childSlotTab_some]
      let u0 : KSet := ⟨y, hy⟩
      by_cases hcond : (S.td.level u0).1 = (S.td.level x).1 + 1 ∧
          (nodeData u0).parentId = nodeId x.1 ∧
          (nodeData u0).parentDart = tag
      · have hu_par : S.td.parent u0 = some x := by
          cases hp : S.td.parent u0 with
          | none =>
            have hlev0 : (S.td.level u0).1 = 0 := by
              by_contra hne
              have hu_ne : u0 ≠ S.root := fun h ↦ by rw [h, S.level_root] at hne; exact hne rfl
              obtain ⟨par, hpar, _, _⟩ := S.parent_of_ne_root u0 hu_ne
              rw [hp] at hpar; simp at hpar
            have h1 := hcond.1; omega
          | some par =>
            have hpid := hcond.2.1; dsimp only [nodeData] at hpid; rw [hp] at hpid
            have : par = x := Subtype.ext (hnode_inj hpid)
            rw [← this]
        have hex : ∃ u : KSet, u.1 = y ∧ S.td.parent u = some x ∧ parentDart u = tag :=
          ⟨u0, rfl, hu_par, hcond.2.2⟩
        rw [dite_eq_left hcond, dite_eq_left hex]
        have hch : hex.choose = u0 := Subtype.ext hex.choose_spec.1
        dsimp only [liftTabOptC]
        rw [hch, dite_eq_left hcond.1]
      · rw [dite_eq_right hcond]
        have hno : ¬ ∃ u : KSet, u.1 = y ∧ S.td.parent u = some x ∧ parentDart u = tag := by
          rintro ⟨u, huy, hpu, hpd⟩
          have hu_eq : u = u0 := Subtype.ext huy; subst hu_eq
          have hlev := S.level_child_eq hpu
          exact hcond ⟨hlev, by dsimp only [nodeData]; rw [hpu], hpd⟩
        rw [dite_eq_right hno]; rfl
    · rw [dite_eq_right hy]
      have hno : ¬ ∃ u : KSet, u.1 = y ∧ S.td.parent u = some x ∧ parentDart u = tag := by
        rintro ⟨u, huy, _, _⟩; exact hy (huy ▸ u.2)
      rw [dite_eq_right hno]; rfl
  -- Step 5: Build vertex prefix chains via `exists_optionPrefixChain`.
  have hvert_chain : ∀ (v : V) (hx : (Sum.inl v : V ⊕ Face M) ∈ KSet),
      ∃ fAux : Fin (permOrbitPeriod M.rot (rotRoot v)) →
          DartSlotAux proto (S.td.level ⟨.inl v, hx⟩).1,
        let recV : TDNodeRec proto := ⟨S.td.level ⟨.inl v, hx⟩, nodeData ⟨.inl v, hx⟩⟩
        let slotOf (z : V ⊕ Face M) : Option (TDNodeRec proto) :=
          @dite _ (z ∈ KSet) (Classical.propDecidable _)
            (fun h ↦ some ⟨S.td.level ⟨z, h⟩, nodeData ⟨z, h⟩⟩) (fun _ ↦ none)
        ∀ k : Fin (permOrbitPeriod M.rot (rotRoot v)),
          let d := (permOrbitEquiv M.rot (rotRoot v) k).1
          let dAux := fAux k
          OptMergeStep (proto.checkMerge (recV.1.1 + 1) recV.2.ancInfo)
            dAux.pref1
            (childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d.snd), false)
              (slotOf (.inr (faceOf M d))))
            dAux.pref2 ∧
          (k.1 = 0 → dAux.pref1 =
            childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d.snd), true)
              (slotOf (.inl d.snd))) ∧
          (∀ hk1 : k.1 + 1 < permOrbitPeriod M.rot (rotRoot v),
            let d' := (permOrbitEquiv M.rot (rotRoot v) ⟨k.1 + 1, hk1⟩).1
            let dAux' := fAux ⟨k.1 + 1, hk1⟩
            OptMergeStep (proto.checkMerge (recV.1.1 + 1) recV.2.ancInfo)
              dAux.pref2
              (childSlotTab proto recV.1.1 (vertNodeId (vid v)) ((vid v, vid d'.snd), true)
                (slotOf (.inl d'.snd)))
              dAux'.pref1) ∧
          (k.1 + 1 = permOrbitPeriod M.rot (rotRoot v) →
            match dAux.pref2 with
            | none => proto.checkLeaf recV.1.1 recV.2.ancInfo (vertNodeId (vid v)) recV.2.tab
            | some Tlast => proto.checkParent recV.1.1 recV.2.ancInfo Tlast recV.2.tab) ∧
          (∀ T, dAux.pref1 = some T → ((proto.tabCodec (recV.1.1 + 1)).enc T).length ≤ M_tab) ∧
          (∀ T, dAux.pref2 = some T → ((proto.tabCodec (recV.1.1 + 1)).enc T).length ≤ M_tab) := by
    intro v hx
    let x : KSet := ⟨.inl v, hx⟩
    set P := permOrbitPeriod M.rot (rotRoot v)
    have hP : 0 < P := (permOrbitPeriod_spec M.rot (rotRoot v)).1
    let Lopt : List (Option KSet) := optListOf x
    let Ltab : List (Option (proto.Tab ((S.td.level x).1 + 1))) :=
      Lopt.map (liftTabOptC proto nodeRec (S.td.level x).1)
    have hLtab_len : Ltab.length = 2 * P := by simp [Ltab, Lopt, optListOf, x, P]
    have hLopt_lev : ∀ u, some u ∈ Lopt → (nodeRec u).1.1 = (S.td.level x).1 + 1 := fun u hu ↦
      S.level_child_eq ((hch_mem x u).mp (List.mem_filterMap.mpr ⟨some u, hu, rfl⟩))
    have hC_len : (Ltab.filterMap id).length = (children x).length :=
      filterMap_liftTabOptC_length proto nodeRec (S.td.level x).1 Lopt hLopt_lev
    let prC : Fin (Ltab.filterMap id).length → proto.Tab ((S.td.level x).1 + 1) :=
      fun j ↦ pref x ⟨j.1, by omega⟩
    have hprC_0 : ∀ hC : 0 < (Ltab.filterMap id).length,
        prC ⟨0, hC⟩ = (Ltab.filterMap id)[0]'hC := fun hC ↦ by
      have hpos : 0 < (children x).length := by omega
      have hlev := S.level_child_eq ((hch_mem x ((children x)[0]'hpos)).mp (List.getElem_mem hpos))
      have hget := filterMap_liftTabOptC_getElem proto nodeRec (S.td.level x).1 Lopt hLopt_lev
        0 hpos hlev
      exact (hpref0 x hpos hlev).trans hget.symm
    have hprC_s : ∀ (j : ℕ) (hj : j + 1 < (Ltab.filterMap id).length),
        proto.checkMerge ((S.td.level x).1 + 1) (nodeData x).ancInfo
          (prC ⟨j, by omega⟩) ((Ltab.filterMap id)[j + 1]'hj) (prC ⟨j + 1, hj⟩) := fun j hj ↦ by
      have hj' : j + 1 < (children x).length := by omega
      have hlev := S.level_child_eq
        ((hch_mem x ((children x)[j + 1]'hj')).mp (List.getElem_mem hj'))
      have hget := filterMap_liftTabOptC_getElem proto nodeRec (S.td.level x).1 Lopt hLopt_lev
        (j + 1) hj' hlev
      have hst := hprefS x j hj' hlev
      rw [hget]; exact hst
    obtain ⟨acc, hacc0, haccS, ⟨hacc_nil, hacc_pos⟩, hacc_rng⟩ :=
      exists_optionPrefixChain (by omega : 0 < Ltab.length) prC hprC_0 hprC_s
    let fAux : Fin P → DartSlotAux proto (S.td.level x).1 :=
      fun k ↦ ⟨acc ⟨2 * k.1, by omega⟩, acc ⟨2 * k.1 + 1, by omega⟩⟩
    have hLtab_slot : ∀ k : Fin P,
        let d := (permOrbitEquiv M.rot (rotRoot v) k).1
        let slotOf (z : V ⊕ Face M) : Option (TDNodeRec proto) :=
          @dite _ (z ∈ KSet) (Classical.propDecidable _)
            (fun h ↦ some ⟨S.td.level ⟨z, h⟩, nodeData ⟨z, h⟩⟩) (fun _ ↦ none)
        Ltab[2 * k.1]'(by omega) =
          childSlotTab proto (S.td.level x).1 (vertNodeId (vid v)) ((vid v, vid d.snd), true)
            (slotOf (.inl d.snd)) ∧
        Ltab[2 * k.1 + 1]'(by omega) =
          childSlotTab proto (S.td.level x).1 (vertNodeId (vid v)) ((vid v, vid d.snd), false)
            (slotOf (.inr (faceOf M d))) := by
      intro k d slotOf
      have hdiv0 : (2 * k.1) / 2 = k.1 := by omega
      have hmod0 : (2 * k.1) % 2 = 0 := by omega
      have hdiv1 : (2 * k.1 + 1) / 2 = k.1 := by omega
      have hmod1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
      have hfin0 : (⟨(2 * k.1) / 2, by omega⟩ : Fin P) = k := Fin.ext hdiv0
      have hfin1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin P) = k := Fin.ext hdiv1
      constructor
      · dsimp only [Ltab, Lopt, x, optListOf]
        simp only [List.getElem_map, List.getElem_finRange]
        dsimp only [vSlotK, Fin.cast]
        rw [ite_eq_left hmod0, hfin0]
        exact (hslotOf_spec x (.inl d.snd) ((vid v, vid d.snd), true)).symm
      · dsimp only [Ltab, Lopt, x, optListOf]
        simp only [List.getElem_map, List.getElem_finRange]
        dsimp only [vSlotK, Fin.cast]
        rw [ite_eq_right hmod1, hfin1]
        exact (hslotOf_spec x (.inr (faceOf M d)) ((vid v, vid d.snd), false)).symm
    refine ⟨fAux, fun k ↦ ?_⟩
    refine ⟨?_, fun hk0 ↦ ?_, fun hk1 ↦ ?_, fun hkl ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
    · have hst := haccS (2 * k.1) (by omega)
      rw [(hLtab_slot k).2] at hst; exact hst
    · have hfin0 : (⟨2 * k.1, by omega⟩ : Fin Ltab.length) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 : (fAux k).pref1 = Ltab[0]'(by omega) := by
        dsimp only [fAux]; rw [hfin0]; exact hacc0
      have h2 := (hLtab_slot k).1
      have hget0 : Ltab[0]'(by omega) = Ltab[2 * k.1]'(by omega) := by congr 1; omega
      exact h1.trans (hget0.trans h2)
    · have hst := haccS (2 * k.1 + 1) (by omega)
      have h2 := (hLtab_slot ⟨k.1 + 1, hk1⟩).1
      have hfin : (⟨2 * k.1 + 1 + 1, by omega⟩ : Fin Ltab.length) =
          ⟨2 * (k.1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [fAux]
      rw [← hfin]
      have hget : Ltab[2 * k.1 + 1 + 1]'(by omega) = Ltab[2 * (k.1 + 1)]'(by omega) := rfl
      rw [hget, h2] at hst
      exact hst
    · have hfinL : (⟨2 * k.1 + 1, by omega⟩ : Fin Ltab.length) =
          ⟨Ltab.length - 1, Nat.sub_lt (by omega) (by omega)⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [fAux]; rw [hfinL]
      by_cases hnil : children x = []
      · have hC_nil : Ltab.filterMap id = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hC_len, hnil]; rfl)
        rw [hacc_nil hC_nil]; exact hleaf x hnil
      · have hch_pos : 0 < (children x).length := List.length_pos_iff.mpr hnil
        rw [hacc_pos (by omega)]
        have hfin_pr : (⟨(Ltab.filterMap id).length - 1, by omega⟩ : Fin (children x).length) =
            ⟨(children x).length - 1, Nat.sub_lt hch_pos (by omega)⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [prC]; rw [hfin_pr]; exact hpar_chk x hch_pos
    · obtain ⟨j, rfl⟩ := hacc_rng ⟨2 * k.1, by omega⟩ T hT
      exact hpref_bd x ⟨j.1, by omega⟩
    · obtain ⟨j, rfl⟩ := hacc_rng ⟨2 * k.1 + 1, by omega⟩ T hT
      exact hpref_bd x ⟨j.1, by omega⟩
  -- Step 6: Build face prefix chains & prefix-OR booleans via `exists_optionPrefixChain`.
  have hface_chain : ∀ (f : Face M) (hx : (Sum.inr f : V ⊕ Face M) ∈ KSet),
      ∃ gAux : Fin (permOrbitPeriod M.facePerm (faceRoot f)) →
          FaceSlotAux proto (S.td.level ⟨.inr f, hx⟩).1,
        let recF : TDNodeRec proto := ⟨S.td.level ⟨.inr f, hx⟩, nodeData ⟨.inr f, hx⟩⟩
        let slotOf (z : V ⊕ Face M) : Option (TDNodeRec proto) :=
          @dite _ (z ∈ KSet) (Classical.propDecidable _)
            (fun h ↦ some ⟨S.td.level ⟨z, h⟩, nodeData ⟨z, h⟩⟩) (fun _ ↦ none)
        ∀ k : Fin (permOrbitPeriod M.facePerm (faceRoot f)),
          let d := (permOrbitEquiv M.facePerm (faceRoot f) k).1
          let fAux := gAux k
          (k.1 = 0 →
            fAux.seenParent = decide (recF.2.parentDart = ((vid d.fst, vid d.snd), false)) ∧
            (∀ i : Fin recF.1.1,
              fAux.seenAnc i = decide (vertNodeId (vid d.fst) = recF.2.ancInfo.anc i.castSucc)) ∧
            fAux.pref =
              childSlotTab proto recF.1.1 (faceNodeId (faceIdFn f)) ((vid d.fst, vid d.snd), false)
                (slotOf (.inl d.fst))) ∧
          (∀ hk1 : k.1 + 1 < permOrbitPeriod M.facePerm (faceRoot f),
            let d' := (permOrbitEquiv M.facePerm (faceRoot f) ⟨k.1 + 1, hk1⟩).1
            let fAux' := gAux ⟨k.1 + 1, hk1⟩
            fAux'.seenParent =
              (fAux.seenParent || decide (recF.2.parentDart = ((vid d'.fst, vid d'.snd), false))) ∧
            (∀ i : Fin recF.1.1, fAux'.seenAnc i =
              (fAux.seenAnc i ||
                decide (vertNodeId (vid d'.fst) = recF.2.ancInfo.anc i.castSucc))) ∧
            OptMergeStep (proto.checkMerge (recF.1.1 + 1) recF.2.ancInfo)
              fAux.pref
              (childSlotTab proto recF.1.1 (faceNodeId (faceIdFn f))
                ((vid d'.fst, vid d'.snd), false) (slotOf (.inl d'.fst)))
              fAux'.pref) ∧
          (k.1 + 1 = permOrbitPeriod M.facePerm (faceRoot f) →
            (recF.1.1 ≠ 0 → fAux.seenParent = true) ∧
            (∀ i : Fin recF.1.1,
              recF.2.ancInfo.adjRad i.castSucc (Fin.last recF.1.1) = fAux.seenAnc i) ∧
            match fAux.pref with
            | none => proto.checkLeaf recF.1.1 recF.2.ancInfo (faceNodeId (faceIdFn f)) recF.2.tab
            | some Tlast => proto.checkParent recF.1.1 recF.2.ancInfo Tlast recF.2.tab) ∧
          (∀ T, fAux.pref = some T → ((proto.tabCodec (recF.1.1 + 1)).enc T).length ≤ M_tab) := by
    intro f hx
    let x : KSet := ⟨.inr f, hx⟩
    set Lf := permOrbitPeriod M.facePerm (faceRoot f)
    have hLf : 0 < Lf := (permOrbitPeriod_spec M.facePerm (faceRoot f)).1
    let Lopt : List (Option KSet) := optListOf x
    let Ltab : List (Option (proto.Tab ((S.td.level x).1 + 1))) :=
      Lopt.map (liftTabOptC proto nodeRec (S.td.level x).1)
    have hLtab_len : Ltab.length = Lf := by simp [Ltab, Lopt, optListOf, x, Lf]
    have hLopt_lev : ∀ u, some u ∈ Lopt → (nodeRec u).1.1 = (S.td.level x).1 + 1 := fun u hu ↦
      S.level_child_eq ((hch_mem x u).mp (List.mem_filterMap.mpr ⟨some u, hu, rfl⟩))
    have hC_len : (Ltab.filterMap id).length = (children x).length :=
      filterMap_liftTabOptC_length proto nodeRec (S.td.level x).1 Lopt hLopt_lev
    let prC : Fin (Ltab.filterMap id).length → proto.Tab ((S.td.level x).1 + 1) :=
      fun j ↦ pref x ⟨j.1, by omega⟩
    have hprC_0 : ∀ hC : 0 < (Ltab.filterMap id).length,
        prC ⟨0, hC⟩ = (Ltab.filterMap id)[0]'hC := fun hC ↦ by
      have hpos : 0 < (children x).length := by omega
      have hlev := S.level_child_eq ((hch_mem x ((children x)[0]'hpos)).mp (List.getElem_mem hpos))
      have hget := filterMap_liftTabOptC_getElem proto nodeRec (S.td.level x).1 Lopt hLopt_lev
        0 hpos hlev
      exact (hpref0 x hpos hlev).trans hget.symm
    have hprC_s : ∀ (j : ℕ) (hj : j + 1 < (Ltab.filterMap id).length),
        proto.checkMerge ((S.td.level x).1 + 1) (nodeData x).ancInfo
          (prC ⟨j, by omega⟩) ((Ltab.filterMap id)[j + 1]'hj) (prC ⟨j + 1, hj⟩) := fun j hj ↦ by
      have hj' : j + 1 < (children x).length := by omega
      have hlev := S.level_child_eq
        ((hch_mem x ((children x)[j + 1]'hj')).mp (List.getElem_mem hj'))
      have hget := filterMap_liftTabOptC_getElem proto nodeRec (S.td.level x).1 Lopt hLopt_lev
        (j + 1) hj' hlev
      have hst := hprefS x j hj' hlev
      rw [hget]; exact hst
    obtain ⟨acc, hacc0, haccS, ⟨hacc_nil, hacc_pos⟩, hacc_rng⟩ :=
      exists_optionPrefixChain (by omega : 0 < Ltab.length) prC hprC_0 hprC_s
    let seenParFn (k : Fin Lf) : Bool :=
      (List.finRange Lf).any fun j ↦
        decide (j.1 ≤ k.1 ∧
          (nodeData x).parentDart =
            ((vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.fst,
              vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.snd), false))
    let seenAncFn (k : Fin Lf) (i : Fin (S.td.level x).1) : Bool :=
      (List.finRange Lf).any fun j ↦
        decide (j.1 ≤ k.1 ∧
          vertNodeId (vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.fst) =
            (nodeData x).ancInfo.anc i.castSucc)
    have hseenPar_iff : ∀ k : Fin Lf, seenParFn k = true ↔
        ∃ j : Fin Lf, j.1 ≤ k.1 ∧
          (nodeData x).parentDart =
            ((vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.fst,
              vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.snd), false) := fun k ↦ by
      simp [seenParFn, List.any_eq_true, List.mem_finRange]
    have hseenAnc_iff : ∀ (k : Fin Lf) (i : Fin (S.td.level x).1), seenAncFn k i = true ↔
        ∃ j : Fin Lf, j.1 ≤ k.1 ∧
          vertNodeId (vid (permOrbitEquiv M.facePerm (faceRoot f) j).1.fst) =
            (nodeData x).ancInfo.anc i.castSucc := fun k i ↦ by
      simp [seenAncFn, List.any_eq_true, List.mem_finRange]
    let gAux : Fin Lf → FaceSlotAux proto (S.td.level x).1 :=
      fun k ↦ ⟨seenParFn k, seenAncFn k, acc ⟨k.1, by omega⟩⟩
    have hLtab_slot : ∀ k : Fin Lf,
        let d := (permOrbitEquiv M.facePerm (faceRoot f) k).1
        let slotOf (z : V ⊕ Face M) : Option (TDNodeRec proto) :=
          @dite _ (z ∈ KSet) (Classical.propDecidable _)
            (fun h ↦ some ⟨S.td.level ⟨z, h⟩, nodeData ⟨z, h⟩⟩) (fun _ ↦ none)
        Ltab[k.1]'(by omega) =
          childSlotTab proto (S.td.level x).1 (faceNodeId (faceIdFn f))
            ((vid d.fst, vid d.snd), false) (slotOf (.inl d.fst)) := by
      intro k d slotOf
      dsimp only [Ltab, Lopt, x, optListOf]
      simp only [List.getElem_map, List.getElem_finRange]
      dsimp only [fSlotK, Fin.cast]
      exact (hslotOf_spec x (.inl d.fst) ((vid d.fst, vid d.snd), false)).symm
    refine ⟨gAux, fun k ↦ ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_, fun hkl ↦ ?_, fun T hT ↦ ?_⟩⟩
    · refine ⟨?_, fun i ↦ ?_, ?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hseenPar_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, h⟩
          have hjk : j = k := Fin.ext (by omega)
          subst hjk; exact h
        · intro h; exact ⟨k, le_rfl, h⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hseenAnc_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, h⟩
          have hjk : j = k := Fin.ext (by omega)
          subst hjk; exact h
        · intro h; exact ⟨k, le_rfl, h⟩
      · have hfin0 : (⟨k.1, by omega⟩ : Fin Ltab.length) = ⟨0, by omega⟩ := Fin.ext hk0
        dsimp only [gAux]; rw [hfin0, hacc0]
        have h2 := hLtab_slot k
        have hget0 : Ltab[0]'(by omega) = Ltab[k.1]'(by omega) := by congr 1; omega
        exact hget0.trans h2
    · refine ⟨?_, fun i ↦ ?_, ?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hseenPar_iff, Bool.or_eq_true, hseenPar_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, h⟩
          dsimp only at hj
          by_cases hjk : j.1 ≤ k.1
          · exact Or.inl ⟨j, hjk, h⟩
          · have hjeq : j = ⟨k.1 + 1, hk1⟩ := Fin.ext (by dsimp only; omega)
            subst hjeq; exact Or.inr h
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by dsimp only; omega, h⟩
          · exact ⟨⟨k.1 + 1, hk1⟩, le_rfl, h⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hseenAnc_iff, Bool.or_eq_true, hseenAnc_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, h⟩
          dsimp only at hj
          by_cases hjk : j.1 ≤ k.1
          · exact Or.inl ⟨j, hjk, h⟩
          · have hjeq : j = ⟨k.1 + 1, hk1⟩ := Fin.ext (by dsimp only; omega)
            subst hjeq; exact Or.inr h
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by dsimp only; omega, h⟩
          · exact ⟨⟨k.1 + 1, hk1⟩, le_rfl, h⟩
      · have hst := haccS k.1 (by omega)
        rwa [hLtab_slot ⟨k.1 + 1, hk1⟩] at hst
    · refine ⟨fun hlev_ne ↦ ?_, fun i ↦ ?_, ?_⟩
      · have hx_ne : x ≠ S.root := fun h ↦ hlev_ne (by
          change (S.td.level x).1 = 0; rw [h, S.level_root])
        obtain ⟨par, hpar, _, _⟩ := S.parent_of_ne_root x hx_ne
        have htag := hpd_spec x par hpar
        rcases par with ⟨par, hparK⟩
        cases par with
        | inr g => exact htag.elim
        | inl v =>
          obtain ⟨d, _, hdf, hpd⟩ := htag
          let j := (permOrbitEquiv M.facePerm (faceRoot f)).symm
            ⟨d, (faceOf_eq_iff M).mp ((hfaceRoot f).trans hdf.symm)⟩
          have hdj : (permOrbitEquiv M.facePerm (faceRoot f) j).1 = d :=
            congrArg Subtype.val ((permOrbitEquiv M.facePerm (faceRoot f)).apply_symm_apply _)
          exact (hseenPar_iff k).mpr ⟨j, by omega, by rw [hdj]; exact hpd⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hseenAnc_iff]
        dsimp only [nodeData]
        simp only [FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad,
          planarLocalAncInfo_adjRad, FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc,
          planarLocalAncInfo_anc]
        have hlast : (S.ancAtChild x (Fin.last (S.td.level x).1)).1 = .inr f := by
          rw [SpanningTD.ancAtChild_eq, dite_eq_right (by simp)]
        rw [hlast]
        constructor
        · intro hrad
          cases hax : (S.ancAtChild x i.castSucc).1 with
          | inr g => rw [hax] at hrad; exact (radialGraph_adj_inr_inr M g f hrad).elim
          | inl v =>
            rw [hax] at hrad
            obtain ⟨d, hdf, hdv⟩ := (vertexIncidentFace_iff M).mp hrad
            let j := (permOrbitEquiv M.facePerm (faceRoot f)).symm
              ⟨d, (faceOf_eq_iff M).mp ((hfaceRoot f).trans hdf.symm)⟩
            have hdj : (permOrbitEquiv M.facePerm (faceRoot f) j).1 = d :=
              congrArg Subtype.val ((permOrbitEquiv M.facePerm (faceRoot f)).apply_symm_apply _)
            exact ⟨j, by omega, by rw [hdj, hdv]; rfl⟩
        · rintro ⟨j, _, hj⟩
          let d := (permOrbitEquiv M.facePerm (faceRoot f) j).1
          have hax : (S.ancAtChild x i.castSucc).1 = .inl d.fst := hnode_inj hj.symm
          rw [hax]
          have hinc := vertexIncidentFace_fst M d
          rw [hface_of_k f j] at hinc
          exact (radialGraph_adj_inl_inr M d.fst f).mpr hinc
      · have hfinL : (⟨k.1, by omega⟩ : Fin Ltab.length) =
            ⟨Ltab.length - 1, Nat.sub_lt (by omega) (by omega)⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [gAux]; rw [hfinL]
        by_cases hnil : children x = []
        · have hC_nil : Ltab.filterMap id = [] :=
            List.eq_nil_of_length_eq_zero (by rw [hC_len, hnil]; rfl)
          rw [hacc_nil hC_nil]; exact hleaf x hnil
        · have hch_pos : 0 < (children x).length := List.length_pos_iff.mpr hnil
          rw [hacc_pos (by omega)]
          have hfin_pr : (⟨(Ltab.filterMap id).length - 1, by omega⟩ : Fin (children x).length) =
              ⟨(children x).length - 1, Nat.sub_lt hch_pos (by omega)⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [prC]; rw [hfin_pr]; exact hpar_chk x hch_pos
    · obtain ⟨j, rfl⟩ := hacc_rng ⟨k.1, by omega⟩ T hT
      exact hpref_bd x ⟨j.1, by omega⟩
  exact ⟨⟨S, nodeData, fun _ ↦ rfl,
    fun x ↦ by dsimp only [nodeData, nodeId]; cases S.td.parent x <;> rfl,
    fun _ ↦ rfl, hpd_spec, @hpd_le, hroot_ok, htab_bd,
    fun v hx ↦ (hvert_chain v hx).choose,
    fun v hx k ↦ by
      have h := (hvert_chain v hx).choose_spec k
      refine ⟨h.1, h.2.1, h.2.2.1, fun hkl ↦ ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
      have hl := h.2.2.2.1 hkl
      cases hp : ((hvert_chain v hx).choose k).pref2 <;> simpa [hp] using hl,
    fun f hx ↦ (hface_chain f hx).choose,
    fun f hx k ↦ by
      have h := (hface_chain f hx).choose_spec k
      refine ⟨h.1, h.2.1, fun hkl ↦ ?_, h.2.2.2⟩
      have hl := h.2.2.1 hkl
      refine ⟨hl.1, hl.2.1, ?_⟩
      cases hp : ((hface_chain f hx).choose k).pref <;> simpa [hp] using hl.2.2⟩⟩

end ComponentBuilder

end Papers.arxiv_2607_13677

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

public import Papers.arxiv_2607_13677.Defs
public import Papers.arxiv_2607_13677.PlanarRingConn
public import Papers.arxiv_2607_13677.PlanarRingMap
public import Papers.arxiv_2607_13677.TwoSwitch

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery

/-!
# Yes- and No-Graphs for the Planar Connectivity Lower Bound

Constructs the planar `5`-vertex-connected graph family `yesGraph hL` (of size `8 * L + 2`,
`8 ≤ L`) and its planar 2-switch `noGraph hL` (of size `16 * L + 4`) used in the proof of
Theorem 1 (`thm: k-conn-lower-planar`, `main.tex:228-238`).

## Main definitions and results

- `yesGraph hL`: `ring5Graph (by omega : 3 ≤ L)` together with two adjacent outer-face vertices
  `.inr false` (joined to `.l0 0, ..., .l0 3`) and `.inr true` (joined to `.l0 4, ..., .l0 7`).
- `yesGraph_isVertexConnected_five`: `yesGraph hL` is `5`-vertex-connected.
- `exists_planarMap_yesGraph`, `yesGraph_isWagnerPlanar`: `yesGraph hL` admits a genus-`0` planar
  map in which `{.inr false, .inr true}` lies on two distinct faces, hence is Wagner planar.
- `noGraph hL`, `noGraph_isWagnerPlanar`, `noGraph_not_isEdgeConnected_three`,
  `noGraph_not_isVertexConnected_three`: the 2-switch of two copies of `yesGraph hL` is Wagner
  planar yet neither `3`-edge-connected nor `3`-vertex-connected.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Face-Arc Surgery Helpers on `PlanarMap` -/

section FaceArcSurgery

/-- A `Nodup` list of darts consecutive under `M.facePerm` (a simple directed arc along one face).
-/
private structure FaceArc {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) where
  darts : List G.Dart
  nodup : darts.Nodup
  step : ∀ (i : ℕ) (hi : i + 1 < darts.length),
    M.facePerm (darts[i]'(by omega)) = darts[i + 1]'hi

private lemma FaceArc.sameFace {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (A : FaceArc M) {p q : ℕ} (hp : p < A.darts.length) (hq : q < A.darts.length) :
    M.SameFace (A.darts[p]'hp) (A.darts[q]'hq) := by
  have hpow : ∀ (a k : ℕ) (h : a + k < A.darts.length),
      (M.facePerm ^ k) (A.darts[a]'(by omega)) = A.darts[a + k]'h := by
    intro a k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), A.step (a + k) h]
      have hidx : a + k + 1 = a + (k + 1) := by omega
      simp only [hidx]
  by_cases hpq : p ≤ q
  · refine ⟨((q - p : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast]
    have h1 := hpow p (q - p) (by omega)
    have h2 : A.darts[p + (q - p)]'(by omega) = A.darts[q]'hq := by congr 1; omega
    exact h1.trans h2
  · refine Equiv.Perm.SameCycle.symm ⟨((p - q : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast]
    have h1 := hpow q (p - q) (by omega)
    have h2 : A.darts[q + (p - q)]'(by omega) = A.darts[p]'hp := by congr 1; omega
    exact h1.trans h2

private lemma addChord_facePerm_inl_of_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) {d₁ d₂ d : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst)
    (h1 : M.facePerm d ≠ d₁) (h2 : M.facePerm d ≠ d₂) :
    (M.addChord hface hne hnadj).facePerm (dartEquivAddEdge G hne hnadj (Sum.inl d)) =
      dartEquivAddEdge G hne hnadj (Sum.inl (M.facePerm d)) := by
  let _ := Classical.decEq G.Dart
  have hfeq : (M.addChord hface hne hnadj).facePerm =
      (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) := by
    have hrot : (M.addChord hface hne hnadj).rot =
        (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂) := rfl
    rw [PlanarMap.facePerm_def, hrot]
    rw [← addEdgeSumSymm_permCongr (G := G) hne hnadj, ← Equiv.permCongr_mul]
  rw [hfeq, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    addChordSumFace_inl_of_ne M h1 h2]

/-- Inserting a leaf at `A.darts[p].fst` splices `[inr false, inr true]` right before `A.darts[p]`
inside the face arc `A`. -/
private noncomputable def FaceArc.addLeaf {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (A : FaceArc M) (p : ℕ) (hp : p < A.darts.length) :
    FaceArc (M.addLeaf (A.darts[p]'hp)) :=
  let d₁ := A.darts[p]'hp
  let e := dartEquivAddLeaf G d₁.fst
  let pre := (A.darts.take p).map fun d ↦ e (Sum.inl d)
  let suf := (A.darts.drop p).map fun d ↦ e (Sum.inl d)
  let mid : List (addLeafGraph G d₁.fst).Dart := [e (Sum.inr false), e (Sum.inr true)]
  have hpre_len : pre.length = p := by
    simp [pre, Nat.min_eq_left (by omega : p ≤ A.darts.length)]
  have hmid_len : mid.length = 2 := rfl
  have hsuf_len : suf.length = A.darts.length - p := by simp [suf]
  have hinj_inl : Function.Injective (fun d : G.Dart ↦ e (Sum.inl d)) :=
    e.injective.comp Sum.inl_injective
  { darts := pre ++ mid ++ suf
    nodup := by
      have htake_nd : (A.darts.take p).Nodup := A.nodup.take
      have hdrop_nd : (A.darts.drop p).Nodup := A.nodup.drop
      rw [List.append_assoc, List.nodup_append]
      refine ⟨htake_nd.map hinj_inl, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, hdrop_nd.map hinj_inl, ?_⟩
        · simp [mid]
        · intro x hx y hy hxy
          rw [List.mem_map] at hy
          rcases hy with ⟨d, _, rfl⟩
          simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Sum.inr_ne_inl (e.injective hxy)
      · intro x hx y hy hxy
        rw [List.mem_map] at hx
        rcases hx with ⟨d, hd, rfl⟩
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact Sum.inl_ne_inr (e.injective hxy)
        · rw [List.mem_map] at hy
          rcases hy with ⟨d', hd', hdd'⟩
          have hd_eq : d = d' := hinj_inl (hxy.trans hdd'.symm)
          subst hd_eq
          have hnd := A.nodup
          rw [← List.take_append_drop p A.darts, List.nodup_append] at hnd
          exact hnd.2.2 d hd d hd' rfl
    step := by
      intro i hi
      have hlen : (pre ++ mid ++ suf).length = A.darts.length + 2 := by
        simp [List.length_append, hpre_len, hmid_len, hsuf_len]; omega
      have hget : ∀ (j : ℕ) (hj : j < (pre ++ mid ++ suf).length),
          (pre ++ mid ++ suf)[j]'hj =
            if h1 : j < p then e (Sum.inl (A.darts[j]'(by omega)))
            else if h2 : j = p then e (Sum.inr false)
            else if h3 : j = p + 1 then e (Sum.inr true)
            else e (Sum.inl (A.darts[j - 2]'(by omega))) := by
        intro j hj
        split_ifs with h1 h2 h3
        · rw [List.getElem_append_left (by simp [hpre_len]; omega),
            List.getElem_append_left (by omega)]
          simp [pre]
        · rw [List.getElem_append_left (by simp [hpre_len, hmid_len]; omega),
            List.getElem_append_right (by omega)]
          simp [mid, hpre_len, h2]
        · rw [List.getElem_append_left (by simp [hpre_len, hmid_len]; omega),
            List.getElem_append_right (by omega)]
          simp [mid, hpre_len, h3]
        · rw [List.getElem_append_right (by simp [hpre_len, hmid_len]; omega)]
          simp [suf, hpre_len, hmid_len]
          congr 2; omega
      rw [hget i (by omega), hget (i + 1) hi]
      split_ifs with ha1 hb1 hb2 hb3 ha2 hb4 hb5 hb6 ha3 hb7 hb8 hb9 <;> try omega
      · have hne : M.facePerm (A.darts[i]'(by omega)) ≠ d₁ := by
          rw [A.step i (by omega)]
          intro heq
          have hidx := (List.Nodup.getElem_inj_iff A.nodup).mp heq
          omega
        rw [M.addLeaf_facePerm_inl_of_ne hne, A.step i (by omega)]
      · have hprev : M.facePerm (A.darts[i]'(by omega)) = d₁ := by
          rw [A.step i (by omega)]; congr 1
        exact M.addLeaf_facePerm_prev_eq_false hprev
      · exact M.addLeaf_facePerm_false d₁
      · have hidx : i + 1 - 2 = p := by omega
        simp only [hidx]
        exact M.addLeaf_facePerm_true d₁
      · have hne : M.facePerm (A.darts[i - 2]'(by omega)) ≠ d₁ := by
          rw [A.step (i - 2) (by omega)]
          intro heq
          have hidx := (List.Nodup.getElem_inj_iff A.nodup).mp heq
          omega
        rw [M.addLeaf_facePerm_inl_of_ne hne, A.step (i - 2) (by omega)]
        congr 3; omega }

/-- Adding a chord from `A.darts[p].fst` to `A.darts[q].fst` (`p < q`) replaces the middle
subsegment `A.darts[p..q-1]` by the single new chord dart `inr false`. -/
private noncomputable def FaceArc.addChord {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (A : FaceArc M) {p q : ℕ} (hpq : p < q) (hq : q < A.darts.length)
    (hne : (A.darts[p]'(by omega)).fst ≠ (A.darts[q]'hq).fst)
    (hnadj : ¬ G.Adj (A.darts[p]'(by omega)).fst (A.darts[q]'hq).fst) :
    FaceArc (M.addChord (A.sameFace (by omega) hq) hne hnadj) :=
  let d₁ := A.darts[p]'(by omega)
  let d₂ := A.darts[q]'hq
  let hface : M.SameFace d₁ d₂ := A.sameFace (by omega) hq
  let e := dartEquivAddEdge G hne hnadj
  let pre := (A.darts.take p).map fun d ↦ e (Sum.inl d)
  let suf := (A.darts.drop q).map fun d ↦ e (Sum.inl d)
  have hpre_len : pre.length = p := by
    simp [pre, Nat.min_eq_left (by omega : p ≤ A.darts.length)]
  have hsuf_len : suf.length = A.darts.length - q := by simp [suf]
  have hinj_inl : Function.Injective (fun d : G.Dart ↦ e (Sum.inl d)) :=
    e.injective.comp Sum.inl_injective
  { darts := pre ++ [e (Sum.inr false)] ++ suf
    nodup := by
      have htake_nd : (A.darts.take p).Nodup := A.nodup.take
      have hdrop_nd : (A.darts.drop q).Nodup := A.nodup.drop
      rw [List.append_assoc, List.nodup_append]
      refine ⟨htake_nd.map hinj_inl, ?_, ?_⟩
      · change (e (Sum.inr false) :: suf).Nodup
        rw [List.nodup_cons]
        refine ⟨?_, hdrop_nd.map hinj_inl⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨d, _, hd⟩
        exact Sum.inl_ne_inr (e.injective hd)
      · intro x hx y hy hxy
        rw [List.mem_map] at hx
        rcases hx with ⟨d, hd, rfl⟩
        change y ∈ e (Sum.inr false) :: suf at hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Sum.inl_ne_inr (e.injective hxy)
        · rw [List.mem_map] at hy
          rcases hy with ⟨d', hd', hdd'⟩
          have hd_eq : d = d' := hinj_inl (hxy.trans hdd'.symm)
          subst hd_eq
          obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hd
          obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd'
          simp only [List.getElem_take] at hid
          simp only [List.getElem_drop] at hjd
          have hij : i = q + j := (List.Nodup.getElem_inj_iff A.nodup).mp (hid.trans hjd.symm)
          simp only [List.length_take] at hi
          omega
    step := by
      intro i hi
      have hlen : (pre ++ [e (Sum.inr false)] ++ suf).length = p + 1 + (A.darts.length - q) := by
        simp [List.length_append, hpre_len, hsuf_len]; omega
      have hget : ∀ (j : ℕ) (hj : j < (pre ++ [e (Sum.inr false)] ++ suf).length),
          (pre ++ [e (Sum.inr false)] ++ suf)[j]'hj =
            if h1 : j < p then e (Sum.inl (A.darts[j]'(by omega)))
            else if h2 : j = p then e (Sum.inr false)
            else e (Sum.inl (A.darts[q + (j - (p + 1))]'(by omega))) := by
        intro j hj
        split_ifs with h1 h2
        · rw [List.getElem_append_left (by simp [hpre_len]; omega),
            List.getElem_append_left (by omega)]
          simp [pre]
        · rw [List.getElem_append_left (by simp [hpre_len]; omega),
            List.getElem_append_right (by omega)]
          simp [hpre_len, h2]
        · rw [List.getElem_append_right (by simp [hpre_len]; omega)]
          simp [suf, hpre_len]
      rw [hget i (by omega), hget (i + 1) hi]
      split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 <;> try omega
      · have hne1 : M.facePerm (A.darts[i]'(by omega)) ≠ d₁ := by
          rw [A.step i (by omega)]
          intro heq; have := (List.Nodup.getElem_inj_iff A.nodup).mp heq; omega
        have hne2 : M.facePerm (A.darts[i]'(by omega)) ≠ d₂ := by
          rw [A.step i (by omega)]
          intro heq; have := (List.Nodup.getElem_inj_iff A.nodup).mp heq; omega
        rw [addChord_facePerm_inl_of_ne M hface hne hnadj hne1 hne2, A.step i (by omega)]
      · have hprev : M.facePerm (A.darts[i]'(by omega)) = d₁ := by
          rw [A.step i (by omega)]; congr 1
        exact M.addChord_facePerm_prev_eq_false hface hne hnadj hprev
      · have hidx : q + (i + 1 - (p + 1)) = q := by omega
        simp only [hidx]
        exact M.addChord_facePerm_false hface hne hnadj
      · have hne1 : M.facePerm (A.darts[q + (i - (p + 1))]'(by omega)) ≠ d₁ := by
          rw [A.step _ (by omega)]
          intro heq; have := (List.Nodup.getElem_inj_iff A.nodup).mp heq; omega
        have hne2 : M.facePerm (A.darts[q + (i - (p + 1))]'(by omega)) ≠ d₂ := by
          rw [A.step _ (by omega)]
          intro heq; have := (List.Nodup.getElem_inj_iff A.nodup).mp heq; omega
        rw [addChord_facePerm_inl_of_ne M hface hne hnadj hne1 hne2, A.step _ (by omega)]
        congr 3; omega }

/-- Opaque step lemma for `FaceArc.addLeaf`: keeps `M'` and `A'` abstract to avoid defeq blowup. -/
private lemma exists_addLeaf_arc {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (A : FaceArc M) (p : ℕ) (hp : p < A.darts.length)
    (u : V) (hu : (A.darts[p]'hp).fst = u) :
    ∃ (M' : PlanarMap (addLeafGraph G u)) (A' : FaceArc M')
      (_hlen : A'.darts.length = A.darts.length + 2),
      (∀ (j : ℕ) (hj : j < p),
        (A'.darts[j]'(by omega)).fst = some (A.darts[j]'(by omega)).fst) ∧
      (A'.darts[p + 1]'(by omega)).fst = none ∧
      (∀ (k : ℕ) (hk : p + k < A.darts.length),
        (A'.darts[p + 2 + k]'(by omega)).fst = some (A.darts[p + k]'hk).fst) := by
  subst hu
  refine ⟨M.addLeaf (A.darts[p]'hp), A.addLeaf p hp,
    by simp [FaceArc.addLeaf, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega,
    ?_, ?_, ?_⟩
  · intro j hj
    simp only [FaceArc.addLeaf]
    rw [List.getElem_append_left (by
        simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
          List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega),
      List.getElem_append_left (by
        simp only [List.length_map, List.length_take,
          Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    simp [dartEquivAddLeaf_inl]
  · simp only [FaceArc.addLeaf]
    rw [List.getElem_append_left (by
        simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
          List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega),
      List.getElem_append_right (by
        simp only [List.length_map, List.length_take,
          Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    have hidx : p + 1 - ((A.darts.take p).map fun d ↦
        dartEquivAddLeaf G (A.darts[p]'hp).fst (Sum.inl d)).length = 1 := by
      simp only [List.length_map, List.length_take,
        Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega
    have hget : ([dartEquivAddLeaf G (A.darts[p]'hp).fst (Sum.inr false),
        dartEquivAddLeaf G (A.darts[p]'hp).fst (Sum.inr true)][p + 1 - ((A.darts.take p).map
          fun d ↦ dartEquivAddLeaf G (A.darts[p]'hp).fst (Sum.inl d)).length]'(by
            simp only [List.length_map, List.length_take, List.length_cons, List.length_nil,
              Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)) =
        dartEquivAddLeaf G (A.darts[p]'hp).fst (Sum.inr true) := by
      simp only [hidx]; rfl
    rw [hget, dartEquivAddLeaf_true]
  · intro k hk
    simp only [FaceArc.addLeaf]
    rw [List.getElem_append_right (by
      simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
        List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    simp only [List.getElem_map, List.getElem_drop, dartEquivAddLeaf_inl]
    apply congrArg some
    apply congrArg (fun d : G.Dart ↦ d.fst)
    congr 1
    simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
      List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega

/-- Opaque step lemma for `FaceArc.addChord`: keeps `M'` and `A'` abstract and records that the
two newly inserted chord darts lie on distinct faces. -/
private lemma exists_addChord_arc {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (A : FaceArc M) {p q : ℕ} (hpq : p < q) (hq : q < A.darts.length)
    (u w : V) (hu : (A.darts[p]'(by omega)).fst = u) (hw : (A.darts[q]'hq).fst = w)
    (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ∃ (M' : PlanarMap (addEdgeGraph G u w)) (A' : FaceArc M')
      (_hlen : A'.darts.length = p + 1 + (A.darts.length - q)),
      (∀ (j : ℕ) (hj : j < p),
        (A'.darts[j]'(by omega)).fst = (A.darts[j]'(by omega)).fst) ∧
      (A'.darts[p]'(by omega)).fst = u ∧
      (∀ (k : ℕ) (hk : q + k < A.darts.length),
        (A'.darts[p + 1 + k]'(by omega)).fst = (A.darts[q + k]'hk).fst) ∧
      ¬ M'.SameFace ⟨(u, w), addEdgeGraph_adj_of_ne G hne⟩
          ⟨(w, u), (addEdgeGraph_adj_of_ne G hne).symm⟩ := by
  subst hu; subst hw
  refine ⟨M.addChord (A.sameFace (by omega) hq) hne hnadj,
    A.addChord hpq hq hne hnadj,
    by simp [FaceArc.addChord, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega,
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [FaceArc.addChord]
    rw [List.getElem_append_left (by
        simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
          List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega),
      List.getElem_append_left (by
        simp only [List.length_map, List.length_take,
          Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    simp [dartEquivAddEdge_inl]
  · simp only [FaceArc.addChord]
    rw [List.getElem_append_left (by
        simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
          List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega),
      List.getElem_append_right (by
        simp only [List.length_map, List.length_take,
          Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    have hidx : p - ((A.darts.take p).map fun d ↦
        dartEquivAddEdge G hne hnadj (Sum.inl d)).length = 0 := by
      simp only [List.length_map, List.length_take,
        Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega
    have hget : ([dartEquivAddEdge G hne hnadj (Sum.inr false)][p - ((A.darts.take p).map
          fun d ↦ dartEquivAddEdge G hne hnadj (Sum.inl d)).length]'(by
            simp only [List.length_map, List.length_take, List.length_cons, List.length_nil,
              Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)) =
        dartEquivAddEdge G hne hnadj (Sum.inr false) := by
      simp only [hidx]; rfl
    rw [hget, dartEquivAddEdge_false]
  · intro k hk
    simp only [FaceArc.addChord]
    rw [List.getElem_append_right (by
      simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
        List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega)]
    simp only [List.getElem_map, List.getElem_drop, dartEquivAddEdge_inl]
    apply congrArg (fun d : G.Dart ↦ d.fst)
    congr 1
    simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
      List.length_nil, Nat.min_eq_left (by omega : p ≤ A.darts.length)]; omega
  · have hnb := M.addChord_not_sameFace_newDarts (A.sameFace (by omega) hq) hne hnadj
    simpa [dartEquivAddEdge_false, dartEquivAddEdge_true] using hnb

end FaceArcSurgery

/-! ### 2. The Planar `5`-Vertex-Connected Yes-Graph and 2-Switched No-Graph -/

section YesNoGraphs

/-- Adjacency predicate for `yesGraph hL` on `Ring5V L ⊕ Bool`. -/
@[expose]
def yesAdj {L : ℕ} (hL : 8 ≤ L) : Ring5V L ⊕ Bool → Ring5V L ⊕ Bool → Prop
  | .inl x, .inl y => (ring5Graph (by omega : 3 ≤ L)).Adj x y
  | .inl (.l0 i), .inr b => if b then 4 ≤ i.1 ∧ i.1 < 8 else i.1 < 4
  | .inr b, .inl (.l0 i) => if b then 4 ≤ i.1 ∧ i.1 < 8 else i.1 < 4
  | .inr b₁, .inr b₂ => b₁ ≠ b₂
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

/-- The `8L + 2`-vertex planar `5`-vertex-connected "yes" graph on `Ring5V L ⊕ Bool` (`8 ≤ L`):
`ring5Graph (by omega : 3 ≤ L)` plus two adjacent vertices `u := .inr false` (joined to
`.l0 0, .l0 1, .l0 2, .l0 3`) and `v := .inr true` (joined to `.l0 4, .l0 5, .l0 6, .l0 7`). -/
@[expose]
def yesGraph {L : ℕ} (hL : 8 ≤ L) : SimpleGraph (Ring5V L ⊕ Bool) where
  Adj := yesAdj hL
  symm := ⟨fun x y h ↦ by
    rcases x with x | b <;> rcases y with y | b'
    · exact h.symm
    · cases x <;> exact h
    · cases y <;> exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | b
    · exact (ring5Graph (by omega : 3 ≤ L)).loopless.irrefl x h
    · exact h rfl⟩

/-- Decidable adjacency for `yesGraph hL`. -/
instance instDecidableRelYesGraph {L : ℕ} (hL : 8 ≤ L) : DecidableRel (yesGraph hL).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable ((ring5Graph (by omega : 3 ≤ L)).Adj x y))
  | .inl (.l0 i), .inr b => inferInstanceAs (Decidable (if b then 4 ≤ i.1 ∧ i.1 < 8 else i.1 < 4))
  | .inr b, .inl (.l0 i) => inferInstanceAs (Decidable (if b then 4 ≤ i.1 ∧ i.1 < 8 else i.1 < 4))
  | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (b₁ ≠ b₂))
  | .inl (.l1 _), .inr _ => isFalse id
  | .inl (.l2 _), .inr _ => isFalse id
  | .inl (.l3 _), .inr _ => isFalse id
  | .inl (.l4 _), .inr _ => isFalse id
  | .inr _, .inl (.l1 _) => isFalse id
  | .inr _, .inl (.l2 _) => isFalse id
  | .inr _, .inl (.l3 _) => isFalse id
  | .inr _, .inl (.l4 _) => isFalse id

/-- Vertex count of `yesGraph hL`: `8 * L + 2`. -/
theorem card_yesGraph_verts (L : ℕ) : Fintype.card (Ring5V L ⊕ Bool) = 8 * L + 2 := by
  rw [Fintype.card_sum, card_ring5V, Fintype.card_bool]

/-- The distinguished edge dart `(.inr false → .inr true)` in `yesGraph hL`. -/
@[expose]
def yesUVDart {L : ℕ} (hL : 8 ≤ L) : (yesGraph hL).Dart :=
  ⟨(.inr false, .inr true), Bool.false_ne_true⟩

/-- `yesGraph hL` is `5`-vertex-connected for every `L ≥ 8`. -/
theorem yesGraph_isVertexConnected_five {L : ℕ} (hL : 8 ≤ L) :
    (yesGraph hL).IsVertexConnected 5 := by
  have hring : (ring5Graph (by omega : 3 ≤ L)).IsVertexConnected 5 :=
    isVertexConnected_five_ring5Graph hL
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, card_yesGraph_verts]; norm_cast; omega
  · intro S hS
    let Sh : Set (Ring5V L) := {x | .inl x ∈ S}
    have hSh_lt : Sh.encard < 5 := by
      calc Sh.encard = (Sum.inl '' Sh).encard := (Sum.inl_injective.encard_image Sh).symm
        _ ≤ S.encard := Set.encard_le_encard (fun _ ⟨_, hx, h⟩ ↦ h ▸ hx)
        _ < 5 := hS
    have hring_conn : ((ring5Graph (by omega : 3 ≤ L)).induce Shᶜ).Preconnected :=
      (SimpleGraph.isVertexConnected_iff.mp hring).2 hSh_lt
    have hinl_reach : ∀ (x y : Ring5V L) (hx : Sum.inl x ∈ Sᶜ) (hy : Sum.inl y ∈ Sᶜ),
        ((yesGraph hL).induce Sᶜ).Reachable ⟨.inl x, hx⟩ ⟨.inl y, hy⟩ := by
      intro x y hx hy
      obtain ⟨p⟩ := hring_conn ⟨x, hx⟩ ⟨y, hy⟩
      let hom : ((ring5Graph (by omega : 3 ≤ L)).induce Shᶜ) →g ((yesGraph hL).induce Sᶜ) :=
        { toFun := fun z ↦ ⟨.inl z.1, z.2⟩
          map_rel' := fun h ↦ h }
      exact ⟨p.map hom⟩
    have hto_ring : ∀ a : (Sᶜ : Set (Ring5V L ⊕ Bool)),
        ∃ (x : Ring5V L) (hx : Sum.inl x ∈ Sᶜ),
          ((yesGraph hL).induce Sᶜ).Reachable a ⟨.inl x, hx⟩ := by
      rintro ⟨a, ha⟩
      rcases a with x | b
      · exact ⟨x, ha, .rfl⟩
      · cases b with
        | false =>
          by_cases hex : ∃ i : Fin 4, Sum.inl (.l0 ⟨i.1, by omega⟩) ∉ S
          · obtain ⟨i, hi⟩ := hex
            refine ⟨.l0 ⟨i.1, by omega⟩, hi, Adj.reachable ?_⟩
            exact i.2
          · push Not at hex
            have hS_sub : (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool) : Set _) ⊆ S := by
              intro z hz
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
              rcases hz with ⟨i, rfl⟩; exact hex i
            have hinj4 : Function.Injective (fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool)) := by
              intro i j hij
              simp only [Sum.inl.injEq, Ring5V.l0.injEq, Fin.ext_iff] at hij
              exact Fin.ext hij
            have hcard4 : (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool)).card = 4 := by
              rw [Finset.card_image_of_injective _ hinj4, Finset.card_fin]
            have hS_eq : S = (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool) : Set _) := by
              have hfin : S.Finite := Set.toFinite S
              have hle : S.encard ≤ 4 := Order.le_of_lt_add_one hS
              have hcard_eq : hfin.toFinset.card = 4 := by
                have h1 : (Finset.univ.image fun i : Fin 4 ↦
                    (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool)) ⊆ hfin.toFinset := by
                  intro z hz; exact hfin.mem_toFinset.mpr (hS_sub hz)
                have h2 := Finset.card_le_card h1
                rw [hcard4] at h2
                have h3 : (hfin.toFinset.card : ℕ∞) ≤ 4 := by
                  rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
                have h4 : hfin.toFinset.card ≤ 4 := by exact_mod_cast h3
                omega
              have hfs : (Finset.univ.image fun i : Fin 4 ↦
                  (Sum.inl (.l0 ⟨i.1, by omega⟩) : Ring5V L ⊕ Bool)) = hfin.toFinset :=
                Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ hfin.mem_toFinset.mpr (hS_sub hz)) (by omega)
              rw [← hfin.coe_toFinset, ← hfs]
            have hv_out : Sum.inr true ∉ S := by rw [hS_eq]; simp
            have hw_out : Sum.inl (.l0 ⟨4, by omega⟩) ∉ S := by
              rw [hS_eq]
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
                not_exists]
              intro i hi
              have h1 := congrArg Fin.val (Ring5V.l0.inj (Sum.inl.inj hi))
              dsimp at h1; omega
            refine ⟨.l0 ⟨4, by omega⟩, hw_out, ?_⟩
            have h1 : ((yesGraph hL).induce Sᶜ).Adj ⟨.inr false, ha⟩ ⟨.inr true, hv_out⟩ :=
              Bool.false_ne_true
            have h2 : ((yesGraph hL).induce Sᶜ).Adj ⟨.inr true, hv_out⟩
                ⟨.inl (.l0 ⟨4, by omega⟩), hw_out⟩ := by
              change 4 ≤ 4 ∧ 4 < 8; omega
            exact h1.reachable.trans h2.reachable
        | true =>
          by_cases hex : ∃ i : Fin 4, Sum.inl (.l0 ⟨4 + i.1, by omega⟩) ∉ S
          · obtain ⟨i, hi⟩ := hex
            refine ⟨.l0 ⟨4 + i.1, by omega⟩, hi, Adj.reachable ?_⟩
            change 4 ≤ 4 + i.1 ∧ 4 + i.1 < 8; omega
          · push Not at hex
            have hS_sub : (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool) : Set _) ⊆ S := by
              intro z hz
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
              rcases hz with ⟨i, rfl⟩; exact hex i
            have hinj4 : Function.Injective (fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool)) := by
              intro i j hij
              have h1 := congrArg Fin.val (Ring5V.l0.inj (Sum.inl.inj hij))
              dsimp at h1; exact Fin.ext (by omega)
            have hcard4 : (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool)).card = 4 := by
              rw [Finset.card_image_of_injective _ hinj4, Finset.card_fin]
            have hS_eq : S = (Finset.univ.image fun i : Fin 4 ↦
                (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool) : Set _) := by
              have hfin : S.Finite := Set.toFinite S
              have hle : S.encard ≤ 4 := Order.le_of_lt_add_one hS
              have hcard_eq : hfin.toFinset.card = 4 := by
                have h1 : (Finset.univ.image fun i : Fin 4 ↦
                    (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool)) ⊆ hfin.toFinset := by
                  intro z hz; exact hfin.mem_toFinset.mpr (hS_sub hz)
                have h2 := Finset.card_le_card h1
                rw [hcard4] at h2
                have h3 : (hfin.toFinset.card : ℕ∞) ≤ 4 := by
                  rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
                have h4 : hfin.toFinset.card ≤ 4 := by exact_mod_cast h3
                omega
              have hfs : (Finset.univ.image fun i : Fin 4 ↦
                  (Sum.inl (.l0 ⟨4 + i.1, by omega⟩) : Ring5V L ⊕ Bool)) = hfin.toFinset :=
                Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ hfin.mem_toFinset.mpr (hS_sub hz)) (by omega)
              rw [← hfin.coe_toFinset, ← hfs]
            have hu_out : Sum.inr false ∉ S := by rw [hS_eq]; simp
            have hw_out : Sum.inl (.l0 ⟨0, by omega⟩) ∉ S := by
              rw [hS_eq]
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
                not_exists]
              intro i hi
              have h1 := congrArg Fin.val (Ring5V.l0.inj (Sum.inl.inj hi))
              dsimp at h1; omega
            refine ⟨.l0 ⟨0, by omega⟩, hw_out, ?_⟩
            have h1 : ((yesGraph hL).induce Sᶜ).Adj ⟨.inr true, ha⟩ ⟨.inr false, hu_out⟩ :=
              Bool.false_ne_true.symm
            have h2 : ((yesGraph hL).induce Sᶜ).Adj ⟨.inr false, hu_out⟩
                ⟨.inl (.l0 ⟨0, by omega⟩), hw_out⟩ := by
              change 0 < 4; omega
            exact h1.reachable.trans h2.reachable
    intro a b
    obtain ⟨xa, hxa, hra⟩ := hto_ring a
    obtain ⟨xb, hxb, hrb⟩ := hto_ring b
    exact hra.trans ((hinl_reach xa xb hxa hxb).trans hrb.symm)

/-- Removing the single edge `yesUVDart hL` from `yesGraph hL` leaves the graph connected. -/
theorem yesGraph_deleteUV_connected {L : ℕ} (hL : 8 ≤ L) :
    ((yesGraph hL).deleteEdges {(yesUVDart hL).edge}).Connected := by
  have hring : (ring5Graph (by omega : 3 ≤ L)).Connected := ring5Graph_connected (by omega)
  let H := (yesGraph hL).deleteEdges {(yesUVDart hL).edge}
  have hinl : ∀ x y : Ring5V L, H.Reachable (.inl x) (.inl y) := fun x y ↦ by
    obtain ⟨p⟩ := hring.preconnected x y
    refine ⟨p.map ⟨Sum.inl, fun h ↦ ?_⟩⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨h, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
  have hu : H.Reachable (.inr false) (.inl (.l0 ⟨0, by omega⟩)) := by
    refine Adj.reachable ?_
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨by change 0 < 4; omega, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inl_ne_inr h2
    · exact Bool.false_ne_true (Sum.inr.inj h1)
  have hv : H.Reachable (.inr true) (.inl (.l0 ⟨4, by omega⟩)) := by
    refine Adj.reachable ?_
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨by change 4 ≤ 4 ∧ 4 < 8; omega, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inl_ne_inr h2
  refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨.inr false⟩
  have hto0 : ∀ z : Ring5V L ⊕ Bool, H.Reachable z (.inl (.l0 ⟨0, by omega⟩)) := by
    rintro (x | (_ | _))
    · exact hinl x _
    · exact hu
    · exact hv.trans (hinl _ _)
  exact (hto0 a).trans (hto0 b).symm

private lemma addLeafGraph_adj_ns {W : Type} (H : SimpleGraph W) (u x : W) :
    (addLeafGraph H u).Adj none (some x) ↔ x = u := Iff.rfl

private lemma addLeafGraph_adj_sn {W : Type} (H : SimpleGraph W) (u x : W) :
    (addLeafGraph H u).Adj (some x) none ↔ x = u := Iff.rfl

private lemma addLeafGraph_adj_ss {W : Type} (H : SimpleGraph W) (u x y : W) :
    (addLeafGraph H u).Adj (some x) (some y) ↔ H.Adj x y := Iff.rfl

/-- `yesGraph hL` admits a genus-`0` planar map in which the two darts of `yesUVDart hL` lie in
distinct faces (`¬ M.SameFace (yesUVDart hL) (yesUVDart hL).symm`). -/
theorem exists_planarMap_yesGraph {L : ℕ} (hL : 8 ≤ L) :
    ∃ M : PlanarMap (yesGraph hL), ¬ M.SameFace (yesUVDart hL) (yesUVDart hL).symm := by
  have hL3 : 3 ≤ L := by omega
  let G0 := ring5Graph hL3
  let M0 : PlanarMap G0 := ring5PlanarMap hL3
  let d0 : Fin 8 → G0.Dart := fun j ↦
    ⟨(.l0 ⟨j.1, by omega⟩, .l0 (finNext (by omega) ⟨j.1, by omega⟩)), Or.inl rfl⟩
  have hd0_step : ∀ (i : ℕ) (hi : i + 1 < 8),
      M0.facePerm (d0 ⟨i, by omega⟩) = d0 ⟨i + 1, hi⟩ := by
    intro i hi
    rw [ring5PlanarMap_facePerm, show d0 ⟨i, by omega⟩ =
      ((ring5FacePerm hL3) ^ i) (ring5OuterDart hL3) by
        rw [ring5FacePerm_pow_outer]
        apply Dart.ext; simp [d0, Nat.mod_eq_of_lt (by omega : i < L)]]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ring5FacePerm_pow_outer]
    apply Dart.ext; simp [d0, Nat.mod_eq_of_lt (by omega : i + 1 < L)]
  have hd0_inj : Function.Injective d0 := fun a b h ↦ by
    have h1 := congrArg (fun x : G0.Dart ↦ x.fst) h
    simp only [d0, Ring5V.l0.injEq, Fin.ext_iff] at h1
    exact Fin.ext h1
  let A0 : FaceArc M0 :=
    { darts := List.ofFn d0
      nodup := List.nodup_ofFn.mpr hd0_inj
      step := fun i hi ↦ by
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        exact hd0_step i hi }
  let l0v : Fin 8 → Ring5V L := fun j ↦ .l0 ⟨j.1, by omega⟩
  have hA0_len : A0.darts.length = 8 := by simp [A0]
  have hA0_fst : ∀ (k : ℕ) (hk : k < 8),
      (A0.darts[k]'(by omega)).fst = l0v ⟨k, hk⟩ := fun k hk ↦ by
    simp only [A0, List.getElem_ofFn, d0, l0v]
  -- Step 1: attach leaf `u = none` at `l0v 0` (`p = 0`), giving length 10 (`u` at 1, `l0v k` at
  -- `k+2`).
  let G1 := addLeafGraph G0 (l0v 0)
  obtain ⟨M1, A1, hA1_len, _, hA1_u, hA1_tail⟩ :=
    exists_addLeaf_arc M0 A0 0 (by omega) (l0v 0) (hA0_fst 0 (by omega))
  -- Step 2: chord `u` (`p = 1`) to `l0v 1` (`q = 3` in `A1`).
  have hnadj2 : ¬ G1.Adj none (some (l0v 1)) := by
    change ¬ l0v 1 = l0v 0
    intro h; have := congrArg Fin.val (Ring5V.l0.inj h); dsimp at this; omega
  let G2 := addEdgeGraph G1 none (some (l0v 1))
  obtain ⟨M2, A2, hA2_len, _, hA2_u, hA2_tail, _⟩ :=
    exists_addChord_arc M1 A1 (p := 1) (q := 3) (by omega) (by omega)
      none (some (l0v 1)) hA1_u (by simpa [hA0_fst 1 (by omega)] using hA1_tail 1 (by omega))
      (by simp) hnadj2
  -- Step 3: chord `u` (`p = 1`) to `l0v 2` (`q = 3` in `A2`).
  have hnadj3 : ¬ G2.Adj none (some (l0v 2)) := by
    rw [addEdgeGraph_adj]; rintro (h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
    · change l0v 2 = l0v 0 at h
      have := congrArg Fin.val (Ring5V.l0.inj h); dsimp at this; omega
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
    · simp at h
  let G3 := addEdgeGraph G2 none (some (l0v 2))
  obtain ⟨M3, A3, hA3_len, _, hA3_u, hA3_tail, _⟩ :=
    exists_addChord_arc M2 A2 (p := 1) (q := 3) (by omega) (by omega)
      none (some (l0v 2)) hA2_u
      (by
        have h1 := hA2_tail 1 (by omega)
        have h2 := hA1_tail 2 (by omega)
        simpa [hA0_fst 2 (by omega)] using h1.trans h2)
      (by simp) hnadj3
  -- Step 4: chord `u` (`p = 1`) to `l0v 3` (`q = 3` in `A3`).
  have hnadj4 : ¬ G3.Adj none (some (l0v 3)) := by
    rw [addEdgeGraph_adj, addEdgeGraph_adj]
    rintro ((h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
    · change l0v 3 = l0v 0 at h
      have := congrArg Fin.val (Ring5V.l0.inj h); dsimp at this; omega
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
    · simp at h
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
    · simp at h
  let G4 := addEdgeGraph G3 none (some (l0v 3))
  obtain ⟨M4, A4, hA4_len, _, hA4_u, hA4_tail, _⟩ :=
    exists_addChord_arc M3 A3 (p := 1) (q := 3) (by omega) (by omega)
      none (some (l0v 3)) hA3_u
      (by
        have h1 := hA3_tail 1 (by omega)
        have h2 := hA2_tail 2 (by omega)
        have h3 := hA1_tail 3 (by omega)
        simpa [hA0_fst 3 (by omega)] using h1.trans (h2.trans h3))
      (by simp) hnadj4
  have hA4_k : ∀ (k : ℕ) (hk : k < 5),
      (A4.darts[2 + k]'(by omega)).fst = some (l0v ⟨k + 3, by omega⟩) := by
    intro k hk
    have h1 := hA4_tail k (by omega)
    have h2 := hA3_tail (k + 1) (by omega)
    have h3 := hA2_tail (k + 2) (by omega)
    have h4 := hA1_tail (k + 3) (by omega)
    have h5 := hA0_fst (k + 3) (by omega)
    have h1' : (A4.darts[2 + k]'(by omega)).fst = (A3.darts[3 + k]'(by omega)).fst := h1
    have h2' : (A3.darts[3 + k]'(by omega)).fst = (A2.darts[4 + k]'(by omega)).fst := by
      have ha : 1 + 1 + (k + 1) = 3 + k := by omega
      have hb : 3 + (k + 1) = 4 + k := by omega
      simpa only [ha, hb] using h2
    have h3' : (A2.darts[4 + k]'(by omega)).fst = (A1.darts[5 + k]'(by omega)).fst := by
      have ha : 1 + 1 + (k + 2) = 4 + k := by omega
      have hb : 3 + (k + 2) = 5 + k := by omega
      simpa only [ha, hb] using h3
    have h4' : (A1.darts[5 + k]'(by omega)).fst = some (A0.darts[k + 3]'(by omega)).fst := by
      have ha : 0 + 2 + (k + 3) = 5 + k := by omega
      have hb : 0 + (k + 3) = k + 3 := by omega
      simpa only [ha, hb] using h4
    exact h1'.trans (h2'.trans (h3'.trans (h4'.trans (congrArg some h5))))
  -- Step 5: attach leaf `v = none` at `some (l0v 4)` (`p = 3` in `A4`).
  let G5 := addLeafGraph G4 (some (l0v 4))
  obtain ⟨M5, A5, hA5_len, hA5_pre, hA5_v, hA5_tail⟩ :=
    exists_addLeaf_arc M4 A4 3 (by omega) (some (l0v 4)) (hA4_k 1 (by omega))
  have hA5_u : (A5.darts[1]'(by omega)).fst = some none := by
    rw [hA5_pre 1 (by omega), hA4_u]
  -- Step 6: chord `v` (`p = 4`) to `some (some (l0v 5))` (`q = 6` in `A5`).
  have hnadj6 : ¬ G5.Adj none (some (some (l0v 5))) := by
    change ¬ some (l0v 5) = some (l0v 4)
    intro h; have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
  let G6 := addEdgeGraph G5 none (some (some (l0v 5)))
  obtain ⟨M6, A6, hA6_len, hA6_pre, hA6_v, hA6_tail, _⟩ :=
    exists_addChord_arc M5 A5 (p := 4) (q := 6) (by omega) (by omega)
      none (some (some (l0v 5))) hA5_v
      (by simpa [hA4_k 2 (by omega)] using hA5_tail 1 (by omega))
      (by simp) hnadj6
  -- Step 7: chord `v` (`p = 4`) to `some (some (l0v 6))` (`q = 6` in `A6`).
  have hnadj7 : ¬ G6.Adj none (some (some (l0v 6))) := by
    rw [addEdgeGraph_adj]; rintro (h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
    · change some (l0v 6) = some (l0v 4) at h
      have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj (Option.some.inj h)))
      dsimp at this; omega
    · simp at h
  let G7 := addEdgeGraph G6 none (some (some (l0v 6)))
  obtain ⟨M7, A7, hA7_len, hA7_pre, hA7_v, hA7_tail, _⟩ :=
    exists_addChord_arc M6 A6 (p := 4) (q := 6) (by omega) (by omega)
      none (some (some (l0v 6))) hA6_v
      (by
        have h1 := hA6_tail 1 (by omega)
        have h2 := hA5_tail 2 (by omega)
        simpa [hA4_k 3 (by omega)] using h1.trans h2)
      (by simp) hnadj7
  -- Step 8: chord `v` (`p = 4`) to `some (some (l0v 7))` (`q = 6` in `A7`).
  have hnadj8 : ¬ G7.Adj none (some (some (l0v 7))) := by
    rw [addEdgeGraph_adj, addEdgeGraph_adj]
    rintro ((h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
    · change some (l0v 7) = some (l0v 4) at h
      have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj h)); dsimp at this; omega
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj (Option.some.inj h)))
      dsimp at this; omega
    · simp at h
    · have := congrArg Fin.val (Ring5V.l0.inj (Option.some.inj (Option.some.inj h)))
      dsimp at this; omega
    · simp at h
  let G8 := addEdgeGraph G7 none (some (some (l0v 7)))
  obtain ⟨M8, A8, hA8_len, hA8_pre, hA8_v, _, _⟩ :=
    exists_addChord_arc M7 A7 (p := 4) (q := 6) (by omega) (by omega)
      none (some (some (l0v 7))) hA7_v
      (by
        have h1 := hA7_tail 1 (by omega)
        have h2 := hA6_tail 2 (by omega)
        have h3 := hA5_tail 3 (by omega)
        simpa [hA4_k 4 (by omega)] using h1.trans (h2.trans h3))
      (by simp) hnadj8
  have hA8_u : (A8.darts[1]'(by omega)).fst = some none := by
    rw [hA8_pre 1 (by omega), hA7_pre 1 (by omega), hA6_pre 1 (by omega), hA5_u]
  -- Step 9: chord `u` (`some none`, `p = 1`) to `v` (`none`, `q = 4`) in `A8`.
  have hne9 : (some none : Option (Option (Ring5V L))) ≠ none := by simp
  have hnadj9 : ¬ G8.Adj (some none) none := by
    dsimp only [G8, G7, G6, G5]
    rw [addEdgeGraph_adj, addEdgeGraph_adj, addEdgeGraph_adj]
    rintro (((h | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) |
      ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · change (none : Option (Ring5V L)) = some (l0v 4) at h; simp at h
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
  let G9 := addEdgeGraph G8 (some none) none
  obtain ⟨M9, _, _, _, _, _, hnb9⟩ :=
    exists_addChord_arc M8 A8 (p := 1) (q := 4) (by omega) (by omega)
      (some none) none hA8_u hA8_v hne9 hnadj9
  -- Step 10: transport `M9` along the vertex equivalence to `yesGraph hL`.
  let toYes : Option (Option (Ring5V L)) ≃ Ring5V L ⊕ Bool :=
    { toFun := fun
        | some (some x) => .inl x
        | some none => .inr false
        | none => .inr true
      invFun := fun
        | .inl x => some (some x)
        | .inr false => some none
        | .inr true => none
      left_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl
      right_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl }
  have hiso_adj : ∀ a b : Option (Option (Ring5V L)),
      (yesGraph hL).Adj (toYes a) (toYes b) ↔ G9.Adj a b := by
    intro a b
    dsimp only [G9, G8, G7, G6, G5, G4, G3, G2, G1, l0v]
    rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
    · simp
    · simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ns, addEdgeGraph_adj]
    · cases y with
      | l0 i =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ns, addEdgeGraph_adj, Fin.ext_iff]; omega
      | l1 _ | l2 _ | l3 _ | l4 _ =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ns, addEdgeGraph_adj]
    · simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_sn, addEdgeGraph_adj]
    · simp
    · cases y with
      | l0 i =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ss, addLeafGraph_adj_ns,
          addEdgeGraph_adj, Fin.ext_iff]; omega
      | l1 _ | l2 _ | l3 _ | l4 _ =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ss, addLeafGraph_adj_ns, addEdgeGraph_adj]
    · cases x with
      | l0 i =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_sn, addEdgeGraph_adj, Fin.ext_iff]; omega
      | l1 _ | l2 _ | l3 _ | l4 _ =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_sn, addEdgeGraph_adj]
    · cases x with
      | l0 i =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ss, addLeafGraph_adj_sn,
          addEdgeGraph_adj, Fin.ext_iff]; omega
      | l1 _ | l2 _ | l3 _ | l4 _ =>
        simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ss, addLeafGraph_adj_sn, addEdgeGraph_adj]
    · simp [toYes, yesGraph, yesAdj, addLeafGraph_adj_ss, addEdgeGraph_adj, G0]
  let eIso : G9 ≃g yesGraph hL :=
    { toEquiv := toYes
      map_rel_iff' := hiso_adj _ _ }
  refine ⟨M9.ofIso eIso, ?_⟩
  have hmap_f : PlanarMap.dartEquivOfIso eIso ⟨(some none, none), addEdgeGraph_adj_of_ne G8 hne9⟩ =
      yesUVDart hL := by
    apply Dart.ext
    exact Prod.ext (PlanarMap.dartEquivOfIso_fst eIso _) (PlanarMap.dartEquivOfIso_snd eIso _)
  intro hsc
  rw [← hmap_f, PlanarMap.dartEquivOfIso_symm, M9.ofIso_sameFace_iff] at hsc
  exact hnb9 hsc

/-- `yesGraph hL` is Wagner planar for every `L ≥ 8`. -/
theorem yesGraph_isWagnerPlanar {L : ℕ} (hL : 8 ≤ L) : (yesGraph hL).IsWagnerPlanar := by
  obtain ⟨M, _⟩ := exists_planarMap_yesGraph hL
  exact planarMap_isWagnerPlanar M
    ((yesGraph_isVertexConnected_five hL).connected (by decide)) ⟨yesUVDart hL⟩

/-- The `2 * (8L + 2)`-vertex planar "no" graph obtained by 2-switching two copies of `yesGraph hL`
along their `{u, v}` edges (`main.tex:228-238`). -/
@[expose]
def noGraph {L : ℕ} (hL : 8 ≤ L) :
    SimpleGraph ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)) :=
  twoSwitchGraph (yesGraph hL) (yesGraph hL) (.inr false) (.inr true) (.inr false) (.inr true)

/-- `noGraph hL` is Wagner planar for every `L ≥ 8`. -/
theorem noGraph_isWagnerPlanar {L : ℕ} (hL : 8 ≤ L) : (noGraph hL).IsWagnerPlanar := by
  obtain ⟨M, hnb⟩ := exists_planarMap_yesGraph hL
  obtain ⟨Mno⟩ := exists_planarMap_twoSwitch M M (yesUVDart hL) (yesUVDart hL) hnb
  have hconn : (noGraph hL).Connected :=
    twoSwitchGraph_connected (yesUVDart hL) (yesUVDart hL)
      (yesGraph_deleteUV_connected hL) (yesGraph_deleteUV_connected hL)
  refine planarMap_isWagnerPlanar Mno hconn ⟨⟨(.inl (.inr false), .inr (.inr true)), ?_⟩⟩
  exact Or.inl ⟨rfl, rfl⟩

/-- `noGraph hL` has a 2-edge cut `{(.inl u, .inr v), (.inl v, .inr u)}`, hence is not
`3`-edge-connected. -/
theorem noGraph_not_isEdgeConnected_three {L : ℕ} (hL : 8 ≤ L) :
    ¬ (noGraph hL).IsEdgeConnected 3 := by
  intro h3
  let e1 : Sym2 ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)) :=
    s(.inl (.inr false), .inr (.inr true))
  let e2 : Sym2 ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)) :=
    s(.inl (.inr true), .inr (.inr false))
  let F : Set (Sym2 ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool))) := {e1, e2}
  have hF_lt : F.encard < 3 := by
    have hle : F.encard ≤ 2 := by
      calc F.encard = ({e1} ∪ {e2} : Set _).encard := rfl
        _ ≤ ({e1} : Set _).encard + ({e2} : Set _).encard := Set.encard_union_le _ _
        _ = 2 := by simp; norm_num
    exact lt_of_le_of_lt hle (by decide)
  have hconn := SimpleGraph.isEdgeConnected_iff.mp h3 hF_lt
  obtain ⟨p⟩ := hconn (.inl (.inr false)) (.inr (.inr false))
  have hstay : ∀ {x y : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)},
      ((noGraph hL).deleteEdges F).Walk x y → x.isLeft = true → y.isLeft = true := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      have hb : b.isLeft = true := by
        rw [deleteEdges_adj] at hab
        rcases a with a | a <;> rcases b with b | b
        · rfl
        · exfalso
          rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab.2 (Set.mem_insert _ _)
          · exact hab.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · simp at ha
        · simp at ha
      exact ih hb
  have hbad := hstay p rfl
  simp at hbad

/-- `noGraph hL` is not `3`-vertex-connected (since `3`-vertex-connectivity implies
`3`-edge-connectivity). -/
theorem noGraph_not_isVertexConnected_three {L : ℕ} (hL : 8 ≤ L) :
    ¬ (noGraph hL).IsVertexConnected 3 :=
  fun h3 ↦ noGraph_not_isEdgeConnected_three hL h3.isEdgeConnected

end YesNoGraphs

end Papers.arxiv_2607_13677

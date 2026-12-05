/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.ContractToRoot

/-!
# Walk Lifting, Dropping, and Fillability Under Vertex-Set Contraction

Develops directed-walk lifting, initial-segment lifting, walk dropping, and the transfer from
coverability of incoming edges at a contracted vertex in `contractSet G T v` to `r`-fillability of
`T` in `G`.

## Main declarations

- **In-edges under `contractSet`**: `inEdgesAt_contractSet_image_of_mem`.
- **Walk lifting and dropping under `contractSet`**: `liftWalkNotMemSet`,
  `vertices_liftWalkNotMemSet`, `edgeSet_liftWalkNotMemSet`, `liftInitialToContractSet`,
  `isPath_liftInitialToContractSet`, `edgeSet_liftInitialToContractSet`, `dropContractSetWalk`,
  `vertices_dropContractSetWalk`, `edgeSet_dropContractSetWalk`,
  `dropContractSetWalk_vertices_notMem`.
- **Fillability from contracted coverability**: `isFillable_of_isCoverable_contractSet`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 2,
lines 186–192; Section 3, `\label{cor: superfillable}` lines 587–613):
- Auxiliary contraction of `T` to `v ∈ T` and initial-segment / walk-dropping transfers between
  `G` and `contractSet G T v`: `inEdgesAt_contractSet_image_of_mem`, `liftInitialToContractSet`,
  `dropContractSetWalk`, `isFillable_of_isCoverable_contractSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### Walk Lifting and Dropping Under Vertex-Set Contraction -/

section ContractSetWalks

universe u v

/-- Whenever `v ∈ T`, projecting the incoming edges at the contracted vertex `⟨v, Or.inr rfl⟩` in
`contractSet G T v` under `Subtype.val` yields `inCut G Set.univ T`. -/
theorem inEdgesAt_contractSet_image_of_mem {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {T : Set V} {v : V} (hvT : v ∈ T) :
    Subtype.val '' inEdgesAt (contractSet G T v) Set.univ ⟨v, Or.inr rfl⟩ =
      inCut G Set.univ T := by
  ext e
  simp only [Set.mem_image, mem_inEdgesAt, Set.mem_univ, true_and, contractSet_tgt,
    contractMap_eq_contracted_iff hvT, mem_inCut, Subtype.exists]
  exact ⟨fun ⟨a, ha, ht, hae⟩ ↦ hae ▸ ⟨fun hs ↦ ha ⟨hs, ht⟩, ht⟩,
    fun ⟨hs, ht⟩ ↦ ⟨e, fun ⟨hs', _⟩ ↦ hs hs', ht, rfl⟩⟩

/-- Lift a directed walk in `G` whose vertices all avoid `T` to a directed walk in
`contractSet G T v`. -/
noncomputable def liftWalkNotMemSet {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} :
    ∀ {s t : V} (w : ArrowWalk G.ArrowHom s t) (hw : ∀ x ∈ w.vertices, x ∉ T),
      ArrowWalk (contractSet G T v).ArrowHom
        ⟨s, Or.inl (hw s (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ w))⟩
        ⟨t, Or.inl (hw t (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ w))⟩
  | _, _, .nil _, _ => nil _
  | s, _, @Quiver.Path.cons _ .(_) _ y z q a, hw =>
    let q' : ArrowWalk G.ArrowHom s y := q
    let a' : G.ArrowHom y z := a
    let hq : ∀ x ∈ @ArrowWalk.vertices V G.ArrowHom _ _ q', x ∉ T :=
      fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    let ha_tgt : G.tgt a'.1 ∉ T :=
      a'.2.2.symm ▸ hw _ (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ (q'.cons a'))
    let ha_src : G.src a'.1 ∉ T :=
      a'.2.1.symm ▸ hq _ (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ q')
    (liftWalkNotMemSet q' hq).cons ⟨⟨a'.1, fun ⟨hs, _⟩ ↦ ha_src hs⟩,
      by simp only [contractSet_src, contractMap_notMem v ha_src]; exact Subtype.ext a'.2.1,
      by simp only [contractSet_tgt, contractMap_notMem v ha_tgt]; exact Subtype.ext a'.2.2⟩

/-- Projecting the vertex list of `liftWalkNotMemSet w hw` under `Subtype.val` recovers
`w.vertices`. -/
theorem vertices_liftWalkNotMemSet {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} {s t : V} (w : ArrowWalk G.ArrowHom s t)
    (hw : ∀ x ∈ w.vertices, x ∉ T) :
    (liftWalkNotMemSet (G := G) (T := T) (v := v) w hw).vertices.map Subtype.val =
      w.vertices := by
  induction w with
  | nil =>
    change (liftWalkNotMemSet (nil s) hw).vertices.map Subtype.val = (nil s).vertices
    simp [liftWalkNotMemSet]
  | @cons y z q a ih =>
    change ArrowWalk G.ArrowHom s y at q; change G.ArrowHom y z at a
    have hq : ∀ x ∈ q.vertices, x ∉ T := fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    change (liftWalkNotMemSet (q.cons a) hw).vertices.map Subtype.val = (q.cons a).vertices
    rw [liftWalkNotMemSet]
    simp only [vertices_cons, List.concat_eq_append, List.map_append, ih hq]
    rfl

/-- Projecting the edge set of `liftWalkNotMemSet w hw` under `Subtype.val` recovers `edgeSet w`.
-/
theorem edgeSet_liftWalkNotMemSet {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} {s t : V} (w : ArrowWalk G.ArrowHom s t)
    (hw : ∀ x ∈ w.vertices, x ∉ T) :
    Subtype.val '' edgeSet (liftWalkNotMemSet (G := G) (T := T) (v := v) w hw) =
      edgeSet w := by
  induction w with
  | nil =>
    change Subtype.val '' edgeSet (liftWalkNotMemSet (nil s) hw) = edgeSet (nil s)
    simp [liftWalkNotMemSet]
  | @cons y z q a ih =>
    change ArrowWalk G.ArrowHom s y at q; change G.ArrowHom y z at a
    have hq : ∀ x ∈ q.vertices, x ∉ T := fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    change Subtype.val '' edgeSet (liftWalkNotMemSet (q.cons a) hw) = edgeSet (q.cons a)
    rw [liftWalkNotMemSet]
    simp only [edgeSet_cons, Set.image_insert_eq, ih hq]

/-- Given `r ∉ T`, lift the initial segment of a simple path `p` from `r` up to an edge
`e ∈ inCut G Set.univ T` whose vertices prior to `G.tgt e` avoid `T` to a walk from
`⟨r, Or.inl hrT⟩` to `⟨v, Or.inr rfl⟩` in `contractSet G T v`. -/
noncomputable def liftInitialToContractSet {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {r v u : V} (hrT : r ∉ T)
    (p : ArrowWalk G.ArrowHom r u) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ T)
    (hstay : ∀ x ∈ (initialSegment p e he).vertices, x ≠ G.tgt e → x ∉ T) :
    ArrowWalk (contractSet G T v).ArrowHom ⟨r, Or.inl hrT⟩ ⟨v, Or.inr rfl⟩ :=
  let q := (exists_cons_eq_initialSegment p e he).choose
  let hqeq : initialSegment p e he = q.cons ⟨e, rfl, rfl⟩ :=
    (exists_cons_eq_initialSegment p e he).choose_spec
  let hq_notT : ∀ x ∈ q.vertices, x ∉ T := fun x hx ↦ by
    have hinit_path : (initialSegment p e he).IsPath := isPath_initialSegment hp e he
    rw [hqeq] at hinit_path
    have hx_ne : x ≠ G.tgt e := fun h ↦ hinit_path.target_notMem_vertices_of_cons (h ▸ hx)
    have hx_init : x ∈ (initialSegment p e he).vertices := by
      rw [hqeq]; exact mem_vertices_cons_of_mem hx
    exact hstay x hx_init hx_ne
  let q_lift : ArrowWalk (contractSet G T v).ArrowHom ⟨r, Or.inl hrT⟩
      ⟨G.src e, Or.inl (hq_notT (G.src e) (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ q))⟩ :=
    liftWalkNotMemSet q hq_notT
  q_lift.cons ⟨⟨e, fun ⟨hs, _⟩ ↦ hecut.2.1 hs⟩,
    by simp only [contractSet_src, contractMap_notMem v hecut.2.1],
    by simp only [contractSet_tgt, contractMap_mem v hecut.2.2]⟩

/-- Lifting an initial segment via `liftInitialToContractSet` yields a simple directed path
whenever `r ∉ T` and `v ∈ T`. -/
theorem isPath_liftInitialToContractSet {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {r v u : V} (hrT : r ∉ T) (hvT : v ∈ T)
    (p : ArrowWalk G.ArrowHom r u) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ T)
    (hstay : ∀ x ∈ (initialSegment p e he).vertices, x ≠ G.tgt e → x ∉ T) :
    (liftInitialToContractSet (v := v) hrT p hp e he hecut hstay).IsPath := by
  let q := (exists_cons_eq_initialSegment p e he).choose
  have hqeq : initialSegment p e he = q.cons ⟨e, rfl, rfl⟩ :=
    (exists_cons_eq_initialSegment p e he).choose_spec
  have hq_path : q.IsPath := by
    have hip := isPath_initialSegment hp e he; rw [hqeq] at hip; exact hip.of_cons
  have hq_notT : ∀ x ∈ q.vertices, x ∉ T := fun x hx ↦ by
    have hinit_path : (initialSegment p e he).IsPath := isPath_initialSegment hp e he
    rw [hqeq] at hinit_path
    have hx_ne : x ≠ G.tgt e := fun h ↦ hinit_path.target_notMem_vertices_of_cons (h ▸ hx)
    have hx_init : x ∈ (initialSegment p e he).vertices := by
      rw [hqeq]; exact mem_vertices_cons_of_mem hx
    exact hstay x hx_init hx_ne
  rw [liftInitialToContractSet, isPath_def, vertices_cons]
  refine List.Nodup.concat ?_ ?_
  · intro hv_mem
    have hv_q : v ∈ q.vertices := by
      rw [← vertices_liftWalkNotMemSet (G := G) (T := T) (v := v) q hq_notT]
      exact List.mem_map.mpr ⟨⟨v, Or.inr rfl⟩, hv_mem, rfl⟩
    exact hq_notT v hv_q hvT
  · refine List.Nodup.of_map Subtype.val ?_
    rw [vertices_liftWalkNotMemSet (G := G) (T := T) (v := v)]
    exact (isPath_def q).mp hq_path

/-- Projecting the edge set of `liftInitialToContractSet` under `Subtype.val` recovers the edge
set of `initialSegment p e he`. -/
theorem edgeSet_liftInitialToContractSet {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {r v u : V} (hrT : r ∉ T)
    (p : ArrowWalk G.ArrowHom r u) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ T)
    (hstay : ∀ x ∈ (initialSegment p e he).vertices, x ≠ G.tgt e → x ∉ T) :
    Subtype.val '' edgeSet (liftInitialToContractSet (v := v) hrT p hp e he hecut hstay) =
      edgeSet (initialSegment p e he) := by
  let q := (exists_cons_eq_initialSegment p e he).choose
  have hqeq : initialSegment p e he = q.cons ⟨e, rfl, rfl⟩ :=
    (exists_cons_eq_initialSegment p e he).choose_spec
  rw [liftInitialToContractSet, edgeSet_cons, Set.image_insert_eq, edgeSet_liftWalkNotMemSet]
  have hset := congrArg edgeSet hqeq
  rw [edgeSet_cons] at hset
  exact hset.symm

/-- Given `v ∈ T`, drop a directed walk in `contractSet G T v` avoiding the contracted vertex
`⟨v, Or.inr rfl⟩` back to a directed walk in `G`. -/
def dropContractSetWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} (hvT : v ∈ T) :
    ∀ {x y : ContractVert T v}
      (q : ArrowWalk (contractSet G T v).ArrowHom x y),
      (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q.vertices →
      ArrowWalk G.ArrowHom x.1 y.1
  | x, _, .nil _, _ => nil x.1
  | x, _, @Quiver.Path.cons _ .(_) _ u z q' a, hq =>
    let q₀ : ArrowWalk (contractSet G T v).ArrowHom x u := q'
    let a₀ : (contractSet G T v).ArrowHom u z := a
    have hq' : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉
        @ArrowWalk.vertices _ (contractSet G T v).ArrowHom _ _ q₀ := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    have hu_ne : u ≠ ⟨v, Or.inr rfl⟩ := fun h ↦
      hq' (h ▸ @Quiver.Path.end_mem_vertices _ ⟨(contractSet G T v).ArrowHom⟩ _ _ q₀)
    have hz_ne : z ≠ ⟨v, Or.inr rfl⟩ := fun h ↦
      hq (h ▸ @Quiver.Path.end_mem_vertices _ ⟨(contractSet G T v).ArrowHom⟩ _ _ (q₀.cons a₀))
    have ha_src : G.src a₀.1.1 ∉ T := fun hsT ↦ by
      have hsrc := a₀.2.1; rw [contractSet_src, contractMap_mem v hsT] at hsrc
      exact hu_ne hsrc.symm
    have ha_tgt : G.tgt a₀.1.1 ∉ T := fun htT ↦ by
      have htgt := a₀.2.2; rw [contractSet_tgt, contractMap_mem v htT] at htgt
      exact hz_ne htgt.symm
    have ha_src_eq : G.src a₀.1.1 = u.1 := by
      have hsrc := a₀.2.1; rw [contractSet_src, contractMap_notMem v ha_src] at hsrc
      exact congrArg Subtype.val hsrc
    have ha_tgt_eq : G.tgt a₀.1.1 = z.1 := by
      have htgt := a₀.2.2; rw [contractSet_tgt, contractMap_notMem v ha_tgt] at htgt
      exact congrArg Subtype.val htgt
    (dropContractSetWalk hvT q₀ hq').cons ⟨a₀.1.1, ha_src_eq, ha_tgt_eq⟩

/-- The vertex list of `dropContractSetWalk hvT q hq` equals `q.vertices` mapped under
`Subtype.val`. -/
theorem vertices_dropContractSetWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} (hvT : v ∈ T) {x y : ContractVert T v}
    (q : ArrowWalk (contractSet G T v).ArrowHom x y)
    (hq : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q.vertices) :
    (dropContractSetWalk hvT q hq).vertices = q.vertices.map Subtype.val := by
  induction q with
  | nil =>
    change (dropContractSetWalk hvT (nil x) hq).vertices = (nil x).vertices.map Subtype.val
    simp [dropContractSetWalk]
  | @cons u z q' a ih =>
    change ArrowWalk (contractSet G T v).ArrowHom x u at q'
    change (contractSet G T v).ArrowHom u z at a
    have hq' : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q'.vertices := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    change (dropContractSetWalk hvT (q'.cons a) hq).vertices =
      (q'.cons a).vertices.map Subtype.val
    rw [dropContractSetWalk]
    simp only [vertices_cons, List.concat_eq_append, List.map_append, ih hq']
    rfl

/-- The edge set of `dropContractSetWalk hvT q hq` equals the `Subtype.val`-image of `edgeSet q`.
-/
theorem edgeSet_dropContractSetWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {T : Set V} {v : V} (hvT : v ∈ T) {x y : ContractVert T v}
    (q : ArrowWalk (contractSet G T v).ArrowHom x y)
    (hq : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q.vertices) :
    edgeSet (dropContractSetWalk hvT q hq) = Subtype.val '' edgeSet q := by
  induction q with
  | nil =>
    change edgeSet (dropContractSetWalk hvT (nil x) hq) = Subtype.val '' edgeSet (nil x)
    simp [dropContractSetWalk]
  | @cons u z q' a ih =>
    change ArrowWalk (contractSet G T v).ArrowHom x u at q'
    change (contractSet G T v).ArrowHom u z at a
    have hq' : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q'.vertices := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    change edgeSet (dropContractSetWalk hvT (q'.cons a) hq) = Subtype.val '' edgeSet (q'.cons a)
    rw [dropContractSetWalk]
    simp only [edgeSet_cons, Set.image_insert_eq, ih hq']

/-- Every vertex traversed by `dropContractSetWalk hvT q hq` lies outside `T`. -/
theorem dropContractSetWalk_vertices_notMem {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {v : V} (hvT : v ∈ T) {x y : ContractVert T v}
    (q : ArrowWalk (contractSet G T v).ArrowHom x y)
    (hq : (⟨v, Or.inr rfl⟩ : ContractVert T v) ∉ q.vertices) :
    ∀ w ∈ (dropContractSetWalk hvT q hq).vertices, w ∉ T := by
  intro w hw hwT
  rw [vertices_dropContractSetWalk, List.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact z.2.elim (fun h ↦ h hwT) fun hzv ↦ hq ((Subtype.ext hzv : z = ⟨v, Or.inr rfl⟩) ▸ hz)

/-- If `r ∉ T`, `v ∈ T`, and all incoming edges at the contracted vertex `⟨v, Or.inr rfl⟩` in
`contractSet G T v` are coverable from `⟨r, Or.inl hrT⟩`, then `T` is `r`-fillable in `G`. -/
theorem isFillable_of_isCoverable_contractSet {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {r v : V} (hrT : r ∉ T) (hvT : v ∈ T)
    (hcov : IsCoverable (contractSet G T v) ⟨r, Or.inl hrT⟩ ⟨v, Or.inr rfl⟩
      (inEdgesAt (contractSet G T v) Set.univ ⟨v, Or.inr rfl⟩)) :
    IsFillable G r T := by
  classical
  let G' := contractSet G T v
  let r' : ContractVert T v := ⟨r, Or.inl hrT⟩
  let v' : ContractVert T v := ⟨v, Or.inr rfl⟩
  have hvr' : v' ≠ r' := fun h ↦ hrT (Eq.mp (congrArg (· ∈ T) (congrArg Subtype.val h)) hvT)
  obtain ⟨-, Ps', hP', hP'disj, hP'cov⟩ := isCoverable_iff.mp hcov
  let e' : inCut G Set.univ T → {e : E // ¬ (G.src e ∈ T ∧ G.tgt e ∈ T)} :=
    fun e ↦ ⟨e.1, fun ⟨hs, _⟩ ↦ e.2.2.1 hs⟩
  have he'_in : ∀ e : inCut G Set.univ T, e' e ∈ inEdgesAt G' Set.univ v' := fun e ↦
    ⟨Set.mem_univ _, contractMap_mem v e.2.2.2⟩
  have hex : ∀ e : inCut G Set.univ T, ∃ p' ∈ Ps', e' e ∈ edgeSet p' := fun e ↦
    let ⟨p', hp', hep'⟩ := Set.mem_iUnion₂.mp (hP'cov (he'_in e)); ⟨p', hp', hep'⟩
  have hsplit_aux : ∀ (e : inCut G Set.univ T) {t : ContractVert T v}
      (p' : ArrowWalk G'.ArrowHom r' t), t = v' →
      p'.IsPath → e' e ∈ edgeSet p' →
      ∃ (q' : ArrowWalk G'.ArrowHom r' (G'.src (e' e)))
        (_ : HEq p' (q'.cons ⟨e' e, rfl, contractMap_mem v e.2.2.2⟩)),
        q'.IsPath ∧ v' ∉ q'.vertices := by
    intro e t p' htv hp'_path hep'
    cases p' with
    | nil => exact (hvr' htv.symm).elim
    | @cons u _ q₀ a₀ =>
      subst htv
      change ArrowWalk G'.ArrowHom r' u at q₀
      change G'.ArrowHom u v' at a₀
      have ha_eq : a₀.1 = e' e :=
        tgt_inj_on_isPath hp'_path (by simp) hep' (a₀.2.2.trans (he'_in e).2.symm)
      have hu_eq : u = G'.src (e' e) := a₀.2.1.symm.trans (congrArg G'.src ha_eq)
      subst hu_eq
      have ha₀_eq : a₀ = ⟨e' e, rfl, contractMap_mem v e.2.2.2⟩ := Subtype.ext ha_eq
      subst ha₀_eq
      exact ⟨q₀, HEq.rfl, hp'_path.of_cons, hp'_path.target_notMem_vertices_of_cons⟩
  have hsplit : ∀ e : inCut G Set.univ T,
      ∃ (q' : ArrowWalk G'.ArrowHom r' (G'.src (e' e)))
        (hp : (hex e).choose = q'.cons ⟨e' e, rfl, contractMap_mem v e.2.2.2⟩),
        q'.IsPath ∧ v' ∉ q'.vertices := fun e ↦ by
    obtain ⟨q', hheq, hq, hnot⟩ :=
      hsplit_aux e (hex e).choose rfl (hP' _ (hex e).choose_spec.1) (hex e).choose_spec.2
    exact ⟨q', eq_of_heq hheq, hq, hnot⟩
  let q_G : ∀ e : inCut G Set.univ T, ArrowWalk G.ArrowHom r (G.src e.1) := fun e ↦
    castEnd (congrArg Subtype.val (contractMap_notMem v e.2.2.1))
      (dropContractSetWalk hvT (hsplit e).choose (hsplit e).choose_spec.choose_spec.2)
  have hq_G_verts : ∀ e : inCut G Set.univ T, (q_G e).vertices =
      (hsplit e).choose.vertices.map Subtype.val := fun _ ↦
    (vertices_castEnd _ _).trans (vertices_dropContractSetWalk hvT _ _)
  have hq_G_edge : ∀ e : inCut G Set.univ T, edgeSet (q_G e) =
      Subtype.val '' edgeSet (hsplit e).choose := fun _ ↦
    (edgeSet_castEnd _ _).trans (edgeSet_dropContractSetWalk hvT _ _)
  have hq_G_notT : ∀ e : inCut G Set.univ T, ∀ w ∈ (q_G e).vertices, w ∉ T := fun e w hw ↦ by
    have hmem : w ∈ (dropContractSetWalk hvT (hsplit e).choose
        (hsplit e).choose_spec.choose_spec.2).vertices := by
      rw [vertices_dropContractSetWalk hvT, ← hq_G_verts]; exact hw
    exact dropContractSetWalk_vertices_notMem hvT _ _ w hmem
  have hq_G_path : ∀ e : inCut G Set.univ T, (q_G e).IsPath := fun e ↦ by
    rw [isPath_def, hq_G_verts]
    exact ((isPath_def _).mp (hsplit e).choose_spec.choose_spec.1).map Subtype.val_injective
  let P : ∀ e : inCut G Set.univ T, ArrowWalk G.ArrowHom r (G.tgt e.1) :=
    fun e ↦ (q_G e).cons ⟨e.1, rfl, rfl⟩
  have hP_edge : ∀ e : inCut G Set.univ T,
      edgeSet (P e) = Subtype.val '' edgeSet (hex e).choose := fun e ↦ by
    have hset := congrArg edgeSet (hsplit e).choose_spec.choose
    rw [edgeSet_cons] at hset
    dsimp only [P]
    rw [edgeSet_cons, hq_G_edge, hset, Set.image_insert_eq]
  rw [isFillable_iff]
  refine ⟨hrT, P, fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e ↦ by simp [P]⟩
  · have hP_path : (P e).IsPath := by
      rw [isPath_def, vertices_cons]
      exact List.Nodup.concat (fun hv_mem ↦ hq_G_notT e (G.tgt e.1) hv_mem e.2.2.2)
        ((isPath_def _).mp (hq_G_path e))
    refine (isSetPath_root_iff hrT e.2.2.2 (P e)).mpr ⟨hP_path, fun w hw hwt hwT ↦ ?_⟩
    rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
    exact hw.elim (fun hwq ↦ hq_G_notT e w hwq hwT) hwt
  · dsimp only
    have hp_ne : (hex e₁).choose ≠ (hex e₂).choose := fun heq ↦ by
      have hp' := hP' _ (hex e₁).choose_spec.1
      have h1 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hvr'.symm hp'
        (hex e₁).choose_spec.2).mp (he'_in e₁).2
      have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hvr'.symm hp'
        (heq ▸ (hex e₂).choose_spec.2)).mp (he'_in e₂).2
      exact hne (Subtype.ext (congrArg
        (Subtype.val : {a : E // ¬ (G.src a ∈ T ∧ G.tgt a ∈ T)} → E) (h1.trans h2.symm)))
    rw [hP_edge, hP_edge, Set.disjoint_left]
    rintro a ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    exact Set.disjoint_left.mp (hP'disj (hex e₁).choose_spec.1 (hex e₂).choose_spec.1 hp_ne)
      hx₁ (Subtype.ext hx_eq ▸ hx₂)

end ContractSetWalks

end Papers.arxiv_2602_01184

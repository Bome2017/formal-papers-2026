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

public import Papers.arxiv_2602_01184.Fillable

/-!
# Walk Lifting, Dropping, and Backward Extension Under Contraction to the Root

Develops simple directed-path splitting at the initial edge together with directed-walk lifting,
dropping, terminal-segment path-system transfer, backward path extension from a fillable vertex
set, and preimage fillability across `contractToRoot`.

## Main declarations

- **Walk splitting**: `mem_vertices_cons_of_mem`, `isPath_eq_nil_self`, `isPath_split_first_edge`.
- **Walk lifting and dropping under `contractToRoot`**: `liftWalkNotMem`,
  `vertices_liftWalkNotMem`, `edgeSet_liftWalkNotMem`, `liftTerminalToContractToRoot`,
  `isPath_liftTerminalToContractToRoot`, `edgeSet_liftTerminalToContractToRoot`,
  `dropContractWalk`, `vertices_dropContractWalk`, `edgeSet_dropContractWalk`,
  `dropContractWalk_vertices_notMem`.
- **Path systems and fillability across `contractToRoot`**: `liftTerminalSystemToContractToRoot`,
  `isCoverable_contractToRoot_of_isCoverable`, `backwardExtendContractToRoot`,
  `isFillable_preimage_of_isFillable_contractToRoot`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 2,
lines 186–194; Section 3, `\label{cor: n more max extra}` lines 444–448 and
`\label{lem: char no single}` lines 488–579):
- Auxiliary contraction of `V \ U` to the root `r` and terminal-segment / backward-extension
  transfers: `liftTerminalSystemToContractToRoot`, `isCoverable_contractToRoot_of_isCoverable`,
  `backwardExtendContractToRoot`, `isFillable_preimage_of_isFillable_contractToRoot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### Walk Splitting Helpers -/

section WalkSplit

variable {V E : Type*}

/-- Every vertex of a directed walk `p` remains a vertex of the extended walk `p.cons e`. -/
theorem mem_vertices_cons_of_mem {Q : V → V → Type*} {s t x w : V}
    {p : ArrowWalk Q s t} {e : Q t x} (hw : w ∈ p.vertices) :
    w ∈ (p.cons e).vertices := by
  rw [vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hw

/-- Every simple closed directed path from `s` to `s` is the empty walk `nil s`. -/
theorem isPath_eq_nil_self {G : DirectedMultigraph V E} {s : V}
    {p : ArrowWalk G.ArrowHom s s} (hp : p.IsPath) :
    p = nil s := by
  cases p with
  | nil => rfl
  | @cons u _ q a =>
    exact (hp.target_notMem_vertices_of_cons
      (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ q)).elim

/-- Every simple directed path `p` between distinct vertices `s ≠ t` decomposes into its first
edge out of `s` followed by a simple tail walk avoiding `s`. -/
theorem isPath_split_first_edge {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (hst : s ≠ t) :
    ∃ (e : E) (hs : G.src e = s) (q : ArrowWalk G.ArrowHom (G.tgt e) t),
      p = ((nil s).cons ⟨e, hs, rfl⟩).comp q ∧ q.IsPath ∧ s ∉ q.vertices := by
  revert hp hst
  induction p with
  | nil => intro _ h; exact (h rfl).elim
  | @cons u c p' a ih =>
    intro hp hsc
    by_cases hsu : s = u
    · subst hsu
      obtain ⟨e, hes, het⟩ := a
      subst het
      refine ⟨e, hes, nil (G.tgt e), ?_, isPath_nil _, by simpa using hsc⟩
      rw [isPath_eq_nil_self hp.of_cons]; rfl
    · obtain ⟨e, hs, q, hpeq, hqpath, hsnot⟩ := ih hp.of_cons hsu
      refine ⟨e, hs, q.cons a, by rw [hpeq]; rfl, ?_, ?_⟩
      · rw [isPath_def, vertices_cons]
        refine ((isPath_def q).mp hqpath).concat fun htmem ↦ ?_
        apply hp.target_notMem_vertices_of_cons
        rw [hpeq, vertices_nil_cons_comp]
        exact List.mem_cons_of_mem _ htmem
      · rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact fun h ↦ h.elim hsnot hsc

end WalkSplit

/-! ### Walk Lifting and Dropping Under Contraction to the Root -/

section ContractToRootWalks

universe u v

/-- Lift a directed walk in `G` whose vertices all avoid `U` to a directed walk in
`contractToRoot G U r`. -/
noncomputable def liftWalkNotMem {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} :
    ∀ {s t : V} (w : ArrowWalk G.ArrowHom s t) (hw : ∀ x ∈ w.vertices, x ∉ U),
      ArrowWalk (contractToRoot G U r).ArrowHom
        ⟨s, Or.inl (hw s (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ w))⟩
        ⟨t, Or.inl (hw t (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ w))⟩
  | _, _, .nil _, _ => nil _
  | s, _, @Quiver.Path.cons _ .(_) _ y z q a, hw =>
    let q' : ArrowWalk G.ArrowHom s y := q
    let a' : G.ArrowHom y z := a
    let hq : ∀ x ∈ @ArrowWalk.vertices V G.ArrowHom _ _ q', x ∉ U :=
      fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    let ha_tgt : G.tgt a'.1 ∉ U :=
      a'.2.2.symm ▸ hw _ (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ (q'.cons a'))
    let ha_src : G.src a'.1 ∉ U :=
      a'.2.1.symm ▸ hq _ (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ q')
    (liftWalkNotMem q' hq).cons ⟨⟨a'.1, ha_tgt⟩,
      by simp only [contractToRoot_src, contractMap_notMem r ha_src]; exact Subtype.ext a'.2.1,
      Subtype.ext a'.2.2⟩

/-- Projecting the vertex list of `liftWalkNotMem w hw` under `Subtype.val` recovers
`w.vertices`. -/
theorem vertices_liftWalkNotMem {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} {s t : V} (w : ArrowWalk G.ArrowHom s t)
    (hw : ∀ x ∈ w.vertices, x ∉ U) :
    (liftWalkNotMem (G := G) (U := U) (r := r) w hw).vertices.map Subtype.val = w.vertices := by
  induction w with
  | nil =>
    change (liftWalkNotMem (nil s) hw).vertices.map Subtype.val = (nil s).vertices
    simp [liftWalkNotMem]
  | @cons y z q a ih =>
    change ArrowWalk G.ArrowHom s y at q; change G.ArrowHom y z at a
    have hq : ∀ x ∈ q.vertices, x ∉ U := fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    change (liftWalkNotMem (q.cons a) hw).vertices.map Subtype.val = (q.cons a).vertices
    rw [liftWalkNotMem]
    simp only [vertices_cons, List.concat_eq_append, List.map_append, ih hq]
    rfl

/-- Projecting the edge set of `liftWalkNotMem w hw` under `Subtype.val` recovers `edgeSet w`. -/
theorem edgeSet_liftWalkNotMem {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} {s t : V} (w : ArrowWalk G.ArrowHom s t)
    (hw : ∀ x ∈ w.vertices, x ∉ U) :
    Subtype.val '' edgeSet (liftWalkNotMem (G := G) (U := U) (r := r) w hw) = edgeSet w := by
  induction w with
  | nil =>
    change Subtype.val '' edgeSet (liftWalkNotMem (nil s) hw) = edgeSet (nil s)
    simp [liftWalkNotMem]
  | @cons y z q a ih =>
    change ArrowWalk G.ArrowHom s y at q; change G.ArrowHom y z at a
    have hq : ∀ x ∈ q.vertices, x ∉ U := fun _ hx ↦ hw _ (mem_vertices_cons_of_mem hx)
    change Subtype.val '' edgeSet (liftWalkNotMem (q.cons a) hw) = edgeSet (q.cons a)
    rw [liftWalkNotMem]
    simp only [edgeSet_cons, Set.image_insert_eq, ih hq]

/-- Lift the terminal segment of a simple path `p` from `r` to `v ∈ X` starting at an edge
`e ∈ inCut G Set.univ X` whose post-source vertices stay in `X` to a walk from the contracted
root to `v` in `contractToRoot G Xᶜ r`. -/
noncomputable def liftTerminalToContractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {X : Set V} {r v : V} (hvX : v ∈ X)
    (p : ArrowWalk G.ArrowHom r v) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ X)
    (hstay : ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ X) :
    ArrowWalk (contractToRoot G Xᶜ r).ArrowHom
      ⟨r, Or.inr rfl⟩ ⟨v, Or.inl (not_not.mpr hvX)⟩ :=
  let w := (exists_comp_eq_terminalSegment p e he).choose
  let hweq : terminalSegment p e he = ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp w :=
    (exists_comp_eq_terminalSegment p e he).choose_spec
  let hw_notU : ∀ x ∈ w.vertices, x ∉ Xᶜ := fun x hx hxX ↦ by
    have hterm_path : (terminalSegment p e he).IsPath := isPath_terminalSegment hp e he
    rw [hweq, isPath_def, vertices_nil_cons_comp] at hterm_path
    have hx_ne : x ≠ G.src e := fun h ↦ (List.nodup_cons.mp hterm_path).1 (h ▸ hx)
    have hx_term : x ∈ (terminalSegment p e he).vertices := by
      rw [hweq, vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hx
    exact hxX (hstay x hx_term hx_ne)
  let e' : (contractToRoot G Xᶜ r).ArrowHom
      ⟨r, Or.inr rfl⟩ ⟨G.tgt e, Or.inl (not_not.mpr hecut.2.2)⟩ :=
    ⟨⟨e, not_not.mpr hecut.2.2⟩,
      by simp only [contractToRoot_src, contractMap_mem r (show G.src e ∈ Xᶜ from hecut.2.1)], rfl⟩
  ((nil _).cons e').comp (liftWalkNotMem w hw_notU)

/-- Lifting a terminal segment via `liftTerminalToContractToRoot` yields a simple directed path
whenever `r ∉ X` and `v ∈ X`. -/
theorem isPath_liftTerminalToContractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {X : Set V} {r v : V} (hrX : r ∉ X) (hvX : v ∈ X)
    (p : ArrowWalk G.ArrowHom r v) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ X)
    (hstay : ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ X) :
    (liftTerminalToContractToRoot hvX p hp e he hecut hstay).IsPath := by
  let w := (exists_comp_eq_terminalSegment p e he).choose
  have hweq : terminalSegment p e he = ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp w :=
    (exists_comp_eq_terminalSegment p e he).choose_spec
  have hw_path : w.IsPath := by
    have htp := isPath_terminalSegment hp e he; rw [hweq] at htp; exact htp.of_comp_right
  have hw_notU : ∀ x ∈ w.vertices, x ∉ Xᶜ := fun x hx hxX ↦ by
    have hterm_path : (terminalSegment p e he).IsPath := isPath_terminalSegment hp e he
    rw [hweq, isPath_def, vertices_nil_cons_comp] at hterm_path
    have hx_ne : x ≠ G.src e := fun h ↦ (List.nodup_cons.mp hterm_path).1 (h ▸ hx)
    have hx_term : x ∈ (terminalSegment p e he).vertices := by
      rw [hweq, vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hx
    exact hxX (hstay x hx_term hx_ne)
  rw [liftTerminalToContractToRoot, isPath_def, vertices_nil_cons_comp, List.nodup_cons]
  refine ⟨fun hr_mem ↦ hw_notU r ?_ hrX, List.Nodup.of_map Subtype.val ?_⟩
  · rw [← vertices_liftWalkNotMem (G := G) (U := Xᶜ) (r := r) w hw_notU]
    exact List.mem_map.mpr ⟨⟨r, Or.inr rfl⟩, hr_mem, rfl⟩
  · rw [vertices_liftWalkNotMem (G := G) (U := Xᶜ) (r := r)]
    exact (isPath_def w).mp hw_path

/-- Projecting the edge set of `liftTerminalToContractToRoot` under `Subtype.val` recovers the
edge set of `terminalSegment p e he`. -/
theorem edgeSet_liftTerminalToContractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {X : Set V} {r v : V} (hvX : v ∈ X)
    (p : ArrowWalk G.ArrowHom r v) (hp : p.IsPath)
    (e : E) (he : e ∈ edgeSet p) (hecut : e ∈ inCut G Set.univ X)
    (hstay : ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ X) :
    Subtype.val '' edgeSet (liftTerminalToContractToRoot hvX p hp e he hecut hstay) =
      edgeSet (terminalSegment p e he) := by
  let w := (exists_comp_eq_terminalSegment p e he).choose
  have hweq : terminalSegment p e he = ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp w :=
    (exists_comp_eq_terminalSegment p e he).choose_spec
  rw [liftTerminalToContractToRoot, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.image_union,
    Set.image_insert_eq, Set.image_empty, edgeSet_liftWalkNotMem, Set.insert_union,
    Set.empty_union]
  conv_rhs => rw [hweq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.insert_union, Set.empty_union]

/-- Drop a directed walk in `contractToRoot G U r` avoiding the contracted root `⟨r, Or.inr rfl⟩`
back to a directed walk in `G`. -/
def dropContractWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} :
    ∀ {x y : ContractVert U r}
      (q : ArrowWalk (contractToRoot G U r).ArrowHom x y),
      (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q.vertices →
      ArrowWalk G.ArrowHom x.1 y.1
  | x, _, .nil _, _ => nil x.1
  | x, _, @Quiver.Path.cons _ .(_) _ u z q' a, hq =>
    let q₀ : ArrowWalk (contractToRoot G U r).ArrowHom x u := q'
    let a₀ : (contractToRoot G U r).ArrowHom u z := a
    have hq' : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉
        @ArrowWalk.vertices _ (contractToRoot G U r).ArrowHom _ _ q₀ := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    have hu_ne : u ≠ ⟨r, Or.inr rfl⟩ := fun h ↦
      hq' (h ▸ @Quiver.Path.end_mem_vertices _ ⟨(contractToRoot G U r).ArrowHom⟩ _ _ q₀)
    have ha_src : G.src a₀.1.1 ∉ U := fun hsU ↦ by
      have hsrc := a₀.2.1; rw [contractToRoot_src, contractMap_mem r hsU] at hsrc
      exact hu_ne hsrc.symm
    have ha_src_eq : G.src a₀.1.1 = u.1 := by
      have hsrc := a₀.2.1; rw [contractToRoot_src, contractMap_notMem r ha_src] at hsrc
      exact congrArg Subtype.val hsrc
    (dropContractWalk q₀ hq').cons ⟨a₀.1.1, ha_src_eq, congrArg Subtype.val a₀.2.2⟩

/-- The vertex list of `dropContractWalk q hq` equals `q.vertices` mapped under `Subtype.val`. -/
theorem vertices_dropContractWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} {x y : ContractVert U r}
    (q : ArrowWalk (contractToRoot G U r).ArrowHom x y)
    (hq : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q.vertices) :
    (dropContractWalk q hq).vertices = q.vertices.map Subtype.val := by
  induction q with
  | nil =>
    change (dropContractWalk (nil x) hq).vertices = (nil x).vertices.map Subtype.val
    simp [dropContractWalk]
  | @cons u z q' a ih =>
    change ArrowWalk (contractToRoot G U r).ArrowHom x u at q'
    change (contractToRoot G U r).ArrowHom u z at a
    have hq' : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q'.vertices := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    change (dropContractWalk (q'.cons a) hq).vertices = (q'.cons a).vertices.map Subtype.val
    rw [dropContractWalk]
    simp only [vertices_cons, List.concat_eq_append, List.map_append, ih hq']
    rfl

/-- The edge set of `dropContractWalk q hq` equals the `Subtype.val`-image of `edgeSet q`. -/
theorem edgeSet_dropContractWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} {x y : ContractVert U r}
    (q : ArrowWalk (contractToRoot G U r).ArrowHom x y)
    (hq : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q.vertices) :
    edgeSet (dropContractWalk q hq) = Subtype.val '' edgeSet q := by
  induction q with
  | nil =>
    change edgeSet (dropContractWalk (nil x) hq) = Subtype.val '' edgeSet (nil x)
    simp [dropContractWalk]
  | @cons u z q' a ih =>
    change ArrowWalk (contractToRoot G U r).ArrowHom x u at q'
    change (contractToRoot G U r).ArrowHom u z at a
    have hq' : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q'.vertices := fun h ↦
      hq (mem_vertices_cons_of_mem h)
    change edgeSet (dropContractWalk (q'.cons a) hq) = Subtype.val '' edgeSet (q'.cons a)
    rw [dropContractWalk]
    simp only [edgeSet_cons, Set.image_insert_eq, ih hq']

/-- Every vertex traversed by `dropContractWalk q hq` lies outside `U`. -/
theorem dropContractWalk_vertices_notMem {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r : V} {x y : ContractVert U r}
    (q : ArrowWalk (contractToRoot G U r).ArrowHom x y)
    (hq : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q.vertices) :
    ∀ w ∈ (dropContractWalk q hq).vertices, w ∉ U := by
  intro w hw hwU
  rw [vertices_dropContractWalk, List.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact z.2.elim (fun h ↦ h hwU) fun hzr ↦ hq ((Subtype.ext hzr : z = ⟨r, Or.inr rfl⟩) ▸ hz)

private theorem isPath_dropContractWalk {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {U : Set V} {r : V} {x y : ContractVert U r}
    {q : ArrowWalk (contractToRoot G U r).ArrowHom x y} (hq_path : q.IsPath)
    (hq : (⟨r, Or.inr rfl⟩ : ContractVert U r) ∉ q.vertices) :
    (dropContractWalk q hq).IsPath := by
  rw [isPath_def, vertices_dropContractWalk]
  exact ((isPath_def q).mp hq_path).map Subtype.val_injective

private theorem mem_inCut_of_contractToRoot_src_eq_root {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r : V} (hrU : r ∉ U)
    {e' : {e : E // G.tgt e ∉ Uᶜ}}
    (hsrc : (contractToRoot G Uᶜ r).src e' = ⟨r, Or.inr rfl⟩) :
    e'.1 ∈ inCut G Set.univ U := by
  refine ⟨Set.mem_univ _, fun hs ↦ ?_, not_not.mp e'.2⟩
  rw [contractToRoot_src, contractMap_notMem r (not_not.mpr hs)] at hsrc
  have heq : G.src e'.1 = r := congrArg Subtype.val hsrc
  exact hrU (heq ▸ hs)

/-- Given `r ∉ U`, `v ∈ U`, and a pairwise edge-disjoint family `Ps` of simple paths from `r` to
`v` in `G`, lifting their terminal segments from their last edges in `inCut G Set.univ U` yields a
pairwise edge-disjoint family of simple paths in `contractToRoot G Uᶜ r` preserving covered
incoming edges at `v` and tracking edges leaving the contracted root. -/
theorem liftTerminalSystemToContractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q))) :
    ∃ Ps' : Set (ArrowWalk (contractToRoot G Uᶜ r).ArrowHom
      ⟨r, Or.inr rfl⟩ ⟨v, Or.inl (not_not.mpr hvU)⟩),
      (∀ p' ∈ Ps', p'.IsPath) ∧
      Ps'.Pairwise (fun p₁' p₂' ↦ Disjoint (edgeSet p₁') (edgeSet p₂')) ∧
      (∀ e' : {e : E // G.tgt e ∉ Uᶜ}, G.tgt e'.1 = v →
        (e' ∈ (⋃ p' ∈ Ps', edgeSet p') ↔ e'.1 ∈ (⋃ p ∈ Ps, edgeSet p))) ∧
      Subtype.val '' {e' : {e : E // G.tgt e ∉ Uᶜ} |
        (contractToRoot G Uᶜ r).src e' = ⟨r, Or.inr rfl⟩ ∧ e' ∈ (⋃ p' ∈ Ps', edgeSet p')} =
          inCut G Set.univ U ∩
            ⋃ p ∈ Ps, edgeSet (terminalSegment p (exists_last_inCut_edge p hrU hvU).choose
              (exists_last_inCut_edge p hrU hvU).choose_spec.choose) := by
  classical
  let G' := contractToRoot G Uᶜ r
  let r' : ContractVert Uᶜ r := ⟨r, Or.inr rfl⟩
  let v' : ContractVert Uᶜ r := ⟨v, Or.inl (not_not.mpr hvU)⟩
  have hvr : v ≠ r := fun h ↦ hrU (h ▸ hvU)
  let plift : Ps → ArrowWalk G'.ArrowHom r' v' := fun p ↦
    liftTerminalToContractToRoot hvU p.1 (hP p.1 p.2)
      (exists_last_inCut_edge p.1 hrU hvU).choose
      (exists_last_inCut_edge p.1 hrU hvU).choose_spec.choose
      (exists_last_inCut_edge p.1 hrU hvU).choose_spec.choose_spec.1
      (exists_last_inCut_edge p.1 hrU hvU).choose_spec.choose_spec.2.1
  have hplift_edge : ∀ p : Ps, Subtype.val '' edgeSet (plift p) =
      edgeSet (terminalSegment p.1 (exists_last_inCut_edge p.1 hrU hvU).choose
        (exists_last_inCut_edge p.1 hrU hvU).choose_spec.choose) := fun p ↦
    edgeSet_liftTerminalToContractToRoot hvU p.1 (hP p.1 p.2) _ _ _ _
  refine ⟨Set.range plift, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact isPath_liftTerminalToContractToRoot hrU hvU p.1 (hP p.1 p.2) _ _ _ _
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have ha₁' : a.1 ∈ Subtype.val '' edgeSet (plift p₁) := ⟨a, ha₁, rfl⟩
    have ha₂' : a.1 ∈ Subtype.val '' edgeSet (plift p₂) := ⟨a, ha₂, rfl⟩
    rw [hplift_edge] at ha₁' ha₂'
    exact Set.disjoint_left.mp (hdisj p₁.2 p₂.2 fun h ↦ hne (congrArg plift (Subtype.ext h)))
      (terminalSegment_edgeSet_subset _ _ _ ha₁')
      (terminalSegment_edgeSet_subset _ _ _ ha₂')
  · intro e' het
    constructor
    · intro he'
      obtain ⟨_, ⟨p, rfl⟩, hep⟩ := Set.mem_iUnion₂.mp he'
      have hmem : e'.1 ∈ Subtype.val '' edgeSet (plift p) := ⟨e', hep, rfl⟩
      rw [hplift_edge] at hmem
      exact Set.mem_iUnion₂.mpr ⟨p.1, p.2, terminalSegment_edgeSet_subset _ _ _ hmem⟩
    · intro he
      obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp he
      have he_last : e'.1 = lastEdge p hvr.symm :=
        (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hvr.symm (hP p hp) hep).mp het
      have hmem : e'.1 ∈ Subtype.val '' edgeSet (plift ⟨p, hp⟩) := by
        rw [hplift_edge]
        exact he_last ▸ lastEdge_mem_terminalSegment hvr.symm p _ _
      obtain ⟨a, ha, hae⟩ := hmem
      exact Set.mem_iUnion₂.mpr ⟨plift ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, Subtype.ext hae ▸ ha⟩
  · ext e
    refine ⟨?_, ?_⟩
    · rintro ⟨e', ⟨hsrc, he'⟩, rfl⟩
      obtain ⟨_, ⟨p, rfl⟩, hep⟩ := Set.mem_iUnion₂.mp he'
      have hmem : e'.1 ∈ Subtype.val '' edgeSet (plift p) := ⟨e', hep, rfl⟩
      rw [hplift_edge] at hmem
      exact ⟨mem_inCut_of_contractToRoot_src_eq_root hrU hsrc,
        Set.mem_iUnion₂.mpr ⟨p.1, p.2, hmem⟩⟩
    · rintro ⟨hecut, heU⟩
      obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
      have hmem : e ∈ Subtype.val '' edgeSet (plift ⟨p, hp⟩) := by
        rw [hplift_edge ⟨p, hp⟩]; exact hep
      obtain ⟨e', he', rfl⟩ := hmem
      refine ⟨e', ⟨?_, Set.mem_iUnion₂.mpr ⟨plift ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, he'⟩⟩, rfl⟩
      simp only [contractToRoot_src, contractMap_mem r (show G.src e'.1 ∈ Uᶜ from hecut.2.1)]

/-- For `r ∉ U` and `v ∈ U`, coverability of all incoming edges at `v` from `r` in `G` transfers to
`contractToRoot G Uᶜ r`. -/
theorem isCoverable_contractToRoot_of_isCoverable {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v)) :
    IsCoverable (contractToRoot G Uᶜ r) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl (not_not.mpr hvU)⟩
      (inEdgesAt (contractToRoot G Uᶜ r) Set.univ ⟨v, Or.inl (not_not.mpr hvU)⟩) := by
  obtain ⟨-, Rs, hR, hRdisj, hRcov⟩ := isCoverable_iff.mp hcov
  obtain ⟨Ps', hP', hdisj', hcov', -⟩ :=
    liftTerminalSystemToContractToRoot hrU hvU hR hRdisj
  rw [isCoverable_iff]
  refine ⟨Set.Subset.rfl, Ps', hP', hdisj', fun e' ⟨_, het⟩ ↦ ?_⟩
  have het_v : G.tgt e'.1 = v := congrArg Subtype.val het
  exact (hcov' e' het_v).mpr (hRcov ⟨Set.mem_univ _, het_v⟩)

private theorem disjoint_edgeSet_comp_dropContractWalk {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r : V}
    {P_fill : ∀ e : inCut G Set.univ U, ArrowWalk G.ArrowHom r (G.tgt e.1)}
    (hrU : r ∉ U) (hP_sp : ∀ e, IsSetPath G Set.univ {r} U (P_fill e))
    (hP_disj : Pairwise fun e₁ e₂ ↦ Disjoint (edgeSet (P_fill e₁)) (edgeSet (P_fill e₂)))
    (hP_mem : ∀ e, e.1 ∈ edgeSet (P_fill e))
    {x₁' y₁' x₂' y₂' : ContractVert Uᶜ r}
    {q₁' : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ y₁'}
    {q₂' : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ y₂'}
    (hq_disj : Disjoint (edgeSet q₁') (edgeSet q₂'))
    {f₁' f₂' : {e : E // G.tgt e ∉ Uᶜ}}
    {t₁' : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom x₁' y₁'}
    {t₂' : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom x₂' y₂'}
    (hf₁_mem : f₁' ∈ edgeSet q₁') (hf₂_mem : f₂' ∈ edgeSet q₂')
    (ht₁_sub : edgeSet t₁' ⊆ edgeSet q₁') (ht₂_sub : edgeSet t₂' ⊆ edgeSet q₂')
    (ht₁ : (⟨r, Or.inr rfl⟩ : ContractVert Uᶜ r) ∉ t₁'.vertices)
    (ht₂ : (⟨r, Or.inr rfl⟩ : ContractVert Uᶜ r) ∉ t₂'.vertices)
    (hf₁ : f₁'.1 ∈ inCut G Set.univ U) (hf₂ : f₂'.1 ∈ inCut G Set.univ U) :
    Disjoint (edgeSet (P_fill ⟨f₁'.1, hf₁⟩) ∪ edgeSet (dropContractWalk t₁' ht₁))
      (edgeSet (P_fill ⟨f₂'.1, hf₂⟩) ∪ edgeSet (dropContractWalk t₂' ht₂)) := by
  have hf_ne : f₁' ≠ f₂' := fun h ↦ Set.disjoint_left.mp hq_disj hf₁_mem (h ▸ hf₂_mem)
  have hP_disj' : Disjoint (edgeSet (P_fill ⟨f₁'.1, hf₁⟩)) (edgeSet (P_fill ⟨f₂'.1, hf₂⟩)) :=
    hP_disj fun h ↦ hf_ne (Subtype.ext (congrArg (fun x : inCut G Set.univ U ↦ x.1) h))
  have htail_disj :
      Disjoint (edgeSet (dropContractWalk t₁' ht₁)) (edgeSet (dropContractWalk t₂' ht₂)) := by
    rw [Set.disjoint_left, edgeSet_dropContractWalk, edgeSet_dropContractWalk]
    rintro e ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, hge⟩
    exact Set.disjoint_left.mp hq_disj (ht₁_sub hg₁) (ht₂_sub (Subtype.ext hge ▸ hg₂))
  have hcross : ∀ {ya xb yb : ContractVert Uᶜ r}
      {qa : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ ya}
      {qb : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ yb}
      {fa : {e : E // G.tgt e ∉ Uᶜ}} {hfa : fa.1 ∈ inCut G Set.univ U}
      {tb : ArrowWalk (contractToRoot G Uᶜ r).ArrowHom xb yb}
      {htb : (⟨r, Or.inr rfl⟩ : ContractVert Uᶜ r) ∉ tb.vertices},
      Disjoint (edgeSet qa) (edgeSet qb) → fa ∈ edgeSet qa → edgeSet tb ⊆ edgeSet qb →
      Disjoint (edgeSet (P_fill ⟨fa.1, hfa⟩)) (edgeSet (dropContractWalk tb htb)) := by
    intro ya xb yb qa qb fa hfa tb htb hd hfa_qa htb_sub
    rw [Set.disjoint_left, edgeSet_dropContractWalk]
    rintro e heP ⟨e', he't, he'val⟩
    have htgt_inU : G.tgt e ∈ U := not_not.mp <|
      dropContractWalk_vertices_notMem tb htb _ (tgt_mem_vertices_of_mem_edgeSet
        (by rw [edgeSet_dropContractWalk]; exact ⟨e', he't, he'val⟩))
    have hsp := (isSetPath_root_iff hrU hfa.2.2 (P_fill ⟨fa.1, hfa⟩)).mp (hP_sp ⟨fa.1, hfa⟩)
    have htgt_eq : G.tgt e = G.tgt fa.1 := by_contra fun hne ↦
      hsp.2 _ (tgt_mem_vertices_of_mem_edgeSet heP) hne htgt_inU
    have he_eq : e = fa.1 := tgt_inj_on_isPath hsp.1 heP (hP_mem ⟨fa.1, hfa⟩) htgt_eq
    exact Set.disjoint_left.mp hd hfa_qa
      (htb_sub ((Subtype.ext (he'val.trans he_eq) : e' = fa) ▸ he't))
  exact Disjoint.union_left
    (Disjoint.union_right hP_disj' (hcross hq_disj hf₁_mem ht₂_sub))
    (Disjoint.union_right (hcross hq_disj.symm hf₂_mem ht₁_sub).symm htail_disj)

/-- Given `v ≠ r`, `v ∈ U`, an `r`-fillable set `U` in `G`, and a pairwise edge-disjoint family
`Qs'` of simple paths from the contracted root to `v` in `contractToRoot G Uᶜ r`, backward
extension along the filling paths for `U` produces a pairwise edge-disjoint family of simple paths
from `r` to `v` in `G` preserving covered incoming edges at `v` and matching `inCut G Set.univ U`
usage with edges leaving the contracted root. -/
theorem backwardExtendContractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r v : V} (hv : v ≠ r) (hvU : v ∈ U)
    (hU : IsFillable G r U)
    {Qs' : Set (ArrowWalk (contractToRoot G Uᶜ r).ArrowHom
      ⟨r, Or.inr rfl⟩ ⟨v, Or.inl (not_not.mpr hvU)⟩)}
    (hQ'path : ∀ q' ∈ Qs', q'.IsPath)
    (hQ'disj : Qs'.Pairwise (fun q₁' q₂' ↦ Disjoint (edgeSet q₁') (edgeSet q₂'))) :
    ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
      (∀ q ∈ Qs, q.IsPath) ∧
      Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      (∀ e' : {e : E // G.tgt e ∉ Uᶜ}, G.tgt e'.1 = v →
        (e'.1 ∈ (⋃ q ∈ Qs, edgeSet q) ↔ e' ∈ (⋃ q' ∈ Qs', edgeSet q'))) ∧
      (⋃ q ∈ Qs, edgeSet q) ∩ inCut G Set.univ U =
        Subtype.val '' {e' : {e : E // G.tgt e ∉ Uᶜ} |
          (contractToRoot G Uᶜ r).src e' = ⟨r, Or.inr rfl⟩ ∧ e' ∈ (⋃ q' ∈ Qs', edgeSet q')} := by
  classical
  let G' := contractToRoot G Uᶜ r
  let r' : ContractVert Uᶜ r := ⟨r, Or.inr rfl⟩
  let v' : ContractVert Uᶜ r := ⟨v, Or.inl (not_not.mpr hvU)⟩
  have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
  obtain ⟨hrU, P_fill, hP_sp, hP_disj, hP_mem⟩ := isFillable_iff.mp hU
  have hsplit : ∀ q' : Qs', ∃ (f' : {e : E // G.tgt e ∉ Uᶜ}) (hs : G'.src f' = r')
      (tail' : ArrowWalk G'.ArrowHom (G'.tgt f') v'),
      q'.1 = ((nil r').cons ⟨f', hs, rfl⟩).comp tail' ∧ tail'.IsPath ∧ r' ∉ tail'.vertices :=
    fun q' ↦ isPath_split_first_edge (hQ'path q'.1 q'.2) hv'.symm
  let f_of : Qs' → {e : E // G.tgt e ∉ Uᶜ} := fun q' ↦ (hsplit q').choose
  have hf_cut : ∀ q' : Qs', (f_of q').1 ∈ inCut G Set.univ U := fun q' ↦
    mem_inCut_of_contractToRoot_src_eq_root hrU (hsplit q').choose_spec.choose
  have hf_mem_q' : ∀ q' : Qs', f_of q' ∈ edgeSet q'.1 := fun q' ↦ by
    obtain ⟨tail', hqeq, -⟩ := (hsplit q').choose_spec.choose_spec
    have hmem : f_of q' ∈
        edgeSet (((nil r').cons ⟨f_of q', (hsplit q').choose_spec.choose, rfl⟩).comp tail') := by
      simp
    rwa [← hqeq] at hmem
  let tail_G : ∀ q' : Qs', ArrowWalk G.ArrowHom (G.tgt (f_of q').1) v := fun q' ↦
    dropContractWalk (hsplit q').choose_spec.choose_spec.choose
      (hsplit q').choose_spec.choose_spec.choose_spec.2.2
  have htail_G_edge : ∀ q' : Qs', edgeSet (tail_G q') =
      Subtype.val '' edgeSet (hsplit q').choose_spec.choose_spec.choose := fun _ ↦
    edgeSet_dropContractWalk _ _
  have htail_G_path : ∀ q' : Qs', (tail_G q').IsPath := fun q' ↦
    isPath_dropContractWalk (hsplit q').choose_spec.choose_spec.choose_spec.2.1 _
  have htail_G_inU : ∀ q' : Qs', ∀ w ∈ (tail_G q').vertices, w ∈ U := fun _ w hw ↦
    not_not.mp (dropContractWalk_vertices_notMem _ _ w hw)
  let P_of : ∀ q' : Qs', ArrowWalk G.ArrowHom r (G.tgt (f_of q').1) :=
    fun q' ↦ P_fill ⟨(f_of q').1, hf_cut q'⟩
  have hP_of_stay : ∀ q' : Qs', ∀ w ∈ (P_of q').vertices, w ∈ U → w = G.tgt (f_of q').1 :=
    fun q' w hw hwU ↦ by_contra fun hne ↦
      ((isSetPath_root_iff hrU (hf_cut q').2.2 (P_of q')).mp
        (hP_sp ⟨(f_of q').1, hf_cut q'⟩)).2 w hw hne hwU
  have htail_sub : ∀ q' : Qs',
      edgeSet (hsplit q').choose_spec.choose_spec.choose ⊆ edgeSet q'.1 := fun q' _ hx ↦ by
    rw [(hsplit q').choose_spec.choose_spec.choose_spec.1, edgeSet_comp]; exact Or.inr hx
  let Q : Qs' → ArrowWalk G.ArrowHom r v := fun q' ↦ (P_of q').comp (tail_G q')
  have hQ_disj : Pairwise fun q₁' q₂' : Qs' ↦ Disjoint (edgeSet (Q q₁')) (edgeSet (Q q₂')) := by
    intro q₁' q₂' hne
    dsimp only [Q]
    rw [edgeSet_comp, edgeSet_comp]
    exact disjoint_edgeSet_comp_dropContractWalk hrU hP_sp hP_disj hP_mem
      (hQ'disj q₁'.2 q₂'.2 fun h ↦ hne (Subtype.ext h))
      (hf_mem_q' q₁') (hf_mem_q' q₂') (htail_sub q₁') (htail_sub q₂') _ _
      (hf_cut q₁') (hf_cut q₂')
  refine ⟨Set.range Q, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q', rfl⟩
    exact IsPath.comp_of_inter_eq
      (isSetPath_iff.mp (hP_sp ⟨(f_of q').1, hf_cut q'⟩)).2.2.1
      (htail_G_path q') fun w hwP hwT ↦ hP_of_stay q' w hwP (htail_G_inU q' w hwT)
  · rintro _ ⟨q₁', rfl⟩ _ ⟨q₂', rfl⟩ hne; exact hQ_disj fun h ↦ hne (congrArg Q h)
  · intro e' het
    constructor
    · intro he
      obtain ⟨_, ⟨q', rfl⟩, heQ⟩ := Set.mem_iUnion₂.mp he
      rw [edgeSet_comp] at heQ
      rcases heQ with heP | heT
      · have htgt_eq : G.tgt e'.1 = G.tgt (f_of q').1 :=
          hP_of_stay q' _ (tgt_mem_vertices_of_mem_edgeSet heP) (het ▸ hvU)
        have hP_path := (isSetPath_iff.mp (hP_sp ⟨(f_of q').1, hf_cut q'⟩)).2.2.1
        have he_eq : e' = f_of q' :=
          Subtype.ext (tgt_inj_on_isPath hP_path heP (hP_mem ⟨(f_of q').1, hf_cut q'⟩) htgt_eq)
        exact Set.mem_iUnion₂.mpr ⟨q'.1, q'.2, he_eq ▸ hf_mem_q' q'⟩
      · rw [htail_G_edge] at heT
        obtain ⟨a, ha, ha_eq⟩ := heT
        have hqeq := (hsplit q').choose_spec.choose_spec.choose_spec.1
        exact Set.mem_iUnion₂.mpr ⟨q'.1, q'.2, by
          rw [hqeq, edgeSet_comp]; exact Or.inr (Subtype.ext ha_eq ▸ ha)⟩
    · intro he'
      obtain ⟨q', hq', heq'⟩ := Set.mem_iUnion₂.mp he'
      let q₀ : Qs' := ⟨q', hq'⟩
      have hqeq := (hsplit q₀).choose_spec.choose_spec.choose_spec.1
      change e' ∈ edgeSet q₀.1 at heq'
      rw [hqeq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at heq'
      refine Set.mem_iUnion₂.mpr ⟨Q q₀, ⟨q₀, rfl⟩, ?_⟩
      rw [edgeSet_comp]
      rcases heq' with rfl | htail_mem
      · exact Or.inl (hP_mem ⟨(f_of q₀).1, hf_cut q₀⟩)
      · exact Or.inr (by rw [htail_G_edge]; exact ⟨e', htail_mem, rfl⟩)
  · ext e
    refine ⟨?_, ?_⟩
    · rintro ⟨heU, hecut⟩
      obtain ⟨_, ⟨q', rfl⟩, heQ⟩ := Set.mem_iUnion₂.mp heU
      rw [edgeSet_comp] at heQ
      rcases heQ with heP | heT
      · have hinter := ((isSetPath_root_iff_inter_inCut hrU (hf_cut q').2.2
          (P_of q')).mp (hP_sp ⟨(f_of q').1, hf_cut q'⟩)).2
        have hP_path := (isSetPath_iff.mp (hP_sp ⟨(f_of q').1, hf_cut q'⟩)).2.2.1
        have hlast := lastEdge_eq_of_tgt_eq hP_path (hP_mem ⟨(f_of q').1, hf_cut q'⟩)
          (fun h ↦ hrU (h ▸ (hf_cut q').2.2))
        rw [hlast] at hinter
        have he_eq : e = (f_of q').1 := Set.mem_singleton_iff.mp (hinter.subset ⟨heP, hecut⟩)
        refine ⟨f_of q', ⟨(hsplit q').choose_spec.choose, ?_⟩, he_eq.symm⟩
        exact Set.mem_iUnion₂.mpr ⟨q'.1, q'.2, hf_mem_q' q'⟩
      · exact absurd (htail_G_inU q' _ (src_mem_vertices_of_mem_edgeSet heT)) hecut.2.1
    · rintro ⟨e', ⟨hsrc, he'⟩, rfl⟩
      obtain ⟨q', hq', heq'⟩ := Set.mem_iUnion₂.mp he'
      let q₀ : Qs' := ⟨q', hq'⟩
      obtain ⟨tail', hqeq, _, hnot_r'⟩ := (hsplit q₀).choose_spec.choose_spec
      have he'_eq : e' = f_of q₀ := by
        change e' ∈ edgeSet q₀.1 at heq'
        rw [hqeq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false] at heq'
        exact heq'.elim id fun htail_mem ↦
          (hnot_r' (Eq.mp (congrArg (· ∈ tail'.vertices) hsrc)
            (src_mem_vertices_of_mem_edgeSet htail_mem))).elim
      subst he'_eq
      refine ⟨Set.mem_iUnion₂.mpr ⟨Q q₀, ⟨q₀, rfl⟩, ?_⟩, hf_cut q₀⟩
      rw [edgeSet_comp]
      exact Or.inl (hP_mem ⟨(f_of q₀).1, hf_cut q₀⟩)

/-- If `T` is `r`-fillable in `G` and `X'` is fillable from the contracted root in
`contractToRoot G Tᶜ r`, then the preimage `contractMap Tᶜ r ⁻¹' X'` is `r`-fillable in `G`. -/
theorem isFillable_preimage_of_isFillable_contractToRoot {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {T : Set V} {r : V} (hT : IsFillable G r T)
    {X' : Set (ContractVert Tᶜ r)}
    (hX' : IsFillable (contractToRoot G Tᶜ r) ⟨r, Or.inr rfl⟩ X') :
    IsFillable G r (contractMap Tᶜ r ⁻¹' X') := by
  classical
  let G' := contractToRoot G Tᶜ r
  let r' : ContractVert Tᶜ r := ⟨r, Or.inr rfl⟩
  let X : Set V := contractMap Tᶜ r ⁻¹' X'
  obtain ⟨hrT, P_T, hPT_sp, hPT_disj, hPT_mem⟩ := isFillable_iff.mp hT
  obtain ⟨hrX', P_X', hPX'_sp, hPX'_disj, hPX'_mem⟩ := isFillable_iff.mp hX'
  have hX_sub : X ⊆ T := fun x hx ↦ by_contra fun hxT ↦ by
    have hcm : contractMap Tᶜ r x = r' := contractMap_mem r hxT
    exact hrX' (Eq.mp (congrArg (· ∈ X') hcm) hx)
  have hrX : r ∉ X := fun h ↦ hrT (hX_sub h)
  have hex_lift : ∀ a : inCut G Set.univ X, ∃ a' : inCut G' Set.univ X', a'.1.1 = a.1 := fun a ↦ by
    have ha_im : a.1 ∈ Subtype.val '' inCut G' Set.univ X' := by
      rw [inCut_contractToRoot_image G Tᶜ r hrX']; exact a.2
    obtain ⟨a', ha', ha_eq⟩ := ha_im
    exact ⟨⟨a', ha'⟩, ha_eq⟩
  let a'_of : inCut G Set.univ X → inCut G' Set.univ X' := fun a ↦ (hex_lift a).choose
  have ha'_val : ∀ a, (a'_of a).1.1 = a.1 := fun a ↦ (hex_lift a).choose_spec
  have hsplit : ∀ a : inCut G Set.univ X,
      ∃ (f' : {e : E // G.tgt e ∉ Tᶜ}) (hs : G'.src f' = r')
        (tail' : ArrowWalk G'.ArrowHom (G'.tgt f') (G'.tgt (a'_of a).1)),
        P_X' (a'_of a) = ((nil r').cons ⟨f', hs, rfl⟩).comp tail' ∧
          tail'.IsPath ∧ r' ∉ tail'.vertices := by
    intro a
    have hP_path := (isSetPath_iff.mp (hPX'_sp (a'_of a))).2.2.1
    have hne : r' ≠ G'.tgt (a'_of a).1 :=
      fun h ↦ hrX' (Eq.mp (congrArg (· ∈ X') h.symm) (a'_of a).2.2.2)
    exact isPath_split_first_edge hP_path hne
  let f_of : inCut G Set.univ X → {e : E // G.tgt e ∉ Tᶜ} := fun a ↦ (hsplit a).choose
  have hf_cut : ∀ a : inCut G Set.univ X, (f_of a).1 ∈ inCut G Set.univ T := fun a ↦
    mem_inCut_of_contractToRoot_src_eq_root hrT (hsplit a).choose_spec.choose
  have hf_mem : ∀ a : inCut G Set.univ X, f_of a ∈ edgeSet (P_X' (a'_of a)) := fun a ↦ by
    rw [(hsplit a).choose_spec.choose_spec.choose_spec.1, edgeSet_comp, edgeSet_cons]
    exact Or.inl (Set.mem_insert _ _)
  have htail_sub : ∀ a : inCut G Set.univ X,
      edgeSet (hsplit a).choose_spec.choose_spec.choose ⊆ edgeSet (P_X' (a'_of a)) :=
    fun a _ hx ↦ by
      rw [(hsplit a).choose_spec.choose_spec.choose_spec.1, edgeSet_comp]; exact Or.inr hx
  let tail_G : ∀ a : inCut G Set.univ X,
      ArrowWalk G.ArrowHom (G.tgt (f_of a).1) (G.tgt a.1) := fun a ↦
    castEnd (congrArg G.tgt (ha'_val a))
      (dropContractWalk (hsplit a).choose_spec.choose_spec.choose
        (hsplit a).choose_spec.choose_spec.choose_spec.2.2)
  have htail_G_edge_drop : ∀ a : inCut G Set.univ X, edgeSet (tail_G a) =
      edgeSet (dropContractWalk (hsplit a).choose_spec.choose_spec.choose
        (hsplit a).choose_spec.choose_spec.choose_spec.2.2) := fun _ ↦ edgeSet_castEnd _ _
  have htail_G_edge : ∀ a : inCut G Set.univ X, edgeSet (tail_G a) =
      Subtype.val '' edgeSet (hsplit a).choose_spec.choose_spec.choose := fun a ↦
    (htail_G_edge_drop a).trans (edgeSet_dropContractWalk _ _)
  have htail_G_verts : ∀ a : inCut G Set.univ X, (tail_G a).vertices =
      (hsplit a).choose_spec.choose_spec.choose.vertices.map Subtype.val := fun _ ↦
    (vertices_castEnd _ _).trans (vertices_dropContractWalk _ _)
  have htail_G_path : ∀ a : inCut G Set.univ X, (tail_G a).IsPath := fun a ↦
    (isPath_castEnd _ _).mpr
      (isPath_dropContractWalk (hsplit a).choose_spec.choose_spec.choose_spec.2.1 _)
  have htail_G_inT : ∀ a : inCut G Set.univ X, ∀ w ∈ (tail_G a).vertices, w ∈ T := fun a w hw ↦ by
    have hmem : w ∈ (dropContractWalk (hsplit a).choose_spec.choose_spec.choose
        (hsplit a).choose_spec.choose_spec.choose_spec.2.2).vertices := by
      rw [vertices_dropContractWalk, ← htail_G_verts]; exact hw
    exact not_not.mp (dropContractWalk_vertices_notMem _ _ w hmem)
  let P_of : ∀ a : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt (f_of a).1) :=
    fun a ↦ P_T ⟨(f_of a).1, hf_cut a⟩
  have hP_of_stay : ∀ a : inCut G Set.univ X,
      ∀ w ∈ (P_of a).vertices, w ∈ T → w = G.tgt (f_of a).1 := fun a w hw hwT ↦
    by_contra fun hne ↦
      ((isSetPath_root_iff hrT (hf_cut a).2.2 (P_of a)).mp
        (hPT_sp ⟨(f_of a).1, hf_cut a⟩)).2 w hw hne hwT
  let Q : ∀ a : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt a.1) :=
    fun a ↦ (P_of a).comp (tail_G a)
  rw [isFillable_iff]
  refine ⟨hrX, Q, fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun a ↦ ?_⟩
  · have hQ_path : (Q a).IsPath := IsPath.comp_of_inter_eq
      (isSetPath_iff.mp (hPT_sp ⟨(f_of a).1, hf_cut a⟩)).2.2.1
      (htail_G_path a) fun w hwP hwT ↦ hP_of_stay a w hwP (htail_G_inT a w hwT)
    refine (isSetPath_root_iff hrX a.2.2.2 (Q a)).mpr ⟨hQ_path, fun w hw hwt hwX ↦ ?_⟩
    rcases (mem_vertices_comp_iff _ _).mp hw with hwP | hwT
    · have hw_eq := hP_of_stay a w hwP (hX_sub hwX)
      let tail' := (hsplit a).choose_spec.choose_spec.choose
      have hpeq := (hsplit a).choose_spec.choose_spec.choose_spec.1
      have hPX'_not := (isSetPath_root_iff hrX' (a'_of a).2.2.2 (P_X' (a'_of a))).mp
        (hPX'_sp (a'_of a))
      have hgf_mem : G'.tgt (f_of a) ∈ (P_X' (a'_of a)).vertices := by
        rw [hpeq, vertices_nil_cons_comp]
        exact List.mem_cons_of_mem _ (@Quiver.Path.start_mem_vertices _ ⟨G'.ArrowHom⟩ _ _ tail')
      have hgf_inX' : G'.tgt (f_of a) ∈ X' := by
        have hcm : contractMap Tᶜ r (G.tgt (f_of a).1) ∈ X' :=
          show G.tgt (f_of a).1 ∈ X from hw_eq ▸ hwX
        simpa only [G', contractToRoot_tgt, contractMap_notMem r (f_of a).2] using hcm
      have hgf_eq : G'.tgt (f_of a) = G'.tgt (a'_of a).1 :=
        by_contra fun hne' ↦ hPX'_not.2 _ hgf_mem hne' hgf_inX'
      have hw_gt : G.tgt (f_of a).1 = G.tgt a.1 :=
        (congrArg (Subtype.val : ContractVert Tᶜ r → V) hgf_eq).trans
          (by simp [G', contractToRoot_tgt, ha'_val a])
      exact hwt (hw_eq.trans hw_gt)
    · rw [htail_G_verts, List.mem_map] at hwT
      obtain ⟨z, hz, rfl⟩ := hwT
      have hpeq := (hsplit a).choose_spec.choose_spec.choose_spec.1
      have hPX'_not := (isSetPath_root_iff hrX' (a'_of a).2.2.2 (P_X' (a'_of a))).mp
        (hPX'_sp (a'_of a))
      have hz_mem : z ∈ (P_X' (a'_of a)).vertices := by
        rw [hpeq, vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hz
      have hz_eq : z = G'.tgt (a'_of a).1 := by_contra fun hne' ↦ hPX'_not.2 z hz_mem hne' (by
        have hzin : z.1 ∈ T := htail_G_inT a z.1 (by
          rw [htail_G_verts]; exact List.mem_map.mpr ⟨z, hz, rfl⟩)
        have hcm : contractMap Tᶜ r z.1 = z := contractMap_notMem r (not_not.mpr hzin)
        rw [← hcm]; exact hwX)
      exact hwt (by rw [← ha'_val a]; exact congrArg Subtype.val hz_eq)
  · have ha'_ne : a'_of a₁ ≠ a'_of a₂ := fun h ↦
      hne (Subtype.ext ((ha'_val a₁).symm.trans
        ((congrArg (fun x : inCut G' Set.univ X' ↦ x.1.1) h).trans (ha'_val a₂))))
    dsimp only [Q]
    rw [edgeSet_comp, edgeSet_comp, htail_G_edge_drop, htail_G_edge_drop]
    exact disjoint_edgeSet_comp_dropContractWalk hrT hPT_sp hPT_disj hPT_mem
      (hPX'_disj ha'_ne) (hf_mem a₁) (hf_mem a₂) (htail_sub a₁) (htail_sub a₂) _ _
      (hf_cut a₁) (hf_cut a₂)
  · have hpeq := (hsplit a).choose_spec.choose_spec.choose_spec.1
    have ha_mem : (a'_of a).1 ∈ edgeSet (P_X' (a'_of a)) := hPX'_mem (a'_of a)
    rw [hpeq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at ha_mem
    rw [edgeSet_comp]
    rcases ha_mem with hfa | htail_mem
    · have ha_eq : (f_of a).1 = a.1 := (congrArg Subtype.val hfa).symm.trans (ha'_val a)
      exact Or.inl (ha_eq ▸ hPT_mem ⟨(f_of a).1, hf_cut a⟩)
    · exact Or.inr (by rw [htail_G_edge]; exact ⟨(a'_of a).1, htail_mem, ha'_val a⟩)

end ContractToRootWalks

end Papers.arxiv_2602_01184

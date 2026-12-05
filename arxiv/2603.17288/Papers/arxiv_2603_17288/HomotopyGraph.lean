module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup
public import Papers.arxiv_2603_17288.GaloisWidth
public import Papers.arxiv_2603_17288.PathTracking

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Certified Monodromy Computation via Homotopy Graphs

This module formalizes homotopy multigraphs on `TauCeti.SerreGraph`, saturated edge
correspondences, spanning-tree monodromy generators (`Algorithm 4`), Lemma 3.1 (spanning-tree
cycles generate
$\mathrm{Mon}_{\mathcal{G}, z_0}$), Theorem 3.2, Remark 3.3, and the 4-vertex covering
illustration from
`figure.tex`.

## Main declarations

- `EdgeCorrespondences`: reversal-compatible bijective edge correspondences
  $\gamma_e : F(\mathrm{src}(e)) \simeq F(\mathrm{tgt}(e))$ on a `TauCeti.SerreGraph`.
- `pathTransport` and `monodromyActionHom`: transport of fiber elements along graph paths and the
  induced homomorphism `TauCeti.SerreGraph.PathGroup Γ z₀ →* Equiv.Perm (fiber z₀)`.
- `treeTransport`, `treeCyclePerm`, and `spanningTreeGenerators`: spanning-tree bijections
  $\phi_{\mathcal{T}, z}$ (`line 403`) and fundamental-cycle permutations
  $\sigma_{\mathcal{T}, e} = \phi_{\mathcal{T}, v}^{-1} \circ \gamma_e \circ \phi_{\mathcal{T}, u}$
  (`\label{eq:tree-permutations}`, `Algorithm 4` `\label{algo:group_generation}`).
- `spanningTreeGenerators_closure_eq`: **Lemma 3.1** (`lines 444–471`) proving that the
  non-tree permutations $\{\sigma_{\mathcal{T}, e} \mid e \notin E_{\mathcal{T}}\}$ generate
  $\mathrm{Mon}_{\mathcal{G}, z_0}$.
- `CertifiedCoveringGraph`, `certified_monodromy_subgroup_le`, and
  `certified_partial_monodromy_galoisWidth_le`: **Theorem 3.2**,
  **Remark 3.3**, and **Proposition 3.4** connecting certified homotopy-graph transport to
  covering space
  monodromy `IsCoveringMap.monodromyPerm`.
- `figureOneGraph` and `figureOneCorrespondences`: the 4-vertex homotopy graph and 4-sheeted
  fiber correspondences from `figure.tex`.

## Source correspondence

- Section 3.1–3.2 (`certified-galois.tex`, lines 374–475):
  `EdgeCorrespondences`, `pathTransport`, `monodromyActionHom`, `treeTransport`,
  `treeCyclePerm`, `spanningTreeGenerators`, and `spanningTreeGenerators_closure_eq`.
- Section 3.3 (`certified-galois.tex`, lines 480–552):
  `CertifiedCoveringGraph`, `certified_monodromy_subgroup_le`, and
  `certified_partial_monodromy_galoisWidth_le`.
- Figure 1 (`figure.tex`, lines 29–188):
  `figureOneGraph` and `figureOneCorrespondences`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

universe u v w

open TauCeti

/-! ### Edge correspondences, path transport, and spanning-tree generators -/

/-- Reversal-compatible bijective edge correspondences $\gamma_e : F(\mathrm{src}(e))
\simeq F(\mathrm{tgt}(e))$ on a Serre multigraph `Γ` (`\label{sec:homotopy-graph}`,
lines 379–413). -/
structure EdgeCorrespondences (Γ : SerreGraph.{u, w}) (fiber : Γ.V → Type v) where
  /-- Bijection between fibers along each dart $e$. -/
  corr : ∀ e : Γ.E, fiber (Γ.src e) ≃ fiber (Γ.tgt e)
  /-- Tracking along the reversed dart yields the inverse bijection (up to endpoint casts). -/
  corr_rev : ∀ e : Γ.E,
    corr (Γ.rev e) =
      (Equiv.cast (congrArg fiber (Γ.src_rev e))).trans
        ((corr e).symm.trans (Equiv.cast (congrArg fiber (Γ.tgt_rev e)).symm))

/-- Induced fiber bijection along a quiver arrow `e : a ⟶ b` in `Γ`. -/
def EdgeCorrespondences.dartCorr {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b : Γ.V} (e : a ⟶ b) : fiber a ≃ fiber b :=
  (Equiv.cast (congrArg fiber e.2.1.symm)).trans
    ((ec.corr e.1).trans (Equiv.cast (congrArg fiber e.2.2)))

@[simp]
theorem EdgeCorrespondences.dartCorr_dart {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (e : Γ.E) :
    ec.dartCorr (Γ.dart e) = ec.corr e := by
  have h : Γ.dart e = ⟨e, rfl, rfl⟩ := Subtype.ext (Γ.dart_val e)
  rw [h]
  rfl

@[simp]
theorem EdgeCorrespondences.dartCorr_reverse {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b : Γ.V} (e : a ⟶ b) :
    ec.dartCorr (Quiver.reverse e) = (ec.dartCorr e).symm := by
  obtain ⟨e, rfl, rfl⟩ := e
  let f : Γ.src e ⟶ Γ.tgt e := ⟨e, rfl, rfl⟩
  have h : (Quiver.reverse f).1 = Γ.rev e := Γ.reverse_val f
  rcases hf : Quiver.reverse f with ⟨e', h₁, h₂⟩
  simp only [hf] at h
  subst e'
  ext x
  simp [EdgeCorrespondences.dartCorr, ec.corr_rev]

/-- Transport fiber elements along a path in `Γ` by composing edge correspondences. -/
def pathTransport {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b : Γ.V} (p : Γ.Path a b) :
    fiber a ≃ fiber b :=
  match p with
  | .nil => Equiv.refl (fiber a)
  | .cons p' e => (pathTransport ec p').trans (ec.dartCorr e)

@[simp]
theorem pathTransport_nil {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (a : Γ.V) :
    pathTransport ec (Quiver.Path.nil : Γ.Path a a) = Equiv.refl (fiber a) :=
  rfl

@[simp]
theorem pathTransport_cons {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b c : Γ.V} (p : Γ.Path a b) (e : b ⟶ c) :
    pathTransport ec (p.cons e) = (pathTransport ec p).trans (ec.dartCorr e) :=
  rfl

@[simp]
theorem pathTransport_comp {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    pathTransport ec (p.comp q) = (pathTransport ec p).trans (pathTransport ec q) := by
  induction q with
  | nil =>
    simp [Quiver.Path.comp_nil]
  | cons q' e ih =>
    simp only [Quiver.Path.comp_cons, pathTransport_cons, ih, Equiv.trans_assoc]

@[simp]
theorem pathTransport_reverse {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b : Γ.V} (p : Γ.Path a b) :
    pathTransport ec p.reverse = (pathTransport ec p).symm := by
  induction p with
  | nil =>
    simp [Quiver.Path.reverse]
  | cons p' e ih =>
    simp only [Quiver.Path.reverse, pathTransport_comp, ih, Quiver.Hom.toPath, pathTransport_cons,
      pathTransport_nil, Equiv.refl_trans, ec.dartCorr_reverse, Equiv.symm_trans]

/-- Backtrack-homotopic paths induce the same fiber transport. -/
theorem pathTransport_eq_of_homotopic {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {a b : Γ.V} {p q : Γ.Path a b}
    (h : SerreGraph.Path.Homotopic Γ p q) :
    pathTransport ec p = pathTransport ec q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ _ ih =>
    simp only [pathTransport_cons, ih]
  | backtrack p e =>
    simp only [pathTransport_cons, ec.dartCorr_reverse, Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.trans_refl]

/-- Homotopy-graph monodromy representation mapping reduced closed loops at `z₀` to
permutations of `fiber z₀` (`\label{sec:homotopy-graph}`, line 441). Note that `Equiv.Perm`
multiplies right-to-left (`(σ * τ) x = σ (τ x)`), so sending `p` to
`(pathTransport ec p.toPath).symm` (`= pathTransport ec p.toPath.reverse`) yields a genuine
group homomorphism. -/
noncomputable def monodromyActionHom {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (z₀ : Γ.V) :
    SerreGraph.PathGroup Γ z₀ →* Equiv.Perm (fiber z₀) where
  toFun p := (pathTransport ec p.toPath).symm
  map_one' := by
    simp [SerreGraph.PathGroup.toPath_one]
    rfl
  map_mul' p q := by
    rw [SerreGraph.PathGroup.toPath_mul,
      pathTransport_eq_of_homotopic ec (SerreGraph.Path.homotopic_reduce Γ _).symm,
      pathTransport_comp, Equiv.symm_trans]
    rfl

@[simp]
theorem monodromyActionHom_ofPath {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) {z₀ : Γ.V} (p : Γ.Path z₀ z₀) :
    monodromyActionHom ec z₀ (SerreGraph.PathGroup.ofPath p) = (pathTransport ec p).symm := by
  change (pathTransport ec (SerreGraph.PathGroup.ofPath p).toPath).symm = (pathTransport ec p).symm
  rw [SerreGraph.PathGroup.toPath_ofPath]
  exact congrArg Equiv.symm
    (pathTransport_eq_of_homotopic ec (SerreGraph.Path.homotopic_reduce Γ p).symm)

/-- Bijection $\phi_{\mathcal{T}, z} : \pi^{-1}(z_0) \to \pi^{-1}(z)$ obtained by composing edge
correspondences along the unique path in spanning tree `T` from `z₀` to `z` (line 403). -/
noncomputable def treeTransport {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ z : Γ.V) :
    fiber z₀ ≃ fiber z :=
  pathTransport ec (T.path z₀ z)

/-- Fundamental-cycle monodromy permutation
$\sigma_{\mathcal{T}, e} := \phi_{\mathcal{T}, v}^{-1} \circ \gamma_e \circ \phi_{\mathcal{T}, u}$
associated to a dart $e = (u, v)$ and spanning tree `T` rooted at `z₀`
(`\label{eq:tree-permutations}`, line 409; `Algorithm 4`). -/
noncomputable def treeCyclePerm {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) (e : Γ.E) :
    Equiv.Perm (fiber z₀) :=
  (treeTransport ec T z₀ (Γ.src e)).trans
    ((ec.corr e).trans (treeTransport ec T z₀ (Γ.tgt e)).symm)

theorem treeCyclePerm_apply {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) (e : Γ.E)
    (x : fiber z₀) :
    treeCyclePerm ec T z₀ e x =
      (treeTransport ec T z₀ (Γ.tgt e)).symm
        (ec.corr e (treeTransport ec T z₀ (Γ.src e) x)) :=
  rfl

/-- Evaluating `monodromyActionHom` on the based tree loop `T.loop z₀ e` yields
`(treeCyclePerm ec T z₀ e)⁻¹`. -/
@[simp]
theorem monodromyActionHom_loop_eq_inv_treeCyclePerm {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) (e : Γ.E) :
    monodromyActionHom ec z₀ (T.loop z₀ e) = (treeCyclePerm ec T z₀ e)⁻¹ := by
  rw [T.loop_def z₀ e, monodromyActionHom_ofPath]
  simp only [pathTransport_comp, pathTransport_cons, EdgeCorrespondences.dartCorr_dart,
    ← T.reverse_path z₀ (Γ.tgt e), pathTransport_reverse, Equiv.trans_assoc]
  rfl

/-- Tree darts yield the identity permutation (`Lemma 3.1`, case 2, line 468). -/
@[simp]
theorem treeCyclePerm_eq_one_of_mem_darts {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts) :
    treeCyclePerm ec T z₀ e = 1 := by
  have h := monodromyActionHom_loop_eq_inv_treeCyclePerm ec T z₀ e
  rw [T.loop_eq_one z₀ he, map_one] at h
  exact inv_eq_one.mp h.symm

/-- The generating set $S = \{\sigma_{\mathcal{T}, e} \mid e \notin E_{\mathcal{T}}\}$ returned
by `MonodromyGroup` (`Algorithm 4`). -/
def spanningTreeGenerators {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) :
    Set (Equiv.Perm (fiber z₀)) :=
  {σ | ∃ e ∉ T.darts, treeCyclePerm ec T z₀ e = σ}

/-- **Lemma 3.1** (`certified-galois.tex`, lines 444–471):
the permutations $\sigma_{\mathcal{T}, e}$ for non-tree edges $e \notin E_{\mathcal{T}}$ produced
by `Algorithm 4` generate the full homotopy-graph monodromy
group $\mathrm{Mon}_{\mathcal{G}, z_0}$. -/
theorem spanningTreeGenerators_closure_eq {Γ : SerreGraph.{u, w}} {fiber : Γ.V → Type v}
    (ec : EdgeCorrespondences Γ fiber) (T : Γ.SpanningTree) (z₀ : Γ.V) :
    Subgroup.closure (spanningTreeGenerators ec T z₀) =
      (monodromyActionHom ec z₀).range := by
  classical
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro σ ⟨e, _, rfl⟩
    refine ⟨(T.loop z₀ e)⁻¹, ?_⟩
    rw [map_inv, monodromyActionHom_loop_eq_inv_treeCyclePerm, inv_inv]
  · let H := Subgroup.closure (spanningTreeGenerators ec T z₀)
    let 𝔸 : GraphOfGroups.{u, w, 0, 0} Γ :=
      { vertexGroup _ := PUnit
        edgeGroup _ := PUnit
        ω _ := 1
        ω_injective _ := Function.injective_of_subsingleton _ }
    let wtH : Γ.E → H := fun e =>
      if he : e ∈ T.darts then 1
      else ⟨(treeCyclePerm ec T z₀ e)⁻¹,
        inv_mem (Subgroup.subset_closure ⟨e, he, rfl⟩)⟩
    have hwtH_tree : ∀ e ∈ T.darts, wtH e = 1 := fun e he => dite_eq_left he
    have hwtH_rev : ∀ e : Γ.E, wtH (Γ.rev e) = (wtH e)⁻¹ := by
      intro e
      by_cases he : e ∈ T.darts
      · have hrev : Γ.rev e ∈ T.darts := T.rev_mem e he
        simp only [wtH, dite_eq_left hrev, dite_eq_left he, inv_one]
      · have hrev : Γ.rev e ∉ T.darts := fun h => he (by simpa using T.rev_mem (Γ.rev e) h)
        simp only [wtH, dite_eq_right hrev, dite_eq_right he]
        ext x
        change ((treeCyclePerm ec T z₀ (Γ.rev e))⁻¹ : Equiv.Perm (fiber z₀)) x =
          (((treeCyclePerm ec T z₀ e)⁻¹ : Equiv.Perm (fiber z₀))⁻¹) x
        rw [← monodromyActionHom_loop_eq_inv_treeCyclePerm, T.loop_rev z₀ e, map_inv,
          monodromyActionHom_loop_eq_inv_treeCyclePerm]
    let ψ : GraphOfGroups.π₁Tree 𝔸 T.darts →* H :=
      GraphOfGroups.π₁Tree.lift (fun _ => 1) wtH hwtH_tree hwtH_rev (by intros; simp)
    have hagree :
        H.subtype.comp ψ =
          (monodromyActionHom ec z₀).comp
            (T.pathGroupEquivTreePresentation z₀ 𝔸).symm.toMonoidHom := by
      refine GraphOfGroups.π₁Tree.hom_ext
        (fun a => by ext z; simp [Subsingleton.elim z 1]) fun e => ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        SerreGraph.SpanningTree.pathGroupEquivTreePresentation_symm_edge,
        monodromyActionHom_loop_eq_inv_treeCyclePerm]
      change (ψ (GraphOfGroups.π₁Tree.edge T.darts e) : Equiv.Perm (fiber z₀)) =
        (treeCyclePerm ec T z₀ e)⁻¹
      have hψe : ψ (GraphOfGroups.π₁Tree.edge T.darts e) = wtH e :=
        GraphOfGroups.π₁Tree.lift_edge _ _ _ _ _ e
      rw [hψe]
      by_cases he : e ∈ T.darts
      · simp only [wtH, dite_eq_left he, Subgroup.coe_one,
          treeCyclePerm_eq_one_of_mem_darts ec T z₀ he, inv_one]
      · simp only [wtH, dite_eq_right he]
    rintro _ ⟨p, rfl⟩
    let q := T.pathGroupEquivTreePresentation z₀ 𝔸 p
    have hp : (T.pathGroupEquivTreePresentation z₀ 𝔸).symm q = p :=
      (T.pathGroupEquivTreePresentation z₀ 𝔸).symm_apply_apply p
    have hq_eq := DFunLike.congr_fun hagree q
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hp, Subgroup.coe_subtype] at hq_eq
    rw [← hq_eq]
    exact (ψ q).2

/-! ### Covering space monodromy & Theorem 3.2 -/

/-- A homotopy graph embedded in the regular parameter space `B` of a covering map `π : E → B`
whose edge correspondences are certified by path lifting (`\label{sec:homotopy-graph}`,
`Theorem 3.2` `\label{thm:correctness}`). -/
structure CertifiedCoveringGraph {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (π : E → B) (hcov : IsCoveringMap π) (Γ : SerreGraph.{u, w}) where
  /-- Parameter point $z_v \in B$ assigned to each vertex $v \in V(\mathcal{G})$. -/
  param : Γ.V → B
  /-- Continuous path $p_e : [0, 1] \to B$ from $z_{\mathrm{src}(e)}$ to
  $z_{\mathrm{tgt}(e)}$ assigned to each dart $e$. -/
  edgePath : ∀ e : Γ.E, Path (param (Γ.src e)) (param (Γ.tgt e))
  /-- Reversed darts correspond to reversed parameter paths. -/
  edgePath_rev : ∀ e : Γ.E,
    edgePath (Γ.rev e) =
      (edgePath e).symm.cast (congrArg param (Γ.src_rev e).symm)
        (congrArg param (Γ.tgt_rev e))
  /-- Certified bijective edge correspondences between fibers $\pi^{-1}(z_v)$. -/
  ec : EdgeCorrespondences Γ (fun v => ↥(π ⁻¹' {param v}))
  /-- Certification soundness: each edge correspondence $\gamma_e$ agrees with topological
  path lifting along $p_e$. -/
  certified : ∀ (e : Γ.E) (y : ↥(π ⁻¹' {param (Γ.src e)})),
    ec.corr e y = hcov.monodromy (Path.Homotopic.Quotient.mk (edgePath e)) y

/-- Realize any graph path `p : Γ.Path a b` in `CertifiedCoveringGraph` as a topological path
in the parameter space `B`. -/
noncomputable def CertifiedCoveringGraph.toBasePath {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B]
    {π : E → B} {hcov : IsCoveringMap π} {Γ : SerreGraph.{u, w}}
    (cg : CertifiedCoveringGraph π hcov Γ) {a b : Γ.V} (p : Γ.Path a b) :
    Path (cg.param a) (cg.param b) :=
  match p with
  | .nil => Path.refl (cg.param a)
  | .cons p' e =>
    (cg.toBasePath p').trans
      ((cg.edgePath e.1).cast (congrArg cg.param e.2.1.symm) (congrArg cg.param e.2.2.symm))

theorem CertifiedCoveringGraph.pathTransport_eq_monodromy {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] {π : E → B} {hcov : IsCoveringMap π}
    {Γ : SerreGraph.{u, w}} (cg : CertifiedCoveringGraph π hcov Γ) {a b : Γ.V}
    (p : Γ.Path a b) (y : ↥(π ⁻¹' {cg.param a})) :
    pathTransport cg.ec p y =
      hcov.monodromy (Path.Homotopic.Quotient.mk (cg.toBasePath p)) y := by
  induction p with
  | nil =>
    simp [CertifiedCoveringGraph.toBasePath, IsCoveringMap.monodromy_refl]
  | cons p' e ih =>
    obtain ⟨e, rfl, rfl⟩ := e
    simp only [CertifiedCoveringGraph.toBasePath, pathTransport_cons,
      EdgeCorrespondences.dartCorr, Equiv.cast_refl, Equiv.refl_trans, Equiv.trans_refl,
      Equiv.trans_apply, ih, cg.certified e]
    rw [← hcov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans]
    rfl

/-- **Theorem 3.2** (`\label{thm:correctness}`, lines 484–489):
1. Every generator $\sigma_{\mathcal{T}, e}$ output by `CertifiedMonodromyComputation`
   (`Algorithm 5`) is the covering monodromy permutation of
   the closed parameter loop obtained by following the spanning tree to `src e`, traversing
   $p_e$, and returning along the tree.
2. When all $d$ fiber points are discovered ($k = d$), the subgroup generated by the output
   $S$ equals $\mathrm{Mon}_{\mathcal{G}, z_0}$ and is a subgroup of the full
   monodromy group $\mathrm{Mon}_\pi$. -/
theorem certified_monodromy_subgroup_le {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {π : E → B} {hcov : IsCoveringMap π} {Γ : SerreGraph.{u, w}}
    (cg : CertifiedCoveringGraph π hcov Γ) (T : Γ.SpanningTree) (z₀ : Γ.V) :
    (∀ e : Γ.E, ∃ γ : FundamentalGroup B (cg.param z₀),
      treeCyclePerm cg.ec T z₀ e = hcov.monodromyPerm (cg.param z₀) γ) ∧
    Subgroup.closure (spanningTreeGenerators cg.ec T z₀) ≤
      (hcov.monodromyPerm (cg.param z₀)).range := by
  have hloop : ∀ p : SerreGraph.PathGroup Γ z₀,
      monodromyActionHom cg.ec z₀ p ∈ (hcov.monodromyPerm (cg.param z₀)).range := by
    intro p
    refine ⟨(FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cg.toBasePath p.toPath)))⁻¹, ?_⟩
    rw [map_inv]
    apply inv_injective
    rw [inv_inv]
    apply Equiv.ext
    intro y
    exact (cg.pathTransport_eq_monodromy p.toPath y).symm
  refine ⟨fun e => ?_, ?_⟩
  · have hmem := hloop (T.loop z₀ e)⁻¹
    rw [map_inv, monodromyActionHom_loop_eq_inv_treeCyclePerm, inv_inv] at hmem
    obtain ⟨γ, hγ⟩ := hmem
    exact ⟨γ, hγ.symm⟩
  · rw [spanningTreeGenerators_closure_eq]
    rintro _ ⟨p, rfl⟩
    exact hloop p

/-- **Remark 3.3 & Proposition 3.4**: when a homotopy graph tracks an invariant $k$-element subset
$K(v) \subseteq \pi^{-1}(z_v)$ (possibly $k < d$, non-saturated relative to the full fiber), the
generated subgroup $M = \langle S \rangle \le \mathrm{Perm}(K(z_0))$ is the restriction of
a subgroup $H \le \mathrm{Mon}_\pi$ stabilizing $K(z_0)$, so
$\mathrm{gw}(M) \le \mathrm{gw}(H) \le \mathrm{gw}(\mathrm{Mon}_\pi)$. -/
theorem certified_partial_monodromy_galoisWidth_le {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] {π : E → B} {hcov : IsCoveringMap π}
    {Γ : SerreGraph.{u, w}} (cg : CertifiedCoveringGraph π hcov Γ)
    (T : Γ.SpanningTree) (z₀ : Γ.V) [Finite ↥(π ⁻¹' {cg.param z₀})]
    (K : ∀ v : Γ.V, Set ↥(π ⁻¹' {cg.param v}))
    (ecK : EdgeCorrespondences Γ (fun v => ↥(K v)))
    (hagree : ∀ (e : Γ.E) (y : ↥(K (Γ.src e))),
      ((ecK.corr e y : ↥(K (Γ.tgt e))) : ↥(π ⁻¹' {cg.param (Γ.tgt e)})) =
        cg.ec.corr e y.1) :
    let M : Subgroup (Equiv.Perm ↥(K z₀)) :=
      Subgroup.closure (spanningTreeGenerators ecK T z₀)
    ∃ (H : Subgroup (Equiv.Perm ↥(π ⁻¹' {cg.param z₀})))
      (hH_inv : ∀ h ∈ H, ∀ x ∈ K z₀, h x ∈ K z₀),
      H ≤ (hcov.monodromyPerm (cg.param z₀)).range ∧
      M = (restrictPermHom H (K z₀) hH_inv).range ∧
      galoisWidth M ≤ galoisWidth (hcov.monodromyPerm (cg.param z₀)).range := by
  intro M
  have hpath_agree : ∀ {a b : Γ.V} (p : Γ.Path a b) (y : ↥(K a)),
      ((pathTransport ecK p y : ↥(K b)) : ↥(π ⁻¹' {cg.param b})) =
        pathTransport cg.ec p y.1 := by
    intro a b p
    induction p with
    | nil =>
      intro y
      rfl
    | cons p' e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      intro y
      simp only [pathTransport_cons, EdgeCorrespondences.dartCorr, Equiv.cast_refl,
        Equiv.refl_trans, Equiv.trans_refl, Equiv.trans_apply]
      rw [hagree e (pathTransport ecK p' y)]
      congr 1
      exact ih y
  let H : Subgroup (Equiv.Perm ↥(π ⁻¹' {cg.param z₀})) :=
    (monodromyActionHom cg.ec z₀).range
  have hH_le : H ≤ (hcov.monodromyPerm (cg.param z₀)).range := by
    dsimp only [H]
    rw [← spanningTreeGenerators_closure_eq cg.ec T z₀]
    exact (certified_monodromy_subgroup_le cg T z₀).2
  have hH_inv : ∀ h ∈ H, ∀ x ∈ K z₀, h x ∈ K z₀ := by
    rintro _ ⟨p, rfl⟩ x hx
    change (pathTransport cg.ec p.toPath).symm x ∈ K z₀
    rw [← pathTransport_reverse, ← hpath_agree p.toPath.reverse ⟨x, hx⟩]
    exact (pathTransport ecK p.toPath.reverse ⟨x, hx⟩).2
  have hM_eq : M = (restrictPermHom H (K z₀) hH_inv).range := by
    dsimp only [M]
    rw [spanningTreeGenerators_closure_eq]
    ext σ
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨monodromyActionHom cg.ec z₀ p, ⟨p, rfl⟩⟩, ?_⟩
      ext x
      congr 1
      congr 1
      apply (pathTransport ecK p.toPath).injective
      apply Subtype.ext
      rw [hpath_agree p.toPath]
      simp [monodromyActionHom]
    · rintro ⟨⟨_, ⟨p, rfl⟩⟩, rfl⟩
      refine ⟨p, ?_⟩
      ext x
      congr 1
      change ↑((pathTransport ecK p.toPath).symm x) = (pathTransport cg.ec p.toPath).symm ↑x
      simp only [← pathTransport_reverse]
      exact hpath_agree p.toPath.reverse x
  refine ⟨H, hH_inv, hH_le, hM_eq, ?_⟩
  exact (galoisWidth_restrict_le_of_subgroup_invariant hH_le (K z₀) hH_inv hM_eq).2

/-! ### 4-vertex covering illustration from `figure.tex` -/

/-- Darts of the 4-vertex homotopy graph on $V = \{z_0, z_1, z_2, z_3\}$ depicted in
`figure.tex`:
the 6 undirected edges `(0,1)`, `(0,2)`, `(1,2)`, `(2,3)`, `(0,3)`, `(1,3)` oriented in both
directions (`Fin 6 × Bool`). -/
def figureOneEndpoints (i : Fin 6) : Fin 4 × Fin 4 :=
  match i with
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (2, 3)
  | ⟨4, _⟩ => (0, 3)
  | ⟨5, _⟩ => (1, 3)

/-- The 4-vertex Serre multigraph $\mathcal{G}$ from `figure.tex`. -/
def figureOneGraph : SerreGraph where
  V := Fin 4
  E := Fin 6 × Bool
  src e := if e.2 then (figureOneEndpoints e.1).2 else (figureOneEndpoints e.1).1
  rev e := (e.1, !e.2)
  rev_rev e := by
    rcases e with ⟨i, b⟩
    cases b <;> rfl
  rev_ne e := by
    rcases e with ⟨i, b⟩
    cases b <;> simp

/-- Fiber permutations on the 4 sheets (`Fin 4`) along the 6 undirected edges of `figureOneGraph`,
encoding the monodromy correspondences `{(1,2)}`, `{(1,2),(3,2)}`, and `{(2,2)}` annotated in
`figure.tex` (lines 182–185). -/
def figureOneEdgePerm (i : Fin 6) : Equiv.Perm (Fin 4) :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 0 1
  | ⟨2, _⟩ => Equiv.swap 1 2
  | ⟨3, _⟩ => Equiv.swap 2 3
  | ⟨4, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨5, _⟩ => Equiv.swap 1 2

/-- Reversal-compatible edge correspondences on `figureOneGraph` over 4-element fibers. -/
def figureOneCorrespondences : EdgeCorrespondences figureOneGraph (fun _ => Fin 4) where
  corr e := if e.2 then (figureOneEdgePerm e.1).symm else figureOneEdgePerm e.1
  corr_rev e := by
    rcases e with ⟨i, b⟩
    cases b <;> ext x <;> simp [figureOneGraph]

end Papers.arxiv_2603_17288

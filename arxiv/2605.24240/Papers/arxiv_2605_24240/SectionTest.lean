module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernst Althaus, Benjamin Merlin Bumpus,
   James Fairbanks, Emilio Minichiello, Daniel Rosiak, "A Parameterized Algorithm for Testing
   whether the Limit of a Diagram is Empty", arXiv:2605.24240 (v1),
   https://arxiv.org/abs/2605.24240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24240.StructuredCoDecomp

/-!
# Graph-Shaped Diagrams, Section Test Reductions, Counterexamples, and Adversary Bounds

Formalizes Section 4 (`main.tex:839–998`) of Althaus, Bumpus, Fairbanks, Minichiello, and Rosiak
(`arXiv:2605.24240`) under standard Lean axioms, with counterexamples, sharp repairs, and a
query-complexity lower bound:

1. **4-Cycle Counterexample**: `cycle4CoDecomp` over `cycleGraph 4` has 2-element bags and
   `filterDiagram cycle4CoDecomp e ≅ cycle4CoDecomp` for all `e`, yet `InLim cycle4CoDecomp`.
2. **Section Test Diagrams**: `sectionSubdiagram` ($d_\sigma$), `sectionSubdiagramHom`,
   `matchingFamilySectionSubdiagramEquiv`, `inLim_iff_forall_inLim_sectionSubdiagram`,
   `IsIncidentToSet`, `iterFilterDiagram`, `limitIterFilterDiagramIso`, `sectionTestDiagram`
   ($\tau_\sigma$), and `ValidIncidentEdgeOrder`.
3. **Counterexamples**: `twoTrianglesBridgeGraph` (`S = {0, 3}`, `feedbackVertexNum = 2`) and
   `truthTableCounterexampleDiagram` refute unconditional order-invariance and the unconstrained
   truth-table equivalence; `k3CounterexampleDiagram` on `K₃` (`S = Set.univ`) fails for all `es`.
4. **Repaired Truth-Table Reduction & 4-Cycle Example**: `canonicalSectionTestDiagram`,
   `matchingFamilyCanonicalSectionTestEquiv`, `inLim_sectionTestDiagram_iff_sectionSubdiagram`,
   `inLim_iff_forall_matchingFamily_sectionTestDiagram`,
   `inLim_iff_forall_sectionTestDiagram_of_isIndepSet`, and `inLim_cycle4_sectionTestDiagram`.
5. **Adversary Lower Bound on $K_{m,m}$**: `completeBipartiteFin m` (`2 * m` vertices, `m ^ 2`
   edges, `bipartiteFVS m` of size `m - 1`), `queries_ge_sq_of_decides_inLim_bipartite`, and
   `not_exists_const_steps_le_fvs_bound`.

## Main declarations

`cycle4CoDecomp`, `filterDiagramCycle4Iso`, `inLim_cycle4CoDecomp`, `sectionSubdiagram`,
`sectionSubdiagramHom`, `matchingFamilySectionSubdiagramEquiv`, `iterFilterDiagram`,
`limitIterFilterDiagramIso`, `sectionTestDiagram`, `ValidIncidentEdgeOrder`,
`twoTrianglesBridgeGraph`, `truthTableCounterexampleDiagram`, `k3CounterexampleDiagram`,
`canonicalSectionTestDiagram`, `inLim_sectionTestDiagram_iff_sectionSubdiagram`,
`inLim_iff_forall_matchingFamily_sectionTestDiagram`, `completeBipartiteFin`,
`queries_ge_sq_of_decides_inLim_bipartite`, `not_exists_const_steps_le_fvs_bound`.

## Source correspondence

- `\label{eq cycle co-decomp}` (`main.tex:841–863`): `cycle4CoDecomp`, `filterDiagramCycle4Iso`,
  `inLim_cycle4CoDecomp`.
- Section test definition & 4-cycle example (`main.tex:881–960`): `sectionSubdiagram`,
  `iterFilterDiagram`, `sectionTestDiagram`, `ValidIncidentEdgeOrder`,
  `inLim_cycle4_sectionTestDiagram`.
- Order-invariance remark & `\label{lemma: truth table}` (`main.tex:891–893, 962–978`):
  counterexamples, `inLim_sectionTestDiagram_iff_sectionSubdiagram`, and
  `inLim_iff_forall_matchingFamily_sectionTestDiagram`.
- `\label{thm general shape co-decomp}` (`main.tex:980–993`): `completeBipartiteFin`,
  `queries_ge_sq_of_decides_inLim_bipartite`, `not_exists_const_steps_le_fvs_bound`.

## Formalization notes

1. **Remark 4.3 & Lemma 4.5 (`main.tex:891–893, 962–978`)**:
   Incompatible `σ` across an internal edge of `S` makes `sectionTestDiagram` order-dependent and
   refutes the unconstrained equivalence (`not_inLim_sectionTestDiagram_truthTable_crossFirst`,
   `not_inLim_sectionTestDiagram_k3_univ`); restricting `σ` to
   `MatchingFamily (restrictInduceCoDecomp d S)` restores both.
2. **Theorem 4.6 (`main.tex:980–993`)**: On $K_{m,m}$ with $w = 1$ and
   $k = m - 1$, any decision algorithm needs $\ge m^2$ queries
   (`queries_ge_sq_of_decides_inLim_bipartite`), exceeding
   $\mathcal{O}(w^k \cdot w^2 \cdot |V|) = \mathcal{O}(m)$ (`not_exists_const_steps_le_fvs_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u v₂ u₂

private lemma map_end_comm {J C : Type*} [Category J] [Category C] (F G : J ⥤ C)
    (app : ∀ j : J, F.obj j ⟶ G.obj j) {j : J} [Subsingleton (j ⟶ j)] (f : j ⟶ j) :
    F.map f ≫ app j = app j ≫ G.map f := by
  rw [Subsingleton.elim f (𝟙 j), F.map_id, G.map_id, Category.id_comp, Category.comp_id]

private lemma eq_eqToHom_comp_id {C : Type*} [Category C] {X Y : C} (h : X = X) (g : X ⟶ Y) :
    g = eqToHom h ≫ g ≫ 𝟙 Y := by simp

/-! ### Part 1: 4-Cycle Counterexample to Naive Edge Filtering -/
section Cycle4Counterexample
/-- Bottom edge `{0, 1}` of `SimpleGraph.cycleGraph 4`. -/
def cycle4Edge01 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s((0 : Fin 4), 1), by decide⟩
/-- Right vertical edge `{1, 2}` of `SimpleGraph.cycleGraph 4`. -/
def cycle4Edge12 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s((1 : Fin 4), 2), by decide⟩
/-- Top edge `{2, 3}` of `SimpleGraph.cycleGraph 4`. -/
def cycle4Edge23 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s((2 : Fin 4), 3), by decide⟩
/-- Left vertical edge `{3, 0}` of `SimpleGraph.cycleGraph 4`. -/
def cycle4Edge30 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s((3 : Fin 4), 0), by decide⟩
private lemma cycleGraph4_edge_cases (e : (SimpleGraph.cycleGraph 4).edgeSet) :
    e = cycle4Edge01 ∨ e = cycle4Edge12 ∨ e = cycle4Edge23 ∨ e = cycle4Edge30 := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun i j he₀ ↦ ?_) e₀
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (by revert he₀; decide)
    | simp [cycle4Edge01, cycle4Edge12, cycle4Edge23, cycle4Edge30, Subtype.ext_iff, Sym2.eq_swap]
/-- Constant two-element (`Bool`) object assignment on `BarycentricSubdivision (cycleGraph 4)`. -/
def cycle4Obj : (BarycentricSubdivision (SimpleGraph.cycleGraph 4))ᵒᵖ → FintypeCat.{0} :=
  fun _ ↦ FintypeCat.of Bool
/-- Structured co-decomposition over `SimpleGraph.cycleGraph 4` in `FintypeCat.{0}` whose incidence
maps are all bijections (`Bool.not` at endpoint `1` of `{0, 1}` and identity elsewhere). -/
def cycle4CoDecomp : StructuredCoDecomp (SimpleGraph.cycleGraph 4) FintypeCat.{0} :=
  mkStructuredCoDecomp cycle4Obj fun e v _ ↦
    if (e : Sym2 (Fin 4)) = s(0, 1) ∧ v = 1 then FintypeCat.homMk Bool.not else 𝟙 _
@[simp] theorem nat_card_cycle4CoDecomp_obj
    (z : (BarycentricSubdivision (SimpleGraph.cycleGraph 4))ᵒᵖ) :
    Nat.card (cycle4CoDecomp.obj z) = 2 := by change Nat.card Bool = 2; simp
theorem nonempty_cycle4CoDecomp_obj (z : (BarycentricSubdivision (SimpleGraph.cycleGraph 4))ᵒᵖ) :
    Nonempty (cycle4CoDecomp.obj z) := ⟨(false : Bool)⟩
private lemma surjective_cycle4CoDecomp_map_incHom (e : (SimpleGraph.cycleGraph 4).edgeSet)
    (v : Fin 4) (hv : v ∈ (e : Sym2 (Fin 4))) :
    Function.Surjective (cycle4CoDecomp.map (incHom e v hv).op) := by
  change Function.Surjective
    ((if (e : Sym2 (Fin 4)) = s(0, 1) ∧ v = 1 then FintypeCat.homMk Bool.not
      else 𝟙 (FintypeCat.of Bool)) : FintypeCat.of Bool ⟶ FintypeCat.of Bool)
  split_ifs <;> [exact fun b ↦ ⟨!b, Bool.not_not b⟩; exact fun b ↦ ⟨b, rfl⟩]
theorem bijective_filterDiagramHom_cycle4CoDecomp (e : (SimpleGraph.cycleGraph 4).edgeSet)
    (z : (BarycentricSubdivision (SimpleGraph.cycleGraph 4))ᵒᵖ) :
    Function.Bijective ((filterDiagramHom cycle4CoDecomp e).app z) := by
  refine ⟨(mono_fintypeCat_iff_injective _).mp
    (instMonoFilterDiagramHomApp cycle4CoDecomp e z), Set.range_eq_univ.mp ?_⟩
  by_cases hz : IsEdgeCospanObj e z.unop
  · obtain ⟨e₀, he₀⟩ := e
    refine Sym2.ind (fun x y (he₀ : s(x, y) ∈ (SimpleGraph.cycleGraph 4).edgeSet)
        (hz : IsEdgeCospanObj ⟨s(x, y), he₀⟩ z.unop) ↦ ?_) e₀ he₀ hz
    let edgeXY : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s(x, y), he₀⟩
    rcases z with ⟨v | e'⟩
    · rcases Sym2.mem_iff.mp (hz : v ∈ s(x, y)) with rfl | rfl
      · rw [range_filterDiagramHom_app_vert_left cycle4CoDecomp edgeXY rfl]
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨b, hb⟩ := surjective_cycle4CoDecomp_map_incHom edgeXY y (Sym2.mem_mk_right v y)
          (cycle4CoDecomp.map (incHom edgeXY v (Sym2.mem_mk_left v y)).op a)
        exact ⟨b, hb.symm⟩
      · rw [range_filterDiagramHom_app_vert_right cycle4CoDecomp edgeXY rfl]
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact surjective_cycle4CoDecomp_map_incHom edgeXY x (Sym2.mem_mk_left x v) _
    · cases (hz : e' = edgeXY); rw [range_filterDiagramHom_app_edge cycle4CoDecomp edgeXY rfl]
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨a, ha⟩ := surjective_cycle4CoDecomp_map_incHom edgeXY x (Sym2.mem_mk_left x y) c
      obtain ⟨b, hb⟩ := surjective_cycle4CoDecomp_map_incHom edgeXY y (Sym2.mem_mk_right x y) c
      exact ⟨a, b, ha, hb⟩
  · exact range_filterDiagramHom_app_of_not_cospan cycle4CoDecomp e hz
instance instIsIsoFilterDiagramHomCycle4CoDecomp (e : (SimpleGraph.cycleGraph 4).edgeSet) :
    IsIso (filterDiagramHom cycle4CoDecomp e) := by
  have : ∀ z, IsIso ((filterDiagramHom cycle4CoDecomp e).app z) := fun z ↦ by
    have : IsRegularEpi ((filterDiagramHom cycle4CoDecomp e).app z) :=
      (isRegularEpi_fintypeCat_iff_surjective _).mpr
        (bijective_filterDiagramHom_cycle4CoDecomp e z).2
    exact isIso_of_isRegularEpi_of_mono ((filterDiagramHom cycle4CoDecomp e).app z)
  exact NatIso.isIso_of_isIso_app (filterDiagramHom cycle4CoDecomp e)
/-- Canonical natural isomorphism `filterDiagram cycle4CoDecomp e ≅ cycle4CoDecomp`. -/
noncomputable def filterDiagramCycle4Iso (e : (SimpleGraph.cycleGraph 4).edgeSet) :
    filterDiagram cycle4CoDecomp e ≅ cycle4CoDecomp := asIso (filterDiagramHom cycle4CoDecomp e)
theorem isEmpty_matchingFamily_cycle4CoDecomp : IsEmpty (MatchingFamily cycle4CoDecomp) := by
  refine ⟨fun a ↦ ?_⟩
  have h01 : (a 0 : Bool) = !(a 1 : Bool) :=
    a.compat cycle4Edge01 (x := 0) (y := 1) (by decide) (by decide)
  have h12 : (a 1 : Bool) = (a 2 : Bool) :=
    a.compat cycle4Edge12 (x := 1) (y := 2) (by decide) (by decide)
  have h23 : (a 2 : Bool) = (a 3 : Bool) :=
    a.compat cycle4Edge23 (x := 2) (y := 3) (by decide) (by decide)
  have h30 : (a 3 : Bool) = (a 0 : Bool) :=
    a.compat cycle4Edge30 (x := 3) (y := 0) (by decide) (by decide)
  have hloop : (a 0 : Bool) = !(a 0 : Bool) :=
    h01.trans (congrArg Bool.not (h12.trans (h23.trans h30)))
  cases hb : (a 0 : Bool) <;> simp [hb] at hloop
theorem inLim_cycle4CoDecomp : InLim cycle4CoDecomp := by
  rw [inLim_fintypeCat_iff_isEmpty_limit]
  exact (limitEquivMatchingFamily cycle4CoDecomp).isEmpty_congr.mpr
    isEmpty_matchingFamily_cycle4CoDecomp
end Cycle4Counterexample

/-! ### Part 2: Section Test Diagrams (`sectionSubdiagram`, `iterFilterDiagram`,
`sectionTestDiagram`) -/
section SectionTestConstruction
variable {V : Type u} {G : SimpleGraph V}
/-- Nodewise monic subobject for `sectionSubdiagram d S σ`, restricting `s ∈ S` to `{σ s}`. -/
noncomputable def sectionNode (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (u : (BarycentricSubdivision G)ᵒᵖ) :
    FilterNode (d.obj u) := by
  classical
  exact match u with
    | op (.vert v) =>
      if hv : v ∈ S then
        { obj := FintypeCat.of { x : d.obj (op (.vert v)) // x = σ ⟨v, hv⟩ }
          ι := FintypeCat.homMk Subtype.val
          mono := (mono_fintypeCat_iff_injective _).mpr Subtype.val_injective }
      else { obj := d.obj (op (.vert v)), ι := 𝟙 (d.obj (op (.vert v))) }
    | op (.edge e) => { obj := d.obj (op (.edge e)), ι := 𝟙 (d.obj (op (.edge e))) }
private lemma sectionNode_vert_pos (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) {v : V} (hv : v ∈ S) :
    sectionNode d S σ (op (.vert v)) =
      { obj := FintypeCat.of { x : d.obj (op (.vert v)) // x = σ ⟨v, hv⟩ }
        ι := FintypeCat.homMk Subtype.val
        mono := (mono_fintypeCat_iff_injective _).mpr Subtype.val_injective } := by
  classical dsimp [sectionNode]; exact dite_of_pos hv _ _
private lemma sectionNode_vert_neg (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) {v : V} (hv : v ∉ S) :
    sectionNode d S σ (op (.vert v)) =
      { obj := d.obj (op (.vert v)), ι := 𝟙 (d.obj (op (.vert v))) } := by
  classical dsimp [sectionNode]; exact dite_of_neg hv _ _
/-- Sub-diagram $d_\sigma$ of `d` restricting each `s ∈ S` to `{σ s}`. -/
noncomputable def sectionSubdiagram (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) : StructuredCoDecomp G FintypeCat.{0} :=
  mkStructuredCoDecomp (fun u ↦ (sectionNode d S σ u).obj) fun e v h ↦
    (sectionNode d S σ (op (.vert v))).ι ≫ d.map (incHom e v h).op
/-- Canonical sub-diagram monomorphism `sectionSubdiagram d S σ ⟶ d`. -/
noncomputable def sectionSubdiagramHom (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) : sectionSubdiagram d S σ ⟶ d where
  app u := (sectionNode d S σ u).ι
  naturality {u w} f := by
    rcases u with ⟨v₁ | e₁⟩ <;> rcases w with ⟨v₂ | e₂⟩
    · have h : v₂ = v₁ := f.unop.le; subst h
      exact map_end_comm (sectionSubdiagram d S σ) d (fun z ↦ (sectionNode d S σ z).ι) f
    · have hv : v₁ ∈ (e₂ : Sym2 V) := f.unop.le
      rw [Subsingleton.elim f (incHom e₂ v₁ hv).op]; exact Category.comp_id _
    · exact False.elim f.unop.le
    · have h : e₂ = e₁ := f.unop.le; subst h
      exact map_end_comm (sectionSubdiagram d S σ) d (fun z ↦ (sectionNode d S σ z).ι) f
instance instMonoSectionSubdiagramHomApp (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (u : (BarycentricSubdivision G)ᵒᵖ) :
    Mono ((sectionSubdiagramHom d S σ).app u) := (sectionNode d S σ u).mono
instance instMonoSectionSubdiagramHom (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) : Mono (sectionSubdiagramHom d S σ) :=
  NatTrans.mono_of_mono_app _
@[simp] theorem range_sectionSubdiagramHom_app_vert_mem (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) {v : V} (hv : v ∈ S) :
    Set.range ((sectionSubdiagramHom d S σ).app (op (.vert v))) = {σ ⟨v, hv⟩} := by
  change Set.range (sectionNode d S σ (op (.vert v))).ι = _
  rw [sectionNode_vert_pos d S σ hv]; ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
@[simp] theorem range_sectionSubdiagramHom_app_vert_notMem (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) {v : V} (hv : v ∉ S) :
    Set.range ((sectionSubdiagramHom d S σ).app (op (.vert v))) = Set.univ := by
  change Set.range (sectionNode d S σ (op (.vert v))).ι = _
  rw [sectionNode_vert_neg d S σ hv]; ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, FintypeCat.id_apply _ y⟩⟩
@[simp] theorem range_sectionSubdiagramHom_app_edge (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) (e : G.edgeSet) :
    Set.range ((sectionSubdiagramHom d S σ).app (op (.edge e))) = Set.univ := by
  ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, FintypeCat.id_apply _ y⟩⟩
lemma exists_sectionSubdiagramHom_vert_eq (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (a : { a : MatchingFamily d // ∀ s : S, a s.1 = σ s })
    (v : V) : ∃ z : (sectionSubdiagram d S σ).obj (op (.vert v)),
      (sectionSubdiagramHom d S σ).app (op (.vert v)) z = a.1 v := by
  classical change a.1 v ∈ Set.range ((sectionSubdiagramHom d S σ).app (op (.vert v)))
  by_cases hv : v ∈ S
  · rw [range_sectionSubdiagramHom_app_vert_mem d S σ hv, Set.mem_singleton_iff]; exact a.2 ⟨v, hv⟩
  · rw [range_sectionSubdiagramHom_app_vert_notMem d S σ hv]; exact Set.mem_univ _
/-- Equivalence identifying global matching families of `sectionSubdiagram d S σ` with matching
families of `d` extending `σ` on `S`. -/
noncomputable def matchingFamilySectionSubdiagramEquiv (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    MatchingFamily (sectionSubdiagram d S σ) ≃
      { a : MatchingFamily d // ∀ s : S, a s.1 = σ s } where
  toFun a' := ⟨⟨fun v ↦ (sectionSubdiagramHom d S σ).app (op (.vert v)) (a' v), fun e x y hx hy ↦ by
    have hc := congrArg ((sectionSubdiagramHom d S σ).app (op (.edge e))) (a'.compat e hx hy)
    have hnx := congrArg (· (a' x)) ((sectionSubdiagramHom d S σ).naturality (incHom e x hx).op)
    have hny := congrArg (· (a' y)) ((sectionSubdiagramHom d S σ).naturality (incHom e y hy).op)
    simp only [FintypeCat.comp_apply] at hnx hny; exact hnx.symm.trans (hc.trans hny)⟩, fun s ↦ by
    have hmem : (sectionSubdiagramHom d S σ).app (op (.vert s.1)) (a' s.1) ∈
        Set.range ((sectionSubdiagramHom d S σ).app (op (.vert s.1))) := ⟨a' s.1, rfl⟩
    rwa [range_sectionSubdiagramHom_app_vert_mem d S σ s.2, Set.mem_singleton_iff] at hmem⟩
  invFun a := ⟨fun v ↦ (exists_sectionSubdiagramHom_vert_eq d S σ a v).choose, fun e x y hx hy ↦ by
    refine (mono_fintypeCat_iff_injective _).mp
      (instMonoSectionSubdiagramHomApp d S σ (op (.edge e))) ?_
    have hnx := congrArg (· (exists_sectionSubdiagramHom_vert_eq d S σ a x).choose)
      ((sectionSubdiagramHom d S σ).naturality (incHom e x hx).op)
    have hny := congrArg (· (exists_sectionSubdiagramHom_vert_eq d S σ a y).choose)
      ((sectionSubdiagramHom d S σ).naturality (incHom e y hy).op)
    simp only [FintypeCat.comp_apply] at hnx hny
    rw [hnx, hny, (exists_sectionSubdiagramHom_vert_eq d S σ a x).choose_spec,
      (exists_sectionSubdiagramHom_vert_eq d S σ a y).choose_spec]
    exact a.1.compat e hx hy⟩
  left_inv a' := by
    ext v; exact (mono_fintypeCat_iff_injective _).mp
      (instMonoSectionSubdiagramHomApp d S σ (op (.vert v)))
      (exists_sectionSubdiagramHom_vert_eq d S σ _ v).choose_spec
  right_inv a := by ext v; exact (exists_sectionSubdiagramHom_vert_eq d S σ a v).choose_spec
private lemma sigma_mk_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α} (h : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : h ▸ b₁ = b₂) : (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  subst h; subst hb; rfl
/-- Partition equivalence decomposing `MatchingFamily d` over all `σ : ∀ s : S, d(s)`. -/
noncomputable def sigmaMatchingFamilySectionSubdiagramEquiv
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) :
    (Σ σ : (∀ s : S, d.obj (op (.vert s.1))), MatchingFamily (sectionSubdiagram d S σ)) ≃
      MatchingFamily d where
  toFun p := (matchingFamilySectionSubdiagramEquiv d S p.1 p.2).1
  invFun a := ⟨fun s ↦ a s.1,
    (matchingFamilySectionSubdiagramEquiv d S (fun s ↦ a s.1)).symm ⟨a, fun _ ↦ rfl⟩⟩
  left_inv := fun ⟨σ, a'⟩ ↦ by
    let a := (matchingFamilySectionSubdiagramEquiv d S σ a').1
    have hσ : (fun s : S ↦ a s.1) = σ :=
      funext (matchingFamilySectionSubdiagramEquiv d S σ a').2
    refine sigma_mk_eq hσ ?_
    have hEqSub : ∀ {σ₁ σ₂ : ∀ s : S, d.obj (op (.vert s.1))} (h : σ₁ = σ₂)
        (h₁ : ∀ s : S, a s.1 = σ₁ s),
        h ▸ (matchingFamilySectionSubdiagramEquiv d S σ₁).symm ⟨a, h₁⟩ =
          (matchingFamilySectionSubdiagramEquiv d S σ₂).symm
            ⟨a, fun s ↦ (h₁ s).trans (congrFun h s)⟩ := fun h _ ↦ by subst h; rfl
    rw [hEqSub hσ (fun _ ↦ rfl)]
    exact (matchingFamilySectionSubdiagramEquiv d S σ).symm_apply_apply a'
  right_inv a := by
    ext v; exact congrArg (fun b : MatchingFamily d ↦ b v) (congrArg Subtype.val
      ((matchingFamilySectionSubdiagramEquiv d S (fun s ↦ a s.1)).apply_symm_apply
        ⟨a, fun _ ↦ rfl⟩))
theorem inLim_iff_forall_inLim_sectionSubdiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) :
    InLim d ↔ ∀ σ : (∀ s : S, d.obj (op (.vert s.1))), InLim (sectionSubdiagram d S σ) := by
  simp only [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
  rw [← (sigmaMatchingFamilySectionSubdiagramEquiv d S).isEmpty_congr]
  exact ⟨fun h σ ↦ ⟨fun a' ↦ h.false ⟨σ, a'⟩⟩, fun h ↦ ⟨fun ⟨σ, a'⟩ ↦ (h σ).false a'⟩⟩
theorem maxVertexCard_sectionSubdiagram_le [Finite V] (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    maxVertexCard (sectionSubdiagram d S σ) ≤ maxVertexCard d :=
  (maxVertexCard_le_iff _ _).mpr fun x ↦
    (Nat.card_le_card_of_injective _ ((mono_fintypeCat_iff_injective _).mp
      (instMonoSectionSubdiagramHomApp d S σ (op (.vert x))))).trans
      (nat_card_vert_le_maxVertexCard d x)
/-- An edge `e : G.edgeSet` is incident to `S : Set V` when some `s ∈ S` lies in `e`. -/
def IsIncidentToSet (S : Set V) (e : G.edgeSet) : Prop := ∃ s ∈ S, s ∈ (e : Sym2 V)
lemma isIncidentToSet_def (S : Set V) (e : G.edgeSet) :
    IsIncidentToSet S e = ∃ s ∈ S, s ∈ (e : Sym2 V) := rfl
@[simp, grind =] theorem isIncidentToSet_iff {S : Set V} {e : G.edgeSet} :
    IsIncidentToSet S e ↔ ∃ s ∈ S, s ∈ (e : Sym2 V) := Iff.rfl
section IterFilter
variable {E : Type u₂} [Category.{v₂} E] [Regular E]
/-- Iterated edge filtering along `es : List G.edgeSet` via `List.foldl`. -/
noncomputable def iterFilterDiagram (d₀ : StructuredCoDecomp G E) (es : List G.edgeSet) :
    StructuredCoDecomp G E := es.foldl filterDiagram d₀
@[simp] lemma iterFilterDiagram_nil (d₀ : StructuredCoDecomp G E) : iterFilterDiagram d₀ [] = d₀ :=
  rfl
@[simp] lemma iterFilterDiagram_cons (d₀ : StructuredCoDecomp G E) (e : G.edgeSet)
    (es : List G.edgeSet) :
    iterFilterDiagram d₀ (e :: es) = iterFilterDiagram (filterDiagram d₀ e) es := rfl
lemma iterFilterDiagram_append (d₀ : StructuredCoDecomp G E) (es₁ es₂ : List G.edgeSet) :
    iterFilterDiagram d₀ (es₁ ++ es₂) = iterFilterDiagram (iterFilterDiagram d₀ es₁) es₂ :=
  List.foldl_append
@[simp] lemma iterFilterDiagram_concat (d₀ : StructuredCoDecomp G E) (es : List G.edgeSet)
    (e : G.edgeSet) :
    iterFilterDiagram d₀ (es ++ [e]) = filterDiagram (iterFilterDiagram d₀ es) e :=
  List.foldl_concat filterDiagram d₀ e es
/-- Canonical composite sub-diagram monomorphism `iterFilterDiagram d₀ es ⟶ d₀`. -/
noncomputable def iterFilterDiagramHom (d₀ : StructuredCoDecomp G E) :
    (es : List G.edgeSet) → (iterFilterDiagram d₀ es ⟶ d₀)
  | [] => 𝟙 d₀
  | e :: es => iterFilterDiagramHom (filterDiagram d₀ e) es ≫ filterDiagramHom d₀ e
@[simp] lemma iterFilterDiagramHom_nil (d₀ : StructuredCoDecomp G E) :
    iterFilterDiagramHom d₀ [] = 𝟙 d₀ := rfl
@[simp] lemma iterFilterDiagramHom_cons (d₀ : StructuredCoDecomp G E) (e : G.edgeSet)
    (es : List G.edgeSet) : iterFilterDiagramHom d₀ (e :: es) =
      iterFilterDiagramHom (filterDiagram d₀ e) es ≫ filterDiagramHom d₀ e := rfl
lemma iterFilterDiagramHom_append (d₀ : StructuredCoDecomp G E) (es₁ es₂ : List G.edgeSet) :
    iterFilterDiagramHom d₀ (es₁ ++ es₂) =
      eqToHom (iterFilterDiagram_append d₀ es₁ es₂) ≫
        iterFilterDiagramHom (iterFilterDiagram d₀ es₁) es₂ ≫ iterFilterDiagramHom d₀ es₁ := by
  induction es₁ generalizing d₀ with
  | nil => exact eq_eqToHom_comp_id _ (iterFilterDiagramHom d₀ es₂)
  | cons e es₁ ih =>
    simp only [List.cons_append, iterFilterDiagramHom_cons, iterFilterDiagram_cons, ih]
    simp [Category.assoc]
lemma iterFilterDiagramHom_concat (d₀ : StructuredCoDecomp G E) (es : List G.edgeSet)
    (e : G.edgeSet) : iterFilterDiagramHom d₀ (es ++ [e]) =
      eqToHom (iterFilterDiagram_concat d₀ es e) ≫
        filterDiagramHom (iterFilterDiagram d₀ es) e ≫ iterFilterDiagramHom d₀ es := by
  simpa using iterFilterDiagramHom_append d₀ es [e]
instance instMonoIterFilterDiagramHomApp (d₀ : StructuredCoDecomp G E) (es : List G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) : Mono ((iterFilterDiagramHom d₀ es).app u) := by
  induction es generalizing d₀ with
  | nil => change Mono (𝟙 (d₀.obj u)); infer_instance
  | cons e es ih =>
    change Mono ((iterFilterDiagramHom (filterDiagram d₀ e) es).app u ≫
      (filterDiagramHom d₀ e).app u)
    have : Mono ((iterFilterDiagramHom (filterDiagram d₀ e) es).app u) := ih (filterDiagram d₀ e)
    exact mono_comp _ _
instance instMonoIterFilterDiagramHom (d₀ : StructuredCoDecomp G E) (es : List G.edgeSet) :
    Mono (iterFilterDiagramHom d₀ es) := NatTrans.mono_of_mono_app _
/-- Iterated edge filtering along any list `es` preserves the categorical limit of `d₀`. -/
noncomputable def limitIterFilterDiagramIso [Finite V] (d₀ : StructuredCoDecomp G E) :
    (es : List G.edgeSet) → (limit (iterFilterDiagram d₀ es) ≅ limit d₀)
  | [] => Iso.refl (limit d₀)
  | e :: es => limitIterFilterDiagramIso (filterDiagram d₀ e) es ≪≫ limitFilterDiagramIso d₀ e
@[simp] theorem limitIterFilterDiagramIso_hom [Finite V] (d₀ : StructuredCoDecomp G E)
    (es : List G.edgeSet) :
    (limitIterFilterDiagramIso d₀ es).hom = limMap (iterFilterDiagramHom d₀ es) := by
  induction es generalizing d₀ with
  | nil => exact (lim.map_id d₀).symm
  | cons e es ih =>
    change (limitIterFilterDiagramIso (filterDiagram d₀ e) es).hom ≫
      (limitFilterDiagramIso d₀ e).hom =
      lim.map (iterFilterDiagramHom (filterDiagram d₀ e) es ≫ filterDiagramHom d₀ e)
    rw [ih (filterDiagram d₀ e), lim.map_comp]; rfl
theorem inLim_iterFilterDiagram_iff [Finite V] (d₀ : StructuredCoDecomp G E)
    (es : List G.edgeSet) : InLim (iterFilterDiagram d₀ es) ↔ InLim d₀ :=
  ⟨fun ⟨h⟩ ↦ ⟨h.ofIso (limitIterFilterDiagramIso d₀ es)⟩,
   fun ⟨h⟩ ↦ ⟨h.ofIso (limitIterFilterDiagramIso d₀ es).symm⟩⟩
end IterFilter
theorem maxVertexCard_iterFilterDiagram_le [Finite V] (d₀ : StructuredCoDecomp G FintypeCat.{0})
    (es : List G.edgeSet) : maxVertexCard (iterFilterDiagram d₀ es) ≤ maxVertexCard d₀ := by
  induction es generalizing d₀ with
  | nil => exact le_rfl
  | cons e es ih => exact (ih (filterDiagram d₀ e)).trans (maxVertexCard_filterDiagram_le d₀ e)
/-- Section test diagram $\tau_\sigma$ on `G.induce Sᶜ`. -/
noncomputable def sectionTestDiagram (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) :
    StructuredCoDecomp (G.induce Sᶜ) FintypeCat.{0} :=
  restrictInduceCoDecomp (iterFilterDiagram (sectionSubdiagram d S σ) es) Sᶜ
/-- Duplicate-free enumeration of precisely the edges of `G` incident to `S`. -/
def ValidIncidentEdgeOrder (G : SimpleGraph V) (S : Set V) (es : List G.edgeSet) : Prop :=
  es.Nodup ∧ ∀ e : G.edgeSet, e ∈ es ↔ IsIncidentToSet S e
lemma validIncidentEdgeOrder_def (G : SimpleGraph V) (S : Set V) (es : List G.edgeSet) :
    ValidIncidentEdgeOrder G S es = (es.Nodup ∧ ∀ e : G.edgeSet, e ∈ es ↔ IsIncidentToSet S e) :=
  rfl
@[simp, grind =] theorem validIncidentEdgeOrder_iff {S : Set V} {es : List G.edgeSet} :
    ValidIncidentEdgeOrder G S es ↔ es.Nodup ∧ ∀ e : G.edgeSet, e ∈ es ↔ IsIncidentToSet S e :=
  Iff.rfl
theorem exists_validIncidentEdgeOrder [Finite V] (G : SimpleGraph V) (S : Set V) :
    ∃ es : List G.edgeSet, ValidIncidentEdgeOrder G S es := by
  classical
  have : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let F : Finset G.edgeSet := Finset.univ.filter fun e ↦ IsIncidentToSet S e
  exact ⟨F.toList, F.nodup_toList, fun e ↦ by simp [F]⟩
theorem isForestShaped_sectionTestDiagram (d : StructuredCoDecomp G FintypeCat.{0}) {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) :
    IsForestShaped (sectionTestDiagram d S σ es) := hS
theorem maxVertexCard_sectionTestDiagram_le [Finite V] (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) :
    maxVertexCard (sectionTestDiagram d S σ es) ≤ maxVertexCard d :=
  (maxVertexCard_restrictInduce_le _ _).trans <|
    (maxVertexCard_iterFilterDiagram_le _ _).trans (maxVertexCard_sectionSubdiagram_le d S σ)
end SectionTestConstruction

/-! ### Part 3: Counterexamples to Unconditional Order-Invariance and Unconstrained Lemmas -/
section Counterexamples
/-- Connected 6-vertex graph of two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by `{0, 3}`. -/
def twoTrianglesBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelTwoTrianglesBridgeGraph : DecidableRel twoTrianglesBridgeGraph.Adj :=
  fun u v ↦ by
    change Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))
    infer_instance
theorem connected_twoTrianglesBridgeGraph : twoTrianglesBridgeGraph.Connected := by
  have h0 : ∀ v : Fin 6, twoTrianglesBridgeGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;>
      first
      | exact .rfl
      | exact SimpleGraph.Adj.reachable (by decide)
      | exact (SimpleGraph.Adj.reachable (v := 3) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
private lemma isAcyclic_of_adj_unique {W : Type*} {H : SimpleGraph W}
    (huniq : ∀ a b c : W, H.Adj a b → H.Adj a c → b = c) : H.IsAcyclic := by
  intro u p hp; cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ b _ hab q => cases q with
    | nil => exact hab.ne rfl
    | @cons _ c _ hbc r =>
      cases huniq b u c hab.symm hbc; cases r with
      | nil => have hnodup := hp.edges_nodup; simp [Sym2.eq_swap] at hnodup
      | @cons _ _ _ hcd r' =>
        have htail : b :: u :: r'.support = (SimpleGraph.Walk.cons hab
          (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hcd r'))).support.tail := rfl
        have hnodup := hp.support_nodup; rw [← htail] at hnodup
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 r'.end_mem_support
theorem isFeedbackVertexSet_twoTrianglesBridgeGraph :
    twoTrianglesBridgeGraph.IsFeedbackVertexSet ({0, 3} : Set (Fin 6)) := by
  rw [SimpleGraph.isFeedbackVertexSet_iff]
  have hdec : ∀ a b c : Fin 6, (a ≠ 0 ∧ a ≠ 3) → (b ≠ 0 ∧ b ≠ 3) → (c ≠ 0 ∧ c ≠ 3) →
      twoTrianglesBridgeGraph.Adj a b → twoTrianglesBridgeGraph.Adj a c → b = c := by decide
  refine isAcyclic_of_adj_unique fun ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hac ↦ Subtype.ext ?_
  exact hdec a b c ⟨fun h ↦ ha (Or.inl h), fun h ↦ ha (Or.inr h)⟩
    ⟨fun h ↦ hb (Or.inl h), fun h ↦ hb (Or.inr h)⟩
    ⟨fun h ↦ hc (Or.inl h), fun h ↦ hc (Or.inr h)⟩ hab hac
theorem feedbackVertexNum_twoTrianglesBridgeGraph :
    twoTrianglesBridgeGraph.feedbackVertexNum = 2 := by
  refine le_antisymm (Set.encard_pair (by decide : (0 : Fin 6) ≠ 3) ▸
    isFeedbackVertexSet_twoTrianglesBridgeGraph.feedbackVertexNum_le) ?_
  obtain ⟨T, hT_card, hT⟩ := twoTrianglesBridgeGraph.feedbackVertexNum_exists; rw [← hT_card]
  have hc₁ : (SimpleGraph.Walk.cons (v := (1 : Fin 6)) (by decide)
      (SimpleGraph.Walk.cons (v := 2) (by decide)
        (SimpleGraph.Walk.cons (v := 0) (by decide) SimpleGraph.Walk.nil)) :
        twoTrianglesBridgeGraph.Walk 0 0).IsCycle := ⟨⟨⟨by decide⟩, nofun⟩, by decide⟩
  have hc₂ : (SimpleGraph.Walk.cons (v := (4 : Fin 6)) (by decide)
      (SimpleGraph.Walk.cons (v := 5) (by decide)
        (SimpleGraph.Walk.cons (v := 3) (by decide) SimpleGraph.Walk.nil)) :
        twoTrianglesBridgeGraph.Walk 3 3).IsCycle := ⟨⟨⟨by decide⟩, nofun⟩, by decide⟩
  obtain ⟨u, hu_supp, huT⟩ := (isFeedbackVertexSet_iff_forall_isCycle_inter.mp hT) 0 _ hc₁
  obtain ⟨v, hv_supp, hvT⟩ := (isFeedbackVertexSet_iff_forall_isCycle_inter.mp hT) 3 _ hc₂
  have hu_lt : u.val < 3 := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hu_supp
    rcases hu_supp with rfl | rfl | rfl | rfl <;> decide
  have hv_ge : 3 ≤ v.val := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hv_supp
    rcases hv_supp with rfl | rfl | rfl | rfl <;> decide
  have huv : u ≠ v := fun h ↦ by subst h; omega
  calc (2 : ℕ∞) = ({u, v} : Set (Fin 6)).encard := (Set.encard_pair huv).symm
    _ ≤ T.encard := Set.encard_le_encard fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
/-- Bridge edge `{0, 3}` of `twoTrianglesBridgeGraph`. -/
def bridgeEdge03 : twoTrianglesBridgeGraph.edgeSet := ⟨s(0, 3), by decide⟩
/-- Edge `{0, 1}` of `twoTrianglesBridgeGraph`. -/
def bridgeGraphEdge01 : twoTrianglesBridgeGraph.edgeSet := ⟨s(0, 1), by decide⟩
/-- Edge `{0, 2}` of `twoTrianglesBridgeGraph`. -/
def bridgeGraphEdge02 : twoTrianglesBridgeGraph.edgeSet := ⟨s(0, 2), by decide⟩
/-- Edge `{3, 4}` of `twoTrianglesBridgeGraph`. -/
def bridgeGraphEdge34 : twoTrianglesBridgeGraph.edgeSet := ⟨s(3, 4), by decide⟩
/-- Edge `{3, 5}` of `twoTrianglesBridgeGraph`. -/
def bridgeGraphEdge35 : twoTrianglesBridgeGraph.edgeSet := ⟨s(3, 5), by decide⟩
/-- Object map for `truthTableCounterexampleDiagram`: `Bool` on `{0, 3}` and `PUnit` elsewhere. -/
def truthTableCounterexampleObj :
    (BarycentricSubdivision twoTrianglesBridgeGraph)ᵒᵖ → FintypeCat.{0}
  | op (.vert _) => FintypeCat.of PUnit
  | op (.edge e) => if e = bridgeEdge03 then FintypeCat.of Bool else FintypeCat.of PUnit
/-- Counterexample diagram on `twoTrianglesBridgeGraph` with `0 ↦ false`, `3 ↦ true` on `{0, 3}`. -/
def truthTableCounterexampleDiagram : StructuredCoDecomp twoTrianglesBridgeGraph FintypeCat.{0} :=
  mkStructuredCoDecomp truthTableCounterexampleObj fun e v _ ↦
    if he : e = bridgeEdge03 then
      FintypeCat.homMk (X := FintypeCat.of PUnit) (Y := FintypeCat.of Bool)
        (fun _ ↦ decide (v = 3)) ≫
        eqToHom (by dsimp [truthTableCounterexampleObj]; rw [ite_eq_left_iff.mpr (· he |>.elim)])
    else
      FintypeCat.homMk (X := FintypeCat.of PUnit) (Y := FintypeCat.of PUnit) (fun _ ↦ PUnit.unit) ≫
        eqToHom (by dsimp [truthTableCounterexampleObj]; rw [ite_eq_right_iff.mpr (he · |>.elim)])
theorem inLim_truthTableCounterexampleDiagram : InLim truthTableCounterexampleDiagram := by
  rw [inLim_fintypeCat_iff_isEmpty_limit,
    (limitEquivMatchingFamily truthTableCounterexampleDiagram).isEmpty_congr]
  exact ⟨fun a ↦
    Bool.false_ne_true (a.compat bridgeEdge03 (x := 0) (y := 3) (by decide) (by decide))⟩
/-- Unique section tuple on `({0, 3} : Set (Fin 6))` for `truthTableCounterexampleDiagram`. -/
def truthTableUniqueSection (s : ({0, 3} : Set (Fin 6))) :
    truthTableCounterexampleDiagram.obj (op (.vert s.1)) := PUnit.unit
/-- Incident edge order filtering cross edges before `bridgeEdge03`. -/
def crossFirstIncidentEdges : List twoTrianglesBridgeGraph.edgeSet :=
  [bridgeGraphEdge01, bridgeGraphEdge02, bridgeGraphEdge34, bridgeGraphEdge35, bridgeEdge03]
/-- Incident edge order filtering `bridgeEdge03` before cross edges. -/
def bridgeFirstIncidentEdges : List twoTrianglesBridgeGraph.edgeSet :=
  [bridgeEdge03, bridgeGraphEdge01, bridgeGraphEdge02, bridgeGraphEdge34, bridgeGraphEdge35]
private lemma mem_incident_twoTrianglesBridgeGraph_iff (e : twoTrianglesBridgeGraph.edgeSet) :
    IsIncidentToSet ({0, 3} : Set (Fin 6)) e ↔
      e = bridgeGraphEdge01 ∨ e = bridgeGraphEdge02 ∨ e = bridgeGraphEdge34 ∨
        e = bridgeGraphEdge35 ∨ e = bridgeEdge03 := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  fin_cases u <;> fin_cases v <;>
    first
    | exact False.elim (by revert he₀; decide)
    | (simp only [IsIncidentToSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_iff,
         bridgeGraphEdge01, bridgeGraphEdge02, bridgeGraphEdge34, bridgeGraphEdge35,
         bridgeEdge03, Subtype.ext_iff, Sym2.eq_swap]; decide)
theorem validIncidentEdgeOrder_crossFirstIncidentEdges :
    ValidIncidentEdgeOrder twoTrianglesBridgeGraph ({0, 3} : Set (Fin 6))
      crossFirstIncidentEdges := ⟨by decide, fun e ↦ by
  rw [mem_incident_twoTrianglesBridgeGraph_iff]; simp [crossFirstIncidentEdges]⟩
theorem validIncidentEdgeOrder_bridgeFirstIncidentEdges :
    ValidIncidentEdgeOrder twoTrianglesBridgeGraph ({0, 3} : Set (Fin 6))
      bridgeFirstIncidentEdges := by
  refine ⟨by decide, fun e ↦ ?_⟩; rw [mem_incident_twoTrianglesBridgeGraph_iff]
  simp only [bridgeFirstIncidentEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
private lemma subsingleton_edge_of_ne_bridge
    {d : StructuredCoDecomp twoTrianglesBridgeGraph FintypeCat.{0}}
    (m : d ⟶ truthTableCounterexampleDiagram) [Mono m]
    {e : twoTrianglesBridgeGraph.edgeSet} (he : e ≠ bridgeEdge03) :
    Subsingleton (d.obj (op (.edge e))) := by
  have hob : truthTableCounterexampleDiagram.obj (op (.edge e)) = FintypeCat.of PUnit := by
    change (if e = bridgeEdge03 then FintypeCat.of Bool else FintypeCat.of PUnit) = _
    exact ite_eq_right_iff.mpr fun h ↦ (he h).elim
  have : Subsingleton (truthTableCounterexampleDiagram.obj (op (.edge e))) := by
    rw [hob]; exact inferInstanceAs (Subsingleton PUnit)
  exact ((mono_fintypeCat_iff_injective _).mp (mono_app_of_mono m (op (.edge e)))).subsingleton
private lemma nonempty_filterDiagram_of_nonempty_of_ne_bridge
    {d : StructuredCoDecomp twoTrianglesBridgeGraph FintypeCat.{0}}
    (m : d ⟶ truthTableCounterexampleDiagram) [Mono m]
    (hne : ∀ v : Fin 6, Nonempty (d.obj (op (.vert v))))
    (e : twoTrianglesBridgeGraph.edgeSet) (he : e ≠ bridgeEdge03) (v : Fin 6) :
    Nonempty ((filterDiagram d e).obj (op (.vert v))) := by
  have hsub := subsingleton_edge_of_ne_bridge m he; by_cases hv : IsEdgeCospanObj e (.vert v)
  · obtain ⟨e₀, he₀⟩ := e
    refine Sym2.ind (fun x y (he₀ : s(x, y) ∈ twoTrianglesBridgeGraph.edgeSet)
        (hv : IsEdgeCospanObj ⟨s(x, y), he₀⟩ (.vert v))
        (hsub : Subsingleton (d.obj (op (.edge ⟨s(x, y), he₀⟩)))) ↦ ?_) e₀ he₀ hv hsub
    let exy : twoTrianglesBridgeGraph.edgeSet := ⟨s(x, y), he₀⟩
    obtain ⟨a⟩ := hne x; obtain ⟨b⟩ := hne y
    rcases Sym2.mem_iff.mp (hv : v ∈ s(x, y)) with rfl | rfl
    · obtain ⟨z, _⟩ : a ∈ Set.range ((filterDiagramHom d exy).app (op (.vert v))) := by
        rw [range_filterDiagramHom_app_vert_left d exy rfl]; exact ⟨b, hsub.elim _ _⟩
      exact ⟨z⟩
    · obtain ⟨z, _⟩ : b ∈ Set.range ((filterDiagramHom d exy).app (op (.vert v))) := by
        rw [range_filterDiagramHom_app_vert_right d exy rfl]; exact ⟨a, hsub.elim _ _⟩
      exact ⟨z⟩
  · rw [filterDiagram_obj_of_not_cospan d e hv]; exact hne v
private lemma nonempty_iterFilter_of_forall_ne_bridge
    {d : StructuredCoDecomp twoTrianglesBridgeGraph FintypeCat.{0}}
    (m : d ⟶ truthTableCounterexampleDiagram) [Mono m]
    (hne : ∀ v : Fin 6, Nonempty (d.obj (op (.vert v))))
    (es : List twoTrianglesBridgeGraph.edgeSet) (hes : ∀ e ∈ es, e ≠ bridgeEdge03) :
    ∀ v : Fin 6, Nonempty ((iterFilterDiagram d es).obj (op (.vert v))) := by
  induction es generalizing d with
  | nil => exact hne
  | cons e es ih =>
    exact ih (filterDiagramHom d e ≫ m)
      (nonempty_filterDiagram_of_nonempty_of_ne_bridge m hne e (hes e (List.mem_cons_self ..)))
      fun e' he' ↦ hes e' (List.mem_cons_of_mem e he')
theorem not_inLim_sectionTestDiagram_truthTable_crossFirst :
    ¬ InLim (sectionTestDiagram truthTableCounterexampleDiagram ({0, 3} : Set (Fin 6))
      truthTableUniqueSection crossFirstIncidentEdges) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit,
    (limitEquivMatchingFamily _).isEmpty_congr, not_isEmpty_iff]
  let S : Set (Fin 6) := {0, 3}
  let d₀ := sectionSubdiagram truthTableCounterexampleDiagram S truthTableUniqueSection
  let m₀ := sectionSubdiagramHom truthTableCounterexampleDiagram S truthTableUniqueSection
  have hne₀ : ∀ v : Fin 6, Nonempty (d₀.obj (op (.vert v))) := fun v ↦ by
    by_cases hv : v ∈ S
    · obtain ⟨z, _⟩ : PUnit.unit ∈ Set.range (m₀.app (op (.vert v))) := by
        rw [range_sectionSubdiagramHom_app_vert_mem _ S truthTableUniqueSection hv]; rfl
      exact ⟨z⟩
    · obtain ⟨z, _⟩ : PUnit.unit ∈ Set.range (m₀.app (op (.vert v))) := by
        rw [range_sectionSubdiagramHom_app_vert_notMem _ S truthTableUniqueSection hv]; trivial
      exact ⟨z⟩
  let pre := [bridgeGraphEdge01, bridgeGraphEdge02, bridgeGraphEdge34, bridgeGraphEdge35]
  have hne₄ := nonempty_iterFilter_of_forall_ne_bridge m₀ hne₀ pre (by decide)
  let d₄ := iterFilterDiagram d₀ pre; let d₅ := filterDiagram d₄ bridgeEdge03
  let m₅ := filterDiagramHom d₄ bridgeEdge03 ≫ iterFilterDiagramHom d₀ pre ≫ m₀
  have hne_compl : ∀ t : (Sᶜ : Set (Fin 6)), Nonempty (d₅.obj (op (.vert t.1))) := fun t ↦ by
    have hnot : ¬ IsEdgeCospanObj bridgeEdge03 (.vert t.1) := fun hmem ↦ by
      rcases Sym2.mem_iff.mp (hmem : t.1 ∈ s(0, 3)) with h0 | h3 <;>
        [exact t.2 (Or.inl h0); exact t.2 (Or.inr h3)]
    rw [filterDiagram_obj_of_not_cospan d₄ bridgeEdge03 hnot]; exact hne₄ t.1
  refine ⟨⟨fun t ↦ (hne_compl t).some, fun e_F _ _ _ _ ↦ ?_⟩⟩
  let eG : twoTrianglesBridgeGraph.edgeSet :=
    ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet twoTrianglesBridgeGraph Sᶜ e_F⟩
  have heG_ne : eG ≠ bridgeEdge03 := fun hEq ↦ by
    have h0 : (0 : Fin 6) ∈ (eG : Sym2 (Fin 6)) := by rw [hEq]; exact Sym2.mem_mk_left 0 3
    obtain ⟨t₀, _, ht₀⟩ := Sym2.mem_map.mp h0; exact t₀.2 (Or.inl ht₀)
  exact (subsingleton_edge_of_ne_bridge m₅ heG_ne).elim _ _
theorem inLim_sectionTestDiagram_truthTable_bridgeFirst :
    InLim (sectionTestDiagram truthTableCounterexampleDiagram ({0, 3} : Set (Fin 6))
      truthTableUniqueSection bridgeFirstIncidentEdges) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
  let S : Set (Fin 6) := {0, 3}
  let d₀ := sectionSubdiagram truthTableCounterexampleDiagram S truthTableUniqueSection
  let m₀ := sectionSubdiagramHom truthTableCounterexampleDiagram S truthTableUniqueSection
  let d₁ := filterDiagram d₀ bridgeEdge03
  have hempty0 : IsEmpty (d₁.obj (op (.vert 0))) := ⟨fun z ↦ by
    obtain ⟨b, hab⟩ : (filterDiagramHom d₀ bridgeEdge03).app (op (.vert 0)) z ∈
        { a | ∃ b, d₀.map (incHom bridgeEdge03 0 (Sym2.mem_mk_left 0 3)).op a =
          d₀.map (incHom bridgeEdge03 3 (Sym2.mem_mk_right 0 3)).op b } := by
      rw [← range_filterDiagramHom_app_vert_left d₀ bridgeEdge03 rfl]; exact ⟨z, rfl⟩
    have hnat0 := congrArg (· ((filterDiagramHom d₀ bridgeEdge03).app (op (.vert 0)) z))
      (m₀.naturality (incHom bridgeEdge03 0 (Sym2.mem_mk_left 0 3)).op)
    have hnat3 := congrArg (· b) (m₀.naturality (incHom bridgeEdge03 3 (Sym2.mem_mk_right 0 3)).op)
    simp only [FintypeCat.comp_apply] at hnat0 hnat3
    rw [hab] at hnat0; exact Bool.false_ne_true (hnat0.symm.trans hnat3)⟩
  let d₂ := filterDiagram d₁ bridgeGraphEdge01
  have hempty1 : IsEmpty (d₂.obj (op (.vert 1))) := ⟨fun z ↦ by
    have hz : (filterDiagramHom d₁ bridgeGraphEdge01).app (op (.vert 1)) z ∈
        Set.range ((filterDiagramHom d₁ bridgeGraphEdge01).app (op (.vert 1))) := ⟨z, rfl⟩
    rw [range_filterDiagramHom_app_vert_right d₁ bridgeGraphEdge01 rfl] at hz
    obtain ⟨a, _⟩ := hz; exact hempty0.false a⟩
  let rest := [bridgeGraphEdge02, bridgeGraphEdge34, bridgeGraphEdge35]
  exact ⟨fun a ↦
    hempty1.false ((iterFilterDiagramHom d₂ rest).app (op (.vert 1)) (a ⟨1, by decide⟩))⟩
theorem truthTable_unconstrained_equivalence_counterexample :
    InLim truthTableCounterexampleDiagram ∧ ¬ (∀ σ : (∀ s : ({0, 3} : Set (Fin 6)),
        truthTableCounterexampleDiagram.obj (op (.vert s.1))),
      InLim (sectionTestDiagram truthTableCounterexampleDiagram ({0, 3} : Set (Fin 6))
        σ crossFirstIncidentEdges)) :=
  ⟨inLim_truthTableCounterexampleDiagram, fun h ↦
    not_inLim_sectionTestDiagram_truthTable_crossFirst (h truthTableUniqueSection)⟩
theorem connected_completeGraph_fin3 : (SimpleGraph.completeGraph (Fin 3)).Connected :=
  ⟨fun u v ↦ if h : u = v then h ▸ .rfl else SimpleGraph.Adj.reachable h⟩
/-- Edge `{0, 1}` of `SimpleGraph.completeGraph (Fin 3)`. -/
def k3Edge01 : (SimpleGraph.completeGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
/-- Object map for `k3CounterexampleDiagram` on `SimpleGraph.completeGraph (Fin 3)`. -/
def k3CounterexampleObj :
    (BarycentricSubdivision (SimpleGraph.completeGraph (Fin 3)))ᵒᵖ → FintypeCat.{0}
  | op (.vert _) => FintypeCat.of PUnit
  | op (.edge e) => if e = k3Edge01 then FintypeCat.of Bool else FintypeCat.of PUnit
/-- Structured co-decomposition on `SimpleGraph.completeGraph (Fin 3)` with mismatch on `{0, 1}`. -/
def k3CounterexampleDiagram :
    StructuredCoDecomp (SimpleGraph.completeGraph (Fin 3)) FintypeCat.{0} :=
  mkStructuredCoDecomp k3CounterexampleObj fun e v _ ↦
    if he : e = k3Edge01 then
      FintypeCat.homMk (X := FintypeCat.of PUnit) (Y := FintypeCat.of Bool)
        (fun _ ↦ decide (v = 1)) ≫
        eqToHom (by dsimp [k3CounterexampleObj]; rw [ite_eq_left_iff.mpr (· he |>.elim)])
    else
      FintypeCat.homMk (X := FintypeCat.of PUnit) (Y := FintypeCat.of PUnit) (fun _ ↦ PUnit.unit) ≫
        eqToHom (by dsimp [k3CounterexampleObj]; rw [ite_eq_right_iff.mpr (he · |>.elim)])
theorem inLim_k3CounterexampleDiagram : InLim k3CounterexampleDiagram := by
  rw [inLim_fintypeCat_iff_isEmpty_limit,
    (limitEquivMatchingFamily k3CounterexampleDiagram).isEmpty_congr]
  exact ⟨fun a ↦ Bool.false_ne_true (a.compat k3Edge01 (x := 0) (y := 1) (by decide) (by decide))⟩
theorem not_inLim_sectionTestDiagram_k3_univ
    (σ : ∀ s : (Set.univ : Set (Fin 3)), k3CounterexampleDiagram.obj (op (.vert s.1)))
    (es : List (SimpleGraph.completeGraph (Fin 3)).edgeSet) :
    ¬ InLim (sectionTestDiagram k3CounterexampleDiagram Set.univ σ es) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr,
    not_isEmpty_iff]
  have : IsEmpty ((Set.univ : Set (Fin 3))ᶜ : Set (Fin 3)) := by simp
  exact ⟨⟨isEmptyElim, fun _ x _ _ _ ↦ False.elim (isEmptyElim x)⟩⟩
end Counterexamples

/-! ### Part 4: Canonical Section Test Diagrams, Repaired Truth-Table Lemma, & 4-Cycle Example -/
section RepairedTruthTable
variable {V : Type u} {G : SimpleGraph V}
/-- Cross-compatibility of `b : d(t)` with `σ` across all edges connecting `t` to `S`. -/
def IsCrossCompatible (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (t : V) (b : d.obj (op (.vert t))) : Prop :=
  ∀ (s : S) (e : G.edgeSet) (hs : s.1 ∈ (e : Sym2 V)) (ht : t ∈ (e : Sym2 V)),
    d.map (incHom e t ht).op b = d.map (incHom e s.1 hs).op (σ s)
lemma isCrossCompatible_def (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (t : V) (b : d.obj (op (.vert t))) :
    IsCrossCompatible d S σ t b =
      ∀ (s : S) (e : G.edgeSet) (hs : s.1 ∈ (e : Sym2 V)) (ht : t ∈ (e : Sym2 V)),
        d.map (incHom e t ht).op b = d.map (incHom e s.1 hs).op (σ s) := rfl
@[simp, grind =] theorem isCrossCompatible_iff {d : StructuredCoDecomp G FintypeCat.{0}} {S : Set V}
    {σ : ∀ s : S, d.obj (op (.vert s.1))} {t : V} {b : d.obj (op (.vert t))} :
    IsCrossCompatible d S σ t b ↔
      ∀ (s : S) (e : G.edgeSet) (hs : s.1 ∈ (e : Sym2 V)) (ht : t ∈ (e : Sym2 V)),
        d.map (incHom e t ht).op b = d.map (incHom e s.1 hs).op (σ s) := Iff.rfl
/-- Object map of `canonicalSectionTestDiagram d S σ` on `BarycentricSubdivision (G.induce Sᶜ)`. -/
noncomputable def canonicalSectionTestObj (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ → FintypeCat.{0}
  | op (.vert t) => FintypeCat.of { b : d.obj (op (.vert t.1)) // IsCrossCompatible d S σ t.1 b }
  | op (.edge e_F) =>
    d.obj (op (.edge ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩))
/-- Direct canonical cross-filtered section test diagram on `G.induce Sᶜ`. -/
noncomputable def canonicalSectionTestDiagram (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) : StructuredCoDecomp (G.induce Sᶜ) FintypeCat.{0} :=
  mkStructuredCoDecomp (canonicalSectionTestObj d S σ) fun e_F t ht_e ↦
    FintypeCat.homMk fun b ↦
      d.map (incHom ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩ t.1
        (sym2_mem_map_of_mem Subtype.val ht_e)).op b.1
/-- Component morphisms of `canonicalSectionTestHom`. -/
noncomputable def canonicalSectionTestApp (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    ∀ u : (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ,
      (canonicalSectionTestDiagram d S σ).obj u ⟶ (restrictInduceCoDecomp d Sᶜ).obj u
  | op (.vert _) => FintypeCat.homMk Subtype.val
  | op (.edge _) => 𝟙 _
/-- Canonical monomorphism `canonicalSectionTestDiagram d S σ ⟶ restrictInduceCoDecomp d Sᶜ`. -/
noncomputable def canonicalSectionTestHom (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    canonicalSectionTestDiagram d S σ ⟶ restrictInduceCoDecomp d Sᶜ where
  app := canonicalSectionTestApp d S σ
  naturality {u w} f := by
    rcases u with ⟨v₁ | e₁⟩ <;> rcases w with ⟨v₂ | e₂⟩
    · have h : v₂ = v₁ := f.unop.le; subst h
      exact map_end_comm (canonicalSectionTestDiagram d S σ) (restrictInduceCoDecomp d Sᶜ)
        (canonicalSectionTestApp d S σ) f
    · have hv : v₁ ∈ (e₂ : Sym2 (Sᶜ : Set V)) := f.unop.le
      rw [Subsingleton.elim f (incHom e₂ v₁ hv).op]; exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
    · exact False.elim f.unop.le
    · have h : e₂ = e₁ := f.unop.le; subst h
      exact map_end_comm (canonicalSectionTestDiagram d S σ) (restrictInduceCoDecomp d Sᶜ)
        (canonicalSectionTestApp d S σ) f
private lemma sym2_forall_mem_of_mem_ne {α : Type*} {z : Sym2 α} {x y : α}
    (hx : x ∈ z) (hy : y ∈ z) (hxy : x ≠ y) {P : α → Prop} (hPx : P x) (hPy : P y) :
    ∀ w ∈ z, P w := by
  revert hx hy; refine Sym2.ind (fun a b hx hy w hw ↦ ?_) z
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hPx
    · rcases Sym2.mem_iff.mp hy with rfl | rfl <;> [exact hPy; exact False.elim (hxy rfl)]
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rcases Sym2.mem_iff.mp hy with rfl | rfl <;> [exact False.elim (hxy rfl); exact hPy]
    · exact hPx
private lemma incHom_congr_edge (d : StructuredCoDecomp G FintypeCat.{0}) {e₁ e₂ : G.edgeSet}
    (h : e₁ = e₂) {x y : V} {hx₁ : x ∈ (e₁ : Sym2 V)} {hy₁ : y ∈ (e₁ : Sym2 V)}
    {a : d.obj (op (.vert x))} {b : d.obj (op (.vert y))}
    (hc : d.map (incHom e₁ x hx₁).op a = d.map (incHom e₁ y hy₁).op b)
    {hx₂ : x ∈ (e₂ : Sym2 V)} {hy₂ : y ∈ (e₂ : Sym2 V)} :
    d.map (incHom e₂ x hx₂).op a = d.map (incHom e₂ y hy₂).op b := by subst h; exact hc
theorem matchingFamily_restrictInduce_compat {d : StructuredCoDecomp G FintypeCat.{0}} {S : Set V}
    (σ : MatchingFamily (restrictInduceCoDecomp d S)) (e : G.edgeSet) (s₁ s₂ : S)
    (hs₁ : s₁.1 ∈ (e : Sym2 V)) (hs₂ : s₂.1 ∈ (e : Sym2 V)) :
    d.map (incHom e s₁.1 hs₁).op (σ s₁) = d.map (incHom e s₂.1 hs₂).op (σ s₂) := by
  by_cases hEq : s₁ = s₂
  · subst hEq; rfl
  · have heS : ∀ z ∈ (e : Sym2 V), z ∈ S :=
      sym2_forall_mem_of_mem_ne hs₁ hs₂ (fun h ↦ hEq (Subtype.ext h)) s₁.2 s₂.2
    let e_S : (G.induce S).edgeSet := liftInduceEdge e heS
    let e' : G.edgeSet := ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
    have hc : d.map (incHom e' s₁.1 (sym2_mem_map_of_mem Subtype.val
          (mem_liftInduceEdge e heS hs₁))).op (σ s₁) =
        d.map (incHom e' s₂.1 (sym2_mem_map_of_mem Subtype.val
          (mem_liftInduceEdge e heS hs₂))).op (σ s₂) :=
      σ.compat e_S (mem_liftInduceEdge e heS hs₁) (mem_liftInduceEdge e heS hs₂)
    exact incHom_congr_edge d (Subtype.ext (map_coe_liftInduceEdge e heS)) hc
/-- Restrict a global matching family `a : MatchingFamily d` to `restrictInduceCoDecomp d S`. -/
def restrictMatchingFamilyToInduce {d : StructuredCoDecomp G FintypeCat.{0}} (S : Set V)
    (a : MatchingFamily d) : MatchingFamily (restrictInduceCoDecomp d S) :=
  ⟨fun s ↦ a s.1, fun e_S _ _ hs₁ hs₂ ↦
    a.compat ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
      (sym2_mem_map_of_mem Subtype.val hs₁) (sym2_mem_map_of_mem Subtype.val hs₂)⟩
/-- Auxiliary equivalence for `matchingFamilyCanonicalSectionTestEquiv` parameterized by `hσ`. -/
noncomputable def matchingFamilyCanonicalEquivAux (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (hσ : ∀ (e : G.edgeSet) (s₁ s₂ : S) (hs₁ : s₁.1 ∈ (e : Sym2 V)) (hs₂ : s₂.1 ∈ (e : Sym2 V)),
      d.map (incHom e s₁.1 hs₁).op (σ s₁) = d.map (incHom e s₂.1 hs₂).op (σ s₂)) :
    MatchingFamily (canonicalSectionTestDiagram d S σ) ≃
      MatchingFamily (sectionSubdiagram d S σ) := by
  classical
  refine Equiv.trans ?_ (matchingFamilySectionSubdiagramEquiv d S σ).symm
  exact
    { toFun := fun b ↦
        let val : ∀ v : V, d.obj (op (.vert v)) := fun v ↦
          if hv : v ∈ S then σ ⟨v, hv⟩ else (b ⟨v, hv⟩).1
        ⟨⟨val, fun e x y hx hy ↦ by
          dsimp only [val]; by_cases hxS : x ∈ S
          · rw [dite_of_pos hxS]; by_cases hyS : y ∈ S
            · rw [dite_of_pos hyS]; exact hσ e ⟨x, hxS⟩ ⟨y, hyS⟩ hx hy
            · rw [dite_of_neg hyS]; exact ((b ⟨y, hyS⟩).2 ⟨x, hxS⟩ e hx hy).symm
          · rw [dite_of_neg hxS]; by_cases hyS : y ∈ S
            · rw [dite_of_pos hyS]; exact (b ⟨x, hxS⟩).2 ⟨y, hyS⟩ e hy hx
            · rw [dite_of_neg hyS]; by_cases hxy : x = y
              · subst hxy; rfl
              · have he_compl : ∀ z ∈ (e : Sym2 V), z ∈ Sᶜ :=
                  sym2_forall_mem_of_mem_ne hx hy hxy hxS hyS
                let e_F : (G.induce Sᶜ).edgeSet := liftInduceEdge e he_compl
                let e' : G.edgeSet :=
                  ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩
                have hc : d.map (incHom e' x (sym2_mem_map_of_mem Subtype.val
                      (mem_liftInduceEdge e he_compl hx))).op (b ⟨x, hxS⟩).1 =
                    d.map (incHom e' y (sym2_mem_map_of_mem Subtype.val
                      (mem_liftInduceEdge e he_compl hy))).op (b ⟨y, hyS⟩).1 :=
                  b.compat e_F (mem_liftInduceEdge e he_compl hx)
                    (mem_liftInduceEdge e he_compl hy)
                exact incHom_congr_edge d (Subtype.ext (map_coe_liftInduceEdge e he_compl)) hc⟩,
          fun s ↦ dite_of_pos s.2 _ _⟩
      invFun := fun a ↦
        ⟨fun t ↦ ⟨a.1 t.1, fun s e hs ht ↦
           (a.1.compat e ht hs).trans (congrArg (d.map (incHom e s.1 hs).op) (a.2 s))⟩,
         fun e_F _ _ ht₁ ht₂ ↦
           a.1.compat ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩
             (sym2_mem_map_of_mem Subtype.val ht₁) (sym2_mem_map_of_mem Subtype.val ht₂)⟩
      left_inv := fun b ↦ by ext t; exact Subtype.ext (dite_of_neg t.2 _ _)
      right_inv := fun a ↦ by
        ext v; by_cases hv : v ∈ S
        · change (if h : v ∈ S then σ ⟨v, h⟩ else _) = a.1 v
          rw [dite_of_pos hv]; exact (a.2 ⟨v, hv⟩).symm
        · change (if h : v ∈ S then σ ⟨v, h⟩ else _) = a.1 v; rw [dite_of_neg hv] }
/-- Canonical equivalence between matching families of `canonicalSectionTestDiagram d S σ` and
`sectionSubdiagram d S σ` whenever `σ` is compatible on `G[S]`. -/
noncomputable def matchingFamilyCanonicalSectionTestEquiv (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : MatchingFamily (restrictInduceCoDecomp d S)) :
    MatchingFamily (canonicalSectionTestDiagram d S σ) ≃
      MatchingFamily (sectionSubdiagram d S σ) :=
  matchingFamilyCanonicalEquivAux d S σ (matchingFamily_restrictInduce_compat σ)
theorem inLim_canonicalSectionTestDiagram_iff_sectionSubdiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : MatchingFamily (restrictInduceCoDecomp d S)) :
    InLim (canonicalSectionTestDiagram d S σ) ↔ InLim (sectionSubdiagram d S σ) := by
  simp only [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
  exact (matchingFamilyCanonicalSectionTestEquiv d S σ).isEmpty_congr
private noncomputable def iterSectionIncl (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) :
    iterFilterDiagram (sectionSubdiagram d S σ) es ⟶ d :=
  iterFilterDiagramHom (sectionSubdiagram d S σ) es ≫ sectionSubdiagramHom d S σ
private lemma mono_iterSectionIncl (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) :
    Mono (iterSectionIncl d S σ es) := mono_comp _ _
private lemma range_eqToHom_comp_app {J : Type*} [Category J]
    {F₁ F₂ D : J ⥤ FintypeCat.{0}} (h : F₁ = F₂) (α : F₂ ⟶ D) (j : J) :
    Set.range ((eqToHom h ≫ α).app j) = Set.range (α.app j) := by subst h; simp
private lemma range_iterSectionIncl_nil (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (u : (BarycentricSubdivision G)ᵒᵖ) :
    Set.range ((iterSectionIncl d S σ []).app u) = Set.range ((sectionSubdiagramHom d S σ).app u) :=
  by ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
private lemma range_iterSectionIncl_concat_eq (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) (e : G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) :
    Set.range ((iterSectionIncl d S σ (es ++ [e])).app u) =
      Set.range ((filterDiagramHom (iterFilterDiagram (sectionSubdiagram d S σ) es) e ≫
        iterSectionIncl d S σ es).app u) := by
  have hEq : iterSectionIncl d S σ (es ++ [e]) =
      eqToHom (iterFilterDiagram_concat (sectionSubdiagram d S σ) es e) ≫
        (filterDiagramHom (iterFilterDiagram (sectionSubdiagram d S σ) es) e ≫
          iterSectionIncl d S σ es) := by
    simp only [iterSectionIncl, iterFilterDiagramHom_concat, Category.assoc]
  rw [hEq, range_eqToHom_comp_app]
private lemma range_iterSectionIncl_concat_subset (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) (e : G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) :
    Set.range ((iterSectionIncl d S σ (es ++ [e])).app u) ⊆
      Set.range ((iterSectionIncl d S σ es).app u) := by
  rw [range_iterSectionIncl_concat_eq]; let d₁ := iterFilterDiagram (sectionSubdiagram d S σ) es
  rintro y ⟨x, rfl⟩; simp only [NatTrans.comp_app, FintypeCat.comp_apply]
  exact ⟨(filterDiagramHom d₁ e).app u x, rfl⟩
private lemma range_iterSectionIncl_append_subset (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) (es₁ es₂ : List G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) :
    Set.range ((iterSectionIncl d S σ (es₁ ++ es₂)).app u) ⊆
      Set.range ((iterSectionIncl d S σ es₁).app u) := by
  induction es₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton es₂ e ih =>
    rw [← List.append_assoc]
    exact (range_iterSectionIncl_concat_subset d S σ (es₁ ++ es₂) e u).trans ih
private lemma range_iterSectionIncl_vert_mem_subset (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1))) (es : List G.edgeSet) (s : S) :
    Set.range ((iterSectionIncl d S σ es).app (op (.vert s.1))) ⊆ {σ s} := by
  have h := range_iterSectionIncl_append_subset d S σ [] es (op (.vert s.1))
  rwa [List.nil_append, range_iterSectionIncl_nil,
    range_sectionSubdiagramHom_app_vert_mem d S σ s.2] at h
private lemma mem_range_comp_filterDiagramHom_vert_left
    {d₁ d : StructuredCoDecomp G FintypeCat.{0}} (ι : d₁ ⟶ d) [Mono ι] (e : G.edgeSet) {x y : V}
    (he : (e : Sym2 V) = s(x, y)) (a : d.obj (op (.vert x))) :
    a ∈ Set.range ((filterDiagramHom d₁ e ≫ ι).app (op (.vert x))) ↔
      a ∈ Set.range (ι.app (op (.vert x))) ∧ ∃ b ∈ Set.range (ι.app (op (.vert y))),
        d.map (incHom e x (mem_edge_left_of_eq he)).op a =
          d.map (incHom e y (mem_edge_right_of_eq he)).op b := by
  have hinj_e := (mono_fintypeCat_iff_injective _).mp (mono_app_of_mono ι (op (.edge e)))
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨⟨a₁, ha₁⟩, b, ⟨b₁, hb₁⟩, hab⟩ ↦ ?_⟩
  · simp only [NatTrans.comp_app, FintypeCat.comp_apply] at hz
    obtain ⟨b₁, hb₁⟩ : (filterDiagramHom d₁ e).app (op (.vert x)) z ∈
        { a' | ∃ b', d₁.map (incHom e x (mem_edge_left_of_eq he)).op a' =
          d₁.map (incHom e y (mem_edge_right_of_eq he)).op b' } := by
      rw [← range_filterDiagramHom_app_vert_left d₁ e he]; exact ⟨z, rfl⟩
    refine ⟨⟨_, hz⟩, ι.app (op (.vert y)) b₁, ⟨b₁, rfl⟩, ?_⟩
    have hnx := congrArg (· ((filterDiagramHom d₁ e).app (op (.vert x)) z))
      (ι.naturality (incHom e x (mem_edge_left_of_eq he)).op)
    have hny := congrArg (· b₁) (ι.naturality (incHom e y (mem_edge_right_of_eq he)).op)
    simp only [FintypeCat.comp_apply] at hnx hny; rw [← hz, ← hnx, hb₁, hny]
  · subst ha₁; subst hb₁
    have hnx := congrArg (· a₁) (ι.naturality (incHom e x (mem_edge_left_of_eq he)).op)
    have hny := congrArg (· b₁) (ι.naturality (incHom e y (mem_edge_right_of_eq he)).op)
    simp only [FintypeCat.comp_apply] at hnx hny
    obtain ⟨z, hz⟩ : a₁ ∈ Set.range ((filterDiagramHom d₁ e).app (op (.vert x))) := by
      rw [range_filterDiagramHom_app_vert_left d₁ e he]
      exact ⟨b₁, hinj_e (hnx.trans (hab.trans hny.symm))⟩
    exact ⟨z, congrArg (ι.app (op (.vert x))) hz⟩
private lemma sym2_eq_mk_of_mem_ne {α : Type*} {z : Sym2 α} {x y : α}
    (hx : x ∈ z) (hy : y ∈ z) (hxy : x ≠ y) : z = s(x, y) := by
  revert hx hy; refine Sym2.ind (fun a b hx hy ↦ ?_) z
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
    first | exact False.elim (hxy rfl) | rfl | exact Sym2.eq_swap
private lemma isCrossCompatible_of_mem_range_iterSectionIncl
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    {es : List G.edgeSet} (hes : ∀ e : G.edgeSet, IsIncidentToSet S e → e ∈ es) (t : (Sᶜ : Set V))
    {b : d.obj (op (.vert t.1))}
    (hb : b ∈ Set.range ((iterSectionIncl d S σ es).app (op (.vert t.1)))) :
    IsCrossCompatible d S σ t.1 b := by
  intro s e hs ht
  have he : (e : Sym2 V) = s(t.1, s.1) := sym2_eq_mk_of_mem_ne ht hs (fun h ↦ t.2 (h ▸ s.2))
  obtain ⟨es₁, es₂, rfl⟩ := List.append_of_mem (hes e ⟨s.1, s.2, hs⟩)
  have hEqList : es₁ ++ e :: es₂ = (es₁ ++ [e]) ++ es₂ := by simp
  rw [hEqList] at hb
  have hb₁ := range_iterSectionIncl_append_subset d S σ (es₁ ++ [e]) es₂ (op (.vert t.1)) hb
  rw [range_iterSectionIncl_concat_eq] at hb₁
  have _ : Mono (iterSectionIncl d S σ es₁) := mono_iterSectionIncl d S σ es₁
  obtain ⟨_, b_s, hb_s_mem, hmap⟩ :=
    (mem_range_comp_filterDiagramHom_vert_left (iterSectionIncl d S σ es₁) e he b).mp hb₁
  have hbs_eq : b_s = σ s := range_iterSectionIncl_vert_mem_subset d S σ es₁ s hb_s_mem
  subst hbs_eq; exact hmap
private lemma sym2_exists_other {α : Type*} (z : Sym2 α) {x : α} (hx : x ∈ z) :
    ∃ w : α, z = s(x, w) := by
  revert hx; refine Sym2.ind (fun u v hx ↦ ?_) z
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact ⟨v, rfl⟩; exact ⟨u, Sym2.eq_swap⟩]
private lemma iterSectionIncl_full_invariant (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (hσ : ∀ (e : G.edgeSet) (s₁ s₂ : S) (hs₁ : s₁.1 ∈ (e : Sym2 V)) (hs₂ : s₂.1 ∈ (e : Sym2 V)),
      d.map (incHom e s₁.1 hs₁).op (σ s₁) = d.map (incHom e s₂.1 hs₂).op (σ s₂))
    (hNE : ∀ t : (Sᶜ : Set V), Nonempty { b : d.obj (op (.vert t.1)) //
      IsCrossCompatible d S σ t.1 b })
    {es : List G.edgeSet} (hes_inc : ∀ e ∈ es, IsIncidentToSet S e) :
    (∀ s : S, σ s ∈ Set.range ((iterSectionIncl d S σ es).app (op (.vert s.1)))) ∧
      (∀ (t : (Sᶜ : Set V)) (b : d.obj (op (.vert t.1))), IsCrossCompatible d S σ t.1 b →
        b ∈ Set.range ((iterSectionIncl d S σ es).app (op (.vert t.1)))) ∧
      (∀ e_F : G.edgeSet, ¬ IsIncidentToSet S e_F →
        Set.range ((iterSectionIncl d S σ es).app (op (.edge e_F))) = Set.univ) := by
  induction es using List.reverseRecOn with
  | nil =>
    refine ⟨fun s ↦ ?_, fun t _ _ ↦ ?_, fun e_F _ ↦ ?_⟩
    · rw [range_iterSectionIncl_nil, range_sectionSubdiagramHom_app_vert_mem d S σ s.2]; rfl
    · rw [range_iterSectionIncl_nil, range_sectionSubdiagramHom_app_vert_notMem d S σ t.2]; trivial
    · rw [range_iterSectionIncl_nil, range_sectionSubdiagramHom_app_edge]
  | append_singleton es e ih =>
    obtain ⟨ihS, ihC, ihE⟩ := ih (fun e' he' ↦ hes_inc e' (List.mem_append_left _ he'))
    obtain ⟨s₀, hs₀S, hs₀_e⟩ := hes_inc e (List.mem_append_right _ (List.mem_singleton_self e))
    obtain ⟨w, he_sw⟩ := sym2_exists_other (e : Sym2 V) hs₀_e
    let ι₁ := iterSectionIncl d S σ es; have _ : Mono ι₁ := mono_iterSectionIncl d S σ es
    let d₁ := iterFilterDiagram (sectionSubdiagram d S σ) es
    have hnot_cospan_range : ∀ {z : BarycentricSubdivision G}, ¬ IsEdgeCospanObj e z →
        Set.range ((iterSectionIncl d S σ (es ++ [e])).app (op z)) =
          Set.range (ι₁.app (op z)) := fun {z} hz ↦ by
      rw [range_iterSectionIncl_concat_eq, NatTrans.comp_app]
      change Set.range (ι₁.app (op z) ∘ (filterDiagramHom d₁ e).app (op z)) = _
      rw [Set.range_comp, range_filterDiagramHom_app_of_not_cospan d₁ e hz, Set.image_univ]
    refine ⟨fun s ↦ ?_, fun t b hb ↦ ?_, fun e_F he_F ↦ ?_⟩
    · by_cases hs_cospan : IsEdgeCospanObj e (.vert s.1)
      · rw [range_iterSectionIncl_concat_eq]
        have hs_mem : s.1 ∈ s(s₀, w) := he_sw ▸ (hs_cospan : s.1 ∈ (e : Sym2 V))
        rcases Sym2.mem_iff.mp hs_mem with hs_eq | hw_eq
        · have hs_sub : s = ⟨s₀, hs₀S⟩ := Subtype.ext hs_eq; subst hs_sub
          rw [mem_range_comp_filterDiagramHom_vert_left ι₁ e he_sw]; refine ⟨ihS ⟨s₀, hs₀S⟩, ?_⟩
          by_cases hwS : w ∈ S
          · exact ⟨σ ⟨w, hwS⟩, ihS ⟨w, hwS⟩, hσ e ⟨s₀, hs₀S⟩ ⟨w, hwS⟩
              (mem_edge_left_of_eq he_sw) (mem_edge_right_of_eq he_sw)⟩
          · obtain ⟨⟨b_w, hb_w⟩⟩ := hNE ⟨w, hwS⟩
            exact ⟨b_w, ihC ⟨w, hwS⟩ b_w hb_w,
              (hb_w ⟨s₀, hs₀S⟩ e (mem_edge_left_of_eq he_sw) (mem_edge_right_of_eq he_sw)).symm⟩
        · cases hw_eq.symm
          rw [mem_range_comp_filterDiagramHom_vert_left ι₁ e (he_sw.trans Sym2.eq_swap)]
          exact ⟨ihS s, σ ⟨s₀, hs₀S⟩, ihS ⟨s₀, hs₀S⟩,
            hσ e s ⟨s₀, hs₀S⟩ (mem_edge_right_of_eq he_sw) (mem_edge_left_of_eq he_sw)⟩
      · rw [hnot_cospan_range hs_cospan]; exact ihS s
    · by_cases ht_cospan : IsEdgeCospanObj e (.vert t.1)
      · rw [range_iterSectionIncl_concat_eq]
        have ht_mem : t.1 ∈ s(s₀, w) := he_sw ▸ (ht_cospan : t.1 ∈ (e : Sym2 V))
        rcases Sym2.mem_iff.mp ht_mem with ht_s₀ | ht_w
        · exact False.elim (t.2 (ht_s₀.symm ▸ hs₀S))
        · cases ht_w.symm
          rw [mem_range_comp_filterDiagramHom_vert_left ι₁ e (he_sw.trans Sym2.eq_swap)]
          exact ⟨ihC t b hb, σ ⟨s₀, hs₀S⟩, ihS ⟨s₀, hs₀S⟩,
            hb ⟨s₀, hs₀S⟩ e (mem_edge_left_of_eq he_sw) (mem_edge_right_of_eq he_sw)⟩
      · rw [hnot_cospan_range ht_cospan]; exact ihC t b hb
    · have hne_e : ¬ IsEdgeCospanObj e (.edge e_F) := fun hEq ↦
        he_F ((hEq : e_F = e) ▸ ⟨s₀, hs₀S, hs₀_e⟩)
      rw [hnot_cospan_range hne_e]; exact ihE e_F he_F
private noncomputable def isoOfMonoRangeEq {J : Type*} [Category J]
    {F₁ F₂ D : J ⥤ FintypeCat.{0}} (m₁ : F₁ ⟶ D) (m₂ : F₂ ⟶ D)
    (hinj₁ : ∀ j : J, Function.Injective (m₁.app j))
    (hinj₂ : ∀ j : J, Function.Injective (m₂.app j))
    (hrange : ∀ j : J, Set.range (m₁.app j) = Set.range (m₂.app j)) : F₁ ≅ F₂ := by
  let setEqv : ∀ j : J, Set.range (m₁.app j) ≃ Set.range (m₂.app j) := fun j ↦
    ⟨fun x ↦ ⟨x.1, (hrange j) ▸ x.2⟩, fun x ↦ ⟨x.1, (hrange j).symm ▸ x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqv : ∀ j : J, F₁.obj j ≃ F₂.obj j := fun j ↦
    (Equiv.ofInjective (m₁.app j) (hinj₁ j)).trans <|
      (setEqv j).trans (Equiv.ofInjective (m₂.app j) (hinj₂ j)).symm
  have hcomm : ∀ (j : J) (x : F₁.obj j), m₂.app j (eqv j x) = m₁.app j x := fun j x ↦
    congrArg Subtype.val ((Equiv.ofInjective (m₂.app j) (hinj₂ j)).apply_symm_apply
      ⟨m₁.app j x, (hrange j) ▸ ⟨x, rfl⟩⟩)
  refine NatIso.ofComponents (fun j ↦ FintypeCat.equivEquivIso (eqv j)) fun {j k} f ↦ ?_
  refine FintypeCat.hom_ext _ _ fun x ↦ hinj₂ k ?_
  change m₂.app k (eqv k (F₁.map f x)) = m₂.app k (F₂.map f (eqv j x))
  have hn₁ := congrArg (· x) (m₁.naturality f); have hn₂ := congrArg (· (eqv j x)) (m₂.naturality f)
  simp only [FintypeCat.comp_apply] at hn₁ hn₂; rw [hcomm k, hn₁, ← hcomm j, ← hn₂]
private theorem inLim_sectionTestDiagram_iff_of_compat [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (hσ : ∀ (e : G.edgeSet) (s₁ s₂ : S) (hs₁ : s₁.1 ∈ (e : Sym2 V)) (hs₂ : s₂.1 ∈ (e : Sym2 V)),
      d.map (incHom e s₁.1 hs₁).op (σ s₁) = d.map (incHom e s₂.1 hs₂).op (σ s₂))
    {es : List G.edgeSet} (hes : ValidIncidentEdgeOrder G S es) :
    InLim (sectionTestDiagram d S σ es) ↔ InLim (canonicalSectionTestDiagram d S σ) := by
  by_cases hNE : ∀ t : (Sᶜ : Set V),
      Nonempty { b : d.obj (op (.vert t.1)) // IsCrossCompatible d S σ t.1 b }
  · obtain ⟨_, hC, hE⟩ := iterSectionIncl_full_invariant d S σ hσ hNE fun e he ↦ (hes.2 e).mp he
    have _ : Mono (iterSectionIncl d S σ es) := mono_iterSectionIncl d S σ es
    let m₁ : sectionTestDiagram d S σ es ⟶ restrictInduceCoDecomp d Sᶜ :=
      Functor.whiskerLeft (barycentricInduce G Sᶜ).op (iterSectionIncl d S σ es)
    let m₂ : canonicalSectionTestDiagram d S σ ⟶ restrictInduceCoDecomp d Sᶜ :=
      canonicalSectionTestHom d S σ
    have hm₁_app : ∀ j, m₁.app j =
        (iterSectionIncl d S σ es).app ((barycentricInduce G Sᶜ).op.obj j) := fun _ ↦ rfl
    have hinj₁ : ∀ j, Function.Injective (m₁.app j) := fun j ↦ by
      rw [hm₁_app j]; exact (mono_fintypeCat_iff_injective _).mp
        (mono_app_of_mono (iterSectionIncl d S σ es) ((barycentricInduce G Sᶜ).op.obj j))
    have hinj₂ : ∀ j, Function.Injective (m₂.app j) := by
      rintro ⟨t | e_F⟩
      · exact Subtype.val_injective
      · exact (mono_fintypeCat_iff_injective _).mp
          (by change Mono (𝟙 ((restrictInduceCoDecomp d Sᶜ).obj (op (.edge e_F)))); infer_instance)
    have hrange : ∀ j, Set.range (m₁.app j) = Set.range (m₂.app j) := by
      rintro ⟨t | e_F⟩
      · rw [hm₁_app (op (.vert t))]
        have hr₂ : Set.range (m₂.app (op (.vert t))) =
            { b : d.obj (op (.vert t.1)) | IsCrossCompatible d S σ t.1 b } := by
          ext b; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
        rw [hr₂]; ext b; exact ⟨isCrossCompatible_of_mem_range_iterSectionIncl d S σ
          (fun e he ↦ (hes.2 e).mpr he) t, hC t b⟩
      · rw [hm₁_app (op (.edge e_F))]
        let eG : G.edgeSet := ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩
        have hnot_inc : ¬ IsIncidentToSet S eG := by
          rintro ⟨_, hsS, hs_e⟩; obtain ⟨t, _, rfl⟩ := Sym2.mem_map.mp hs_e; exact t.2 hsS
        have hr₂ : Set.range (m₂.app (op (.edge e_F))) = Set.univ := by
          ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, FintypeCat.id_apply _ y⟩⟩
        rw [hr₂]; exact hE eG hnot_inc
    exact inLim_iff_of_iso (isoOfMonoRangeEq m₁ m₂ hinj₁ hinj₂ hrange)
  · push Not at hNE; obtain ⟨t₀, ht₀⟩ := hNE
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
      exact ⟨fun a ↦ ht₀.false ⟨(a t₀).1, (a t₀).2⟩⟩
    · rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
      exact ⟨fun a ↦ ht₀.false ⟨(iterSectionIncl d S σ es).app (op (.vert t₀.1)) (a t₀),
        isCrossCompatible_of_mem_range_iterSectionIncl d S σ
          (fun e he ↦ (hes.2 e).mpr he) t₀ ⟨a t₀, rfl⟩⟩⟩
theorem inLim_sectionTestDiagram_iff_canonicalSectionTestDiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : MatchingFamily (restrictInduceCoDecomp d S)) {es : List G.edgeSet}
    (hes : ValidIncidentEdgeOrder G S es) :
    InLim (sectionTestDiagram d S σ es) ↔ InLim (canonicalSectionTestDiagram d S σ) :=
  inLim_sectionTestDiagram_iff_of_compat d S σ (matchingFamily_restrictInduce_compat σ) hes
theorem inLim_sectionTestDiagram_iff_sectionSubdiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : MatchingFamily (restrictInduceCoDecomp d S)) {es : List G.edgeSet}
    (hes : ValidIncidentEdgeOrder G S es) :
    InLim (sectionTestDiagram d S σ es) ↔ InLim (sectionSubdiagram d S σ) :=
  (inLim_sectionTestDiagram_iff_canonicalSectionTestDiagram d S σ hes).trans
    (inLim_canonicalSectionTestDiagram_iff_sectionSubdiagram d S σ)
theorem inLim_iff_forall_matchingFamily_canonicalSectionTestDiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) :
    InLim d ↔ ∀ σ : MatchingFamily (restrictInduceCoDecomp d S),
      InLim (canonicalSectionTestDiagram d S σ) := by
  refine ⟨fun h σ ↦ (inLim_canonicalSectionTestDiagram_iff_sectionSubdiagram d S σ).mpr
    ((inLim_iff_forall_inLim_sectionSubdiagram d S).mp h σ), fun h ↦ ?_⟩
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily d).isEmpty_congr]
  refine ⟨fun a ↦ ?_⟩; let σ₀ := restrictMatchingFamilyToInduce S a
  have hsub := (inLim_canonicalSectionTestDiagram_iff_sectionSubdiagram d S σ₀).mp (h σ₀)
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr] at hsub
  exact hsub.false ((matchingFamilySectionSubdiagramEquiv d S σ₀).symm ⟨a, fun _ ↦ rfl⟩)
theorem inLim_iff_forall_matchingFamily_sectionTestDiagram [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    {es : MatchingFamily (restrictInduceCoDecomp d S) → List G.edgeSet}
    (hes : ∀ σ, ValidIncidentEdgeOrder G S (es σ)) :
    InLim d ↔ ∀ σ : MatchingFamily (restrictInduceCoDecomp d S),
      InLim (sectionTestDiagram d S σ (es σ)) := by
  rw [inLim_iff_forall_matchingFamily_canonicalSectionTestDiagram d S]
  exact forall_congr' fun σ ↦
    (inLim_sectionTestDiagram_iff_canonicalSectionTestDiagram d S σ (hes σ)).symm
theorem inLim_iff_forall_sectionTestDiagram_of_isIndepSet [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) {S : Set V} (hIndep : G.induce S = ⊥)
    {es : List G.edgeSet} (hes : ValidIncidentEdgeOrder G S es) :
    InLim d ↔ ∀ σ : (∀ s : S, d.obj (op (.vert s.1))), InLim (sectionTestDiagram d S σ es) := by
  have hNoEdge : ∀ e_S : (G.induce S).edgeSet, False := fun ⟨e₀, he₀⟩ ↦ by
    revert he₀; refine Sym2.ind (fun s₁ s₂ he₀ ↦ ?_) e₀
    have hadj : (G.induce S).Adj s₁ s₂ := (G.induce S).mem_edgeSet.mp he₀
    rw [hIndep] at hadj; exact hadj
  rw [inLim_iff_forall_matchingFamily_sectionTestDiagram d S (es := fun _ ↦ es) (fun _ ↦ hes)]
  exact ⟨fun h σ ↦ h ⟨σ, fun e_S ↦ False.elim (hNoEdge e_S)⟩, fun h σ ↦ h σ⟩
theorem inLim_iff_forall_sectionTestDiagram_of_subsingleton [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) [Subsingleton S]
    {es : List G.edgeSet} (hes : ValidIncidentEdgeOrder G S es) :
    InLim d ↔ ∀ σ : (∀ s : S, d.obj (op (.vert s.1))), InLim (sectionTestDiagram d S σ es) :=
  inLim_iff_forall_sectionTestDiagram_of_isIndepSet d
    (by ext s₁ s₂; exact ⟨fun hadj ↦ hadj.ne (Subsingleton.elim s₁ s₂), False.elim⟩) hes
/-- Section tuple on `{0}` in `SimpleGraph.cycleGraph 4` selecting `b : Bool`. -/
def cycle4SectionTuple (b : Bool) :
    ∀ s : ({0} : Set (Fin 4)), cycle4CoDecomp.obj (op (.vert s.1)) := fun _ ↦ b
/-- Explicit incident edge list `[cycle4Edge01, cycle4Edge30]` for `{0}` in `cycleGraph 4`. -/
def cycle4IncidentEdges : List (SimpleGraph.cycleGraph 4).edgeSet := [cycle4Edge01, cycle4Edge30]
theorem validIncidentEdgeOrder_cycle4IncidentEdges :
    ValidIncidentEdgeOrder (SimpleGraph.cycleGraph 4) ({0} : Set (Fin 4)) cycle4IncidentEdges := by
  refine ⟨by decide, fun e ↦ ?_⟩
  rcases cycleGraph4_edge_cases e with rfl | rfl | rfl | rfl <;>
    (simp only [cycle4IncidentEdges, List.mem_cons, List.not_mem_nil, or_false,
       IsIncidentToSet, Set.mem_singleton_iff, exists_eq_left, cycle4Edge01, cycle4Edge12,
       cycle4Edge23, cycle4Edge30, Sym2.mem_iff]; decide)
theorem inLim_cycle4_sectionTestDiagram (b : Bool)
    {es : List (SimpleGraph.cycleGraph 4).edgeSet}
    (hes : ValidIncidentEdgeOrder (SimpleGraph.cycleGraph 4) ({0} : Set (Fin 4)) es) :
    InLim (sectionTestDiagram cycle4CoDecomp ({0} : Set (Fin 4)) (cycle4SectionTuple b) es) := by
  have : Subsingleton ({0} : Set (Fin 4)) := Set.subsingleton_singleton.coe_sort
  exact (inLim_iff_forall_sectionTestDiagram_of_subsingleton cycle4CoDecomp {0} hes).mp
    inLim_cycle4CoDecomp (cycle4SectionTuple b)
theorem inLim_cycle4_sectionTestDiagram_false_and_true :
    InLim (sectionTestDiagram cycle4CoDecomp ({0} : Set (Fin 4))
        (cycle4SectionTuple false) cycle4IncidentEdges) ∧
      InLim (sectionTestDiagram cycle4CoDecomp ({0} : Set (Fin 4))
        (cycle4SectionTuple true) cycle4IncidentEdges) :=
  ⟨inLim_cycle4_sectionTestDiagram false validIncidentEdgeOrder_cycle4IncidentEdges,
   inLim_cycle4_sectionTestDiagram true validIncidentEdgeOrder_cycle4IncidentEdges⟩
end RepairedTruthTable

/-! ### Part 5: Adversary Query-Complexity Lower Bound on Complete Bipartite Graphs $K_{m,m}$ -/
section BipartiteAdversaryLowerBound
/-- Complete bipartite graph $K_{m,m}$ on `Fin m ⊕ Fin m`. -/
def completeBipartiteFin (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True | .inr _, .inl _ => True
    | .inl _, .inl _ => False | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩
@[simp] lemma completeBipartiteFin_adj_inl_inr (m : ℕ) (i j : Fin m) :
    (completeBipartiteFin m).Adj (.inl i) (.inr j) := trivial
@[simp] lemma completeBipartiteFin_adj_inr_inl (m : ℕ) (i j : Fin m) :
    (completeBipartiteFin m).Adj (.inr i) (.inl j) := trivial
@[simp] lemma not_completeBipartiteFin_adj_inl_inl (m : ℕ) (i j : Fin m) :
    ¬ (completeBipartiteFin m).Adj (.inl i) (.inl j) := id
@[simp] lemma not_completeBipartiteFin_adj_inr_inr (m : ℕ) (i j : Fin m) :
    ¬ (completeBipartiteFin m).Adj (.inr i) (.inr j) := id
instance instDecidableRelCompleteBipartiteFin (m : ℕ) :
    DecidableRel (completeBipartiteFin m).Adj := fun u v ↦ by
  cases u <;> cases v <;> first | exact isTrue trivial | exact isFalse id
private lemma nat_card_completeBipartiteFin_verts (m : ℕ) : Nat.card (Fin m ⊕ Fin m) = 2 * m := by
  rw [Nat.card_sum, Nat.card_fin]; omega
/-- Symmetric lift extracting `some (i, j)` on cross pairs of `Fin m ⊕ Fin m`. -/
def bipartiteSym2ToPair (m : ℕ) : Sym2 (Fin m ⊕ Fin m) → Option (Fin m × Fin m) :=
  Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl i, .inr j => some (i, j) | .inr j, .inl i => some (i, j)
    | .inl _, .inl _ => none | .inr _, .inr _ => none, fun u v ↦ by cases u <;> cases v <;> rfl⟩
lemma bipartiteSym2ToPair_isSome {m : ℕ} (e : (completeBipartiteFin m).edgeSet) :
    (bipartiteSym2ToPair m e.1).isSome = true := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  have hadj : (completeBipartiteFin m).Adj u v := (completeBipartiteFin m).mem_edgeSet.mp he₀
  cases u <;> cases v <;> first | rfl | exact False.elim hadj
/-- Constructive equivalence between `Fin m × Fin m` and `(completeBipartiteFin m).edgeSet`. -/
def completeBipartiteFinEdgeEquiv (m : ℕ) :
    Fin m × Fin m ≃ (completeBipartiteFin m).edgeSet where
  toFun p := ⟨s(.inl p.1, .inr p.2), (completeBipartiteFin m).mem_edgeSet.mpr trivial⟩
  invFun e := (bipartiteSym2ToPair m e.1).get (bipartiteSym2ToPair_isSome e)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨e₀, he₀⟩ ↦ by
    revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
    have hadj : (completeBipartiteFin m).Adj u v := (completeBipartiteFin m).mem_edgeSet.mp he₀
    cases u <;> cases v <;>
      first | exact False.elim hadj | rfl | exact Subtype.ext Sym2.eq_swap
theorem nat_card_completeBipartiteFin_edgeSet (m : ℕ) :
    Nat.card (completeBipartiteFin m).edgeSet = m ^ 2 := by
  rw [Nat.card_congr (completeBipartiteFinEdgeEquiv m).symm, Nat.card_prod, Nat.card_fin, sq]
theorem connected_completeBipartiteFin {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteFin m).Connected := by
  let z : Fin m := ⟨0, by omega⟩
  have hreach : ∀ v : Fin m ⊕ Fin m, (completeBipartiteFin m).Reachable (.inl z) v := by
    rintro (i | j)
    · exact (SimpleGraph.Adj.reachable (completeBipartiteFin_adj_inl_inr m z z)).trans
        (SimpleGraph.Adj.reachable (completeBipartiteFin_adj_inr_inl m z i))
    · exact SimpleGraph.Adj.reachable (completeBipartiteFin_adj_inl_inr m z j)
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl z⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
/-- Canonical `(m - 1)`-element feedback vertex set `{ .inl i | i + 1 < m }`. -/
def bipartiteFVS (m : ℕ) : Set (Fin m ⊕ Fin m) := { v | ∃ i : Fin m, i.val + 1 < m ∧ v = .inl i }
/-- Constructive equivalence `Fin (m - 1) ≃ bipartiteFVS m`. -/
def finSubOneEquivBipartiteFVS (m : ℕ) : Fin (m - 1) ≃ bipartiteFVS m where
  toFun k := ⟨.inl ⟨k.val, by omega⟩, ⟨⟨k.val, by omega⟩, by simp; omega, rfl⟩⟩
  invFun
    | ⟨.inl i, h⟩ => ⟨i.val, by rcases h with ⟨_, _, heq⟩; cases heq; omega⟩
    | ⟨.inr _, h⟩ => False.elim (by rcases h with ⟨_, _, heq⟩; cases heq)
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨_ | _, h⟩
    · rfl
    · rcases h with ⟨_, _, heq⟩; cases heq
theorem nat_card_bipartiteFVS (m : ℕ) : Nat.card (bipartiteFVS m) = m - 1 := by
  rw [Nat.card_congr (finSubOneEquivBipartiteFVS m).symm, Nat.card_fin]
theorem isFeedbackVertexSet_bipartiteFVS (m : ℕ) :
    (completeBipartiteFin m).IsFeedbackVertexSet (bipartiteFVS m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (Fin 0 ⊕ Fin 0) :=
      ⟨fun u _ ↦ by cases u with | inl i => exact i.elim0 | inr j => exact j.elim0⟩
    rw [SimpleGraph.isFeedbackVertexSet_iff]; exact SimpleGraph.IsAcyclic.of_subsingleton
  · let C : Set (Fin m ⊕ Fin m) := Set.range Sum.inl
    let x₀ : Fin m ⊕ Fin m := .inl ⟨m - 1, by omega⟩
    have hC : (completeBipartiteFin m).IsVertexCover C := fun u v hadj ↦ by
      cases u with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr _ => cases v with | inl i => exact Or.inr ⟨i, rfl⟩ | inr _ => exact False.elim hadj
    have hEq : bipartiteFVS m = C \ {x₀} := by
      ext v; simp only [bipartiteFVS, C, x₀, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_range,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩; refine ⟨⟨i, rfl⟩, fun h ↦ ?_⟩
        have hv : i.val = m - 1 := congrArg Fin.val (Sum.inl.inj h); omega
      · rintro ⟨⟨i, rfl⟩, hne⟩
        have hv : i.val ≠ m - 1 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
        have := i.isLt; exact ⟨i, by omega, rfl⟩
    rw [hEq]; exact hC.isFeedbackVertexSet_sdiff_singleton x₀
private lemma sym2_bipartite_ne {m : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin m}
    (h : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    (s(Sum.inl i₁, Sum.inr j₁) : Sym2 (Fin m ⊕ Fin m)) ≠ s(Sum.inl i₂, Sum.inr j₂) := by
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rcases h with hi | hj <;> [exact hi (Sum.inl.inj h1); exact hj (Sum.inr.inj h2)]
  · cases h1
private lemma card_filter_inj_le_encard {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) (T : Set β) [DecidablePred (· ∈ T)] :
    ((Finset.univ.filter fun a ↦ f a ∈ T).card : ℕ∞) ≤ T.encard := by
  let F := Finset.univ.filter fun a ↦ f a ∈ T
  calc (F.card : ℕ∞) = (F : Set α).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
    _ = (f '' (F : Set α)).encard := (hf.encard_image _).symm
    _ ≤ T.encard := Set.encard_le_encard fun _ ⟨_, ha, h⟩ ↦ h ▸ (Finset.mem_filter.mp ha).2
theorem feedbackVertexNum_completeBipartiteFin {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteFin m).feedbackVertexNum = ((m - 1 : ℕ) : ℕ∞) := by
  have hencard : (bipartiteFVS m).encard = ((m - 1 : ℕ) : ℕ∞) := by
    rw [← ENat.card_coe_set_eq, ENat.card_congr (finSubOneEquivBipartiteFVS m).symm,
      ENat.card_eq_coe_natCard, Nat.card_fin]
  refine le_antisymm (hencard ▸ (isFeedbackVertexSet_bipartiteFVS m).feedbackVertexNum_le) ?_
  by_cases hm2 : m = 1
  · subst hm2; simp
  · obtain ⟨T, hT_card, hT⟩ := (completeBipartiteFin m).feedbackVertexNum_exists
    rw [← hT_card]; by_contra hlt; push Not at hlt; classical
    let TL : Finset (Fin m) := Finset.univ.filter fun i ↦ Sum.inl i ∈ T
    let TR : Finset (Fin m) := Finset.univ.filter fun j ↦ Sum.inr j ∈ T
    have hTL_nat : TL.card < m - 1 :=
      Nat.cast_lt.mp ((card_filter_inj_le_encard Sum.inl Sum.inl_injective T).trans_lt hlt)
    have hTR_nat : TR.card < m - 1 :=
      Nat.cast_lt.mp ((card_filter_inj_le_encard Sum.inr Sum.inr_injective T).trans_lt hlt)
    have hTLc : 1 < TLᶜ.card := by
      have : TL.card + TLᶜ.card = m := by rw [Finset.card_add_card_compl]; simp
      omega
    have hTRc : 1 < TRᶜ.card := by
      have : TR.card + TRᶜ.card = m := by rw [Finset.card_add_card_compl]; simp
      omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp hTLc
    obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne⟩ := Finset.one_lt_card.mp hTRc
    let cyc : (completeBipartiteFin m).Walk (.inl i₁) (.inl i₁) :=
      .cons (completeBipartiteFin_adj_inl_inr m i₁ j₁)
        (.cons (completeBipartiteFin_adj_inr_inl m j₁ i₂)
          (.cons (completeBipartiteFin_adj_inl_inr m i₂ j₂)
            (.cons (completeBipartiteFin_adj_inr_inl m j₂ i₁) .nil)))
    have hcyc : cyc.IsCycle := by
      refine ⟨⟨⟨?_⟩, nofun⟩, ?_⟩
      · simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨?_, ?_, fun h ↦ sym2_bipartite_ne (Or.inl hi_ne.symm) (h.trans Sym2.eq_swap)⟩
        · rintro (h | h | h)
          · exact sym2_bipartite_ne (Or.inl hi_ne) (h.trans Sym2.eq_swap)
          · exact sym2_bipartite_ne (Or.inl hi_ne) h
          · exact sym2_bipartite_ne (Or.inr hj_ne) (h.trans Sym2.eq_swap)
        · rintro (h | h)
          · exact sym2_bipartite_ne (Or.inr hj_ne) (Sym2.eq_swap.trans h)
          · exact sym2_bipartite_ne (Or.inl hi_ne.symm)
              ((Sym2.eq_swap.trans h).trans Sym2.eq_swap)
      · simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨?_, ?_, fun h ↦ by cases h⟩
        · rintro (h | h | h) <;> [cases h; exact hj_ne (Sum.inr.inj h); cases h]
        · rintro (h | h) <;> [cases h; exact hi_ne (Sum.inl.inj h).symm]
    obtain ⟨v, hv_supp, hvT⟩ :=
      (isFeedbackVertexSet_iff_forall_isCycle_inter.mp hT) (.inl i₁) cyc hcyc
    simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hv_supp
    rcases hv_supp with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (by simpa [TL] using hi₁ : Sum.inl i₁ ∉ T) hvT
      | exact (by simpa [TR] using hj₁ : Sum.inr j₁ ∉ T) hvT
      | exact (by simpa [TL] using hi₂ : Sum.inl i₂ ∉ T) hvT
      | exact (by simpa [TR] using hj₂ : Sum.inr j₂ ∉ T) hvT
/-- Object assignment on `BarycentricSubdivision (completeBipartiteFin m)` with `PUnit` vertices and
`Bool` edges. -/
def bipartiteUnitObj (m : ℕ) :
    (BarycentricSubdivision (completeBipartiteFin m))ᵒᵖ → FintypeCat.{0}
  | op (.vert _) => FintypeCat.of PUnit | op (.edge _) => FintypeCat.of Bool
theorem maxVertexCard_eq_one_of_bipartiteUnitObj {m : ℕ} (hm : 1 ≤ m)
    {d : StructuredCoDecomp (completeBipartiteFin m) FintypeCat.{0}}
    (hd : d.obj = bipartiteUnitObj m) : maxVertexCard d = 1 := by
  have hcard : ∀ v : Fin m ⊕ Fin m, Nat.card (d.obj (op (.vert v))) = 1 := fun v ↦ by
    have hv : d.obj (op (.vert v)) = FintypeCat.of PUnit := congrFun hd (op (.vert v))
    rw [hv]; change Nat.card PUnit = 1; exact Nat.card_unique
  refine le_antisymm ((maxVertexCard_le_iff d 1).mpr fun v ↦ (hcard v).le) ?_
  have hle := nat_card_vert_le_maxVertexCard d (.inl ⟨0, by omega⟩); rwa [hcard] at hle
/-- All-`false` incidence oracle on `completeBipartiteFin m` for `bipartiteUnitObj m`. -/
def bipartiteFalseOracle (m : ℕ) :
    ∀ q : DiagramQuery (completeBipartiteFin m) (bipartiteUnitObj m),
      DiagramAns (completeBipartiteFin m) (bipartiteUnitObj m) q := fun _ ↦ false
theorem not_inLim_diagramOfOracle_bipartiteFalseOracle (m : ℕ) :
    ¬ InLim (diagramOfOracle (bipartiteUnitObj m) (bipartiteFalseOracle m)) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr,
    not_isEmpty_iff]
  exact ⟨⟨fun _ ↦ PUnit.unit, fun _ _ _ _ _ ↦ rfl⟩⟩
private def bipartiteFlipOracle (m : ℕ) (eStar : (completeBipartiteFin m).edgeSet) :
    ∀ q : DiagramQuery (completeBipartiteFin m) (bipartiteUnitObj m),
      DiagramAns (completeBipartiteFin m) (bipartiteUnitObj m) q :=
  fun q ↦ decide (q.1 = eStar ∧ ∃ i : Fin m, q.2.1.1 = Sum.inl i)
private lemma inLim_diagramOfOracle_bipartiteFlipOracle (m : ℕ)
    (eStar : (completeBipartiteFin m).edgeSet) :
    InLim (diagramOfOracle (bipartiteUnitObj m) (bipartiteFlipOracle m eStar)) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
  refine ⟨fun a ↦ ?_⟩; let p := (completeBipartiteFinEdgeEquiv m).symm eStar
  have heStar : eStar = ⟨s(Sum.inl p.1, Sum.inr p.2),
      (completeBipartiteFin m).mem_edgeSet.mpr trivial⟩ :=
    ((completeBipartiteFinEdgeEquiv m).apply_symm_apply eStar).symm
  have hx : (Sum.inl p.1 : Fin m ⊕ Fin m) ∈ (eStar : Sym2 (Fin m ⊕ Fin m)) :=
    heStar ▸ Sym2.mem_mk_left (Sum.inl p.1) (Sum.inr p.2)
  have hy : (Sum.inr p.2 : Fin m ⊕ Fin m) ∈ (eStar : Sym2 (Fin m ⊕ Fin m)) :=
    heStar ▸ Sym2.mem_mk_right (Sum.inl p.1) (Sum.inr p.2)
  have hc := a.compat eStar hx hy
  have hmapL : (diagramOfOracle (bipartiteUnitObj m) (bipartiteFlipOracle m eStar)).map
      (incHom eStar (Sum.inl p.1) hx).op (a (Sum.inl p.1)) =
      bipartiteFlipOracle m eStar ⟨eStar, ⟨Sum.inl p.1, hx⟩, a (Sum.inl p.1)⟩ := rfl
  have hmapR : (diagramOfOracle (bipartiteUnitObj m) (bipartiteFlipOracle m eStar)).map
      (incHom eStar (Sum.inr p.2) hy).op (a (Sum.inr p.2)) =
      bipartiteFlipOracle m eStar ⟨eStar, ⟨Sum.inr p.2, hy⟩, a (Sum.inr p.2)⟩ := rfl
  rw [hmapL, hmapR] at hc
  have hL : bipartiteFlipOracle m eStar ⟨eStar, ⟨Sum.inl p.1, hx⟩, a (Sum.inl p.1)⟩ = true :=
    decide_eq_true ⟨rfl, ⟨p.1, rfl⟩⟩
  have hR : bipartiteFlipOracle m eStar ⟨eStar, ⟨Sum.inr p.2, hy⟩, a (Sum.inr p.2)⟩ = false :=
    decide_eq_false fun ⟨_, _, h⟩ ↦ by cases h
  rw [hL, hR] at hc; exact Bool.noConfusion hc
private def queriedList {Q : Type*} {A : Q → Type*} {R : Type*} :
    QueryComplexity.OracleAlg Q A R → (∀ q : Q, A q) → List Q
  | .pure _, _ => [] | .step _ next, O => queriedList next O
  | .query q next, O => q :: queriedList (next (O q)) O
private lemma length_queriedList {Q : Type*} {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (queriedList alg O).length = alg.queries O := by
  induction alg with
  | pure _ => rfl | step _ _ ih => exact ih
  | query q _ ih =>
    simp only [queriedList, List.length_cons, QueryComplexity.OracleAlg.queries_query, ih (O q)]
    omega
private lemma run_eq_of_eq_on_queriedList {Q : Type*} {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) {O₁ O₂ : ∀ q : Q, A q}
    (hEq : ∀ q ∈ queriedList alg O₁, O₂ q = O₁ q) : alg.run O₂ = alg.run O₁ := by
  induction alg with
  | pure _ => rfl | step _ _ ih => exact ih hEq
  | query q _ ih =>
    simp only [QueryComplexity.OracleAlg.run_query]; rw [hEq q (List.mem_cons_self ..)]
    exact ih (O₁ q) fun q' hq' ↦ hEq q' (List.mem_cons_of_mem q hq')
theorem queries_ge_sq_of_decides_inLim_bipartite {m : ℕ}
    (alg : QueryComplexity.OracleAlg (DiagramQuery (completeBipartiteFin m) (bipartiteUnitObj m))
      (DiagramAns (completeBipartiteFin m) (bipartiteUnitObj m)) Bool)
    (hAlg : ∀ O, alg.run O = true ↔ InLim (diagramOfOracle (bipartiteUnitObj m) O)) :
    m ^ 2 ≤ alg.queries (bipartiteFalseOracle m) := by
  classical by_contra hlt; push Not at hlt
  let qs := queriedList alg (bipartiteFalseOracle m)
  let es : Finset (completeBipartiteFin m).edgeSet := (qs.map Sigma.fst).toFinset
  have hes_lt : es.card < (Finset.univ : Finset (completeBipartiteFin m).edgeSet).card := by
    have huniv : (Finset.univ : Finset (completeBipartiteFin m).edgeSet).card = m ^ 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, nat_card_completeBipartiteFin_edgeSet]
    have hle : es.card ≤ alg.queries (bipartiteFalseOracle m) :=
      (List.toFinset_card_le _).trans
        ((List.length_map _).trans (length_queriedList alg _)).le
    omega
  obtain ⟨eStar, _, heStar_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hes_lt
  let O₁ := bipartiteFlipOracle m eStar
  have hagrees : ∀ q ∈ qs, O₁ q = bipartiteFalseOracle m q := fun q hq ↦
    decide_eq_false fun ⟨hEq, _⟩ ↦
      heStar_notMem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, hEq⟩))
  have hrun_eq := run_eq_of_eq_on_queriedList alg hagrees
  have hrun₁ := (hAlg O₁).mpr (inLim_diagramOfOracle_bipartiteFlipOracle m eStar)
  have hrun₀ : alg.run (bipartiteFalseOracle m) = false :=
    Bool.eq_false_iff.mpr fun h ↦ not_inLim_diagramOfOracle_bipartiteFalseOracle m ((hAlg _).mp h)
  rw [hrun₁, hrun₀] at hrun_eq; exact Bool.noConfusion hrun_eq
theorem steps_ge_sq_of_decides_inLim_bipartite {m : ℕ}
    (alg : QueryComplexity.OracleAlg (DiagramQuery (completeBipartiteFin m) (bipartiteUnitObj m))
      (DiagramAns (completeBipartiteFin m) (bipartiteUnitObj m)) Bool)
    (hAlg : ∀ O, alg.run O = true ↔ InLim (diagramOfOracle (bipartiteUnitObj m) O)) :
    m ^ 2 ≤ alg.steps (bipartiteFalseOracle m) :=
  (queries_ge_sq_of_decides_inLim_bipartite alg hAlg).trans
    (alg.queries_le_steps (bipartiteFalseOracle m))
theorem not_exists_const_steps_le_fvs_bound :
    ¬ ∃ C : ℕ, ∀ m : ℕ, 2 ≤ m →
      ∃ alg : QueryComplexity.OracleAlg
        (DiagramQuery (completeBipartiteFin m) (bipartiteUnitObj m))
        (DiagramAns (completeBipartiteFin m) (bipartiteUnitObj m)) Bool,
        (∀ O, alg.run O = true ↔ InLim (diagramOfOracle (bipartiteUnitObj m) O)) ∧
          ∀ O, alg.steps O ≤
            C * max 1 (maxVertexCard (diagramOfOracle (bipartiteUnitObj m) O)) ^ (m - 1) *
              max 1 (maxVertexCard (diagramOfOracle (bipartiteUnitObj m) O)) ^ 2 * (2 * m) := by
  rintro ⟨C, hC⟩; let m : ℕ := 2 * C + 2
  obtain ⟨alg, hcorr, hsteps⟩ := hC m (by omega)
  have hlow : m ^ 2 ≤ alg.steps (bipartiteFalseOracle m) :=
    steps_ge_sq_of_decides_inLim_bipartite alg hcorr
  have hw : maxVertexCard (diagramOfOracle (bipartiteUnitObj m) (bipartiteFalseOracle m)) = 1 :=
    maxVertexCard_eq_one_of_bipartiteUnitObj (by omega) rfl
  have hup := hsteps (bipartiteFalseOracle m)
  rw [hw] at hup; simp only [max_self, one_pow, mul_one] at hup
  have hineq : (2 * C + 2) ^ 2 ≤ C * (2 * (2 * C + 2)) := hlow.trans hup
  have hlt : C * (2 * (2 * C + 2)) < (2 * C + 2) ^ 2 := by
    calc C * (2 * (2 * C + 2)) = 4 * (C * C) + 4 * C := by ring
      _ < 4 * (C * C) + 8 * C + 4 := by omega
      _ = (2 * C + 2) ^ 2 := by ring
  exact Nat.not_le_of_gt hlt hineq
theorem not_exists_const_steps_le_general_fvs_bound :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V),
      G.Connected → G.IsFeedbackVertexSet S →
      ∀ obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0},
        ∃ alg : QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool,
          (∀ O, alg.run O = true ↔ InLim (diagramOfOracle obj O)) ∧
            ∀ O, alg.steps O ≤
              C * max 1 (maxVertexCard (diagramOfOracle obj O)) ^ Nat.card S *
                max 1 (maxVertexCard (diagramOfOracle obj O)) ^ 2 * Nat.card V := by
  rintro ⟨C, hC⟩; refine not_exists_const_steps_le_fvs_bound ⟨C, fun m hm ↦ ?_⟩
  obtain ⟨alg, hcorr, hsteps⟩ := hC (Fin m ⊕ Fin m) (completeBipartiteFin m) (bipartiteFVS m)
    (connected_completeBipartiteFin (by omega)) (isFeedbackVertexSet_bipartiteFVS m)
    (bipartiteUnitObj m)
  rw [nat_card_bipartiteFVS, nat_card_completeBipartiteFin_verts] at hsteps
  exact ⟨alg, hcorr, hsteps⟩
end BipartiteAdversaryLowerBound

end Papers.arxiv_2605_24240

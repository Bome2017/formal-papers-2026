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

public import Papers.arxiv_2605_24240.GraphAlgorithm

/-!
# Finite Copresheaf Algorithms, Step-Counted Lower Bounds, and Coloring Co-Decompositions

Formalizes Corollary `\label{cor solving inlim for csets}` (`main.tex:1000–1012`) and the Section 5
graph-coloring presheaf co-decomposition analysis (`main.tex:1018–1020`) of Althaus, Bumpus,
Fairbanks, Minichiello, and Rosiak (`arXiv:2605.24240`) under standard Lean axioms:

1. **Finite Copresheaf Category `C ⥤ FintypeCat`**: `constEmptyFunctor`,
   `isInitialConstEmptyFunctor`, `isInitial_functor_fintypeCat_iff_forall_isEmpty`,
   `hasStrictInitialObjects_functor_fintypeCat`, `inLim_cset_iff_forall_eval`, and
   `inLim_eval_of_isEmpty_vert`.
2. **Copresheaf Size Parameters and Section-Tuple Bounds**: `csetCard`, `finCatMorCard`,
   `csetMaxVertexCard`, `maxVertexCard_eval_le_csetMaxVertexCard`,
   `nat_card_nonempty_fibers_le_csetCard`, and `sum_sectionTuples_eval_le_pow`.
3. **Step-Counted C-Set Oracles and Adversary Lower Bound**: `CSetDiagramQuery`, `CSetDiagramAns`,
   `csetDiagramOracle`, `punitCSetDiagramOfOracle`, `not_exists_const_steps_le_cset_fvs_bound`, and
   `not_exists_const_steps_le_general_cset_fvs_bound`.
4. **Graph Coloring Presheaf Co-Decompositions and Counterexamples**: `finite_simpleGraph_hom`,
   `homColoringCoDecomp`, `maxGraphVertBagCard`, `maxVertexCard_homColoringCoDecomp_le`,
   `colimitHomEquivLimitHomColoring`, `inLim_homColoringCoDecomp_iff_not_nonempty_hom`, and
   $K_3$ / $K_4$ counterexamples refuting both directions of the unnegated Section 5 claim.
5. **Positive FPT C-Set and $n$-Coloring Oracle Algorithms**: `csetGraphInLimAlg`,
   `csetGraphInLimAlg_run_iff_inLim`, `csetGraphInLimAlg_queries_le`,
   `csetGraphInLimAlg_steps_le_of_nonempty`, `csetGraphInLimAlg_steps_le`,
   `csetGraphInLimAlg_steps_le_of_edge_linear`, `homColoringDecideAlg`,
   `homColoringDecideAlg_run_iff`, `homColoringDecideAlg_steps_le`, and
   `homColoringDecideAlg_steps_le_of_edge_linear`.

## Formalization notes

1. **Corollary 4.7 (`main.tex:1003–1008`)**: Specializing $\mathcal{C}$ to
   `Discrete PUnit` on $K_{m,m}$ with $w = 1$ and $k = m - 1$ inherits the $\Omega(m^2)$ query
   lower bound, refuting any $\mathcal{O}(w^k \cdot w^2 \cdot |V(G)|)$ step bound
   (`not_exists_const_steps_le_cset_fvs_bound`).
2. **Section 5 coloring equivalence (`main.tex:1019`)**: Because
   $\lim(\mathbf{Gr}(-, K_n) \circ d) \cong \mathbf{Gr}(\mathrm{colim}\, d, K_n)$, `InLim` holds
   iff $X = \mathrm{colim}\, d$ is **not** $n$-colorable
   (`inLim_homColoringCoDecomp_iff_not_nonempty_hom`); $X = K_3$ and $X = K_4$ refute both
   directions of the unnegated statement at $n = 3$.
-/

public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u u₁ v₁ u₂ v₂

/-! ### 1. Finite Copresheaves `C ⥤ FintypeCat` and Objectwise `InLim` -/

/-- The constant empty copresheaf sending every object of `C` to `PEmpty`. -/
@[expose] def constEmptyFunctor (C : Type u₁) [Category.{v₁} C] : C ⥤ FintypeCat.{u} :=
  (Functor.const C).obj (FintypeCat.of PEmpty.{u + 1})
lemma constEmptyFunctor_def (C : Type u₁) [Category.{v₁} C] :
    constEmptyFunctor.{u} C = (Functor.const C).obj (FintypeCat.of PEmpty.{u + 1}) := rfl
@[simp] lemma constEmptyFunctor_obj (C : Type u₁) [Category.{v₁} C] (c : C) :
    (constEmptyFunctor.{u} C).obj c = FintypeCat.of PEmpty.{u + 1} := rfl
@[simp] lemma constEmptyFunctor_map (C : Type u₁) [Category.{v₁} C] {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    (constEmptyFunctor.{u} C).map f = 𝟙 (FintypeCat.of PEmpty.{u + 1}) := rfl

/-- `constEmptyFunctor C` is an initial object in `C ⥤ FintypeCat.{u}`. -/
def isInitialConstEmptyFunctor (C : Type u₁) [Category.{v₁} C] :
    IsInitial (constEmptyFunctor.{u} C) :=
  IsInitial.ofUniqueHom
    (fun F ↦ { app := fun c ↦ isInitialPEmptyFintypeCat.to (F.obj c)
               naturality := fun _ _ _ ↦ isInitialPEmptyFintypeCat.hom_ext _ _ })
    (fun _ _ ↦ NatTrans.ext (funext fun _ ↦ isInitialPEmptyFintypeCat.hom_ext _ _))

/-- A copresheaf `F : C ⥤ FintypeCat.{u}` is initial iff every fiber `F.obj c` is empty. -/
@[scoped simp, scoped grind =]
theorem isInitial_functor_fintypeCat_iff_forall_isEmpty {C : Type u₁} [Category.{v₁} C]
    (F : C ⥤ FintypeCat.{u}) : Nonempty (IsInitial F) ↔ ∀ c : C, IsEmpty (F.obj c) := by
  refine ⟨fun ⟨hF⟩ c ↦ ⟨fun x ↦ ((hF.to (constEmptyFunctor.{u} C)).app c x).elim⟩, fun h ↦ ⟨?_⟩⟩
  exact IsInitial.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ FintypeCat.homMk isEmptyElim
               naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun x ↦ isEmptyElim x })
    (fun _ _ ↦ NatTrans.ext (funext fun _ ↦ FintypeCat.hom_ext _ _ fun x ↦ isEmptyElim x))

/-- Every initial object in the copresheaf category `C ⥤ FintypeCat.{u}` is strict. -/
theorem hasStrictInitialObjects_functor_fintypeCat (C : Type u₁) [Category.{v₁} C] :
    HasStrictInitialObjects (C ⥤ FintypeCat.{u}) :=
  inferInstance

private def fintypeCatIsoToEquiv {X Y : FintypeCat.{u}} (e : X ≅ Y) : X ≃ Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun k : X ⟶ X ↦ k x) e.hom_inv_id
  right_inv y := congrArg (fun k : Y ⟶ Y ↦ k y) e.inv_hom_id

/-- Limits of copresheaves in `C ⥤ FintypeCat.{u}` are initial iff every objectwise evaluation
diagram has an initial limit in `FintypeCat.{u}`. -/
theorem inLim_cset_iff_forall_eval {J : Type u₂} [Category.{v₂} J] {C : Type u₁} [Category.{v₁} C]
    [HasLimitsOfShape J FintypeCat.{u}] (d : J ⥤ C ⥤ FintypeCat.{u}) :
    InLim d ↔ ∀ c : C, InLim (d ⋙ (evaluation C FintypeCat.{u}).obj c) := by
  rw [inLim_iff, isInitial_functor_fintypeCat_iff_forall_isEmpty]
  refine forall_congr' fun c ↦ ?_; rw [inLim_fintypeCat_iff_isEmpty_limit]
  exact (fintypeCatIsoToEquiv (limitObjIsoLimitCompEvaluation d c)).isEmpty_congr

/-- An empty vertex fiber at `c` forces `InLim` on the evaluation diagram at `c`. -/
theorem inLim_eval_of_isEmpty_vert {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] (d : StructuredCoDecomp G (C ⥤ FintypeCat.{u₂}))
    (v₀ : V) (c : C) (hEmpty : IsEmpty ((d.obj (op (.vert v₀))).obj c)) :
    InLim (d ⋙ (evaluation C FintypeCat.{u₂}).obj c) :=
  inLim_fintypeCat_iff_isEmpty_limit _ |>.mpr
    ⟨fun s ↦ hEmpty.false (limit.π (d ⋙ (evaluation C FintypeCat.{u₂}).obj c) (op (.vert v₀)) s)⟩

/-! ### 2. Copresheaf Size Parameters and Factored Section-Tuple Bounds -/

/-- Total fiber cardinality $\sum_{c \in C} |X(c)|$ of a finite copresheaf `X : C ⥤ FintypeCat`. -/
@[expose] noncomputable def csetCard {C : Type u₁} [Category.{v₁} C] [Finite C]
    (X : C ⥤ FintypeCat.{0}) : ℕ :=
  let _ : Fintype C := Fintype.ofFinite C; ∑ c : C, Nat.card (X.obj c)
lemma csetCard_def {C : Type u₁} [Category.{v₁} C] [Finite C] (X : C ⥤ FintypeCat.{0}) :
    csetCard X = (let _ : Fintype C := Fintype.ofFinite C; ∑ c : C, Nat.card (X.obj c)) := rfl

/-- Total morphism count $\sum_{(c, c') \in C \times C} |\mathrm{Hom}_C(c, c')|$ of a finite
category `C`. -/
@[expose] noncomputable def finCatMorCard (C : Type u₁) [Category.{v₁} C] [Finite C] : ℕ :=
  let _ : Fintype C := Fintype.ofFinite C; ∑ p : C × C, Nat.card (p.1 ⟶ p.2)
lemma finCatMorCard_def (C : Type u₁) [Category.{v₁} C] [Finite C] :
    finCatMorCard C =
      (let _ : Fintype C := Fintype.ofFinite C; ∑ p : C × C, Nat.card (p.1 ⟶ p.2)) := rfl

/-- In a locally finite category `C`, identity morphisms witness `Nat.card C ≤ finCatMorCard C`. -/
theorem nat_card_le_finCatMorCard (C : Type u₁) [Category.{v₁} C] [Finite C]
    [∀ c c' : C, Finite (c ⟶ c')] : Nat.card C ≤ finCatMorCard C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, finCatMorCard_def]
  calc
    Fintype.card C = ∑ _c : C, 1 := by simp
    _ ≤ ∑ c : C, Nat.card (c ⟶ c) := Finset.sum_le_sum fun c _ ↦
        Nat.succ_le_of_lt (Nat.card_pos_iff.mpr ⟨⟨𝟙 c⟩, inferInstance⟩)
    _ = ∑ p ∈ Finset.univ.map ⟨fun c : C ↦ (c, c), fun _ _ h ↦ (Prod.mk.inj h).1⟩,
          Nat.card (p.1 ⟶ p.2) := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ p : C × C, Nat.card (p.1 ⟶ p.2) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Maximum copresheaf bag size $\max_{x \in V} |d(x)|$ across all vertices of `G`. -/
@[expose] noncomputable def csetMaxVertexCard {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  Finset.univ.sup fun x : V ↦ csetCard (d.obj (op (.vert x)))
lemma csetMaxVertexCard_def {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) : csetMaxVertexCard d =
      (let _ : Fintype V := Fintype.ofFinite V
       Finset.univ.sup fun x : V ↦ csetCard (d.obj (op (.vert x)))) := rfl

/-- Each fiber cardinality `|X(c)|` is bounded by `csetCard X`. -/
theorem nat_card_obj_le_csetCard {C : Type u₁} [Category.{v₁} C] [Finite C]
    (X : C ⥤ FintypeCat.{0}) (c : C) : Nat.card (X.obj c) ≤ csetCard X := by
  let _ : Fintype C := Fintype.ofFinite C
  exact Finset.single_le_sum (f := fun c' ↦ Nat.card (X.obj c'))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)

/-- Every vertex bag's copresheaf cardinality is bounded by `csetMaxVertexCard d`. -/
theorem csetCard_vert_le_csetMaxVertexCard {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (x : V) :
    csetCard (d.obj (op (.vert x))) ≤ csetMaxVertexCard d := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.le_sup (f := fun y : V ↦ csetCard (d.obj (op (.vert y)))) (Finset.mem_univ x)

theorem csetMaxVertexCard_le_iff {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (B : ℕ) :
    csetMaxVertexCard d ≤ B ↔ ∀ x : V, csetCard (d.obj (op (.vert x))) ≤ B := by
  let _ : Fintype V := Fintype.ofFinite V; simp [csetMaxVertexCard]

/-- Evaluating `d` at any `c : C` yields `maxVertexCard ≤ csetMaxVertexCard d`. -/
theorem maxVertexCard_eval_le_csetMaxVertexCard {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (c : C) :
    maxVertexCard (d ⋙ (evaluation C FintypeCat.{0}).obj c) ≤ csetMaxVertexCard d :=
  (maxVertexCard_le_iff _ _).mpr fun x ↦
    (nat_card_obj_le_csetCard (d.obj (op (.vert x))) c).trans
      (csetCard_vert_le_csetMaxVertexCard d x)

/-- The number of objects `c : C` with a nonempty fiber `X.obj c` is at most `csetCard X`. -/
theorem nat_card_nonempty_fibers_le_csetCard {C : Type u₁} [Category.{v₁} C] [Finite C]
    (X : C ⥤ FintypeCat.{0}) : Nat.card { c : C // Nonempty (X.obj c) } ≤ csetCard X := by
  classical
  let _ : Fintype C := Fintype.ofFinite C; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter fun c : C ↦ Nonempty (X.obj c)).card
      = ∑ _c ∈ Finset.univ.filter (fun c : C ↦ Nonempty (X.obj c)), 1 := by simp
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : C ↦ Nonempty (X.obj c)), Nat.card (X.obj c) :=
        Finset.sum_le_sum fun c hc ↦
          Nat.succ_le_of_lt (Nat.card_pos_iff.mpr ⟨(Finset.mem_filter.mp hc).2, inferInstance⟩)
    _ ≤ ∑ c : C, Nat.card (X.obj c) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- For any nonempty vertex subset `S`, summing the number of `S`-indexed section tuples at `c`
over all `c : C` is bounded by `csetMaxVertexCard d ^ Nat.card S`. -/
theorem sum_sectionTuples_eval_le_pow {V : Type u} [Finite V] {G : SimpleGraph V}
    {C : Type u₁} [Category.{v₁} C] [Finite C]
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) {S : Set V} (hS : S.Nonempty) :
    (let _ : Fintype C := Fintype.ofFinite C
     ∑ c : C, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj c)) ≤
      csetMaxVertexCard d ^ Nat.card S := by
  classical
  let _ : Fintype C := Fintype.ofFinite C; let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨v₀, hv₀⟩ := hS; let s₀ : S := ⟨v₀, hv₀⟩
  have hcardS : (Finset.univ.erase s₀).card + 1 = Nat.card S := by
    rw [Finset.card_erase_add_one (Finset.mem_univ s₀), Finset.card_univ, Nat.card_eq_fintype_card]
  have hterm : ∀ c : C, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj c) ≤
      Nat.card ((d.obj (op (.vert v₀))).obj c) *
        csetMaxVertexCard d ^ (Finset.univ.erase s₀).card := fun c ↦ by
    rw [Nat.card_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
    refine Nat.mul_le_mul_left _ ?_
    calc
      ∏ s ∈ Finset.univ.erase s₀, Nat.card ((d.obj (op (.vert s.1))).obj c)
        ≤ ∏ _s ∈ Finset.univ.erase s₀, csetMaxVertexCard d := Finset.prod_le_prod fun s _ ↦
            (nat_card_obj_le_csetCard (d.obj (op (.vert s.1))) c).trans
              (csetCard_vert_le_csetMaxVertexCard d s.1)
      _ = csetMaxVertexCard d ^ (Finset.univ.erase s₀).card := Finset.prod_const _
  calc
    (∑ c : C, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj c))
      ≤ ∑ c : C, Nat.card ((d.obj (op (.vert v₀))).obj c) *
          csetMaxVertexCard d ^ (Finset.univ.erase s₀).card := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = csetCard (d.obj (op (.vert v₀))) * csetMaxVertexCard d ^ (Finset.univ.erase s₀).card := by
        rw [← Finset.sum_mul]; rfl
    _ ≤ csetMaxVertexCard d * csetMaxVertexCard d ^ (Finset.univ.erase s₀).card :=
        Nat.mul_le_mul_right _ (csetCard_vert_le_csetMaxVertexCard d v₀)
    _ = csetMaxVertexCard d ^ Nat.card S := by rw [← hcardS, pow_succ']

/-! ### 3. Step-Counted C-Set Oracles and the $K_{m,m}$ Lower Bound -/

/-- Dependent query type for step-counted oracle access to fiberwise incidence maps of `d`. -/
abbrev CSetDiagramQuery {V : Type} {C : Type} [SmallCategory C] (G : SimpleGraph V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0})) : Type :=
  Σ (c : C), DiagramQuery G (fun u ↦ (obj u).obj c)

/-- Dependent answer family for `CSetDiagramQuery G obj`. -/
abbrev CSetDiagramAns {V : Type} {C : Type} [SmallCategory C] (G : SimpleGraph V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0}))
    (q : CSetDiagramQuery G obj) : Type :=
  DiagramAns G (fun u ↦ (obj u).obj q.1) q.2

/-- Morphism-dictionary oracle extracted from a C-set co-decomposition `d`. -/
@[expose] def csetDiagramOracle {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    ∀ q : CSetDiagramQuery G d.obj, CSetDiagramAns G d.obj q :=
  fun ⟨c, q⟩ ↦ diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj c) q
@[simp] lemma csetDiagramOracle_apply {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (c : C)
    (q : DiagramQuery G (fun u ↦ (d.obj u).obj c)) :
    csetDiagramOracle d ⟨c, q⟩ = diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj c) q := rfl

/-- Constant copresheaf object assignment over `Discrete PUnit` lifting `obj`. -/
@[expose] def punitCSetObj {V : Type} {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}) :
    (BarycentricSubdivision G)ᵒᵖ → (Discrete PUnit.{1} ⥤ FintypeCat.{0}) :=
  fun u ↦ (Functor.const (Discrete PUnit.{1})).obj (obj u)

/-- Lift a `FintypeCat` incidence oracle `O` to a C-set co-decomposition over `Discrete PUnit`. -/
@[expose] def punitCSetDiagramOfOracle {V : Type} {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    StructuredCoDecomp G (Discrete PUnit.{1} ⥤ FintypeCat.{0}) :=
  diagramOfOracle obj O ⋙ Functor.const (Discrete PUnit.{1})
@[simp] lemma punitCSetDiagramOfOracle_obj {V : Type} {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    (punitCSetDiagramOfOracle obj O).obj = punitCSetObj obj := rfl

theorem inLim_punitCSetDiagramOfOracle_iff {V : Type} [Finite V] {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    InLim (punitCSetDiagramOfOracle obj O) ↔ InLim (diagramOfOracle obj O) := by
  rw [inLim_cset_iff_forall_eval]; exact ⟨fun h ↦ h ⟨PUnit.unit⟩, fun h ⟨⟨⟩⟩ ↦ h⟩

@[simp] theorem csetMaxVertexCard_punitCSetDiagramOfOracle {V : Type} [Finite V] {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    csetMaxVertexCard (punitCSetDiagramOfOracle obj O) = maxVertexCard (diagramOfOracle obj O) := by
  have hcard : ∀ x : V, csetCard ((punitCSetDiagramOfOracle obj O).obj (op (.vert x))) =
      Nat.card ((diagramOfOracle obj O).obj (op (.vert x))) := fun x ↦ by
    let _ : Fintype (Discrete PUnit.{1}) := Fintype.ofFinite (Discrete PUnit.{1})
    simp [csetCard, punitCSetDiagramOfOracle]
  exact le_antisymm
    ((csetMaxVertexCard_le_iff _ _).mpr fun x ↦
      (hcard x).trans_le (nat_card_vert_le_maxVertexCard _ x))
    ((maxVertexCard_le_iff _ _).mpr fun x ↦
      (hcard x).symm.trans_le (csetCard_vert_le_csetMaxVertexCard _ x))

private def projPUnitOracleAlg {V : Type} {G : SimpleGraph V}
    {obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}} {R : Type} :
    QueryComplexity.OracleAlg (CSetDiagramQuery G (punitCSetObj obj))
      (CSetDiagramAns G (punitCSetObj obj)) R →
      QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) R
  | .pure r => .pure r
  | .step cost next => .step cost (projPUnitOracleAlg next)
  | .query q next => .query q.2 fun a ↦ projPUnitOracleAlg (next a)

private lemma run_projPUnitOracleAlg {V : Type} {G : SimpleGraph V}
    {obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}} {R : Type}
    (alg : QueryComplexity.OracleAlg (CSetDiagramQuery G (punitCSetObj obj))
      (CSetDiagramAns G (punitCSetObj obj)) R)
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    (projPUnitOracleAlg alg).run O =
      alg.run (csetDiagramOracle (punitCSetDiagramOfOracle obj O)) := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => rcases q with ⟨⟨⟨⟩⟩, e, ⟨v, hv⟩, a⟩; exact ih (O ⟨e, ⟨v, hv⟩, a⟩)

private lemma steps_projPUnitOracleAlg {V : Type} {G : SimpleGraph V}
    {obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}} {R : Type}
    (alg : QueryComplexity.OracleAlg (CSetDiagramQuery G (punitCSetObj obj))
      (CSetDiagramAns G (punitCSetObj obj)) R)
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    (projPUnitOracleAlg alg).steps O =
      alg.steps (csetDiagramOracle (punitCSetDiagramOfOracle obj O)) := by
  induction alg with
  | pure _ => rfl
  | step cost _ ih => exact congrArg (cost + ·) ih
  | query q _ ih =>
    rcases q with ⟨⟨⟨⟩⟩, e, ⟨v, hv⟩, a⟩; exact congrArg (1 + ·) (ih (O ⟨e, ⟨v, hv⟩, a⟩))

/-- No universal constant `K` allows deciding `InLim` for `Discrete PUnit`-copresheaf
co-decompositions on $K_{m,m}$ ($w = 1$, $k = m - 1$) within
$K \cdot w^{m-1} \cdot w^2 \cdot (2m)$ steps. -/
theorem not_exists_const_steps_le_cset_fvs_bound :
    ¬ ∃ K : ℕ, ∀ m : ℕ, 2 ≤ m →
      ∃ alg : QueryComplexity.OracleAlg
        (CSetDiagramQuery (completeBipartiteFin m) (punitCSetObj (bipartiteUnitObj m)))
        (CSetDiagramAns (completeBipartiteFin m) (punitCSetObj (bipartiteUnitObj m))) Bool,
        (∀ O, alg.run (csetDiagramOracle (punitCSetDiagramOfOracle (bipartiteUnitObj m) O)) =
          true ↔ InLim (punitCSetDiagramOfOracle (bipartiteUnitObj m) O)) ∧
          ∀ O, alg.steps (csetDiagramOracle (punitCSetDiagramOfOracle (bipartiteUnitObj m) O)) ≤
            K * max 1 (csetMaxVertexCard
              (punitCSetDiagramOfOracle (bipartiteUnitObj m) O)) ^ (m - 1) *
              max 1 (csetMaxVertexCard
                (punitCSetDiagramOfOracle (bipartiteUnitObj m) O)) ^ 2 * (2 * m) := by
  rintro ⟨K, hK⟩; refine not_exists_const_steps_le_fvs_bound ⟨K, fun m hm ↦ ?_⟩
  obtain ⟨alg, hcorr, hsteps⟩ := hK m hm
  refine ⟨projPUnitOracleAlg alg, fun O ↦ ?_, fun O ↦ ?_⟩
  · rw [run_projPUnitOracleAlg, hcorr O, inLim_punitCSetDiagramOfOracle_iff]
  · rw [steps_projPUnitOracleAlg]
    simpa only [csetMaxVertexCard_punitCSetDiagramOfOracle] using hsteps O

/-- General refutation of a universal $\mathcal{O}(w^k \cdot w^2 \cdot |V|)$ step bound across
finite copresheaf categories `C`, connected graphs `G`, and feedback vertex sets `S`. -/
theorem not_exists_const_steps_le_general_cset_fvs_bound :
    ¬ ∃ K : ℕ, ∀ (C : Type) [SmallCategory C] [Finite C] [∀ c c' : C, Finite (c ⟶ c')]
      (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V),
      G.Connected → G.IsFeedbackVertexSet S →
      ∀ obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0}),
        ∃ alg : QueryComplexity.OracleAlg (CSetDiagramQuery G obj) (CSetDiagramAns G obj) Bool,
          (∀ (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (hd : d.obj = obj),
            alg.run (hd ▸ csetDiagramOracle d) = true ↔ InLim d) ∧
            ∀ (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (hd : d.obj = obj),
              alg.steps (hd ▸ csetDiagramOracle d) ≤
                K * max 1 (csetMaxVertexCard d) ^ Nat.card S *
                  max 1 (csetMaxVertexCard d) ^ 2 * Nat.card V := by
  rintro ⟨K, hK⟩; refine not_exists_const_steps_le_cset_fvs_bound ⟨K, fun m hm ↦ ?_⟩
  obtain ⟨alg, hcorr, hsteps⟩ := hK (Discrete PUnit.{1}) (Fin m ⊕ Fin m)
    (completeBipartiteFin m) (bipartiteFVS m) (connected_completeBipartiteFin (by omega))
    (isFeedbackVertexSet_bipartiteFVS m) (punitCSetObj (bipartiteUnitObj m))
  refine ⟨alg, fun O ↦ hcorr (punitCSetDiagramOfOracle (bipartiteUnitObj m) O) rfl, fun O ↦ ?_⟩
  have h := hsteps (punitCSetDiagramOfOracle (bipartiteUnitObj m) O) rfl
  have hV : Nat.card (Fin m ⊕ Fin m) = 2 * m := by rw [Nat.card_sum, Nat.card_fin]; omega
  rw [nat_card_bipartiteFVS, hV] at h; exact h

/-! ### 4. Graph Coloring Presheaf Co-Decompositions and Counterexamples -/

/-- The type of graph homomorphisms between two finite simple graphs is finite. -/
theorem finite_simpleGraph_hom {U W : Type*} [Finite U] [Finite W]
    (Γ₁ : SimpleGraph U) (Γ₂ : SimpleGraph W) : Finite (Γ₁ →g Γ₂) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Bundled complete irreflexive finite graph $K_n$ in `FinSimpleGraphCat`. -/
@[expose] def finSimpleGraphComplete (n : ℕ) : FinSimpleGraphCat :=
  ⟨FintypeCat.of (Fin n), SimpleGraph.completeGraph (Fin n)⟩
@[simp] lemma finSimpleGraphComplete_carrier (n : ℕ) :
    (finSimpleGraphComplete n).carrier = FintypeCat.of (Fin n) := rfl
@[simp] lemma finSimpleGraphComplete_graph (n : ℕ) :
    (finSimpleGraphComplete n).graph = SimpleGraph.completeGraph (Fin n) := rfl

/-- The $n$-coloring structured co-decomposition $\mathbf{Gr}(-, K_n) \circ d$ induced by a
graph-valued structured decomposition `d : BarycentricSubdivision G ⥤ FinSimpleGraphCat`. -/
@[expose] def homColoringCoDecomp (n : ℕ) {V : Type u} {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) :
    StructuredCoDecomp G FintypeCat.{0} where
  obj u :=
    have : Finite ((d.obj u.unop).graph →g SimpleGraph.completeGraph (Fin n)) :=
      finite_simpleGraph_hom _ _
    FintypeCat.of ((d.obj u.unop).graph →g SimpleGraph.completeGraph (Fin n))
  map {u w} f :=
    have : Finite ((d.obj u.unop).graph →g SimpleGraph.completeGraph (Fin n)) :=
      finite_simpleGraph_hom _ _
    have : Finite ((d.obj w.unop).graph →g SimpleGraph.completeGraph (Fin n)) :=
      finite_simpleGraph_hom _ _
    FintypeCat.homMk fun φ ↦ φ.comp (finSimpleGraphHom (d.map f.unop))
  map_id u := FintypeCat.hom_ext _ _ fun φ ↦ DFunLike.ext _ _ fun v ↦
    congrArg φ (congrArg (fun g ↦ finSimpleGraphHom g v) (d.map_id u.unop))
  map_comp {_ _ _} f g := FintypeCat.hom_ext _ _ fun φ ↦ DFunLike.ext _ _ fun v ↦
    congrArg φ (congrArg (fun h ↦ finSimpleGraphHom h v) (d.map_comp g.unop f.unop))

/-- Maximum vertex count $\max_{x \in V} |d(x)|$ across the vertex bags of `d`. -/
@[expose] noncomputable def maxGraphVertBagCard {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  Finset.univ.sup fun x : V ↦ Nat.card (d.obj (.vert x)).carrier

/-- Each vertex bag's carrier size is bounded by `maxGraphVertBagCard d`. -/
theorem nat_card_vert_carrier_le_maxGraphVertBagCard {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) (x : V) :
    Nat.card (d.obj (.vert x)).carrier ≤ maxGraphVertBagCard d := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.le_sup (f := fun y : V ↦ Nat.card (d.obj (.vert y)).carrier) (Finset.mem_univ x)

/-- Every finite simple graph `X` admits at most `n ^ |V(X)|` homomorphisms into $K_n$. -/
theorem nat_card_homColoring_le (n : ℕ) (X : FinSimpleGraphCat) :
    Nat.card (X.graph →g SimpleGraph.completeGraph (Fin n)) ≤ n ^ Nat.card X.carrier := by
  have : Finite (X.graph →g SimpleGraph.completeGraph (Fin n)) := finite_simpleGraph_hom _ _
  calc
    Nat.card (X.graph →g SimpleGraph.completeGraph (Fin n))
      ≤ Nat.card (X.carrier → Fin n) :=
        Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
    _ = n ^ Nat.card X.carrier := by rw [Nat.card_fun, Nat.card_fin]

/-- For `1 ≤ n`, the vertex bags of `homColoringCoDecomp n d` have cardinality at most
`n ^ maxGraphVertBagCard d`. -/
theorem maxVertexCard_homColoringCoDecomp_le {n : ℕ} (hn : 1 ≤ n)
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) :
    maxVertexCard (homColoringCoDecomp n d) ≤ n ^ maxGraphVertBagCard d :=
  (maxVertexCard_le_iff _ _).mpr fun x ↦
    (nat_card_homColoring_le n (d.obj (.vert x))).trans
      (Nat.pow_le_pow_right hn (nat_card_vert_carrier_le_maxGraphVertBagCard d x))

/-- Specialization of `maxVertexCard_homColoringCoDecomp_le` to $3$-colorings ($\alpha = 3^w$). -/
theorem maxVertexCard_homColoringCoDecomp_three_le {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) :
    maxVertexCard (homColoringCoDecomp 3 d) ≤ 3 ^ maxGraphVertBagCard d :=
  maxVertexCard_homColoringCoDecomp_le (by decide) d

private def coloringCoconeOfSection (n : ℕ) {V : Type u} {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat)
    (s : (homColoringCoDecomp n d ⋙ FintypeCat.incl).sections) : Cocone d where
  pt := finSimpleGraphComplete n
  ι :=
    { app := fun x ↦ (s.1 (op x) : (d.obj x).graph →g SimpleGraph.completeGraph (Fin n))
      naturality := fun {x y} g ↦ by
        have hg : (s.1 (op y) : (d.obj y).graph →g SimpleGraph.completeGraph (Fin n)).comp
            (finSimpleGraphHom (d.map g)) = s.1 (op x) := s.2 g.op
        exact FinSimpleGraphCat.hom_ext fun v ↦
          congrArg (fun ψ : (d.obj x).graph →g SimpleGraph.completeGraph (Fin n) ↦ ψ v) hg }

private def colimitHomEquivSections (n : ℕ) {V : Type u} {G : SimpleGraph V}
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) {c : Cocone d} (hc : IsColimit c) :
    (c.pt.graph →g SimpleGraph.completeGraph (Fin n)) ≃
      (homColoringCoDecomp n d ⋙ FintypeCat.incl).sections where
  toFun φ :=
    ⟨fun u ↦ φ.comp (finSimpleGraphHom (c.ι.app u.unop)), fun {u w} f ↦ by
      change (φ.comp (finSimpleGraphHom (c.ι.app u.unop))).comp
        (finSimpleGraphHom (d.map f.unop)) = φ.comp (finSimpleGraphHom (c.ι.app w.unop))
      exact DFunLike.ext _ _ fun v ↦
        congrArg φ (congrArg (fun h : d.obj w.unop ⟶ c.pt ↦ finSimpleGraphHom h v) (c.w f.unop))⟩
  invFun s := finSimpleGraphHom (hc.desc (coloringCoconeOfSection n d s))
  left_inv φ := by
    let φHom : c.pt ⟶ finSimpleGraphComplete n := φ
    exact hc.hom_ext fun x ↦ hc.fac _ x
  right_inv s := Subtype.ext (funext fun u ↦ by
    change (_ : (d.obj u.unop).graph →g SimpleGraph.completeGraph (Fin n)) = s.1 u
    exact DFunLike.ext _ _ fun v ↦
      congrArg (fun h : d.obj u.unop ⟶ finSimpleGraphComplete n ↦ finSimpleGraphHom h v)
        (hc.fac (coloringCoconeOfSection n d s) u.unop))

/-- Canonical bijection between $n$-colorings of the colimit graph `c.pt` and elements of
`limit (homColoringCoDecomp n d)`. -/
noncomputable def colimitHomEquivLimitHomColoring (n : ℕ) {V : Type u} [Finite V]
    {G : SimpleGraph V} (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) {c : Cocone d}
    (hc : IsColimit c) :
    (c.pt.graph →g SimpleGraph.completeGraph (Fin n)) ≃
      (limit (homColoringCoDecomp n d) : FintypeCat.{0}) :=
  (colimitHomEquivSections n d hc).trans
    (Types.isLimitEquivSections
      (isLimitOfPreserves FintypeCat.incl (limit.isLimit (homColoringCoDecomp n d)))).symm

/-- `InLim (homColoringCoDecomp n d)` holds if and only if the colimit graph `c.pt` admits no
homomorphism to $K_n$. -/
theorem inLim_homColoringCoDecomp_iff_isEmpty_hom (n : ℕ) {V : Type u} [Finite V]
    {G : SimpleGraph V} (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) {c : Cocone d}
    (hc : IsColimit c) :
    InLim (homColoringCoDecomp n d) ↔
      IsEmpty (c.pt.graph →g SimpleGraph.completeGraph (Fin n)) := by
  rw [inLim_fintypeCat_iff_isEmpty_limit]
  exact (colimitHomEquivLimitHomColoring n d hc).symm.isEmpty_congr

/-- Negated-nonemptiness form: the limit of $\mathbf{Gr}(-, K_n) \circ d$ is empty if and only if
the colimit graph is **not** $n$-colorable. -/
theorem inLim_homColoringCoDecomp_iff_not_nonempty_hom (n : ℕ) {V : Type u} [Finite V]
    {G : SimpleGraph V} (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) {c : Cocone d}
    (hc : IsColimit c) :
    InLim (homColoringCoDecomp n d) ↔
      ¬ Nonempty (c.pt.graph →g SimpleGraph.completeGraph (Fin n)) := by
  rw [inLim_homColoringCoDecomp_iff_isEmpty_hom n d hc, not_nonempty_iff]

/-- Single-vertex structured decomposition of `X` over `(⊥ : SimpleGraph PUnit)`. -/
@[expose] def constFinSimpleGraphDecomp (X : FinSimpleGraphCat) :
    BarycentricSubdivision (⊥ : SimpleGraph PUnit) ⥤ FinSimpleGraphCat :=
  (Functor.const (BarycentricSubdivision (⊥ : SimpleGraph PUnit))).obj X

/-- Identity cocone exhibiting `X` as the colimit of `constFinSimpleGraphDecomp X`. -/
@[expose] def constFinSimpleGraphCocone (X : FinSimpleGraphCat) :
    Cocone (constFinSimpleGraphDecomp X) where
  pt := X
  ι := { app := fun _ ↦ 𝟙 X }

private lemma eq_vert_unit_of_bot (u : BarycentricSubdivision (⊥ : SimpleGraph PUnit)) :
    u = .vert PUnit.unit := by
  rcases u with ⟨⟨⟩⟩ | ⟨⟨e, he⟩⟩
  · rfl
  · refine Sym2.ind (fun _ _ hab ↦ False.elim ?_) e he
    exact (⊥ : SimpleGraph PUnit).mem_edgeSet.mp hab

/-- `constFinSimpleGraphCocone X` is a colimit cocone with apex `X`. -/
def isColimitConstFinSimpleGraphDecomp (X : FinSimpleGraphCat) :
    IsColimit (constFinSimpleGraphCocone X) where
  desc s := s.ι.app (.vert PUnit.unit)
  fac s u := by rw [eq_vert_unit_of_bot u]; exact Category.id_comp _
  uniq _ m hm := (Category.id_comp m).symm.trans (hm (.vert PUnit.unit))

/-- $K_3$ is $3$-colorable via the identity graph homomorphism. -/
theorem nonempty_hom_complete_three :
    Nonempty ((finSimpleGraphComplete 3).graph →g SimpleGraph.completeGraph (Fin 3)) :=
  ⟨SimpleGraph.Hom.id⟩

/-- Counterexample to the backward direction of the unnegated coloring claim: $K_3$ is
$3$-colorable, yet `InLim` is false on its coloring co-decomposition. -/
theorem not_inLim_homColoringCoDecomp_complete_three :
    ¬ InLim (homColoringCoDecomp 3 (constFinSimpleGraphDecomp (finSimpleGraphComplete 3))) := by
  rw [inLim_homColoringCoDecomp_iff_not_nonempty_hom 3 _
    (isColimitConstFinSimpleGraphDecomp (finSimpleGraphComplete 3))]
  exact not_not.mpr nonempty_hom_complete_three

private lemma not_nonempty_hom_complete_of_lt {m n : ℕ} (h : n < m) :
    ¬ Nonempty (SimpleGraph.completeGraph (Fin m) →g SimpleGraph.completeGraph (Fin n)) := by
  rintro ⟨φ⟩
  have hinj : Function.Injective φ := fun i j hij ↦ by
    by_contra hne
    have hadj : (SimpleGraph.completeGraph (Fin m)).Adj i j := by
      rwa [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    exact (φ.map_adj hadj).ne hij
  have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin] at hle; omega

/-- $K_4$ admits no graph homomorphism to $K_3$. -/
theorem not_nonempty_hom_complete_four_three :
    ¬ Nonempty ((finSimpleGraphComplete 4).graph →g SimpleGraph.completeGraph (Fin 3)) :=
  not_nonempty_hom_complete_of_lt (by decide)

/-- Counterexample to the forward direction of the unnegated coloring claim: `InLim` holds on the
$3$-coloring co-decomposition of $K_4$, yet $K_4$ is not $3$-colorable. -/
theorem inLim_homColoringCoDecomp_complete_four_three :
    InLim (homColoringCoDecomp 3 (constFinSimpleGraphDecomp (finSimpleGraphComplete 4))) := by
  rw [inLim_homColoringCoDecomp_iff_not_nonempty_hom 3 _
    (isColimitConstFinSimpleGraphDecomp (finSimpleGraphComplete 4))]
  exact not_nonempty_hom_complete_four_three

/-! ### 5. Positive FPT C-Set and Graph-Coloring Oracle Algorithms -/

/-- Lift a fiberwise `OracleAlg` at `c : C` to `CSetDiagramQuery G obj`. -/
def liftCSetFiberAlg {V : Type} {C : Type} [SmallCategory C] (G : SimpleGraph V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0})) (c : C) {R : Type*}
    (alg : QueryComplexity.OracleAlg (DiagramQuery G (fun u ↦ (obj u).obj c))
      (DiagramAns G (fun u ↦ (obj u).obj c)) R) :
    QueryComplexity.OracleAlg (CSetDiagramQuery G obj) (CSetDiagramAns G obj) R :=
  mapOracleAlg (fun q ↦ ⟨c, q⟩) (fun _ a ↦ a) alg

private lemma liftCSetFiberAlg_run {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (c : C) {R : Type*}
    (alg : QueryComplexity.OracleAlg (DiagramQuery G (fun u ↦ (d.obj u).obj c))
      (DiagramAns G (fun u ↦ (d.obj u).obj c)) R) :
    (liftCSetFiberAlg G d.obj c alg).run (csetDiagramOracle d) =
      alg.run (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj c)) :=
  mapOracleAlg_run (A₁ := DiagramAns G (fun u ↦ (d.obj u).obj c)) (A₂ := CSetDiagramAns G d.obj)
    (fun q ↦ ⟨c, q⟩) (fun _ a ↦ a) alg (csetDiagramOracle d)

private lemma liftCSetFiberAlg_queries {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (c : C) {R : Type*}
    (alg : QueryComplexity.OracleAlg (DiagramQuery G (fun u ↦ (d.obj u).obj c))
      (DiagramAns G (fun u ↦ (d.obj u).obj c)) R) :
    (liftCSetFiberAlg G d.obj c alg).queries (csetDiagramOracle d) =
      alg.queries (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj c)) :=
  mapOracleAlg_queries (A₁ := DiagramAns G (fun u ↦ (d.obj u).obj c))
    (A₂ := CSetDiagramAns G d.obj) (fun q ↦ ⟨c, q⟩) (fun _ a ↦ a) alg (csetDiagramOracle d)

private lemma liftCSetFiberAlg_steps {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (c : C) {R : Type*}
    (alg : QueryComplexity.OracleAlg (DiagramQuery G (fun u ↦ (d.obj u).obj c))
      (DiagramAns G (fun u ↦ (d.obj u).obj c)) R) :
    (liftCSetFiberAlg G d.obj c alg).steps (csetDiagramOracle d) =
      alg.steps (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj c)) :=
  mapOracleAlg_steps (A₁ := DiagramAns G (fun u ↦ (d.obj u).obj c)) (A₂ := CSetDiagramAns G d.obj)
    (fun q ↦ ⟨c, q⟩) (fun _ a ↦ a) alg (csetDiagramOracle d)

/-- Objects `c : C` whose vertex bag at `v₀` has a nonempty fiber. -/
abbrev ActiveCSetFiber {V : Type} {C : Type} [SmallCategory C] {G : SimpleGraph V}
    (obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0})) (v₀ : V) : Type :=
  { c : C // Nonempty ((obj (op (.vert v₀))).obj c) }

/-- Repaired step-counted FPT oracle algorithm deciding `InLim` for finite-copresheaf structured
co-decompositions (`\label{cor solving inlim for csets}`, `main.tex:1003–1012`). Evaluates
`graphInLimAlg` across fibers `c : C` that are nonempty at a chosen vertex `v₀ : V` (skipping empty
fibers via `inLim_eval_of_isEmpty_vert`), so both query and step counts depend only on
`csetMaxVertexCard d`, `|S|`, and `G`, independent of `|Obj(C)|` and `|Mor(C)|`. -/
noncomputable def csetGraphInLimAlg {V : Type} [Finite V] {C : Type} [SmallCategory C] [Finite C]
    (G : SimpleGraph V) (S : Set V) (hS : G.IsFeedbackVertexSet S)
    (obj : (BarycentricSubdivision G)ᵒᵖ → (C ⥤ FintypeCat.{0})) :
    QueryComplexity.OracleAlg (CSetDiagramQuery G obj) (CSetDiagramAns G obj) Bool := by
  classical
  exact if hneV : Nonempty V then
    let v₀ : V := hneV.some
    let _ : Finite (ActiveCSetFiber obj v₀) := Subtype.finite
    let M := Nat.card (ActiveCSetFiber obj v₀)
    let eqA : ActiveCSetFiber obj v₀ ≃ Fin M := Finite.equivFin (ActiveCSetFiber obj v₀)
    QueryComplexity.OracleAlg.foldFin M
      (fun acc i ↦
        (liftCSetFiberAlg G obj (eqA.symm i).1
          (graphInLimAlg G S hS (fun u ↦ (obj u).obj (eqA.symm i).1))).mapWithCost 1
          (fun res ↦ acc && res))
      true
  else
    .pure (decide (IsEmpty C))

private lemma not_inLim_fintypeCat_of_isEmpty_vert {V : Type} [Finite V] (hV : IsEmpty V)
    {G : SimpleGraph V} (d : StructuredCoDecomp G FintypeCat.{0}) : ¬ InLim d := by
  rw [inLim_fintypeCat_iff_isEmpty_limit]
  intro hE
  exact hE.false ((limitEquivMatchingFamily d).symm
    ⟨fun v ↦ False.elim (hV.false v), fun _ x _ _ _ ↦ False.elim (hV.false x)⟩)

private lemma fin_foldl_and_eq_true {n : ℕ} (f : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun acc i ↦ acc && f i) init = true ↔ init = true ∧ ∀ i, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Bool.and_eq_true, ih, and_assoc]
    exact and_congr_right' ⟨fun ⟨h, hl⟩ i ↦ Fin.lastCases hl h i,
      fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩⟩

/-- `csetGraphInLimAlg` returns `true` against `csetDiagramOracle d` if and only if `InLim d`
holds. -/
theorem csetGraphInLimAlg_run_iff_inLim {V : Type} [Finite V] {C : Type} [SmallCategory C]
    [Finite C] {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).run (csetDiagramOracle d) = true ↔ InLim d := by
  classical
  dsimp only [csetGraphInLimAlg]
  split_ifs with hneV
  · let v₀ : V := hneV.some
    let _ : Finite (ActiveCSetFiber d.obj v₀) := Subtype.finite
    let eqA := Finite.equivFin (ActiveCSetFiber d.obj v₀)
    rw [QueryComplexity.OracleAlg.run_foldFin]
    have hstep : (fun acc i ↦
          ((liftCSetFiberAlg G d.obj (eqA.symm i).1
            (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1))).mapWithCost 1
            (fun res ↦ acc && res)).run (csetDiagramOracle d)) =
        fun acc i ↦
          acc && (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1)).run
            (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)) := by
      funext acc i
      rw [QueryComplexity.OracleAlg.run_mapWithCost, liftCSetFiberAlg_run]
    rw [hstep, fin_foldl_and_eq_true, inLim_cset_iff_forall_eval]
    simp only [true_and]
    constructor
    · intro hall c
      by_cases hc : Nonempty ((d.obj (op (.vert v₀))).obj c)
      · let ac : ActiveCSetFiber d.obj v₀ := ⟨c, hc⟩
        have hi : InLim (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm (eqA ac)).1) :=
          (graphInLimAlg_run_iff_inLim hS
            (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm (eqA ac)).1)).mp (hall (eqA ac))
        rwa [show (eqA.symm (eqA ac)).1 = c from congrArg Subtype.val (eqA.symm_apply_apply ac)]
          at hi
      · exact inLim_eval_of_isEmpty_vert d v₀ c (not_nonempty_iff.mp hc)
    · intro hall i
      exact (graphInLimAlg_run_iff_inLim hS
        (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)).mpr (hall (eqA.symm i).1)
  · rw [QueryComplexity.OracleAlg.run_pure, decide_eq_true_eq, inLim_cset_iff_forall_eval]
    have hV : IsEmpty V := not_nonempty_iff.mp hneV
    exact ⟨fun hC c ↦ hC.elim c, fun hall ↦ ⟨fun c ↦
      not_inLim_fintypeCat_of_isEmpty_vert hV (d ⋙ (evaluation C FintypeCat.{0}).obj c) (hall c)⟩⟩

private lemma sum_activeCSetFiber_tuples_le {V : Type} [Finite V] {C : Type} [SmallCategory C]
    [Finite C] {G : SimpleGraph V} (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) (S : Set V)
    (v₀ : V) {M : ℕ} (eqA : ActiveCSetFiber d.obj v₀ ≃ Fin M) :
    (∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1)) ≤
      csetMaxVertexCard d ^ max 1 (Nat.card S) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  by_cases hSne : S.Nonempty
  · obtain ⟨vS, hvS⟩ := hSne
    have hpos : 1 ≤ Nat.card S := @Nat.card_pos S ⟨⟨vS, hvS⟩⟩ _
    have hmax : max 1 (Nat.card S) = Nat.card S := max_eq_right hpos
    rw [hmax]
    let emb : Fin M ↪ C := ⟨fun i ↦ (eqA.symm i).1,
      fun i j h ↦ eqA.symm.injective (Subtype.ext h)⟩
    calc
      (∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1))
        = ∑ c ∈ Finset.univ.map emb, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj c) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ c : C, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj c) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ csetMaxVertexCard d ^ Nat.card S := sum_sectionTuples_eval_le_pow d ⟨vS, hvS⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hEmptyS : IsEmpty S := hSne ▸ Set.isEmpty_coe_sort.mpr rfl
    have hzero : Nat.card S = 0 := @Nat.card_of_isEmpty S hEmptyS
    have hmax : max 1 (Nat.card S) = 1 := by omega
    have h1 : ∀ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) = 1 :=
      fun i ↦ by
        let _ : Unique (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) :=
          ⟨⟨fun s ↦ False.elim (hEmptyS.false s)⟩,
            fun f ↦ funext fun s ↦ False.elim (hEmptyS.false s)⟩
        exact Nat.card_unique
    have hM : M = Nat.card (ActiveCSetFiber d.obj v₀) := by
      let _ : Finite (ActiveCSetFiber d.obj v₀) := Subtype.finite
      simpa using (Nat.card_congr eqA).symm
    rw [hmax, pow_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hM]
    exact (nat_card_nonempty_fibers_le_csetCard (d.obj (op (.vert v₀)))).trans
      (csetCard_vert_le_csetMaxVertexCard d v₀)

/-- `csetGraphInLimAlg` issues at most
`8 * csetMaxVertexCard d ^ max 1 (Nat.card S) * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet`
queries (independent of `|Obj(C)|` and `|Mor(C)|`). -/
theorem csetGraphInLimAlg_queries_le {V : Type} [Finite V] {C : Type} [SmallCategory C] [Finite C]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).queries (csetDiagramOracle d) ≤
      8 * csetMaxVertexCard d ^ max 1 (Nat.card S) * csetMaxVertexCard d ^ 2 *
        Nat.card G.edgeSet := by
  classical
  dsimp only [csetGraphInLimAlg]
  split_ifs with hneV
  · let v₀ : V := hneV.some
    let _ : Finite (ActiveCSetFiber d.obj v₀) := Subtype.finite
    let M := Nat.card (ActiveCSetFiber d.obj v₀)
    let eqA : ActiveCSetFiber d.obj v₀ ≃ Fin M := Finite.equivFin (ActiveCSetFiber d.obj v₀)
    rw [QueryComplexity.OracleAlg.queries_foldFin_eq_sum]
    have hterm : ∀ (acc : Bool) (i : Fin M),
        (((liftCSetFiberAlg G d.obj (eqA.symm i).1
          (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1))).mapWithCost 1
          (fun res ↦ acc && res)).queries (csetDiagramOracle d)) ≤
        Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
          (8 * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet) := fun acc i ↦ by
      rw [QueryComplexity.OracleAlg.queries_mapWithCost, liftCSetFiberAlg_queries]
      have hq : (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1)).queries
          (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)) ≤
          8 * Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
            maxVertexCard (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1) ^ 2 *
            Nat.card G.edgeSet :=
        graphInLimAlg_queries_le_tuples hS (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)
      have hw := Nat.pow_le_pow_left
        (maxVertexCard_eval_le_csetMaxVertexCard d (eqA.symm i).1) 2
      refine (hq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))).trans_eq ?_
      ring
    calc
      _ ≤ ∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
            (8 * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet) :=
          Finset.sum_le_sum fun i _ ↦ hterm _ i
      _ = (∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1)) *
            (8 * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ csetMaxVertexCard d ^ max 1 (Nat.card S) *
            (8 * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet) :=
          Nat.mul_le_mul_right _ (sum_activeCSetFiber_tuples_le d S v₀ eqA)
      _ = 8 * csetMaxVertexCard d ^ max 1 (Nat.card S) * csetMaxVertexCard d ^ 2 *
            Nat.card G.edgeSet := by ring
  · simp

/-- Specialization of `csetGraphInLimAlg_queries_le` when `S.Nonempty`: at most
`8 * csetMaxVertexCard d ^ Nat.card S * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet` queries. -/
theorem csetGraphInLimAlg_queries_le_of_nonempty {V : Type} [Finite V] {C : Type} [SmallCategory C]
    [Finite C] {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S) (hSne : S.Nonempty)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).queries (csetDiagramOracle d) ≤
      8 * csetMaxVertexCard d ^ Nat.card S * csetMaxVertexCard d ^ 2 * Nat.card G.edgeSet := by
  obtain ⟨vS, hvS⟩ := hSne
  have hmax : max 1 (Nat.card S) = Nat.card S := max_eq_right (@Nat.card_pos S ⟨⟨vS, hvS⟩⟩ _)
  simpa only [hmax] using csetGraphInLimAlg_queries_le hS d

/-- Edge-plus-vertex FPT step bound for `csetGraphInLimAlg`: at most
`29 * max 1 (csetMaxVertexCard d) ^ max 1 (Nat.card S) * max 1 (csetMaxVertexCard d) ^ 2 *
(Nat.card G.edgeSet + max 1 (Nat.card V))` steps. -/
theorem csetGraphInLimAlg_steps_le_edges {V : Type} [Finite V] {C : Type} [SmallCategory C]
    [Finite C] {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).steps (csetDiagramOracle d) ≤
      29 * max 1 (csetMaxVertexCard d) ^ max 1 (Nat.card S) *
        max 1 (csetMaxVertexCard d) ^ 2 * (Nat.card G.edgeSet + max 1 (Nat.card V)) := by
  classical
  let W := max 1 (csetMaxVertexCard d)
  let K := max 1 (Nat.card S)
  let EV := Nat.card G.edgeSet + max 1 (Nat.card V)
  dsimp only [csetGraphInLimAlg]
  split_ifs with hneV
  · let v₀ : V := hneV.some
    let _ : Finite (ActiveCSetFiber d.obj v₀) := Subtype.finite
    let M := Nat.card (ActiveCSetFiber d.obj v₀)
    let eqA : ActiveCSetFiber d.obj v₀ ≃ Fin M := Finite.equivFin (ActiveCSetFiber d.obj v₀)
    rw [QueryComplexity.OracleAlg.steps_foldFin_eq_sum]
    have hterm : ∀ (acc : Bool) (i : Fin M),
        (((liftCSetFiberAlg G d.obj (eqA.symm i).1
          (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1))).mapWithCost 1
          (fun res ↦ acc && res)).steps (csetDiagramOracle d)) ≤
        Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
          (28 * W ^ 2 * EV) + 1 := fun acc i ↦ by
      rw [QueryComplexity.OracleAlg.steps_mapWithCost, liftCSetFiberAlg_steps]
      have hs : (graphInLimAlg G S hS (fun u ↦ (d.obj u).obj (eqA.symm i).1)).steps
          (diagramOracle (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)) ≤
          28 * Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
            max 1 (maxVertexCard (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)) ^ 2 *
            EV :=
        graphInLimAlg_steps_le_tuples_edges hS
          (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)
      have hw : max 1 (maxVertexCard (d ⋙ (evaluation C FintypeCat.{0}).obj (eqA.symm i).1)) ≤
          W := max_le_max le_rfl (maxVertexCard_eval_le_csetMaxVertexCard d (eqA.symm i).1)
      have hw2 := Nat.pow_le_pow_left hw 2
      refine Nat.add_le_add_right ?_ 1
      refine (hs.trans (Nat.mul_le_mul_right EV (Nat.mul_le_mul_left _ hw2))).trans_eq ?_
      ring
    have hsumT : (∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1)) ≤
        W ^ K := (sum_activeCSetFiber_tuples_le d S v₀ eqA).trans
      (Nat.pow_le_pow_left (le_max_right 1 _) K)
    have hMW : M ≤ W ^ K := by
      have hMw : M ≤ csetMaxVertexCard d :=
        (nat_card_nonempty_fibers_le_csetCard (d.obj (op (.vert v₀)))).trans
          (csetCard_vert_le_csetMaxVertexCard d v₀)
      have hWK : W ≤ W ^ K := Nat.le_self_pow (by positivity) W
      exact (hMw.trans (le_max_right 1 _)).trans hWK
    have h1W2 : 1 ≤ W ^ 2 := by have : 1 ≤ W := le_max_left 1 _; nlinarith
    have h1EV : 1 ≤ EV := by have : 1 ≤ max 1 (Nat.card V) := le_max_left 1 _; omega
    have hM_bound : M ≤ W ^ K * (W ^ 2 * EV) :=
      hMW.trans (Nat.le_mul_of_pos_right _ (Nat.mul_le_mul h1W2 h1EV))
    calc
      _ ≤ ∑ i : Fin M, (Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1) *
            (28 * W ^ 2 * EV) + 1) := Finset.sum_le_sum fun i _ ↦ hterm _ i
      _ = (∑ i : Fin M, Nat.card (∀ s : S, (d.obj (op (.vert s.1))).obj (eqA.symm i).1)) *
            (28 * W ^ 2 * EV) + M := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp [M]
      _ ≤ W ^ K * (28 * W ^ 2 * EV) + W ^ K * (W ^ 2 * EV) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hsumT) hM_bound
      _ = 29 * W ^ K * W ^ 2 * EV := by ring
  · simp

/-- Repaired vertex-linear FPT step bound for `csetGraphInLimAlg` (`\label{cor solving inlim for
csets}`, `main.tex:1003–1012`): at most
`58 * (Nat.card S + 1) * max 1 (csetMaxVertexCard d) ^ max 1 (Nat.card S) *
max 1 (csetMaxVertexCard d) ^ 2 * max 1 (Nat.card V)` steps, independent of `|Obj(C)|` and
`|Mor(C)|`. -/
theorem csetGraphInLimAlg_steps_le {V : Type} [Finite V] {C : Type} [SmallCategory C] [Finite C]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).steps (csetDiagramOracle d) ≤
      58 * (Nat.card S + 1) * max 1 (csetMaxVertexCard d) ^ max 1 (Nat.card S) *
        max 1 (csetMaxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have hE := nat_card_edgeSet_le_of_isFeedbackVertexSet hS
  have hEnV : Nat.card G.edgeSet + max 1 (Nat.card V) ≤
      2 * (Nat.card S + 1) * max 1 (Nat.card V) := by
    have hV : Nat.card V ≤ max 1 (Nat.card V) := le_max_right 1 _
    nlinarith
  refine (csetGraphInLimAlg_steps_le_edges hS d).trans ((Nat.mul_le_mul_left _ hEnV).trans_eq ?_)
  ring

/-- Specialization of `csetGraphInLimAlg_steps_le` when `S.Nonempty`: at most
`58 * (Nat.card S + 1) * max 1 (csetMaxVertexCard d) ^ Nat.card S *
max 1 (csetMaxVertexCard d) ^ 2 * max 1 (Nat.card V)` steps. -/
theorem csetGraphInLimAlg_steps_le_of_nonempty {V : Type} [Finite V] {C : Type} [SmallCategory C]
    [Finite C] {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S) (hSne : S.Nonempty)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) :
    (csetGraphInLimAlg G S hS d.obj).steps (csetDiagramOracle d) ≤
      58 * (Nat.card S + 1) * max 1 (csetMaxVertexCard d) ^ Nat.card S *
        max 1 (csetMaxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  obtain ⟨vS, hvS⟩ := hSne
  have hmax : max 1 (Nat.card S) = Nat.card S := max_eq_right (@Nat.card_pos S ⟨⟨vS, hvS⟩⟩ _)
  simpa only [hmax] using csetGraphInLimAlg_steps_le hS d

/-- Linear-in-`|V|` FPT step bound for `csetGraphInLimAlg` when
`Nat.card G.edgeSet ≤ D * Nat.card V`. -/
theorem csetGraphInLimAlg_steps_le_of_edge_linear {V : Type} [Finite V] {C : Type}
    [SmallCategory C] [Finite C] {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G (C ⥤ FintypeCat.{0})) {D : ℕ}
    (hD : Nat.card G.edgeSet ≤ D * Nat.card V) :
    (csetGraphInLimAlg G S hS d.obj).steps (csetDiagramOracle d) ≤
      29 * (D + 1) * max 1 (csetMaxVertexCard d) ^ max 1 (Nat.card S) *
        max 1 (csetMaxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have hEnV : Nat.card G.edgeSet + max 1 (Nat.card V) ≤ (D + 1) * max 1 (Nat.card V) := by
    have hV : Nat.card V ≤ max 1 (Nat.card V) := le_max_right 1 _
    nlinarith
  refine (csetGraphInLimAlg_steps_le_edges hS d).trans ((Nat.mul_le_mul_left _ hEnV).trans_eq ?_)
  ring

/-- Step-counted FPT dynamic programming algorithm deciding $n$-colorability of the colimit graph of
a structured decomposition `d : BarycentricSubdivision G ⥤ FinSimpleGraphCat` (Section 5 Discussion,
`main.tex:1018–1020`), obtained by negating `graphInLimAlg` on `homColoringCoDecomp n d`. -/
noncomputable def homColoringDecideAlg (n : ℕ) {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set V) (hS : G.IsFeedbackVertexSet S) (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) :
    QueryComplexity.OracleAlg (DiagramQuery G (homColoringCoDecomp n d).obj)
      (DiagramAns G (homColoringCoDecomp n d).obj) Bool :=
  (graphInLimAlg G S hS (homColoringCoDecomp n d).obj).map (! ·)

/-- `homColoringDecideAlg n G S hS d` returns `true` if and only if the colimit graph `c.pt` of `d`
admits a graph homomorphism into $K_n$ (is $n$-colorable). -/
theorem homColoringDecideAlg_run_iff (n : ℕ) {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsFeedbackVertexSet S) (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat)
    {c : Cocone d} (hc : IsColimit c) :
    (homColoringDecideAlg n G S hS d).run (diagramOracle (homColoringCoDecomp n d)) = true ↔
      Nonempty (c.pt.graph →g SimpleGraph.completeGraph (Fin n)) := by
  dsimp only [homColoringDecideAlg]
  rw [QueryComplexity.OracleAlg.run_map, Bool.not_eq_true', ← Bool.not_eq_true,
    graphInLimAlg_run_iff_inLim hS (homColoringCoDecomp n d),
    inLim_homColoringCoDecomp_iff_not_nonempty_hom n d hc, not_not]

/-- FPT step bound for `homColoringDecideAlg` with parameter $\alpha = n^{\max_{x \in V} |d(x)|}$
(`1 ≤ n`): at most `56 * (Nat.card S + 1) * α ^ Nat.card S * α ^ 2 * max 1 (Nat.card V)` steps. -/
theorem homColoringDecideAlg_steps_le {n : ℕ} (hn : 1 ≤ n) {V : Type} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) :
    (homColoringDecideAlg n G S hS d).steps (diagramOracle (homColoringCoDecomp n d)) ≤
      56 * (Nat.card S + 1) * (n ^ maxGraphVertBagCard d) ^ Nat.card S *
        (n ^ maxGraphVertBagCard d) ^ 2 * max 1 (Nat.card V) := by
  dsimp only [homColoringDecideAlg]
  rw [QueryComplexity.OracleAlg.steps_map]
  have hw : max 1 (maxVertexCard (homColoringCoDecomp n d)) ≤ n ^ maxGraphVertBagCard d :=
    max_le (Nat.one_le_pow _ _ hn) (maxVertexCard_homColoringCoDecomp_le hn d)
  refine (graphInLimAlg_steps_le hS (homColoringCoDecomp n d)).trans ?_
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)) (Nat.pow_le_pow_left hw 2))

/-- Linear-in-`|V|` FPT step bound for `homColoringDecideAlg` when
`Nat.card G.edgeSet ≤ D * Nat.card V` (`1 ≤ n`). -/
theorem homColoringDecideAlg_steps_le_of_edge_linear {n : ℕ} (hn : 1 ≤ n) {V : Type} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : BarycentricSubdivision G ⥤ FinSimpleGraphCat) {D : ℕ}
    (hD : Nat.card G.edgeSet ≤ D * Nat.card V) :
    (homColoringDecideAlg n G S hS d).steps (diagramOracle (homColoringCoDecomp n d)) ≤
      28 * (D + 1) * (n ^ maxGraphVertBagCard d) ^ Nat.card S *
        (n ^ maxGraphVertBagCard d) ^ 2 * max 1 (Nat.card V) := by
  dsimp only [homColoringDecideAlg]
  rw [QueryComplexity.OracleAlg.steps_map]
  have hw : max 1 (maxVertexCard (homColoringCoDecomp n d)) ≤ n ^ maxGraphVertBagCard d :=
    max_le (Nat.one_le_pow _ _ hn) (maxVertexCard_homColoringCoDecomp_le hn d)
  refine (graphInLimAlg_steps_le_of_edge_linear hS (homColoringCoDecomp n d) hD).trans ?_
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)) (Nat.pow_le_pow_left hw 2))

end Papers.arxiv_2605_24240

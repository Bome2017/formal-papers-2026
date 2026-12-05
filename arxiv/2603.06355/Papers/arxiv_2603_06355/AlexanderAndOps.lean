module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Fløystad, "The five-sequence of
   adjoints for combinatorial simplicial complexes", arXiv:2603.06355,
   https://arxiv.org/abs/2603.06355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06355.PosetsAndAdjoints
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.Order.UpperLower.Covering
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Alexander Duality, Simplicial Operations, and Injections

Formalization of Sections 5–7 (together with Erratum #3) of Gunnar Fløystad, *"The five-sequence
of adjoints for combinatorial simplicial complexes"* (`arXiv:2603.06355`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Poset and discrete-set Alexander duality (Section 5)**:
   - Poset isomorphism `tauPoset : (LowerSet P)ᵒᵈ ≃o LowerSet Pᵒᵈ` (also identified with
     `LowerSet.dualOrderIso.symm`) and order-reversing poset Alexander duality `posetAlexanderDual`,
     together with functorial commutation diagrams with `LowerSet.existsMap`, `LowerSet.comap`,
     and `LowerSet.forallMap`.
   - Complement anti-isomorphism `setComplOrderIso : (Set A)ᵒᵈ ≃o Set A` and discrete opposite
     identification `discreteAntichainOpOrderIso`, identifying `LowerSet.alexanderDual` with the
     three-step poset-duality composite (`alexanderDual_eq_comap_setComplOrderIso`) and verifying
     the set-level diagrams (`setComplOrderIso_setStar`, `setComplOrderIso_setBang`,
     `setComplOrderIso_setCore`) and simplicial-complex Alexander duality intertwining for all five
     functors (`scStarStar_alexanderDual`, `scStarBang_alexanderDual`, `scStarIBang_alexanderDual`,
     `scBangBang_alexanderDual`, `scIBangIBang_alexanderDual`).
2. **Simplicial complex terminology and covering relations (Section 6)**:
   - Full-simplex boundary `simplexBoundary`, covering characterizations `bot_covBy_iic_empty`,
     `covBy_bot_iff`, `simplexBoundary_covBy_top`, and `covBy_top_iff`.
   - Co-facets `IsCofacet` (minimal non-faces), Alexander duality with `LowerSet.IsFacet`, and the
     co-facet presentation `stanleyReisnerIdeal_eq_span_isCofacet` of the Stanley–Reisner ideal.
   - Simplicial `restriction`, `link`, `cone`, and embedded cone `coneOn` via
     `sumComplEquivOfInjective`.
3. **Injective vertex maps, Stanley–Reisner ideals, and Erratum #3 (Section 7)**:
   - Explicit formulas for `scStarBang` and `scStarIBang` on injections (specializing to
     `restriction` and `link`), and the corresponding Stanley–Reisner ideal identities
     `stanleyReisnerIdeal_scStarBang_of_injective` and
     `stanleyReisnerIdeal_scStarIBang_of_injective`.
   - Variable product ideals `varProductIdeal`, explicit descriptions and Stanley–Reisner ideals of
     `scBangBang`, `scStarStar`, and `scIBangIBang` along an injection, singleton-complement
     specializations, fiber intervals and retractions, and the repaired `scBangBang` ideal formula
     together with counterexamples for Erratum #3.

## Main declarations

- Section 5.1: `tauPoset`, `posetAlexanderDual`, `posetAlexanderDual_existsMap`,
  `posetAlexanderDual_comap`, `posetAlexanderDual_forallMap`
- Section 5.2: `setComplOrderIso`, `discreteAntichainOpOrderIso`,
  `alexanderDual_eq_comap_setComplOrderIso`, `setComplOrderIso_setStar`,
  `setComplOrderIso_setBang`, `setComplOrderIso_setCore`, `scStarStar_alexanderDual`,
  `scStarBang_alexanderDual`, `scStarIBang_alexanderDual`, `scBangBang_alexanderDual`,
  `scIBangIBang_alexanderDual`
- Section 6: `simplexBoundary`, `bot_covBy_iic_empty`, `covBy_bot_iff`,
  `simplexBoundary_covBy_top`, `covBy_top_iff`, `IsCofacet`, `isCofacet_coe_iff_isMinimalNonFace`,
  `stanleyReisnerIdeal_eq_span_isCofacet`, `restriction`, `link`, `cone`, `coneOn`,
  `sumComplEquivOfInjective`, `scStarStar_sumComplEquivOfInjective_cone`
- Section 7: `scStarBang_subtypeVal_eq_restriction`, `mem_scStarIBang_of_injective`,
  `scStarIBang_subtypeVal_eq_link`, `stanleyReisnerIdeal_scStarBang_of_injective`,
  `stanleyReisnerIdeal_scStarIBang_of_injective`, `varProductIdeal`,
  `varProductIdeal_eq_prod_span_X`, `mem_scBangBang_of_injective`, `mem_scIBangIBang_of_injective`,
  `stanleyReisnerIdeal_scStarStar_of_injective`, `stanleyReisnerIdeal_scBangBang_of_injective`,
  `stanleyReisnerIdeal_scIBangIBang_of_injective`,
  `erratum3_scBangBang_ideal_ne_varProduct_nonempty`,
  `erratum3_scBangBang_ideal_ne_varProduct_empty`, `mem_scBangBang_of_compl_range_eq_singleton`,
  `scIBangIBang_eq_of_compl_range_eq_singleton`, `scStarBang_eq_iff`, `scStarIBang_eq_iff`,
  `scStarBang_eq_iff_of_injective`, `scStarIBang_eq_iff_of_injective`

## Source correspondence

- `AdjSC.tex` (`arXiv:2603.06355`):
  - `\label{sec:alexD}`:
    - Section 5.1 (`\eqref{eq:AD-Piso}`, `\eqref{eq:alexD-CD}`): `tauPoset`, `posetAlexanderDual`,
      `posetAlexanderDual_existsMap`, `posetAlexanderDual_comap`, `posetAlexanderDual_forallMap`
    - Section 5.2 (`\eqref{eq:alexD-enhatt}`): `setComplOrderIso`, `discreteAntichainOpOrderIso`,
      `setComplOrderIso_eq_discrete_composite`, `alexanderDual_eq_comap_setComplOrderIso`,
      `setComplOrderIso_setStar`, `setComplOrderIso_setBang`, `setComplOrderIso_setCore`,
      `discreteAntichainOp_comap`, `discreteAntichainOp_existsMap`,
      `discreteAntichainOp_forallMap` (note `\eqref{eq:alexD-enhatt}` writes `f^¡` in place of
      `f^!` for `(f^{\mathrm{op}})^!`, whereas the subsequent diagrams use `(f^{\mathrm{op}})^¡`
      with `f^¡` and `setComplOrderIso` intertwines `setBang` with `setCore`)
    - `\label{pro:ad-ad}`: `scStarStar_alexanderDual`, `scStarBang_alexanderDual`,
      `scStarIBang_alexanderDual`, `scBangBang_alexanderDual`, `scIBangIBang_alexanderDual`
  - `\label{sec:term}`: `simplexBoundary`, `bot_covBy_iic_empty`, `covBy_bot_iff`,
    `simplexBoundary_covBy_top`, `covBy_top_iff`, `IsCofacet`,
    `isCofacet_coe_iff_isMinimalNonFace`, `stanleyReisnerIdeal_eq_span_isCofacet`, `restriction`,
    `link`, `cone`, `coneOn`, `sumComplEquivOfInjective`,
    `scStarStar_sumComplEquivOfInjective_cone`
  - `\label{sec:inj}`:
    - `\label{pro:inj-fp*}`: `scStarBang_subtypeVal_eq_restriction`,
      `mem_scStarBang_iff_mem_restriction_of_injective`, `mem_scStarIBang_of_injective`,
      `scStarIBang_subtypeVal_eq_link`
    - `\label{cor:inj-BA}`: `stanleyReisnerIdeal_scStarBang_of_injective`,
      `image_rename_stanleyReisnerIdeal_scStarBang_of_injective`,
      `stanleyReisnerIdeal_scStarIBang_of_injective`,
      `image_rename_stanleyReisnerIdeal_scStarIBang_of_injective`
    - Variable ideals and Proposition 7.3: `varProductIdeal`, `varProductIdeal_eq_prod_span_X`,
      `mem_scBangBang_of_injective`, `mem_scIBangIBang_of_injective`,
      `stanleyReisnerIdeal_scStarStar_of_injective`, `stanleyReisnerIdeal_scBangBang_of_injective`,
      `stanleyReisnerIdeal_scIBangIBang_of_injective`,
      `stanleyReisnerIdeal_scIBangIBang_of_injective_inf`
    - Corollary 7.4: `mem_scBangBang_of_compl_range_eq_singleton`,
      `scStarStar_eq_cone_unit_of_compl_range_eq_singleton`,
      `scIBangIBang_eq_of_compl_range_eq_singleton`
    - Remark 7.5: `scStarBang_eq_iff`, `scStarIBang_eq_iff`,
      `scBangBang_le_scStarStar_of_injective`, `scStarStar_le_scIBangIBang_of_injective`,
      `scStarBang_scBangBang_of_injective`, `scStarBang_scStarStar_of_injective`,
      `scStarIBang_scStarStar_of_injective`, `scStarIBang_scIBangIBang_of_injective`,
      `scStarBang_eq_iff_of_injective`, `scStarIBang_eq_iff_of_injective`

## Formalization Notes

- Erratum #3 (Section 7.2, Proposition 7.3 of `AdjSC.tex`,
  `arXiv:2603.06355`): the display for the Stanley–Reisner ideals of $f^{!!}(X)$, $f^{**}(X)$,
  and $f^{¡¡}(X)$ lists the ideal of $f^{!!}(X)$ as $(I_X) + (x^\bullet_E)$, where
  $(x^\bullet_E) = \prod_{e \in E} (x_e)$ is the monomial ideal generated by $\prod_{e \in E} x_e$.
  Because a subset $C \subseteq B$ lies in $f^{!!}(X)$ iff $C \subseteq A$ and $C \in X$,
  every variable $x_e$ ($e \in E = B \setminus A$) lies in $I_{f^{!!}(X)}$ individually, so
  the actual ideal is $(I_X) + (x^+_E) = (I_X) + \sum_{e \in E} (x_e)$
  (`stanleyReisnerIdeal_scBangBang_of_injective`). The printed formula $(I_X) + (x^\bullet_E)$
  disagrees both when $|E| \ge 2$ (`erratum3_scBangBang_ideal_ne_varProduct_nonempty`, witnessed on
  $A = \mathrm{Fin}\; 1$, $B = \mathrm{Fin}\; 3$, $X = \top$) and when $E = \emptyset$
  (`erratum3_scBangBang_ideal_ne_varProduct_empty`, witnessed on $A = B = \mathrm{Fin}\; 1$,
  $f = \mathrm{id}$, $X = \top$, where $(x^\bullet_\emptyset) = (1) = \top$ while
  $(x^+_\emptyset) = \bot$).
-/

@[expose] public section

namespace Papers.arxiv_2603_06355

/-! ### Section 5.1: Poset Alexander duality -/

section PosetAlexanderDuality

/-- Order isomorphism `(LowerSet P)ᵒᵈ ≃o LowerSet Pᵒᵈ` sending the dual of a down-set `D` to
the down-set `{p : Pᵒᵈ | OrderDual.ofDual p ∉ D}` in `Pᵒᵈ`. -/
def tauPoset (P : Type*) [Preorder P] : (LowerSet P)ᵒᵈ ≃o LowerSet Pᵒᵈ where
  toFun D :=
    { carrier := {p : Pᵒᵈ | OrderDual.ofDual p ∉ OrderDual.ofDual D}
      lower' := fun _ _ hpq hq hp ↦
        hq ((OrderDual.ofDual D).lower (OrderDual.ofDual_le_ofDual.mpr hpq) hp) }
  invFun E := OrderDual.toDual
    { carrier := {p : P | OrderDual.toDual p ∉ E}
      lower' := fun _ _ hpq hq hp ↦ hq (E.lower (OrderDual.toDual_le_toDual.mpr hpq) hp) }
  left_inv D := by apply OrderDual.toDual.symm.injective; ext p; exact not_not
  right_inv E := by ext p; exact not_not
  map_rel_iff' {D₁ D₂} := by
    change ({p : Pᵒᵈ | OrderDual.ofDual p ∉ OrderDual.ofDual D₁} : Set Pᵒᵈ) ⊆
        {p : Pᵒᵈ | OrderDual.ofDual p ∉ OrderDual.ofDual D₂} ↔
      OrderDual.ofDual D₂ ≤ OrderDual.ofDual D₁
    exact ⟨fun h p hp ↦ by by_contra hp₁; exact h hp₁ hp, fun h _ hp₁ hp₂ ↦ hp₁ (h hp₂)⟩

/-- Definitional formula for `tauPoset`. -/
theorem tauPoset_def (P : Type*) [Preorder P] (D : (LowerSet P)ᵒᵈ) :
    tauPoset P D =
      ⟨{p : Pᵒᵈ | OrderDual.ofDual p ∉ OrderDual.ofDual D},
        fun _ _ hpq hq hp ↦
          hq ((OrderDual.ofDual D).lower (OrderDual.ofDual_le_ofDual.mpr hpq) hp)⟩ := rfl
/-- Identification of `tauPoset P` with `LowerSet.dualOrderIso.symm`. -/
theorem tauPoset_eq_dualOrderIso_symm (P : Type*) [Preorder P] :
    tauPoset P = (LowerSet.dualOrderIso (P := P)).symm := by ext D p; rfl
/-- Membership criterion for `tauPoset P D`. -/
@[simp, grind =] theorem mem_tauPoset_iff {P : Type*} [Preorder P]
    {D : (LowerSet P)ᵒᵈ} {p : Pᵒᵈ} :
    p ∈ tauPoset P D ↔ OrderDual.ofDual p ∉ OrderDual.ofDual D := Iff.rfl
/-- Membership criterion for `OrderDual.ofDual ((tauPoset P).symm E)`. -/
@[simp, grind =] theorem mem_tauPoset_symm_iff {P : Type*} [Preorder P]
    {E : LowerSet Pᵒᵈ} {p : P} :
    p ∈ OrderDual.ofDual ((tauPoset P).symm E) ↔ OrderDual.toDual p ∉ E := Iff.rfl

/-- Poset Alexander duality `LowerSet P → LowerSet Pᵒᵈ`, sending `D` to
`{p : Pᵒᵈ | OrderDual.ofDual p ∉ D}`. -/
def posetAlexanderDual (P : Type*) [Preorder P] (D : LowerSet P) : LowerSet Pᵒᵈ :=
  tauPoset P (OrderDual.toDual D)
/-- Definitional formula for `posetAlexanderDual`. -/
theorem posetAlexanderDual_def (P : Type*) [Preorder P] (D : LowerSet P) :
    posetAlexanderDual P D = tauPoset P (OrderDual.toDual D) := rfl
/-- `posetAlexanderDual P` reverses inclusion of lower sets. -/
theorem posetAlexanderDual_antitone (P : Type*) [Preorder P] :
    Antitone (posetAlexanderDual P) :=
  fun _ _ h ↦ (tauPoset P).monotone (OrderDual.toDual_le_toDual.mpr h)

section PosetLemmas

variable {P : Type*} [Preorder P]

/-- Membership criterion for `posetAlexanderDual P D`. -/
@[simp, grind =] theorem mem_posetAlexanderDual_iff {D : LowerSet P} {p : Pᵒᵈ} :
    p ∈ posetAlexanderDual P D ↔ OrderDual.ofDual p ∉ D := Iff.rfl
/-- Membership in `(posetAlexanderDual P D).compl` matches `D`. -/
theorem mem_compl_posetAlexanderDual_iff {D : LowerSet P} {p : Pᵒᵈ} :
    p ∈ (posetAlexanderDual P D).compl ↔ OrderDual.ofDual p ∈ D := by
  rw [LowerSet.mem_compl_iff, mem_posetAlexanderDual_iff, not_not]
/-- Action of `posetAlexanderDual P` on complementary cut pairs. -/
theorem cutPair_posetAlexanderDual (D : LowerSet P) :
    cutPair (posetAlexanderDual P D) =
      (posetAlexanderDual P D, (posetAlexanderDual P D).compl) := rfl
/-- Inclusion order on `posetAlexanderDual P` reverses inclusion of lower sets. -/
@[simp, grind =] theorem posetAlexanderDual_le_posetAlexanderDual_iff {D₁ D₂ : LowerSet P} :
    posetAlexanderDual P D₁ ≤ posetAlexanderDual P D₂ ↔ D₂ ≤ D₁ :=
  (tauPoset P).map_rel_iff
/-- Double poset Alexander duality recovers membership in `D`. -/
theorem mem_posetAlexanderDual_posetAlexanderDual_iff {D : LowerSet P}
    {p : Pᵒᵈᵒᵈ} :
    p ∈ posetAlexanderDual Pᵒᵈ (posetAlexanderDual P D) ↔
      OrderDual.ofDual (OrderDual.ofDual p) ∈ D := by
  rw [mem_posetAlexanderDual_iff, mem_posetAlexanderDual_iff, not_not]
/-- Double poset Alexander duality pulls back along `OrderIso.dualDual P` to the identity. -/
theorem comap_dualDual_posetAlexanderDual (D : LowerSet P) :
    LowerSet.comap (OrderIso.dualDual P : P →o Pᵒᵈᵒᵈ)
      (posetAlexanderDual Pᵒᵈ (posetAlexanderDual P D)) = D := by
  refine SetLike.ext fun p ↦ ?_; simp
/-- Poset Alexander dual of `⊥` is `⊤`. -/
@[simp, grind =] theorem posetAlexanderDual_bot :
    posetAlexanderDual P (⊥ : LowerSet P) = ⊤ := by refine SetLike.ext fun p ↦ ?_; simp
/-- Poset Alexander dual of `⊤` is `⊥`. -/
@[simp, grind =] theorem posetAlexanderDual_top :
    posetAlexanderDual P (⊤ : LowerSet P) = ⊥ := by refine SetLike.ext fun p ↦ ?_; simp
/-- Poset Alexander duality exchanges `⊔` with `⊓`. -/
@[simp, grind =] theorem posetAlexanderDual_sup (D₁ D₂ : LowerSet P) :
    posetAlexanderDual P (D₁ ⊔ D₂) = posetAlexanderDual P D₁ ⊓ posetAlexanderDual P D₂ := by
  refine SetLike.ext fun p ↦ ?_; simp [not_or]
/-- Poset Alexander duality exchanges `⊓` with `⊔`. -/
@[simp, grind =] theorem posetAlexanderDual_inf (D₁ D₂ : LowerSet P) :
    posetAlexanderDual P (D₁ ⊓ D₂) = posetAlexanderDual P D₁ ⊔ posetAlexanderDual P D₂ := by
  refine SetLike.ext fun p ↦ ?_
  simp only [mem_posetAlexanderDual_iff, LowerSet.mem_inf_iff, LowerSet.mem_sup_iff, not_and_or]

end PosetLemmas

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Poset Alexander duality intertwines `LowerSet.existsMap f` with `LowerSet.forallMap f.dual`. -/
theorem posetAlexanderDual_existsMap (f : P →o Q) (D : LowerSet P) :
    posetAlexanderDual Q (LowerSet.existsMap f D) =
      LowerSet.forallMap f.dual (posetAlexanderDual P D) := by
  refine SetLike.ext fun q ↦ ?_
  simp only [mem_posetAlexanderDual_iff, LowerSet.mem_existsMap, LowerSet.mem_forallMap]
  exact ⟨fun h p hpq hpD ↦ h ⟨OrderDual.ofDual p, hpD, OrderDual.ofDual_le_ofDual.mp hpq⟩,
    fun h ⟨p, hpD, hqp⟩ ↦ h (OrderDual.toDual p) (OrderDual.toDual_le_toDual.mpr hqp) hpD⟩

/-- Poset Alexander duality intertwines `LowerSet.comap f` with `LowerSet.comap f.dual`. -/
theorem posetAlexanderDual_comap (f : P →o Q) (E : LowerSet Q) :
    posetAlexanderDual P (LowerSet.comap f E) =
      LowerSet.comap f.dual (posetAlexanderDual Q E) := rfl

/-- Poset Alexander duality intertwines `LowerSet.forallMap f` with `LowerSet.existsMap f.dual`. -/
theorem posetAlexanderDual_forallMap (f : P →o Q) (D : LowerSet P) :
    posetAlexanderDual Q (LowerSet.forallMap f D) =
      LowerSet.existsMap f.dual (posetAlexanderDual P D) := by
  refine SetLike.ext fun q ↦ ?_
  simp only [mem_posetAlexanderDual_iff, LowerSet.mem_forallMap, LowerSet.mem_existsMap]
  push Not
  constructor
  · rintro ⟨p, hfpq, hpD⟩
    exact ⟨OrderDual.toDual p, hpD, hfpq⟩
  · rintro ⟨p, hpD, hqp⟩
    exact ⟨OrderDual.ofDual p, hqp, hpD⟩

end PosetAlexanderDuality

/-! ### Section 5.2: Discrete-set Alexander duality and five-sequence intertwining -/

section DiscreteAlexanderDuality

/-- Complement order anti-isomorphism `(Set A)ᵒᵈ ≃o Set A` sending `OrderDual.toDual D` to `Dᶜ`. -/
def setComplOrderIso (A : Type*) : (Set A)ᵒᵈ ≃o Set A where
  toFun D := (OrderDual.ofDual D)ᶜ
  invFun D := OrderDual.toDual Dᶜ
  left_inv D := by apply OrderDual.toDual.symm.injective; exact compl_compl _
  right_inv D := compl_compl D
  map_rel_iff' {_ _} := Set.compl_subset_compl

/-- Definitional formula for `setComplOrderIso`. -/
theorem setComplOrderIso_def (A : Type*) (D : (Set A)ᵒᵈ) :
    setComplOrderIso A D = (OrderDual.ofDual D)ᶜ := rfl
/-- Evaluation of `setComplOrderIso A` at `D : (Set A)ᵒᵈ`. -/
@[simp, grind =] theorem setComplOrderIso_apply (A : Type*) (D : (Set A)ᵒᵈ) :
    setComplOrderIso A D = (OrderDual.ofDual D)ᶜ := rfl
/-- Evaluation of `(setComplOrderIso A).symm` at `D : Set A`. -/
@[simp, grind =] theorem setComplOrderIso_symm_apply (A : Type*) (D : Set A) :
    (setComplOrderIso A).symm D = OrderDual.toDual Dᶜ := rfl

/-- Order isomorphism identifying `(Order.DiscreteAntichain A)ᵒᵈ` with `Order.DiscreteAntichain A`
via `a^{\mathrm{op}} \mapsto a`. -/
def discreteAntichainOpOrderIso (A : Type*) :
    (Order.DiscreteAntichain A)ᵒᵈ ≃o Order.DiscreteAntichain A where
  toEquiv := OrderDual.ofDual
  map_rel_iff' {x y} := by
    change OrderDual.ofDual x ≤ OrderDual.ofDual y ↔ OrderDual.ofDual y ≤ OrderDual.ofDual x
    rw [Order.DiscreteAntichain.le_iff_eq, Order.DiscreteAntichain.le_iff_eq, eq_comm]

/-- Definitional formula for `discreteAntichainOpOrderIso`. -/
theorem discreteAntichainOpOrderIso_def (A : Type*) (x : (Order.DiscreteAntichain A)ᵒᵈ) :
    discreteAntichainOpOrderIso A x = OrderDual.ofDual x := rfl
/-- Evaluation of `discreteAntichainOpOrderIso A`. -/
@[simp, grind =] theorem discreteAntichainOpOrderIso_apply (A : Type*)
    (x : (Order.DiscreteAntichain A)ᵒᵈ) :
    discreteAntichainOpOrderIso A x = OrderDual.ofDual x := rfl
/-- Evaluation of `(discreteAntichainOpOrderIso A).symm`. -/
@[simp, grind =] theorem discreteAntichainOpOrderIso_symm_apply (A : Type*)
    (x : Order.DiscreteAntichain A) :
    (discreteAntichainOpOrderIso A).symm x = OrderDual.toDual x := rfl

/-- Identification of `setComplOrderIso A` with the composite of `posetAlexanderDual` on
`Order.DiscreteAntichain A` and `discreteAntichainOpOrderIso A`. -/
theorem setComplOrderIso_eq_discrete_composite (A : Type*) (D : (Set A)ᵒᵈ) :
    setComplOrderIso A D =
      lowerSetDiscreteOrderIso A
        (LowerSet.map (discreteAntichainOpOrderIso A)
          (posetAlexanderDual (Order.DiscreteAntichain A)
            ((lowerSetDiscreteOrderIso A).symm (OrderDual.ofDual D)))) := by
  ext a
  simp only [setComplOrderIso_apply, Set.mem_compl_iff, lowerSetDiscreteOrderIso_apply,
    Set.mem_ofPred_eq, LowerSet.mem_map, discreteAntichainOpOrderIso_symm_apply,
    mem_posetAlexanderDual_iff, OrderDual.ofDual_toDual, mem_lowerSetDiscreteOrderIso_symm_iff]

/-- `LowerSet.alexanderDual` agrees with the three-step poset-duality composite
`posetAlexanderDual (Set A)` followed by pullback along `(setComplOrderIso A).symm`. -/
theorem alexanderDual_eq_comap_setComplOrderIso (A : Type*) (X : LowerSet (Set A)) :
    X.alexanderDual =
      LowerSet.comap ((setComplOrderIso A).symm : Set A →o (Set A)ᵒᵈ)
        (posetAlexanderDual (Set A) X) := by
  refine SetLike.ext fun D ↦ ?_; simp

/-- Pulling back `X.alexanderDual` along `setComplOrderIso A` gives `posetAlexanderDual (Set A) X`.
-/
theorem comap_setComplOrderIso_alexanderDual (A : Type*) (X : LowerSet (Set A)) :
    LowerSet.comap (setComplOrderIso A : (Set A)ᵒᵈ →o Set A) X.alexanderDual =
      posetAlexanderDual (Set A) X := by
  refine SetLike.ext fun D ↦ ?_; simp

/-- Mapping `posetAlexanderDual (Set A) X` along `setComplOrderIso A` gives `X.alexanderDual`. -/
theorem map_setComplOrderIso_posetAlexanderDual (A : Type*) (X : LowerSet (Set A)) :
    LowerSet.map (setComplOrderIso A) (posetAlexanderDual (Set A) X) = X.alexanderDual := by
  refine SetLike.ext fun D ↦ ?_; simp [LowerSet.mem_map]

section Diagrams

variable {A B : Type*} (f : A → B)

/-- `setComplOrderIso` intertwines `(setStar f).dual` with `setStar f`. -/
theorem setComplOrderIso_setStar (C : (Set B)ᵒᵈ) :
    setStar f (setComplOrderIso B C) = setComplOrderIso A ((setStar f).dual C) := rfl
/-- `setComplOrderIso` intertwines `(setBang f).dual` with `setCore f`. -/
theorem setComplOrderIso_setBang (D : (Set A)ᵒᵈ) :
    setCore f (setComplOrderIso A D) = setComplOrderIso B ((setBang f).dual D) :=
  (compl_setBang f (OrderDual.ofDual D)).symm
/-- `setComplOrderIso` intertwines `(setCore f).dual` with `setBang f`. -/
theorem setComplOrderIso_setCore (D : (Set A)ᵒᵈ) :
    setBang f (setComplOrderIso A D) = setComplOrderIso B ((setCore f).dual D) :=
  (compl_setCore f (OrderDual.ofDual D)).symm

/-- On `Order.DiscreteAntichain`, `discreteAntichainOpOrderIso` intertwines pullbacks along
`(discreteAntichainMap f).dual` and `discreteAntichainMap f`. -/
theorem discreteAntichainOp_comap (J : LowerSet (Order.DiscreteAntichain B)ᵒᵈ) :
    LowerSet.map (discreteAntichainOpOrderIso A)
        (LowerSet.comap (discreteAntichainMap f).dual J) =
      LowerSet.comap (discreteAntichainMap f)
        (LowerSet.map (discreteAntichainOpOrderIso B) J) := by
  refine SetLike.ext fun x ↦ ?_
  simp only [LowerSet.mem_map, LowerSet.mem_comap, discreteAntichainOpOrderIso_symm_apply]; rfl

/-- On `Order.DiscreteAntichain`, `discreteAntichainOpOrderIso` intertwines existential pushforwards
along `(discreteAntichainMap f).dual` and `discreteAntichainMap f`. -/
theorem discreteAntichainOp_existsMap (I : LowerSet (Order.DiscreteAntichain A)ᵒᵈ) :
    LowerSet.map (discreteAntichainOpOrderIso B)
        (LowerSet.existsMap (discreteAntichainMap f).dual I) =
      LowerSet.existsMap (discreteAntichainMap f)
        (LowerSet.map (discreteAntichainOpOrderIso A) I) := by
  refine SetLike.ext fun y ↦ ?_
  simp only [LowerSet.mem_map, LowerSet.mem_existsMap, discreteAntichainOpOrderIso_symm_apply]
  constructor
  · rintro ⟨x', hx', hy⟩
    change (discreteAntichainMap f) (OrderDual.ofDual x') ≤ y at hy
    rw [Order.DiscreteAntichain.le_iff_eq] at hy
    exact ⟨OrderDual.ofDual x', hx', Order.DiscreteAntichain.le_iff_eq.mpr hy.symm⟩
  · rintro ⟨x, hx, hy⟩
    rw [Order.DiscreteAntichain.le_iff_eq] at hy
    refine ⟨OrderDual.toDual x, hx, ?_⟩
    change (discreteAntichainMap f) x ≤ y
    exact Order.DiscreteAntichain.le_iff_eq.mpr hy.symm

/-- On `Order.DiscreteAntichain`, `discreteAntichainOpOrderIso` intertwines universal pushforwards
along `(discreteAntichainMap f).dual` and `discreteAntichainMap f`. -/
theorem discreteAntichainOp_forallMap (I : LowerSet (Order.DiscreteAntichain A)ᵒᵈ) :
    LowerSet.map (discreteAntichainOpOrderIso B)
        (LowerSet.forallMap (discreteAntichainMap f).dual I) =
      LowerSet.forallMap (discreteAntichainMap f)
        (LowerSet.map (discreteAntichainOpOrderIso A) I) := by
  refine SetLike.ext fun y ↦ ?_
  simp only [LowerSet.mem_map, LowerSet.mem_forallMap, discreteAntichainOpOrderIso_symm_apply]
  constructor
  · intro h x hx
    rw [Order.DiscreteAntichain.le_iff_eq] at hx
    refine h (OrderDual.toDual x) ?_
    change y ≤ (discreteAntichainMap f) x
    exact Order.DiscreteAntichain.le_iff_eq.mpr hx.symm
  · intro h x' hx'
    change y ≤ (discreteAntichainMap f) (OrderDual.ofDual x') at hx'
    rw [Order.DiscreteAntichain.le_iff_eq] at hx'
    exact h (OrderDual.ofDual x') (Order.DiscreteAntichain.le_iff_eq.mpr hx'.symm)

end Diagrams

section PropAdAd

variable {A B : Type*} (f : A → B)

/-- `scStarStar f` commutes with Alexander duality:
`scStarStar f X.alexanderDual = (scStarStar f X).alexanderDual`. -/
theorem scStarStar_alexanderDual (X : LowerSet (Set A)) :
    scStarStar f X.alexanderDual = (scStarStar f X).alexanderDual := by
  refine SetLike.ext fun C ↦ ?_; simp [LowerSet.mem_alexanderDual_iff, mem_scStarStar_iff]

/-- `scStarBang f` and `scStarIBang f` are dual under Alexander duality:
`scStarBang f Y.alexanderDual = (scStarIBang f Y).alexanderDual`. -/
theorem scStarBang_alexanderDual (Y : LowerSet (Set B)) :
    scStarBang f Y.alexanderDual = (scStarIBang f Y).alexanderDual := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarBang_iff, LowerSet.mem_alexanderDual_iff, LowerSet.mem_alexanderDual_iff,
    mem_scStarIBang_iff, ← setBang_apply, compl_setBang]

/-- `scStarIBang f` and `scStarBang f` are dual under Alexander duality:
`scStarIBang f Y.alexanderDual = (scStarBang f Y).alexanderDual`. -/
theorem scStarIBang_alexanderDual (Y : LowerSet (Set B)) :
    scStarIBang f Y.alexanderDual = (scStarBang f Y).alexanderDual := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarIBang_iff, LowerSet.mem_alexanderDual_iff, LowerSet.mem_alexanderDual_iff,
    mem_scStarBang_iff, compl_setCore, setBang_apply]

/-- `scBangBang f` and `scIBangIBang f` are dual under Alexander duality:
`scBangBang f X.alexanderDual = (scIBangIBang f X).alexanderDual`. -/
theorem scBangBang_alexanderDual (X : LowerSet (Set A)) :
    scBangBang f X.alexanderDual = (scIBangIBang f X).alexanderDual := by
  refine SetLike.ext fun C ↦ ?_
  rw [mem_scBangBang_iff_eq, LowerSet.mem_alexanderDual_iff, mem_scIBangIBang_iff]
  push Not
  constructor
  · rintro ⟨D, hDX, rfl⟩
    refine ⟨Dᶜ, by rw [← setBang_apply, compl_setBang], ?_⟩
    simpa [LowerSet.mem_alexanderDual_iff] using hDX
  · rintro ⟨D, hDC, hDX⟩
    refine ⟨Dᶜ, by simpa [LowerSet.mem_alexanderDual_iff] using hDX, ?_⟩
    rw [← setBang_apply, ← compl_setCore, hDC, compl_compl]

/-- `scIBangIBang f` and `scBangBang f` are dual under Alexander duality:
`scIBangIBang f X.alexanderDual = (scBangBang f X).alexanderDual`. -/
theorem scIBangIBang_alexanderDual (X : LowerSet (Set A)) :
    scIBangIBang f X.alexanderDual = (scBangBang f X).alexanderDual :=
  LowerSet.alexanderDual_inj.mp (by
    rw [← scBangBang_alexanderDual f X.alexanderDual, LowerSet.alexanderDual_alexanderDual,
      LowerSet.alexanderDual_alexanderDual])

end PropAdAd

end DiscreteAlexanderDuality

/-! ### Section 6: Terminology for simplicial complexes -/

section Terminology

section BoundaryAndCovering

variable {A : Type*}

/-- The boundary `∂Δ(A)` of the full simplex on `A`, consisting of all proper subsets of `A`. -/
def simplexBoundary (A : Type*) : LowerSet (Set A) := LowerSet.Iio (Set.univ : Set A)
/-- Definitional formula for `simplexBoundary`. -/
theorem simplexBoundary_def (A : Type*) : simplexBoundary A = LowerSet.Iio (Set.univ : Set A) := rfl
/-- A subset `D : Set A` belongs to `simplexBoundary A` iff `D ≠ Set.univ`. -/
@[simp, grind =] theorem mem_simplexBoundary_iff (D : Set A) :
    D ∈ simplexBoundary A ↔ D ≠ Set.univ := by
  change D < Set.univ ↔ D ≠ Set.univ; exact lt_top_iff_ne_top
/-- `simplexBoundary A` is the Alexander dual of the principal complex `{∅}`. -/
theorem simplexBoundary_eq_alexanderDual_iic_empty (A : Type*) :
    simplexBoundary A = (LowerSet.Iic (∅ : Set A)).alexanderDual := by
  refine SetLike.ext fun D ↦ ?_; simp [mem_simplexBoundary_iff, Set.compl_empty_iff]
/-- The Alexander dual of `simplexBoundary A` is `{∅}`. -/
@[simp] theorem alexanderDual_simplexBoundary (A : Type*) :
    (simplexBoundary A).alexanderDual = LowerSet.Iic (∅ : Set A) := by
  rw [simplexBoundary_eq_alexanderDual_iic_empty, LowerSet.alexanderDual_alexanderDual]

/-- The unique atom `{∅}` covers `⊥` in `LowerSet (Set A)`. -/
theorem bot_covBy_iic_empty (A : Type*) :
    (⊥ : LowerSet (Set A)) ⋖ LowerSet.Iic (∅ : Set A) := by
  refine ⟨LowerSet.bot_lt_Iic, fun X hbot hX ↦ ?_⟩
  have hmem : (∅ : Set A) ∈ X := LowerSet.empty_mem_iff_ne_bot.mpr hbot.ne'
  have hle : LowerSet.Iic (∅ : Set A) ≤ X := fun D hD ↦ by
    change D ∈ LowerSet.Iic (∅ : Set A) at hD
    rw [LowerSet.mem_Iic_iff, Set.subset_empty_iff] at hD; exact hD ▸ hmem
  exact hX.ne (le_antisymm hX.le hle)

/-- `LowerSet.Iic (∅ : Set A)` is the unique cover of `⊥` in `LowerSet (Set A)`. -/
theorem covBy_bot_iff {X : LowerSet (Set A)} :
    (⊥ : LowerSet (Set A)) ⋖ X ↔ X = LowerSet.Iic (∅ : Set A) := by
  refine ⟨fun hcov ↦ ?_, fun h ↦ h ▸ bot_covBy_iic_empty A⟩
  have hmem : (∅ : Set A) ∈ X := LowerSet.empty_mem_iff_ne_bot.mpr hcov.lt.ne'
  have hle : LowerSet.Iic (∅ : Set A) ≤ X := fun D hD ↦ by
    change D ∈ LowerSet.Iic (∅ : Set A) at hD
    rw [LowerSet.mem_Iic_iff, Set.subset_empty_iff] at hD; exact hD ▸ hmem
  exact ((hcov.eq_or_eq LowerSet.bot_lt_Iic.le hle).resolve_left LowerSet.bot_lt_Iic.ne').symm

/-- `⊤` covers `simplexBoundary A` in `LowerSet (Set A)`. -/
theorem simplexBoundary_covBy_top (A : Type*) :
    simplexBoundary A ⋖ (⊤ : LowerSet (Set A)) := by
  have htop : LowerSet.Iic (Set.univ : Set A) = ⊤ := by refine SetLike.ext fun D ↦ ?_; simp
  have heq : LowerSet.eraseMax (LowerSet.Iic (Set.univ : Set A))
      (LowerSet.maximal_self_mem_Iic (Set.univ : Set A)) = simplexBoundary A := by
    rw [LowerSet.eraseMax_Iic_eq_Iio, simplexBoundary_def]
  rw [← heq, ← htop]; exact LowerSet.eraseMax_covBy _ _

/-- `simplexBoundary A` is the unique co-atom covered by `⊤` in `LowerSet (Set A)`. -/
theorem covBy_top_iff {X : LowerSet (Set A)} :
    X ⋖ (⊤ : LowerSet (Set A)) ↔ X = simplexBoundary A := by
  refine ⟨fun hcov ↦ ?_, fun h ↦ h ▸ simplexBoundary_covBy_top A⟩
  have hnot : (Set.univ : Set A) ∉ X := fun hu ↦ hcov.lt.ne (LowerSet.univ_mem_iff_eq_top.mp hu)
  have hle : X ≤ simplexBoundary A := fun D hD ↦ by
    change D ∈ simplexBoundary A; rw [mem_simplexBoundary_iff]; rintro rfl; exact hnot hD
  exact ((hcov.eq_or_eq hle (simplexBoundary_covBy_top A).lt.le).resolve_right
    (simplexBoundary_covBy_top A).lt.ne).symm

end BoundaryAndCovering

section Cofacets

variable {A : Type*}

/-- A subset `N : Set A` is a co-facet (minimal non-face) of `X : LowerSet (Set A)` if `N ∉ X`
and no proper subset of `N` is a non-face of `X`. -/
def IsCofacet (X : LowerSet (Set A)) (N : Set A) : Prop := Minimal (· ∉ X) N
/-- Definitional formula for `IsCofacet`. -/
theorem isCofacet_def (X : LowerSet (Set A)) (N : Set A) :
    IsCofacet X N = Minimal (· ∉ X) N := rfl
/-- Characterization of `IsCofacet X N`. -/
@[simp, grind =] theorem isCofacet_iff {X : LowerSet (Set A)} {N : Set A} :
    IsCofacet X N ↔ N ∉ X ∧ ∀ ⦃M : Set A⦄, M ∉ X → M ⊆ N → N ⊆ M := Iff.rfl
/-- Equality characterization of `IsCofacet X N`. -/
theorem isCofacet_iff_eq {X : LowerSet (Set A)} {N : Set A} :
    IsCofacet X N ↔ N ∉ X ∧ ∀ ⦃M : Set A⦄, M ∉ X → M ⊆ N → M = N :=
  ⟨fun ⟨hN, hmin⟩ ↦ ⟨hN, fun _ hM hMN ↦ Set.Subset.antisymm hMN (hmin hM hMN)⟩,
    fun ⟨hN, hmin⟩ ↦ ⟨hN, fun _ hM hMN ↦ (hmin hM hMN).ge⟩⟩

/-- For `N : Finset A`, `(N : Set A)` is a co-facet of `X` iff `N` is a minimal non-face of `X`. -/
theorem isCofacet_coe_iff_isMinimalNonFace {X : LowerSet (Set A)} {N : Finset A} :
    IsCofacet X (N : Set A) ↔ X.IsMinimalNonFace N := by
  rw [isCofacet_iff_eq, LowerSet.isMinimalNonFace_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin T hTN ↦ ?_, fun hmin M hMX hMN ↦ ?_⟩
  · by_contra hTX; exact hTN.ne (Finset.coe_inj.mp (hmin hTX (Finset.coe_subset.mpr hTN.subset)))
  · have hMfin : M.Finite := N.finite_toSet.subset hMN
    by_contra hne
    have hss : hMfin.toFinset ⊂ N :=
      Finset.coe_ssubset.mp (hMfin.coe_toFinset.symm ▸ ssubset_iff_subset_ne.mpr ⟨hMN, hne⟩)
    have hmem : (hMfin.toFinset : Set A) ∈ X := hmin hss
    rw [hMfin.coe_toFinset] at hmem; exact hMX hmem

/-- `N` is a co-facet of `X` iff `Nᶜ` is a facet of `X.alexanderDual`. -/
theorem isCofacet_compl_iff_isFacet_alexanderDual {X : LowerSet (Set A)} {N : Set A} :
    IsCofacet X N ↔ X.alexanderDual.IsFacet Nᶜ := by
  rw [isCofacet_iff, LowerSet.isFacet_iff, LowerSet.mem_alexanderDual_iff, compl_compl]
  refine and_congr_right fun _ ↦ ⟨fun h M hM hNM ↦ ?_, fun h M hM hMN ↦ ?_⟩
  · rw [LowerSet.mem_alexanderDual_iff] at hM
    exact Set.subset_compl_comm.mp (h hM (Set.compl_subset_comm.mp hNM))
  · have hMc : Mᶜ ∈ X.alexanderDual := by rwa [LowerSet.mem_alexanderDual_iff, compl_compl]
    exact Set.compl_subset_compl.mp (h hMc (Set.compl_subset_compl.mpr hMN))

/-- `F` is a facet of `X` iff `Fᶜ` is a co-facet of `X.alexanderDual`. -/
theorem isFacet_compl_iff_isCofacet_alexanderDual {X : LowerSet (Set A)} {F : Set A} :
    X.IsFacet F ↔ IsCofacet X.alexanderDual Fᶜ := by
  rw [isCofacet_compl_iff_isFacet_alexanderDual, compl_compl, LowerSet.alexanderDual_alexanderDual]

/-- `MvPolynomial.stanleyReisnerIdeal k X` is generated by squarefree monomials indexed by
co-facets of `X`. -/
theorem stanleyReisnerIdeal_eq_span_isCofacet (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k X =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {N : Finset A | IsCofacet X (N : Set A)}) := by
  rw [MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  congr 2; ext N; exact isCofacet_coe_iff_isMinimalNonFace.symm

/-- Over `[Finite A]`, `MvPolynomial.stanleyReisnerIdeal k X` is generated by the squarefree
monomials of finite sets corresponding to all co-facets `{N : Set A | IsCofacet X N}`. -/
theorem stanleyReisnerIdeal_eq_span_isCofacet_finite (k : Type*) [CommSemiring k] [Finite A]
    (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k X =
      Ideal.span ((fun N : Set A ↦ MvPolynomial.squarefreeMonomial k N.toFinite.toFinset) ''
        {N : Set A | IsCofacet X N}) := by
  rw [stanleyReisnerIdeal_eq_span_isCofacet]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN, rfl⟩
    exact ⟨(N : Set A), hN, congrArg (MvPolynomial.squarefreeMonomial k) (by ext a; simp)⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨N.toFinite.toFinset, by simpa [Set.Finite.coe_toFinset] using hN, rfl⟩

/-- Minimal generation property: over `[Nontrivial k]`, no co-facet monomial belongs to the ideal
spanned by the remaining co-facet monomials. -/
theorem squarefreeMonomial_notMem_span_isCofacet_erase {k : Type*} [CommSemiring k] [Nontrivial k]
    {X : LowerSet (Set A)} {N : Finset A} (hN : IsCofacet X (N : Set A)) :
    MvPolynomial.squarefreeMonomial k N ∉
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        ({M : Finset A | IsCofacet X (M : Set A)} \ {N})) := by
  classical
  intro hmem
  have himg : MvPolynomial.squarefreeMonomial k ''
      ({M : Finset A | IsCofacet X (M : Set A)} \ {N}) =
      (fun d : A →₀ ℕ ↦ MvPolynomial.monomial d (1 : k)) ''
        ((fun M : Finset A ↦ M.sum fun a ↦ Finsupp.single a 1) ''
          ({M : Finset A | IsCofacet X (M : Set A)} \ {N})) := by
    ext p; simp [Set.mem_image, MvPolynomial.squarefreeMonomial_eq_monomial]
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  obtain ⟨d, ⟨M, ⟨hM, hMN⟩, rfl⟩, hd⟩ := hmem (N.sum fun a ↦ Finsupp.single a 1) (by
    rw [MvPolynomial.support_squarefreeMonomial]; exact Finset.mem_singleton_self _)
  have hsub : (M : Set A) ⊆ (N : Set A) := by
    simpa [MvPolynomial.support_finset_sum_single_one] using
      MvPolynomial.finset_sum_single_one_le_iff.mp hd
  exact hMN (Finset.coe_inj.mp ((isCofacet_iff_eq.mp hN).2 hM.1 hsub))

end Cofacets

section Ops

variable {A B : Type*}

/-- Restriction `X|_E` of a simplicial complex `X : LowerSet (Set A)` to `E : Set A`. -/
def restriction (X : LowerSet (Set A)) (E : Set A) : LowerSet (Set E) where
  carrier := {F : Set E | Subtype.val '' F ∈ X}
  lower' _ _ hGF hF := X.lower (Set.image_mono hGF) hF
/-- Definitional formula for `restriction`. -/
theorem restriction_def (X : LowerSet (Set A)) (E : Set A) :
    restriction X E = ⟨{F : Set E | Subtype.val '' F ∈ X},
      fun _ _ hGF hF ↦ X.lower (Set.image_mono hGF) hF⟩ := rfl
/-- Carrier set of `restriction X E`. -/
@[simp, grind =] theorem coe_restriction (X : LowerSet (Set A)) (E : Set A) :
    (restriction X E : Set (Set E)) = {F : Set E | Subtype.val '' F ∈ X} := rfl
/-- Membership criterion for `restriction X E`. -/
@[simp, grind =] theorem mem_restriction_iff {X : LowerSet (Set A)} {E : Set A} {F : Set E} :
    F ∈ restriction X E ↔ Subtype.val '' F ∈ X := Iff.rfl
/-- `restriction` is monotone in `X`. -/
theorem restriction_mono {X₁ X₂ : LowerSet (Set A)} (h : X₁ ≤ X₂) (E : Set A) :
    restriction X₁ E ≤ restriction X₂ E := fun _ hF ↦ h hF
/-- Restriction of `⊥` is `⊥`. -/
@[simp, grind =] theorem restriction_bot (E : Set A) :
    restriction (⊥ : LowerSet (Set A)) E = ⊥ := rfl
/-- Restriction of `⊤` is `⊤`. -/
@[simp, grind =] theorem restriction_top (E : Set A) :
    restriction (⊤ : LowerSet (Set A)) E = ⊤ := rfl
/-- Restriction preserves `⊔`. -/
@[simp, grind =] theorem restriction_sup (X₁ X₂ : LowerSet (Set A)) (E : Set A) :
    restriction (X₁ ⊔ X₂) E = restriction X₁ E ⊔ restriction X₂ E := rfl
/-- Restriction preserves `⊓`. -/
@[simp, grind =] theorem restriction_inf (X₁ X₂ : LowerSet (Set A)) (E : Set A) :
    restriction (X₁ ⊓ X₂) E = restriction X₁ E ⊓ restriction X₂ E := rfl

/-- Link `lk_E(X)` of `E : Set A` in `X : LowerSet (Set A)`, as a complex on `↥Eᶜ`. -/
def link (X : LowerSet (Set A)) (E : Set A) : LowerSet (Set ↥Eᶜ) where
  carrier := {F : Set ↥Eᶜ | Subtype.val '' F ∪ E ∈ X}
  lower' _ _ hGF hF := X.lower (Set.union_subset_union_left E (Set.image_mono hGF)) hF
/-- Definitional formula for `link`. -/
theorem link_def (X : LowerSet (Set A)) (E : Set A) :
    link X E = ⟨{F : Set ↥Eᶜ | Subtype.val '' F ∪ E ∈ X},
      fun _ _ hGF hF ↦ X.lower (Set.union_subset_union_left E (Set.image_mono hGF)) hF⟩ := rfl
/-- Carrier set of `link X E`. -/
@[simp, grind =] theorem coe_link (X : LowerSet (Set A)) (E : Set A) :
    (link X E : Set (Set ↥Eᶜ)) = {F : Set ↥Eᶜ | Subtype.val '' F ∪ E ∈ X} := rfl
/-- Membership criterion for `link X E`. -/
@[simp, grind =] theorem mem_link_iff {X : LowerSet (Set A)} {E : Set A} {F : Set ↥Eᶜ} :
    F ∈ link X E ↔ Subtype.val '' F ∪ E ∈ X := Iff.rfl
/-- If `E ∉ X`, then `link X E = ⊥`. -/
theorem link_eq_bot_of_notMem {X : LowerSet (Set A)} {E : Set A} (hE : E ∉ X) :
    link X E = ⊥ := by
  refine SetLike.ext fun F ↦ ?_; simp only [mem_link_iff, LowerSet.notMem_bot, iff_false]
  exact fun hmem ↦ hE (X.lower Set.subset_union_right hmem)
/-- `link` is monotone in `X`. -/
theorem link_mono {X₁ X₂ : LowerSet (Set A)} (h : X₁ ≤ X₂) (E : Set A) :
    link X₁ E ≤ link X₂ E := fun _ hF ↦ h hF
/-- Link in `⊥` is `⊥`. -/
@[simp, grind =] theorem link_bot (E : Set A) : link (⊥ : LowerSet (Set A)) E = ⊥ := rfl
/-- Link in `⊤` is `⊤`. -/
@[simp, grind =] theorem link_top (E : Set A) : link (⊤ : LowerSet (Set A)) E = ⊤ := rfl
/-- Link preserves `⊔`. -/
@[simp, grind =] theorem link_sup (X₁ X₂ : LowerSet (Set A)) (E : Set A) :
    link (X₁ ⊔ X₂) E = link X₁ E ⊔ link X₂ E := rfl
/-- Link preserves `⊓`. -/
@[simp, grind =] theorem link_inf (X₁ X₂ : LowerSet (Set A)) (E : Set A) :
    link (X₁ ⊓ X₂) E = link X₁ E ⊓ link X₂ E := rfl

/-- Union presentation of membership in `LowerSet.sumJoin`: `S ∈ X.sumJoin Y` iff `S` is a union
of images `Sum.inl '' F ∪ Sum.inr '' G` with `F ∈ X` and `G ∈ Y`. -/
theorem mem_sumJoin_iff_exists_union (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (S : Set (A ⊕ B)) :
    S ∈ X.sumJoin Y ↔ ∃ F ∈ X, ∃ G ∈ Y, S = Sum.inl '' F ∪ Sum.inr '' G := by
  rw [LowerSet.mem_sumJoin_iff]
  constructor
  · rintro ⟨hX, hY⟩; refine ⟨Sum.inl ⁻¹' S, hX, Sum.inr ⁻¹' S, hY, ?_⟩
    ext x; rcases x with a | b <;> simp
  · rintro ⟨F, hF, G, hG, rfl⟩
    have hL : Sum.inl ⁻¹' (Sum.inl '' F ∪ Sum.inr '' G) = F := by
      ext a; simp [Set.mem_preimage, Set.mem_image]
    have hR : Sum.inr ⁻¹' (Sum.inl '' F ∪ Sum.inr '' G) = G := by
      ext b; simp [Set.mem_preimage, Set.mem_image]
    rw [hL, hR]; exact ⟨hF, hG⟩

/-- Cone `cone_B(X)` over `B` of a simplicial complex `X : LowerSet (Set A)`, defined as
`X.sumJoin (⊤ : LowerSet (Set B))`. -/
def cone (X : LowerSet (Set A)) (B : Type*) : LowerSet (Set (A ⊕ B)) :=
  X.sumJoin (⊤ : LowerSet (Set B))
/-- Definitional formula for `cone`. -/
theorem cone_def (X : LowerSet (Set A)) (B : Type*) :
    cone X B = X.sumJoin (⊤ : LowerSet (Set B)) := rfl
/-- Membership criterion for `cone X B`. -/
@[simp, grind =] theorem mem_cone_iff {X : LowerSet (Set A)} {B : Type*} {S : Set (A ⊕ B)} :
    S ∈ cone X B ↔ Sum.inl ⁻¹' S ∈ X := by simp [cone_def]
/-- `cone` is monotone in `X`. -/
theorem cone_mono {X₁ X₂ : LowerSet (Set A)} (h : X₁ ≤ X₂) (B : Type*) :
    cone X₁ B ≤ cone X₂ B := LowerSet.sumJoin_mono h le_rfl
/-- Cone of `⊥` is `⊥`. -/
@[simp, grind =] theorem cone_bot (B : Type*) :
    cone (⊥ : LowerSet (Set A)) B = ⊥ := by refine SetLike.ext fun S ↦ ?_; simp
/-- Cone of `⊤` is `⊤`. -/
@[simp, grind =] theorem cone_top (B : Type*) :
    cone (⊤ : LowerSet (Set A)) B = ⊤ := by refine SetLike.ext fun S ↦ ?_; simp
/-- Cone preserves `⊔`. -/
@[simp, grind =] theorem cone_sup (X₁ X₂ : LowerSet (Set A)) (B : Type*) :
    cone (X₁ ⊔ X₂) B = cone X₁ B ⊔ cone X₂ B := by refine SetLike.ext fun S ↦ ?_; simp
/-- Cone preserves `⊓`. -/
@[simp, grind =] theorem cone_inf (X₁ X₂ : LowerSet (Set A)) (B : Type*) :
    cone (X₁ ⊓ X₂) B = cone X₁ B ⊓ cone X₂ B := by refine SetLike.ext fun S ↦ ?_; simp
/-- Alexander duality commutes with coning. -/
@[simp] theorem alexanderDual_cone (X : LowerSet (Set A)) (B : Type*) :
    (cone X B).alexanderDual = cone X.alexanderDual B :=
  LowerSet.alexanderDual_sumJoin_top_right X

/-- Cone `cone_E(X)` embedded on `B` along `f : A → B`, defined as `scStarStar f X`. -/
def coneOn (f : A → B) (X : LowerSet (Set A)) : LowerSet (Set B) := scStarStar f X
/-- Definitional formula for `coneOn`. -/
theorem coneOn_def (f : A → B) (X : LowerSet (Set A)) : coneOn f X = scStarStar f X := rfl
/-- Equivalence `scStarStar f X = coneOn f X`. -/
theorem scStarStar_eq_coneOn (f : A → B) (X : LowerSet (Set A)) : scStarStar f X = coneOn f X := rfl
/-- Membership criterion for `coneOn f X`. -/
@[simp, grind =] theorem mem_coneOn_iff {f : A → B} {X : LowerSet (Set A)} {C : Set B} :
    C ∈ coneOn f X ↔ f ⁻¹' C ∈ X := Iff.rfl

/-- Canonical bijection `A ⊕ ↥(Set.range f)ᶜ ≃ B` associated to an injection `f : A → B`. -/
noncomputable def sumComplEquivOfInjective {f : A → B} (hf : Function.Injective f) :
    A ⊕ ↥(Set.range f)ᶜ ≃ B := by
  classical
  exact ((Equiv.ofInjective f hf).sumCongr (Equiv.refl ↥(Set.range f)ᶜ)).trans
    (Equiv.Set.sumCompl (Set.range f))
/-- Action of `sumComplEquivOfInjective hf` on `Sum.inl a`. -/
@[simp, grind =] theorem sumComplEquivOfInjective_apply_inl {f : A → B}
    (hf : Function.Injective f) (a : A) :
    sumComplEquivOfInjective hf (Sum.inl a) = f a := rfl
/-- Action of `sumComplEquivOfInjective hf` on `Sum.inr b`. -/
@[simp, grind =] theorem sumComplEquivOfInjective_apply_inr {f : A → B}
    (hf : Function.Injective f) (b : ↥(Set.range f)ᶜ) :
    sumComplEquivOfInjective hf (Sum.inr b) = b.1 := rfl
/-- Action of `(sumComplEquivOfInjective hf).symm` on `f a`. -/
@[simp] theorem sumComplEquivOfInjective_symm_apply_map {f : A → B}
    (hf : Function.Injective f) (a : A) :
    (sumComplEquivOfInjective hf).symm (f a) = Sum.inl a :=
  (sumComplEquivOfInjective hf).symm_apply_eq.mpr rfl
/-- Action of `(sumComplEquivOfInjective hf).symm` on `b ∉ Set.range f`. -/
@[simp] theorem sumComplEquivOfInjective_symm_apply_compl {f : A → B}
    (hf : Function.Injective f) (b : ↥(Set.range f)ᶜ) :
    (sumComplEquivOfInjective hf).symm b.1 = Sum.inr b :=
  (sumComplEquivOfInjective hf).symm_apply_eq.mpr rfl

/-- `coneOn f X` is obtained from `cone X ↥(Set.range f)ᶜ` via `scStarStar` along
`sumComplEquivOfInjective hf`. -/
theorem scStarStar_sumComplEquivOfInjective_cone {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarStar (sumComplEquivOfInjective hf) (cone X ↥(Set.range f)ᶜ) = coneOn f X := by
  refine SetLike.ext fun C ↦ ?_; rw [mem_scStarStar_iff, mem_cone_iff, mem_coneOn_iff]
  change (fun a : A ↦ sumComplEquivOfInjective hf (Sum.inl a)) ⁻¹' C ∈ X ↔ f ⁻¹' C ∈ X; simp

/-- Pulling back `coneOn f X` along `(sumComplEquivOfInjective hf).symm` recovers
`cone X ↥(Set.range f)ᶜ`. -/
theorem scStarStar_sumComplEquivOfInjective_symm_coneOn {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarStar (sumComplEquivOfInjective hf).symm (coneOn f X) = cone X ↥(Set.range f)ᶜ := by
  rw [← scStarStar_sumComplEquivOfInjective_cone hf X, ← scStarStar_comp_apply]
  have hcomp : (sumComplEquivOfInjective hf).symm ∘ sumComplEquivOfInjective hf = id := by
    ext x; simp
  rw [hcomp, scStarStar_id]; rfl

end Ops

end Terminology

/-! ### Section 7: Injections, Stanley–Reisner ideals, and Erratum #3 -/

section Injections

section PropAndCor

variable {A B : Type*}

/-- Along subtype inclusion `Subtype.val : ↥E → B`, `scStarBang` computes `restriction Y E`. -/
theorem scStarBang_subtypeVal_eq_restriction (Y : LowerSet (Set B)) (E : Set B) :
    scStarBang (Subtype.val : ↥E → B) Y = restriction Y E := by
  refine SetLike.ext fun F ↦ ?_; simp [mem_scStarBang_iff]

/-- For an injection `f : A → B`, `scStarBang f Y` identifies via `Equiv.ofInjective f hf` with
`restriction Y (Set.range f)`. -/
theorem mem_scStarBang_iff_mem_restriction_of_injective {f : A → B} (hf : Function.Injective f)
    (Y : LowerSet (Set B)) (D : Set A) :
    D ∈ scStarBang f Y ↔ (Equiv.ofInjective f hf) '' D ∈ restriction Y (Set.range f) := by
  rw [mem_scStarBang_iff, mem_restriction_iff, Set.image_image]; rfl

/-- For an injection `f : A → B`, `D ∈ scStarIBang f Y` iff `f '' D ∪ (Set.range f)ᶜ ∈ Y`. -/
theorem mem_scStarIBang_of_injective {f : A → B} (hf : Function.Injective f)
    (Y : LowerSet (Set B)) (D : Set A) :
    D ∈ scStarIBang f Y ↔ f '' D ∪ (Set.range f)ᶜ ∈ Y := by
  rw [mem_scStarIBang_iff, setCore_eq_of_injective hf]

/-- Along `Subtype.val : ↥Eᶜ → B`, `scStarIBang` computes the link `link Y E`. -/
theorem scStarIBang_subtypeVal_eq_link (Y : LowerSet (Set B)) (E : Set B) :
    scStarIBang (Subtype.val : ↥Eᶜ → B) Y = link Y E := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_scStarIBang_of_injective Subtype.val_injective, mem_link_iff, Subtype.range_val,
    compl_compl]

/-- Along `Subtype.val : ↥E → B`, `D ∈ scStarIBang Subtype.val Y` iff `Subtype.val '' D ∪ Eᶜ ∈ Y`.
-/
theorem mem_scStarIBang_subtypeVal_iff (Y : LowerSet (Set B)) (E : Set B) (F : Set ↥E) :
    F ∈ scStarIBang (Subtype.val : ↥E → B) Y ↔ Subtype.val '' F ∪ Eᶜ ∈ Y := by
  rw [mem_scStarIBang_of_injective Subtype.val_injective, Subtype.range_val]

private theorem support_mapDomain_injective_apply {f : A → B} (hf : Function.Injective f)
    (m : A →₀ ℕ) :
    ((m.mapDomain f).support : Set B) = f '' (m.support : Set A) := by
  change ((m.mapDomain (⟨f, hf⟩ : A ↪ B)).support : Set B) =
    (⟨f, hf⟩ : A ↪ B) '' (m.support : Set A)
  rw [Finsupp.support_mapDomain_embedding, Finset.coe_map]

private theorem mem_support_rename_iff_of_injective {k : Type*} [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (p : MvPolynomial A k) (n : B →₀ ℕ) :
    n ∈ (MvPolynomial.rename f p).support ↔ ∃ m ∈ p.support, Finsupp.mapDomain f m = n := by
  classical
  rw [MvPolynomial.support_rename_of_injective hf, Finset.mem_image]

/-- For an injection `f : A → B`, the Stanley–Reisner ideal of `scStarBang f Y` is the contraction
`(stanleyReisnerIdeal k Y).comap (MvPolynomial.rename f)`. -/
theorem stanleyReisnerIdeal_scStarBang_of_injective (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarBang f Y) =
      (MvPolynomial.stanleyReisnerIdeal k Y).comap
        (MvPolynomial.rename (R := k) f).toRingHom := by
  ext p
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.mem_stanleyReisnerIdeal_iff, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  constructor
  · intro hp n hn
    obtain ⟨m, hm, rfl⟩ := (mem_support_rename_iff_of_injective hf p n).mp hn
    rw [support_mapDomain_injective_apply hf]
    exact (mem_scStarBang_iff f Y (m.support : Set A)).not.mp (hp m hm)
  · intro hp m hm
    rw [mem_scStarBang_iff, ← support_mapDomain_injective_apply hf]
    exact hp (Finsupp.mapDomain f m) ((mem_support_rename_iff_of_injective hf p _).mpr ⟨m, hm, rfl⟩)

/-- Image form of `stanleyReisnerIdeal_scStarBang_of_injective`: inside `MvPolynomial B k`,
`rename f '' I_{f^{*!}(Y)} = I_Y ∩ range (rename f)`. -/
theorem image_rename_stanleyReisnerIdeal_scStarBang_of_injective (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (Y : LowerSet (Set B)) :
    MvPolynomial.rename f ''
        (MvPolynomial.stanleyReisnerIdeal k (scStarBang f Y) : Set (MvPolynomial A k)) =
      (MvPolynomial.stanleyReisnerIdeal k Y : Set (MvPolynomial B k)) ∩
        Set.range (MvPolynomial.rename f) := by
  ext q; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_range]
  rw [stanleyReisnerIdeal_scStarBang_of_injective k hf Y]
  exact ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ ⟨Ideal.mem_comap.mp hp, p, rfl⟩,
    fun ⟨hq, p, hp⟩ ↦ ⟨p, Ideal.mem_comap.mpr (hp ▸ hq), hp⟩⟩

private theorem mem_support_mul_monomial_one_iff {k : Type*} [CommSemiring k]
    (q : MvPolynomial B k) (e n : B →₀ ℕ) :
    n ∈ (q * MvPolynomial.monomial e (1 : k)).support ↔ ∃ d ∈ q.support, d + e = n := by
  constructor
  · intro hn
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial'] at hn
    split_ifs at hn with hle
    · rw [mul_one] at hn
      exact ⟨n - e, MvPolynomial.mem_support_iff.mpr hn, tsub_add_cancel_of_le hle⟩
    · exact absurd rfl hn
  · rintro ⟨d, hd, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial, mul_one]
    exact MvPolynomial.mem_support_iff.mp hd

private theorem support_add_nat_coe (u v : B →₀ ℕ) :
    ((u + v).support : Set B) = (u.support : Set B) ∪ (v.support : Set B) := by
  ext b
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, Set.mem_union]
  omega

/-- General finset form of the `scStarIBang` Stanley–Reisner ideal formula: for an injection
`f : A → B` and a finite complement `E : Finset B` with `(E : Set B) = (Set.range f)ᶜ`,
`I_{f^{*¡}(Y)} = (I_Y : x_E) ∩ k[x_A]`. -/
theorem stanleyReisnerIdeal_scStarIBang_of_injective_finset (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (E : Finset B)
    (hE : (E : Set B) = (Set.range f)ᶜ) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) =
      ((MvPolynomial.stanleyReisnerIdeal k Y).colon
          {MvPolynomial.squarefreeMonomial k E}).comap
        (MvPolynomial.rename (R := k) f).toRingHom := by
  let eE : B →₀ ℕ := E.sum fun b ↦ Finsupp.single b 1
  have heE_supp : (eE.support : Set B) = (Set.range f)ᶜ := by
    dsimp [eE]; rw [MvPolynomial.support_finset_sum_single_one, hE]
  ext p
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.squarefreeMonomial_eq_monomial,
    MvPolynomial.mem_stanleyReisnerIdeal_iff, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  constructor
  · intro hp n hn
    obtain ⟨d, hd, rfl⟩ := (mem_support_mul_monomial_one_iff (MvPolynomial.rename f p) eE n).mp hn
    obtain ⟨m, hm, rfl⟩ := (mem_support_rename_iff_of_injective hf p d).mp hd
    rw [support_add_nat_coe, support_mapDomain_injective_apply hf, heE_supp]
    exact (mem_scStarIBang_of_injective hf Y (m.support : Set A)).not.mp (hp m hm)
  · intro hp m hm
    rw [mem_scStarIBang_of_injective hf, ← support_mapDomain_injective_apply hf, ← heE_supp,
      ← support_add_nat_coe]
    refine hp (Finsupp.mapDomain f m + eE) ?_
    rw [mem_support_mul_monomial_one_iff]
    exact ⟨Finsupp.mapDomain f m,
      (mem_support_rename_iff_of_injective hf p _).mpr ⟨m, hm, rfl⟩, rfl⟩

/-- Over `[Finite B]`, for an injection `f : A → B`, the Stanley–Reisner ideal of
`scStarIBang f Y` equals `((stanleyReisnerIdeal k Y).colon {x_E}).comap (rename f)` where
`E = (Set.range f)ᶜ`. -/
theorem stanleyReisnerIdeal_scStarIBang_of_injective (k : Type*) [CommSemiring k] [Finite B]
    {f : A → B} (hf : Function.Injective f) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) =
      ((MvPolynomial.stanleyReisnerIdeal k Y).colon
          {MvPolynomial.squarefreeMonomial k ((Set.range f)ᶜ).toFinite.toFinset}).comap
        (MvPolynomial.rename (R := k) f).toRingHom :=
  stanleyReisnerIdeal_scStarIBang_of_injective_finset k hf ((Set.range f)ᶜ).toFinite.toFinset
    (Set.Finite.coe_toFinset _) Y

/-- Image form of `stanleyReisnerIdeal_scStarIBang_of_injective`: inside `MvPolynomial B k`,
`rename f '' I_{f^{*¡}(Y)} = (I_Y : x_E) ∩ range (rename f)`. -/
theorem image_rename_stanleyReisnerIdeal_scStarIBang_of_injective (k : Type*) [CommSemiring k]
    [Finite B] {f : A → B} (hf : Function.Injective f) (Y : LowerSet (Set B)) :
    MvPolynomial.rename f ''
        (MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) : Set (MvPolynomial A k)) =
      ((MvPolynomial.stanleyReisnerIdeal k Y).colon
          {MvPolynomial.squarefreeMonomial k ((Set.range f)ᶜ).toFinite.toFinset} :
          Set (MvPolynomial B k)) ∩
        Set.range (MvPolynomial.rename f) := by
  ext q; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_range]
  rw [stanleyReisnerIdeal_scStarIBang_of_injective k hf Y]
  exact ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ ⟨Ideal.mem_comap.mp hp, p, rfl⟩,
    fun ⟨hq, p, hp⟩ ↦ ⟨p, Ideal.mem_comap.mpr (hp ▸ hq), hp⟩⟩

end PropAndCor

section VariableIdeals

variable {ι : Type*}

/-- `MvPolynomial.coordVarIdeal R E` equals the ideal sum `⨆ e ∈ E, Ideal.span {X e}`. -/
theorem coordVarIdeal_eq_iSup_span (R : Type*) [CommSemiring R] (E : Set ι) :
    MvPolynomial.coordVarIdeal R E =
      ⨆ e ∈ E, Ideal.span {(MvPolynomial.X e : MvPolynomial ι R)} := by
  rw [MvPolynomial.coordVarIdeal_def]
  have himg : (MvPolynomial.X '' E : Set (MvPolynomial ι R)) =
      ⋃ e ∈ E, ({MvPolynomial.X e} : Set (MvPolynomial ι R)) := by
    ext p; simp [eq_comm]
  rw [himg]
  exact Submodule.span_iUnion₂ fun e _ ↦ ({MvPolynomial.X e} : Set (MvPolynomial ι R))

/-- The monomial product ideal `(x^\bullet_E) = Ideal.span {squarefreeMonomial R E}` associated
to a finite subset `E : Finset ι`. -/
noncomputable def varProductIdeal (R : Type*) [CommSemiring R] {ι : Type*} (E : Finset ι) :
    Ideal (MvPolynomial ι R) :=
  Ideal.span {MvPolynomial.squarefreeMonomial R E}
/-- Definitional formula for `varProductIdeal`. -/
theorem varProductIdeal_def (R : Type*) [CommSemiring R] (E : Finset ι) :
    varProductIdeal R E = Ideal.span {MvPolynomial.squarefreeMonomial R E} := rfl
/-- The variable product ideal of `∅` is `⊤`. -/
@[simp, grind =] theorem varProductIdeal_empty (R : Type*) [CommSemiring R] :
    varProductIdeal R (∅ : Finset ι) = ⊤ := by
  rw [varProductIdeal_def, MvPolynomial.squarefreeMonomial_empty, Ideal.span_singleton_one]
/-- The variable product ideal of a singleton `{i}` is `Ideal.span {X i}`. -/
@[simp, grind =] theorem varProductIdeal_singleton (R : Type*) [CommSemiring R] (i : ι) :
    varProductIdeal R ({i} : Finset ι) = Ideal.span {(MvPolynomial.X i : MvPolynomial ι R)} := by
  rw [varProductIdeal_def, MvPolynomial.squarefreeMonomial_singleton]
/-- `varProductIdeal R E` equals the ideal product `∏ e ∈ E, Ideal.span {X e}`. -/
theorem varProductIdeal_eq_prod_span_X (R : Type*) [CommSemiring R] (E : Finset ι) :
    varProductIdeal R E = ∏ e ∈ E, Ideal.span {(MvPolynomial.X e : MvPolynomial ι R)} := by
  rw [varProductIdeal_def, MvPolynomial.squarefreeMonomial_def, Ideal.prod_span_singleton]
/-- Divisibility criterion for membership in `varProductIdeal R E`. -/
theorem mem_varProductIdeal_iff_dvd {R : Type*} [CommSemiring R] {E : Finset ι}
    {p : MvPolynomial ι R} :
    p ∈ varProductIdeal R E ↔ MvPolynomial.squarefreeMonomial R E ∣ p :=
  Ideal.mem_span_singleton
/-- Monomial support criterion for membership in `varProductIdeal R E`: `p ∈ varProductIdeal R E`
iff `(E : Set ι) ⊆ m.support` for every `m ∈ p.support`. -/
@[simp, grind =] theorem mem_varProductIdeal_iff {R : Type*} [CommSemiring R] {E : Finset ι}
    {p : MvPolynomial ι R} :
    p ∈ varProductIdeal R E ↔ ∀ m ∈ p.support, (E : Set ι) ⊆ m.support := by
  rw [varProductIdeal_def, MvPolynomial.squarefreeMonomial_eq_monomial,
    ← Set.image_singleton (f := fun s : ι →₀ ℕ ↦ MvPolynomial.monomial s (1 : R)),
    MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ ↦ ?_
  simp [MvPolynomial.finset_sum_single_one_le_iff]

/-- The Stanley–Reisner ideal of `coneOn Subtype.val (simplexBoundary ↥(E : Set ι))` is
`varProductIdeal k E`. -/
theorem stanleyReisnerIdeal_cone_simplexBoundary (k : Type*) [CommSemiring k] (E : Finset ι) :
    MvPolynomial.stanleyReisnerIdeal k
        (coneOn (Subtype.val : ↥(E : Set ι) → ι) (simplexBoundary ↥(E : Set ι))) =
      varProductIdeal k E := by
  ext p; rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, mem_varProductIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_
  simp only [mem_coneOn_iff, mem_simplexBoundary_iff, not_not, Set.eq_univ_iff_forall,
    Set.mem_preimage, SetLike.mem_coe, Subtype.forall]; rfl

/-- On `A ⊕ E` for `[Fintype E]`, the Stanley–Reisner ideal of
`(⊤ : LowerSet (Set A)).sumJoin (simplexBoundary E)` is `varProductIdeal k` on the `Sum.inr`
vertices. -/
theorem stanleyReisnerIdeal_sumJoin_top_simplexBoundary (k : Type*) [CommSemiring k]
    (A : Type*) {E : Type*} [Fintype E] :
    MvPolynomial.stanleyReisnerIdeal k ((⊤ : LowerSet (Set A)).sumJoin (simplexBoundary E)) =
      varProductIdeal k (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  ext p; rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, mem_varProductIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_
  simp only [LowerSet.mem_sumJoin_iff, LowerSet.mem_top, true_and, mem_simplexBoundary_iff,
    not_not, Set.eq_univ_iff_forall, Set.mem_preimage, SetLike.mem_coe, Finset.coe_map,
    Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ, Set.subset_def,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end VariableIdeals

section Prop73AndErratum3

variable {A B : Type*}

/-- For an injection `f : A → B`, `C ∈ scBangBang f X ↔ C ⊆ Set.range f ∧ f ⁻¹' C ∈ X`. -/
theorem mem_scBangBang_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scBangBang f X ↔ C ⊆ Set.range f ∧ f ⁻¹' C ∈ X := by
  rw [mem_scBangBang_iff_eq]
  constructor
  · rintro ⟨D, hD, rfl⟩; refine ⟨Set.image_subset_range f D, ?_⟩; rwa [Set.preimage_image_eq D hf]
  · rintro ⟨hC, hfC⟩; exact ⟨f ⁻¹' C, hfC, Set.image_preimage_eq_of_subset hC⟩

/-- For an injection `f : A → B`, `scBangBang f X = scStarStar f X ⊓ LowerSet.Iic (Set.range f)`.
-/
theorem scBangBang_eq_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scBangBang f X = scStarStar f X ⊓ LowerSet.Iic (Set.range f) := by
  refine SetLike.ext fun C ↦ ?_
  rw [mem_scBangBang_of_injective hf, LowerSet.mem_inf_iff, mem_scStarStar_iff,
    LowerSet.mem_Iic_iff, and_comm]

/-- For an injection `f : A → B`, `C ∈ scStarStar f X` iff `C ∩ Set.range f = f '' D` for some
`D ∈ X`. -/
theorem mem_scStarStar_iff_exists_image_eq_inter_range_of_injective {f : A → B}
    (hf : Function.Injective f) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scStarStar f X ↔ ∃ D ∈ X, f '' D = C ∩ Set.range f := by
  rw [mem_scStarStar_iff]
  constructor
  · intro hC; exact ⟨f ⁻¹' C, hC, Set.image_preimage_eq_inter_range⟩
  · rintro ⟨D, hD, hDC⟩
    have hpre : f ⁻¹' (C ∩ Set.range f) = f ⁻¹' (f '' D) := congrArg (f ⁻¹' ·) hDC.symm
    rw [Set.preimage_inter, Set.preimage_range, Set.inter_univ, Set.preimage_image_eq D hf] at hpre
    exact hpre ▸ hD

/-- For an injection `f : A → B`, `C ∈ scIBangIBang f X` iff `f ⁻¹' C ∈ X ∨ ¬ (Set.range f)ᶜ ⊆ C`.
-/
theorem mem_scIBangIBang_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scIBangIBang f X ↔ f ⁻¹' C ∈ X ∨ ¬ (Set.range f)ᶜ ⊆ C := by
  rw [mem_scIBangIBang_iff]
  by_cases hsub : (Set.range f)ᶜ ⊆ C
  · simp only [hsub, not_true_eq_false, or_false]
    constructor
    · intro h; refine h (f ⁻¹' C) ?_
      rw [setCore_eq_of_injective hf, Set.image_preimage_eq_inter_range,
        ← Set.inter_eq_right.mpr hsub, Set.inter_union_compl C (Set.range f)]
    · intro hfC D hDC
      rw [setCore_eq_of_injective hf] at hDC
      have hpre : f ⁻¹' (f '' D ∪ (Set.range f)ᶜ) = f ⁻¹' C := congrArg (f ⁻¹' ·) hDC
      rw [Set.preimage_union, Set.preimage_image_eq D hf, Set.preimage_compl,
        Set.preimage_range, Set.compl_univ, Set.union_empty] at hpre
      exact hpre ▸ hfC
  · simp only [hsub, not_false_eq_true, or_true, iff_true]
    exact fun D hDC ↦ absurd (hDC ▸ compl_range_subset_setCore f D) hsub

/-- For an injection `f : A → B`, `scIBangIBang f X` is the union of `coneOn f X` and
`coneOn Subtype.val (simplexBoundary ↥(Set.range f)ᶜ)`. -/
theorem scIBangIBang_eq_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scIBangIBang f X =
      scStarStar f X ⊔
        coneOn (Subtype.val : ↥(Set.range f)ᶜ → B) (simplexBoundary ↥(Set.range f)ᶜ) := by
  refine SetLike.ext fun C ↦ ?_
  rw [mem_scIBangIBang_of_injective hf, LowerSet.mem_sup_iff, mem_scStarStar_iff, mem_coneOn_iff,
    mem_simplexBoundary_iff]
  refine or_congr_right ?_; rw [ne_eq, Set.eq_univ_iff_forall]; simp [Set.subset_def]

private theorem map_rename_stanleyReisnerIdeal_eq_scStarStar {k : Type*} [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (X : LowerSet (Set A)) :
    Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
        (MvPolynomial.stanleyReisnerIdeal k X) =
      MvPolynomial.stanleyReisnerIdeal k (scStarStar f X) := by
  have hren (S : Finset A) :
      (MvPolynomial.rename (R := k) f).toRingHom (MvPolynomial.squarefreeMonomial k S) =
        MvPolynomial.monomial ((S.map ⟨f, hf⟩).sum fun b ↦ Finsupp.single b 1) (1 : k) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.squarefreeMonomial_eq_monomial,
      MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod]
    simp [Finset.prod_map]
  rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.map_span]
  have himg : (MvPolynomial.rename (R := k) f).toRingHom ''
      (MvPolynomial.squarefreeMonomial k '' {S : Finset A | (S : Set A) ∉ X}) =
      (fun d : B →₀ ℕ ↦ MvPolynomial.monomial d (1 : k)) ''
        ((fun S : Finset A ↦ (S.map ⟨f, hf⟩).sum fun b ↦ Finsupp.single b 1) ''
          {S : Finset A | (S : Set A) ∉ X}) := by
    ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ⟨S, hS, rfl⟩, (hren S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ⟨S, hS, rfl⟩, hren S⟩
  ext q
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  refine forall₂_congr fun n _ ↦ ?_; rw [mem_scStarStar_iff]
  constructor
  · rintro ⟨_, ⟨S, hSX, rfl⟩, hle⟩ hmem
    have hsub : ((S.map ⟨f, hf⟩ : Finset B) : Set B) ⊆ (n.support : Set B) := by
      simpa [MvPolynomial.support_finset_sum_single_one] using
        MvPolynomial.finset_sum_single_one_le_iff.mp hle
    rw [Finset.coe_map, Function.Embedding.coeFn_mk] at hsub
    exact hSX (X.lower (Set.image_subset_iff.mp hsub) hmem)
  · intro hnot
    let S : Finset A := n.support.preimage f hf.injOn
    have hSX : (S : Set A) ∉ X := by simpa [S, Finset.coe_preimage] using hnot
    refine ⟨_, ⟨S, hSX, rfl⟩, ?_⟩
    rw [MvPolynomial.finset_sum_single_one_le_iff, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.image_subset_iff]
    intro a ha; simpa [S] using ha

/-- For an injection `f : A → B`, the Stanley–Reisner ideal of `scStarStar f X` is
`Ideal.map (MvPolynomial.rename f).toRingHom (MvPolynomial.stanleyReisnerIdeal k X)`. -/
theorem stanleyReisnerIdeal_scStarStar_of_injective (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarStar f X) =
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
        (MvPolynomial.stanleyReisnerIdeal k X) :=
  (map_rename_stanleyReisnerIdeal_eq_scStarStar hf X).symm

/-- Repaired Stanley–Reisner ideal of `scBangBang f X` for an injection `f : A → B` (Erratum #3):
`I_{f^{!!}(X)} = (I_X) + (x^+_E)`, where `(x^+_E) = MvPolynomial.coordVarIdeal k (Set.range f)ᶜ`
is the ideal generated by the individual variables `{X b | b ∉ Set.range f}`. -/
theorem stanleyReisnerIdeal_scBangBang_of_injective (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scBangBang f X) =
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        MvPolynomial.coordVarIdeal k (Set.range f)ᶜ := by
  rw [scBangBang_eq_of_injective hf, MvPolynomial.stanleyReisnerIdeal_inf,
    stanleyReisnerIdeal_scStarStar_of_injective k hf X]
  congr 1; ext q
  rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, MvPolynomial.mem_coordVarIdeal_iff]
  refine forall₂_congr fun n _ ↦ ?_
  simp only [LowerSet.mem_Iic_iff, Set.subset_def, SetLike.mem_coe, Finsupp.mem_support_iff,
    not_forall, Set.mem_compl_iff]
  exact ⟨fun ⟨b, hb, hbr⟩ ↦ ⟨b, hbr, hb⟩, fun ⟨b, hbr, hb⟩ ↦ ⟨b, hb, hbr⟩⟩

/-- General finset form of the Stanley–Reisner ideal of `scIBangIBang f X` as a product: for an
injection `f : A → B` and `E : Finset B` with `(E : Set B) = (Set.range f)ᶜ`,
`I_{f^{¡¡}(X)} = (I_X) * (x^\bullet_E)`. -/
theorem stanleyReisnerIdeal_scIBangIBang_of_injective_finset (k : Type*) [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (E : Finset B)
    (hE : (E : Set B) = (Set.range f)ᶜ) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) *
        varProductIdeal k E := by
  have hcone :
      coneOn (Subtype.val : ↥(Set.range f)ᶜ → B) (simplexBoundary ↥(Set.range f)ᶜ) =
        coneOn (Subtype.val : ↥(E : Set B) → B) (simplexBoundary ↥(E : Set B)) := by
    refine SetLike.ext fun C ↦ ?_
    simp only [mem_coneOn_iff, mem_simplexBoundary_iff, ne_eq, Set.eq_univ_iff_forall,
      Set.mem_preimage, Subtype.forall, ← hE, Finset.mem_coe]
  have hinf :
      MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
        MvPolynomial.stanleyReisnerIdeal k (scStarStar f X) ⊓ varProductIdeal k E := by
    rw [scIBangIBang_eq_of_injective hf, hcone, MvPolynomial.stanleyReisnerIdeal_sup,
      stanleyReisnerIdeal_cone_simplexBoundary]
  rw [hinf, stanleyReisnerIdeal_scStarStar_of_injective k hf X]
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro q ⟨hq_star, hq_prod⟩
  change q ∈ Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
    (MvPolynomial.stanleyReisnerIdeal k X) at hq_star
  rw [← stanleyReisnerIdeal_scStarStar_of_injective k hf X] at hq_star
  change q ∈ varProductIdeal k E at hq_prod
  rw [mem_varProductIdeal_iff_dvd, MvPolynomial.squarefreeMonomial_eq_monomial] at hq_prod
  obtain ⟨g, rfl⟩ := hq_prod
  let eE : B →₀ ℕ := E.sum fun b ↦ Finsupp.single b 1
  have hg_star : g ∈ Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
      (MvPolynomial.stanleyReisnerIdeal k X) := by
    rw [← stanleyReisnerIdeal_scStarStar_of_injective k hf X,
      MvPolynomial.mem_stanleyReisnerIdeal_iff]
    rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hq_star
    intro m hm
    have hmem : m + eE ∈ (MvPolynomial.monomial eE (1 : k) * g).support := by
      rw [mul_comm, mem_support_mul_monomial_one_iff]; exact ⟨m, hm, rfl⟩
    have hnot := hq_star (m + eE) hmem
    rw [mem_scStarStar_iff] at hnot ⊢
    have hpre_eq : f ⁻¹' ((m + eE).support : Set B) = f ⁻¹' (m.support : Set B) := by
      rw [support_add_nat_coe, Set.preimage_union]
      have heE_supp : (eE.support : Set B) = (Set.range f)ᶜ := by
        dsimp [eE]; rw [MvPolynomial.support_finset_sum_single_one, hE]
      rw [heE_supp, Set.preimage_compl, Set.preimage_range, Set.compl_univ, Set.union_empty]
    rwa [← hpre_eq]
  rw [mul_comm (MvPolynomial.monomial eE (1 : k)) g]
  refine Ideal.mul_mem_mul hg_star ?_
  rw [← MvPolynomial.squarefreeMonomial_eq_monomial]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Over `[Finite B]`, for an injection `f : A → B`, the Stanley–Reisner ideal of
`scIBangIBang f X` equals
`Ideal.map (rename f).toRingHom (stanleyReisnerIdeal k X) * varProductIdeal k E`
for `E = ((Set.range f)ᶜ).toFinite.toFinset`. -/
theorem stanleyReisnerIdeal_scIBangIBang_of_injective (k : Type*) [CommSemiring k] [Finite B]
    {f : A → B} (hf : Function.Injective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) *
        varProductIdeal k ((Set.range f)ᶜ).toFinite.toFinset :=
  stanleyReisnerIdeal_scIBangIBang_of_injective_finset k hf ((Set.range f)ᶜ).toFinite.toFinset
    (Set.Finite.coe_toFinset _) X

/-- Intersection form of `stanleyReisnerIdeal_scIBangIBang_of_injective`: over `[Finite B]`,
`stanleyReisnerIdeal k (scIBangIBang f X)` also equals
`Ideal.map (rename f).toRingHom (stanleyReisnerIdeal k X) ⊓ varProductIdeal k E`. -/
theorem stanleyReisnerIdeal_scIBangIBang_of_injective_inf (k : Type*) [CommSemiring k] [Finite B]
    {f : A → B} (hf : Function.Injective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊓
        varProductIdeal k ((Set.range f)ᶜ).toFinite.toFinset := by
  have hcone :
      coneOn (Subtype.val : ↥(Set.range f)ᶜ → B) (simplexBoundary ↥(Set.range f)ᶜ) =
        coneOn (Subtype.val : ↥(((Set.range f)ᶜ).toFinite.toFinset : Set B) → B)
          (simplexBoundary ↥(((Set.range f)ᶜ).toFinite.toFinset : Set B)) := by
    refine SetLike.ext fun C ↦ ?_
    simp [mem_coneOn_iff, mem_simplexBoundary_iff, Set.eq_univ_iff_forall]
  rw [scIBangIBang_eq_of_injective hf, hcone, MvPolynomial.stanleyReisnerIdeal_sup,
    stanleyReisnerIdeal_scStarStar_of_injective k hf X, stanleyReisnerIdeal_cone_simplexBoundary]

/-- Erratum #3 counterexample with nonempty complement (`|E| = 2`): for `f : Fin 1 → Fin 3`
given by `Fin.castLE` and `X = ⊤`, `X 1` belongs to `stanleyReisnerIdeal k (scBangBang f X)` yet
not to `Ideal.map (rename f).toRingHom (stanleyReisnerIdeal k X) ⊔ varProductIdeal k E`. -/
theorem erratum3_scBangBang_ideal_ne_varProduct_nonempty (k : Type*) [CommSemiring k]
    [Nontrivial k] :
    let f : Fin 1 → Fin 3 := Fin.castLE (by decide : 1 ≤ 3)
    let X : LowerSet (Set (Fin 1)) := ⊤
    let Efin : Finset (Fin 3) := ((Set.range f)ᶜ).toFinite.toFinset
    MvPolynomial.stanleyReisnerIdeal k (scBangBang f X) ≠
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        varProductIdeal k Efin := by
  intro f X Efin heq
  have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
  have h1_mem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ∈
      MvPolynomial.stanleyReisnerIdeal k (scBangBang f X) := by
    rw [stanleyReisnerIdeal_scBangBang_of_injective k hf X, MvPolynomial.coordVarIdeal_def]
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨1, ?_, rfl⟩)
    rintro ⟨a, ha⟩
    have ha0 : a = 0 := Subsingleton.elim a 0
    subst ha0; exact absurd ha (by decide)
  rw [heq, show X = ⊤ from rfl, MvPolynomial.stanleyReisnerIdeal_top, Ideal.map_bot, bot_sup_eq,
    mem_varProductIdeal_iff] at h1_mem
  have hsupp : Finsupp.single (1 : Fin 3) 1 ∈
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) k).support := by
    classical
    rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self _
  have h2_mem : (2 : Fin 3) ∈ (Efin : Set (Fin 3)) := by
    rw [Set.Finite.coe_toFinset]
    rintro ⟨a, ha⟩
    have ha0 : a = 0 := Subsingleton.elim a 0
    subst ha0; exact absurd ha (by decide)
  have h2_in := h1_mem (Finsupp.single 1 1) hsupp h2_mem
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at h2_in
  simp at h2_in

/-- Erratum #3 counterexample with empty complement (`E = ∅`): for `f = id : Fin 1 → Fin 1` and
`X = ⊤`, the ideal `stanleyReisnerIdeal k (scBangBang f X)` is `⊥` whereas
`Ideal.map (rename f).toRingHom (stanleyReisnerIdeal k X) ⊔ varProductIdeal k ∅ = ⊤`. -/
theorem erratum3_scBangBang_ideal_ne_varProduct_empty (k : Type*) [CommSemiring k] [Nontrivial k] :
    let f : Fin 1 → Fin 1 := id
    let X : LowerSet (Set (Fin 1)) := ⊤
    let Efin : Finset (Fin 1) := ((Set.range f)ᶜ).toFinite.toFinset
    MvPolynomial.stanleyReisnerIdeal k (scBangBang f X) ≠
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        varProductIdeal k Efin := by
  intro f X Efin heq
  have hEempty : Efin = ∅ := by ext a; simp [Efin, f]
  have h1_rhs : (1 : MvPolynomial (Fin 1) k) ∈
      Ideal.map (MvPolynomial.rename (R := k) f).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        varProductIdeal k Efin := by
    rw [hEempty, varProductIdeal_empty, sup_top_eq]; exact Submodule.mem_top
  rw [← heq, show scBangBang f X = ⊤ from by refine SetLike.ext fun C ↦ ?_; simp [f, X],
    MvPolynomial.stanleyReisnerIdeal_top, Ideal.mem_bot] at h1_rhs
  exact one_ne_zero h1_rhs

end Prop73AndErratum3

section Cor74AndRemark75

variable {A B : Type*}

/-- When `(Set.range f)ᶜ = {e}` is a singleton for an injection `f : A → B`,
`C ∈ scBangBang f X ↔ e ∉ C ∧ f ⁻¹' C ∈ X`. -/
theorem mem_scBangBang_of_compl_range_eq_singleton {f : A → B} (hf : Function.Injective f)
    {e : B} (he : (Set.range f)ᶜ = {e}) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scBangBang f X ↔ e ∉ C ∧ f ⁻¹' C ∈ X := by
  rw [mem_scBangBang_of_injective hf]
  have hsub : C ⊆ Set.range f ↔ e ∉ C := by
    rw [← Set.compl_subset_compl, he, Set.singleton_subset_iff, Set.mem_compl_iff]
  exact and_congr_left' hsub

/-- When `(Set.range f)ᶜ = {e}` for an injection `f : A → B`, `scStarStar f X` is the cone over
`Unit` transferred along the bijection `A ⊕ Unit ≃ B` sending `Sum.inl a ↦ f a` and
`Sum.inr () ↦ e`. -/
theorem scStarStar_eq_cone_unit_of_compl_range_eq_singleton {f : A → B}
    (hf : Function.Injective f) {e : B} (he : (Set.range f)ᶜ = {e}) (X : LowerSet (Set A)) :
    let eSing : ↥(Set.range f)ᶜ ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨e, he ▸ Set.mem_singleton e⟩,
        fun ⟨_, hb⟩ ↦ Subtype.ext ((Set.mem_singleton_iff.mp (he ▸ hb)).symm), fun _ ↦ rfl⟩
    scStarStar ((Equiv.sumCongr (Equiv.refl A) eSing.symm).trans (sumComplEquivOfInjective hf))
        (cone X Unit) =
      scStarStar f X := by
  intro eSing; refine SetLike.ext fun C ↦ ?_
  rw [mem_scStarStar_iff, mem_cone_iff, mem_scStarStar_iff]
  have hpre : Sum.inl ⁻¹' (((Equiv.sumCongr (Equiv.refl A) eSing.symm).trans
      (sumComplEquivOfInjective hf)) ⁻¹' C) = f ⁻¹' C := by ext a; simp
  rw [hpre]

/-- When `(Set.range f)ᶜ = {e}` is a singleton for an injection `f : A → B`,
`scIBangIBang f X = scStarStar f X ⊔ LowerSet.Iic (Set.range f)`. -/
theorem scIBangIBang_eq_of_compl_range_eq_singleton {f : A → B} (hf : Function.Injective f)
    {e : B} (he : (Set.range f)ᶜ = {e}) (X : LowerSet (Set A)) :
    scIBangIBang f X = scStarStar f X ⊔ LowerSet.Iic (Set.range f) := by
  refine SetLike.ext fun C ↦ ?_
  rw [mem_scIBangIBang_of_injective hf, LowerSet.mem_sup_iff, mem_scStarStar_iff,
    LowerSet.mem_Iic_iff, he, Set.singleton_subset_iff]
  refine or_congr_right ?_
  rw [← Set.compl_subset_compl, he, Set.singleton_subset_iff, Set.mem_compl_iff]

/-- When `(Set.range f)ᶜ = {e}` for an injection `f : A → B`,
`scIBangIBang f X = scStarStar f X ⊔ scBangBang f ⊤`. -/
theorem scIBangIBang_eq_sup_scBangBang_top_of_compl_range_eq_singleton {f : A → B}
    (hf : Function.Injective f) {e : B} (he : (Set.range f)ᶜ = {e}) (X : LowerSet (Set A)) :
    scIBangIBang f X = scStarStar f X ⊔ scBangBang f ⊤ := by
  rw [scIBangIBang_eq_of_compl_range_eq_singleton hf he, scBangBang_eq_of_injective hf]
  have htop : scStarStar f (⊤ : LowerSet (Set A)) = ⊤ := by
    refine SetLike.ext fun C ↦ ?_; simp
  rw [htop, top_inf_eq]

/-- Fiber characterization for `scStarBang f`: `scStarBang f Y = X` iff
`scBangBang f X ≤ Y ∧ Y ≤ scStarStar f X`. -/
theorem scStarBang_eq_iff (f : A → B) (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarBang f Y = X ↔ scBangBang f X ≤ Y ∧ Y ≤ scStarStar f X :=
  adj_fiber_iff (gc_scBangBang_scStarBang f) (gc_scStarBang_scStarStar f)

/-- Fiber characterization for `scStarIBang f`: `scStarIBang f Y = X` iff
`scStarStar f X ≤ Y ∧ Y ≤ scIBangIBang f X`. -/
theorem scStarIBang_eq_iff (f : A → B) (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarIBang f Y = X ↔ scStarStar f X ≤ Y ∧ Y ≤ scIBangIBang f X :=
  adj_fiber_iff (gc_scStarStar_scStarIBang f) (gc_scStarIBang_scIBangIBang f)

/-- For an injection `f : A → B`, `scStarBang f (scBangBang f X) = X`. -/
theorem scStarBang_scBangBang_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarBang f (scBangBang f X) = X := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarBang_iff, mem_scBangBang_of_injective hf, Set.preimage_image_eq D hf]
  exact and_iff_right (Set.image_subset_range f D)

/-- For an injection `f : A → B`, `scStarBang f (scStarStar f X) = X`. -/
theorem scStarBang_scStarStar_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarBang f (scStarStar f X) = X := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarBang_iff, mem_scStarStar_iff, Set.preimage_image_eq D hf]

/-- For an injection `f : A → B`, `scStarIBang f (scStarStar f X) = X`. -/
theorem scStarIBang_scStarStar_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarIBang f (scStarStar f X) = X := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarIBang_of_injective hf, mem_scStarStar_iff, Set.preimage_union,
    Set.preimage_image_eq D hf, Set.preimage_compl, Set.preimage_range, Set.compl_univ,
    Set.union_empty]

/-- For an injection `f : A → B`, `scStarIBang f (scIBangIBang f X) = X`. -/
theorem scStarIBang_scIBangIBang_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarIBang f (scIBangIBang f X) = X := by
  refine SetLike.ext fun D ↦ ?_
  rw [mem_scStarIBang_iff, mem_scIBangIBang_of_injective hf]
  have hsub : (Set.range f)ᶜ ⊆ setCore f D := compl_range_subset_setCore f D
  simp only [hsub, not_true_eq_false, or_false]
  rw [setCore_eq_of_injective hf, Set.preimage_union, Set.preimage_image_eq D hf,
    Set.preimage_compl, Set.preimage_range, Set.compl_univ, Set.union_empty]

/-- For an injection `f : A → B`, `scBangBang f X ≤ scStarStar f X` (so the `scStarBang f` fiber
is always nonempty). -/
theorem scBangBang_le_scStarStar_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scBangBang f X ≤ scStarStar f X :=
  (scStarBang_eq_iff f X (scBangBang f X)).mp (scStarBang_scBangBang_of_injective hf X) |>.2

/-- For an injection `f : A → B`, `scStarStar f X ≤ scIBangIBang f X` (so the `scStarIBang f`
fiber is always nonempty). -/
theorem scStarStar_le_scIBangIBang_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) :
    scStarStar f X ≤ scIBangIBang f X :=
  (scStarIBang_eq_iff f X (scIBangIBang f X)).mp (scStarIBang_scIBangIBang_of_injective hf X) |>.1

/-- For an injection `f : A → B`, `scStarBang f Y = X` iff `Y` lies between
`coneOn f X ⊓ LowerSet.Iic (Set.range f)` and `coneOn f X`. -/
theorem scStarBang_eq_iff_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarBang f Y = X ↔ coneOn f X ⊓ LowerSet.Iic (Set.range f) ≤ Y ∧ Y ≤ coneOn f X := by
  rw [scStarBang_eq_iff, scBangBang_eq_of_injective hf, scStarStar_eq_coneOn]

/-- For an injection `f : A → B`, `scStarIBang f Y = X` iff `Y` lies between `coneOn f X` and
`coneOn f X ⊔ coneOn Subtype.val (simplexBoundary ↥(Set.range f)ᶜ)`. -/
theorem scStarIBang_eq_iff_of_injective {f : A → B} (hf : Function.Injective f)
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarIBang f Y = X ↔
      coneOn f X ≤ Y ∧
        Y ≤ coneOn f X ⊔
          coneOn (Subtype.val : ↥(Set.range f)ᶜ → B) (simplexBoundary ↥(Set.range f)ᶜ) := by
  rw [scStarIBang_eq_iff, scIBangIBang_eq_of_injective hf, scStarStar_eq_coneOn]

end Cor74AndRemark75

end Injections

end Papers.arxiv_2603_06355

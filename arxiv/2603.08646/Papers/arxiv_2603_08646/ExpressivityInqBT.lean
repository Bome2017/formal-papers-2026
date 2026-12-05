module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08646.Semantics

import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse

/-!
# Expressive Power of `InqBT + [x]` and Open Formulas of `InqBT`

This module formalizes the first part of Section 3 of Kontinen and Ciardelli (`arXiv:2603.08646`):

1. **Definability of Finiteness in `InqBT + [x]`**: Construction of the `InqBTe` sentence
   `finitenessSentence` (`[x][y] φ(x, y)`), sub-team characterizations on binary relations
   `R = teamRel Y x y` (`RelIsFunctional`, `RelIsInjective`, `Prod.fst '' R = Set.univ`,
   `Prod.snd '' R ≠ Set.univ`), and the characterization
   `Satisfies (Language.emptyStructure M) finitenessSentence ↔ Finite M` via Dedekind-finiteness.
2. **Non-FO-Definability and Non-Compactness of `InqBT + [x]`**: Definability of infinity by
   `finitenessSentence.neg`, failure of first-order equivalence via quantifier-rank truncation on
   pure sets (`boundedRankEquiv_empty_elim0_iff`), definitions of `IsSatisfiabilityCompact` and
   `IsEntailmentCompact`, and refutation of both via `atLeastNSentence` and `finitenessSentence`.
3. **Open Formulas of `InqBT` Exceed First-Order Logic**: Construction of the binary-relation
   vocabulary `binRelLang` and open formula `openPhi`, proving that no first-order sentence over
   `binRelLang` captures `SupportsBT M X openPhi` in `(M, teamRel X .x .y)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `RelIsFunctional`, `RelIsInjective`, `existsDiffFormula`, `openPhiOf`, `finitenessSentence`,
  `finitenessSentence_freeVars`, `theorem1_finiteness`, `theorem1_finiteness_emptyStructure`.
- `satisfies_finitenessSentence_neg_iff`, `corollary1_not_fo_equiv`,
  `corollary1_not_fo_equiv_neg`.
- `IsSatisfiabilityCompact`, `IsEntailmentCompact`,
  `IsEntailmentCompact.isSatisfiabilityCompact`, `atLeastNClassical`, `atLeastNSentence`,
  `atLeastNSentence_freeVars`, `satisfies_atLeastNSentence_iff`,
  `corollary2_not_satisfiabilityCompact`, `corollary2_not_entailmentCompact`.
- `BinRelSymb`, `binRelLang`, `binRelStructure`, `Thm2Var`, `openPhi`,
  `theorem2_open_inqb_not_fo`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 3:
- Theorem 1 (`\label{thm1}`, lines 264–283): `finitenessSentence`,
  `finitenessSentence_freeVars`, `supports_depAtom_pair_iff_relIsFunctional`,
  `supports_depAtom_symm_iff_relIsInjective`, `not_supports_existsDiffFormula_iff_dom_eq_univ`,
  `supports_existsDiffFormula_iff_ran_ne_univ`, `theorem1_finiteness`.
- Corollary 1 (lines 286–290): `satisfies_finitenessSentence_neg_iff`, `corollary1_not_fo_equiv`,
  `corollary1_not_fo_equiv_neg`.
- Definition 3 & Corollary 2 (lines 295–313): `IsSatisfiabilityCompact`, `IsEntailmentCompact`,
  `IsEntailmentCompact.isSatisfiabilityCompact`, `atLeastNSentence`,
  `corollary2_not_satisfiabilityCompact`, `corollary2_not_entailmentCompact`.
- Theorem 2 (`\label{thm2}`, lines 324–345): `BinRelSymb`, `binRelLang`, `binRelStructure`,
  `Thm2Var`, `openPhi`, `theorem2_open_inqb_not_fo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### 1. Sub-Team Characterizations and Definability of Finiteness -/

/-- A binary relation `R : Set (M × M)` is functional (single-valued) if each first coordinate
determines at most one second coordinate. -/
def RelIsFunctional {M : Type z} (R : Set (M × M)) : Prop :=
  ∀ a b₁ b₂ : M, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂

lemma relIsFunctional_def {M : Type z} (R : Set (M × M)) :
    RelIsFunctional R = (∀ a b₁ b₂ : M, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) := rfl

@[simp, grind =] lemma relIsFunctional_iff {M : Type z} {R : Set (M × M)} :
    RelIsFunctional R ↔ ∀ a b₁ b₂ : M, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := Iff.rfl

/-- A binary relation `R : Set (M × M)` is injective if each second coordinate determines at most
one first coordinate. -/
def RelIsInjective {M : Type z} (R : Set (M × M)) : Prop :=
  ∀ b a₁ a₂ : M, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂

lemma relIsInjective_def {M : Type z} (R : Set (M × M)) :
    RelIsInjective R = (∀ b a₁ a₂ : M, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂) := rfl

@[simp, grind =] lemma relIsInjective_iff {M : Type z} {R : Set (M × M)} :
    RelIsInjective R ↔ ∀ b a₁ a₂ : M, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂ := Iff.rfl

/-- The inquisitive formula `∃i z (z ≠ y)` in `InqBT`. -/
def existsDiffFormula (L : Language.{u, v}) {V : Type w} (z y : V) : InqBTFormula L V :=
  .exInq z (InqBTFormula.neg (.atom (.equal (.var z) (.var y))))

lemma existsDiffFormula_def (L : Language.{u, v}) {V : Type w} (z y : V) :
    existsDiffFormula L z y = .exInq z (InqBTFormula.neg (.atom (.equal (.var z) (.var y)))) := rfl

@[simp, grind =] lemma freeVars_existsDiffFormula (L : Language.{u, v}) {V : Type w}
    {z y : V} (hzy : z ≠ y) :
    (existsDiffFormula L z y).freeVars = {y} := by
  change (InqBTFormula.exInq z (InqBTFormula.imp (.atom (.equal (.var z) (.var y))) .bot)).freeVars
    = {y}
  ext v
  simp only [InqBTFormula.freeVars_exInq, InqBTFormula.freeVars_imp, InqBTFormula.freeVars_atom,
    Atom.freeVars_equal, termVars_var, InqBTFormula.freeVars_bot, Set.union_empty, Set.mem_sdiff,
    Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hvz⟩ ↦ h.resolve_left hvz, fun hv ↦ ⟨Or.inr hv, hv ▸ hzy.symm⟩⟩

/-- Open `InqBT` formula `φ(x, y) := (=(x, y) ∧ =(y, x) ∧ ∃i z (z ≠ y)) → ∃i u (u ≠ x)` expressing
that no injective total binary relation on the domain misses a value. -/
def openPhiOf (L : Language.{u, v}) {V : Type w} (x y z u : V) : InqBTFormula L V :=
  .imp (.and (InqBTFormula.depAtom [x] y z)
      (.and (InqBTFormula.depAtom [y] x z) (existsDiffFormula L z y)))
    (existsDiffFormula L u x)

lemma openPhiOf_def (L : Language.{u, v}) {V : Type w} (x y z u : V) :
    openPhiOf L x y z u =
      .imp (.and (InqBTFormula.depAtom [x] y z)
          (.and (InqBTFormula.depAtom [y] x z) (existsDiffFormula L z y)))
        (existsDiffFormula L u x) := rfl

private lemma freeVars_valueQuestion_var {L : Language.{u, v}} {V : Type w} {x z : V}
    (hzx : z ≠ x) :
    (InqBTFormula.valueQuestion (L := L) (.var x) z).freeVars = {x} := by
  change (InqBTFormula.allConst z (.orI (.atom (.equal (.var z) (.var x)))
    (.imp (.atom (.equal (.var z) (.var x))) .bot))).freeVars = {x}
  ext v
  simp only [InqBTFormula.freeVars_allConst, InqBTFormula.freeVars_orI, InqBTFormula.freeVars_atom,
    Atom.freeVars_equal, termVars_var, InqBTFormula.freeVars_imp, InqBTFormula.freeVars_bot,
    Set.union_empty, Set.union_self, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hvz⟩ ↦ h.resolve_left hvz, fun hv ↦ ⟨Or.inr hv, hv ▸ hzx.symm⟩⟩

private lemma freeVars_depAtom_pair {L : Language.{u, v}} {V : Type w} {x y z : V}
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (InqBTFormula.depAtom (L := L) [x] y z).freeVars = {x, y} := by
  change (InqBTFormula.imp (InqBTFormula.valueQuestion (L := L) (.var x) z)
    (InqBTFormula.valueQuestion (L := L) (.var y) z)).freeVars = {x, y}
  rw [InqBTFormula.freeVars_imp, freeVars_valueQuestion_var hzx, freeVars_valueQuestion_var hzy]
  ext v; simp [or_comm]

theorem openPhiOf_freeVars (L : Language.{u, v}) {V : Type w} {x y z u : V}
    (hzx : z ≠ x) (hzy : z ≠ y) (hux : u ≠ x) :
    (openPhiOf L x y z u).freeVars = {x, y} := by
  simp only [openPhiOf, InqBTFormula.freeVars_imp, InqBTFormula.freeVars_and,
    freeVars_depAtom_pair hzx hzy, freeVars_depAtom_pair hzy hzx,
    freeVars_existsDiffFormula L hzy, freeVars_existsDiffFormula L hux]
  ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Sentence `[x][y] φ(x, y)` of `InqBTe` in `Language.empty` defining finiteness of models. -/
def finitenessSentence : InqBTeFormula Language.empty ℕ :=
  .allRange 0 (.allRange 1 (openPhiOf Language.empty 0 1 2 3).toInqBTe)

lemma finitenessSentence_def :
    finitenessSentence =
      .allRange 0 (.allRange 1 (openPhiOf Language.empty 0 1 2 3).toInqBTe) := rfl

theorem finitenessSentence_freeVars : finitenessSentence.freeVars = ∅ := by
  rw [finitenessSentence_def, InqBTeFormula.freeVars_allRange, InqBTeFormula.freeVars_allRange,
    InqBTeFormula.freeVars_toInqBTe,
    openPhiOf_freeVars Language.empty (by decide) (by decide) (by decide)]
  ext v; simp

/-- Sub-team characterization of `=(x, y)`: `M ⊨_Y =(x, y)` iff `teamRel Y x y` is functional. -/
theorem supports_depAtom_pair_iff_relIsFunctional {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (Y : FirstOrder.Team V M)
    {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    Supports M Y (InqBTFormula.depAtom (L := L) [x] y z).toInqBTe ↔
      RelIsFunctional (teamRel Y x y) := by
  rw [← supportsBT_def, supports_depAtom_iff_modelsDep L Y [x] y (by simpa) hzy,
    relIsFunctional_iff]
  change (∀ s ∈ Y, ∀ s' ∈ Y, FirstOrder.evalTuple s [x] = FirstOrder.evalTuple s' [x] →
    FirstOrder.evalTuple s [y] = FirstOrder.evalTuple s' [y]) ↔ _
  simp only [FirstOrder.evalTuple_eq_iff, List.mem_singleton, forall_eq, mem_teamRel_iff]
  constructor
  · rintro h a b₁ b₂ ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, ha, rfl⟩; exact h g₁ hg₁ g₂ hg₂ ha.symm
  · intro h g₁ hg₁ g₂ hg₂ hx
    exact h (g₁ x) (g₁ y) (g₂ y) ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, hx.symm, rfl⟩

/-- Sub-team characterization of `=(y, x)`: `M ⊨_Y =(y, x)` iff `teamRel Y x y` is injective. -/
theorem supports_depAtom_symm_iff_relIsInjective {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (Y : FirstOrder.Team V M)
    {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    Supports M Y (InqBTFormula.depAtom (L := L) [y] x z).toInqBTe ↔
      RelIsInjective (teamRel Y x y) := by
  rw [supports_depAtom_pair_iff_relIsFunctional Y hzy hzx, relIsFunctional_iff, relIsInjective_iff]
  simp only [mem_teamRel_iff]
  constructor
  · rintro h b a₁ a₂ ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, rfl, hb⟩
    exact h (g₁ y) (g₁ x) (g₂ x) ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, hb, rfl⟩
  · rintro h b a₁ a₂ ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, hb, rfl⟩
    exact h (g₁ y) (g₁ x) (g₂ x) ⟨g₁, hg₁, rfl, rfl⟩ ⟨g₂, hg₂, rfl, hb⟩

private lemma supports_existsDiffFormula_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (Y : FirstOrder.Team V M) {z y : V} (hzy : z ≠ y) :
    Supports M Y (existsDiffFormula L z y).toInqBTe ↔ ∃ d : M, ∀ g ∈ Y, d ≠ g y := by
  change Supports M Y (InqBTFormula.exInq z (.imp (.atom (.equal (.var z) (.var y))) .bot)).toInqBTe
    ↔ _
  rw [InqBTFormula.toInqBTe_exInq, InqBTFormula.toInqBTe_imp, InqBTFormula.toInqBTe_atom,
    InqBTFormula.toInqBTe_bot, supports_exInq]
  refine exists_congr fun d ↦ ?_
  simp only [supports_imp, supports_atom, Atom.realize_equal, Term.realize_var, supports_bot]
  constructor
  · intro h g hg hdg
    exact Set.singleton_ne_empty _ (h {Function.update g z d}
      (Set.singleton_subset_iff.mpr ((mem_teamUpdateConst_iff).mpr ⟨g, hg, rfl⟩)) fun _ hg' ↦ by
        rw [Set.mem_singleton_iff.mp hg', Function.update_self, Function.update_of_ne hzy.symm]
        exact hdg)
  · intro h W hW hWeq
    refine Set.eq_empty_of_forall_notMem fun g' hg' ↦ ?_
    obtain ⟨g, hg, rfl⟩ := (mem_teamUpdateConst_iff).mp (hW hg')
    have heq := hWeq (Function.update g z d) hg'
    rw [Function.update_self, Function.update_of_ne hzy.symm] at heq; exact h g hg heq

/-- Sub-team characterization of `∃i z (z ≠ y)`: support holds iff
`ran(teamRel Y x y) ≠ Set.univ`. -/
theorem supports_existsDiffFormula_iff_ran_ne_univ {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (Y : FirstOrder.Team V M)
    {x y z : V} (hzy : z ≠ y) :
    Supports M Y (existsDiffFormula L z y).toInqBTe ↔
      Prod.snd '' teamRel Y x y ≠ Set.univ := by
  rw [supports_existsDiffFormula_iff Y hzy]
  constructor
  · rintro ⟨d, hd⟩ hEq
    rcases (hEq ▸ Set.mem_univ d : d ∈ Prod.snd '' teamRel Y x y) with
      ⟨⟨_, _⟩, ⟨g, hg, _, rfl⟩, rfl⟩
    exact hd g hg rfl
  · intro hne
    rcases Set.not_subset.mp (fun h ↦ hne (Set.Subset.antisymm (Set.subset_univ _) h)) with
      ⟨d, -, hd⟩
    exact ⟨d, fun g hg hdg ↦ hd ⟨(g x, g y), ⟨g, hg, rfl, rfl⟩, hdg.symm⟩⟩

/-- Sub-team characterization of `¬ Supports ... (∃i u (u ≠ x))`: failure of support holds iff
`dom(teamRel Y x y) = Set.univ`. -/
theorem not_supports_existsDiffFormula_iff_dom_eq_univ {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (Y : FirstOrder.Team V M)
    {x y u : V} (hux : u ≠ x) :
    ¬ Supports M Y (existsDiffFormula L u x).toInqBTe ↔
      Prod.fst '' teamRel Y x y = Set.univ := by
  rw [supports_existsDiffFormula_iff Y hux]; push Not
  constructor
  · intro h; refine Set.eq_univ_of_forall fun d ↦ ?_
    obtain ⟨g, hg, hgx⟩ := h d; exact ⟨(g x, g y), ⟨g, hg, rfl, rfl⟩, hgx.symm⟩
  · intro hEq d
    rcases (hEq ▸ Set.mem_univ d : d ∈ Prod.fst '' teamRel Y x y) with
      ⟨⟨_, _⟩, ⟨g, hg, hgx, _⟩, ha⟩
    exact ⟨g, hg, ha ▸ hgx.symm⟩

/-- Dedekind-finiteness: a type `M` is finite iff every injective self-map `M → M` is surjective. -/
theorem finite_iff_forall_injective_surjective (M : Type z) :
    Finite M ↔ ∀ f : M → M, Function.Injective f → Function.Surjective f := by
  classical
  refine ⟨fun _ _ hf ↦ Finite.surjective_of_injective hf, fun h ↦ ?_⟩
  by_contra hnotfin
  have _ : Infinite M := not_finite_iff_infinite.mp hnotfin
  let e : ℕ ↪ M := Infinite.natEmbedding M
  let f : M → M := fun m ↦ if hEx : ∃ n : ℕ, e n = m then e (hEx.choose + 1) else m
  have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
    dsimp only [f] at hm
    split_ifs at hm with h₁ h₂ h₂
    · exact h₁.choose_spec.symm.trans
        ((congrArg e (Nat.succ.inj (e.injective hm))).trans h₂.choose_spec)
    · exact False.elim (h₂ ⟨h₁.choose + 1, hm⟩)
    · exact False.elim (h₁ ⟨h₂.choose + 1, hm.symm⟩)
    · exact hm
  obtain ⟨m₀, hm₀⟩ := h f hf_inj (e 0)
  dsimp only [f] at hm₀
  split_ifs at hm₀ with hEx
  · exact Nat.succ_ne_zero _ (e.injective hm₀)
  · exact hEx ⟨0, hm₀.symm⟩

private lemma teamRel_updateUniv_pair {V : Type w} [DecidableEq V] {M : Type z}
    {X : FirstOrder.Team V M} (hX : X.Nonempty) {x y : V} (hxy : x ≠ y) :
    teamRel (teamUpdateUniv (teamUpdateUniv X x) y) x y = Set.univ := by
  rcases hX with ⟨g₀, hg₀⟩
  refine Set.eq_univ_of_forall fun ⟨a, b⟩ ↦
    ⟨Function.update (Function.update g₀ x a) y b, ?_, ?_, ?_⟩
  · rw [mem_teamUpdateUniv_iff]
    exact ⟨Function.update g₀ x a, (mem_teamUpdateUniv_iff).mpr ⟨g₀, hg₀, a, rfl⟩, b, rfl⟩
  · rw [Function.update_of_ne hxy, Function.update_self]
  · rw [Function.update_self]

/-- Support of `openPhiOf` on any team projecting onto `Set.univ : Set (M × M)` holds iff
`M` is finite. -/
theorem supportsBT_openPhiOf_iff_finite_of_teamRel_eq_univ {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] {X : FirstOrder.Team V M}
    {x y z u : V} (hzx : z ≠ x) (hzy : z ≠ y) (hux : u ≠ x)
    (hfull : teamRel X x y = Set.univ) :
    SupportsBT M X (openPhiOf L x y z u) ↔ Finite M := by
  rw [supportsBT_def, openPhiOf_def, InqBTFormula.toInqBTe_imp, InqBTFormula.toInqBTe_and,
    InqBTFormula.toInqBTe_and, supports_imp]
  constructor
  · intro h
    rw [finite_iff_forall_injective_surjective]
    intro f hf
    by_contra hnot_surj
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : M, ∀ a : M, f a ≠ b₀ := by
      simpa [Function.Surjective] using hnot_surj
    let Y : FirstOrder.Team V M := { g ∈ X | f (g x) = g y }
    have hYrel : teamRel Y x y = { p : M × M | f p.1 = p.2 } := by
      ext ⟨a, b⟩
      simp only [mem_teamRel_iff, Set.mem_ofPred_eq, Y]
      refine ⟨fun ⟨g, ⟨_, hfg⟩, hgx, hgy⟩ ↦ by subst hgx hgy; exact hfg, fun hab ↦ ?_⟩
      rcases hfull ▸ Set.mem_univ (a, b) with ⟨g, hgX, hgx, hgy⟩
      exact ⟨g, ⟨hgX, by rw [hgx, hgy, hab]⟩, hgx, hgy⟩
    have hdep1 : Supports M Y (InqBTFormula.depAtom (L := L) [x] y z).toInqBTe := by
      rw [supports_depAtom_pair_iff_relIsFunctional Y hzx hzy, hYrel, relIsFunctional_iff]
      exact fun _ _ _ hb₁ hb₂ ↦ hb₁.symm.trans hb₂
    have hdep2 : Supports M Y (InqBTFormula.depAtom (L := L) [y] x z).toInqBTe := by
      rw [supports_depAtom_symm_iff_relIsInjective Y hzx hzy, hYrel, relIsInjective_iff]
      exact fun _ _ _ ha₁ ha₂ ↦ hf (ha₁.trans ha₂.symm)
    have hdiff : Supports M Y (existsDiffFormula L z y).toInqBTe := by
      rw [supports_existsDiffFormula_iff_ran_ne_univ (x := x) Y hzy, hYrel]
      intro hEq
      rcases (hEq ▸ Set.mem_univ b₀ : b₀ ∈ Prod.snd '' { p : M × M | f p.1 = p.2 }) with
        ⟨⟨a, b⟩, hab, rfl⟩
      exact hb₀ a hab
    have hcons := h Y (fun _ hg ↦ hg.1) ⟨hdep1, hdep2, hdiff⟩
    have hdom : Prod.fst '' teamRel Y x y = Set.univ := by
      rw [hYrel]; exact Set.eq_univ_of_forall fun a ↦ ⟨(a, f a), rfl, rfl⟩
    exact (not_supports_existsDiffFormula_iff_dom_eq_univ (x := x) (y := y) Y hux).mpr hdom hcons
  · intro _ Y _ ⟨_, hdep2, hdiff⟩
    rw [supports_depAtom_symm_iff_relIsInjective Y hzx hzy] at hdep2
    rw [supports_existsDiffFormula_iff_ran_ne_univ (x := x) Y hzy] at hdiff
    by_contra hnotcons
    rw [not_supports_existsDiffFormula_iff_dom_eq_univ (x := x) (y := y) Y hux] at hnotcons
    have htot : ∀ a : M, ∃ b : M, (a, b) ∈ teamRel Y x y := fun a ↦ by
      rcases (hnotcons ▸ Set.mem_univ a : a ∈ Prod.fst '' teamRel Y x y) with
        ⟨⟨_, b⟩, hab, ha⟩
      exact ⟨b, ha ▸ hab⟩
    classical
    let f : M → M := fun a ↦ (htot a).choose
    have hf_inj : Function.Injective f := fun a₁ a₂ ha ↦
      hdep2 (f a₂) a₁ a₂ (ha ▸ (htot a₁).choose_spec) (htot a₂).choose_spec
    apply hdiff
    refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hf_inj b
    exact ⟨(a, f a), (htot a).choose_spec, ha⟩

/-- Characterization of finiteness in `InqBTe`: a nonempty `Language.empty`-structure `M` satisfies
`finitenessSentence` iff `M` is finite. -/
theorem theorem1_finiteness (M : Type z) [Nonempty M] [Language.empty.Structure M] :
    Satisfies M finitenessSentence ↔ Finite M := by
  let g₀ : FirstOrder.Assignment ℕ M := fun _ ↦ Classical.arbitrary M
  have hne : ({g₀} : FirstOrder.Team ℕ M).Nonempty := Set.singleton_nonempty g₀
  rw [satisfies_iff_supports_of_nonempty finitenessSentence_freeVars hne,
    finitenessSentence_def, supports_allRange, supports_allRange, ← supportsBT_def]
  exact supportsBT_openPhiOf_iff_finite_of_teamRel_eq_univ (by decide) (by decide) (by decide)
    (teamRel_updateUniv_pair hne (by decide))

/-- Specialization of `theorem1_finiteness` to `Language.emptyStructure M`. -/
theorem theorem1_finiteness_emptyStructure (M : Type z) [Nonempty M] :
    @Satisfies Language.empty _ _ M Language.emptyStructure finitenessSentence ↔ Finite M :=
  @theorem1_finiteness M _ Language.emptyStructure

/-! ### 2. Infinity and Failure of First-Order Expressibility -/

/-- The negation `¬finitenessSentence` defines the class of infinite models. -/
theorem satisfies_finitenessSentence_neg_iff (M : Type z) [Nonempty M]
    [Language.empty.Structure M] :
    Satisfies M finitenessSentence.neg ↔ Infinite M := by
  rw [satisfies_neg_iff finitenessSentence_freeVars, theorem1_finiteness, not_finite_iff_infinite]

private lemma boundedRankEquiv_fin_max_nat (k : ℕ) :
    @Language.BoundedRankEquiv Language.empty (Fin (max 1 (k + 1))) ℕ
      Language.emptyStructure Language.emptyStructure k 0 Fin.elim0 Fin.elim0 := by
  rw [@boundedRankEquiv_empty_elim0_iff (Fin (max 1 (k + 1))) ℕ
    Language.emptyStructure Language.emptyStructure k,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.card_eq_top_of_infinite,
    min_eq_right (Nat.cast_le.mpr (le_trans (Nat.le_succ k) (le_max_right 1 (k + 1)))),
    min_eq_right le_top]

private lemma sentence_realize_iff_of_boundedRankEquiv {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (θ : L.Sentence)
    (h : L.BoundedRankEquiv θ.quantifierRank (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    M ⊨ θ ↔ N ⊨ θ := by
  simpa only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Empty → N) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using h θ le_rfl

/-- `finitenessSentence` is not equivalent to any first-order sentence over `Language.empty`. -/
theorem corollary1_not_fo_equiv :
    ¬ ∃ θ : Language.empty.Sentence,
      ∀ (M : Type) [Nonempty M] [Language.empty.Structure M],
        Satisfies M finitenessSentence ↔ M ⊨ θ := by
  rintro ⟨θ, hθ⟩
  let N : Type := Fin (max 1 (θ.quantifierRank + 1))
  let _ : Nonempty N := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩⟩
  let _ : Language.empty.Structure N := Language.emptyStructure
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have heq := sentence_realize_iff_of_boundedRankEquiv θ
    (boundedRankEquiv_fin_max_nat θ.quantifierRank)
  have hN : Satisfies N finitenessSentence := (theorem1_finiteness N).mpr inferInstance
  have hNat : Satisfies ℕ finitenessSentence := (hθ ℕ).mpr (heq.mp ((hθ N).mp hN))
  exact Infinite.not_finite ((theorem1_finiteness ℕ).mp hNat)

/-- `finitenessSentence.neg` (defining infinity) is not equivalent to any first-order sentence
over `Language.empty`. -/
theorem corollary1_not_fo_equiv_neg :
    ¬ ∃ θ : Language.empty.Sentence,
      ∀ (M : Type) [Nonempty M] [Language.empty.Structure M],
        Satisfies M finitenessSentence.neg ↔ M ⊨ θ := by
  rintro ⟨θ, hθ⟩
  refine corollary1_not_fo_equiv ⟨∼θ, fun M _ _ ↦ ?_⟩
  rw [Sentence.realize_not, ← hθ M, satisfies_neg_iff finitenessSentence_freeVars,
    Classical.not_not]

/-! ### 3. Failure of Satisfiability and Entailment Compactness -/

/-- A logic `InqBTe` over `(L, V)` is satisfiability compact if every finitely satisfiable set of
formulas is satisfiable. -/
def IsSatisfiabilityCompact (L : Language.{u, v}) (V : Type w) [DecidableEq V] : Prop :=
  ∀ Φ : Set (InqBTeFormula L V),
    (∀ Φ₀ : Set (InqBTeFormula L V), Φ₀ ⊆ Φ → Φ₀.Finite → IsSatisfiable.{u, v, w, 0} Φ₀) →
    IsSatisfiable.{u, v, w, 0} Φ

lemma isSatisfiabilityCompact_def (L : Language.{u, v}) (V : Type w) [DecidableEq V] :
    IsSatisfiabilityCompact L V =
      (∀ Φ : Set (InqBTeFormula L V),
        (∀ Φ₀ : Set (InqBTeFormula L V), Φ₀ ⊆ Φ → Φ₀.Finite → IsSatisfiable.{u, v, w, 0} Φ₀) →
        IsSatisfiable.{u, v, w, 0} Φ) := rfl

/-- A logic `InqBTe` over `(L, V)` is entailment compact if every entailment `Φ ⊨ ψ` already
follows from a finite subset `Φ₀ ⊆ Φ`. -/
def IsEntailmentCompact (L : Language.{u, v}) (V : Type w) [DecidableEq V] : Prop :=
  ∀ (Φ : Set (InqBTeFormula L V)) (ψ : InqBTeFormula L V),
    Entails.{u, v, w, 0} Φ ψ →
      ∃ Φ₀ : Set (InqBTeFormula L V), Φ₀ ⊆ Φ ∧ Φ₀.Finite ∧ Entails.{u, v, w, 0} Φ₀ ψ

lemma isEntailmentCompact_def (L : Language.{u, v}) (V : Type w) [DecidableEq V] :
    IsEntailmentCompact L V =
      (∀ (Φ : Set (InqBTeFormula L V)) (ψ : InqBTeFormula L V),
        Entails.{u, v, w, 0} Φ ψ →
          ∃ Φ₀ : Set (InqBTeFormula L V), Φ₀ ⊆ Φ ∧ Φ₀.Finite ∧ Entails.{u, v, w, 0} Φ₀ ψ) := rfl

/-- In `InqBTe` (which contains `⊥`), entailment compactness implies satisfiability compactness. -/
theorem IsEntailmentCompact.isSatisfiabilityCompact {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] (hEC : IsEntailmentCompact L V) : IsSatisfiabilityCompact L V := by
  intro Φ hFin
  by_contra hNotSat
  have hBot : Entails.{u, v, w, 0} Φ .bot := fun M _ _ X hX ↦ by
    by_contra hXne
    exact hNotSat ⟨M, inferInstance, inferInstance, X, Set.nonempty_iff_ne_empty.mpr hXne, hX⟩
  obtain ⟨Φ₀, hΦ₀sub, hΦ₀fin, hΦ₀ent⟩ := hEC Φ .bot hBot
  obtain ⟨M, _, _, X, hne, hX⟩ := hFin Φ₀ hΦ₀sub hΦ₀fin
  exact hne.ne_empty (hΦ₀ent M X hX)

/-- Conjunction asserting variable `k` differs from variables `0, …, m - 1`. -/
def distinctFromFormula (k : ℕ) : ℕ → ClassicalFormula Language.empty ℕ
  | 0 => .neg .bot
  | j + 1 => .and (.neg (.atom (.equal (.var k) (.var j)))) (distinctFromFormula k j)

private lemma realize_distinctFromFormula {M : Type z} [Language.empty.Structure M]
    (g : ℕ → M) (k m : ℕ) :
    (distinctFromFormula k m).Realize g ↔ ∀ j < m, g k ≠ g j := by
  induction m with
  | zero => simp [distinctFromFormula]
  | succ m ih =>
    simp only [distinctFromFormula, ClassicalFormula.realize_and, ClassicalFormula.realize_neg,
      ClassicalFormula.realize_atom, Atom.realize_equal, Term.realize_var, ih]
    exact ⟨fun ⟨hm, hlt⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hlt j) (fun h ↦ h ▸ hm),
      fun h ↦ ⟨h m (Nat.lt_succ_self m), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩⟩

private lemma freeVars_distinctFromFormula_subset (k m : ℕ) :
    (distinctFromFormula k m).freeVars ⊆ insert k { j : ℕ | j < m } := by
  induction m with
  | zero =>
    change (ClassicalFormula.imp .bot .bot : ClassicalFormula Language.empty ℕ).freeVars ⊆ _
    simp
  | succ j ih =>
    intro v hv
    change v ∈ (ClassicalFormula.and (.imp (.atom (.equal (.var k) (.var j))) .bot)
      (distinctFromFormula k j)).freeVars at hv
    simp only [ClassicalFormula.freeVars_and, ClassicalFormula.freeVars_imp,
      ClassicalFormula.freeVars_atom, Atom.freeVars_equal, termVars_var,
      ClassicalFormula.freeVars_bot, Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hv
    rcases hv with (hvk | hvj) | hvm
    · rw [hvk]; exact Set.mem_insert k _
    · rw [hvj]; exact Set.mem_insert_of_mem k (Nat.lt_succ_self j)
    · exact (ih hvm).elim (fun hvk ↦ hvk.symm ▸ Set.mem_insert _ _)
        (fun hlt ↦ Set.mem_insert_of_mem k (Nat.lt_succ_of_lt hlt))

/-- Quantifier-free matrix asserting pairwise distinctness of variables `0, …, n - 1`. -/
def distinctMatrixFormula : ℕ → ClassicalFormula Language.empty ℕ
  | 0 => .neg .bot
  | n + 1 => .and (distinctFromFormula n n) (distinctMatrixFormula n)

private lemma realize_distinctMatrixFormula {M : Type z} [Language.empty.Structure M]
    (g : ℕ → M) (n : ℕ) :
    (distinctMatrixFormula n).Realize g ↔ ∀ i < n, ∀ j < n, i ≠ j → g i ≠ g j := by
  induction n with
  | zero => simp [distinctMatrixFormula]
  | succ n ih =>
    simp only [distinctMatrixFormula, ClassicalFormula.realize_and, realize_distinctFromFormula, ih]
    constructor
    · rintro ⟨hn, hlt⟩ i hi j hj hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
      · exact hlt i hin j hjn hij
      · exact (hn i hin).symm
      · exact hn j hjn
      · exact False.elim (hij rfl)
    · exact fun h ↦ ⟨fun j hj ↦ h n (Nat.lt_succ_self n) j (Nat.lt_succ_of_lt hj) (by omega),
        fun i hi j hj hij ↦ h i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij⟩

private lemma freeVars_distinctMatrixFormula_subset (n : ℕ) :
    (distinctMatrixFormula n).freeVars ⊆ { i : ℕ | i < n } := by
  induction n with
  | zero =>
    change (ClassicalFormula.imp .bot .bot : ClassicalFormula Language.empty ℕ).freeVars ⊆ _
    simp
  | succ k ih =>
    intro v hv
    simp only [distinctMatrixFormula, ClassicalFormula.freeVars_and, Set.mem_union] at hv
    rcases hv with h1 | h2
    · exact (freeVars_distinctFromFormula_subset k k h1).elim
        (fun hvk ↦ hvk.symm ▸ Nat.lt_succ_self k) (fun hlt ↦ Nat.lt_succ_of_lt hlt)
    · exact Nat.lt_succ_of_lt (ih h2)

/-- Prepends existential quantifiers `∃ 0 ... ∃ (m - 1)` to a classical formula. -/
def existsPrefixFormula : ℕ → ClassicalFormula Language.empty ℕ →
    ClassicalFormula Language.empty ℕ
  | 0, φ => φ
  | n + 1, φ => .ex n (existsPrefixFormula n φ)

private lemma freeVars_existsPrefixFormula (m : ℕ) (φ : ClassicalFormula Language.empty ℕ) :
    (existsPrefixFormula m φ).freeVars = φ.freeVars \ { i : ℕ | i < m } := by
  induction m with
  | zero => simp [existsPrefixFormula]
  | succ k ih =>
    change (ClassicalFormula.imp (.all k (.imp (existsPrefixFormula k φ) .bot)) .bot).freeVars = _
    simp only [ClassicalFormula.freeVars_imp, ClassicalFormula.freeVars_bot, Set.union_empty,
      ClassicalFormula.freeVars_all, ih]
    ext v; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨hvφ, hlt⟩, hvk⟩ ↦ ⟨hvφ, fun hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim hlt hvk⟩,
      fun ⟨hvφ, hge⟩ ↦ ⟨⟨hvφ, fun hlt ↦ hge (Nat.lt_succ_of_lt hlt)⟩,
        fun hvk ↦ hge (hvk ▸ Nat.lt_succ_self k)⟩⟩

private lemma realize_existsPrefixFormula {M : Type z} [Language.empty.Structure M] (m : ℕ)
    (φ : ClassicalFormula Language.empty ℕ) (g : ℕ → M) :
    (existsPrefixFormula m φ).Realize g ↔
      ∃ v : Fin m → M, φ.Realize (fun i ↦ if h : i < m then v ⟨i, h⟩ else g i) := by
  induction m generalizing g with
  | zero =>
    simp only [existsPrefixFormula]
    exact ⟨fun h ↦ ⟨Fin.elim0, by simpa using h⟩, fun ⟨_, hv⟩ ↦ by simpa using hv⟩
  | succ k ih =>
    simp only [existsPrefixFormula, ClassicalFormula.realize_ex, ih]
    constructor
    · rintro ⟨d, v, hv⟩
      refine ⟨Fin.snoc v d, (ClassicalFormula.realize_congr φ fun i _ ↦ ?_).mp hv⟩
      by_cases hik : i < k
      · rw [dite_eq_left_of_eq_true (eq_true hik),
          dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt hik))]
        exact (Fin.snoc_castSucc (α := fun _ ↦ M) d v ⟨i, hik⟩).symm
      · rw [dite_eq_right_of_eq_false (eq_false hik)]
        by_cases hik1 : i < k + 1
        · have hik_eq : i = k := by omega
          subst i
          rw [dite_eq_left_of_eq_true (eq_true hik1), Function.update_self]
          exact (@Fin.snoc_last k (fun _ ↦ M) d v).symm
        · rw [dite_eq_right_of_eq_false (eq_false hik1), Function.update_of_ne (by omega)]
    · rintro ⟨w, hw⟩
      refine ⟨w (Fin.last k), fun i ↦ w i.castSucc,
        (ClassicalFormula.realize_congr φ fun i _ ↦ ?_).mp hw⟩
      by_cases hik1 : i < k + 1
      · rw [dite_eq_left_of_eq_true (eq_true hik1)]
        by_cases hik : i < k
        · rw [dite_eq_left_of_eq_true (eq_true hik)]; rfl
        · have hik_eq : i = k := by omega
          subst i
          rw [dite_eq_right_of_eq_false (eq_false hik), Function.update_self]; rfl
      · rw [dite_eq_right_of_eq_false (eq_false hik1),
          dite_eq_right_of_eq_false (eq_false (by omega)), Function.update_of_ne (by omega)]

/-- Classical formula expressing the existence of at least `n` distinct elements. -/
def atLeastNClassical (n : ℕ) : ClassicalFormula Language.empty ℕ :=
  existsPrefixFormula n (distinctMatrixFormula n)

lemma atLeastNClassical_def (n : ℕ) :
    atLeastNClassical n = existsPrefixFormula n (distinctMatrixFormula n) := rfl

theorem atLeastNClassical_freeVars (n : ℕ) : (atLeastNClassical n).freeVars = ∅ := by
  rw [atLeastNClassical_def, freeVars_existsPrefixFormula]
  exact Set.sdiff_eq_empty.mpr (freeVars_distinctMatrixFormula_subset n)

/-- `InqBTe` sentence expressing the existence of at least `n` distinct objects. -/
def atLeastNSentence (n : ℕ) : InqBTeFormula Language.empty ℕ := (atLeastNClassical n).toInqBTe

lemma atLeastNSentence_def (n : ℕ) :
    atLeastNSentence n = (atLeastNClassical n).toInqBTe := rfl

theorem atLeastNSentence_freeVars (n : ℕ) : (atLeastNSentence n).freeVars = ∅ := by
  rw [atLeastNSentence_def, InqBTeFormula.freeVars_classical_toInqBTe, atLeastNClassical_freeVars]

/-- Model satisfaction characterization of `atLeastNSentence n`: `M ⊨ φₙ` iff there is an
injection `Fin n → M`. -/
theorem satisfies_atLeastNSentence_iff (M : Type z) [Nonempty M]
    (instM : Language.empty.Structure M) (n : ℕ) :
    @Satisfies Language.empty ℕ _ M instM (atLeastNSentence n) ↔
      ∃ f : Fin n → M, Function.Injective f := by
  obtain rfl : instM = Language.emptyStructure := Subsingleton.elim _ _
  let _ : Language.empty.Structure M := Language.emptyStructure
  let g₀ : FirstOrder.Assignment ℕ M := fun _ ↦ Classical.arbitrary M
  rw [satisfies_iff_supports_of_nonempty (atLeastNSentence_freeVars n) (Set.singleton_nonempty g₀),
    atLeastNSentence_def, supports_singleton_classical_iff, atLeastNClassical_def,
    realize_existsPrefixFormula]
  simp only [realize_distinctMatrixFormula]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun i j hij ↦ Fin.ext ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun i hi j hj hij h ↦ ?_⟩⟩
  · by_contra hne
    have hlt := hv i.val i.isLt j.val j.isLt hne
    rw [dite_eq_left_of_eq_true (eq_true i.isLt),
      dite_eq_left_of_eq_true (eq_true j.isLt)] at hlt
    exact hlt hij
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at h
    exact hij (congrArg Fin.val (hf h))

/-- `InqBTe` is not satisfiability compact. -/
theorem corollary2_not_satisfiabilityCompact : ¬ IsSatisfiabilityCompact Language.empty ℕ := by
  classical
  intro hSC
  let Φ : Set (InqBTeFormula Language.empty ℕ) :=
    insert finitenessSentence (Set.range atLeastNSentence)
  have hFinSat : ∀ Φ₀ : Set (InqBTeFormula Language.empty ℕ),
      Φ₀ ⊆ Φ → Φ₀.Finite → IsSatisfiable Φ₀ := by
    intro Φ₀ hΦ₀sub hΦ₀fin
    have hBdd : ∀ s : Finset (InqBTeFormula Language.empty ℕ),
        (s : Set (InqBTeFormula Language.empty ℕ)) ⊆ Φ →
        ∃ N : ℕ, ∀ φ ∈ s, φ = finitenessSentence ∨ ∃ n ≤ N, φ = atLeastNSentence n := by
      intro s; induction s using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert φ s _ ih =>
        intro hsub
        obtain ⟨N, hN⟩ := ih ((Set.subset_insert _ _).trans (by simpa using hsub))
        rcases Set.mem_insert_iff.mp (hsub (Finset.mem_insert_self φ s)) with rfl | ⟨n, rfl⟩
        · exact ⟨N, fun ψ hψ ↦ (Finset.mem_insert.mp hψ).elim Or.inl (hN ψ)⟩
        · exact ⟨max n N, fun ψ hψ ↦ (Finset.mem_insert.mp hψ).elim
            (fun h ↦ Or.inr ⟨n, le_max_left n N, h⟩)
            (fun h ↦ (hN ψ h).imp id fun ⟨m, hm, hEq⟩ ↦ ⟨m, hm.trans (le_max_right n N), hEq⟩)⟩
    obtain ⟨N, hN⟩ := hBdd hΦ₀fin.toFinset (by simpa using hΦ₀sub)
    let M : Type := Fin (N + 1); let _ : Nonempty M := ⟨0⟩
    let _ : Language.empty.Structure M := Language.emptyStructure
    refine ⟨M, inferInstance, inferInstance, {fun _ ↦ 0}, Set.singleton_nonempty _, fun φ hφ ↦ ?_⟩
    rcases hN φ (hΦ₀fin.mem_toFinset.mpr hφ) with rfl | ⟨n, hn, rfl⟩
    · exact (theorem1_finiteness M).mpr inferInstance _ (Set.singleton_nonempty _)
    · exact ((satisfies_atLeastNSentence_iff M inferInstance n).mpr
        ⟨Fin.castLE (Nat.le_succ_of_le hn), fun _ _ hij ↦ Fin.ext (by
          simpa using congrArg Fin.val hij)⟩) _ (Set.singleton_nonempty _)
  obtain ⟨M, _, instM, X, hXne, hXΦ⟩ := hSC Φ hFinSat
  have hMfin : Finite M := (theorem1_finiteness M).mp
    ((satisfies_iff_supports_of_nonempty finitenessSentence_freeVars hXne).mpr
      (hXΦ finitenessSentence (Set.mem_insert _ _)))
  let _ : Fintype M := Fintype.ofFinite M
  obtain ⟨f, hf⟩ := (satisfies_atLeastNSentence_iff M instM (Fintype.card M + 1)).mp
    ((satisfies_iff_supports_of_nonempty (atLeastNSentence_freeVars _) hXne).mpr
      (hXΦ _ (Set.mem_insert_of_mem _ ⟨Fintype.card M + 1, rfl⟩)))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard; omega

/-- `InqBTe` is not entailment compact. -/
theorem corollary2_not_entailmentCompact : ¬ IsEntailmentCompact Language.empty ℕ :=
  fun hEC ↦ corollary2_not_satisfiabilityCompact hEC.isSatisfiabilityCompact

/-! ### 4. Open Formulas of `InqBT` Are Not First-Order Expressible -/

/-- Relational symbol type for the language of a single binary relation `R`. -/
inductive BinRelSymb : ℕ → Type
  /-- The binary relation symbol `R`. -/ | R : BinRelSymb 2
  deriving DecidableEq

/-- First-order vocabulary `{R}` with a single binary relation symbol. -/
def binRelLang : Language := { Functions := fun _ ↦ Empty, Relations := BinRelSymb }

lemma binRelLang_def :
    binRelLang = { Functions := fun _ ↦ Empty, Relations := BinRelSymb } := rfl

instance instIsRelationalBinRelLang : binRelLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Binary-relation `binRelLang`-structure on `M` interpreting `R` as `Rel : Set (M × M)`. -/
@[instance_reducible]
def binRelStructure (M : Type z) (Rel : Set (M × M)) : binRelLang.Structure M where
  funMap {_} f := f.elim
  RelMap {_} r xs := match r with | .R => (xs 0, xs 1) ∈ Rel

lemma binRelStructure_relMap {M : Type z} (Rel : Set (M × M)) (xs : Fin 2 → M) :
    @Structure.RelMap binRelLang M (binRelStructure M Rel) 2 .R xs ↔ (xs 0, xs 1) ∈ Rel :=
  Iff.rfl

/-- Four-variable carrier used by the open `InqBT` formula `openPhi`. -/
inductive Thm2Var : Type
  /-- First free variable `x`. -/ | x : Thm2Var
  /-- Second free variable `y`. -/ | y : Thm2Var
  /-- Quantified variable `z` in `∃i z (z ≠ y)` and value questions. -/ | z : Thm2Var
  /-- Quantified variable `u` in `∃i u (u ≠ x)`. -/ | u : Thm2Var
  deriving DecidableEq

/-- The open `InqBT` formula `φ(x, y)` in `Language.empty` obtained by removing `[x][y]` from
`finitenessSentence`. -/
def openPhi : InqBTFormula Language.empty Thm2Var := openPhiOf Language.empty .x .y .z .u

lemma openPhi_def : openPhi = openPhiOf Language.empty .x .y .z .u := rfl

private def eraseBinRelTerm {α : Type*} : binRelLang.Term α → Language.empty.Term α
  | .var a => .var a
  | .func f _ => f.elim

private lemma realize_eraseBinRelTerm {M : Type z} {Rel : Set (M × M)} {α : Type*}
    (g : α → M) (t : binRelLang.Term α) :
    @Term.realize Language.empty M Language.emptyStructure α g (eraseBinRelTerm t) =
      @Term.realize binRelLang M (binRelStructure M Rel) α g t := by
  induction t with | var _ => rfl | func f _ => exact f.elim

private def eraseBinRel :
    ∀ {n : ℕ}, binRelLang.BoundedFormula Empty n → Language.empty.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (eraseBinRelTerm t₁) (eraseBinRelTerm t₂)
  | _, .rel _ _ => ⊤
  | _, .imp φ ψ => (eraseBinRel φ).imp (eraseBinRel ψ)
  | _, .all φ => (eraseBinRel φ).all

private lemma quantifierRank_eraseBinRel :
    ∀ {n : ℕ} (φ : binRelLang.BoundedFormula Empty n),
      (eraseBinRel φ).quantifierRank = φ.quantifierRank
  | _, .falsum | _, .equal _ _ => rfl
  | _, .rel _ _ => by simp [eraseBinRel]
  | _, .imp φ ψ => by simp [eraseBinRel, quantifierRank_eraseBinRel φ, quantifierRank_eraseBinRel ψ]
  | _, .all φ => by simp [eraseBinRel, quantifierRank_eraseBinRel φ]

private lemma realize_eraseBinRel_univ {M : Type z} :
    ∀ {n : ℕ} (φ : binRelLang.BoundedFormula Empty n) (xs : Fin n → M),
      @BoundedFormula.Realize Language.empty M Language.emptyStructure Empty n
          (eraseBinRel φ) Empty.elim xs ↔
        @BoundedFormula.Realize binRelLang M (binRelStructure M Set.univ) Empty n
          φ Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal _ _, _ => by simp only [eraseBinRel, BoundedFormula.Realize,
      realize_eraseBinRelTerm (Rel := (Set.univ : Set (M × M)))]
  | _, .rel r _, _ => by
    cases r; simp only [eraseBinRel, BoundedFormula.realize_top, BoundedFormula.Realize]
    exact (iff_true_intro (Set.mem_univ _)).symm
  | _, .imp φ ψ, xs => by
    simp only [eraseBinRel, BoundedFormula.realize_imp,
      realize_eraseBinRel_univ φ xs, realize_eraseBinRel_univ ψ xs]
  | _, .all φ, xs => by
    simp only [eraseBinRel, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ realize_eraseBinRel_univ φ (Fin.snoc xs a)

private lemma realize_sentence_eraseBinRel_univ {M : Type z} (φ : binRelLang.Sentence) :
    @Sentence.Realize Language.empty M Language.emptyStructure (eraseBinRel φ) ↔
      @Sentence.Realize binRelLang M (binRelStructure M Set.univ) φ := by
  simpa only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using realize_eraseBinRel_univ φ Fin.elim0

/-- The open `InqBT` formula `openPhi` has no first-order counterpart over `binRelLang`. -/
theorem theorem2_open_inqb_not_fo :
    ¬ ∃ φStar : binRelLang.Sentence,
      ∀ (M : Type) [Nonempty M] (X : FirstOrder.Team Thm2Var M),
        (let _ : Language.empty.Structure M := Language.emptyStructure
         SupportsBT M X openPhi) ↔
          (let _ : binRelLang.Structure M := binRelStructure M (teamRel X .x .y)
           M ⊨ φStar) := by
  rintro ⟨φStar, hφStar⟩
  have hUnivEquiv : ∀ (M : Type) [Nonempty M],
      (@Sentence.Realize binRelLang M (binRelStructure M Set.univ) φStar) ↔ Finite M := by
    intro M _; let _ : Language.empty.Structure M := Language.emptyStructure
    let X : FirstOrder.Team Thm2Var M := Set.univ
    have hXrel : teamRel X .x .y = Set.univ := Set.eq_univ_of_forall fun ⟨a, b⟩ ↦
      ⟨fun | .x => a | .y => b | .z => a | .u => a, trivial, rfl, rfl⟩
    have hSup := supportsBT_openPhiOf_iff_finite_of_teamRel_eq_univ
      (L := Language.empty) (M := M) (X := X) (x := Thm2Var.x) (y := .y) (z := .z) (u := .u)
      (by decide) (by decide) (by decide) hXrel
    have hMain := hφStar M X; dsimp only at hMain; rw [hXrel] at hMain
    exact hMain.symm.trans hSup
  let N : Type := Fin (max 1 (φStar.quantifierRank + 1))
  let _ : Nonempty N := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩⟩
  let _ : Language.empty.Structure N := Language.emptyStructure
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have heq : N ⊨ eraseBinRel φStar ↔ ℕ ⊨ eraseBinRel φStar :=
    sentence_realize_iff_of_boundedRankEquiv (eraseBinRel φStar)
      ((boundedRankEquiv_fin_max_nat φStar.quantifierRank).mono
        (by simp [quantifierRank_eraseBinRel]))
  have hN_θ : N ⊨ eraseBinRel φStar :=
    (realize_sentence_eraseBinRel_univ φStar).mpr ((hUnivEquiv N).mpr inferInstance)
  exact Infinite.not_finite ((hUnivEquiv ℕ).mp
    ((realize_sentence_eraseBinRel_univ φStar).mp (heq.mp hN_θ)))

end Papers.arxiv_2603_08646

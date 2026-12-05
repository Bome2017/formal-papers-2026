module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Definability
public import Papers.arxiv_2603_16308.RationalPolytope

import Mathlib.Data.Fintype.Option

/-!
# The Spatial First-Order Language `L_{conv, ≤}` and Definability of Boolean Operations

Formalizes the first-order language `L_{conv, ≤}`, the `n`-dimensional rational models
`Mⁿ = ⟨ROQ(ℝⁿ), conv, ≤⟩` (`main.tex:159, 174-189`), and Theorem `thm:boolean`
(`main.tex:258-264`) proving that the Boolean operations (`⊓`, `⊔`, `ᶜ`, `⊤`, `⊥`) are
first-order definable in `Mⁿ` for every `n`.

Also provides a compositional first-order definability API (`SpatialDef`) built directly on
Mathlib's `Set.Definable`, including definability of arbitrary finite Boolean term evaluations
`BoolTerm.eval`.
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language

/-- Relation symbols of the affine spatial logic language `L_{conv, ≤}` (`main.tex:159`):
unary `conv` (convexity) and binary `le` (inclusion). -/
inductive SpatialRel : ℕ → Type where
  /-- Unary convexity predicate `conv`. -/
  | conv : SpatialRel 1
  /-- Binary inclusion predicate `≤`. -/
  | le : SpatialRel 2

/-- The first-order language `L_{conv, ≤}` with no function symbols, one unary relation `conv`,
and one binary relation `≤` (`main.tex:159`). -/
@[expose] def spatialLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := SpatialRel

/-- The `n`-dimensional rational polygonal model `Mⁿ = ⟨ROQ(ℝⁿ), conv, ≤⟩`
(`main.tex:174-189`). -/
instance instSpatialStructureROQ (n : ℕ) : spatialLang.Structure (ROQ n) where
  funMap f := Empty.elim f
  RelMap
    | .conv, v => Convex ℝ ((v 0 : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))
    | .le, v => v 0 ≤ v 1

section AtomicFormulas

variable {α : Type*} {k : ℕ}

/-- Atomic bounded formula `conv(t)` in `spatialLang`. -/
def convFormula (t : spatialLang.Term (α ⊕ Fin k)) : spatialLang.BoundedFormula α k :=
  Relations.boundedFormula₁ (L := spatialLang) SpatialRel.conv t

/-- Atomic bounded formula `t₁ ≤ t₂` in `spatialLang`. -/
def leFormula (t₁ t₂ : spatialLang.Term (α ⊕ Fin k)) : spatialLang.BoundedFormula α k :=
  Relations.boundedFormula₂ (L := spatialLang) SpatialRel.le t₁ t₂

@[simp]
theorem realize_convFormula {n : ℕ} (t : spatialLang.Term (α ⊕ Fin k))
    (v : α → ROQ n) (xs : Fin k → ROQ n) :
    (convFormula t).Realize v xs ↔
      Convex ℝ ((t.realize (Sum.elim v xs) : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
  simp [convFormula, Relations.boundedFormula₁, Relations.boundedFormula,
    BoundedFormula.Realize, Structure.RelMap]

@[simp]
theorem realize_leFormula {n : ℕ} (t₁ t₂ : spatialLang.Term (α ⊕ Fin k))
    (v : α → ROQ n) (xs : Fin k → ROQ n) :
    (leFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  simp [leFormula, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.Realize, Structure.RelMap]

end AtomicFormulas

section BooleanDefinability

/-- Syntactic formula defining the top element `1` (`∀ y, y ≤ x`, `main.tex:264`). -/
def topFormula : spatialLang.Formula (Fin 1) :=
  BoundedFormula.all (leFormula (&0) (.var (Sum.inl 0)))

/-- Syntactic formula defining the bottom element `0` (`∀ y, y = x ∨ ¬(y ≤ x)`,
`main.tex:264`). -/
def botFormula : spatialLang.Formula (Fin 1) :=
  BoundedFormula.all
    ((Term.bdEqual (&0) (.var (Sum.inl 0))) ⊔ (leFormula (&0) (.var (Sum.inl 0))).not)

/-- Syntactic formula defining Boolean product `m = x ⊓ y` (`main.tex:264`). -/
def prodFormula : spatialLang.Formula (Fin 3) :=
  leFormula (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
    leFormula (.var (Sum.inl 0)) (.var (Sum.inl 2)) ⊓
    BoundedFormula.all
      ((leFormula (&0) (.var (Sum.inl 1)) ⊓ leFormula (&0) (.var (Sum.inl 2))).imp
        (leFormula (&0) (.var (Sum.inl 0))))

/-- Syntactic formula defining Boolean sum `s = x ⊔ y` (`main.tex:264`). -/
def sumFormula : spatialLang.Formula (Fin 3) :=
  leFormula (.var (Sum.inl 1)) (.var (Sum.inl 0)) ⊓
    leFormula (.var (Sum.inl 2)) (.var (Sum.inl 0)) ⊓
    BoundedFormula.all
      ((leFormula (.var (Sum.inl 1)) (&0) ⊓ leFormula (.var (Sum.inl 2)) (&0)).imp
        (leFormula (.var (Sum.inl 0)) (&0)))

/-- Helper bounded formula asserting that two terms `t₁, t₂` have bottom product (`t₁ ⊓ t₂ = ⊥`). -/
def disjFormula {α : Type*} {k : ℕ}
    (t₁ t₂ : spatialLang.Term (α ⊕ Fin k)) : spatialLang.BoundedFormula α k :=
  BoundedFormula.all
    ((leFormula (&⟨k, Nat.lt_succ_self k⟩) (t₁.liftAt 1 k) ⊓
        leFormula (&⟨k, Nat.lt_succ_self k⟩) (t₂.liftAt 1 k)).imp
      (BoundedFormula.all
        (leFormula (&⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
          (&⟨k + 1, Nat.lt_succ_self _⟩))))

/-- Syntactic formula defining Boolean complement `y = xᶜ` (`main.tex:264`). -/
def complFormula : spatialLang.Formula (Fin 2) :=
  disjFormula (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
    BoundedFormula.all
      ((disjFormula (&0) (.var (Sum.inl 1))).imp (leFormula (&0) (.var (Sum.inl 0))))

theorem realize_topFormula {n : ℕ} (v : Fin 1 → ROQ n) :
    topFormula.Realize v ↔ v 0 = ⊤ := by
  simp only [topFormula, Formula.Realize, BoundedFormula.realize_all, realize_leFormula,
    Term.realize_var, Sum.elim_inl]
  constructor
  · intro h
    exact top_unique (h ⊤)
  · intro h a
    rw [h]
    exact le_top

theorem realize_botFormula {n : ℕ} (v : Fin 1 → ROQ n) :
    botFormula.Realize v ↔ v 0 = ⊥ := by
  simp only [botFormula, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_not, realize_leFormula,
    Term.realize_var, Sum.elim_inl]
  constructor
  · intro h
    rcases h ⊥ with hbot | hnot
    · exact hbot.symm
    · exact (hnot bot_le).elim
  · intro h a
    rw [h]
    by_cases ha : a ≤ ⊥
    · exact Or.inl (le_bot_iff.mp ha)
    · exact Or.inr ha

theorem realize_prodFormula {n : ℕ} (v : Fin 3 → ROQ n) :
    prodFormula.Realize v ↔ v 0 = v 1 ⊓ v 2 := by
  simp only [prodFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_leFormula, Term.realize_var, Sum.elim_inl]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmax⟩
    exact le_antisymm (le_inf h1 h2) (hmax (v 1 ⊓ v 2) ⟨inf_le_left, inf_le_right⟩)
  · intro h
    rw [h]
    exact ⟨⟨inf_le_left, inf_le_right⟩, fun w ⟨hw1, hw2⟩ => le_inf hw1 hw2⟩

theorem realize_sumFormula {n : ℕ} (v : Fin 3 → ROQ n) :
    sumFormula.Realize v ↔ v 0 = v 1 ⊔ v 2 := by
  simp only [sumFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_leFormula, Term.realize_var, Sum.elim_inl]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmin⟩
    exact le_antisymm (hmin (v 1 ⊔ v 2) ⟨le_sup_left, le_sup_right⟩) (sup_le h1 h2)
  · intro h
    rw [h]
    exact ⟨⟨le_sup_left, le_sup_right⟩, fun w ⟨hw1, hw2⟩ => sup_le hw1 hw2⟩

private theorem realize_disjFormula {n : ℕ} {α : Type*} {k : ℕ}
    (t₁ t₂ : spatialLang.Term (α ⊕ Fin k)) (v : α → ROQ n) (xs : Fin k → ROQ n) :
    (disjFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ⊓ t₂.realize (Sum.elim v xs) = ⊥ := by
  simp only [disjFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_leFormula]
  have h1 : ∀ u : ROQ n,
      (t₁.liftAt 1 k).realize (Sum.elim v (Fin.snoc xs u)) = t₁.realize (Sum.elim v xs) := by
    intro u
    rw [Term.realize_liftAt]
    congr 1
    funext x
    cases x with
    | inl a => rfl
    | inr i =>
      simp [Fin.snoc, i.isLt]
  have h2 : ∀ u : ROQ n,
      (t₂.liftAt 1 k).realize (Sum.elim v (Fin.snoc xs u)) = t₂.realize (Sum.elim v xs) := by
    intro u
    rw [Term.realize_liftAt]
    congr 1
    funext x
    cases x with
    | inl a => rfl
    | inr i =>
      simp [Fin.snoc, i.isLt]
  have hlast1 : ∀ u : ROQ n,
      ((&⟨k, Nat.lt_succ_self k⟩ : spatialLang.Term (α ⊕ Fin (k + 1))).realize
        (Sum.elim v (Fin.snoc xs u))) = u := by
    intro u
    simp [Fin.snoc]
  have hlast2 : ∀ u w : ROQ n,
      ((&⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : spatialLang.Term (α ⊕ Fin (k + 2))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc xs u) w))) = u := by
    intro u w
    simp [Fin.snoc]
  have hlast3 : ∀ u w : ROQ n,
      ((&⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : spatialLang.Term (α ⊕ Fin (k + 2))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc xs u) w))) = w := by
    intro u w
    simp [Fin.snoc]
  simp only [h1, h2, hlast1, hlast2, hlast3]
  constructor
  · intro h
    have hb := h (t₁.realize (Sum.elim v xs) ⊓ t₂.realize (Sum.elim v xs))
      ⟨inf_le_left, inf_le_right⟩ ⊥
    exact le_bot_iff.mp hb
  · intro h u ⟨hu1, hu2⟩ w
    have hle : u ≤ ⊥ := h ▸ le_inf hu1 hu2
    exact le_trans hle bot_le

theorem realize_complFormula {n : ℕ} (v : Fin 2 → ROQ n) :
    complFormula.Realize v ↔ v 0 = (v 1)ᶜ := by
  simp only [complFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_disjFormula, realize_leFormula, Term.realize_var,
    Sum.elim_inl]
  constructor
  · rintro ⟨hdisj, hmax⟩
    have hle : v 0 ≤ (v 1)ᶜ := Disjoint.le_compl_right (disjoint_iff.mpr hdisj)
    have hge : (v 1)ᶜ ≤ v 0 := hmax (v 1)ᶜ compl_inf_eq_bot
    exact le_antisymm hle hge
  · intro h
    rw [h]
    refine ⟨compl_inf_eq_bot, fun w hw => ?_⟩
    exact Disjoint.le_compl_right (disjoint_iff.mpr hw)

/-- Theorem `thm:boolean` (`main.tex:258-264`): In every `n`-dimensional rational polygonal model
`Mⁿ`, the Boolean operations `⊓` (product), `⊔` (sum), `ᶜ` (complement), `⊤` (top), and `⊥`
(bottom) are first-order definable without parameters in `L_{conv, ≤}`. -/
theorem boolean_ops_definable (n : ℕ) :
    (∅ : Set (ROQ n)).Definable spatialLang {v : Fin 3 → ROQ n | v 0 = v 1 ⊓ v 2} ∧
    (∅ : Set (ROQ n)).Definable spatialLang {v : Fin 3 → ROQ n | v 0 = v 1 ⊔ v 2} ∧
    (∅ : Set (ROQ n)).Definable spatialLang {v : Fin 2 → ROQ n | v 0 = (v 1)ᶜ} ∧
    (∅ : Set (ROQ n)).Definable spatialLang {v : Fin 1 → ROQ n | v 0 = ⊤} ∧
    (∅ : Set (ROQ n)).Definable spatialLang {v : Fin 1 → ROQ n | v 0 = ⊥} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.empty_definable_iff]
    exact ⟨prodFormula, by ext v; exact (realize_prodFormula v).symm⟩
  · rw [Set.empty_definable_iff]
    exact ⟨sumFormula, by ext v; exact (realize_sumFormula v).symm⟩
  · rw [Set.empty_definable_iff]
    exact ⟨complFormula, by ext v; exact (realize_complFormula v).symm⟩
  · rw [Set.empty_definable_iff]
    exact ⟨topFormula, by ext v; exact (realize_topFormula v).symm⟩
  · rw [Set.empty_definable_iff]
    exact ⟨botFormula, by ext v; exact (realize_botFormula v).symm⟩

end BooleanDefinability

section SpatialDefinabilityAPI

/-- Parameter-free first-order definability of a predicate `P` on `α`-tuples in `Mⁿ`. -/
def SpatialDef (n : ℕ) {α : Type*} (P : (α → ROQ n) → Prop) : Prop :=
  (∅ : Set (ROQ n)).Definable spatialLang {v | P v}

theorem spatialDef_iff {n : ℕ} {α : Type*} {P : (α → ROQ n) → Prop} :
    SpatialDef n P ↔ ∃ φ : spatialLang.Formula α, ∀ v : α → ROQ n, φ.Realize v ↔ P v := by
  unfold SpatialDef
  rw [Set.empty_definable_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun v => ?_⟩
    have hmem : v ∈ ({w | P w} : Set (α → ROQ n)) ↔ v ∈ Set.ofPred φ.Realize := by
      rw [hφ]
    exact hmem.symm
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    ext v
    exact (hφ v).symm

theorem spatialDef_congr {n : ℕ} {α : Type*} {P Q : (α → ROQ n) → Prop}
    (h : SpatialDef n P) (hPQ : ∀ v, P v ↔ Q v) : SpatialDef n Q := by
  have heq : ({v | P v} : Set (α → ROQ n)) = {v | Q v} := by
    ext v
    exact hPQ v
  simpa only [SpatialDef, ← heq] using h

theorem spatialDef_true {n : ℕ} {α : Type*} : SpatialDef n (fun _ : α → ROQ n => True) :=
  Set.definable_univ

theorem spatialDef_false {n : ℕ} {α : Type*} : SpatialDef n (fun _ : α → ROQ n => False) :=
  Set.definable_empty

theorem spatialDef_conv {n : ℕ} {α : Type*} (i : α) :
    SpatialDef n (fun v : α → ROQ n => Convex ℝ ((v i : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))) :=
  spatialDef_iff.mpr ⟨convFormula (.var (Sum.inl i)), fun v => by
    simp only [Formula.Realize, realize_convFormula, Term.realize_var, Sum.elim_inl]⟩

theorem spatialDef_le {n : ℕ} {α : Type*} (i j : α) :
    SpatialDef n (fun v : α → ROQ n => v i ≤ v j) :=
  spatialDef_iff.mpr ⟨leFormula (.var (Sum.inl i)) (.var (Sum.inl j)), fun v => by
    simp only [Formula.Realize, realize_leFormula, Term.realize_var, Sum.elim_inl]⟩

theorem spatialDef_eq {n : ℕ} {α : Type*} (i j : α) :
    SpatialDef n (fun v : α → ROQ n => v i = v j) :=
  spatialDef_iff.mpr ⟨Term.bdEqual (.var (Sum.inl i)) (.var (Sum.inl j)), fun v => by
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl]⟩

theorem SpatialDef.and {n : ℕ} {α : Type*} {P Q : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) (hQ : SpatialDef n Q) :
    SpatialDef n (fun v => P v ∧ Q v) :=
  Set.Definable.inter hP hQ

theorem SpatialDef.or {n : ℕ} {α : Type*} {P Q : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) (hQ : SpatialDef n Q) :
    SpatialDef n (fun v => P v ∨ Q v) :=
  Set.Definable.union hP hQ

theorem SpatialDef.not {n : ℕ} {α : Type*} {P : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) :
    SpatialDef n (fun v => ¬ P v) :=
  Set.Definable.compl hP

theorem SpatialDef.imp {n : ℕ} {α : Type*} {P Q : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) (hQ : SpatialDef n Q) :
    SpatialDef n (fun v => P v → Q v) :=
  spatialDef_congr (hP.not.or hQ) (fun _ => imp_iff_not_or.symm)

theorem SpatialDef.iff {n : ℕ} {α : Type*} {P Q : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) (hQ : SpatialDef n Q) :
    SpatialDef n (fun v => P v ↔ Q v) :=
  spatialDef_congr ((hP.imp hQ).and (hQ.imp hP)) (fun _ => iff_iff_implies_and_implies.symm)

theorem SpatialDef.comp {n : ℕ} {α β : Type*} {P : (α → ROQ n) → Prop}
    (hP : SpatialDef n P) (f : α → β) :
    SpatialDef n (fun v : β → ROQ n => P (v ∘ f)) :=
  Set.Definable.preimage_comp f hP

theorem spatialDef_forall_finite {n : ℕ} {α ι : Type*} [Finite ι]
    {P : ι → (α → ROQ n) → Prop} (hP : ∀ i, SpatialDef n (P i)) :
    SpatialDef n (fun v => ∀ i, P i v) := by
  have h := Set.definable_iInter_of_finite (f := fun i => {v : α → ROQ n | P i v}) hP
  exact spatialDef_congr h (fun v => by simp)

theorem spatialDef_exists_finite {n : ℕ} {α ι : Type*} [Finite ι]
    {P : ι → (α → ROQ n) → Prop} (hP : ∀ i, SpatialDef n (P i)) :
    SpatialDef n (fun v => ∃ i, P i v) := by
  have h := Set.definable_iUnion_of_finite (f := fun i => {v : α → ROQ n | P i v}) hP
  exact spatialDef_congr h (fun v => by simp)

theorem SpatialDef.exists_tuple {n : ℕ} {α β : Type*} [Finite β]
    {P : ((α ⊕ β) → ROQ n) → Prop} (hP : SpatialDef n P) :
    SpatialDef n (fun v : α → ROQ n => ∃ u : β → ROQ n, P (Sum.elim v u)) :=
  Set.Definable.exists_of_finite hP

theorem SpatialDef.forall_tuple {n : ℕ} {α β : Type*} [Finite β]
    {P : ((α ⊕ β) → ROQ n) → Prop} (hP : SpatialDef n P) :
    SpatialDef n (fun v : α → ROQ n => ∀ u : β → ROQ n, P (Sum.elim v u)) :=
  Set.Definable.forall_of_finite hP

theorem SpatialDef.exists_var {n : ℕ} {α : Type*} {P : (Option α → ROQ n) → Prop}
    (hP : SpatialDef n P) :
    SpatialDef n (fun v : α → ROQ n => ∃ x : ROQ n, P (Option.elim' x v)) := by
  have h1 : SpatialDef n (fun w : (α ⊕ Unit) → ROQ n =>
      P (Option.elim' (w (Sum.inr ())) (w ∘ Sum.inl))) := by
    refine spatialDef_congr
      (hP.comp (fun o : Option α => o.elim (Sum.inr ()) Sum.inl)) (fun w => ?_)
    have hfun : (w ∘ fun o : Option α => o.elim (Sum.inr ()) Sum.inl) =
        Option.elim' (w (Sum.inr ())) (w ∘ Sum.inl) := by
      funext o; cases o <;> rfl
    rw [hfun]
  have h2 := h1.exists_tuple
  exact spatialDef_congr h2 (fun v => by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u (), by simpa only [Sum.elim_inr, Sum.elim_comp_inl] using hu⟩
    · rintro ⟨x, hx⟩
      exact ⟨fun _ => x, by simpa only [Sum.elim_inr, Sum.elim_comp_inl] using hx⟩)

theorem SpatialDef.forall_var {n : ℕ} {α : Type*} {P : (Option α → ROQ n) → Prop}
    (hP : SpatialDef n P) :
    SpatialDef n (fun v : α → ROQ n => ∀ x : ROQ n, P (Option.elim' x v)) :=
  spatialDef_congr hP.not.exists_var.not (fun _ => by push Not; rfl)

theorem spatialDef_eq_top {n : ℕ} {α : Type*} (i : α) :
    SpatialDef n (fun v : α → ROQ n => v i = ⊤) :=
  SpatialDef.comp (boolean_ops_definable n).2.2.2.1 (fun _ : Fin 1 => i)

theorem spatialDef_eq_bot {n : ℕ} {α : Type*} (i : α) :
    SpatialDef n (fun v : α → ROQ n => v i = ⊥) :=
  SpatialDef.comp (boolean_ops_definable n).2.2.2.2 (fun _ : Fin 1 => i)

theorem spatialDef_eq_inf {n : ℕ} {α : Type*} (i j k : α) :
    SpatialDef n (fun v : α → ROQ n => v i = v j ⊓ v k) := by
  have h := SpatialDef.comp (boolean_ops_definable n).1 ![i, j, k]
  exact spatialDef_congr h (fun v => by simp)

theorem spatialDef_eq_sup {n : ℕ} {α : Type*} (i j k : α) :
    SpatialDef n (fun v : α → ROQ n => v i = v j ⊔ v k) := by
  have h := SpatialDef.comp (boolean_ops_definable n).2.1 ![i, j, k]
  exact spatialDef_congr h (fun v => by simp)

theorem spatialDef_eq_compl {n : ℕ} {α : Type*} (i j : α) :
    SpatialDef n (fun v : α → ROQ n => v i = (v j)ᶜ) := by
  have h := SpatialDef.comp (boolean_ops_definable n).2.2.1 ![i, j]
  exact spatialDef_congr h (fun v => by simp)

/-- For any Boolean term `t : BoolTerm m`, the relation `x = t.eval v` is parameter-free
first-order definable in `Mⁿ`. -/
theorem spatialDef_boolTerm_eq {n m : ℕ} (t : BoolTerm m) :
    SpatialDef n (fun w : Option (Fin m) → ROQ n => w none = t.eval (fun i => w (some i))) := by
  induction t with
  | var i =>
    exact spatialDef_congr (spatialDef_eq none (some i)) (fun _ => by simp)
  | bot =>
    exact spatialDef_congr (spatialDef_eq_bot none) (fun _ => by simp)
  | top =>
    exact spatialDef_congr (spatialDef_eq_top none) (fun _ => by simp)
  | inf t₁ t₂ ih₁ ih₂ =>
    have hbody : SpatialDef n (fun w : Option (Option (Option (Fin m))) → ROQ n =>
        w (some (some none)) = w (some none) ⊓ w none ∧
        w (some none) = t₁.eval (fun i => w (some (some (some i)))) ∧
        w none = t₂.eval (fun i => w (some (some (some i))))) :=
      (spatialDef_eq_inf (some (some none)) (some none) none).and
        ((ih₁.comp (fun o => o.elim (some none) (fun i => some (some (some i))))).and
          (ih₂.comp (fun o => o.elim none (fun i => some (some (some i))))))
    exact spatialDef_congr hbody.exists_var.exists_var (fun w => by
      simp only [Option.elim'_some, Option.elim'_none, BoolTerm.eval_inf]
      constructor
      · rintro ⟨a, b, h, ha, hb⟩
        rw [h, ha, hb]
      · intro h
        exact ⟨t₁.eval (fun i => w (some i)), t₂.eval (fun i => w (some i)), h, rfl, rfl⟩)
  | sup t₁ t₂ ih₁ ih₂ =>
    have hbody : SpatialDef n (fun w : Option (Option (Option (Fin m))) → ROQ n =>
        w (some (some none)) = w (some none) ⊔ w none ∧
        w (some none) = t₁.eval (fun i => w (some (some (some i)))) ∧
        w none = t₂.eval (fun i => w (some (some (some i))))) :=
      (spatialDef_eq_sup (some (some none)) (some none) none).and
        ((ih₁.comp (fun o => o.elim (some none) (fun i => some (some (some i))))).and
          (ih₂.comp (fun o => o.elim none (fun i => some (some (some i))))))
    exact spatialDef_congr hbody.exists_var.exists_var (fun w => by
      simp only [Option.elim'_some, Option.elim'_none, BoolTerm.eval_sup]
      constructor
      · rintro ⟨a, b, h, ha, hb⟩
        rw [h, ha, hb]
      · intro h
        exact ⟨t₁.eval (fun i => w (some i)), t₂.eval (fun i => w (some i)), h, rfl, rfl⟩)
  | compl t ih =>
    have hbody : SpatialDef n (fun w : Option (Option (Fin m)) → ROQ n =>
        w (some none) = (w none)ᶜ ∧
        w none = t.eval (fun i => w (some (some i)))) :=
      (spatialDef_eq_compl (some none) none).and
        (ih.comp (fun o => o.elim none (fun i => some (some i))))
    exact spatialDef_congr hbody.exists_var (fun w => by
      simp only [Option.elim'_some, Option.elim'_none, BoolTerm.eval_compl]
      constructor
      · rintro ⟨a, h, ha⟩
        rw [h, ha]
      · intro h
        exact ⟨t.eval (fun i => w (some i)), h, rfl⟩)

/-- For any Boolean term `t : BoolTerm m`, the predicate `t.eval v ≠ ⊥` is parameter-free
first-order definable in `Mⁿ`. -/
theorem spatialDef_boolTerm_ne_bot {n m : ℕ} (t : BoolTerm m) :
    SpatialDef n (fun v : Fin m → ROQ n => t.eval v ≠ ⊥) := by
  have h := ((spatialDef_boolTerm_eq (n := n) t).and (spatialDef_eq_bot none).not).exists_var
  exact spatialDef_congr h (fun v => by
    constructor
    · rintro ⟨x, hx, hne⟩
      exact hx ▸ hne
    · intro hne
      exact ⟨t.eval v, rfl, hne⟩)

/-- Helper Boolean term for a signed finite meet `⨅ i : Fin k, (if σ i then v i else (v i)ᶜ)`. -/
def signedInfTerm {k : ℕ} (σ : Fin k → Bool) : BoolTerm k :=
  Fin.foldl k (fun acc i =>
    .inf acc (if σ i then .var i else .compl (.var i))) .top

theorem eval_signedInfTerm {B : Type*} [BooleanAlgebra B] {k : ℕ}
    (σ : Fin k → Bool) (v : Fin k → B) :
    (signedInfTerm σ).eval v = Finset.univ.inf (fun i => if σ i then v i else (v i)ᶜ) := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ k),
      (Fin.foldl m (fun acc (i : Fin m) =>
        .inf acc (if σ (Fin.castLE hm i) then .var (Fin.castLE hm i)
          else .compl (.var (Fin.castLE hm i)))) (BoolTerm.top : BoolTerm k)).eval v =
      (Finset.univ.filter (fun i : Fin k => (i : ℕ) < m)).inf
        (fun i => if σ i then v i else (v i)ᶜ) := by
    intro m hm
    induction m with
    | zero =>
      simp [Fin.foldl_zero]
    | succ m ih =>
      rw [Fin.foldl_succ_last, BoolTerm.eval_inf]
      have hcast : ∀ i : Fin m, Fin.castLE hm i.castSucc = Fin.castLE (Nat.le_of_succ_le hm) i :=
        fun _ => rfl
      simp_rw [hcast]
      rw [ih (Nat.le_of_succ_le hm)]
      have hfilt : Finset.univ.filter (fun i : Fin k => (i : ℕ) < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin k => (i : ℕ) < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.inf_insert, inf_comm]
      congr 1
      have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := rfl
      rw [hlast]
      by_cases hσ : σ ⟨m, hm⟩ = true
      · simp [hσ]
      · simp [hσ]
  have hfull := hstep k le_rfl
  have huniv : Finset.univ.filter (fun i : Fin k => (i : ℕ) < k) = Finset.univ := by
    ext i
    simp
  rw [huniv] at hfull
  exact hfull

/-- For any sign pattern `σ : Fin k → Bool`, nonemptiness of the signed meet
`⨅ i, (if σ i then v i else (v i)ᶜ) ≠ ⊥` is first-order definable in `Mⁿ`. -/
theorem spatialDef_signedInf_ne_bot {n k : ℕ} (σ : Fin k → Bool) :
    SpatialDef n (fun v : Fin k → ROQ n =>
      Finset.univ.inf (fun i => if σ i then v i else (v i)ᶜ) ≠ ⊥) :=
  spatialDef_congr (spatialDef_boolTerm_ne_bot (signedInfTerm σ))
    (fun v => by rw [eval_signedInfTerm])

end SpatialDefinabilityAPI

end Papers.arxiv_2603_16308
